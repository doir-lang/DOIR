import DoirSpecification.«12_Codec»

/-!
# The `.bin.doir` Round Trip

The codec loses nothing: decoding an encoded module gives the module back, for every module (`[BIN-RoundTrip]`).
The proof is compositional.
`Reads d encoding value` says that the decoder `d`, started at `encoding` anywhere in a file, returns `value` and stops right after it.
It holds for one byte, is closed under sequencing (`Reads.bind`), and so builds up from the primitives (`[BIN-Uleb]`, `[BIN-Sleb]`, `[BIN-String]`, `[BIN-Opcode]`) through lists, types, regions and nodes to whole modules.
Regions nest, so their reader takes fuel; the file's byte count is always enough, because a region's encoding is longer than every region and node nested in it.
-/

namespace Doir

/-- The decoder `d` reads `encoding` as `value`, wherever `encoding` sits in a file and whatever follows it, and stops right after it. -/
def Reads {α : Type} (d : Decoder α) (encoding : List UInt8) (value : α) : Prop :=
  ∀ before after : List UInt8,
    (d.run before.length).run ⟨(before ++ encoding ++ after).toArray⟩ = .ok (value, before.length + encoding.length)

theorem Reads.pure {α : Type} (value : α) : Reads (Pure.pure value) [] value := by
  intro before after
  rfl

theorem Decoder.bind_apply {α β : Type} (d : Decoder α) (f : α → Decoder β) (position : Nat) (bytes : ByteArray) :
    (d >>= f) position bytes = (d position bytes).bind (fun result => f result.1 result.2 bytes) := rfl

@[simp] theorem Decoder.read_apply (position : Nat) (bytes : ByteArray) :
    (read : Decoder ByteArray) position bytes = .ok (bytes, position) := rfl

@[simp] theorem Decoder.get_apply (position : Nat) (bytes : ByteArray) :
    (get : Decoder Nat) position bytes = .ok (position, position) := rfl

@[simp] theorem Decoder.set_apply (next position : Nat) (bytes : ByteArray) :
    (set next : Decoder PUnit) position bytes = .ok (⟨⟩, next) := rfl

@[simp] theorem Decoder.pure_apply {α : Type} (value : α) (position : Nat) (bytes : ByteArray) :
    (Pure.pure value : Decoder α) position bytes = .ok (value, position) := rfl

@[simp] theorem Decoder.throw_apply {α : Type} (message : String) (position : Nat) (bytes : ByteArray) :
    (throw message : Decoder α) position bytes = .error message := rfl

theorem Reads.bind {α β : Type} {d : Decoder α} {f : α → Decoder β} {first second : List UInt8} {x : α} {y : β}
    (hd : Reads d first x) (hf : Reads (f x) second y) : Reads (d >>= f) (first ++ second) y := by
  intro before after
  have h1 := hd before (second ++ after)
  have h2 := hf (before ++ first) after
  simp only [List.append_assoc, List.length_append, StateT.run, ReaderT.run] at h1 h2 ⊢
  rw [Decoder.bind_apply, h1]
  simp only [Except.bind]
  rw [h2, Nat.add_assoc]

theorem readByte_apply (position : Nat) (bytes : ByteArray) :
    readByte position bytes =
      if h : position < bytes.size then Except.ok (bytes[position], position + 1)
      else Except.error s!"[BIN-Layout] the file ends at offset {position} in the middle of a value" := by
  unfold readByte
  simp only [Decoder.bind_apply, Decoder.read_apply, Decoder.get_apply, Except.bind]
  split <;> simp [Decoder.bind_apply, Except.bind]

theorem readByte_reads (b : UInt8) : Reads readByte [b] b := by
  intro before after
  have hsize : before.length < (ByteArray.mk (before ++ [b] ++ after).toArray).size := by simp [ByteArray.size]
  simp only [StateT.run, ReaderT.run]
  rw [readByte_apply, dite_eq_left hsize]
  simp only [List.length_singleton, Except.ok.injEq, Prod.mk.injEq, and_true]
  show (before ++ [b] ++ after).toArray[before.length] = b
  simp

theorem Reads.pure_of_eq {α : Type} {value result : α} (h : value = result) : Reads (Pure.pure value) [] result := by
  subst h; exact Reads.pure value

theorem Reads.bind_last {α β : Type} {d : Decoder α} {f : α → Decoder β} {encoding : List UInt8} {x : α} {y : β}
    (hd : Reads d encoding x) (hf : Reads (f x) [] y) : Reads (d >>= f) encoding y := by
  have h := Reads.bind hd hf
  rwa [List.append_nil] at h

theorem fileFuel_apply (position : Nat) (bytes : ByteArray) : fileFuel position bytes = .ok (bytes.size, position) := rfl

/-- A reader that takes the file's byte count as fuel reads whatever it reads with any fuel at least as long as the encoding. -/
theorem Reads.withFuel {α : Type} {d : Nat → Decoder α} {encoding : List UInt8} {value : α}
    (h : ∀ fuel, encoding.length ≤ fuel → Reads (d fuel) encoding value) : Reads (fileFuel >>= d) encoding value := by
  intro before after
  simp only [StateT.run, ReaderT.run]
  rw [Decoder.bind_apply, fileFuel_apply]
  simp only [Except.bind]
  exact h _ (by simp [ByteArray.size]; omega) before after

theorem byte_toNat_ofNat (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := UInt8.toNat_ofNat'

theorem readUleb_go_reads (n : Nat) : ∀ fuel acc scale, (uleb n).length ≤ fuel →
    Reads (readUleb.go fuel acc scale) (uleb n) (acc + n * scale) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro fuel acc scale hfuel
    unfold uleb at hfuel ⊢
    by_cases hsmall : n < 128
    · rw [dite_eq_left hsmall] at hfuel ⊢
      match fuel, hfuel with
      | fuel + 1, _ =>
        unfold readUleb.go
        refine Reads.bind_last (readByte_reads _) ?_
        simp only [byte_toNat_ofNat]
        rw [ite_eq_left (by omega)]
        exact Reads.pure_of_eq (by rw [Nat.mod_eq_of_lt (by omega : n < 256), Nat.mod_eq_of_lt hsmall])
    · rw [dite_eq_right hsmall] at hfuel ⊢
      simp only [List.length_cons] at hfuel
      match fuel, hfuel with
      | fuel + 1, hfuel =>
        unfold readUleb.go
        refine (List.singleton_append ▸ Reads.bind (readByte_reads _) ?_)
        simp only [byte_toNat_ofNat]
        rw [ite_eq_right (by omega)]
        have h := ih (n / 128) (by omega) fuel (acc + (n % 128 + 128) % 256 % 128 * scale) (scale * 128) (by omega)
        have hvalue : acc + (n % 128 + 128) % 256 % 128 * scale + n / 128 * (scale * 128) = acc + n * scale := by
          have hdigit : (n % 128 + 128) % 256 % 128 = n % 128 := by omega
          rw [hdigit]
          conv => rhs; rw [← Nat.mod_add_div n 128]
          simp only [Nat.add_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_add]
        rwa [hvalue] at h

/-- **[BIN-Uleb] ULEB128 reads back every natural number.** -/
theorem readUleb_reads (n : Nat) : Reads readUleb (uleb n) n := by
  refine Reads.withFuel fun fuel hfuel => ?_
  have h := readUleb_go_reads n fuel 0 1 hfuel
  simpa using h

theorem readSleb_go_reads (k : Nat) : ∀ (i : Int), i.natAbs = k → ∀ fuel acc scale, (sleb i).length ≤ fuel →
    Reads (readSleb.go fuel acc scale) (sleb i) (acc + i * (scale : Int)) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro i hk fuel acc scale hfuel
    have hbyte : 0 ≤ i % 128 ∧ i % 128 < 128 := ⟨Int.emod_nonneg i (by decide), Int.emod_lt_of_pos i (by decide)⟩
    have hsplit : i = i % 128 + 128 * ((i - i % 128) / 128) := by omega
    have hnat : (UInt8.ofNat (i % 128).toNat).toNat = (i % 128).toNat := by
      rw [byte_toNat_ofNat]; omega
    have hnatHigh : (UInt8.ofNat ((i % 128).toNat + 128)).toNat = (i % 128).toNat + 128 := by
      rw [byte_toNat_ofNat]; omega
    unfold sleb at hfuel ⊢
    by_cases hdone : ((i - i % 128) / 128 == 0 && i % 128 < 64 || (i - i % 128) / 128 == -1 && i % 128 ≥ 64) = true
    · rw [dite_eq_left hdone] at hfuel ⊢
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hdone
      match fuel, hfuel with
      | fuel + 1, _ =>
        unfold readSleb.go
        refine Reads.bind_last (readByte_reads _) ?_
        simp only [hnat]
        rw [ite_eq_left (by omega)]
        refine Reads.pure_of_eq ?_
        have hcast : (((i % 128).toNat % 128 : Nat) : Int) = i % 128 := by omega
        rw [hcast]
        by_cases hhigh : (i % 128).toNat % 128 ≥ 64
        · rw [ite_eq_left hhigh]
          have hi : i = i % 128 - 128 := by omega
          conv => rhs; rw [hi]
          push_cast
          rw [Int.sub_mul, Int.mul_comm (scale : Int) 128, Int.add_sub_assoc]
        · rw [ite_eq_right hhigh]
          have hi : i = i % 128 := by omega
          conv => rhs; rw [hi]
    · rw [dite_eq_right hdone] at hfuel ⊢
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hdone
      simp only [List.length_cons] at hfuel
      match fuel, hfuel with
      | fuel + 1, hfuel =>
        unfold readSleb.go
        refine (List.singleton_append ▸ Reads.bind (readByte_reads _) ?_)
        simp only [hnatHigh]
        rw [ite_eq_right (by omega)]
        have h := ih ((i - i % 128) / 128).natAbs (by omega) ((i - i % 128) / 128) rfl fuel
          (acc + (((i % 128).toNat + 128) % 128 : Nat) * (scale : Int)) (scale * 128) (by omega)
        have hvalue : acc + (((i % 128).toNat + 128) % 128 : Nat) * (scale : Int) +
            (i - i % 128) / 128 * ((scale * 128 : Nat) : Int) = acc + i * (scale : Int) := by
          have hdigit : ((((i % 128).toNat + 128) % 128 : Nat) : Int) = i % 128 := by omega
          rw [hdigit, Int.add_assoc]
          conv => rhs; rw [hsplit]
          push_cast
          simp only [Int.mul_add, Int.mul_comm, Int.mul_assoc]
        rwa [hvalue] at h

/-- **[BIN-Sleb] SLEB128 reads back every integer.** -/
theorem readSleb_reads (i : Int) : Reads readSleb (sleb i) i := by
  refine Reads.withFuel fun fuel hfuel => ?_
  have h := readSleb_go_reads i.natAbs i rfl fuel 0 1 hfuel
  simpa using h

theorem readCount_reads {α : Type} {d : Decoder α} {encode : α → List UInt8} :
    ∀ (values : List α), (∀ x ∈ values, Reads d (encode x) x) →
      Reads (readCount d values.length) (values.flatMap encode) values
  | [], _ => Reads.pure []
  | x :: rest, h => by
    rw [List.flatMap_cons]
    exact Reads.bind (h x List.mem_cons_self)
      (Reads.bind_last (readCount_reads rest fun y hy => h y (List.mem_cons_of_mem x hy)) (Reads.pure _))

/-- A list reads back when each of its elements does. -/
theorem readList_reads {α : Type} {d : Decoder α} {encode : α → List UInt8} (values : List α)
    (h : ∀ x ∈ values, Reads d (encode x) x) : Reads (readList d) (encodeList encode values) values :=
  Reads.bind (readUleb_reads values.length) (readCount_reads values h)

theorem readFlag_reads (b : Bool) : Reads readFlag (encodeFlag b) b := by
  cases b
  · exact Reads.bind_last (readByte_reads 0) (Reads.pure false)
  · exact Reads.bind_last (readByte_reads 1) (Reads.pure true)

theorem flatMap_singleton_self (bytes : List UInt8) : bytes.flatMap (fun b => [b]) = bytes := by
  induction bytes with
  | nil => rfl
  | cons b rest ih => simp [ih]

theorem fromUTF8_toUTF8 (s : String) : String.fromUTF8? ⟨s.toUTF8.data.toList.toArray⟩ = some s := by
  simp only [Array.toArray_toList, String.toUTF8_eq_toByteArray]
  unfold String.fromUTF8?
  rw [dite_eq_left s.isValidUTF8]
  rfl

/-- **[BIN-String] A string reads back: its UTF-8 bytes always decode.** -/
theorem readString_reads (s : String) : Reads readString (encodeString s) s := by
  have h := readList_reads (d := readByte) (encode := fun b => [b]) s.toUTF8.data.toList
    (fun b _ => readByte_reads b)
  unfold encodeList at h
  rw [flatMap_singleton_self] at h
  refine Reads.bind_last h ?_
  show Reads (match String.fromUTF8? ⟨s.toUTF8.data.toList.toArray⟩ with
    | some s => Pure.pure s
    | none => throw "[BIN-Layout] a string is not valid UTF-8") [] s
  rw [fromUTF8_toUTF8]
  exact Reads.pure s

theorem readTy_reads (ty : Ty) : Reads readTy (encodeTy ty) ty := by
  cases ty with
  | int width signed =>
    rw [encodeTy, List.append_assoc]
    exact Reads.bind (readByte_reads 0)
      (Reads.bind (readUleb_reads width) (Reads.bind_last (readFlag_reads signed) (Reads.pure _)))
  | float format =>
    cases format
    · exact Reads.bind (readByte_reads 1) (Reads.bind_last (readByte_reads 0) (Reads.pure _))
    · exact Reads.bind (readByte_reads 1) (Reads.bind_last (readByte_reads 1) (Reads.pure _))
  | ptr => exact Reads.bind_last (readByte_reads 2) (Reads.pure _)
  | agg index => exact Reads.bind (readByte_reads 3) (Reads.bind_last (readUleb_reads index) (Reads.pure _))
  | state => exact Reads.bind_last (readByte_reads 5) (Reads.pure _)
  | void => exact Reads.bind_last (readByte_reads 4) (Reads.pure _)

/-- **[BIN-Opcode] An opcode reads back through its id, whatever the opcode list of the schema version.** -/
theorem readOpcode_reads (operation : Opcode) : Reads readOpcode (uleb operation.id) operation := by
  refine Reads.bind_last (readUleb_reads operation.id) ?_
  show Reads (match Opcode.ofId? operation.id with
    | some operation => Pure.pure operation
    | none => throw s!"[BIN-Layout] unknown opcode {operation.id}") [] operation
  rw [Opcode.ofId_id]
  exact Reads.pure operation

theorem readBinding_reads (binding : VarId × Ty) :
    Reads readBinding (uleb binding.1 ++ encodeTy binding.2) binding :=
  Reads.bind (readUleb_reads binding.1) (Reads.bind_last (readTy_reads binding.2) (Reads.pure _))

theorem length_le_flatMap {α : Type} (f : α → List UInt8) {x : α} :
    ∀ {values : List α}, x ∈ values → (f x).length ≤ (values.flatMap f).length
  | _ :: rest, List.Mem.head _ => by simp
  | y :: rest, List.Mem.tail _ h => by
    have := length_le_flatMap f h
    simp only [List.flatMap_cons, List.length_append]
    omega

theorem uleb_length_pos (n : Nat) : 0 < (uleb n).length := by
  unfold uleb
  split <;> simp

theorem encodeNodeSeq_eq (nodes : List Node) : encodeNodeSeq nodes = nodes.flatMap encodeNode := by
  induction nodes with
  | nil => rfl
  | cons n rest ih => rw [encodeNodeSeq, ih, List.flatMap_cons]

theorem encodeRegions_eq (regions : List Region) : encodeRegions regions = regions.flatMap encodeRegion := by
  induction regions with
  | nil => rfl
  | cons r rest ih => rw [encodeRegions, ih, List.flatMap_cons]

/-- An element's encoding is strictly shorter than its list's. -/
theorem length_lt_encodeList {α : Type} (f : α → List UInt8) {x : α} {values : List α} (h : x ∈ values) :
    (f x).length < (encodeList f values).length := by
  have := length_le_flatMap f h
  have := uleb_length_pos values.length
  simp only [encodeList, List.length_append]
  omega

theorem encodeRegion_mk (arguments : List (VarId × Ty)) (nodes : List Node) (results : List VarId) :
    encodeRegion (.mk arguments nodes results) =
      encodeList (fun p => uleb p.1 ++ encodeTy p.2) arguments ++
        (encodeList encodeNode nodes ++ encodeList uleb results) := by
  simp only [encodeRegion, encodeList, encodeNodeSeq_eq, List.append_assoc]

theorem encodeNode_simple (operation : Opcode) (ty : Ty) (arguments : List VarId) (immediates : List Int)
    (outputs : List VarId) :
    encodeNode (.simple operation ty arguments immediates outputs) =
      [0] ++ (uleb operation.id ++ (encodeTy ty ++ (encodeList uleb arguments ++
        (encodeList sleb immediates ++ encodeList uleb outputs)))) := by
  simp only [encodeNode, List.append_assoc]

theorem encodeNode_gamma (predicate : VarId) (cases : List Int) (inputs : List VarId) (branches : List Region)
    (outputs : List (VarId × Ty)) :
    encodeNode (.gamma predicate cases inputs branches outputs) =
      [1] ++ (uleb predicate ++ (encodeList sleb cases ++ (encodeList uleb inputs ++
        (encodeList encodeRegion branches ++ encodeList (fun p => uleb p.1 ++ encodeTy p.2) outputs)))) := by
  simp only [encodeNode, encodeList, encodeRegions_eq, List.append_assoc]

theorem encodeNode_theta (inputs : List VarId) (body : Region) (outputs : List (VarId × Ty)) :
    encodeNode (.theta inputs body outputs) =
      [2] ++ (encodeList uleb inputs ++ (encodeRegion body ++ encodeList (fun p => uleb p.1 ++ encodeTy p.2) outputs)) := by
  simp only [encodeNode, List.append_assoc]

theorem encodeRegion_length_pos (r : Region) : 0 < (encodeRegion r).length := by
  cases r with
  | mk arguments nodes results =>
    have := uleb_length_pos results.length
    rw [encodeRegion_mk]
    simp only [encodeList, List.length_append]
    omega

theorem encodeNode_length_pos (n : Node) : 0 < (encodeNode n).length := by
  cases n <;> simp [encodeNode_simple, encodeNode_gamma, encodeNode_theta]

/-- A reader with `fuel` reads back every region and node whose encoding is at most `fuel` bytes long. -/
theorem readRegionWith_reads : ∀ fuel,
    (∀ r, (encodeRegion r).length ≤ fuel → Reads (readRegionWith fuel) (encodeRegion r) r) ∧
    (∀ n, (encodeNode n).length ≤ fuel → Reads (readNodeWith fuel) (encodeNode n) n)
  | 0 => ⟨fun r h => absurd h (by have := encodeRegion_length_pos r; omega),
          fun n h => absurd h (by have := encodeNode_length_pos n; omega)⟩
  | fuel + 1 => by
    have ih := readRegionWith_reads fuel
    constructor
    · intro r hlength
      cases r with
      | mk arguments nodes results =>
        rw [encodeRegion_mk] at hlength ⊢
        simp only [List.length_append] at hlength
        exact Reads.bind (readList_reads arguments fun b _ => readBinding_reads b)
          (Reads.bind (readList_reads nodes fun n hn => ih.2 n (by have := length_lt_encodeList encodeNode hn; omega))
            (Reads.bind_last (readList_reads results fun v _ => readUleb_reads v) (Reads.pure _)))
    · intro n hlength
      cases n with
      | simple operation ty arguments immediates outputs =>
        rw [encodeNode_simple]
        exact Reads.bind (readByte_reads 0) (Reads.bind (readOpcode_reads operation)
          (Reads.bind (readTy_reads ty) (Reads.bind (readList_reads arguments fun v _ => readUleb_reads v)
            (Reads.bind (readList_reads immediates fun i _ => readSleb_reads i)
              (Reads.bind_last (readList_reads outputs fun v _ => readUleb_reads v) (Reads.pure _))))))
      | gamma predicate cases inputs branches outputs =>
        rw [encodeNode_gamma] at hlength ⊢
        simp only [List.length_append] at hlength
        exact Reads.bind (readByte_reads 1) (Reads.bind (readUleb_reads predicate)
          (Reads.bind (readList_reads cases fun i _ => readSleb_reads i)
            (Reads.bind (readList_reads inputs fun v _ => readUleb_reads v)
              (Reads.bind (readList_reads branches fun r hr =>
                  ih.1 r (by have := length_lt_encodeList encodeRegion hr; omega))
                (Reads.bind_last (readList_reads outputs fun b _ => readBinding_reads b) (Reads.pure _))))))
      | theta inputs body outputs =>
        rw [encodeNode_theta] at hlength ⊢
        simp only [List.length_append] at hlength
        exact Reads.bind (readByte_reads 2) (Reads.bind (readList_reads inputs fun v _ => readUleb_reads v)
          (Reads.bind (ih.1 body (by simp at hlength; omega))
            (Reads.bind_last (readList_reads outputs fun b _ => readBinding_reads b) (Reads.pure _))))

/-- A region reads back, however deeply it nests. -/
theorem readRegion_reads (r : Region) : Reads readRegion (encodeRegion r) r :=
  Reads.withFuel fun fuel hfuel => (readRegionWith_reads fuel).1 r hfuel

theorem readFunction_reads (f : Function) : Reads readFunction (encodeFunction f) f := by
  cases f with
  | mk name params result body =>
    unfold encodeFunction
    simp only [List.append_assoc]
    refine Reads.bind (readString_reads name) (Reads.bind (readList_reads params fun t _ => readTy_reads t)
      (Reads.bind (readTy_reads result) ?_))
    cases body with
    | none => exact Reads.bind_last (Reads.bind_last (readFlag_reads false) (Reads.pure none)) (Reads.pure _)
    | some r =>
      exact Reads.bind_last (Reads.bind (readFlag_reads true)
        (Reads.bind_last (readRegion_reads r) (Reads.pure (some r)))) (Reads.pure _)

theorem readAgg_reads (d : AggDef) : Reads readAgg (encodeAgg d) d := by
  cases d with
  | mk name fields packed union alignBits =>
    unfold encodeAgg
    simp only [List.append_assoc]
    refine Reads.bind (readString_reads name) (Reads.bind (readList_reads fields fun t _ => readTy_reads t)
      (Reads.bind (readByte_reads _) ?_))
    have hflags : ¬ ((if packed then 1 else 0) + (if union then 2 else 0) : UInt8) > 3 := by
      cases packed <;> cases union <;> decide
    simp only [hflags, ite_false]
    refine Reads.bind_last (readUleb_reads _) (Reads.pure_of_eq ?_)
    cases packed <;> cases union <;> cases alignBits <;> simp <;> decide

theorem readGlobal_reads (g : Global) : Reads readGlobal (encodeGlobal g) g := by
  cases g with
  | mk name ty init readOnly =>
    unfold encodeGlobal
    simp only [List.append_assoc]
    exact Reads.bind (readString_reads name) (Reads.bind (readTy_reads ty) (Reads.bind (readFlag_reads readOnly)
      (Reads.bind_last (readList_reads init fun b _ => readByte_reads b) (Reads.pure _))))

theorem readMagic_reads : ∀ expected : List UInt8, Reads (readMagic expected) expected ()
  | [] => Reads.pure ()
  | b :: rest => by
    rw [← List.singleton_append]
    refine Reads.bind (readByte_reads b) ?_
    simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
    exact readMagic_reads rest

/-- A decoder that reads a whole file's bytes as its encoding succeeds on that file. -/
theorem Decoder.exec_of_reads {α : Type} {d : Decoder α} {encoding : List UInt8} {value : α}
    (h : Reads d encoding value) : Decoder.exec d ⟨encoding.toArray⟩ = .ok value := by
  have h0 := h [] []
  simp only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] at h0
  unfold Decoder.exec
  simp only [StateT.run, ReaderT.run] at h0 ⊢
  rw [h0]
  simp [ByteArray.size, bind, Except.bind, pure, Except.pure]

/-- **[BIN-RoundTrip] Decoding an encoded module gives the module back, for every module.**

No side condition is needed: every field is an unbounded `Nat`, `Int`, `String` or list, and LEB128 encodes any of them, so nothing is truncated.
The proof goes through the opcode's id (`Opcode.ofId_id`), not through the opcode list, so it holds for every schema version. -/
theorem decodeModule_encodeModule (m : Module) : decodeModule (encodeModule m) = .ok m := by
  cases m with
  | mk types globals functions =>
    unfold decodeModule encodeModule
    apply Decoder.exec_of_reads
    simp only [List.append_assoc]
    refine Reads.bind (readMagic_reads binMagic) (Reads.bind (readUleb_reads schemaVersion) ?_)
    simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
    exact Reads.bind (readList_reads types fun d _ => readAgg_reads d)
      (Reads.bind (readList_reads globals fun g _ => readGlobal_reads g)
        (Reads.bind_last (readList_reads functions fun f _ => readFunction_reads f) (Reads.pure _)))

/-- The executable check `roundTrips` holds for every module. -/
theorem roundTrips_all (m : Module) : roundTrips m = true := by
  simp [roundTrips, decodeModule_encodeModule]

end Doir
