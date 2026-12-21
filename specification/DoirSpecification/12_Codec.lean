import DoirSpecification.«07_Schema»

/-!
# The `.bin.doir` Wire Layout

A `.bin.doir` file is a module in a portable, position-addressed binary layout.
This module defines the layout by an encoder and a decoder; the compiler's codec is generated from the same constants (`[Schema-Single]`), and the reference interpreter reads modules through `decodeModule`, so the compiler and the specification read the same bytes the same way.
-/

namespace Doir
open _root_.Mizu

/-- **[BIN-Layout] The `.bin.doir` layout.**

All integers are LEB128: unsigned values as ULEB128, signed immediates as SLEB128.
A string is its byte length followed by its UTF-8 bytes.
A list is its length followed by its elements.
A flag is one byte, 0 or 1.

```
file     := magic version types globals functions
magic    := 'D' 'O' 'I' 'R' 'B' 'I' 'N' 0
version  := uleb                      -- schemaVersion
types    := list(aggdef)
aggdef   := string list(ty) flags:u8 align:uleb   -- flags bit0 packed, bit1 union;
                                                   -- align = alignBits + 1, or 0 for none
globals  := list(global)
global   := string ty readOnly:u8 list(u8)
functions:= list(function)
function := string list(ty) ty hasBody:u8 [region]
region   := list(uleb ty) list(node) list(uleb)       -- arguments, nodes, results
node     := 0 opcode:uleb ty list(uleb) list(sleb) list(uleb)
                                       -- simple: type, operands, immediates, outputs
          | 1 predicate:uleb list(sleb) list(uleb) list(region) list(uleb ty)
                                       -- gamma: predicate, cases, inputs, branches, outputs
          | 2 list(uleb) region list(uleb ty)
                                       -- theta: inputs, body, outputs
ty       := tag:u8 payload            -- int: uleb width, u8 signed; float: u8 format;
                                       -- agg: uleb index; ptr, state, void: nothing
```

The node tag is its `nodeKindTags` position.
Every reference is a position — aggregate index, global index, function index, value number — so a decoder needs no symbol table, and the file holds no pointers, sidecars or entity ids of the compiler that wrote it.
Bytes after the last function are an error. -/
def binMagic : List UInt8 := [0x44, 0x4F, 0x49, 0x52, 0x42, 0x49, 0x4E, 0x00]

/-! ## Encoding -/

def uleb (n : Nat) : List UInt8 :=
  if h : n < 128 then [UInt8.ofNat n] else UInt8.ofNat (n % 128 + 128) :: uleb (n / 128)
termination_by n
decreasing_by omega

def sleb (i : Int) : List UInt8 :=
  let byte := i % 128          -- in 0..127 (Int.emod is non-negative)
  let rest := (i - byte) / 128
  let done := (rest == 0 && byte < 64) || (rest == -1 && byte ≥ 64)
  if h : done then [UInt8.ofNat byte.toNat] else UInt8.ofNat (byte.toNat + 128) :: sleb rest
termination_by i.natAbs
decreasing_by
  simp only [done, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  omega

def encodeString (s : String) : List UInt8 := let bs := s.toUTF8.data.toList; uleb bs.length ++ bs
def encodeList {α : Type} (f : α → List UInt8) (xs : List α) : List UInt8 :=
  uleb xs.length ++ xs.flatMap f
def encodeFlag (b : Bool) : List UInt8 := [if b then 1 else 0]

def encodeTy : Ty → List UInt8
  | .int w s => [0] ++ uleb w ++ encodeFlag s
  | .float f => [1, match f with | .f32 => 0 | .f64 => 1]
  | .ptr => [2]
  | .agg i => [3] ++ uleb i
  | .void => [4]
  | .state => [5]

mutual
def encodeRegion : Region → List UInt8
  | .mk arguments nodes results =>
    encodeList (fun p => uleb p.1 ++ encodeTy p.2) arguments ++ uleb nodes.length ++ encodeNodeSeq nodes ++
    encodeList uleb results

def encodeNodeSeq : List Node → List UInt8
  | [] => []
  | n :: ns => encodeNode n ++ encodeNodeSeq ns

def encodeRegions : List Region → List UInt8
  | [] => []
  | r :: registers => encodeRegion r ++ encodeRegions registers

def encodeNode : Node → List UInt8
  | .simple operation ty arguments immediates outputs =>
    [0] ++ uleb operation.id ++ encodeTy ty ++ encodeList uleb arguments ++ encodeList sleb immediates ++
    encodeList uleb outputs
  | .gamma predicate cases inputs branches outputs =>
    [1] ++ uleb predicate ++ encodeList sleb cases ++ encodeList uleb inputs ++
    uleb branches.length ++ encodeRegions branches ++
    encodeList (fun p => uleb p.1 ++ encodeTy p.2) outputs
  | .theta inputs body outputs =>
    [2] ++ encodeList uleb inputs ++ encodeRegion body ++
    encodeList (fun p => uleb p.1 ++ encodeTy p.2) outputs
end

def encodeFunction (f : Function) : List UInt8 :=
  encodeString f.name ++ encodeList encodeTy f.params ++ encodeTy f.result ++
  match f.body with
  | none => [0]
  | some r => [1] ++ encodeRegion r

def encodeAgg (d : AggDef) : List UInt8 :=
  encodeString d.name ++ encodeList encodeTy d.fields ++
  [((if d.packed then 1 else 0) + (if d.union then 2 else 0) : UInt8)] ++
  uleb (match d.alignBits with | none => 0 | some a => a + 1)

def encodeGlobal (g : Global) : List UInt8 :=
  encodeString g.name ++ encodeTy g.ty ++ encodeFlag g.readOnly ++ encodeList (fun b => [b]) g.init

def encodeModule (m : Module) : ByteArray :=
  ⟨(binMagic ++ uleb schemaVersion ++ encodeList encodeAgg m.types ++
    encodeList encodeGlobal m.globals ++ encodeList encodeFunction m.functions).toArray⟩

/-! ## Decoding -/

/-- A decoder reads from a byte array at a position, failing with a message. -/
abbrev Decoder := StateT Nat (ReaderT ByteArray (Except String))

def Decoder.exec {α : Type} (d : Decoder α) (bytes : ByteArray) : Except String α := do
  let (a, pos) ← (StateT.run d 0).run bytes
  if pos == bytes.size then pure a
  else throw s!"[BIN-Layout] {bytes.size - pos} unexpected bytes after the module at offset {pos}"

def readByte : Decoder UInt8 := do
  let bytes ← read
  let pos ← get
  if h : pos < bytes.size then
    set (pos + 1); pure bytes[pos]
  else throw s!"[BIN-Layout] the file ends at offset {pos} in the middle of a value"

/-- The error of a value cut off by the end of the file. -/
def endOfFile {α : Type} : Decoder α := do
  throw s!"[BIN-Layout] the file ends at offset {← get} in the middle of a value"

/-- Readers of values of unbounded length (LEB128 numbers, nested regions) take fuel to be total.
Every step consumes at least one byte, so the byte count of the file is always enough: running out of fuel means the file ended. -/
def fileFuel : Decoder Nat := do pure (← read).size

def readUleb : Decoder Nat := do go (← fileFuel) 0 1
where
  go : Nat → Nat → Nat → Decoder Nat
    | 0, _, _ => endOfFile
    | fuel + 1, acc, scale => do
      let b ← readByte
      let acc := acc + (b.toNat % 128) * scale
      if b.toNat < 128 then pure acc else go fuel acc (scale * 128)

def readSleb : Decoder Int := do go (← fileFuel) 0 1
where
  go : Nat → Int → Nat → Decoder Int
    | 0, _, _ => endOfFile
    | fuel + 1, acc, scale => do
      let b ← readByte
      let acc := acc + ((b.toNat % 128 : Nat) : Int) * scale
      if b.toNat < 128 then
        pure (if b.toNat % 128 ≥ 64 then acc - (scale * 128 : Nat) else acc)
      else go fuel acc (scale * 128)

def readFlag : Decoder Bool := do
  match (← readByte) with
  | 0 => pure false
  | 1 => pure true
  | b => throw s!"[BIN-Layout] expected a flag byte 0 or 1, found {b}"

/-- Read `count` values. -/
def readCount {α : Type} (d : Decoder α) : Nat → Decoder (List α)
  | 0 => pure []
  | count + 1 => do let x ← d; let xs ← readCount d count; pure (x :: xs)

def readList {α : Type} (d : Decoder α) : Decoder (List α) := do
  readCount d (← readUleb)

def readString : Decoder String := do
  let bytes ← readList readByte
  match String.fromUTF8? ⟨bytes.toArray⟩ with
  | some s => pure s
  | none => throw "[BIN-Layout] a string is not valid UTF-8"

def readTy : Decoder Ty := do
  match (← readByte) with
  | 0 => do let w ← readUleb; let s ← readFlag; pure (.int w s)
  | 1 => do
    match (← readByte) with
    | 0 => pure (.float .f32)
    | 1 => pure (.float .f64)
    | b => throw s!"[BIN-Layout] unknown float format {b}"
  | 2 => pure .ptr
  | 3 => do pure (.agg (← readUleb))
  | 4 => pure .void
  | 5 => pure .state
  | t => throw s!"[BIN-Layout] unknown type tag {t}"

def readOpcode : Decoder Opcode := do
  let n ← readUleb
  match Opcode.ofId? n with
  | some operation => pure operation
  | none => throw s!"[BIN-Layout] unknown opcode {n}"

def readBinding : Decoder (VarId × Ty) := do
  let v ← readUleb; let t ← readTy; pure (v, t)

mutual
/-- Read a region nested at most `fuel` deep (see `fileFuel`). -/
def readRegionWith : Nat → Decoder Region
  | 0 => endOfFile
  | fuel + 1 => do
    let arguments ← readList readBinding
    let nodes ← readList (readNodeWith fuel)
    let results ← readList readUleb
    pure (.mk arguments nodes results)

def readNodeWith : Nat → Decoder Node
  | 0 => endOfFile
  | fuel + 1 => do
    match (← readByte) with
    | 0 => do
      let operation ← readOpcode
      let ty ← readTy
      let arguments ← readList readUleb
      let immediates ← readList readSleb
      let outputs ← readList readUleb
      pure (.simple operation ty arguments immediates outputs)
    | 1 => do
      let predicate ← readUleb
      let cases ← readList readSleb
      let inputs ← readList readUleb
      let branches ← readList (readRegionWith fuel)
      let outputs ← readList readBinding
      pure (.gamma predicate cases inputs branches outputs)
    | 2 => do
      let inputs ← readList readUleb
      let body ← readRegionWith fuel
      let outputs ← readList readBinding
      pure (.theta inputs body outputs)
    | k => throw s!"[BIN-Layout] unknown node kind {k}"
end

def readRegion : Decoder Region := do readRegionWith (← fileFuel)

def readFunction : Decoder Function := do
  let name ← readString
  let params ← readList readTy
  let result ← readTy
  let body ← (do if (← readFlag) then pure (some (← readRegion)) else pure none)
  pure { name, params, result, body }

def readAgg : Decoder AggDef := do
  let name ← readString
  let fields ← readList readTy
  let flags ← readByte
  if flags > 3 then throw s!"[BIN-Layout] unknown aggregate flags {flags}"
  let align ← readUleb
  pure { name, fields, packed := flags % 2 == 1, union := flags / 2 == 1,
         alignBits := if align == 0 then none else some (align - 1) }

def readGlobal : Decoder Global := do
  let name ← readString
  let ty ← readTy
  let readOnly ← readFlag
  let init ← readList readByte
  pure { name, ty, init, readOnly }

/-- Read exactly the bytes `expected`. -/
def readMagic : List UInt8 → Decoder Unit
  | [] => pure ()
  | expected :: rest => do
    if (← readByte) != expected then throw "[BIN-Layout] not a .bin.doir file (bad magic)"
    readMagic rest

/-- **[BIN-Version] A reader reads exactly its own schema version.**

A file records the schema version it was written in, and a reader rejects every version but its own, naming why, rather than guessing at another version's ids or operands (`[IR-Freeze]`).
Version 1 is rejected, not upgraded: its `ptr_to_int` takes no state, and giving it one means threading a state edge through the region around it, which is a rewrite of the program, not a reading of it.
A version 1 producer re-emits its module as version 2. -/
def checkVersion (version : Nat) : Except String Unit :=
  if version == schemaVersion then pure ()
  else if version == 1 then
    throw "[BIN-Version] schema version 1: its ptr_to_int takes no state and it has no int_to_ptr; this reader reads version 2 only, so re-emit the module"
  else throw s!"[BIN-Version] schema version {version}, but this reader reads version {schemaVersion} only"

/-- Decode a `.bin.doir` file. -/
def decodeModule (bytes : ByteArray) : Except String Module :=
  Decoder.exec (do
    readMagic binMagic
    let v ← readUleb
    match checkVersion v with
    | .ok () => pure ()
    | .error message => throw message
    let types ← readList readAgg
    let globals ← readList readGlobal
    let functions ← readList readFunction
    pure { types, globals, functions }) bytes

/-- Whether decoding an encoded module gives the module back.

`[BIN-RoundTrip]` proves it for every module (`decodeModule_encodeModule`, in `Proofs/Codec`); the checks below and `doir-reference --self-test` run it on representative values and every example module, and the compiler's codec is tested against `decodeModule` on its own output. -/
def roundTrips (m : Module) : Bool :=
  match decodeModule (encodeModule m) with
  | .ok m' => m' == m
  | .error _ => false

#guard (Decoder.exec readUleb ⟨(uleb 624485).toArray⟩).toOption == some 624485
#guard [0, 1, 63, 64, -1, -64, -65, 127, -128, 1000000, -1000000, 2^63, -(2^63)].all
  fun (i : Int) => (Decoder.exec readSleb ⟨(sleb i).toArray⟩).toOption == some i
#guard roundTrips {
  types := [{ name := "pair", fields := [.u8, .ptr], alignBits := some 128 },
            { name := "bits", fields := [.u1], packed := true }],
  globals := [{ name := "msg", ty := .agg 0, init := [104, 105], readOnly := true }],
  functions := [
    { name := "proto", params := [.i64], result := .void },
    { name := "f", params := [.i32], result := .i32, body := some (.mk [(0, .i32), (1, .state)]
      [.simple .iconst .i32 [] [-5] [2],
       .gamma 0 [1, -2] [2, 1]
         [.mk [(10, .i32), (11, .state)] [] [10, 11],
          .mk [(12, .i32), (13, .state)] [.simple .trap .void [] [] [14]] [12, 14],
          .mk [(15, .i32), (16, .state)] [] [15, 16]]
         [(3, .i32), (4, .state)],
       .theta [3] (.mk [(20, .i32)] [.simple .iconst .u1 [] [0] [21]] [21, 20]) [(5, .i32)]]
      [5, 4]) }] }
-- Version 2's opcodes round-trip: `ptr_to_int` and `int_to_ptr` with their state, and `alloca` with a count.
#guard roundTrips {
  functions := [
    { name := "g", params := [.u64], result := .ptr, body := some (.mk [(0, .u64), (1, .state)]
      [.simple .alloca .u32 [0, 1] [0] [2, 3],
       .simple .ptrToInt .u64 [2, 3] [] [4, 5],
       .simple .intToPtr .ptr [4, 5] [] [6, 7]]
      [6, 7]) }] }
-- A version 1 file is rejected for its version, before anything else is read.
#guard match decodeModule ⟨(binMagic ++ uleb 1 ++ [0, 0, 0]).toArray⟩ with
  | .error message => message.startsWith "[BIN-Version] schema version 1"
  | .ok _ => false
#guard (decodeModule ⟨(binMagic ++ uleb 2 ++ [0, 0, 0]).toArray⟩).toOption == some {}

end Doir
