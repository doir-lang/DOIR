import DoirSpecification.«07_Schema»
import EcrsSpecification.«03_File»

/-!
# The `.bin.doir` Wire Layout

A `.bin.doir` file is an entity store in a portable binary layout.
It has two parts, and either may be empty:

- the *store*, which holds a file's program as it was written, every declaration with its attributes (`[E-Declaration]`), so it can be imported (`[BIN-Import]`);
- the *graph*, a module's functions, globals and aggregate types, position-addressed, so it can be run or compiled.

This module defines the layout by an encoder and a decoder; the compiler's codec is generated from the same constants (`[Schema-Single]`), and the reference interpreter reads modules through `decodeModule`, so the compiler and the specification read the same bytes the same way.
-/

namespace Doir
open _root_.Mizu
open _root_.Ecrs (uleb sleb encodeString encodeList encodeFlag Decoder readByte endOfFile fileFuel readUleb readSleb readFlag
  readList readString readMagic)

/-- **[BIN-Layout] The `.bin.doir` layout.**

Numbers, strings, lists and flags are written as the entity store writes them (`[EC-Bytes]`); immediates are signed, and every other integer is not.

```
file     := magic version store types globals functions
magic    := 'D' 'O' 'I' 'R' 'B' 'I' 'N' 0
version  := uleb                      -- schemaVersion
store                                  -- of declarations (`[EC-Layout]`)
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
In the graph every reference is a position — aggregate index, global index, function index, value number — so a decoder needs no symbol table, and the file holds no pointers, sidecars or entity ids of the compiler that wrote it.
Bytes after the last function are an error. -/
def binMagic : List UInt8 := [0x44, 0x4F, 0x49, 0x52, 0x42, 0x49, 0x4E, 0x00]

/-! ## Encoding -/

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

/-- A file with a store of declarations and a graph. -/
def encodeFile (store : Ecrs.Store) (m : Module) : ByteArray :=
  ⟨(binMagic ++ uleb schemaVersion ++ Ecrs.encodeStore store ++ encodeList encodeAgg m.types ++
    encodeList encodeGlobal m.globals ++ encodeList encodeFunction m.functions).toArray⟩

/-! ## Decoding -/

def readTy : Decoder Ty := do
  match (← readByte) with
  | 0 => do pure (.int (← readUleb) (← readFlag))
  | 1 => do
    match (← readByte) with
    | 0 => pure (.float .f32)
    | 1 => pure (.float .f64)
    | b => throw s!"unknown float format {b}"
  | 2 => pure .ptr
  | 3 => do pure (.agg (← readUleb))
  | 4 => pure .void
  | 5 => pure .state
  | t => throw s!"unknown type tag {t}"

def readOpcode : Decoder Opcode := do
  let n ← readUleb
  match Opcode.ofId? n with
  | some operation => pure operation
  | none => throw s!"unknown opcode {n}"

def readBinding : Decoder (VarId × Ty) := do pure ((← readUleb), (← readTy))

mutual
/-- Read a region nested at most `fuel` deep (see `fileFuel`). -/
def readRegionWith : Nat → Decoder Region
  | 0 => endOfFile
  | fuel + 1 => do pure (.mk (← readList readBinding) (← readList (readNodeWith fuel)) (← readList readUleb))

def readNodeWith : Nat → Decoder Node
  | 0 => endOfFile
  | fuel + 1 => do
    match (← readByte) with
    | 0 => pure (.simple (← readOpcode) (← readTy) (← readList readUleb) (← readList readSleb) (← readList readUleb))
    | 1 => pure (.gamma (← readUleb) (← readList readSleb) (← readList readUleb) (← readList (readRegionWith fuel))
        (← readList readBinding))
    | 2 => pure (.theta (← readList readUleb) (← readRegionWith fuel) (← readList readBinding))
    | k => throw s!"unknown node kind {k}"
end

def readRegion : Decoder Region := do readRegionWith (← fileFuel)

def readFunction : Decoder Function := do
  pure { name := ← readString, params := ← readList readTy, result := ← readTy,
         body := ← (do if (← readFlag) then pure (some (← readRegion)) else pure none) }

def readAgg : Decoder AggDef := do
  let name ← readString
  let fields ← readList readTy
  let flags ← readByte
  if flags > 3 then throw s!"unknown aggregate flags {flags}"
  let align ← readUleb
  pure { name, fields, packed := flags % 2 == 1, union := flags / 2 == 1,
         alignBits := if align == 0 then none else some (align - 1) }

def readGlobal : Decoder Global := do
  pure { name := ← readString, ty := ← readTy, readOnly := ← readFlag, init := ← readList readByte }

/-- **[BIN-Version] A reader reads exactly its own schema version.**

A file records the schema version it was written in, and a reader rejects every version but its own, naming why, rather than guessing at another version's ids or operands (`[IR-Freeze]`).
Version 1 had no `int_to_ptr`, and version 2 no store; a producer writes its file again. -/
def checkVersion (version : Nat) : Except String Unit :=
  if version == schemaVersion then pure ()
  else throw s!"[BIN-Version] schema version {version}, but this reader reads version {schemaVersion} only, so write the file again"

/-- Decode a `.bin.doir` file: its store, over the core attributes' own numbers, and its graph. -/
def decodeFile (bytes : ByteArray) : Except String (Ecrs.Store × Module) :=
  Except.mapError (fun message => if message.startsWith "[" then message else s!"[BIN-Layout] {message}") <| Decoder.exec (do
    readMagic binMagic
    let v ← readUleb
    match checkVersion v with
    | .ok () => pure ()
    | .error message => throw message
    let store ← match Ecrs.Store.append { schema := coreAttributes } (← Ecrs.readStore) with
      | .ok store => pure store
      | .error message => throw message
    pure (store, { types := ← readList readAgg, globals := ← readList readGlobal, functions := ← readList readFunction })) bytes

def encodeModule (m : Module) : ByteArray := encodeFile {} m
def decodeModule (bytes : ByteArray) : Except String Module := (·.2) <$> decodeFile bytes

/-- Whether decoding an encoded module gives the module back.

`[BIN-RoundTrip]`: the checks below and `doir-reference --self-test` run it on representative values and every example module, and the compiler's codec is tested against `decodeModule` on its own output. -/
def roundTrips (m : Module) : Bool :=
  match decodeModule (encodeModule m) with
  | .ok m' => m' == m
  | .error _ => false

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
-- The opcodes version 2 added round-trip: `ptr_to_int` and `int_to_ptr` with their state, and `alloca` with a count.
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
#guard (decodeModule ⟨(binMagic ++ uleb schemaVersion ++ [0, 0, 0, 0, 0, 0, 0]).toArray⟩).toOption == some {}

end Doir
