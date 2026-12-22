/-!
# The DOIR v2 Core Specification

> **Guiding Principle:** DOIR is a tiny, data-oriented compiler core where targets, ABIs, object formats, debug info, runtimes, frontends, borrow checking, and even `-O2` are all just imported libraries.

This document is generated from the literate Lean 4 sources in `specification/DoirSpecification/*.lean` by `render-specification`.
The Lean sources are the specification: every rule below is either an executable Lean definition, a theorem Lean has checked, or, where marked *prose-only*, a rule that has not been formalized yet.
When this text and the Lean definitions disagree, the Lean definitions win and the text is a bug.

## How to read this specification

Every rule carries a tag in square brackets, such as `[N-Wrap]` or `[RV-Scope]`.
A tag names one rule, and it is the key of the conformance corpus: each rule has at least one corpus case that it alone decides, named `<Tag>.<case>.accept.ir.doir` or `<Tag>.<case>.reject.ir.doir`.
Changing a rule means changing the corpus entries its tag names.

A rule is stated three ways, in this order:

1. a heading with its tag and a one-line summary;
2. a plain-English explanation of what the rule says and why it exists;
3. the Lean definition or theorem that *is* the rule, shown as a `lean` code block.

`lake exe doir-reference` is this specification compiled: it reads a `.ir.doir` program (or a `.bin.doir` graph), checks it, and runs it under `09_Semantics`, or on Mizu (`[M-Run]`); it is the differential oracle for both DOIR v2 execution engines.
The tools in `tools/specification` render this document (`render-specification`), write the compiler's tables (`emit-schema`, `[Schema-Single]`), check the grammars (`grammar-check`) and run the gate (`specification-gate`).
-/

namespace Doir

/-! ## The guiding tenets

DOIR stays **small, simple, and fast** by holding to six tenets:

1. **One entity store.**
   If something is stored — syntax, bindings, types, attributes, effects, diagnostics, or lowered IR — it lives in the shared entity-component store as plain-data components keyed by entity id (`[AT-Core]`).
2. **Libraries over compiler forks.**
   Targets, ABIs, object formats, OS layers, manglers, frontends, the borrow checker and optimization pipelines are ordinary DOIR libraries, composed through levels and bound passes.
   The same holds for configuration: DOIR is configured by DOIR code, not by command-line flags.
   There is no separate build script: all DOIR is a script that says how to compile a program, and choosing targets, passes and outputs is ordinary comptime code in it.
   `bin/doir` takes source files and bare-word modes (`doir check`, `doir lsp`); its only other input is `-D"name : type = value"`, a declaration appended to the builtin block that the program can read.
   A frontend may offer its language's customary driver, as Creek offers gcc's options so that C build systems can use it unchanged, but the driver only translates those options into the same `compiler.build` calls; it never becomes a second configuration mechanism.
   Any frontend's language can make those calls: a Creek project says how it is built in its own comptime code, instead of in a separate build system.
   A project may keep them in a file of their own, such as `build.doir` or `build.ck`, but such a file is an ordinary program.
3. **DOIR unifies frontends; frontends are thin.**
   Machinery that more than one language needs — name lookup, overload resolution, operators, method-call syntax, conversions, diagnostics — is a DOIR utility, written once and shared.
   A frontend is as small a wrapper over those utilities as possible: it translates its syntax, and where its language differs (C++ ranks conversions differently from Creek, say) it hands DOIR that policy as data or as DOIR comptime code, rather than implementing the mechanism itself.
   A feature never leaves DOIR by being moved into a frontend; if its DOIR design is wrong, the design is fixed.
4. **Minimal syntax.**
   Control flow, modifiers and attributes are calls, not special syntax.
   As much of DOIR as possible is a value-returning expression (`[X-Value]`).
5. **No hidden magic.**
   Comptime-to-runtime crossings, memory effects and heap allocations are explicit.
   Nothing runs that the program did not write.
6. **One-to-one architecture emitters.**
   Backend libraries map directly onto hardware instructions and serve as DOIR's inline assembly.

## Values, bindings and registers

```
┌─────────────────────────────────────────────────────────────────────────┐
│                    DOIR Value & Register Architecture                   │
│                                                                         │
│  [ Surface .doir / Creek ]                                              │
│   Declaration  x : T = expr        (an expression; blocks are values)   │
│          │                                                              │
│          ▼ staged (comptime folds, runtime remains)                     │
│  [ DOIR IR .ir.doir / .bin.doir ]                                       │
│   SSA value %x  ◄──── region input/output (values crossing γ and θ)     │
│          │                                                              │
│  ────────┼────────────────────────────────────────────────────────────  │
│  [ Backend ]                                                            │
│          ▼ assigned to                                                  │
│   Virtual register  ──►  Physical register / spill slot                 │
└─────────────────────────────────────────────────────────────────────────┘
```

A **binding** is a named value in surface DOIR; it may be known at compile time (*comptime*) or only at runtime.
Staging folds the comptime bindings away and leaves an **IR value** for each runtime one.
IR values are single static assignment: each is defined by exactly one node output or region argument and never changes.
A backend then assigns each IR value a virtual register and finally a physical register or spill slot.
-/

/-! ## Three tiers of source

DOIR has one language family with three spellings, one per tier.
The names are fixed; there is no `.doirp` and no "DOIR+".
-/

/-- **[X-Tier] The three DOIR file kinds.**

- `.doir` is **DOIR**, the human-authored surface language: expressions, inline literals, nested calls, blocks as values.
  Embedded as `language "doir"`, language-server id `doir`.
  Its bootstrap frontend is `frontends/doir_surface.ir.doir`.
  Its sugar is its translation to DOIR IR (`03_Surface`).
- `.ir.doir` is **DOIR IR**: the eight declaration forms (`[F-Forms]`) with nothing nested (`[WF-Arg]`), which this specification defines and `02_Parse` reads.
  Embedded as `language "doir-ir"`, language-server id `doir-ir`.
  Its `std`-level code is an RVSDG (`[X-Lower]`).
- `.bin.doir` is a **serialized binary module** with no sidecar files.
  It is the entity store written out: every entity with its components, its name among them (`[AT-Core]`).
  In this revision its layout (`[BIN-Layout]`) covers one part of that, the graph form of `std`-level code.

Surface DOIR lowers to DOIR IR, and DOIR IR to its graph. -/
inductive SourceKind where
  /-- Surface DOIR (`.doir`). -/
  | surface
  /-- DOIR IR text (`.ir.doir`). -/
  | ir
  /-- Binary DOIR module (`.bin.doir`). -/
  | binary
  deriving DecidableEq, Repr

/-- The reserved suffixes, longest first. -/
def SourceKind.suffixes : List (String × SourceKind) :=
  [(".bin.doir", .binary), (".ir.doir", .ir), (".doir", .surface)]

/-- **[X-Suffix] Dispatch by longest reserved suffix.**

A path is classified by the longest reserved suffix it ends with, so `a.bin.doir` is a binary module, never a surface file named `a.bin`.
A path with no reserved suffix is not a DOIR file; it belongs to whatever frontend a build binds to its extension.

Classifying by the longest suffix makes the tiers collision-free: cache keys built from `(stem, kind)` never confuse `m.ir.doir` with `m.doir`. -/
def SourceKind.ofPath (path : String) : Option SourceKind :=
  (SourceKind.suffixes.find? (fun entry => path.endsWith entry.1)).map (·.2)

/-- The stem of a path: the path without its reserved suffix. -/
def SourceKind.stem (path : String) : String :=
  match SourceKind.suffixes.find? (fun entry => path.endsWith entry.1) with
  | some (suffix, _) => String.ofList (path.toList.take (path.length - suffix.length))
  | none => path

#guard SourceKind.ofPath "lib/std.bin.doir" == some .binary
#guard SourceKind.ofPath "frontends/doir_surface.ir.doir" == some .ir
#guard SourceKind.ofPath "main.doir" == some .surface
#guard SourceKind.ofPath "main.ck" == none
#guard SourceKind.stem "lib/std.bin.doir" == "lib/std"
#guard SourceKind.stem "a.ir.doir" == "a"

/-! ## Everything is an expression

The surface language is expression-oriented, because every construct that yields a value lets a program say what it means without inventing a temporary name for it.
-/

/-- **[X-Value] As much of DOIR as possible is a value-returning expression.**

*Prose-only in this revision; formalized when the surface grammar is specified.*

- A block `{ ... }` is an expression whose value is its `compiler.block_result`.
- `std.if(c, t, f)` is an expression whose value is the value of the branch taken.
- Every loop (`B-Loop`) is an expression: a loop whose body yields `void` has type `void`; a loop with a comptime trip count `n` whose body yields `τ` has type `array(τ, n)`; `std.collect_while` / `std.collect_for` build a heap buffer and fail fast, freeing what they allocated, when an allocation is refused.
- `std.jump_table` and the modifier calls are expressions too.

DOIR IR keeps this shape, and its graph makes it explicit: a block's value is a region result, `std.if` is a γ node whose outputs are the values that meet at the join, and a loop is a θ node (`[X-Lower]`, `[B-If]`, `[B-Loop]`).
Labels and jumps are Level 0, for backends (`[B-Label]`). -/
def expressionOriented : Bool := true

/-! ## The levels

What every level needs whether or not it speaks `std` — a body's end, stages, inlining, types, packs, locations and the machine tier — is spelled `compiler.*`, once, with no `std` wrapper (`[STD-Compiler]`); the words a line is written with (`type`, `block`, `namespace`, `alias`, `pack`, `void`, `nothing`) are unqualified and may not be names (`[WF-Marker]`).

The surface syntax is formalized as its translation to `.ir.doir` (`03_Surface`), and the machine tier as `10_Machine`, whose Mizu code refines `09_Semantics` on every accepted worked program (`[M-Refine]`).
What this specification leaves to other documents is what it says it does not define: `language` blocks (`[I-Language]`), the parts of `std` above the core (`[STD-Prim]`), and each target's own backend.
-/

end Doir
