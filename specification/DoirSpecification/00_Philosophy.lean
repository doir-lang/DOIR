/-!
# The DOIR v2 Core Specification

> **Guiding Principle:** DOIR is a tiny, data-oriented compiler core where targets, ABIs, object formats, debug info, runtimes, frontends, borrow checking, and even `-O2` are all just imported libraries.

This document is generated from the literate Lean 4 sources in `specification/DoirSpecification/*.lean` by `lake exe render-specification`.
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

The executables built from these sources are part of the specification too:

| Executable | What it is |
| --- | --- |
| `lake exe emit-schema` | Writes `generated/ir_schema.h`, the opcode, type-tag, attribute and `.bin.doir` tables the compiler is built from (`[Schema-Single]`). |
| `lake exe doir-reference` | Reads a `.ir.doir` program (or a `.bin.doir` graph), checks it, and runs it under the operational semantics of `09_Semantics` (or, with `--engine machine` or `--engine mizu`, on the machine tier or Lean Mizu); the differential oracle for both DOIR v2 execution engines. |
| `lake exe borrow-reference` | Runs the reference borrow checker of `14_Borrow` over borrow facts; the differential oracle for `std/borrow`. |
| `lake exe render-specification` | Writes this document from the Lean sources; `--check` fails when it is stale. |

## What changed from DOIR v1

This specification replaces `DOIRprototype/DOIR/doir.specification.md`.
It keeps that document's ideas and drops its contradictions.
The main differences:

- **The language is still eight declaration forms, over a common language.**
  Every line is one of the eight forms of v1 (`[F-Forms]`); control flow, arithmetic and memory are calls.
  `std` is the common language every frontend is expected, but not required, to speak and every backend implements (`[STD-Prim]`).
- **`std`-level code is an [RVSDG](https://doi.org/10.1145/3391902).**
  Its blocks are closed regions, `std.if` is a γ node, `std.while` a θ node, and an explicit state edge orders every effect (`[X-Lower]`, `[RV-State]`).
  Values cross control flow as region inputs and outputs, never through `share_register` pinning.
  Passes, `doir-tv` and the reference interpreter work on this graph.
- **Backends are DOIR and map one-to-one onto assembly.**
  A backend defines `std`'s functions in its own instructions, and lowering splices those definitions in (β-reduction), so labels, jumps and registers belong to Level 0.
  `10_Machine` formalizes its machine tier: machine code, its run, and instruction selection from the graph (`[M-Run]`, `[M-Select]`, `[T-Machine]`).
- **Every integer operation is defined or traps deterministically.**
  Division by zero traps, the most negative value divided by −1 wraps, and shift amounts are taken modulo the width (`[N-Div]`, `[N-Shift]`).
  The only undefined behaviour left is in memory (`[MEM-UB]`).
- **Two execution engines, not eight.**
  Mizu, DOIR's abstract machine, run by a tail-call-threaded interpreter, and a native x86-64 backend must both refine `09_Semantics` (`[H-Det]`, `[Refine]`).
  Mizu is specified in Lean in its own package (`mizu/specification`), which also holds the numeric rules and the memory model.
  `libffi` is gone.
- **Aggregates are nominal.**
  A declared aggregate type is its own type; pointers, arrays, vectors and function types stay structural (`[S-Nominal]`).
- **Overload sets stay, simplified, and move out of the core.**
  The core keeps one general rule, the call hook: if a function entity carries a call-hook attribute, calling it runs the hook at comptime with the callee, the argument bindings and the destination type, and the hook returns the function to call.
  A call to a function without a hook is the ordinary direct call, and costs one attribute check.
  Overload sets are a `std` library on that hook: every function is an overload set of one, so there is no separate overload-set type and no `create_overload_set`; `std.functions.add_overload(f, g)` attaches the hook to `f` and records `g` as a member of `f`'s set, as a relation.
  Resolution is DOIR code over the frozen set: a member is viable when `[D-Deduce]` and type equivalence accept the arguments, both exposed as comptime queries, and ranking is policy, which a frontend may replace (tenet 3).
  Taking the address of a set with more than one member is ambiguous unless the destination's function-pointer type selects exactly one member, which is why the hook sees the destination type.
  v1's `[TF-Overload]` also resolved a call by where it sat; v2 does not.
  The same hook later serves operators and method-call syntax.
  Nothing below `std` may use overloads, and the library reports "no viable member" and "ambiguous call" through the diagnostics API.
  The rules are not yet specified.
- **Dropped:** `FP-Bind`, the `<"file":line:column>` source annotation syntax and the `inline`/`flatten` call modifiers of `.ir.doir`, in-session entity renumbering (`E-Remap`), `.doirp`, and the `"DOIR+"` name.
-/

namespace Doir

/-! ## The guiding tenets

DOIR stays **small, simple, and fast** by holding to six tenets:

1. **One entity store.**
   If something is stored — syntax, bindings, types, attributes, effects, diagnostics, or lowered IR — it lives in the shared entity-component store as plain-data components keyed by entity id (`[AT-Core]`).
2. **Libraries over compiler forks.**
   Targets, ABIs, object formats, OS layers, manglers, frontends, the borrow checker and optimization pipelines are ordinary DOIR libraries, composed through levels and bound passes.
   The same holds for configuration: DOIR is configured by DOIR code, in the build script, not by command-line flags.
   `bin/doir` takes source files and bare-word modes (`doir check`, `doir lsp`); its only other input is `-D"name : type = value"`, a declaration appended to the builtin block that the script can read.
   A frontend may offer its language's customary driver, as Creek offers gcc's options so that C build systems can use it unchanged, but the driver only translates those options into the same build-script settings; it never becomes a second configuration mechanism.
   The build script itself may be written in any frontend's language: a Creek project can use a `build.ck` whose comptime code calls the same `compiler.build` API a `build.doir` does, instead of a separate build system.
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
  *Its sugar is not formalized in this revision.*
- `.ir.doir` is **DOIR IR**: the eight declaration forms (`[F-Forms]`) with nothing nested (`[WF-Arg]`), which this specification defines and `02_Parse` reads.
  Embedded as `language "doir-ir"`, language-server id `doir-ir`.
  Its `std`-level code is an RVSDG (`[X-Lower]`).
- `.bin.doir` is a **serialized binary module** with no sidecar files.
  In this revision its layout (`[BIN-Layout]`) serializes the graph form of `std`-level code.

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

/-! ## Rules carried over from DOIR v1

These rules keep their v1 meaning and are formalized in `05_Lower`, each with worked programs in `06_Programs`: staging (`[C-Constant]`, `[C-Call]` folding on the reference interpreter, `[C-Interpret]`, `[C-Splice]`, `[C-ToRuntime]`, strict `[WF-ToRuntime]` in `.ir.doir`), `[C-Specialize]` instances, the `comptime` parameter qualifier (`[C-Comptime]`), `[D-Deduce]` forward and from the destination, `[D-Return]`, `[D-Assert]`, `[F-Default]`, `[F-Pack]` with `[F-Forward]`, block splicing and `[C-Inline]`, `std.for` and array-collecting loops (`[B-Loop]`), CFG-aware `[V-Move]`, local types and functions (`[X-Local]`), scripts (`[L-Entry]`), deferred blocks (`[B-Defer]`), heap-collecting loops with the finished flag in the buffer pointer (`[B-Collect]`, over the reference heap `[OS-Heap]` of `09_Semantics`), and prototypes bound by the program's own definitions (`[I-Extern]`).

`.ir.doir` spells `compiler.calls.inline(f, x)` and `compiler.calls.flatten(f, x)` instead of the v1 `inline`/`flatten` keywords; surface `.doir` keeps the keywords as sugar.
Source locations are attributes: textual `.ir.doir` sets one with `compiler.meta.set_location(file, line, column)` (`[X-Location]`).
The v1 annotation `<"file":line:column>` is not DOIR IR; surface `.doir` keeps it as sugar for that call (`[S-Location]`, `03_Surface`).

What every level needs whether or not it speaks `std` — a body's end, stages, inlining, types, packs, locations and the machine tier — is spelled `compiler.*`, once, with no `std` wrapper (`[STD-Compiler]`); the words a line is written with (`type`, `block`, `namespace`, `alias`, `pack`, `void`, `nothing`) are unqualified and may not be names (`[WF-Marker]`).

The surface syntax is formalized as its translation to `.ir.doir` (`03_Surface`), and the machine tier as `10_Machine`, whose machine engine runs in lockstep with `09_Semantics` on every accepted worked program (`[M-Refine]`).
What this specification leaves to other documents is what it says it does not define: `language` blocks (`[I-Language]`), the parts of `std` above the core (`[STD-Prim]`), and each target's own backend.
-/

end Doir
