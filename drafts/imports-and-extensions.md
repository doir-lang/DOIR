# Draft: imports and the extension interface

Status, 2026-12-22: Part 1 is implemented, and its rules are in the specification (`11_Files` and `05_Lower`), which wins where the two differ.
Part 2 is an outline, and nothing of it is in the specification yet.
"v1" is the rule of the same tag in `DOIRprototype/DOIR/doir.spec.md`.

## Decisions to make

| | Question | Recommendation |
| --- | --- | --- |
| D1 | Does an import spill its names into the scope around it, or give a namespace? | A namespace; an unnamed one, `_`, spills |
| D2 | Is it spelled `std.import` or `compiler.import`? | `compiler.import`, the only spelling |
| D3 | Is v1's `compiler.paste_file` kept? | **Decided: yes**, as `compiler.paste` |
| D4 | Is a file loaded once per build, or once per level that imports it? | Once per build |
| D5 | Where may the edges between levels be written? | In any file, about levels that file can name |
| D6 | Are passes and checks named by strings or given as functions? | As functions |
| D7 | Does the language have library-defined queries? | Yes: a marked pure function that may own attributes |
| D8 | What does a pass rewrite, declarations or the graph? | The graph; frontends build declarations |
| D9 | Do closures belong in the core? | No: a `std` library, `std.closures`, over the call hook and the declaration builder |
| D10 | Does the specification define the entity store? | Its meaning, as a map from component and entity to plain data; not its pages, pools or speed |

D1, D5 and D8 shape everything else, so they are the ones to argue with first.

---

## Part 1: imports

### The idea

An import is one more way to write the block of a namespace.

```
geometry_path : std.byte_pointer = "geometry.doir"
geometry : namespace = compiler.import(geometry_path)

main : (n: std.u64) -> std.u64 => geometry.double(n)
```

`geometry` is a namespace whose members are what `geometry.doir` exports.
Everything else about it follows from rules namespaces already have: qualified lookup (`[R-Qual]`), reopening (`[R-Merge]`), and prototypes that bind to a definition of the same path (`[I-Extern]`).
There is no new syntax.

### Rules

These are the rules as they were agreed; the specification words them more exactly.

**[I-Import] An import is a namespace of a finished file.**
`n : namespace = compiler.import(p)` opens namespace `n` with one alias for each declaration the file `p` exports at its root.

- The file is finished first: it is read, checked and its compile-time code run as if it were a program of its own, so it cannot see who imports it.
- The importer cannot change it: a type modifier on an imported type is refused (`[M-Freeze]`).
- An import is a declaration of a namespace's own level, never a line of a function body.
- Lookup does not depend on which line the import is on, as for every other declaration at that level.

**[I-Path] The path names one file.**
`p` is a name bound to a string literal, found by lookup alone, so every file of a build is known before anything is evaluated.

- It is relative to the file that contains the import.
- Two spellings of one file, such as `a.doir` and `lib/../a.doir`, are the same file.
- The suffix says how to read it (`[X-Suffix]`); a suffix no frontend is bound to is an error that names the suffix.
- A file that does not exist is an error at the import.

**[I-Once] A file is loaded once.**
Every import of a file gives aliases to the same declarations, so a type reached along two routes is one type.
Compile-time code at the file's root runs once.

**[I-Export] Only exported declarations are visible.**
A declaration is visible to importers when it is written `export`, or is inside an exported namespace and nothing between them is written `unexport` (v1's `internal`).
An explicit `export` inside an `unexport` namespace is visible again.
A namespace on the way to an exported declaration may be named in a path, but its other members stay hidden, and naming one is an error that says it is not exported.
This one rule replaces v1's `[I-Export]`, `[I-ExportNS]` and `[I-ExportPath]`.

**[I-Merge] Several files may fill one namespace.**
Namespaces may be reopened, and an import is an opening:

```
shapes : namespace = compiler.import(circle_path)
shapes : namespace = compiler.import(square_path)
```

- Two aliases to the same declaration are not a clash, so importing a file twice into one namespace changes nothing.
- A prototype in one opening binds to a definition in another, with the same signature (`[I-Extern]`).
- Any other repeated name is `[WF-Unique]`, reported with both files.
- Nested namespaces merge the same way, recursively.

**[R-Open] An unnamed namespace opens into the scope around it.**
`_ : namespace = X` makes the members of `X` findable in the enclosing scope without a prefix.
`X` is any of the three things that can fill a namespace: a block, an import, or the name of another namespace.

- A name declared in the scope itself wins over an opened one, in a nested namespace too, so opening adds only what is missing.
- An opened name wins over one from a scope further out.
- A name two openings both give is an error only where it is used, and not if both mean the same declaration.
- If two openings both give a namespace of that name, a path through it looks in both.
- An opening adds nothing to the scope's own members: importers do not see the names unless it is written `export _ : namespace = X`.

**[I-Default] A definition supplies a prototype, whichever of them is imported.**
A prototype is the definition written in the same place, and when there is none, the one opened there.

- It does not matter whether the prototype or the definition is the opened one.
  A file that opens a file of declarations and defines them defines them for everyone, as a C source does with its header.
- Two opened definitions for one prototype are an error, and so are two files that each define one prototype.
- An exported definition of the file the build runs also supplies a prototype of the same symbol anywhere in the build, as a linker would.

**[I-ThisFile] `here : alias = compiler.this_file()` names the root namespace of the file it is written in.**
`here.x` reaches a declaration of the root that a nearer `x` hides.
In a pasted file it is the root of the file that pastes it.

Unnamed namespaces exist so that languages whose imports spill can be written directly:

| Language | DOIR |
| --- | --- |
| C++ `import shapes;` | `_ : namespace = compiler.import(shapes_path)` |
| C++ `export import shapes;` | `export _ : namespace = compiler.import(shapes_path)` |
| C++ `using namespace shapes;` at file level | `_ : namespace = shapes` |
| C++ `using shapes::area;` | `area : alias = shapes.area` |
| C++ `namespace s = shapes;` | `s : alias = shapes` |
| Python `from shapes import *` | `_ : namespace = compiler.import(shapes_path)` |
| C `#include "shapes.h"` | no import: the preprocessor pastes text, so the declarations are the file's own |

Two parts of C++ do not map directly.

- **`using namespace` inside a nested scope.**
  C++ treats the names as if declared in the nearest namespace enclosing both sides, so a name in between hides them, where `[R-Open]` would let them win.
- **The same function name from several openings.**
  C++ makes them one overload set, where `[R-Open]` reports an ambiguity.

Both need the shared lookup to take a policy from the frontend, as `00_Philosophy` tenet 3 says it should: the lookup returns every candidate with the scope it came from, and the frontend's policy ranks them.
Argument-dependent lookup is the same kind of policy.
This belongs with the call hook in Part 2.

**[I-Paste] Pasting a file writes its declarations here.**
`_ : _ = compiler.paste(p)` means what the file's declarations would mean written on that line.

- They belong to the file that pastes them: they see its names and are seen by them, `unexport` ones included, and either may modify the other.
- Their symbols are their paths where they are pasted.
- Pasting one file twice into one scope declares its names twice (`[WF-Unique]`).
- Pasting makes a new copy each time, so a type pasted into two namespaces is two types; `[I-Once]` is about imports only.
- The path follows `[I-Path]`, and paths inside the pasted file are relative to that file.
- A file that pastes itself, through others or directly, is an error (`[Q-Cycle]`).

Import a file that stands on its own; paste one that is a piece of something larger, such as one layer of a target or one part of `std`.

**[I-Cycle] Files do not import each other in a circle.**
Each would have to be finished before the other, so it is an error that lists the files on the circle (`[Q-Cycle]`).

**[I-Symbol] Files do not share symbol names by accident.**
A declaration's symbol is its path in its own file.
Only what the build's root file exports, its re-exports included, is visible to a linker under that name; every other symbol is local, so two files may each have a private `helper`.
A prototype that nothing in the build defines keeps its name and is left to the linker.

### What needs no rule

- **Re-export** is `export geometry : namespace = compiler.import(geometry_path)`.
- **A short name for one declaration** is an alias: `double : alias = geometry.double`.
- **A prelude** is not needed: `std` is found through the level below (Part 2), not through an import.

### Changes from v1, and why

- **Names no longer spill into the importer unless it asks (D1).**
  With a named import, a reader can see where every name comes from, and a library can add an export without breaking its users.
  v1 reported every collision at the import; `[R-Open]` reports one only where the name is used.
  `STYLE.md` already asks this of Creek code.
  The cost is that `fp.pointer` and `fp.dynarray` need a file that opens `fp` and imports both.
- **Importing has one spelling (D2).**
  `[STD-Compiler]` already says that a name code without `std` needs belongs to `compiler`, so levels below `std` can now import as well as paste.
- **`compiler.paste_file` is now `compiler.paste` (D3)**, to match `compiler.import`.
- **A file is loaded once, not once per level (D4).**
  v1 copied a file for each level that imported it, so one source type could be two types.
  When a file's compile-time answers depend on the target, they are kept per target instead, as v1's `[T-Split]` does for shared levels.

### Programs that test it

They are the folders of `tests/programs`, one program each, whose `main.doir` or `main.ir.doir` holds the verdict.

### How a target supplies `std`

A target defines `std.integer.add`, and it binds to `std`'s prototype because their symbols match (`[I-Extern]`).
That holds however `std` is split over files, as long as the pieces are pasted:

```
std : namespace = {
    integer : namespace = {
        _ : _ = compiler.paste(integer_path)
    }
}
```

The symbol of `add` is `std.integer.add`.
Had `integer.doir` been imported, it would be `add`, and nothing would match.

### How a target uses `std.emulated`

A target defines the operations it has and wants software versions of the rest.
Three files do it:

```
// declarations.doir: what `integer` has, with no definitions
export add : (left: std.u64, right: std.u64) -> std.u64
export multiply : (left: std.u64, right: std.u64) -> std.u64

// emulated.doir: a version of everything that can be written with the rest
declarations_path : std.byte_pointer = "declarations.doir"
wanted : namespace = compiler.import(declarations_path)
export integer : namespace = {
    multiply : (left: std.u64, right: std.u64) -> std.u64 = { … wanted.add(…) … }
}

// target.doir
_ : namespace = compiler.import(emulated_path)
integer : namespace = compiler.import(declarations_path)
integer : namespace = {
    add : (left: std.u64, right: std.u64) -> std.u64 => …
}
```

- `integer.add` is the target's, since an own name wins over an opened one.
- `integer.multiply` is only declared, so the opened definition supplies it.
- An imported file cannot see its importer, so `emulated.doir` cannot name the target's `add`.
  It calls the declaration, and that is the target's definition, because a prototype has one definition in the build.
- An operation neither file defines stays a prototype and is left to the linker.

`I-Default.only_what_is_missing` in the corpus is this example.
A real `std.emulated` pastes nothing and names no target, so every target shares it.

### Left open

- **A real target layer.**
  `std`'s primitives are still built into the core (`[STD-Prim]`), so a target cannot yet supply `std.integer.add` this way; that comes with levels (Part 2).
- **Short names inside `std`.**
  Its source writes `std.integer.add` in full even inside `std.integer`, because the core's functions have no declarations to look up.

### Importing a `.bin.doir`

*Done:* `14_Entities` says how a program's lines are entities, `12_Codec` that the file is those entities as a written store with the graph after them, and `11_Files` reads one where it reads source.

- **[BIN-Import] Importing the binary is importing the source:** a program means the same whether it imports `a.ir.doir` or the `a.bin.doir` made from it.
  The corpus checks this for every program of several files.
- A generic function has no graph until it is used, so the lines are what an importer reads; the graph is there for engines that only run the file.

---

## Part 2: the extension interface (outline)

### What it is for

Targets, passes, checks, frontends and overload sets are libraries.
This part says what such a library may read, what it may build, when it runs, and what it must preserve.
Memory layout, and how an engine keeps and updates answers, are not described.

### The pieces

| Piece | What it gives | Used by |
| --- | --- | --- |
| Entities and attributes | Read a declaration or graph node, attach facts to it | everything |
| `compiler.compiles` | Ask whether a block is valid | generic libraries |
| Queries | Work out a fact once, keep it, and share it between libraries | analyses, checks, passes |
| Call hook | Choose which function a call means | overload sets, operators, method-call syntax |
| Declaration builder | Write DOIR without text | frontends |
| Graph builder | Rewrite the graph | passes |
| Levels and edges | Say what lowers onto what, through which passes | any file |

### 1. Entities and attributes

*Done* (`[AT-Get]`, `[AT-Set]`, `[AT-Library]`, `[AT-Type]`, `[AT-Derived]`, `[C-Service]`).
A declaration takes attributes only from the `_` lines of its own file, which run before any function is translated.

- `compiler.entity` is a compile-time handle to a declaration, type, graph node or region.
  It never becomes a runtime value (`[C-Type]`), and handles can be compared only for equality.
- `compiler.attributes.{has, get, set}` read and write one attribute of one entity.
  The core attributes and their ids already exist (`[AT-Core]`); a library's own attribute is an aggregate type.
- `compiler.attributes.{count, at}` list the entities that carry an attribute, in source order, so results never depend on how entities are numbered.
- Reflection is not a separate feature.
  Fields, parameters, sizes and names are attributes, and `std` wraps them in friendlier functions.
- **When it is legal:** code reads its own file as it stands at that line, and anything imported or lower only once finished.
  It writes only to what is not finished.

**The store (D10).**

- The specification says what the store means: a finite map from a component and an entity to a payload of plain data, whose fields the schema gives.
  It is a library of its own, libECRS on branch `V2`, which knows nothing of DOIR (`[EC-Store]`).
  Reading, attaching and removing are operations on that map, and going through a component's entities is in entity order, so every engine answers alike.
- Pages, pools, handles and layout in memory are the compiler's business, and tests compare it with the map.
- Attributes, queries, the builder and `.bin.doir` all need this same map, so it came first; *done.*
- Waiting until DOIR can be translated to Lean would leave Phase 1's store and file format with nothing to be checked against, and a specification translated from the implementation repeats its mistakes.
  That translation has another use: proving that the real store behaves as the map.

### 2. `compiler.compiles(block)`

*Done* (`[C-Compiles]`).

- It is 1 when the block would be accepted here and 0 otherwise, and leaves no trace either way.
- In Lean this is little more than running the lowering of the block and discarding the result, because errors are already ordinary values there.

### 3. The call hook

*Done* (`[C-Hook]`), with `std.overloads` in `std/standard.overloads.doir` as its library.
The hook of an aggregate type says what calling a value of it means.
The name lookup below is not needed yet: a frontend that builds declarations (`[IR-Build]`) names them by entity, so its scoping is its own business.

- This is the design agreed on 2026-12-20: the core has the hook, and overload sets are a `std` library over it.
- A function may carry a hook, which runs at compile time with the callee, the arguments and the wanted result type, and returns the function to call.
- The answer then goes through the ordinary rules, so a hook can choose a call but never make a wrong one legal.
- Name lookup needs the same treatment for frontends whose scoping differs (`[R-Open]`): it hands the policy every candidate and the scope each came from.
- A hook that returns nothing is an error, and the hook writes the diagnostic.

### 4. The declaration builder

*Done* (`[IR-Build]`, `[I-Language]`).
The core has only `compiler.entities.{create, declare}`; the forms are `std.builder`, in `std/standard.builder.doir`, written over `compiler.attributes`.
A frontend takes the text and the namespace to build into, is named by `compiler.languages.add`, and serves `language` blocks and imports by suffix.
A function's body may build only what has no name, so no name's existence depends on which function is translated first.

- `compiler.builder` makes the eight declaration forms, taking entities instead of names, so what a frontend has resolved is not looked up again.
- **[IR-Build] Building is writing.**
  A program made with the builder means what the same program written as `.ir.doir` means, and is checked by the same rules.
  This gives frontends a meaning without a second semantics.
- **A frontend** is a function from source text and a target namespace to declarations, bound to a language name and file suffixes.
  It serves both `language "name" """…"""` and an import with that suffix.
- `compiler.diagnostics.report` attaches an error to a source location, and any error means the program is rejected.

### 5. The graph builder and passes

- A pass is a compile-time function that rewrites the functions of one level, through builder calls on graph nodes and regions.
- **[L-Pass] What a pass must keep.**
  - The result is well formed (`[WF-Module]`), checked after every pass.
  - Running the result refines running the original (`[Refine]`).
- The second cannot be checked in general, but it can be tested: run every worked program with and without the pass, and compare them with the `refines` function the specification already has.
  That makes `doir-reference` an oracle for optimizers, not just engines.
- A pass that adds only attributes, such as the borrow checker or a coverage marker, passes trivially.

### 6. Queries

*Done* (`[Q-Library]`, `[Q-Cycle]`): code sees the owned attributes of the queries it has asked itself, and no others.

The borrow checker shows why these are needed.
It wants liveness, loans and lifetimes for each function; it keeps facts on thousands of graph nodes; the optimizer wants some of the same facts; and an editor needs them again after every keystroke, for the one function that changed.

`compiler.queries.add(f)` makes `f` a query, in the file that defines `f`.
It is then called like any other function.

**[Q-Library] A query answers as if it were computed when asked.**

- Its arguments are entities and plain values, and what it reads is what the store holds when it is asked.
  A pass that has rewritten a function and asks again gets the new answer.
- It changes nothing but the attributes it owns, and it builds nothing.
- An attribute type has at most one owning query.
  Reading an owned attribute without having asked its query is an error, since whether it is there would depend on what else had run.
- A diagnostic it reports is part of its answer, so it appears once, whether or not the answer was kept from before.
- A query that needs its own answer is an error (`[Q-Cycle]`).

An engine may keep answers, and recompute only those whose reads changed.
The rules make that impossible to notice, so the reference interpreter can simply compute every time, and an engine is tested by comparing runs with its cache on and off.

The borrow checker is then a check that asks queries:

| Part | What it is |
| --- | --- |
| Liveness, loans, lifetimes of one function | queries, owning attributes on its nodes |
| What a function's signature promises its callers | a query on the signature alone, so a changed body does not recheck its callers |
| Reporting conflicts | a check |
| Marking proven `no_alias` | a pass |

**Open:** whether a query may start from a first guess and repeat until it settles, instead of `[Q-Cycle]`.
Facts inferred across functions that call each other need that; lifetimes written or elided in signatures do not.

### 7. Levels and edges

- A level is a namespace that others lower onto, and it is imported like any other.
- `compiler.levels.lower_to(from, to, passes…)` says that `from` lowers onto `to` through `passes`, in order.
- `compiler.levels.check(level, function)` adds a check: a query asked for each function of the level, for the errors it reports.
- **[L-Mono] A level sees itself and what is below it**, never what is above or beside it.
- **[T-Legal] Nothing from above is left** once an edge's passes have run.

**There is no separate build script.**
All DOIR is a script that says how to compile a program, and these are ordinary compile-time calls in it.
`doir main.doir` runs `main.doir`; the only thing special about that file is that it was named on the command line.

**[L-Edge] A file may describe the levels it can name.**

- That is ordinary scoping, not a new restriction: a file cannot name its importer, so a library cannot change what its importer lowers onto.
- A target can therefore be a library: one file imports `std` and `x86_64`, joins them, and is imported whole.
- An edge is a fact about the build, not a change to either level, so it may join two finished files.
- Writing the same edge twice changes nothing; two edges for one pair with different passes are an error that shows both.
- The levels are given by name and the call is at namespace level, as with paths in `[I-Path]`, because what lies below a level decides what its names mean.
  The passes are ordinary compile-time values and may be computed.

For example:

```
standard : namespace = compiler.import(standard_path)
x86_64 : namespace = compiler.import(x86_64_linux_path)
optimize : namespace = compiler.import(optimize_path)

_ := compiler.levels.lower_to(standard, x86_64, optimize.fold_constants, x86_64.select_instructions)
```

### 8. Closures, as a library

*Done*, in `std/standard.closures.doir`, with two changes to the outline below.
`std.closures.known(f, n)` is a type, the closures of `f` with its first `n` parameters captured, and calling that type makes one, so there is no `make`.
`std.closures.erased(signature)` is the type the outline calls `closure`, one for each signature.
The environment comes first among the code's arguments.

A local function captures nothing: it sees the names around it, never the values (`[R-Unqual]`).
Most languages have functions that do capture, and they agree on what one is: code, and the values it carries.
`std.closures` is that common part, so two languages can pass closures to each other, and the core does not change.

**What it gives.**

- **`std.closures.make(f, captures…)`** binds the first parameters of `f` to the captures and gives a *known* closure.
  Its type holds the captures as fields and knows `f`, so a call of it is a direct call that can be inlined, as in Rust and C++.
  Partial application is the same operation.
- **`std.closures.closure(signature)`** is the *erased* closure, one type for every closure of a signature: a pointer to code and a pointer to its environment, two words.
  This is the one to store, return and pass between languages, as functional languages need.
- **`std.closures.erase(known, environment)`** makes the second from the first, writing the captures where the caller says.
- **Calling one** looks like calling a function, through the call hook: the erased form calls its code with the environment before the other arguments.

**What stays with the frontend.**

- Which variables a lambda captures, and whether by value or by address: the frontend lists them, so the library guesses nothing.
- Where an environment lives and who frees it: the stack, `std.os.heap`, a region or a collector.
  The library takes the memory and never allocates.
- Currying, and what calling with too few or too many arguments means.
- A closure that calls itself captures its own erased form, which the frontend writes into the environment after making it.

**What it needs.**

- Reading a signature (step 3), the call hook (step 4) and the declaration builder (step 5), which writes the function that unpacks an environment.
- No new rule in the core: an erased closure is an aggregate of two pointers, and calling it is an indirect call.

**Open.**

- Whether the environment pointer comes first or last among the arguments; first is proposed.
- Whether a function that captures nothing should be an erased closure with a null environment without a wrapper; that needs every erased code pointer to take an environment it may ignore.
- How linear captures behave, once DOIR has linear types: a closure that owns one can be called only once.

### Simplifications over v1

- **Levels need no making (D5).**
  A level is a namespace, so v1's `make` goes.
  `compiler.this_file()` stays, as a name for the file's root (`[I-ThisFile]`).
  v1 refused an edge in an imported file; scoping already prevents what that rule was guarding against.
  A small form of `[L-Scan]` stays: imports, pastes and edges are read by name before anything is evaluated.
- **Passes and checks are functions (D6).**
  `lower_to` takes them directly, so there is no `bind_pass`, no global table of names and no clash between two libraries' names.
  Strings existed in v1 because the compiler's own passes had no function to name; in v2 those get functions in `compiler`.
- **Queries stay, without names (D7).**
  They are v1's `[Q-Library]`, marked on the function itself instead of bound to a string.
  An earlier version of this draft dropped them because caching a pure function cannot be noticed.
  That missed facts kept on nodes, and that an engine cannot afford to track the reads of every compile-time call, so the author has to say which ones matter.
- **There are two builders because there are two shapes (D8).**
  v1 rewrote declarations everywhere.
  In v2 the portable form is the graph, which is what the pass rules, `refines` and the validator are about, while frontends naturally produce declarations.
  The alternative is one builder for declarations and passes that run before lowering to the graph, but then none of those tools apply to passes.

### What this cannot promise

- `[04_Std]` says code that calls a backend's instructions "means whatever its backend says", so only passes between levels the specification gives a meaning to can be tested this way.
  Today those are the graph and Mizu.
- Object files, sections, relocations, symbols and `compiler.build` outputs are left for a later draft.

---

## Suggested order

1. **Imports and pasting** (Part 1), with the alias fix. *Done.*
2. **A small `standard.doir`:** the parts of `std` with ordinary bodies, such as `std.maximum`, read as the level below every program (`[STD-Source]`). *Done:* `std/standard.doir`, which pastes `std/standard.integer.doir`.
3. **Attributes for reading, and `compiler.compiles`.**
   Then `.bin.doir` files that hold every component, and importing them (`[BIN-Import]`). *Done.*
4. **Queries and the call hook**, with liveness and overload sets as their tests. *Done.*
5. **The declaration builder**, with a toy frontend and `std.closures` as its tests. *Done.*
6. **Levels, the graph builder and passes**, with constant folding as its test.

Each step ends with worked programs in the corpus, so the engines have an oracle for it.
Steps 1 to 5 are wanted before the Phase 2 core is designed; step 6 before its pass manager is.

**Size.**
The specification's budget stays at 8,000 Lean lines, not counting comments or blank lines, and it is at 7,711.
Steps 3 to 6 have the rest, so Lean gets only the hooks: the toy frontend, the closures, the overload sets, the liveness query and the constant-folding pass are DOIR programs in the corpus.
A step that does not fit is a question of what to cut, not of a larger budget.
