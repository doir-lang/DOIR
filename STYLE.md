# Style guide

These conventions apply to Creek (`.ck` modules), DOIR text (`.doir`, `.ir.doir`), the Lean 4 specification (`specification/`), and Markdown.
DOIR v2 is written in Creek, so the guide opens with a cheatsheet of the Creek it uses and then gives the rules.
It is ported from the v1 style guide (`DOIRprototype/DOIR/STYLE.md`), which was written for `-betterC` D: where D needed a convention, Creek usually has a construct, and the rule now names the construct.
The rules follow TigerBeetle's [Tiger Style](https://github.com/tigerbeetle/tigerbeetle/blob/main/docs/TIGER_STYLE.md) where it fits a compiler, and they ask for code a tool can check: small functions, bounded loops, explicit integer widths and arithmetic, contracts stated as assertions, and decisions kept in pure functions.
There is no DOIR2 linter yet; until the Creek one exists, review enforces these rules.

## 1. Creek cheatsheet

Creek is ISO C23 plus extensions, enabled by default in `.ck` and `.hk` files (`TUTORIAL.md` and `creek.spec.md` in the Creek repository are the full reference).
Everything not listed here is plain C23: `bool`, `nullptr`, `constexpr`, `typeof`, `static_assert`, `[[attributes]]`, `_BitInt(N)`.
`int8_t` through `uint64_t`, `size_t`, `ptrdiff_t`, `intptr_t` and `uintptr_t` need no `#include`.

### Declarations and types

| Construct | Example |
| --- | --- |
| Prefix array, read left to right | `uint32_t[4] lanes = { 1, 2, 3, 4 };` |
| Slice: a non-owning `{ pointer, length }` view | `const uint8_t[] bytes = buffer[0..<n];` |
| Slice operations | `bytes.length()`, `bytes.pointer()`, `bytes.at(i)` (an `Option`), `bytes.subslice(lo, hi)`, `bytes[i]` (unchecked) |
| Slicing | `a[lo..<hi]`, `a[lo..=hi]`, `a[lo..]`, `a[..<hi]`, `a[..]`, `pointer[0..<n]` |
| Field defaults | `struct Config { uint32_t port = 8080; };` then `Config c = {};` |
| Target-typed literal, fields named | `return { .port = port };`, `start({ .port = 7000 })` |
| Scoped enum | `enum struct Kind : uint8_t { Gamma, Theta };` used as `.Gamma` or `Kind::Gamma` |
| Tagged union | `enum union Value { Unit; Integer(int64_t bits); Pair { NodeId left; NodeId right; }; };` |
| Distinct id type | `constexpr type NodeId = creek::Distinct(uint32_t);` |
| Type alias | `constexpr type Bytes = const uint8_t[];` |
| Generic type | `constexpr type Vec(constexpr type T) { return struct { T *data; size_t length; size_t capacity; }; }` |
| Generic function, deduced `T` | `T larger(constexpr type T, T a, T b) { return a > b ? a : b; }` called as `larger(x, y)` |
| Composition, no inheritance | `struct Node { using Header header; NodeId parent; };` |
| Types are namespaces | functions, constants and nested types inside a `struct` body; `Self` names the type |

### Functions, receivers and calls

| Construct | Example |
| --- | --- |
| Read-only receiver, called with `.` | `size_t count(const Self *self) { … }` called as `list.count()` |
| Mutating receiver, called with `->` | `void push(Self *self, T value) { … }` called as `list->push(x)` |
| Qualified call through a receiver | `node.ir::describe()` |
| Default parameter, a constant | `Arena create(size_t page_bytes = 65536);` |
| Overloads | same name, different parameter types; no default `[=]` captures, no hidden conversions |
| Lambda | `[scale](uint32_t x) { return x * scale; }`, passed as `creek::FunctionReference(uint32_t(uint32_t) const)` |
| Operators | `bool operator==(const Self *a, Self b)`, `int operator<=>(const Self *a, Self b)`; never `&&`, `||` or `,` |

### Control flow

| Construct | Example |
| --- | --- |
| Scoped initializer | `if (auto found = map.find(key); found.is_value()) { … }` |
| Value block with an early exit | `uint32_t width = measure: { if (empty) break measure 0; break measure total; };` |
| Pattern `switch`, no fallthrough | `return switch (value) { case .Unit => 0; case .Integer(bits) => bits; case .Pair { .left, .right } => 2; };` |
| Patterns | constants, `lo..=hi`, `a \| b`, `_`, bindings, `{ .field = pattern }`, `.Variant(pattern)`, `case *p =>` (mutate in place), `if (guard)` |
| Compile-time choice | `constexpr if (compiles(a & b)) { … }`, `constexpr switch (T) { case int => …; }` |
| Range `for` | `for (size_t i : 0..<n)`, `for (auto *slot : slots)`, `for (auto { .index, .value } : creek::enumerate(xs))` |
| Leaving nested loops | `outer: for (…) { for (…) { break outer; } }` |
| No value | `return creek::nothing;` in a `void` function or arm |
| Diverging | `creek::unreachable()`, `creek::panic("message")` |

### Errors and cleanup

| Construct | Example |
| --- | --- |
| Optional and fallible results | `creek::Option(T)` (`.None`, `.Value(v)`), `creek::Result(T, E)` (`.Ok(v)`, `.Error(e)`) |
| Fallback value | `uint32_t width = widths.at(i) or 0;` |
| Propagate | `Node *node = arena->allocate(Node) or return .Error(.OutOfMemory);` |
| Bind the error | `Module module = decode(bytes) or (auto error) { return .Error(error); };` |
| Optional chaining | `entry?.name`, `table?->insert(key)` |
| Cleanup on every exit, last in first out | `defer arena->destroy();` |
| Cleanup only when the function fails | `error defer table->remove(key);` |
| Assertions | `creek::assert(count <= limit, "count is within the limit");`, `creek::debug_assert(…)` |

### Modules, tests and DOIR

| Construct | Example |
| --- | --- |
| Module: private by default | a `.ck` file; `export` marks its interface |
| Import | `import "ir/graph.ck" as graph;`, then `graph::Region` |
| Re-export | `export import "ir/graph.ck" as graph;` in a facade module |
| Namespace | `namespace ir::lower { … }`, `namespace lower = ir::lower;` |
| One symbol in scope | `using graph::Region;` (there is no `using namespace`) |
| C at the boundary | `import <stdio.h> as c;` |
| Tests | `unittest "arena: reset frees every page" { creek::expect(…); }`, `constexpr unittest "…" { … }`, run with `creek test` |
| Reflection | `constexpr for (auto field : creek::fields(T)) { … obj.creek::field(field) … }` |
| DOIR passthrough | `doir::std::os::heap::allocate(size, align)`, `language "doir" """…"""` |
| Raw string | `"""no \escapes here"""` |

## 2. Rules

### Interfaces and API design

- Interfaces always side toward simple, typed, and readable; implementations may optimize for performance behind a clean boundary.
- Keep data plain: structs of scalars, ids and slices, operated on by the functions in the type's namespace.
  A function that changes its receiver takes `Self *self` and is called with `->`; one that only reads takes `const Self *self` or `Self` and is called with `.`.
  Creek has no destructors, so a resource is released by an explicit call (`destroy`, `free`) registered with `defer` on the line after it is acquired.
- Allocate from arenas, not per object: one arena for the long-lived store, one per parse, and a scratch arena per query or pass, each released by one `defer arena->destroy();`.
  Never free an object that lives in an arena on its own; a per-object `free` is for memory the C library or the operating system hands out.
  Unlike Tiger Style, memory is not all allocated at startup, since a compiler's memory grows with its input; an arena still gives every allocation one bounded lifetime and one release point.
- Take an explicit `creek::Allocator` or `Arena *` parameter wherever a function allocates; no function allocates from a global allocator it was not given.
- Pass in everything that makes a run differ from the last: a clock, a random seed, a thread scheduler, a file system.
  Never read the time, a random source or the environment from inside compiler code, so a test can run any scenario deterministically and replay a failure from its seed.
- Use fixed-width integer types (`uint8_t` … `uint64_t`, `int8_t` … `int64_t`, `_BitInt(N)`) for every value that is stored, serialized or passed across a module boundary.
  `size_t` is only for in-memory lengths and indices (slice lengths, `for` ranges over them); never write `int`, `long`, `unsigned` or `char` for a number.
- Use the `base` containers (`Vec(T)`, `PagedVec(T)`, `Map(K, V)`, `Interner`, `BitSet`) at API boundaries so ownership and container kind are visible in the type.
  Pass a slice `T[]` (or `const T[]`) to borrow a run of values; reserve raw `T *` for one borrowed object and for allocator internals.
- Give every domain handle its own `creek::Distinct` type (`NodeId`, `RegionId`, `TypeId`, `QueryId`) instead of a bare `uint32_t`.
- Hold ids, not pointers, in anything stored: components, nodes and tables refer to each other by id, so they can be copied, hashed and serialized by reflection.
- Keep read-only and mutating overloads symmetric across a module; read-only queries (`find`, `contains`, `validate_invariants`) take `const Self *`.
- Prefer small `enum struct`s over `bool` parameters (`GrowthPolicy.Exact`, `KeyUniqueness.Deduplicate`) so call sites read without looking up the callee.
- Never return a result through a pointer parameter (`bool find(…, T *out)`): return `creek::Option(T)`, `creek::Result(T, E)` or a small struct, so the value cannot be read without checking.
- Model a closed set of cases as an `enum union` and dispatch with an exhaustive `=>` `switch` with no `default`, so adding a case is a compile error at every place that must handle it.
- Avoid one-line wrappers that only forward a call or reach into a field.
  Before keeping a wrapper, see whether renaming what it wraps would make the direct call read as well.
  Mark a protocol-required wrapper (`operator next`, `operator ==`) `// wrapper: <reason>`.

### Modules, imports and naming

- One concept per `.ck` module; `export` only the interface, and keep helpers module-private.
  Never write a header for DOIR's own code: `.hk`/`.h` files exist only at the C boundary (`doir.h`).
- Import every module with `as` and use names qualified (`import "ir/graph.ck" as graph;` then `graph::Region`), so a reader always sees which module a name comes from.
  `using one::symbol;` is allowed for a name used often in one function; never import a module unqualified.
  Receiver calls (`list->push(x)`) need no import beyond the type's module.
- Keep `import` lines sorted alphabetically, and `using` lines after them.
- Reach the operating system and the C library only through the `base` module that wraps them, never from compiler code.
- No macros in Creek code: use `constexpr` values, `constexpr type` and `constexpr if`.
  `#include` and `#define` appear only at the C boundary.
- Name functions, variables, fields, parameters, namespaces and module files in `snake_case`; types, `constexpr type` constructors, enumerators and `enum union` variants in `PascalCase` (`Region`, `Vec(T)`, `.Gamma`, `.OutOfMemory`).
  `constexpr` values are values and use `snake_case` (`nesting_depth_limit`).
  Add a trailing underscore only when the plain name is a keyword (`default_`, `type_`, `defer_`).
- In DOIR text, name bindings in `snake_case` (`std.integer.add`, `first_square_over`), as `standard.doir` does.
- Make names document themselves:
  - Spell words out instead of shortening them or using acronyms: no C-heritage abbreviations (`allocate` not `malloc`, `context` not `ctx`, `count` not `cnt`), no clipped words (`function_index` not `fi`, `types` not `tys`, `pointer` not `ptr`), and no acronyms a reader has to look up (`state_edge` not `se`).
    Keep an acronym only when readers outside the project know it better than its expansion (`utf8`, `elf`, `abi`, `x86_64`), and a one-letter name only for a bound variable in a lambda or pattern of a line or two.
  - Put units and qualifiers last, most significant word first, so related names line up and sort together: `offset_bits`, `length_bytes`, `timeout_milliseconds`, `nesting_depth_limit`, `index_source` and `index_target`.
    Sizes, offsets and alignments are in bits unless the name says `_bytes`.
  - Name the effect or result, not the mechanism (`lock_for_reading` not `read_lock`, `word_end` for where a word ends).
  - Do not repeat what the namespace or receiver type already says (`arena->reset()`, not `arena->reset_arena()`).
  - Name sentinels for what they mean and split overloaded ones (`.NotInterned` and `.Refused`, not one `.None`).
  - Use `_for_reading` / `_for_writing` purpose suffixes (`lock_for_writing`, `get_for_writing`).
  - Keep the standard verbs readers expect: `create`, `destroy`, `free`, `size`, `find`, `insert`, `remove`, `contains`, `push`, `pop`, `hash`.

### Layout and readability

- Indent with tabs.
- Order every module top-down so a reader sees the interface before the machinery:
  1. Exported types, `enum struct`s, `enum union`s and constants.
     Order the fields of hot or array-stored structs by descending alignment so they waste no padding.
  2. Exported functions, grouped into sections separated by blank lines in reader order: lifecycle (`create`, `destroy`), then operations and mutations (pairing `begin_*`/`end_*`), then queries and `validate_invariants`.
     Functions in a type's namespace follow the same order inside the type.
  3. Module-private helpers, below a `// --- helpers ---` banner.
  4. All `unittest` blocks at the bottom, in the order of the sections they test.
- Declare a local `const` whenever it is never modified, and a pointer parameter `const T *` whenever the function does not write through it (`-Wsuggest-const` finds the misses).
- Avoid horizontal compression: one statement per line, no nested `if` packed onto one line, no chained ternaries.
  Prefer named `const` intermediates, early returns, and value blocks (`label: { … break label v; }`) so each line makes one clear step.
- Keep `or return`, `or break` and the other diverging `or` exits at statement level, as Creek requires; never bury one inside an expression.
- Keep functions to 70 lines: let the caller decide the cases and move straight-line work into helpers below it.

### Failure and invariants

- Every function that can fail returns `creek::Option(T)` or `creek::Result(T, E)` (or a C-boundary error code), documents what each failure means, and leaves its arguments unchanged when it fails; register the undo with `error defer` right after each step that needs one.
- Never drop the result of a call that can fail: unwrap it with `or`, switch on it, or discard it explicitly with `(void)`.
  Tests assert on it.
- Propagate a refused allocation as an error; never assert or panic on one, and never wrap allocation in a helper that does.
- Inject failures in tests only through the allocator the test hands in (a `creek::Allocator` that refuses after a budget), never through a module's own failure switch.
- Derive dependent limits from one named constant, and assert the limit where values are accepted.
- Bound every recursion and every loop over input with a named limit, asserted where depth or count grows; mark a recursive function `// bounded: <bound>` above its doc comment, and prefer a worklist when it is no longer than the recursion.
  External input (source text, `.bin.doir` bytes, network bytes, programs run at compile time) must meet a named limit and report a diagnostic, never overflow the stack or hang.
- Never let arithmetic overflow by accident.
  Arithmetic on values derived from input uses `creek::checked_add`, `checked_sub` or `checked_mul` and handles `.None`, or follows an assertion that rules the overflow out.
  Wrapping is allowed only on unsigned values where it is the intent (hashes, checksums, ring indices) and is marked `// wraps: <reason>`; signed overflow is never allowed, since C leaves it undefined.
- Make contracts visible with `creek::assert` in a three-part rhythm:
  1. Preconditions at the top, followed by a blank line.
  2. Uninterrupted body logic in the middle.
  3. A blank line, then postconditions and `validate_invariants(…)` checks, then `return`.
- Write contracts so a tool can lift them into proof obligations:
  - A precondition reads only the parameters and what they point to; a postcondition reads only those and the result.
  - A contract expression has no side effects, allocates nothing and calls only pure functions.
  - Every exported function with a precondition states it, even when the caller is known to meet it.
- In a loop whose correctness is not obvious, assert its invariant at the top of the body, and assert that the quantity bounding it (its variant: remaining length, worklist size, depth left) shrinks on every iteration.
- Keep decisions in pure functions.
  A function that computes a verdict or a translation (validators, type checks, encoders, decoders, instruction selection) takes its inputs as `const` and returns a value, with no allocation beyond a caller-provided scratch arena, no I/O and no global state.
  Effects (allocation into the store, diagnostics, files) stay in thin callers around it, so the pure part can be tested exhaustively and later proved.
- Name every invariant checker `validate_invariants` (never `validate`), taking `const Self *self`.
  For concurrent structures, never assert a cross-field invariant across two independent atomics outside exclusive ownership.
- Put one condition per assertion, so a failure names the exact clause.
- Give every assertion a short message saying what should hold.
- Assert real contracts and invariants, not tautologies that restate the line before.
  Use `creek::debug_assert` only for checks too slow for release builds.

### Comments, documentation and Markdown

- Keep free-standing comments minimal and under 25 words: write one only for a non-obvious invariant, a subtle lifetime rule, a compiler workaround, or why a simpler approach fails.
  Never leave commented-out code or change logs in comments.
  A test may open with one short line naming its scenario.
- Put a `///` doc comment on every exported declaration, including struct fields and `enum union` variants; module-private helpers do not need one.
  Say what the function returns and, for a fallible one, what each error means.
- Give every exported function a `unittest "<function>: <scenario>"` that serves as its example, kept short enough to read as documentation.
- Write prose out in full, for readability: spell out a term instead of shortening it (`function pointer` not `fn ptr`, `compile time` not `CT`, `instruction selection` not `isel`).
  Spell out an acronym at its first use in a document, with the acronym after it in parentheses (`regionalized value state dependence graph (RVSDG)`), unless readers outside the project already know it (`UTF-8`, `ELF`, `CPU`).
  Rule tags such as `[B-Tail]` are names, not shortenings.
- In Markdown and in Creek, DOIR and Lean comments (Lean's doc comments render to Markdown), put each sentence on its own line (a list item's later sentences continue under its marker), with a blank line between paragraphs; never hard-wrap a sentence.

### DOIR text

- Write `.ir.doir` one declaration per line, in the eight forms, and let `std` and `compiler` names stay fully qualified (`std.integer.add`, `compiler.return`, never an alias that hides either).
- Reach for `compiler` only for what is the language itself (a body's end, stages, inlining, types, packs, locations, the machine tier); values and structured control flow are `std` (`[STD-Compiler]`).
- Never name a binding or parameter `type`, `block`, `namespace`, `alias`, `pack`, `void` or `nothing` (`[WF-Marker]`).
- Name a constant for what it is (`limit`, `one`); when a runtime operand needs it, convert it on the next line and name the runtime value for what it is too (`limit_c : std.u32 = 100` then `limit : std.u32 = compiler.stages.comptime_to_runtime(limit_c)`).
- Give a block binding the name of what it decides or does (`more`, `found`, `keep_going`), so `std.if(too_big, give_limit, keep_going)` reads as a sentence.
- Name pointer types once at the namespace (`u64_pointer : type = compiler.types.pointer(std.u64)`) when a body uses them more than once.

### The Lean specification

- Number the modules of `specification/DoirSpecification/` in reading order (`00_Philosophy.lean` … `13_Examples.lean`), import them quoted (`import DoirSpecification.«05_Lower»`), and keep `specification/DoirSpecification.lean` importing them in that order, which is the order `render-specification` renders.
- State each rule in the doc comment of the definition that formalizes it, opening with its tag and title in bold (`/-- **[B-Loop] Iteration is a θ node.** … -/`), and refer to rules elsewhere by tag (`` `[C-Call]` ``).
- Lean doc comments wrap at 92 columns, since they render into Markdown paragraphs; this is the one place prose is hard-wrapped.
- Diagnostics carry the tag of the rule they enforce, and a worked program in `06_Programs.lean` exists for each rule a program can break.
- Check with `#guard`, never `sorry`; `lake -d ../tools/specification exe specification-gate` (run in `specification/`) must pass before a change is done.
- Use Lean's own naming: `lowerCamelCase` definitions, `UpperCamelCase` types and constructors.
  Spell names out as everywhere else (`context` not `ctx`, `functionIndex` not `fi`).
  Older specification code still has short names; rename them when you touch that code.

### Tools

- Tools kept in the repository are written in Lean or Creek: no permanent Python or shell (`.sh`, PowerShell `.ps1`) files, and no other scripting language.
  Every tool (linters, renderers, generators, checkers) is a Creek `constexpr` function run by `creek` at compile time, so the stack has one language and its tools obey the same rules as the compiler.
  A tool's entry is a `constexpr unittest` or a `constexpr` call in a `tools/*.ck` module, and it reports failures as diagnostics.
- Two exceptions:
  - A shell script that is only a straight run of commands may be kept: no branches, loops, functions or text processing, just the commands one after another.
  - A throwaway Python or shell script used for one job and never committed is fine.
- The Lean specification's own executables, in `tools/specification` (`doir-reference`, `emit-schema`, `render-specification`, `specification-gate`, `grammar-check`), are Lean, since they are the specification compiled.
