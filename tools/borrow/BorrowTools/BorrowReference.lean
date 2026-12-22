import BorrowTools.Model

/-!
# `borrow-reference`

The reference borrow checker: `Model.checkBody` compiled.
It reads a body of borrow facts as JSON and prints `accepted` or the first diagnostic.
`std/borrow` is tested against its verdicts.
Run it from `tools/borrow` with `lake exe borrow-reference`.

```
borrow-reference FILE.json
borrow-reference --self-test
borrow-reference --cases COUNT SEED
```

`--self-test` runs the model's examples and compares its two checkers on random bodies.

`--cases` prints one JSON object a line: every example, then `COUNT` random bodies, half of them with loops, each with its `name`, its `body` and the `verdict`, which is the rule the checker rejects it by or `null`.
`std/borrow` checks references only, so the bodies have no linear places.

The JSON form is the one `bodyOfJson` reads:

```
{"linear": [[1]],
 "blocks": [{"statements": [["borrow", 1, "shared", [1]], ["use", 1], ["move", [1]]],
             "successors": []}]}
```

Exit status: 0 when accepted, 1 when rejected, 2 when the facts cannot be read, so a malformed file is never taken for a rejection.
-/

namespace Doir.Borrow

/-! ## Random bodies

The proofs cover one path at a time, so the graph checker is tested against the path checker on random bodies, seeded so a failure can be repeated.
Without loops every path is finite, and the two must agree exactly: the graph checker rejects when and only when some path is rejected.
With loops, only acceptance is compared, on every path up to 8 blocks long.
A reference whose kind differs between paths also makes the graph checker stricter than the paths, so without loops each reference keeps one kind, and with loops it need not.
-/

/-- A choice below `bound`. -/
def choose (bound : Nat) : StateM StdGen Nat := modifyGet fun generator => randNat generator 0 (bound - 1)

/-- A statement over two locals, two fields of the first, and three references, so that most statements meet. -/
def randomStatement (kindOf : ReferenceId → StateM StdGen Kind) : StateM StdGen Statement := do
  let place := ([[0], [0, 0], [0, 1], [1]] : List Place)[← choose 4]?.getD [0]
  let path := ([[], [0], [1]] : List (List Nat))[← choose 3]?.getD []
  let reference := 1 + (← choose 3)
  let source := 1 + (← choose 3)
  let sources ← if (← choose 3) == 0 then pure [source, 1 + (← choose 3)] else pure [source]
  match ← choose 20 with
  | 0 | 1 | 2 | 3 => return .borrow reference (← kindOf reference) place
  | 4 | 5 | 6 => return .reborrow reference (← kindOf reference) source path
  | 7 | 8 => return .derive reference (← kindOf reference) sources
  | 9 => return .store reference sources
  | 10 | 11 => return .use reference path
  | 12 | 13 => return .mutate reference path
  | 14 => return .returned reference [0]
  | 15 => return .read place
  | 16 => return .write place
  | 17 => return .move place
  | 18 =>
    let allowed := (← choose 4) != 0
    return if (← choose 4) == 0 then .raw allowed else .use reference path
  | _ => return if (← choose 3) == 0 then .kill place else .use reference path

/-- A body of up to 5 blocks, whose entry usually binds the references first; without `loops`, a block's successors come after it. -/
def randomBody (loops : Bool) : StateM StdGen Body := do
  let randomKind : StateM StdGen Kind := return if (← choose 2) == 0 then .shared else .exclusive
  let kinds ← (List.range 4).mapM fun _ => randomKind
  let kindOf := fun (r : ReferenceId) => if loops then randomKind else pure (kinds[r]?.getD .shared)
  let bindings ← (List.range (← choose 4)).mapM fun r => return .borrow (r + 1) (← kindOf (r + 1)) [r]
  let count := 1 + (← choose 5)
  let mut blocks := []
  for index in List.range count do
    let statements ← (List.range (← choose 4)).mapM fun _ => randomStatement kindOf
    let first := if loops then 0 else index + 1
    let successors ← if first ≥ count then pure [] else
      (List.range (← choose 3)).mapM fun _ => return first + (← choose (count - first))
    blocks := blocks ++ [(if index == 0 then bindings ++ statements else statements, dedup successors)]
  return { blocks, linear := if (← choose 3) == 0 then [[1]] else [] }

/-- Whether the two checkers agree on a body, as far as they can be compared. -/
def agrees (loops : Bool) (body : Body) : Bool :=
  let everyPath := (body.paths 8).all fun path => (checkPath (State.init body.linear) path).toBool
  let accepted := (checkBody body).isNone
  if loops then !accepted || everyPath else accepted == everyPath

/-- Compare the checkers on `count` random bodies; returns how many were accepted, and the bodies they disagree on. -/
def compareRandom (loops : Bool) (count seed : Nat) : Nat × List Body := Id.run do
  let mut generator := mkStdGen seed
  let mut accepted := 0
  let mut disagreements := []
  for _ in List.range count do
    let (body, next) := (randomBody loops).run generator
    generator := next
    if (checkBody body).isNone then accepted := accepted + 1
    if !agrees loops body then disagreements := body :: disagreements
  return (accepted, disagreements)

/-- `count` random bodies. -/
def randomBodies (loops : Bool) (count seed : Nat) : List Body :=
  ((List.range count).mapM fun _ => randomBody loops).run (mkStdGen seed) |>.1

open Lean in
/-- A body without its linear places, and the verdict on it, as one line of `--cases`. -/
def caseLine (name : String) (body : Body) : String :=
  let body := { body with linear := [] }
  let verdict := match checkBody body with
    | none => Json.null
    | some d => toJson d.failure.rule
  (Json.mkObj [("name", toJson name), ("body", bodyToJson body), ("verdict", verdict)]).compress

end Doir.Borrow

open Lean Doir.Borrow in
def main (arguments : List String) : IO UInt32 := do
  match arguments with
  | ["--self-test"] =>
    let bad := examples.filter (!·.passes)
    for e in bad do IO.eprintln s!"FAIL {e.name}"
    IO.println s!"{examples.length - bad.length}/{examples.length} examples pass"
    let mut agreed := true
    for (name, loops) in [("without loops", false), ("with loops", true)] do
      let (accepted, disagreements) := compareRandom loops 20000 1
      for body in disagreements.take 3 do IO.eprintln s!"FAIL {name}: {repr body}"
      IO.println s!"random bodies {name}: {20000 - disagreements.length}/20000 agree, {accepted} of them accepted"
      agreed := agreed && disagreements.isEmpty
    return if bad.isEmpty && agreed then 0 else 1
  | ["--cases", count, seed] =>
    let some count := count.toNat? | IO.eprintln "COUNT must be a number"; return 2
    let some seed := seed.toNat? | IO.eprintln "SEED must be a number"; return 2
    for e in examples do IO.println (caseLine e.name e.body)
    for (name, loops, count) in [("random", false, (count + 1) / 2), ("random_loops", true, count / 2)] do
      for (body, index) in (randomBodies loops count seed).zipIdx do
        IO.println (caseLine s!"{name}_{index}" body)
    return 0
  | [path] =>
    let text ← try IO.FS.readFile path catch e => IO.eprintln e; return 2
    match Json.parse text >>= bodyOfJson with
    | .error e => IO.eprintln e; return 2
    | .ok body =>
      match checkBody body with
      | none => IO.println "accepted"; return 0
      | some d => IO.println d.render; return 1
  | _ =>
    IO.eprintln "usage: borrow-reference FILE.json | --self-test | --cases COUNT SEED"
    return 2
