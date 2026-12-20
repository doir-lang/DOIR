import DoirSpecification

/-!
# `lake exe borrow-reference`

The reference borrow checker: `14_Borrow.checkCfg` compiled.
It reads a body of borrow facts as JSON and prints `accepted` or the first diagnostic.
The compiler's borrow checker library is tested against its verdicts.

```
borrow-reference FILE.json
borrow-reference --self-test
```

The JSON form is the one `bodyOfJson` reads:

```
{"linear": [[1]],
 "blocks": [{"stmts": [["borrow", 1, "shared", [1]], ["use", 1], ["move", [1]]],
             "succ": []}]}
```

Exit status: 0 when accepted, 1 when rejected or unreadable, 2 for a usage error.
-/

open Lean Doir.Borrow in
def main (arguments : List String) : IO UInt32 := do
  match arguments with
  | ["--self-test"] =>
    let bad := examples.filter (!·.passes)
    for e in bad do IO.eprintln s!"FAIL {e.name}"
    IO.println s!"{examples.length - bad.length}/{examples.length} examples pass"
    return if bad.isEmpty then 0 else 1
  | [path] =>
    let text ← IO.FS.readFile path
    match Json.parse text >>= bodyOfJson with
    | .error e => IO.eprintln e; return 1
    | .ok body =>
      match checkCfg body with
      | none => IO.println "accepted"; return 0
      | some d => IO.println d.render; return 1
  | _ =>
    IO.eprintln "usage: borrow-reference FILE.json | borrow-reference --self-test"
    return 2
