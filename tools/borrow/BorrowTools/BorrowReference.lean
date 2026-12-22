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
```

The JSON form is the one `bodyOfJson` reads:

```
{"linear": [[1]],
 "blocks": [{"statements": [["borrow", 1, "shared", [1]], ["use", 1], ["move", [1]]],
             "successors": []}]}
```

Exit status: 0 when accepted, 1 when rejected, 2 when the facts cannot be read, so a malformed file is never taken for a rejection.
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
    let text ← try IO.FS.readFile path catch e => IO.eprintln e; return 2
    match Json.parse text >>= bodyOfJson with
    | .error e => IO.eprintln e; return 2
    | .ok body =>
      match checkBody body with
      | none => IO.println "accepted"; return 0
      | some d => IO.println d.render; return 1
  | _ =>
    IO.eprintln "usage: borrow-reference FILE.json | borrow-reference --self-test"
    return 2
