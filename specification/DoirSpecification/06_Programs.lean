import DoirSpecification.«05_Lower»
import DoirSpecification.«09_Semantics»

/-!
# Worked Programs

Each example is a DOIR program, as text, with the verdict the specification gives it: rejected, naming the rule, or accepted with the outcome and events of running one of its functions.
They go through the whole pipeline: `[P-Read]`, `[X-Lower]`, `[WF-Module]` and `[IR-Run]`.
They are checked when `lake build` runs, `doir-reference --self-test` re-runs them, and `doir-reference --emit-examples DIR` writes each as `<Tag>.<case>.{accept,reject}.doir`.
-/

namespace Doir.Programs
open _root_.Mizu
open Doir

def u (w : Nat) (n : Nat) : Value := .int w (BitVec.ofNat w n)
def s (w : Nat) (n : Int) : Value := .int w (BitVec.ofInt w n)

structure Case where
  tag : String
  name : String
  source : String
  entry : String := "main"
  arguments : List Value := []
  rejectRule : Option String := none
  outcome : Option Outcome := none
  events : List Event := []
  /-- The schedules the outcome must hold under (`[IR-Run]`); a single-threaded program never consults its schedule. -/
  schedules : List Schedule := [roundRobin]
  /-- The host the program's prototypes call (`I-Extern`). -/
  host : Doir.Host := defaultHost

def Case.verdict (c : Case) : Except Diag Module := Lower.checkSource c.source

def Case.run (c : Case) (m : Module) (schedule : Schedule := roundRobin) : Outcome × Array Event :=
  match m.functions.findIdx? (·.name == c.entry) with
  | some f => Doir.run m f c.arguments (host := c.host) (schedule := schedule)
  | none => (.stuck s!"no function `{c.entry}`", #[])

def Case.passes (c : Case) : Bool :=
  match c.verdict, c.rejectRule with
  | .error d, some r => d.rule == r
  | .error _, none => false
  | .ok _, some _ => false
  | .ok m, none =>
    c.schedules.all fun schedule =>
    match c.outcome with
    | some (.stuck r) => (c.run m schedule).1 == .stuck r
    -- `[Refine]` lets anything refine an overflow, so a case that overflows checks its outcome exactly.
    | some (.trapped .stackOverflow) =>
      let (o', evs) := c.run m schedule
      o' == .trapped .stackOverflow && eventsAgree evs.toList c.events
    | some o =>
      let (o', evs) := c.run m schedule
      refines (o', evs.toList) (o, c.events) && refines (o, c.events) (o', evs.toList)
    | none => true

def Case.report (c : Case) : String :=
  match c.verdict with
  | .error d => s!"{c.tag}.{c.name}: rejected {d}"
  | .ok m => s!"{c.tag}.{c.name}: accepted, {(c.run m).1.render}"

/-! ## Loops and selection

A loop cannot rebind a value: every binding is bound once.
What changes from one iteration to the next lives in memory, here two stack cells.
A constant is known at compile time (`[C-Constant]`), so a constant an emitted node needs is first made a runtime value with `compiler.stages.comptime_to_runtime` (`[WF-ToRuntime]`). -/

def factorialSource : String := "
math : namespace = {
    u64_pointer : type = compiler.types.pointer(std.u64)
    factorial : (number: std.u64) -> std.u64 = {
        one_constant : std.u64 = 1
        one : std.u64 = compiler.stages.comptime_to_runtime(one_constant)
        zero_constant : std.u64 = 0
        zero : std.u64 = compiler.stages.comptime_to_runtime(zero_constant)
        accumulator : u64_pointer = std.stack.allocate(std.u64)
        counter : u64_pointer = std.stack.allocate(std.u64)
        _ : void = std.pointers.store(accumulator, one)
        _ : void = std.pointers.store(counter, number)
        condition : block = {
            current : std.u64 = std.pointers.load(counter)
            more : std.u1 = std.integer.is_not_equal(current, zero)
            _ : _ = compiler.block_result(more)
        }
        body : block = {
            current : std.u64 = std.pointers.load(counter)
            so_far : std.u64 = std.pointers.load(accumulator)
            product : std.u64 = std.integer.multiply(so_far, current)
            _ : void = std.pointers.store(accumulator, product)
            next : std.u64 = std.integer.subtract(current, one)
            _ : void = std.pointers.store(counter, next)
            _ : _ = compiler.block_result(nothing)
        }
        _ : void = std.while(condition, body)
        result : std.u64 = std.pointers.load(accumulator)
        _ : _ = compiler.return(result)
    }
}
"

def factorial : Case :=
  { tag := "B-Loop", name := "factorial_through_stack_cells", source := factorialSource,
    entry := "math.factorial", arguments := [u 64 10], outcome := some (.returned (some (u 64 3628800))) }

def factorialZero : Case :=
  { factorial with
      name := "loop_that_never_runs", arguments := [u 64 0], outcome := some (.returned (some (u 64 1))) }

def selectSource : String := "
pick : (condition: std.u1) -> std.u32 = {
    first : block = {
        one_constant : std.u32 = 1
        one : std.u32 = compiler.stages.comptime_to_runtime(one_constant)
        _ : _ = compiler.block_result(one)
    }
    second : block = {
        two_constant : std.u32 = 2
        two : std.u32 = compiler.stages.comptime_to_runtime(two_constant)
        _ : _ = compiler.block_result(two)
    }
    result : std.u32 = std.if(condition, first, second)
    _ : _ = compiler.return(result)
}
"

def ifValue : Case :=
  { tag := "B-If", name := "if_yields_the_branch_value", source := selectSource, entry := "pick",
    arguments := [u 1 0], outcome := some (.returned (some (u 32 2))) }

def guardSource : String := "
clamp : (value: std.i32) -> std.i32 = {
    limit_constant : std.i32 = 100
    limit : std.i32 = compiler.stages.comptime_to_runtime(limit_constant)
    too_big : std.u1 = std.integer.is_greater(value, limit)
    give_limit : block = {
        _ : _ = compiler.return(limit)
    }
    keep_going : block = {
        _ : _ = compiler.block_result(nothing)
    }
    _ : void = std.if(too_big, give_limit, keep_going)
    one_constant : std.i32 = 1
    one : std.i32 = compiler.stages.comptime_to_runtime(one_constant)
    result : std.i32 = std.integer.add(value, one)
    _ : _ = compiler.return(result)
}
"

def guardTaken : Case :=
  { tag := "B-Return", name := "return_in_a_branch_ends_the_function", source := guardSource,
    entry := "clamp", arguments := [s 32 500], outcome := some (.returned (some (s 32 100))) }

def guardSkipped : Case :=
  { tag := "B-Return", name := "guard_not_taken_runs_the_rest", source := guardSource,
    entry := "clamp", arguments := [s 32 5], outcome := some (.returned (some (s 32 6))) }

def loopReturnSource : String := "
first_square_over : (limit: std.u64) -> std.u64 = {
    zero_constant : std.u64 = 0
    zero : std.u64 = compiler.stages.comptime_to_runtime(zero_constant)
    one_constant : std.u64 = 1
    one : std.u64 = compiler.stages.comptime_to_runtime(one_constant)
    counter : _ = std.stack.allocate(std.u64)
    _ : void = std.pointers.store(counter, zero)
    forever : block = {
        _ : _ = compiler.block_result(std.true)
    }
    body : block = {
        current : std.u64 = std.pointers.load(counter)
        square : std.u64 = std.integer.multiply(current, current)
        over : std.u1 = std.integer.is_greater(square, limit)
        found : block = {
            _ : _ = compiler.return(current)
        }
        not_yet : block = {
            _ : _ = compiler.block_result(nothing)
        }
        _ : void = std.if(over, found, not_yet)
        next : std.u64 = std.integer.add(current, one)
        _ : void = std.pointers.store(counter, next)
        _ : _ = compiler.block_result(nothing)
    }
    _ : void = std.while(forever, body)
    _ : _ = compiler.unreachable()
}
"

def loopReturn : Case :=
  { tag := "B-Return", name := "return_from_inside_a_loop", source := loopReturnSource,
    entry := "first_square_over", arguments := [u 64 50], outcome := some (.returned (some (u 64 8))) }

def forSource : String := "
four : std.u64 = 4
four_squares : type = compiler.types.array(std.u64, four)
squares : () -> std.u64 = {
    zero_constant : std.u64 = 0
    zero : std.u64 = compiler.stages.comptime_to_runtime(zero_constant)
    one_constant : std.u64 = 1
    one : std.u64 = compiler.stages.comptime_to_runtime(one_constant)
    limit : std.u64 = compiler.stages.comptime_to_runtime(four)
    counter : _ = std.stack.allocate(std.u64)
    start : block = {
        _ : void = std.pointers.store(counter, one)
        _ : _ = compiler.block_result(nothing)
    }
    more : block = {
        current : std.u64 = std.pointers.load(counter)
        in_range : std.u1 = std.integer.is_less_equal(current, limit)
        _ : _ = compiler.block_result(in_range)
    }
    advance : block = {
        current : std.u64 = std.pointers.load(counter)
        next : std.u64 = std.integer.add(current, one)
        _ : void = std.pointers.store(counter, next)
        _ : _ = compiler.block_result(nothing)
    }
    square : block = {
        current : std.u64 = std.pointers.load(counter)
        squared : std.u64 = std.integer.multiply(current, current)
        _ : _ = compiler.block_result(squared)
    }
    all : four_squares = std.for(start, more, advance, square)
    three_constant : std.u64 = 3
    last : std.u64 = std.extract_element(all, three_constant)
    _ : _ = compiler.return(last)
}
"

def forArray : Case :=
  { tag := "B-Loop", name := "for_loop_collects_an_array", source := forSource, entry := "squares",
    outcome := some (.returned (some (u 64 16))) }

/-! ## Calls -/

def recursionSource : String := "
sum : (number: std.u32) -> std.u32 = {
    zero_constant : std.u32 = 0
    zero : std.u32 = compiler.stages.comptime_to_runtime(zero_constant)
    done : std.u1 = std.integer.is_equal(number, zero)
    base : block = {
        _ : _ = compiler.block_result(zero)
    }
    step : block = {
        one_constant : std.u32 = 1
        one : std.u32 = compiler.stages.comptime_to_runtime(one_constant)
        one_less : std.u32 = std.integer.subtract(number, one)
        below : std.u32 = sum(one_less)
        total : std.u32 = std.integer.add(number, below)
        _ : _ = compiler.block_result(total)
    }
    result : std.u32 = std.if(done, base, step)
    _ : _ = compiler.return(result)
}
"

def recursion : Case :=
  { tag := "IR-Call", name := "recursive_sum", source := recursionSource, entry := "sum",
    arguments := [u 32 100], outcome := some (.returned (some (u 32 5050))) }

/-- A recursion that never ends overflows the stack, a defined trap (`[H-Stack]`): the reference's at `stackCapacity` activations, Mizu's when its 16 MiB stack runs out, which each activation's 8 KiB buffer makes about two thousand activations deep.
The two overflow at different depths, and the program does not depend on where. -/
def overflowSource : String := "
deeper : (number: std.u32) -> std.u32 = {
    count_constant : std.u64 = 1024
    count : std.u64 = compiler.stages.comptime_to_runtime(count_constant)
    _ : _ = std.stack.allocate(std.u64, count)
    one_constant : std.u32 = 1
    one : std.u32 = compiler.stages.comptime_to_runtime(one_constant)
    next : std.u32 = std.integer.add(number, one)
    below : std.u32 = deeper(next)
    total : std.u32 = std.integer.add(number, below)
    _ : _ = compiler.return(total)
}
"

def overflow : Case :=
  { tag := "H-Stack", name := "endless_recursion_overflows_the_stack", source := overflowSource,
    entry := "deeper", arguments := [u 32 0], outcome := some (.trapped .stackOverflow) }

def countdownSource : String := "
count : (remaining: std.u64, accumulator: std.u64) -> std.u64 = {
    zero_constant : std.u64 = 0
    zero : std.u64 = compiler.stages.comptime_to_runtime(zero_constant)
    done : std.u1 = std.integer.is_equal(remaining, zero)
    finished : block = {
        _ : _ = compiler.return(accumulator)
    }
    again : block = {
        one_constant : std.u64 = 1
        one : std.u64 = compiler.stages.comptime_to_runtime(one_constant)
        one_less : std.u64 = std.integer.subtract(remaining, one)
        increased : std.u64 = std.integer.add(accumulator, one)
        result : std.u64 = compiler.calls.tail(count, one_less, increased)
    }
    _ : void = std.if(done, finished, again)
}
"

def countdown : Case :=
  { tag := "B-Tail", name := "tail_call_in_a_branch", source := countdownSource, entry := "count",
    arguments := [u 64 100000, u 64 0], outcome := some (.returned (some (u 64 100000))) }

/-- Tail-call-threaded dispatch: `bounce` tail-calls `count` through a function pointer and `count` tail-calls `bounce` directly.
Fifty thousand handoffs run in constant space only because a tail call through a pointer replaces the activation too (`[B-Tail]`). -/
def threadedSource : String := "
step : type = (remaining: std.u64, accumulator: std.u64) -> std.u64
step_pointer : type = compiler.types.function_pointer(step)
bounce : step = {
    address : step_pointer = std.functions.address(count)
    target : step_pointer = compiler.stages.comptime_to_runtime(address)
    result : std.u64 = compiler.calls.tail(target, remaining, accumulator)
}
count : step = {
    zero_constant : std.u64 = 0
    zero : std.u64 = compiler.stages.comptime_to_runtime(zero_constant)
    done : std.u1 = std.integer.is_equal(remaining, zero)
    finished : block = {
        _ : _ = compiler.return(accumulator)
    }
    again : block = {
        one_constant : std.u64 = 1
        one : std.u64 = compiler.stages.comptime_to_runtime(one_constant)
        one_less : std.u64 = std.integer.subtract(remaining, one)
        increased : std.u64 = std.integer.add(accumulator, one)
        result : std.u64 = compiler.calls.tail(bounce, one_less, increased)
    }
    _ : void = std.if(done, finished, again)
}
"

mutual
/-- Every opcode a region's simple nodes use, nested regions included. -/
def regionOps : Region → List Opcode
  | .mk _ ns _ => ns.flatMap nodeOps
def nodeOps : Node → List Opcode
  | .simple operation .. => [operation]
  | .gamma _ _ _ bs _ => bs.flatMap regionOps
  | .theta _ b _ => regionOps b
end

-- The graph semantics has no stack bound, so an ordinary call would also return 50000; this checks the handoff through the pointer really is a tail call.
#guard match Lower.checkSource threadedSource with
  | .ok m => (m.functions.find? (·.name == "bounce")).any fun f =>
      f.body.any fun b => (regionOps b).contains .tailCallIndirect
  | .error _ => false

def threaded : Case :=
  { tag := "B-Tail", name := "tail_call_through_a_pointer_threads_dispatch", source := threadedSource,
    entry := "count", arguments := [u 64 50000, u 64 0], outcome := some (.returned (some (u 64 50000))) }

/-- A default is a constant, so on a runtime parameter it could reach an emitted call only as a comptime operand; on a `comptime` parameter it selects the instance (`[F-Default]`, `[C-Comptime]`). -/
def defaultSource : String := "
scale : (value: std.u32, factor: comptime std.u32 = 3) -> std.u32 = {
    runtime_factor : std.u32 = compiler.stages.comptime_to_runtime(factor)
    result : std.u32 = std.integer.multiply(value, runtime_factor)
    _ : _ = compiler.return(result)
}
main : (value: std.u32) -> std.u32 = {
    result : std.u32 = scale(value)
    _ : _ = compiler.return(result)
}
"

def defaults : Case :=
  { tag := "F-Default", name := "omitted_argument_takes_its_default", source := defaultSource,
    arguments := [u 32 7], outcome := some (.returned (some (u 32 21))) }

def indirectSource : String := "
unary : type = (value: std.u32) -> std.u32
unary_pointer : type = compiler.types.function_pointer(unary)
double : unary = {
    result : std.u32 = std.integer.add(value, value)
    _ : _ = compiler.return(result)
}
main : () -> std.u32 = {
    address : unary_pointer = std.functions.address(double)
    target : unary_pointer = compiler.stages.comptime_to_runtime(address)
    twenty_constant : std.u32 = 20
    twenty : std.u32 = compiler.stages.comptime_to_runtime(twenty_constant)
    result : std.u32 = target(twenty)
    _ : _ = compiler.return(result)
}
"

def indirect : Case :=
  { tag := "FP-Call", name := "call_through_a_function_address", source := indirectSource,
    outcome := some (.returned (some (u 32 40))) }

def externSource : String := "
doir : namespace = {
    trace : (value: std.u64) -> void
}
main : () -> void = {
    one_constant : std.u64 = 1
    one : std.u64 = compiler.stages.comptime_to_runtime(one_constant)
    _ : void = doir.trace(one)
    two_constant : std.u64 = 2
    two : std.u64 = compiler.stages.comptime_to_runtime(two_constant)
    _ : void = doir.trace(two)
    _ : _ = compiler.return(nothing)
}
"

def externTrace : Case :=
  { tag := "I-Extern", name := "prototype_calls_are_observable", source := externSource,
    outcome := some (.returned none),
    events := [.extern "doir.trace" [u 64 1] none, .extern "doir.trace" [u 64 2] none] }

/-- A host call that unwinds traps `foreignUnwind` where it reaches DOIR code (`[H-Unwind]`): the trace before it is an event, the unwound call and everything after it are not. -/
def unwindSource : String := "
doir : namespace = {
    trace : (value: std.u64) -> void
    unwind : (value: std.u64) -> void
}
main : () -> void = {
    one_constant : std.u64 = 1
    one : std.u64 = compiler.stages.comptime_to_runtime(one_constant)
    _ : void = doir.trace(one)
    two_constant : std.u64 = 2
    two : std.u64 = compiler.stages.comptime_to_runtime(two_constant)
    _ : void = doir.unwind(two)
    _ : void = doir.trace(two)
    _ : _ = compiler.return(nothing)
}
"

/-- The reference host, with `doir.unwind` bound to a host function that unwinds. -/
def unwindingHost : Doir.Host
  | "doir.unwind", _ => some .unwound
  | name, arguments => defaultHost name arguments

def unwind : Case :=
  { tag := "H-Unwind", name := "a_host_call_that_unwinds_traps", source := unwindSource,
    host := unwindingHost, outcome := some (.trapped .foreignUnwind),
    events := [.extern "doir.trace" [u 64 1] none] }

/-! ## Compile time

A call whose arguments are all known runs at compile time, on the reference interpreter (`[C-Call]`, `[C-Interpret]`); a namespace-level value must be known that way.
A generic function is lowered once per binding of its compile-time parameters (`[C-Specialize]`). -/

def foldSource : String := "
math : namespace = {
    triangle : (number: std.u64) -> std.u64 = {
        zero_constant : std.u64 = 0
        zero : std.u64 = compiler.stages.comptime_to_runtime(zero_constant)
        one_constant : std.u64 = 1
        one : std.u64 = compiler.stages.comptime_to_runtime(one_constant)
        total : _ = std.stack.allocate(std.u64)
        counter : _ = std.stack.allocate(std.u64)
        _ : void = std.pointers.store(total, zero)
        _ : void = std.pointers.store(counter, number)
        more : block = {
            current : std.u64 = std.pointers.load(counter)
            not_finished : std.u1 = std.integer.is_not_equal(current, zero)
            _ : _ = compiler.block_result(not_finished)
        }
        add : block = {
            current : std.u64 = std.pointers.load(counter)
            so_far : std.u64 = std.pointers.load(total)
            new_total : std.u64 = std.integer.add(so_far, current)
            _ : void = std.pointers.store(total, new_total)
            next : std.u64 = std.integer.subtract(current, one)
            _ : void = std.pointers.store(counter, next)
            _ : _ = compiler.block_result(nothing)
        }
        _ : void = std.while(more, add)
        result : std.u64 = std.pointers.load(total)
        _ : _ = compiler.return(result)
    }
    ten : std.u64 = 10
    fifty_five : std.u64 = triangle(ten)
}
main : () -> std.u64 = {
    result : std.u64 = compiler.stages.comptime_to_runtime(math.fifty_five)
    _ : _ = compiler.return(result)
}
"

def fold : Case :=
  { tag := "C-Call", name := "namespace_value_runs_at_compile_time", source := foldSource,
    outcome := some (.returned (some (u 64 55))) }

def genericSource : String := "
id : (T: deduced type, value: T) -> T = {
    _ : _ = compiler.return(value)
}
widen_to : (T: deduced type, narrow: std.u8) -> T = {
    result : T = std.numbers.widen(narrow)
    _ : _ = compiler.return(result)
}
main : (narrow: std.u8) -> std.u32 = {
    copied : std.u8 = id(narrow)
    widened : std.u32 = widen_to(copied)
    returned : std.u32 = id(widened)
    _ : _ = compiler.return(returned)
}
"

def generic : Case :=
  { tag := "D-Deduce", name := "deduced_forward_and_from_the_destination", source := genericSource,
    arguments := [u 8 200], outcome := some (.returned (some (u 32 200))) }

def assertSource : String := "
load_from : (P: deduced type, T: deduced type, source: P) -> T = {
    pointer_to_t : type = compiler.types.pointer(T)
    same : std.u1 = compiler.types.is_same_type(P, pointer_to_t)
    message : std.byte_pointer = \"load_from takes a pointer\"
    _ : void = compiler.diagnostics.assert(same, message)
    value : T = std.pointers.load(source)
    _ : _ = compiler.return(value)
}
main : (number: std.i16) -> std.i16 = {
    cell : _ = std.stack.allocate(std.i16)
    _ : void = std.pointers.store(cell, number)
    result : _ = load_from(cell)
    _ : _ = compiler.return(result)
}
"

def assertDeduce : Case :=
  { tag := "D-Assert", name := "pointee_read_off_a_leading_assertion", source := assertSource,
    arguments := [s 16 (-9)], outcome := some (.returned (some (s 16 (-9)))) }

def packSource : String := "
count : (values: pack) -> std.u64 = {
    how_many : std.u64 = compiler.packs.count(values)
    result : std.u64 = compiler.stages.comptime_to_runtime(how_many)
    _ : _ = compiler.return(result)
}
second : (values: pack) -> std.u32 = {
    one_constant : std.u64 = 1
    value : std.u32 = compiler.packs.get(values, one_constant)
    _ : _ = compiler.return(value)
}
forward : (values: pack) -> std.u32 = {
    result : std.u32 = second(values)
    _ : _ = compiler.return(result)
}
main : (left: std.u32, right: std.u32) -> std.u64 = {
    how_many : std.u64 = count(left, right, left)
    value : std.u32 = forward(left, right)
    widened : std.u64 = std.numbers.widen(value)
    result : std.u64 = std.integer.add(how_many, widened)
    _ : _ = compiler.return(result)
}
"

def packs : Case :=
  { tag := "F-Pack", name := "pack_count_get_and_forward", source := packSource,
    arguments := [u 32 1, u 32 40], outcome := some (.returned (some (u 64 43))) }

/-! ## Splicing

A call that passes a block is spliced in place (`[B-Inline]`), so a `compiler.return` in the block leaves the function that wrote it (`[B-Return]`).
Any call may be spliced with `compiler.calls.inline` (`[C-Inline]`); a source location is an attribute call (`[X-Location]`). -/

def spliceSource : String := "
unless : (condition: std.u1, body: block) -> void = {
    skip : block = {
        _ : _ = compiler.block_result(nothing)
    }
    _ : void = std.if(condition, skip, body)
    _ : _ = compiler.return(nothing)
}
double : (value: std.u32) -> std.u32 = {
    result : std.u32 = std.integer.add(value, value)
    _ : _ = compiler.return(result)
}
main : (value: std.u32) -> std.u32 = {
    file : std.byte_pointer = \"main.doir\"
    line : std.u32 = 12
    column : std.u32 = 5
    _ : void = compiler.meta.set_location(file, line, column)
    ten_constant : std.u32 = 10
    ten : std.u32 = compiler.stages.comptime_to_runtime(ten_constant)
    small : std.u1 = std.integer.is_less(value, ten)
    early : block = {
        _ : _ = compiler.return(value)
    }
    _ : void = unless(small, early)
    doubled : std.u32 = compiler.calls.inline(double, value)
    _ : _ = compiler.return(doubled)
}
"

def spliceReturn : Case :=
  { tag := "B-Inline", name := "block_argument_returns_from_its_writer", source := spliceSource,
    arguments := [u 32 50], outcome := some (.returned (some (u 32 50))) }

def spliceFallThrough : Case :=
  { tag := "C-Inline", name := "inlined_call_yields_its_return", source := spliceSource,
    arguments := [u 32 4], outcome := some (.returned (some (u 32 8))) }

/-- Only the branch a known condition selects is translated at all (`[C-Splice]`). -/
def staticIfSource : String := "
main : () -> std.u8 = {
    chosen : block = {
        seven_constant : std.u8 = 7
        seven : std.u8 = compiler.stages.comptime_to_runtime(seven_constant)
        _ : _ = compiler.block_result(seven)
    }
    never : block = {
        _ : _ = compiler.block_result(nothing_is_bound_here)
    }
    result : std.u8 = std.if(std.true, chosen, never)
    _ : _ = compiler.return(result)
}
"

def staticIf : Case :=
  { tag := "C-Splice", name := "known_condition_drops_the_other_branch", source := staticIfSource,
    outcome := some (.returned (some (u 8 7))) }

def runtimeAssertSource : String := "
main : (value: std.u8) -> std.u8 = {
    limit_constant : std.u8 = 10
    limit : std.u8 = compiler.stages.comptime_to_runtime(limit_constant)
    ok : std.u1 = std.integer.is_less(value, limit)
    message : std.byte_pointer = \"x is small\"
    _ : void = compiler.diagnostics.assert(ok, message)
    _ : _ = compiler.return(value)
}
"

def runtimeAssert : Case :=
  { tag := "DG-Assert", name := "runtime_assertion_traps", source := runtimeAssertSource,
    arguments := [u 8 12], outcome := some (.trapped .unreachable) }

/-! ## Scripts

A root that ends with `compiler.halt()` is a script: its lines are the program's entry (`[L-Entry]`). -/

def scriptSource : String := "
doir : namespace = {
    trace : (value: std.u64) -> void
}
seven_constant : std.u64 = 7
seven : std.u64 = compiler.stages.comptime_to_runtime(seven_constant)
_ : void = doir.trace(seven)
_ : void = compiler.halt()
"

def script : Case :=
  { tag := "L-Entry", name := "script_root_is_the_entry", source := scriptSource, entry := "%root",
    outcome := some (.returned none), events := [.extern "doir.trace" [u 64 7] none] }

/-! ## Data -/

def aggregateSource : String := "
math : namespace = {
    vector2 : type = {
        x : std.i32
        y : std.i32
    }
    flip : (vector: vector2) -> vector2 = {
        x_value : std.i32 = std.extract_field(vector, vector2.x)
        y_value : std.i32 = std.extract_field(vector, vector2.y)
        result : vector2 = vector2(y_value, x_value)
        _ : _ = compiler.return(result)
    }
}
main : () -> std.i32 = {
    three : std.i32 = 3
    four : std.i32 = -4
    vector : math.vector2 = math.vector2(three, four)
    flipped_constant : math.vector2 = math.flip(vector)
    flipped : math.vector2 = compiler.stages.comptime_to_runtime(flipped_constant)
    slot : _ = std.stack.allocate(math.vector2)
    _ : void = std.pointers.store(slot, flipped)
    second : _ = std.types.field_pointer(slot, math.vector2.y)
    result : std.i32 = std.pointers.load(second)
    _ : _ = compiler.return(result)
}
"

def aggregate : Case :=
  { tag := "TF-Construct", name := "build_read_and_store_an_aggregate", source := aggregateSource,
    outcome := some (.returned (some (s 32 3))) }

def packedSource : String := "
bits : type = {
    flag : std.u1
    mode : two_bits
    rest : five_bits
}
two_bits : alias = std.u1
five_bits : alias = std.u8
_ : type = compiler.types.packed(bits)
main : () -> std.u8 = {
    flag_value : std.u1 = 1
    mode_value : std.u1 = 1
    rest_value : std.u8 = 3
    packed_constant : bits = bits(flag_value, mode_value, rest_value)
    packed : bits = compiler.stages.comptime_to_runtime(packed_constant)
    slot : _ = std.stack.allocate(bits)
    _ : void = std.pointers.store(slot, packed)
    byte : std.byte_pointer = std.reinterpret_bits(slot)
    raw : std.u8 = std.pointers.load(byte)
    _ : _ = compiler.return(raw)
}
"

-- 1 | 1 << 1 | 3 << 2 = 0b1111 = 15: packed fields share a byte (`[S-Field]`).
def packed : Case :=
  { tag := "M-Flag", name := "packed_modifier_changes_the_layout", source := packedSource,
    outcome := some (.returned (some (u 8 15))) }

def stringSource : String := "
main : () -> std.u8 = {
    text_constant : std.byte_pointer = \"hi\"
    text : std.byte_pointer = compiler.stages.comptime_to_runtime(text_constant)
    one_constant : std.u64 = 1
    one : std.u64 = compiler.stages.comptime_to_runtime(one_constant)
    second : std.byte_pointer = std.pointers.offset(text, one)
    character : std.u8 = std.pointers.load(second)
    _ : _ = compiler.return(character)
}
"

def strings : Case :=
  { tag := "V-Literal", name := "string_constant_is_static_bytes", source := stringSource,
    outcome := some (.returned (some (u 8 105))) }

/-! ## Numbers -/

def divideSource : String := "
main : (dividend: std.i32, divisor: std.i32) -> std.i32 = {
    quotient : std.i32 = std.integer.divide(dividend, divisor)
    _ : _ = compiler.return(quotient)
}
"

def divideByZero : Case :=
  { tag := "N-Div", name := "zero_divisor_traps", source := divideSource, arguments := [s 32 7, s 32 0],
    outcome := some (.trapped .divideByZero) }

def divideWraps : Case :=
  { tag := "N-Div", name := "int_min_by_minus_one_wraps", source := divideSource,
    arguments := [s 32 (-2147483648), s 32 (-1)], outcome := some (.returned (some (s 32 (-2147483648)))) }

/-- Folded at compile time by the same `[N-Float]` rules the program would run by. -/
def nanSource : String := "
main : () -> std.u1 = {
    zero : std.f64 = 0.0
    nan : std.f64 = std.float.divide(zero, zero)
    result_constant : std.u1 = std.float.is_not_equal(nan, nan)
    result : std.u1 = compiler.stages.comptime_to_runtime(result_constant)
    _ : _ = compiler.return(result)
}
"

def nan : Case :=
  { tag := "N-Float", name := "nan_is_not_equal_to_itself", source := nanSource,
    outcome := some (.returned (some (u 1 1))) }

def convertSource : String := "
main : (value: std.f64) -> std.i32 = {
    result : std.i32 = std.numbers.float_convert(value)
    _ : _ = compiler.return(result)
}
"

def convert : Case :=
  { tag := "N-FloatConvert", name := "float_to_integer_truncates", source := convertSource,
    arguments := [.float .f64 (BitVec.ofNat 64 (-2.75 : Float).toBits.toNat)],
    outcome := some (.returned (some (s 32 (-2)))) }

/-! ## Deferred blocks and the heap

A deferred block runs whenever its block is left, the last deferred first (`[B-Defer]`).
A collecting loop appends what its body yields to a heap buffer and yields a fat pointer (`[B-Collect]`, `[OS-Heap]`); its buffer pointer carries a finished flag in its low bit, and a loop left before it finishes frees what it collected. -/

def deferSource : String := "
doir : namespace = {
    trace : (value: std.u64) -> void
}
main : (early: std.u1) -> void = {
    one_constant : std.u64 = 1
    one : std.u64 = compiler.stages.comptime_to_runtime(one_constant)
    two_constant : std.u64 = 2
    two : std.u64 = compiler.stages.comptime_to_runtime(two_constant)
    three_constant : std.u64 = 3
    three : std.u64 = compiler.stages.comptime_to_runtime(three_constant)
    first : block = {
        _ : void = doir.trace(one)
        _ : _ = compiler.block_result(nothing)
    }
    second : block = {
        _ : void = doir.trace(two)
        _ : _ = compiler.block_result(nothing)
    }
    _ : void = std.defer(first)
    _ : void = std.defer(second)
    leave : block = {
        _ : _ = compiler.return(nothing)
    }
    stay : block = {
        _ : _ = compiler.block_result(nothing)
    }
    _ : void = std.if(early, leave, stay)
    _ : void = doir.trace(three)
    _ : _ = compiler.return(nothing)
}
"

def deferLifo : Case :=
  { tag := "B-Defer", name := "deferred_blocks_run_last_first", source := deferSource,
    arguments := [u 1 0], outcome := some (.returned none),
    events := [.extern "doir.trace" [u 64 3] none, .extern "doir.trace" [u 64 2] none,
               .extern "doir.trace" [u 64 1] none] }

def deferEarly : Case :=
  { deferLifo with
      name := "deferred_blocks_run_on_an_early_return", arguments := [u 1 1],
      events := [.extern "doir.trace" [u 64 2] none, .extern "doir.trace" [u 64 1] none] }

/-- Six values, so the buffer grows from four to eight; then the count and the last. -/
def collectSource : String := "
u64_pointer : type = compiler.types.pointer(std.u64)
main : () -> std.u64 = {
    zero_constant : std.u64 = 0
    zero : std.u64 = compiler.stages.comptime_to_runtime(zero_constant)
    one_constant : std.u64 = 1
    one : std.u64 = compiler.stages.comptime_to_runtime(one_constant)
    six_constant : std.u64 = 6
    six : std.u64 = compiler.stages.comptime_to_runtime(six_constant)
    ten_constant : std.u64 = 10
    ten : std.u64 = compiler.stages.comptime_to_runtime(ten_constant)
    counter : u64_pointer = std.stack.allocate(std.u64)
    _ : void = std.pointers.store(counter, zero)
    condition : block = {
        current : std.u64 = std.pointers.load(counter)
        more : std.u1 = std.integer.is_less(current, six)
        _ : _ = compiler.block_result(more)
    }
    body : block = {
        current : std.u64 = std.pointers.load(counter)
        next : std.u64 = std.integer.add(current, one)
        _ : void = std.pointers.store(counter, next)
        value : std.u64 = std.integer.add(current, ten)
        _ : _ = compiler.block_result(value)
    }
    items : u64_pointer = std.collect_while(condition, body)
    count : std.u64 = std.fat_pointers.size(items)
    forty_constant : std.i64 = 40
    forty : std.i64 = compiler.stages.comptime_to_runtime(forty_constant)
    last_at : u64_pointer = std.pointers.offset(items, forty)
    last : std.u64 = std.pointers.load(last_at)
    _ : void = std.fat_pointers.free(items)
    thousand_constant : std.u64 = 1000
    thousand : std.u64 = compiler.stages.comptime_to_runtime(thousand_constant)
    scaled : std.u64 = std.integer.multiply(count, thousand)
    result : std.u64 = std.integer.add(scaled, last)
    _ : _ = compiler.return(result)
}
"

def collectWhile : Case :=
  { tag := "B-Collect", name := "collect_into_a_growing_heap_buffer", source := collectSource,
    outcome := some (.returned (some (u 64 6015))) }

/-- A loop that returns from its body after `stop` elements, run ten times.
Each run's buffer grows to 8 KiB; if a run left its buffer behind, the eighth would find the 64 KiB heap full (`heapCapacity`), its loop would end at once, and it would return 0. -/
def collectLeaveSource : String := "
u64_pointer : type = compiler.types.pointer(std.u64)
collect_then_leave : (stop: std.u64) -> std.u64 = {
    zero_constant : std.u64 = 0
    zero : std.u64 = compiler.stages.comptime_to_runtime(zero_constant)
    one_constant : std.u64 = 1
    one : std.u64 = compiler.stages.comptime_to_runtime(one_constant)
    yes_constant : std.u1 = 1
    yes : std.u1 = compiler.stages.comptime_to_runtime(yes_constant)
    counter : u64_pointer = std.stack.allocate(std.u64)
    _ : void = std.pointers.store(counter, zero)
    condition : block = {
        _ : _ = compiler.block_result(yes)
    }
    body : block = {
        current : std.u64 = std.pointers.load(counter)
        done : std.u1 = std.integer.is_equal(current, stop)
        leave : block = {
            _ : _ = compiler.return(one)
        }
        keep : block = {
            _ : _ = compiler.block_result(nothing)
        }
        _ : void = std.if(done, leave, keep)
        next : std.u64 = std.integer.add(current, one)
        _ : void = std.pointers.store(counter, next)
        _ : _ = compiler.block_result(current)
    }
    items : u64_pointer = std.collect_while(condition, body)
    _ : _ = compiler.return(zero)
}
main : () -> std.u64 = {
    zero_constant : std.u64 = 0
    zero : std.u64 = compiler.stages.comptime_to_runtime(zero_constant)
    one_constant : std.u64 = 1
    one : std.u64 = compiler.stages.comptime_to_runtime(one_constant)
    runs_constant : std.u64 = 10
    runs : std.u64 = compiler.stages.comptime_to_runtime(runs_constant)
    stop_constant : std.u64 = 600
    stop : std.u64 = compiler.stages.comptime_to_runtime(stop_constant)
    runs_done : u64_pointer = std.stack.allocate(std.u64)
    total : u64_pointer = std.stack.allocate(std.u64)
    _ : void = std.pointers.store(runs_done, zero)
    _ : void = std.pointers.store(total, zero)
    condition : block = {
        runs_so_far : std.u64 = std.pointers.load(runs_done)
        more : std.u1 = std.integer.is_less(runs_so_far, runs)
        _ : _ = compiler.block_result(more)
    }
    body : block = {
        runs_so_far : std.u64 = std.pointers.load(runs_done)
        runs_after : std.u64 = std.integer.add(runs_so_far, one)
        _ : void = std.pointers.store(runs_done, runs_after)
        got : std.u64 = collect_then_leave(stop)
        so_far : std.u64 = std.pointers.load(total)
        sum : std.u64 = std.integer.add(so_far, got)
        _ : void = std.pointers.store(total, sum)
        _ : _ = compiler.block_result(nothing)
    }
    _ : void = std.while(condition, body)
    result : std.u64 = std.pointers.load(total)
    _ : _ = compiler.return(result)
}
"

def collectLeave : Case :=
  { tag := "B-Collect", name := "leaving_a_collecting_loop_frees_its_buffer",
    source := collectLeaveSource, outcome := some (.returned (some (u 64 10))) }

/-- More elements than the heap holds: the collection fails fast and yields null. -/
def collectRefusedSource : String := "
u64_pointer : type = compiler.types.pointer(std.u64)
main : () -> std.u1 = {
    zero_constant : std.u64 = 0
    zero : std.u64 = compiler.stages.comptime_to_runtime(zero_constant)
    one_constant : std.u64 = 1
    one : std.u64 = compiler.stages.comptime_to_runtime(one_constant)
    many_constant : std.u64 = 10000
    many : std.u64 = compiler.stages.comptime_to_runtime(many_constant)
    counter : u64_pointer = std.stack.allocate(std.u64)
    _ : void = std.pointers.store(counter, zero)
    condition : block = {
        current : std.u64 = std.pointers.load(counter)
        more : std.u1 = std.integer.is_less(current, many)
        _ : _ = compiler.block_result(more)
    }
    body : block = {
        current : std.u64 = std.pointers.load(counter)
        next : std.u64 = std.integer.add(current, one)
        _ : void = std.pointers.store(counter, next)
        _ : _ = compiler.block_result(current)
    }
    items : u64_pointer = std.collect_while(condition, body)
    refused : std.u1 = std.pointers.is_null(items)
    _ : _ = compiler.return(refused)
}
"

def collectRefused : Case :=
  { tag := "B-Collect", name := "refused_allocation_fails_fast_with_null",
    source := collectRefusedSource, outcome := some (.returned (some (u 1 1))) }

/-- A prototype in one opening of a namespace, its definition in another: the call binds to the definition, and no event is recorded (`[I-Extern]`, `[R-Merge]`). -/
def boundPrototypeSource : String := "
math : namespace = {
    twice : (value: std.u32) -> std.u32
}
main : () -> std.u32 = {
    four_constant : std.u32 = 4
    four : std.u32 = compiler.stages.comptime_to_runtime(four_constant)
    result : std.u32 = math.twice(four)
    _ : _ = compiler.return(result)
}
math : namespace = {
    twice : (value: std.u32) -> std.u32 = {
        result : std.u32 = std.integer.add(value, value)
        _ : _ = compiler.return(result)
    }
}
"

def boundPrototype : Case :=
  { tag := "I-Extern", name := "prototype_bound_by_a_later_definition",
    source := boundPrototypeSource, outcome := some (.returned (some (u 32 8))) }

/-! ## Integers, pointers and the stack

`std.reinterpret_bits` turns a pointer into its address and exposes the pointer's block; turned back, an address gets the provenance of the exposed live block holding it (`[MEM-Expose]`).
An address whose block was never exposed gives a pointer that cannot reach memory, and 0 gives null.
`std.stack.allocate(T, count)` allocates a run-time number of elements on the stack (`[MEM-Stack]`). -/

def pointerTypes : String := "
u32_pointer : type = compiler.types.pointer(std.u32)
"

/-- A pointer, turned into its address and back, reads what it pointed to. -/
def integerRoundTripSource : String := pointerTypes ++ "
main : () -> std.u32 = {
    cell : u32_pointer = std.stack.allocate(std.u32)
    value_constant : std.u32 = 42
    value : std.u32 = compiler.stages.comptime_to_runtime(value_constant)
    _ : void = std.pointers.store(cell, value)
    address : std.u64 = std.reinterpret_bits(cell)
    back : u32_pointer = std.reinterpret_bits(address)
    result : std.u32 = std.pointers.load(back)
    _ : _ = compiler.return(result)
}
"

def integerRoundTrip : Case :=
  { tag := "MEM-Expose", name := "pointer_to_integer_and_back", source := integerRoundTripSource,
    outcome := some (.returned (some (u 32 42))) }

/-- The address of `hidden` is computed from `shown`'s, which is exposed, and their difference, which exposes nothing.
The pointer made of it has no provenance, so loading through it is undefined, though the address is right. -/
def neverExposedSource : String := pointerTypes ++ "
main : () -> std.u32 = {
    hidden : u32_pointer = std.stack.allocate(std.u32)
    shown : u32_pointer = std.stack.allocate(std.u32)
    value_constant : std.u32 = 7
    value : std.u32 = compiler.stages.comptime_to_runtime(value_constant)
    _ : void = std.pointers.store(hidden, value)
    _ : void = std.pointers.store(shown, value)
    shown_address : std.u64 = std.reinterpret_bits(shown)
    distance : std.i64 = std.pointers.difference(shown, hidden)
    gap : std.u64 = std.reinterpret_bits(distance)
    hidden_address : std.u64 = std.integer.subtract(shown_address, gap)
    forged : u32_pointer = std.reinterpret_bits(hidden_address)
    result : std.u32 = std.pointers.load(forged)
    _ : _ = compiler.return(result)
}
"

def neverExposed : Case :=
  { tag := "MEM-Expose", name := "address_never_exposed_gives_no_access", source := neverExposedSource,
    outcome := some (.undefined "access through a pointer with no provenance") }

/-- The integer 0 becomes null. -/
def nullFromZeroSource : String := pointerTypes ++ "
main : () -> std.u1 = {
    zero_constant : std.u64 = 0
    zero : std.u64 = compiler.stages.comptime_to_runtime(zero_constant)
    pointer : u32_pointer = std.reinterpret_bits(zero)
    result : std.u1 = std.pointers.is_null(pointer)
    _ : _ = compiler.return(result)
}
"

def nullFromZero : Case :=
  { tag := "MEM-Expose", name := "zero_becomes_null", source := nullFromZeroSource,
    outcome := some (.returned (some (u 1 1))) }

/-- A stack buffer of `count` `u32`s, `count` an argument: the first and last elements are written and read back. -/
def stackBufferSource : String := pointerTypes ++ "
main : (count: std.u64) -> std.u32 = {
    buffer : u32_pointer = std.stack.allocate(std.u32, count)
    one_constant : std.u64 = 1
    one : std.u64 = compiler.stages.comptime_to_runtime(one_constant)
    four_constant : std.u64 = 4
    four : std.u64 = compiler.stages.comptime_to_runtime(four_constant)
    last_index : std.u64 = std.integer.subtract(count, one)
    last_offset : std.u64 = std.integer.multiply(last_index, four)
    last : u32_pointer = std.pointers.offset(buffer, last_offset)
    first_constant : std.u32 = 30
    first_value : std.u32 = compiler.stages.comptime_to_runtime(first_constant)
    last_constant : std.u32 = 12
    last_value : std.u32 = compiler.stages.comptime_to_runtime(last_constant)
    _ : void = std.pointers.store(buffer, first_value)
    _ : void = std.pointers.store(last, last_value)
    first_read : std.u32 = std.pointers.load(buffer)
    last_read : std.u32 = std.pointers.load(last)
    result : std.u32 = std.integer.add(first_read, last_read)
    _ : _ = compiler.return(result)
}
"

def stackBuffer : Case :=
  { tag := "MEM-Stack", name := "runtime_sized_stack_buffer", source := stackBufferSource,
    arguments := [u 64 5], outcome := some (.returned (some (u 32 42))) }

/-- The same buffer with no elements: its first store is past its end. -/
def stackBufferShort : Case :=
  { tag := "MEM-Stack", name := "runtime_sized_buffer_is_bounded", source := stackBufferSource,
    entry := "main", arguments := [u 64 0], outcome := some (.undefined "access outside its block") }

/-- A count whose buffer is larger than any stack traps rather than wrapping. -/
def stackBufferHuge : Case :=
  { tag := "MEM-Stack", name := "oversized_stack_buffer_traps", source := stackBufferSource,
    arguments := [u 64 (2 ^ 62)], outcome := some (.trapped .stackOverflow) }

/-! ## Threads

A thread runs a function `(ptr) -> u64` on a pointer, and its result comes back through `join` (`[OS-Thread]`).
Starting and joining order the threads' accesses, so a value the main thread stores before `start` is seen by the new thread, and one the new thread stores is seen after `join`; the second worker below sees what the main thread did between its two starts.
An access neither orders is a data race (`[MEM-Race]`).
Each program here must give its outcome under every schedule it lists; `fair` schedules give every ready thread a turn, which a program that spins needs. -/

/-- Schedules that alternate between two ready threads. -/
def fair : List Schedule := [roundRobin, fun k => 3 * k + 1]

/-- Every schedule these tests use: the fair ones and one that always runs the first ready thread, so the main thread runs until it waits. -/
def everySchedule : List Schedule := fair ++ [fun _ => 0]

def threadTypes : String := "
u64_pointer : type = compiler.types.pointer(std.u64)
u32_pointer : type = compiler.types.pointer(std.u32)
"

def startJoinSource : String := threadTypes ++ "
worker : (cell: u64_pointer) -> std.u64 = {
    forty_constant : std.u64 = 40
    forty : std.u64 = compiler.stages.comptime_to_runtime(forty_constant)
    _ : void = std.pointers.store(cell, forty)
    two_constant : std.u64 = 2
    two : std.u64 = compiler.stages.comptime_to_runtime(two_constant)
    _ : _ = compiler.return(two)
}
worker_type : type = (cell: u64_pointer) -> std.u64
worker_pointer : type = compiler.types.function_pointer(worker_type)
main : () -> std.u64 = {
    cell : u64_pointer = std.stack.allocate(std.u64)
    zero_constant : std.u64 = 0
    zero : std.u64 = compiler.stages.comptime_to_runtime(zero_constant)
    _ : void = std.pointers.store(cell, zero)
    address : worker_pointer = std.functions.address(worker)
    entry : worker_pointer = compiler.stages.comptime_to_runtime(address)
    thread : std.u64 = std.os.threads.start(entry, cell)
    returned : std.u64 = std.os.threads.join(thread)
    stored : std.u64 = std.pointers.load(cell)
    _ : void = std.pointers.store(cell, zero)
    again : std.u64 = std.os.threads.start(entry, cell)
    returned_again : std.u64 = std.os.threads.join(again)
    stored_again : std.u64 = std.pointers.load(cell)
    first : std.u64 = std.integer.add(stored, returned)
    second : std.u64 = std.integer.add(stored_again, returned_again)
    result : std.u64 = std.integer.add(first, second)
    _ : _ = compiler.return(result)
}
"

def startJoin : Case :=
  { tag := "OS-Thread", name := "start_then_join_orders_the_accesses", source := startJoinSource,
    outcome := some (.returned (some (u 64 84))), schedules := everySchedule }

/-- The main thread stores to the cell while the worker may be storing to it: neither store happens before the other, whichever runs first. -/
def raceSource : String := threadTypes ++ "
worker : (cell: u64_pointer) -> std.u64 = {
    forty_constant : std.u64 = 40
    forty : std.u64 = compiler.stages.comptime_to_runtime(forty_constant)
    _ : void = std.pointers.store(cell, forty)
    _ : _ = compiler.return(forty)
}
worker_type : type = (cell: u64_pointer) -> std.u64
worker_pointer : type = compiler.types.function_pointer(worker_type)
main : () -> std.u64 = {
    cell : u64_pointer = std.stack.allocate(std.u64)
    zero_constant : std.u64 = 0
    zero : std.u64 = compiler.stages.comptime_to_runtime(zero_constant)
    _ : void = std.pointers.store(cell, zero)
    address : worker_pointer = std.functions.address(worker)
    entry : worker_pointer = compiler.stages.comptime_to_runtime(address)
    thread : std.u64 = std.os.threads.start(entry, cell)
    _ : void = std.pointers.store(cell, zero)
    returned : std.u64 = std.os.threads.join(thread)
    _ : _ = compiler.return(returned)
}
"

def race : Case :=
  { tag := "MEM-Race", name := "unordered_stores_race", source := raceSource,
    outcome := some (.undefined "a data race"), schedules := everySchedule }

/-- `wait` gives 1 at once when the word is not what it expects, and `wake` with no sleepers wakes none. -/
def waitChangedSource : String := threadTypes ++ "
main : () -> std.u32 = {
    word : u32_pointer = std.stack.allocate(std.u32)
    zero_constant : std.u32 = 0
    zero : std.u32 = compiler.stages.comptime_to_runtime(zero_constant)
    one_constant : std.u32 = 1
    one : std.u32 = compiler.stages.comptime_to_runtime(one_constant)
    _ : void = std.pointers.store(word, zero)
    changed : std.u32 = std.os.threads.wait(word, one)
    woken : std.u32 = std.os.threads.wake(word, one)
    result : std.u32 = std.integer.add(changed, woken)
    _ : _ = compiler.return(result)
}
"

def waitChanged : Case :=
  { tag := "OS-Thread", name := "wait_on_a_changed_word_returns_at_once", source := waitChangedSource,
    outcome := some (.returned (some (u 32 1))) }

/-- The only thread waits, and nothing can wake it. -/
def deadlockSource : String := threadTypes ++ "
main : () -> std.u32 = {
    word : u32_pointer = std.stack.allocate(std.u32)
    zero_constant : std.u32 = 0
    zero : std.u32 = compiler.stages.comptime_to_runtime(zero_constant)
    _ : void = std.pointers.store(word, zero)
    result : std.u32 = std.os.threads.wait(word, zero)
    _ : _ = compiler.return(result)
}
"

def deadlock : Case :=
  { tag := "OS-Thread", name := "waiting_with_nobody_to_wake_deadlocks", source := deadlockSource,
    outcome := some .deadlocked }

/-- The sleeper sleeps on the first half of a cell; the main thread stores 5 into the second half, then wakes the word until it has woken one sleeper, and joins.
A wake before the sleeper sleeps wakes nobody, so the loop tries again; that needs a fair schedule.
The woken sleeper reads the second half: the wake that woke it released the store, and waking acquired it, so the read does not race. -/
def wakeSource : String := threadTypes ++ "
sleeper : (word: u32_pointer) -> std.u64 = {
    zero_constant : std.u32 = 0
    zero : std.u32 = compiler.stages.comptime_to_runtime(zero_constant)
    four_constant : std.u64 = 4
    four : std.u64 = compiler.stages.comptime_to_runtime(four_constant)
    _ : std.u32 = std.os.threads.wait(word, zero)
    data : u32_pointer = std.pointers.offset(word, four)
    value : std.u32 = std.pointers.load(data)
    result : std.u64 = std.numbers.widen(value)
    _ : _ = compiler.return(result)
}
sleeper_type : type = (word: u32_pointer) -> std.u64
sleeper_pointer : type = compiler.types.function_pointer(sleeper_type)
main : () -> std.u64 = {
    cell : u64_pointer = std.stack.allocate(std.u64)
    word : u32_pointer = std.reinterpret_bits(cell)
    zero_constant : std.u32 = 0
    zero : std.u32 = compiler.stages.comptime_to_runtime(zero_constant)
    one_constant : std.u32 = 1
    one : std.u32 = compiler.stages.comptime_to_runtime(one_constant)
    four_constant : std.u64 = 4
    four : std.u64 = compiler.stages.comptime_to_runtime(four_constant)
    five_constant : std.u32 = 5
    five : std.u32 = compiler.stages.comptime_to_runtime(five_constant)
    data : u32_pointer = std.pointers.offset(word, four)
    _ : void = std.pointers.store(word, zero)
    _ : void = std.pointers.store(data, zero)
    address : sleeper_pointer = std.functions.address(sleeper)
    entry : sleeper_pointer = compiler.stages.comptime_to_runtime(address)
    thread : std.u64 = std.os.threads.start(entry, word)
    _ : void = std.pointers.store(data, five)
    condition : block = {
        woken : std.u32 = std.os.threads.wake(word, one)
        more : std.u1 = std.integer.is_equal(woken, zero)
        _ : _ = compiler.block_result(more)
    }
    body : block = {
        _ : _ = compiler.block_result(nothing)
    }
    _ : void = std.while(condition, body)
    result : std.u64 = std.os.threads.join(thread)
    _ : _ = compiler.return(result)
}
"

def wake : Case :=
  { tag := "OS-Thread", name := "wake_a_sleeping_thread", source := wakeSource,
    outcome := some (.returned (some (u 64 5))), schedules := fair }

/-- The program ends when the main thread returns, though its worker still sleeps. -/
def mainEndsSource : String := threadTypes ++ "
sleeper : (word: u32_pointer) -> std.u64 = {
    zero_constant : std.u32 = 0
    zero : std.u32 = compiler.stages.comptime_to_runtime(zero_constant)
    _ : std.u32 = std.os.threads.wait(word, zero)
    none_constant : std.u64 = 0
    none : std.u64 = compiler.stages.comptime_to_runtime(none_constant)
    _ : _ = compiler.return(none)
}
sleeper_type : type = (word: u32_pointer) -> std.u64
sleeper_pointer : type = compiler.types.function_pointer(sleeper_type)
main : () -> std.u64 = {
    word : u32_pointer = std.stack.allocate(std.u32)
    zero_constant : std.u32 = 0
    zero : std.u32 = compiler.stages.comptime_to_runtime(zero_constant)
    _ : void = std.pointers.store(word, zero)
    address : sleeper_pointer = std.functions.address(sleeper)
    entry : sleeper_pointer = compiler.stages.comptime_to_runtime(address)
    thread : std.u64 = std.os.threads.start(entry, word)
    _ : _ = compiler.return(thread)
}
"

def mainEnds : Case :=
  { tag := "OS-Thread", name := "the_program_ends_with_the_main_thread", source := mainEndsSource,
    outcome := some (.returned (some (u 64 1))), schedules := everySchedule }

/-- Two joins of one thread: the second is undefined. -/
def joinTwiceSource : String := threadTypes ++ "
worker : (cell: u64_pointer) -> std.u64 = {
    one_constant : std.u64 = 1
    one : std.u64 = compiler.stages.comptime_to_runtime(one_constant)
    _ : _ = compiler.return(one)
}
worker_type : type = (cell: u64_pointer) -> std.u64
worker_pointer : type = compiler.types.function_pointer(worker_type)
main : () -> std.u64 = {
    cell : u64_pointer = std.stack.allocate(std.u64)
    address : worker_pointer = std.functions.address(worker)
    entry : worker_pointer = compiler.stages.comptime_to_runtime(address)
    thread : std.u64 = std.os.threads.start(entry, cell)
    first : std.u64 = std.os.threads.join(thread)
    second : std.u64 = std.os.threads.join(thread)
    _ : _ = compiler.return(second)
}
"

def joinTwice : Case :=
  { tag := "OS-Thread", name := "joining_a_thread_twice_is_undefined", source := joinTwiceSource,
    outcome := some (.undefined "joining twice"), schedules := everySchedule }

/-- Two workers read the cell; the main thread joins only the second before writing it.
The first worker's read does not happen before the write, so they race, even when the second worker read the cell after the first. -/
def raceWithEarlierReaderSource : String := threadTypes ++ "
reader : (cell: u64_pointer) -> std.u64 = {
    value : std.u64 = std.pointers.load(cell)
    _ : _ = compiler.return(value)
}
reader_type : type = (cell: u64_pointer) -> std.u64
reader_pointer : type = compiler.types.function_pointer(reader_type)
main : () -> std.u64 = {
    cell : u64_pointer = std.stack.allocate(std.u64)
    zero_constant : std.u64 = 0
    zero : std.u64 = compiler.stages.comptime_to_runtime(zero_constant)
    _ : void = std.pointers.store(cell, zero)
    address : reader_pointer = std.functions.address(reader)
    entry : reader_pointer = compiler.stages.comptime_to_runtime(address)
    first : std.u64 = std.os.threads.start(entry, cell)
    second : std.u64 = std.os.threads.start(entry, cell)
    _ : std.u64 = std.os.threads.join(second)
    _ : void = std.pointers.store(cell, zero)
    result : std.u64 = std.os.threads.join(first)
    _ : _ = compiler.return(result)
}
"

def raceWithEarlierReader : Case :=
  { tag := "MEM-Race", name := "a_write_races_with_an_unjoined_earlier_read",
    source := raceWithEarlierReaderSource, outcome := some (.undefined "a data race"),
    schedules := everySchedule }

/-- Host calls synchronize (`[OS-Thread]`): under the schedule that runs the first ready thread, the main thread stores to the cell after starting the worker and calls the host before the worker does, so the worker's read happens after the store.
Under a schedule that runs the worker first, the same accesses race, so the program as a whole is undefined; this case checks only the host's edge. -/
def hostEdgeSource : String := threadTypes ++ "
doir : namespace = {
    trace : (value: std.u64) -> void
}
worker : (cell: u64_pointer) -> std.u64 = {
    two_constant : std.u64 = 2
    two : std.u64 = compiler.stages.comptime_to_runtime(two_constant)
    _ : void = doir.trace(two)
    value : std.u64 = std.pointers.load(cell)
    _ : _ = compiler.return(value)
}
worker_type : type = (cell: u64_pointer) -> std.u64
worker_pointer : type = compiler.types.function_pointer(worker_type)
main : () -> std.u64 = {
    cell : u64_pointer = std.stack.allocate(std.u64)
    zero_constant : std.u64 = 0
    zero : std.u64 = compiler.stages.comptime_to_runtime(zero_constant)
    _ : void = std.pointers.store(cell, zero)
    address : worker_pointer = std.functions.address(worker)
    entry : worker_pointer = compiler.stages.comptime_to_runtime(address)
    thread : std.u64 = std.os.threads.start(entry, cell)
    value_constant : std.u64 = 42
    value : std.u64 = compiler.stages.comptime_to_runtime(value_constant)
    _ : void = std.pointers.store(cell, value)
    one_constant : std.u64 = 1
    one : std.u64 = compiler.stages.comptime_to_runtime(one_constant)
    _ : void = doir.trace(one)
    result : std.u64 = std.os.threads.join(thread)
    _ : _ = compiler.return(result)
}
"

def hostEdge : Case :=
  { tag := "OS-Thread", name := "host_calls_order_the_threads_that_make_them", source := hostEdgeSource,
    outcome := some (.returned (some (u 64 42))),
    events := [.extern "doir.trace" [u 64 1] none, .extern "doir.trace" [u 64 2] none],
    schedules := [fun _ => 0] }

/-- Two threads collect into heap buffers at once: each element's atomic add lets the other thread run (`[OS-Thread]`), so under a fair schedule their buffers grow, move and are freed interleaved, sharing one heap (`[OS-Heap]`).
A heap call is not a synchronizing operation, so no thread switches inside one; each thread gives 20 × 1000 plus its last element, 29, and the shared count is 40.
Each buffer starts with room for four elements, so it moves three times (`[B-Collect]`).
It is not among `threads`, whose runs are also checked against the memory model: its hundreds of heap accesses make an execution too large to check for consistency at build time. -/
def heapThreadsSource : String := threadTypes ++ "
collect_counting : (shared: u64_pointer) -> std.u64 = {
    zero_constant : std.u64 = 0
    zero : std.u64 = compiler.stages.comptime_to_runtime(zero_constant)
    one_constant : std.u64 = 1
    one : std.u64 = compiler.stages.comptime_to_runtime(one_constant)
    ten_constant : std.u64 = 10
    ten : std.u64 = compiler.stages.comptime_to_runtime(ten_constant)
    many_constant : std.u64 = 20
    many : std.u64 = compiler.stages.comptime_to_runtime(many_constant)
    counter : u64_pointer = std.stack.allocate(std.u64)
    _ : void = std.pointers.store(counter, zero)
    condition : block = {
        current : std.u64 = std.pointers.load(counter)
        more : std.u1 = std.integer.is_less(current, many)
        _ : _ = compiler.block_result(more)
    }
    body : block = {
        current : std.u64 = std.pointers.load(counter)
        next : std.u64 = std.integer.add(current, one)
        _ : void = std.pointers.store(counter, next)
        _ : std.u64 = std.atomics.add(shared, one, std.atomics.sequentially_consistent)
        value : std.u64 = std.integer.add(current, ten)
        _ : _ = compiler.block_result(value)
    }
    items : u64_pointer = std.collect_while(condition, body)
    count : std.u64 = std.fat_pointers.size(items)
    last_offset_constant : std.i64 = 152
    last_offset : std.i64 = compiler.stages.comptime_to_runtime(last_offset_constant)
    last_at : u64_pointer = std.pointers.offset(items, last_offset)
    last : std.u64 = std.pointers.load(last_at)
    _ : void = std.fat_pointers.free(items)
    thousand_constant : std.u64 = 1000
    thousand : std.u64 = compiler.stages.comptime_to_runtime(thousand_constant)
    scaled : std.u64 = std.integer.multiply(count, thousand)
    result : std.u64 = std.integer.add(scaled, last)
    _ : _ = compiler.return(result)
}
worker_type : type = (shared: u64_pointer) -> std.u64
worker_pointer : type = compiler.types.function_pointer(worker_type)
main : () -> std.u64 = {
    shared : u64_pointer = std.stack.allocate(std.u64)
    zero_constant : std.u64 = 0
    zero : std.u64 = compiler.stages.comptime_to_runtime(zero_constant)
    _ : void = std.pointers.store(shared, zero)
    address : worker_pointer = std.functions.address(collect_counting)
    entry : worker_pointer = compiler.stages.comptime_to_runtime(address)
    thread : std.u64 = std.os.threads.start(entry, shared)
    mine : std.u64 = collect_counting(shared)
    theirs : std.u64 = std.os.threads.join(thread)
    counted : std.u64 = std.pointers.load(shared)
    both : std.u64 = std.integer.add(mine, theirs)
    result : std.u64 = std.integer.add(both, counted)
    _ : _ = compiler.return(result)
}
"

def heapThreads : Case :=
  { tag := "OS-Heap", name := "two_threads_collect_on_one_heap", source := heapThreadsSource,
    outcome := some (.returned (some (u 64 40098))), schedules := everySchedule }

def threads : List Case :=
  [startJoin, race, raceWithEarlierReader, waitChanged, deadlock, wake, mainEnds, joinTwice, hostEdge]

/-! ## Atomics

An atomic operation is indivisible and synchronizes through its location (`[MEM-Atomic]`, `[MEM-Synchronize]`).
The programs share a `u64` cell: a `u32` flag in its first half and a `u32` of data in its second.
A thread that publishes data stores it, then releases the flag; a thread that sees the flag set has acquired the data, so reading it does not race. -/

/-- The worker writes the data and then sets the flag (or, with `dataFirst` false, sets the flag first); the main thread spins until it sees the flag, then reads the data.
The flag is set by a release store, or with `update` by an `atomic_add` that releases. -/
def messagePassingSource (dataFirst : Bool) (update : Bool := false) : String :=
  let storeData := "    _ : void = std.pointers.store(data, value)\n"
  let setFlag := if update then "    _ : std.u32 = std.atomics.add(word, one, std.atomics.release)\n"
    else "    _ : void = std.atomics.store(word, one, std.atomics.release)\n"
  threadTypes ++ "
worker : (word: u32_pointer) -> std.u64 = {
    four_constant : std.u64 = 4
    four : std.u64 = compiler.stages.comptime_to_runtime(four_constant)
    data : u32_pointer = std.pointers.offset(word, four)
    value_constant : std.u32 = 42
    value : std.u32 = compiler.stages.comptime_to_runtime(value_constant)
    one_constant : std.u32 = 1
    one : std.u32 = compiler.stages.comptime_to_runtime(one_constant)
" ++ (if dataFirst then storeData ++ setFlag else setFlag ++ storeData) ++ "    zero_constant : std.u64 = 0
    zero : std.u64 = compiler.stages.comptime_to_runtime(zero_constant)
    _ : _ = compiler.return(zero)
}
worker_type : type = (word: u32_pointer) -> std.u64
worker_pointer : type = compiler.types.function_pointer(worker_type)
main : () -> std.u64 = {
    cell : u64_pointer = std.stack.allocate(std.u64)
    word : u32_pointer = std.reinterpret_bits(cell)
    empty_constant : std.u64 = 0
    empty : std.u64 = compiler.stages.comptime_to_runtime(empty_constant)
    _ : void = std.pointers.store(cell, empty)
    zero_constant : std.u32 = 0
    zero : std.u32 = compiler.stages.comptime_to_runtime(zero_constant)
    four_constant : std.u64 = 4
    four : std.u64 = compiler.stages.comptime_to_runtime(four_constant)
    address : worker_pointer = std.functions.address(worker)
    entry : worker_pointer = compiler.stages.comptime_to_runtime(address)
    thread : std.u64 = std.os.threads.start(entry, word)
    condition : block = {
        flag : std.u32 = std.atomics.load(word, std.atomics.acquire)
        unset : std.u1 = std.integer.is_equal(flag, zero)
        _ : _ = compiler.block_result(unset)
    }
    body : block = {
        _ : _ = compiler.block_result(nothing)
    }
    _ : void = std.while(condition, body)
    data : u32_pointer = std.pointers.offset(word, four)
    value : std.u32 = std.pointers.load(data)
    _ : std.u64 = std.os.threads.join(thread)
    result : std.u64 = std.numbers.widen(value)
    _ : _ = compiler.return(result)
}
"

def messagePassing : Case :=
  { tag := "MEM-Synchronize", name := "release_store_publishes_data_to_acquire_load",
    source := messagePassingSource true, outcome := some (.returned (some (u 64 42))), schedules := fair }

def messagePassingUpdate : Case :=
  { tag := "MEM-Synchronize", name := "releasing_update_publishes_data",
    source := messagePassingSource true (update := true), outcome := some (.returned (some (u 64 42))),
    schedules := fair }

def messagePassingLate : Case :=
  { tag := "MEM-Race", name := "data_stored_after_the_release_races",
    source := messagePassingSource false, outcome := some (.undefined "a data race"), schedules := fair }

/-- The same with fences: the worker releases with a fence and sets the flag with an `atomic_add` that only acquires, so its write passes on what the fence released; the main thread reads the flag with an `atomic_add` of 0 that only releases, so it acquires nothing until its acquire fence.
Without that fence (`acquireFence` false), its read of the data races. -/
def fencesSource (acquireFence : Bool := true) : String := threadTypes ++ "
worker : (word: u32_pointer) -> std.u64 = {
    four_constant : std.u64 = 4
    four : std.u64 = compiler.stages.comptime_to_runtime(four_constant)
    data : u32_pointer = std.pointers.offset(word, four)
    value_constant : std.u32 = 42
    value : std.u32 = compiler.stages.comptime_to_runtime(value_constant)
    one_constant : std.u32 = 1
    one : std.u32 = compiler.stages.comptime_to_runtime(one_constant)
    _ : void = std.pointers.store(data, value)
    _ : void = std.atomics.fence(std.atomics.release)
    _ : std.u32 = std.atomics.add(word, one, std.atomics.acquire)
    zero_constant : std.u64 = 0
    zero : std.u64 = compiler.stages.comptime_to_runtime(zero_constant)
    _ : _ = compiler.return(zero)
}
worker_type : type = (word: u32_pointer) -> std.u64
worker_pointer : type = compiler.types.function_pointer(worker_type)
main : () -> std.u64 = {
    cell : u64_pointer = std.stack.allocate(std.u64)
    word : u32_pointer = std.reinterpret_bits(cell)
    empty_constant : std.u64 = 0
    empty : std.u64 = compiler.stages.comptime_to_runtime(empty_constant)
    _ : void = std.pointers.store(cell, empty)
    zero_constant : std.u32 = 0
    zero : std.u32 = compiler.stages.comptime_to_runtime(zero_constant)
    four_constant : std.u64 = 4
    four : std.u64 = compiler.stages.comptime_to_runtime(four_constant)
    address : worker_pointer = std.functions.address(worker)
    entry : worker_pointer = compiler.stages.comptime_to_runtime(address)
    thread : std.u64 = std.os.threads.start(entry, word)
    condition : block = {
        flag : std.u32 = std.atomics.add(word, zero, std.atomics.release)
        unset : std.u1 = std.integer.is_equal(flag, zero)
        _ : _ = compiler.block_result(unset)
    }
    body : block = {
        _ : _ = compiler.block_result(nothing)
    }
    _ : void = std.while(condition, body)
" ++ (if acquireFence then "    _ : void = std.atomics.fence(std.atomics.acquire)\n" else "") ++
"    data : u32_pointer = std.pointers.offset(word, four)
    value : std.u32 = std.pointers.load(data)
    _ : std.u64 = std.os.threads.join(thread)
    result : std.u64 = std.numbers.widen(value)
    _ : _ = compiler.return(result)
}
"

def fences : Case :=
  { tag := "MEM-Fence", name := "fences_publish_through_one_sided_updates", source := fencesSource,
    outcome := some (.returned (some (u 64 42))), schedules := fair }

def noAcquireFence : Case :=
  { tag := "MEM-Fence", name := "update_that_only_releases_does_not_acquire",
    source := fencesSource (acquireFence := false), outcome := some (.undefined "a data race"),
    schedules := fair }

/-- Two workers each add 1 to a counter three times; no update is lost. -/
def counterSource : String := threadTypes ++ "
worker : (counter: u64_pointer) -> std.u64 = {
    one_constant : std.u64 = 1
    one : std.u64 = compiler.stages.comptime_to_runtime(one_constant)
    _ : std.u64 = std.atomics.add(counter, one, std.atomics.acquire_release)
    _ : std.u64 = std.atomics.add(counter, one, std.atomics.acquire_release)
    _ : std.u64 = std.atomics.add(counter, one, std.atomics.sequentially_consistent)
    _ : _ = compiler.return(one)
}
worker_type : type = (counter: u64_pointer) -> std.u64
worker_pointer : type = compiler.types.function_pointer(worker_type)
main : () -> std.u64 = {
    counter : u64_pointer = std.stack.allocate(std.u64)
    zero_constant : std.u64 = 0
    zero : std.u64 = compiler.stages.comptime_to_runtime(zero_constant)
    _ : void = std.pointers.store(counter, zero)
    address : worker_pointer = std.functions.address(worker)
    entry : worker_pointer = compiler.stages.comptime_to_runtime(address)
    first : std.u64 = std.os.threads.start(entry, counter)
    second : std.u64 = std.os.threads.start(entry, counter)
    _ : std.u64 = std.os.threads.join(first)
    _ : std.u64 = std.os.threads.join(second)
    result : std.u64 = std.atomics.load(counter, std.atomics.sequentially_consistent)
    _ : _ = compiler.return(result)
}
"

def counter : Case :=
  { tag := "MEM-Atomic", name := "concurrent_atomic_adds_lose_nothing", source := counterSource,
    outcome := some (.returned (some (u 64 6))), schedules := everySchedule }

/-- Each read-modify-write gives the old value: 10 + 7 + 20 + 20 + 30 + 25 + 20 + 21. -/
def updatesSource : String := threadTypes ++ "
main : () -> std.u64 = {
    cell : u64_pointer = std.stack.allocate(std.u64)
    ten_constant : std.u64 = 10
    ten : std.u64 = compiler.stages.comptime_to_runtime(ten_constant)
    seven_constant : std.u64 = 7
    seven : std.u64 = compiler.stages.comptime_to_runtime(seven_constant)
    twenty_constant : std.u64 = 20
    twenty : std.u64 = compiler.stages.comptime_to_runtime(twenty_constant)
    ninety_nine_constant : std.u64 = 99
    ninety_nine : std.u64 = compiler.stages.comptime_to_runtime(ninety_nine_constant)
    thirty_constant : std.u64 = 30
    thirty : std.u64 = compiler.stages.comptime_to_runtime(thirty_constant)
    twenty_five_constant : std.u64 = 25
    twenty_five : std.u64 = compiler.stages.comptime_to_runtime(twenty_five_constant)
    five_constant : std.u64 = 5
    five : std.u64 = compiler.stages.comptime_to_runtime(five_constant)
    one_constant : std.u64 = 1
    one : std.u64 = compiler.stages.comptime_to_runtime(one_constant)
    _ : void = std.atomics.store(cell, ten, std.atomics.sequentially_consistent)
    a : std.u64 = std.atomics.exchange(cell, seven, std.atomics.acquire_release)
    b : std.u64 = std.atomics.compare_exchange(cell, seven, twenty, std.atomics.sequentially_consistent)
    c : std.u64 = std.atomics.compare_exchange(cell, seven, ninety_nine, std.atomics.acquire)
    d : std.u64 = std.atomics.maximum(cell, thirty, std.atomics.acquire_release)
    e : std.u64 = std.atomics.minimum(cell, twenty_five, std.atomics.acquire_release)
    f : std.u64 = std.atomics.subtract(cell, five, std.atomics.release)
    g : std.u64 = std.atomics.bitwise_or(cell, one, std.atomics.acquire)
    h : std.u64 = std.atomics.load(cell, std.atomics.acquire)
    ab : std.u64 = std.integer.add(a, b)
    cd : std.u64 = std.integer.add(c, d)
    ef : std.u64 = std.integer.add(e, f)
    gh : std.u64 = std.integer.add(g, h)
    abcd : std.u64 = std.integer.add(ab, cd)
    efgh : std.u64 = std.integer.add(ef, gh)
    result : std.u64 = std.integer.add(abcd, efgh)
    _ : _ = compiler.return(result)
}
"

def updates : Case :=
  { tag := "MEM-Atomic", name := "read_modify_writes_give_the_old_value", source := updatesSource,
    outcome := some (.returned (some (u 64 153))) }

/-- `atomic_minimum` on an `i32` compares signed, so −1 stays (unsigned, 1 would be smaller); `atomic_xor` with −1 makes it 0, `atomic_or` with 1 makes it 1, and `atomic_and` with 3 keeps 1.
A float cell adds 1.5 and 2.5.
The result is the `i32` plus the float's integer part: 1 + 4. -/
def signedAndFloatSource : String := "
i32_pointer : type = compiler.types.pointer(std.i32)
f64_pointer : type = compiler.types.pointer(std.f64)
main : () -> std.i32 = {
    cell : i32_pointer = std.stack.allocate(std.i32)
    minus_one_constant : std.i32 = -1
    minus_one : std.i32 = compiler.stages.comptime_to_runtime(minus_one_constant)
    one_constant : std.i32 = 1
    one : std.i32 = compiler.stages.comptime_to_runtime(one_constant)
    three_constant : std.i32 = 3
    three : std.i32 = compiler.stages.comptime_to_runtime(three_constant)
    _ : void = std.pointers.store(cell, minus_one)
    _ : std.i32 = std.atomics.minimum(cell, one, std.atomics.acquire_release)
    _ : std.i32 = std.atomics.bitwise_xor(cell, minus_one, std.atomics.acquire_release)
    _ : std.i32 = std.atomics.bitwise_or(cell, one, std.atomics.acquire_release)
    _ : std.i32 = std.atomics.bitwise_and(cell, three, std.atomics.acquire_release)
    signed : std.i32 = std.atomics.load(cell, std.atomics.acquire)
    real : f64_pointer = std.stack.allocate(std.f64)
    one_and_a_half : std.f64 = 1.5
    start : std.f64 = compiler.stages.comptime_to_runtime(one_and_a_half)
    two_and_a_half : std.f64 = 2.5
    step : std.f64 = compiler.stages.comptime_to_runtime(two_and_a_half)
    _ : void = std.pointers.store(real, start)
    _ : std.f64 = std.atomics.add(real, step, std.atomics.sequentially_consistent)
    sum : std.f64 = std.atomics.load(real, std.atomics.acquire)
    whole : std.i32 = std.numbers.truncate(sum)
    result : std.i32 = std.integer.add(signed, whole)
    _ : _ = compiler.return(result)
}
"

def signedAndFloat : Case :=
  { tag := "MEM-Atomic", name := "minimum_is_signed_and_floats_add", source := signedAndFloatSource,
    outcome := some (.returned (some (u 32 5))) }

/-- An atomic location is aligned to its size: a `u32` one byte into a cell, as a packed field may be, is not (`[WF-Atomic]`). -/
def misalignedSource : String := threadTypes ++ "
main : () -> std.u32 = {
    cell : u64_pointer = std.stack.allocate(std.u64)
    zero_constant : std.u64 = 0
    zero : std.u64 = compiler.stages.comptime_to_runtime(zero_constant)
    _ : void = std.pointers.store(cell, zero)
    word : u32_pointer = std.reinterpret_bits(cell)
    one_constant : std.u64 = 1
    one : std.u64 = compiler.stages.comptime_to_runtime(one_constant)
    inside : u32_pointer = std.pointers.offset(word, one)
    value : std.u32 = std.atomics.load(inside, std.atomics.acquire)
    _ : _ = compiler.return(value)
}
"

def misaligned : Case :=
  { tag := "MEM-Atomic", name := "misaligned_atomic_is_undefined", source := misalignedSource,
    outcome := some (.undefined "a misaligned atomic access") }

def atomics : List Case :=
  [messagePassing, messagePassingUpdate, messagePassingLate, fences, noAcquireFence, counter, updates,
   signedAndFloat, misaligned]

/-! ## Runs as executions of the memory model

Every threaded program above is also run recording its execution (`[MEM-Record]`), under each of its schedules.
The reference semantics refines Mizu's memory model when each recorded execution is consistent and the model finds a race in it exactly when the run reported one (`[Refine-Threads]`). -/

/-- Why a threaded case's recordings disagree with the model, if they do. -/
def Case.recordingProblems (c : Case) : List String :=
  match c.verdict, c.rejectRule with
  | .ok m, none =>
    match m.functions.findIdx? (·.name == c.entry) with
    | none => []
    | some f => c.schedules.filterMap fun schedule =>
      match runRecording m f c.arguments (schedule := schedule) with
      | (_, _, none) => none
      | (o, _, some x) =>
        let raced := match o with
          | .undefined reason => reason.startsWith "[MEM-Race]"
          | _ => false
        if !x.isConsistent then some s!"{c.name}: the recorded execution is not consistent"
        else if x.hasRace != raced then
          some s!"{c.name}: the model {if x.hasRace then "finds" else "does not find"} a race, the run {if raced then "reported" else "did not report"} one"
        else none
  | _, _ => []

set_option compiler.extract_closed false in
def recordingFailures (_ : Unit) : List String := (threads ++ atomics).flatMap Case.recordingProblems

#guard recordingFailures () == []

/-! ## Litmus tests as programs

Each litmus test of Mizu's memory model is also a DOIR program: thread `t` of the test is a function that runs its operations on `u64` cells, one per location, and returns the values its reads saw, four bits each; the main thread zeroes the cells, starts every thread, joins them, and packs their results eight bits a thread.
Under every schedule, the values must be an outcome the model allows, or, when the run is undefined, the model must find the test racy (`[Refine-Threads]`, `[MM-Litmus]`).
Interleaving gives only sequentially consistent outcomes, so this checks that the reference semantics never shows one the model forbids; that an engine shows the weak ones is its own business. -/

open MemoryModel in
def orderingName : MemoryModel.Ordering → String
  | .acquire => "std.atomics.acquire" | .release => "std.atomics.release"
  | .acquireRelease => "std.atomics.acquire_release"
  | .sequentiallyConsistent => "std.atomics.sequentially_consistent"
  | .nonAtomic => "std.atomics.sequentially_consistent"

open MemoryModel in
/-- The number of values thread `operations` reads. -/
def readCount (operations : List Operation) : Nat :=
  (operations.filter fun | .load .. | .fetchAdd .. => true | _ => false).length

open MemoryModel in
/-- The DOIR program of a litmus test over `locations` cells. -/
def litmusSource (locations : Nat) (threads : List (List Operation)) : String := Id.run do
  let constant (name : String) (n : Nat) :=
    s!"    {name}_constant : std.u64 = {n}\n    {name} : std.u64 = compiler.stages.comptime_to_runtime({name}_constant)\n"
  let cellsOf (indent : String) := String.join ((List.range locations).map fun l =>
    constant s!"offset_{l}" (8 * l) ++ s!"{indent}location_{l} : u64_pointer = std.pointers.offset(cells, offset_{l})\n")
  let mut source := "\nu64_pointer : type = compiler.types.pointer(std.u64)\n"
  for (operations, t) in threads.zipIdx do
    let mut body := cellsOf "    "
    let mut reads : List String := []
    for (operation, k) in operations.zipIdx do
      match operation with
      | .store l v o =>
        body := body ++ constant s!"value_{k}" v
        body := body ++ (if o == .nonAtomic then s!"    _ : void = std.pointers.store(location_{l}, value_{k})\n"
          else s!"    _ : void = std.atomics.store(location_{l}, value_{k}, {orderingName o})\n")
      | .load l o =>
        body := body ++ (if o == .nonAtomic then s!"    read_{k} : std.u64 = std.pointers.load(location_{l})\n"
          else s!"    read_{k} : std.u64 = std.atomics.load(location_{l}, {orderingName o})\n")
        reads := reads ++ [s!"read_{k}"]
      | .fetchAdd l v o =>
        body := body ++ constant s!"value_{k}" v
        body := body ++ s!"    read_{k} : std.u64 = std.atomics.add(location_{l}, value_{k}, {orderingName o})\n"
        reads := reads ++ [s!"read_{k}"]
      | .fence o => body := body ++ s!"    _ : void = std.atomics.fence({orderingName o})\n"
    -- The reads, four bits each: the first read in the low bits.
    body := body ++ constant "packed_zero" 0
    let mut packed := "packed_zero"
    for (read, j) in reads.zipIdx do
      body := body ++ constant s!"scale_{j}" (16 ^ j)
      body := body ++ s!"    scaled_{j} : std.u64 = std.integer.multiply({read}, scale_{j})\n"
      body := body ++ s!"    packed_{j} : std.u64 = std.integer.add({packed}, scaled_{j})\n"
      packed := s!"packed_{j}"
    source := source ++ s!"thread_{t} : (cells: u64_pointer) -> std.u64 = \{\n{body}    _ : _ = compiler.return({packed})\n}\n"
  source := source ++ "thread_type : type = (cells: u64_pointer) -> std.u64\nthread_pointer : type = compiler.types.function_pointer(thread_type)\n"
  source := source ++ s!"cell_count : std.u64 = {locations}\ncell_array : type = compiler.types.array(std.u64, cell_count)\n"
  source := source ++ "cell_array_pointer : type = compiler.types.pointer(cell_array)\n"
  let mut main := "    storage : cell_array_pointer = std.stack.allocate(cell_array)\n"
  main := main ++ "    cells : u64_pointer = std.reinterpret_bits(storage)\n"
  main := main ++ cellsOf "    " ++ constant "zero" 0
  for l in List.range locations do
    main := main ++ s!"    _ : void = std.pointers.store(location_{l}, zero)\n"
  for t in List.range threads.length do
    main := main ++ s!"    address_{t} : thread_pointer = std.functions.address(thread_{t})\n"
    main := main ++ s!"    entry_{t} : thread_pointer = compiler.stages.comptime_to_runtime(address_{t})\n"
    main := main ++ s!"    started_{t} : std.u64 = std.os.threads.start(entry_{t}, cells)\n"
  let mut result := "zero"
  for t in List.range threads.length do
    main := main ++ s!"    joined_{t} : std.u64 = std.os.threads.join(started_{t})\n"
    main := main ++ constant s!"shift_{t}" (256 ^ t)
    main := main ++ s!"    shifted_{t} : std.u64 = std.integer.multiply(joined_{t}, shift_{t})\n"
    main := main ++ s!"    result_{t} : std.u64 = std.integer.add({result}, shifted_{t})\n"
    result := s!"result_{t}"
  source := source ++ s!"main : () -> std.u64 = \{\n{main}    _ : _ = compiler.return({result})\n}\n"
  return source

open MemoryModel in
/-- The values a litmus program's result packs, in thread order, then program order. -/
def litmusReads (threads : List (List Operation)) (result : Nat) : List Nat :=
  threads.zipIdx.flatMap fun (operations, t) =>
    let packed := result / 256 ^ t % 256
    (List.range (readCount operations)).map fun j => packed / 16 ^ j % 16

/-- Schedules for the litmus programs: fair ones, and ones that run a thread as long as they can. -/
def litmusSchedules : List Schedule :=
  [roundRobin, fun k => 3 * k + 1, fun _ => 0, fun k => k / 2, fun k => 7 * k + 3, fun k => k * k + 2]

open MemoryModel in
/-- Why the program of a litmus test shows something the model does not allow, if it does. -/
def litmusProblems (name : String) (locations : Nat) (threads : List (List Operation)) : List String :=
  match Lower.checkSource (litmusSource locations threads) with
  | .error d => [s!"{name}: rejected {d}"]
  | .ok m =>
    match m.functions.findIdx? (·.name == "main") with
    | none => [s!"{name}: no main"]
    | some f => litmusSchedules.filterMap fun schedule =>
      match (Doir.run m f [] (schedule := schedule)).1 with
      | .returned (some (.int _ bits)) =>
        let reads := litmusReads threads bits.toNat
        if litmusAllowed locations threads reads then none
        else some s!"{name}: the reads {reads} are not an outcome the model allows"
      | .undefined reason =>
        if (behaviours locations threads).racy then none
        else some s!"{name}: undefined ({reason}), but the model finds no race"
      | o => some s!"{name}: {o.render}"

open MemoryModel in
set_option compiler.extract_closed false in
def litmusFailures (_ : Unit) : List String :=
  litmusProblems "message_passing" 2 (MemoryModel.messagePassing .release) ++
  litmusProblems "message_passing_plain_data" 2 (MemoryModel.messagePassing .nonAtomic) ++
  litmusProblems "store_buffering" 2 (storeBuffering .acquireRelease false) ++
  litmusProblems "store_buffering_sequentially_consistent" 2 (storeBuffering .sequentiallyConsistent false) ++
  litmusProblems "store_buffering_fenced" 2 (storeBuffering .acquireRelease true) ++
  litmusProblems "load_buffering" 2 loadBuffering ++
  litmusProblems "independent_reads" 2 (independentReads .acquireRelease) ++
  litmusProblems "independent_reads_sequentially_consistent" 2 (independentReads .sequentiallyConsistent) ++
  litmusProblems "read_read_coherence" 1 readRead ++
  litmusProblems "two_adds" 1 twoAdds

#guard litmusFailures () == []

/-! ## Rejected programs -/

def reject (tag name rule source : String) : Case :=
  { tag, name, source, rejectRule := some rule }

def rejects : List Case := [
  reject "I-Extern" "prototype_and_definition_disagree" "I-Extern" "
math : namespace = {
    twice : (value: std.u32) -> std.u32
}
math : namespace = {
    twice : (value: std.u64) -> std.u64 = {
        result : std.u64 = std.integer.add(value, value)
        _ : _ = compiler.return(result)
    }
}
",
  reject "I-Extern" "function_defined_in_two_openings" "I-Extern" "
math : namespace = {
    one : () -> std.u32 = {
        result_constant : std.u32 = 1
        result : std.u32 = compiler.stages.comptime_to_runtime(result_constant)
        _ : _ = compiler.return(result)
    }
}
math : namespace = {
    one : () -> std.u32 = {
        result_constant : std.u32 = 2
        result : std.u32 = compiler.stages.comptime_to_runtime(result_constant)
        _ : _ = compiler.return(result)
    }
}
",
  reject "WF-Marker" "binding_named_type" "WF-Marker" "
main : () -> void = {
    type : std.u32 = 1
    _ : _ = compiler.return(nothing)
}
",
  reject "WF-Marker" "parameter_named_block" "WF-Marker" "
give_back : (block: std.u32) -> std.u32 = {
    _ : _ = compiler.return(block)
}
",
  reject "WF-Unique" "name_declared_twice" "WF-Unique" "
main : () -> void = {
    value : std.u8 = 1
    value : std.u8 = 2
    _ : _ = compiler.return(nothing)
}",
  reject "WF-Val" "namespace_bound_to_a_constant" "WF-Val" "
group : namespace = 5
",
  reject "WF-Term" "block_without_terminator" "WF-Term" "
main : () -> void = {
    value : std.u8 = 1
}",
  reject "WF-Term" "line_after_return" "WF-Term" "
main : () -> void = {
    _ : _ = compiler.return(nothing)
    value : std.u8 = 1
}",
  reject "R-Unqual" "value_read_before_it_is_bound" "R-Unqual" "
main : () -> std.u8 = {
    doubled : std.u8 = std.integer.add(value, value)
    value : std.u8 = 1
    _ : _ = compiler.return(doubled)
}",
  reject "B-Inline" "block_passed_as_a_value" "B-Inline" "
use : (value: std.u8) -> void = {
    _ : _ = compiler.return(nothing)
}
main : () -> void = {
    body : block = {
        _ : _ = compiler.block_result(nothing)
    }
    _ : void = use(body)
    _ : _ = compiler.return(nothing)
}",
  reject "D-Return" "if_value_without_a_named_type" "D-Return" "
main : (condition: std.u1) -> void = {
    branch : block = {
        _ : _ = compiler.block_result(nothing)
    }
    result : _ = std.if(condition, branch, branch)
    _ : _ = compiler.return(nothing)
}",
  reject "V-Literal" "constant_out_of_range" "V-Literal" "
main : () -> std.u8 = {
    value : std.u8 = 256
    _ : _ = compiler.return(value)
}",
  reject "B-Tail" "tail_call_through_a_pointer_of_other_return_type" "B-Tail" "
wide : type = () -> std.u64
wide_pointer : type = compiler.types.function_pointer(wide)
seven : wide = {
    value_constant : std.u64 = 7
    value : std.u64 = compiler.stages.comptime_to_runtime(value_constant)
    _ : _ = compiler.return(value)
}
main : () -> std.u32 = {
    address : wide_pointer = std.functions.address(seven)
    target : wide_pointer = compiler.stages.comptime_to_runtime(address)
    result : std.u64 = compiler.calls.tail(target)
}",
  reject "B-Tail" "tail_call_through_a_pointer_inside_a_loop" "B-Tail" "
action : type = () -> void
action_pointer : type = compiler.types.function_pointer(action)
main : action = {
    address : action_pointer = std.functions.address(main)
    target : action_pointer = compiler.stages.comptime_to_runtime(address)
    condition : block = {
        _ : _ = compiler.block_result(std.true)
    }
    body : block = {
        result : void = compiler.calls.tail(target)
    }
    _ : void = std.while(condition, body)
    _ : _ = compiler.return(nothing)
}",
  reject "B-Tail" "tail_call_inside_a_loop" "B-Tail" "
main : () -> void = {
    condition : block = {
        _ : _ = compiler.block_result(std.true)
    }
    body : block = {
        result : void = compiler.calls.tail(main)
    }
    _ : void = std.while(condition, body)
    _ : _ = compiler.return(nothing)
}",
  reject "C-Specialize" "address_of_a_generic_function" "C-Specialize" "
id : (T: deduced type, value: T) -> T = {
    _ : _ = compiler.return(value)
}
main : () -> void = {
    address : _ = std.functions.address(id)
    _ : _ = compiler.return(nothing)
}",
  reject "TF-Name" "function_used_as_a_type" "TF-Name" "
action : () -> void = {
    _ : _ = compiler.return(nothing)
}
main : () -> void = {
    value : action = 1
    _ : _ = compiler.return(nothing)
}",
  reject "Q-Cycle" "alias_cycle" "Q-Cycle" "
first_alias : alias = second_alias
second_alias : alias = first_alias
main : () -> void = {
    value : first_alias = 1
    _ : _ = compiler.return(nothing)
}",
  reject "Q-Cycle" "value_that_needs_itself" "Q-Cycle" "
first : std.u32 = std.integer.add(second, second)
second : std.u32 = std.integer.add(first, first)
",
  reject "WF-Type" "mixed_operand_widths" "WF-Type" "
main : () -> std.u32 = {
    wide_value : std.u32 = 1
    narrow_value : std.u8 = 1
    sum : std.u32 = std.integer.add(wide_value, narrow_value)
    _ : _ = compiler.return(sum)
}",
  reject "WF-Type" "load_through_a_pointer_of_another_type" "WF-Type" "
main : () -> std.u32 = {
    cell : _ = std.stack.allocate(std.u8)
    result : std.u32 = std.pointers.load(cell)
    _ : _ = compiler.return(result)
}",
  reject "WF-ToRuntime" "constant_as_a_runtime_operand" "WF-ToRuntime" "
main : (value: std.u32) -> std.u32 = {
    one : std.u32 = 1
    result : std.u32 = std.integer.add(value, one)
    _ : _ = compiler.return(result)
}",
  reject "C-Comptime" "runtime_value_for_a_comptime_parameter" "C-Comptime" "
scale : (value: std.u32, factor: comptime std.u32) -> std.u32 = {
    _ : _ = compiler.return(value)
}
main : (value: std.u32) -> std.u32 = {
    result : std.u32 = scale(value, value)
    _ : _ = compiler.return(result)
}",
  reject "C-Call" "namespace_value_calls_a_prototype" "C-Call" "
doir : namespace = {
    trace : (value: std.u64) -> void
}
one : std.u64 = 1
_ : void = doir.trace(one)
",
  reject "C-Call" "folded_call_traps" "C-Call" "
divide : (dividend: std.u32, divisor: std.u32) -> std.u32 = {
    quotient : std.u32 = std.integer.divide(dividend, divisor)
    _ : _ = compiler.return(quotient)
}
one : std.u32 = 1
zero : std.u32 = 0
oops : std.u32 = divide(one, zero)
",
  reject "DG-Assert" "known_false_assertion" "DG-Assert" "
message : std.byte_pointer = \"never\"
_ : void = compiler.diagnostics.assert(std.false, message)
",
  reject "D-Deduce" "unsolved_deduced_parameter" "D-Deduce" "
make : (T: deduced type) -> void = {
    _ : _ = compiler.return(nothing)
}
main : () -> void = {
    _ : void = make()
    _ : _ = compiler.return(nothing)
}",
  reject "V-Move" "read_after_move" "V-Move" "
main : (value: std.u32) -> std.u32 = {
    moved : std.u32 = compiler.move(value)
    copied : std.u32 = compiler.copy(value)
    _ : _ = compiler.return(copied)
}",
  reject "V-Move" "move_inside_a_loop" "V-Move" "
main : (value: std.u32) -> void = {
    condition : block = {
        _ : _ = compiler.block_result(std.false)
    }
    body : block = {
        moved : std.u32 = compiler.move(value)
        _ : _ = compiler.block_result(nothing)
    }
    _ : void = std.while(condition, body)
    _ : _ = compiler.return(nothing)
}",
  reject "L-Entry" "halt_outside_a_script_root" "L-Entry" "
main : () -> void = {
    _ : void = compiler.halt()
}",
  reject "WF-Arg" "nested_call_argument" "WF-Arg" "
main : () -> std.u32 = {
    sum : std.u32 = std.integer.add(1, 2)
    _ : _ = compiler.return(sum)
}",
  -- DOIR IR writes a tail call as `compiler.calls.tail(f, x)`; `tail` is surface sugar only.
  reject "P-Read" "tail_keyword_in_ir" "P-Read" "
count : (remaining: std.u64) -> std.u64 = {
    result : std.u64 = tail count(remaining)
}",
  reject "WF-Atomic" "atomic_load_does_not_release" "WF-Atomic" "
cell_pointer : type = compiler.types.pointer(std.u32)
main : (cell: cell_pointer) -> std.u32 = {
    value : std.u32 = std.atomics.load(cell, std.atomics.release)
    _ : _ = compiler.return(value)
}",
  reject "WF-Atomic" "no_bitwise_atomics_on_floats" "WF-Atomic" "
cell_pointer : type = compiler.types.pointer(std.f32)
main : (cell: cell_pointer, mask: std.f32) -> std.f32 = {
    old : std.f32 = std.atomics.bitwise_or(cell, mask, std.atomics.acquire)
    _ : _ = compiler.return(old)
}",
  reject "WF-Atomic" "ordering_is_a_std_atomics_constant" "WF-Atomic" "
cell_pointer : type = compiler.types.pointer(std.u32)
main : (cell: cell_pointer, ordering: std.u8) -> std.u32 = {
    value : std.u32 = std.atomics.load(cell, ordering)
    _ : _ = compiler.return(value)
}",
  reject "WF-Type" "pointer_from_a_narrow_integer" "WF-Type" "
u32_pointer : type = compiler.types.pointer(std.u32)
main : (address: std.u32) -> std.u1 = {
    pointer : u32_pointer = std.reinterpret_bits(address)
    result : std.u1 = std.pointers.is_null(pointer)
    _ : _ = compiler.return(result)
}",
  reject "MEM-Stack" "stack_count_is_a_u64" "WF-Type" "
u32_pointer : type = compiler.types.pointer(std.u32)
main : (count: std.u32) -> std.u1 = {
    buffer : u32_pointer = std.stack.allocate(std.u32, count)
    result : std.u1 = std.pointers.is_null(buffer)
    _ : _ = compiler.return(result)
}",
  reject "MEM-Stack" "stack_allocate_takes_at_most_a_count" "WF-Type" "
u32_pointer : type = compiler.types.pointer(std.u32)
main : (count: std.u64) -> std.u1 = {
    buffer : u32_pointer = std.stack.allocate(std.u32, count, count)
    result : std.u1 = std.pointers.is_null(buffer)
    _ : _ = compiler.return(result)
}",
  reject "P-Read" "unterminated_block" "P-Read" "
main : () -> void = {
    _ : _ = compiler.return(nothing)
"]

def all : List Case :=
  [factorial, factorialZero, ifValue, guardTaken, guardSkipped, loopReturn, forArray, recursion, overflow,
   countdown, threaded, defaults, indirect, externTrace, unwind, fold, generic, assertDeduce, packs, spliceReturn,
   spliceFallThrough, staticIf, runtimeAssert, script, aggregate, packed, strings, divideByZero,
   divideWraps, nan, convert, deferLifo, deferEarly, collectWhile, collectLeave, collectRefused, boundPrototype,
   heapThreads, integerRoundTrip, neverExposed, nullFromZero, stackBuffer, stackBufferShort, stackBufferHuge] ++
  threads ++ atomics ++ rejects

-- A function, not a constant, and kept out of closed-term extraction: a compiled program computes its constants when it starts, and these run every example.
set_option compiler.extract_closed false in
def failures (_ : Unit) : List String := (all.filter (!·.passes)).map Case.report

#guard failures () == []

end Doir.Programs
