/// Regenerates `mizu.doir` - the DOIR-level binding for every Mizu
/// instruction, plus the lowering schedule that file installs. Ported from
/// mizu_gen/gen.cpp.
///
/// This has to be re-run whenever the Mizu dependency changes, because the
/// ids it bakes into the generated file are `doirLookup`'s, which are fixed
/// at *compile* time from Mizu's own module list (plus DOIR's four extra
/// instructions, which take the ids immediately after Mizu's - see
/// doir.mizu.instructions).
///
/// The names it emits are the C++ Mizu spellings (`debug_print`,
/// `load_immediate`, ...), not D's camelCase ones, so existing `.doir` sources
/// keep working; only the numeric ids change.
///
/// The output is byte-for-byte what `mizu.doir` holds, so a regeneration that
/// changes nothing else diffs as nothing.
module tools.mizu_gen;

import core.stdc.stdio : printf;

import doir.interface_ : Flags;
import doir.mizu.instructions : doirLookup;
import fp.pointer : notFound;

@nogc nothrow:


/// Every instruction to bind, in the order the generated file lists them.
/// These are `doirLookup` names (D spellings); `snakeCase` below converts
/// each one for the DOIR side.
private static immutable string[100] program = [
	"findLabel",
	"debugPrint",
	"debugPrintBinary",
	"halt",
	"convertToU64",
	"convertToU32",
	"convertToU16",
	"convertToU8",
	"stackLoadU64",
	"stackStoreU64",
	"stackLoadU32",
	"stackStoreU32",
	"stackLoadU16",
	"stackStoreU16",
	"stackLoadU8",
	"stackStoreU8",
	"stackPush",
	"stackPushImmediate",
	"stackPop",
	"stackPopImmediate",
	"offsetOfStackBottom",
	"jumpRelative",
	"jumpRelativeImmediate",
	"jumpTo",
	"branchRelative",
	"branchRelativeImmediate",
	"branchTo",
	"setIfEqual",
	"setIfNotEqual",
	"setIfLess",
	"setIfLessSigned",
	"setIfGreaterEqual",
	"setIfGreaterEqualSigned",
	"add",
	"subtract",
	"multiply",
	"divide",
	"modulus",
	"shiftLeft",
	"shiftRightLogical",
	"shiftRightArithmetic",
	"bitwiseXor",
	"bitwiseAnd",
	"bitwiseOr",

	// `mizu.instructions.dbg`.
	"breakpoint",

	// `mizu.instructions.unsafe`. `copyMemory` and `setMemory` are left out:
	// both read `out_` as the *destination pointer* rather than writing a
	// result to it, and every binding here puts the assembler's return
	// register there. They need a shape of their own before they can be bound.
	// The `pointer{Load,Store}*` family below is what dereferences a pointer
	// instead: the `stack_load_*` / `stack_store_*` operands with an address
	// in place of the offset, so `out_` stays an output and the shapes here
	// already fit.
	"allocate",
	"freeAllocated",
	"allocateFatPointer",
	"freeFatPointer",
	"pointerToStack",
	"pointerToStackBottom",
	"pointerToRegister",
	"pointerLoadU64",
	"pointerStoreU64",
	"pointerLoadU32",
	"pointerStoreU32",
	"pointerLoadU16",
	"pointerStoreU16",
	"pointerLoadU8",
	"pointerStoreU8",

	// `mizu.instructions.f32`.
	"convertToF32",
	"convertSignedToF32",
	"convertFromF32",
	"convertSignedFromF32",
	"addF32",
	"subtractF32",
	"multiplyF32",
	"divideF32",
	"maxF32",
	"minF32",
	"sqrtF32",
	"setIfEqualF32",
	"setIfNotEqualF32",
	"setIfLessF32",
	"setIfGreaterEqualF32",
	"setIfNegativeF32",
	"setIfPositiveF32",
	"setIfInfinityF32",
	"setIfNanF32",

	// `mizu.instructions.f64`.
	"convertF32ToF64",
	"convertF64ToF32",
	"convertToF64",
	"convertSignedToF64",
	"convertFromF64",
	"convertSignedFromF64",
	"addF64",
	"subtractF64",
	"multiplyF64",
	"divideF64",
	"maxF64",
	"minF64",
	"sqrtF64",
	"setIfEqualF64",
	"setIfNotEqualF64",
	"setIfLessF64",
	"setIfGreaterEqualF64",
	"setIfNegativeF64",
	"setIfPositiveF64",
	"setIfInfinityF64",
	"setIfNanF64",
];

/// DOIR's own four, which the generated file nests in a `doir` namespace of
/// its own so they read as `mizu.doir.execute` rather than sitting beside
/// Mizu's instructions as `mizu.doir_execute`.
private static immutable string[42] doirProgram = [
	"setModule",
	"attachComptimeNumberI64",
	"execute",
	"executeIf",

	// The store, exposed to a comptime program - `standard.doir`'s `meta`,
	// `types`, `attribute` and `diagnostic` namespaces, which until now had
	// only a `compiler.*` spelling and so could not be implemented by a
	// program at all.
	"reflect",
	"unreflectAlias",
	"typeBase",
	"typeIs",
	"typeSizeBits",
	"typeAlignBits",
	"typeSetFlags",
	"typeComptime",
	"typeUnion",
	"typeNeverMonomorphize",
	"typeAlwaysInline",
	"typeAlwaysFlatten",
	"typeNoComptime",
	"typePure",
	"typeMakeUnique",
	"typeSetAttributeId",
	"typeAttributeId",
	"typePointer",
	"typeArray",
	"entityRename",
	"internName",
	"labelToImmediate",
	"sourceLocationFile",
	"sourceLocationStartByte",
	"sourceLocationEndByte",
	"sourceLocationStartLine",
	"sourceLocationStartColumn",
	"sourceLocationEndLine",
	"sourceLocationEndColumn",
	"diagnosticInfo",
	"diagnosticWarning",
	"diagnosticError",

	// Last, because `doirLookup` numbers by declaration order and the ids
	// below are baked into the generated file: a name inserted above these
	// renumbers everything after it.
	"fieldOffsetBits",
	"argumentCount",
	"argument",
	"parameter",
	"typeEquivalent",
	"typeConvertible",
];

private static immutable string[54] singleOperandOps = [
	"debugPrint", "debugPrintBinary", "convertToU64", "convertToU32", "convertToU16",
	"convertToU8", "stackLoadU64", "stackLoadU32", "stackLoadU16", "stackLoadU8",
	"stackPush", "stackPop", "offsetOfStackBottom", "jumpRelative", "jumpTo",
	"setModule",

	"allocate", "freeAllocated", "pointerToStack", "pointerToStackBottom",
	"pointerToRegister",
	"pointerLoadU64", "pointerLoadU32", "pointerLoadU16", "pointerLoadU8",

	"convertToF32", "convertSignedToF32", "convertFromF32", "convertSignedFromF32",
	"sqrtF32", "setIfNegativeF32", "setIfPositiveF32", "setIfInfinityF32", "setIfNanF32",

	"convertF32ToF64", "convertF64ToF32", "convertToF64", "convertSignedToF64",
	"convertFromF64", "convertSignedFromF64", "sqrtF64", "setIfNegativeF64",
	"setIfPositiveF64", "setIfInfinityF64", "setIfNanF64",

	"internName",
	"labelToImmediate", "sourceLocationFile", "sourceLocationStartByte",
	"sourceLocationEndByte", "sourceLocationStartLine", "sourceLocationStartColumn",
	"sourceLocationEndLine", "sourceLocationEndColumn",
];

/// `(T : type) -> type`: a modifier edits the type it is handed and yields an
/// alias to it (M-Flag), a constructor allocates (M-Ctor). The signature is the
/// same either way, which is why `standard.mizu.doir` can alias both straight
/// through with no body of its own.
private static immutable string[9] typeModifierOps = [
	"typeComptime", "typeUnion", "typeNeverMonomorphize", "typeAlwaysInline",
	"typeAlwaysFlatten", "typeNoComptime", "typePure", "typeMakeUnique", "typePointer",
];

/// `(T : deduced type, field : T) -> u64`: asks a *field* something.
///
/// `deduced` rather than a fixed parameter type because the argument is a
/// field of whatever type its aggregate declared it, and S-Struct compares
/// layouts - a `u64` parameter would take a 64 bit field and reject an 8 bit
/// one. D-Deduce solves `T` off the argument and asks nothing of its layout.
private static immutable string[1] fieldQueryOps = [
	"fieldOffsetBits",
];

/// `(T : type) -> u64`: asks a type something instead of editing it.
private static immutable string[4] typeQueryOps = [
	"typeIs", "typeSizeBits", "typeAlignBits", "typeAttributeId",
];

/// `(a : type, b : type) -> u64`: asks how two types stand to each other -
/// A-Res identity, or S-Struct agreement.
private static immutable string[2] typeCompareOps = [
	"typeEquivalent", "typeConvertible",
];

/// `(T : type, n : comptime.u64) -> type`.
private static immutable string[2] typeWithNumberOps = [
	"typeSetAttributeId", "typeArray",
];

/// `(e : u64) -> u64`: asks an *entity* something, type or not. The register
/// carries the entity, as it does for `field_query_t`.
private static immutable string[1] entityQueryOps = [
	"argumentCount",
];

/// `(e : u64, n : u64) -> u64`: asks an entity about its i'th something.
private static immutable string[2] entityWithNumberOps = [
	"argument", "parameter",
];

/// The instructions whose result is *machine state* rather than a value, and
/// which must therefore never be folded however constant their arguments look.
///
/// `mizu.doir` gives every one-operand instruction the same `one_parameters_t`,
/// so until now `pointer_to_stack(0)` was foldable on the same terms as
/// `add(1, 2)` - and folding it baked *the comptime VM's* stack address into
/// the emitted program. `std.stack.allocate(T)` is where it showed. The flag
/// belongs here rather than in a list inside the compiler because the type and
/// the flag are both generated, and because a type is what the callee check
/// reads: an alias such as `std.debug_print` inherits it for free.
///
/// Three kinds, and the question each time is whether running the call *is*
/// the point:
///
///   - output (`debug_print`): running it at compile time prints during the
///     compile and emits nothing, which is neither of the two things anybody
///     asked for;
///   - the VM's own stack, heap and registers, which the compile-time VM has a
///     different one of;
///   - control flow, which has nowhere to go in a program assembled out of one
///     region: `jump_to` is handed an address in the *real* program and the VM
///     leaves for it, taking the compiler with it.
///
/// Arithmetic, comparisons and conversions are absent on purpose. Folding
/// those is what makes `standard.mizu.doir`'s dispatch work - read a type's
/// tag, compare it, pick a block - and a comparison has no effect to lose.
private static immutable string[39] effectOps = [
	"debugPrint", "debugPrintBinary",

	"halt", "breakpoint", "findLabel",
	"jumpRelative", "jumpRelativeImmediate", "jumpTo",
	"branchRelative", "branchRelativeImmediate", "branchTo",

	"stackLoadU64", "stackStoreU64", "stackLoadU32", "stackStoreU32",
	"stackLoadU16", "stackStoreU16", "stackLoadU8", "stackStoreU8",
	"stackPush", "stackPushImmediate", "stackPop", "stackPopImmediate",
	"offsetOfStackBottom",

	"allocate", "freeAllocated", "allocateFatPointer", "freeFatPointer",
	"pointerToStack", "pointerToStackBottom", "pointerToRegister",
	// For the reason the `stack*` line above is here, and more sharply: these
	// read and write memory through an address the register carries, and at
	// compile time that address belongs to the comptime VM.
	"pointerLoadU64", "pointerStoreU64", "pointerLoadU32", "pointerStoreU32",
	"pointerLoadU16", "pointerStoreU16", "pointerLoadU8", "pointerStoreU8",
];

private static immutable string[3] immediateOps = [
	"stackPushImmediate", "stackPopImmediate", "jumpRelativeImmediate",
];

private static immutable string[1] branchImmediateOps = ["branchRelativeImmediate"];

/// The body of the `compiler.override_fallback_schedule` string the generated
/// file ends in - the mizu lowering schedule, written in the schedule syntax
/// `doir.systems` parses. `doir.pipeline.mizuSchedule` is the same list built
/// out of D combinators, and the two are meant to agree; where they do not,
/// this is the one a program that early_includes `mizu.doir` actually runs.
///
/// Lines are relative to the `schedule` declaration's own indentation, and an
/// empty one stays empty rather than picking up tabs.
private static immutable string[34] scheduleBody = [
	"\tsequential(",
	"\t\tdepthFirst(nameReuse),",
	"\t\tdepthFirst(functionArity),",
	"\t\t// The post-comptime half of the type system. Scheduled here rather",
	"\t\t// than by the compiler so a backend can say something else: drop",
	"\t\t// these two lines and nothing type checks, replace them and the",
	"\t\t// rules change with the backend.",
	"\t\t//",
	"\t\t// `foldBaseTypes` first: S-Struct compares two types by their layout,",
	"\t\t// and every builtin type is a `base_type` call until something folds",
	"\t\t// it. Without this line `typeCheck` reads no layout on either side and",
	"\t\t// so agrees with everything.",
	"\t\tbreadthFirst(foldBaseTypes),",
	"\t\tdepthFirst(typeCheck),",
	"\t\tdepthFirst(computeTypeProperties),",
	"\t\tdepthFirst(runSchedule),",
	"\t\trunRegisteredSchedules,",
	"",
	"\t\tapplyGlobally(sequential(",
	"\t\t\tsort,",
	"\t\t\tdepthFirst(pinRegisters),",
	"\t\t\tbreadthFirst(computeAllocatorInputs),",
	"\t\t\tassignTemporaries,",
	"\t\t\tdepthFirst(pinRegisters)",
	"\t\t)),",
	"",
	"\t\tbreadthFirst(computeCompilerNamespace!false),",
	"\t\tdepthFirst(materializeImmediates),",
	"\t\tdepthFirst(materializeLabels),",
	"\t\tsorted(monomorphizeFunctions, false),",
	"\t\tbreadthFirst(inlineFunctions),",
	"\t\tbreadthFirst(computeCompilerNamespace!true),",
	// Left commented out rather than dropped: printing the whole lowered
	// module is the first thing wanted when a backend pass misbehaves.
	"\t\t//debugPrint",
	"\t)",
];

private bool isIn(const(string)[] set, const(char)[] name) {
	foreach (s; set) if (s == name) return true;
	return false;
}

/// Prints the parameter type `name`'s binding takes: `<base>_effect_t` when
/// the instruction is one of `effectOps`, `<base>_t` otherwise.
private void printShape(string base, const(char)[] name) {
	printf("%.*s", cast(int) base.length, base.ptr);
	printf(isIn(effectOps, name) ? "_effect_t" : "_t");
}

/// `debugPrintBinary` -> `debug_print_binary`, `convertToU64` -> `convert_to_u64`.
/// Names that already contain `_` are passed through unchanged.
private size_t snakeCase(const(char)[] name, char[] buffer) {
	size_t n = 0;
	foreach (c; name) {
		if (c >= 'A' && c <= 'Z') {
			if (n > 0 && buffer[n - 1] != '_') buffer[n++] = '_';
			buffer[n++] = cast(char)(c - 'A' + 'a');
		} else buffer[n++] = c;
	}
	return n;
}

private __gshared size_t nextId = 0;

/// Current output depth in tabs; `tabs` opens a line at it.
private __gshared int indent = 0;

private void tabs() {
	foreach (_; 0 .. indent) printf("\t");
}

private void blank() {
	printf("\n");
}

/// Emits one whole line at the current indentation.
private void line(const(char)* text) {
	tabs();
	printf("%s\n", text);
}

/// Emits one `%N : compiler.byte_pointer = "..."` plus the `emit_bytes` call
/// that writes it, for the little-endian bytes of `value`.
private void emitBytes(const(ubyte)[] bytes) {
	tabs();
	printf("%%%zu : compiler.byte_pointer = \"", nextId);
	foreach (b; bytes) printf("\\x%02x", b);
	printf("\"\n");
	tabs();
	printf("_ : compiler.byte = compiler.emit_bytes(%%%zu)\n", nextId);
	++nextId;
}

private void emitU64(ulong value) {
	emitBytes((cast(const(ubyte)*) &value)[0 .. ulong.sizeof]);
}

private void emitU32(uint value) {
	emitBytes((cast(const(ubyte)*) &value)[0 .. uint.sizeof]);
}

private void emitU16(ushort value) {
	emitBytes((cast(const(ubyte)*) &value)[0 .. ushort.sizeof]);
}

private void emitOpcodeId(const(char)[] name) {
	import core.stdc.stdio : fprintf, stderr;
	const(char)[] lookupName = name;
	if (name == "modulus") lookupName = "remainder";
	else if (name == "sqrtF32") lookupName = "squareRootF32";
	else if (name == "setIfInfinityF32") lookupName = "setIfInfiniteF32";
	else if (name == "sqrtF64") lookupName = "squareRootF64";
	else if (name == "setIfInfinityF64") lookupName = "setIfInfiniteF64";
	immutable id = doirLookup.lookupId(lookupName);
	if (id == notFound) {
		fprintf(stderr, "mizu-gen: unknown instruction: %.*s\n", cast(int) name.length, name.ptr);
		assert(false, "unknown instruction");
	}
	emitU64(id);
}

private void printName(const(char)[] name) {
	char[64] buffer;
	immutable n = snakeCase(name, buffer);
	printf("%.*s", cast(int) n, buffer.ptr);
}

/// The four-byte little-endian splat every immediate operand is emitted as:
/// truncate a byte off the bottom, shift, repeat. `source` is the register
/// holding the value.
private void emitImmediateSplat(const(char)* source) {
	tabs(); printf("lowest : compiler.byte = compiler.truncate_to_byte(%s)\n", source);
	line("_ : compiler.byte = compiler.emit(lowest)");
	line("%8 : compiler.pointer_sized = 8");
	tabs(); printf("shift_8 : compiler.pointer_sized = compiler.shift_right(%s, %%8)\n", source);
	line("low : compiler.byte = compiler.truncate_to_byte(shift_8)");
	line("_ : compiler.byte = compiler.emit(low)");
	line("%16 : compiler.pointer_sized = 16");
	tabs(); printf("shift_16 : compiler.pointer_sized = compiler.shift_right(%s, %%16)\n", source);
	line("high : compiler.byte = compiler.truncate_to_byte(shift_16)");
	line("_ : compiler.byte = compiler.emit(high)");
	line("%24 : compiler.pointer_sized = 24");
	tabs(); printf("shift_24 : compiler.pointer_sized = compiler.shift_right(%s, %%24)\n", source);
	line("highest : compiler.byte = compiler.truncate_to_byte(shift_24)");
	line("_ : compiler.byte = compiler.emit(highest)");
}

/// Emits one instruction's DOIR-level binding.
private void emitInstruction(const(char)[] name) {
	if (name == "findLabel") {
		tabs(); printName(name); printf("_t : type = (label: compiler.assembler.register) -> u64\n");
		tabs(); printf("_ : type = compiler.never_monomorphize("); printName(name); printf("_t)\n");
		tabs(); printf("_ : type = compiler.always_inline("); printName(name); printf("_t)\n");
		// Its own type, so the `effectOps` shapes above cannot carry the flag
		// for it - and it needs one as much as `jump_to` does: the address it
		// searches for is a label in the *real* program, and a region that
		// folded the search would hand the caller the "not found" zero as
		// though it were one.
		tabs(); printf("_ : type = compiler.no_comptime("); printName(name); printf("_t)\n");
		tabs(); printName(name); printf(" : "); printName(name); printf("_t = {\n");
		++indent;
		line("regret : compiler.assembler.register = compiler.assembler.return_register(u64)");
		emitOpcodeId(name);
		line("_ : compiler.assembler.register = inline emit_register(regret)");
		emitImmediateSplat("label");
		emitU16(0);
		line("_ : u64 = compiler.indicate_return(u64)");
		--indent;
		line("}");

	} else if (name == "execute") {
		tabs(); printName(name); printf(" : execute_t = {\n");
		++indent;
		line("rega : compiler.assembler.register = compiler.assembler.register_for(block, blk)");
		line("regret : compiler.assembler.register = compiler.assembler.return_register(u64)");
		emitOpcodeId(name);
		line("_ : compiler.assembler.register = inline emit_register(regret)");
		line("_ : compiler.assembler.register = inline emit_register(rega)");
		emitU32(0);
		line("_ : u64 = compiler.indicate_return(u64)");
		--indent;
		line("}");

	} else if (name == "executeIf") {
		tabs(); printName(name); printf(" : execute_if_t = {\n");
		++indent;
		line("rega : compiler.assembler.register = compiler.assembler.register_for(block, blk)");
		line("regb : compiler.assembler.register = compiler.assembler.register_for(u64, condition)");
		line("regret : compiler.assembler.register = compiler.assembler.return_register(u64)");
		emitOpcodeId(name);
		line("_ : compiler.assembler.register = inline emit_register(regret)");
		line("_ : compiler.assembler.register = inline emit_register(rega)");
		line("_ : compiler.assembler.register = inline emit_register(regb)");
		emitU16(0);
		line("_ : u64 = compiler.indicate_return(u64)");
		--indent;
		line("}");

	} else if (name == "reflect") {
		tabs(); printName(name); printf(" : reflect_t = {\n");
		++indent;
		line("rega : compiler.assembler.register = compiler.assembler.register_for(type, T)");
		line("regret : compiler.assembler.register = compiler.assembler.return_register(u64)");
		emitOpcodeId(name);
		line("_ : compiler.assembler.register = inline emit_register(regret)");
		line("_ : compiler.assembler.register = inline emit_register(rega)");
		emitU32(0);
		line("_ : u64 = compiler.indicate_return(u64)");
		--indent;
		line("}");

	} else if (isIn(typeModifierOps, name)) {
		tabs(); printName(name); printf(" : type_modifier_t = {\n");
		++indent;
		line("rega : compiler.assembler.register = compiler.assembler.register_for(type, T)");
		line("regret : compiler.assembler.register = compiler.assembler.return_register(type)");
		emitOpcodeId(name);
		line("_ : compiler.assembler.register = inline emit_register(regret)");
		line("_ : compiler.assembler.register = inline emit_register(rega)");
		emitU32(0);
		line("_ : type = compiler.indicate_return(type)");
		--indent;
		line("}");

	} else if (isIn(fieldQueryOps, name)) {
		tabs(); printName(name); printf(" : field_query_t = {\n");
		++indent;
		line("rega : compiler.assembler.register = compiler.assembler.register_for(u64, field)");
		line("regret : compiler.assembler.register = compiler.assembler.return_register(u64)");
		emitOpcodeId(name);
		line("_ : compiler.assembler.register = inline emit_register(regret)");
		line("_ : compiler.assembler.register = inline emit_register(rega)");
		emitU32(0);
		line("_ : u64 = compiler.indicate_return(u64)");
		--indent;
		line("}");

	} else if (isIn(entityQueryOps, name)) {
		tabs(); printName(name); printf(" : entity_query_t = {\n");
		++indent;
		line("rega : compiler.assembler.register = compiler.assembler.register_for(u64, e)");
		line("regret : compiler.assembler.register = compiler.assembler.return_register(u64)");
		emitOpcodeId(name);
		line("_ : compiler.assembler.register = inline emit_register(regret)");
		line("_ : compiler.assembler.register = inline emit_register(rega)");
		emitU32(0);
		line("_ : u64 = compiler.indicate_return(u64)");
		--indent;
		line("}");

	} else if (isIn(entityWithNumberOps, name)) {
		tabs(); printName(name); printf(" : entity_with_number_t = {\n");
		++indent;
		line("rega : compiler.assembler.register = compiler.assembler.register_for(u64, e)");
		line("regb : compiler.assembler.register = compiler.assembler.register_for(u64, n)");
		line("regret : compiler.assembler.register = compiler.assembler.return_register(u64)");
		emitOpcodeId(name);
		line("_ : compiler.assembler.register = inline emit_register(regret)");
		line("_ : compiler.assembler.register = inline emit_register(rega)");
		line("_ : compiler.assembler.register = inline emit_register(regb)");
		emitU16(0);
		line("_ : u64 = compiler.indicate_return(u64)");
		--indent;
		line("}");

	} else if (isIn(typeQueryOps, name)) {
		tabs(); printName(name); printf(" : type_query_t = {\n");
		++indent;
		line("rega : compiler.assembler.register = compiler.assembler.register_for(type, T)");
		line("regret : compiler.assembler.register = compiler.assembler.return_register(u64)");
		emitOpcodeId(name);
		line("_ : compiler.assembler.register = inline emit_register(regret)");
		line("_ : compiler.assembler.register = inline emit_register(rega)");
		emitU32(0);
		line("_ : u64 = compiler.indicate_return(u64)");
		--indent;
		line("}");

	} else if (isIn(typeCompareOps, name)) {
		tabs(); printName(name); printf(" : type_compare_t = {\n");
		++indent;
		line("rega : compiler.assembler.register = compiler.assembler.register_for(type, a)");
		line("regb : compiler.assembler.register = compiler.assembler.register_for(type, b)");
		line("regret : compiler.assembler.register = compiler.assembler.return_register(u64)");
		emitOpcodeId(name);
		line("_ : compiler.assembler.register = inline emit_register(regret)");
		line("_ : compiler.assembler.register = inline emit_register(rega)");
		line("_ : compiler.assembler.register = inline emit_register(regb)");
		emitU16(0);
		line("_ : u64 = compiler.indicate_return(u64)");
		--indent;
		line("}");

	} else if (isIn(typeWithNumberOps, name)) {
		tabs(); printName(name); printf(" : type_with_number_t = {\n");
		++indent;
		line("rega : compiler.assembler.register = compiler.assembler.register_for(type, T)");
		line("regb : compiler.assembler.register = compiler.assembler.register_for(comptime.u64, n)");
		line("regret : compiler.assembler.register = compiler.assembler.return_register(type)");
		emitOpcodeId(name);
		line("_ : compiler.assembler.register = inline emit_register(regret)");
		line("_ : compiler.assembler.register = inline emit_register(rega)");
		line("_ : compiler.assembler.register = inline emit_register(regb)");
		emitU16(0);
		line("_ : type = compiler.indicate_return(type)");
		--indent;
		line("}");

	} else if (name == "typeBase") {
		tabs(); printName(name); printf(" : base_type_t = {\n");
		++indent;
		line("rega : compiler.assembler.register = compiler.assembler.register_for(comptime.u64, size_bits)");
		line("regb : compiler.assembler.register = compiler.assembler.register_for(comptime.u64, align_bits)");
		line("regret : compiler.assembler.register = compiler.assembler.return_register(type)");
		emitOpcodeId(name);
		line("_ : compiler.assembler.register = inline emit_register(regret)");
		line("_ : compiler.assembler.register = inline emit_register(rega)");
		line("_ : compiler.assembler.register = inline emit_register(regb)");
		emitU16(0);
		line("_ : type = compiler.indicate_return(type)");
		--indent;
		line("}");

	} else if (name == "unreflectAlias") {
		tabs(); printName(name); printf(" : unreflect_alias_t = {\n");
		++indent;
		line("rega : compiler.assembler.register = compiler.assembler.register_for(u64, e)");
		line("regret : compiler.assembler.register = compiler.assembler.return_register(type)");
		emitOpcodeId(name);
		line("_ : compiler.assembler.register = inline emit_register(regret)");
		line("_ : compiler.assembler.register = inline emit_register(rega)");
		emitU32(0);
		line("_ : type = compiler.indicate_return(type)");
		--indent;
		line("}");

	} else if (name == "halt" || name == "breakpoint") {
		tabs(); printName(name); printf(" : "); printShape("zero_parameters", name); printf(" = {\n");
		++indent;
		emitOpcodeId(name);
		emitU64(0);
		--indent;
		line("}");

	} else if (isIn(immediateOps, name)) {
		tabs(); printName(name); printf(" : "); printShape("immediate", name); printf(" = {\n");
		++indent;
		line("regret : compiler.assembler.register = compiler.assembler.return_register(u64)");
		emitOpcodeId(name);
		line("_ : compiler.assembler.register = inline emit_register(regret)");
		emitImmediateSplat("immediate");
		emitU16(0);
		line("_ : u64 = compiler.indicate_return(u64)");
		--indent;
		line("}");

	} else if (isIn(branchImmediateOps, name)) {
		tabs(); printName(name); printf(" : "); printShape("branch_immediate", name); printf(" = {\n");
		++indent;
		line("rega : compiler.assembler.register = compiler.assembler.register_for(u64, a)");
		line("regret : compiler.assembler.register = compiler.assembler.return_register(u64)");
		emitOpcodeId(name);
		line("_ : compiler.assembler.register = inline emit_register(regret)");
		line("_ : compiler.assembler.register = inline emit_register(rega)");
		// Two bytes rather than `emitImmediateSplat`'s four: an instruction is
		// a fixed 16 bytes, and this one already spends two of them on a second
		// register.
		line("low : compiler.byte = compiler.truncate_to_byte(immediate)");
		line("_ : compiler.byte = compiler.emit(low)");
		line("%8 : compiler.pointer_sized = 8");
		line("shift_8 : compiler.pointer_sized = compiler.shift_right(immediate, %8)");
		line("high : compiler.byte = compiler.truncate_to_byte(shift_8)");
		line("_ : compiler.byte = compiler.emit(high)");
		emitU16(0);
		line("_ : u64 = compiler.indicate_return(u64)");
		--indent;
		line("}");

	} else if (isIn(singleOperandOps, name)) {
		tabs(); printName(name); printf(" : "); printShape("one_parameters", name); printf(" = {\n");
		++indent;
		line("rega : compiler.assembler.register = compiler.assembler.register_for(u64, a)");
		line("regret : compiler.assembler.register = compiler.assembler.return_register(u64)");
		emitOpcodeId(name);
		line("_ : compiler.assembler.register = inline emit_register(regret)");
		line("_ : compiler.assembler.register = inline emit_register(rega)");
		emitU32(0);
		line("_ : u64 = compiler.indicate_return(u64)");
		--indent;
		line("}");

	} else {
		tabs(); printName(name); printf(" : "); printShape("two_parameters", name); printf(" = {\n");
		++indent;
		line("rega : compiler.assembler.register = compiler.assembler.register_for(u64, a)");
		line("regb : compiler.assembler.register = compiler.assembler.register_for(u64, b)");
		line("regret : compiler.assembler.register = compiler.assembler.return_register(u64)");
		emitOpcodeId(name);
		line("_ : compiler.assembler.register = inline emit_register(regret)");
		line("_ : compiler.assembler.register = inline emit_register(rega)");
		line("_ : compiler.assembler.register = inline emit_register(regb)");
		emitU16(0);
		line("_ : u64 = compiler.indicate_return(u64)");
		--indent;
		line("}");
	}
}

/// The `Flags` bits `type_set_flags` takes, written out from the compiler's
/// own enum so a regeneration is what keeps the two in step - the same reason
/// the instruction ids above are generated rather than typed.
///
/// `standard.mizu.doir` spells every modifier as one of these, which is what
/// P1 (flags are a set, applying twice is applying once) buys: five modifiers,
/// one instruction, five constants.
private void emitFlagConstants() {
	static immutable struct Bit { string name; ushort value; }
	static immutable Bit[9] bits = [
		Bit("exported", Flags.Export),
		Bit("comptime", Flags.Comptime),
		Bit("always_comptime", Flags.AlwaysComptime),
		Bit("union", Flags.Union),
		Bit("pure", Flags.Pure),
		// `inline` and `flatten` are grammar keywords; these are the names
		// `standard.doir` gives the same two bits anyway.
		Bit("always_inline", Flags.Inline),
		Bit("always_flatten", Flags.Flatten),
		Bit("never_monomorphize", Flags.NeverMonomorphize),
		Bit("no_comptime", Flags.NoComptime),
	];

	line("flags : namespace = {");
	++indent;
	// `mizu.comptime.u64`, not `comptime.u64`: by R-Qual a dotted path resolves
	// its first segment outward through the scope chain, and `comptime` is one
	// of the constants in this very block.
	foreach (b; bits) {
		tabs();
		printf("%.*s : mizu.comptime.u64 = %u\n", cast(int) b.name.length, b.name.ptr, cast(uint) b.value);
	}
	--indent;
	line("}");
}

/// The schedule declaration, as a `"""` string handed to
/// `compiler.run_schedule` here and to `compiler.override_fallback_schedule`
/// at the bottom of the file - the first runs it on `mizu.doir` itself, the
/// second makes it what every module that includes this one is lowered with.
private void emitSchedule() {
	line("schedule : compiler.byte_pointer = \"\"\"");
	foreach (l; scheduleBody) {
		if (l.length == 0) { blank(); continue; }
		tabs();
		printf("%.*s\n", cast(int) l.length, l.ptr);
	}
	line("\"\"\"");
	line("_ : compiler.pointer_sized = compiler.run_schedule(schedule)");
}

extern(C) int main(int argc, char** argv) @trusted {
	printf("mizu : namespace = {\n");
	blank();
	++indent;

	// The 16-byte Mizu binary header (`mizu.serialize.BinaryHeader`), so the
	// emitted `res.bin` is directly loadable by `mizu.portable_format` and
	// MizuRunner. Kept inside `mizu` so its name never collides at module scope,
	// and emitted at module scope below so `opt.sinkDeclarations` keeps it at
	// offset 0 ahead of every emitted instruction.
	{
		import mizu.lookup : defaultLookup;
		import mizu.serialize : BinaryHeader;
		auto header = BinaryHeader(defaultLookup.tableHash);
		version (BigEndian) {
			import mizu.serialize : swapHeaderEndianness;
			swapHeaderEndianness(header);
		}
		auto bytes = (cast(const(ubyte)*) &header)[0 .. BinaryHeader.sizeof];
		tabs();
		printf("binary_header : compiler.byte_pointer = \"");
		foreach (b; bytes) printf("\\x%02x", b);
		printf("\"\n");
	}
	blank();

	line("%64 : compiler.pointer_sized = 64");
	line("u64 : type = compiler.base_type(%64, %64)");
	line("comptime : namespace = {");
	++indent;
	line("u64 : type = compiler.comptime_base_type(%64, %64)");
	--indent;
	line("}");
	blank();

	line("zero_parameters_t : type = () -> u64");
	line("_ : type = compiler.always_inline(zero_parameters_t)");
	line("one_parameters_t : type = (a : u64) -> u64");
	line("_ : type = compiler.always_inline(one_parameters_t)");
	line("two_parameters_t : type = (a : u64, b : u64) -> u64");
	line("_ : type = compiler.always_inline(two_parameters_t)");
	line("// These three take a comptime parameter but have nothing to gain from a body");
	line("// of their own for each value of it: every copy would emit the same");
	line("// instruction with one immediate changed, and there are 2^64 immediates and");
	line("// 256 registers. `always_inline` already gives the call site the copy it");
	line("// wants; monomorphizing first would only make a declaration to inline from.");
	line("immediate_t : type = (immediate: comptime.u64) -> u64");
	line("_ : type = compiler.always_inline(immediate_t)");
	line("_ : type = compiler.never_monomorphize(immediate_t)");
	line("branch_immediate_t : type = (a: u64, immediate: comptime.u64) -> u64");
	line("_ : type = compiler.always_inline(branch_immediate_t)");
	line("_ : type = compiler.never_monomorphize(branch_immediate_t)");
	blank();

	line("// The same five shapes again for the instructions whose result is machine");
	line("// state rather than a value - see `effectOps`. Separate types rather than a");
	line("// flag on the call, because whether a call may be folded is a property of");
	line("// its callee, and a type is where the compiler looks: an alias such as");
	line("// `std.debug_print` inherits it with nothing said twice.");
	line("zero_parameters_effect_t : type = () -> u64");
	line("_ : type = compiler.always_inline(zero_parameters_effect_t)");
	line("_ : type = compiler.no_comptime(zero_parameters_effect_t)");
	line("one_parameters_effect_t : type = (a : u64) -> u64");
	line("_ : type = compiler.always_inline(one_parameters_effect_t)");
	line("_ : type = compiler.no_comptime(one_parameters_effect_t)");
	line("two_parameters_effect_t : type = (a : u64, b : u64) -> u64");
	line("_ : type = compiler.always_inline(two_parameters_effect_t)");
	line("_ : type = compiler.no_comptime(two_parameters_effect_t)");
	line("immediate_effect_t : type = (immediate: comptime.u64) -> u64");
	line("_ : type = compiler.always_inline(immediate_effect_t)");
	line("_ : type = compiler.never_monomorphize(immediate_effect_t)");
	line("_ : type = compiler.no_comptime(immediate_effect_t)");
	line("branch_immediate_effect_t : type = (a: u64, immediate: comptime.u64) -> u64");
	line("_ : type = compiler.always_inline(branch_immediate_effect_t)");
	line("_ : type = compiler.never_monomorphize(branch_immediate_effect_t)");
	line("_ : type = compiler.no_comptime(branch_immediate_effect_t)");
	blank();

	line("// The two crossings between a register and the entity behind it. Every");
	line("// other reflection instruction below is plain `u64` in and `u64` out, so");
	line("// these are the only two the type system has to say anything about:");
	line("// `reflect` takes a `type` and hands back the entity id that was already");
	line("// in the register, `unreflect_alias` turns an entity back into a name for");
	line("// it (M-Flag's second half, and what makes a modifier a modifier).");
	line("reflect_t : type = (T : type) -> u64");
	line("_ : type = compiler.always_inline(reflect_t)");
	line("_ : type = compiler.never_monomorphize(reflect_t)");
	// `-> _`, not `-> type`: `collapseToAlias` makes the call an alias of
	// whatever entity it was handed, and that is as often a value as a type -
	// `std.functions.impl.pass_arguments` names a call's arguments with it.
	// `standard.doir` has always declared it `(e: entity) -> _`; this was the
	// binding disagreeing with the interface, and a `type` return made every
	// non-type use a type error.
	line("unreflect_alias_t : type = (e : u64) -> _");
	line("_ : type = compiler.always_inline(unreflect_alias_t)");
	line("_ : type = compiler.never_monomorphize(unreflect_alias_t)");
	line("base_type_t : type = (size_bits : comptime.u64, align_bits : comptime.u64) -> type");
	line("_ : type = compiler.always_inline(base_type_t)");
	line("_ : type = compiler.never_monomorphize(base_type_t)");
	line("// `standard.doir`'s `modifier_function` and `constructor_function`, which");
	line("// share a signature - one edits and one allocates, and only the");
	line("// instruction knows which.");
	line("type_modifier_t : type = (T : type) -> type");
	line("_ : type = compiler.always_inline(type_modifier_t)");
	line("_ : type = compiler.never_monomorphize(type_modifier_t)");
	line("type_query_t : type = (T : type) -> u64");
	line("_ : type = compiler.always_inline(type_query_t)");
	line("_ : type = compiler.never_monomorphize(type_query_t)");
	line("// Two types in, a truth value out: `equivalent` is A-Res identity and");
	line("// `convertible` is S-Struct agreement, and the pair exists because the");
	line("// rule cannot tell them apart - two types of one layout are");
	line("// inter-convertible and are still not the same type.");
	line("type_compare_t : type = (a : type, b : type) -> u64");
	line("_ : type = compiler.always_inline(type_compare_t)");
	line("_ : type = compiler.never_monomorphize(type_compare_t)");
	line("// Asks a *field* rather than a type, so `u64` in rather than `type` in:");
	line("// what the register carries is the field's entity, the same crossing");
	line("// every reflection instruction below makes. Plain `u64` rather than a");
	line("// `deduced` parameter matching the field's own type - which is what");
	line("// S-Struct would want - because a `deduced` parameter gives the function");
	line("// type a materialized parameter block, and a type carrying one does not");
	line("// take `type_comptime`. Every type in this layer is 64 bits wide, so");
	line("// there is nothing for S-Struct to reject here; a backend with narrower");
	line("// registers would need the deduced form and the fix behind it.");
	line("field_query_t : type = (field : u64) -> u64");
	line("_ : type = compiler.always_inline(field_query_t)");
	line("_ : type = compiler.never_monomorphize(field_query_t)");
	line("type_with_number_t : type = (T : type, n : comptime.u64) -> type");
	line("_ : type = compiler.always_inline(type_with_number_t)");
	line("_ : type = compiler.never_monomorphize(type_with_number_t)");
	line("// Asks an *entity* something - `argument_count` and `argument`, which");
	line("// answer about a call rather than about a type. `n` is a plain `u64`");
	line("// rather than `comptime.u64` so that an unroll's index can reach it");
	line("// without a specialization per argument position.");
	line("entity_query_t : type = (e : u64) -> u64");
	line("_ : type = compiler.always_inline(entity_query_t)");
	line("_ : type = compiler.never_monomorphize(entity_query_t)");
	line("entity_with_number_t : type = (e : u64, n : u64) -> u64");
	line("_ : type = compiler.always_inline(entity_with_number_t)");
	line("_ : type = compiler.never_monomorphize(entity_with_number_t)");
	blank();

	line("// The block is comptime, but it is not decoration: `execute` and");
	line("// `execute_if` hand it to the VM's own instruction, so it has to stay an");
	line("// argument of the call. A comptime parameter that the callee *passes on* is");
	line("// exactly the case for this marker.");
	line("execute_t : type = (blk: block) -> u64");
	line("_ : type = compiler.always_inline(execute_t)");
	line("_ : type = compiler.never_monomorphize(execute_t)");
	line("execute_if_t : type = (blk: block, condition: u64) -> u64");
	line("_ : type = compiler.always_inline(execute_if_t)");
	line("_ : type = compiler.never_monomorphize(execute_if_t)");
	blank();

	line("emit_register_t : type = (r : compiler.assembler.register) -> compiler.assembler.register");
	line("_ : type = compiler.always_inline(emit_register_t)");
	line("_ : type = compiler.never_monomorphize(emit_register_t)");
	line("emit_register : emit_register_t = {");
	++indent;
	line("%8 : compiler.pointer_sized = 8");
	line("shift : compiler.pointer_sized = compiler.shift_right(r, %8)");
	line("low : compiler.byte = compiler.truncate_to_byte(r)");
	line("_ : compiler.byte = compiler.emit(low)");
	line("high : compiler.byte = compiler.truncate_to_byte(shift)");
	line("_ : compiler.byte = compiler.emit(high)");
	line("_ : compiler.assembler.register = compiler.indicate_return(compiler.assembler.register)");
	--indent;
	line("}");
	blank();
	blank();

	line("// Named rather than written inline at each declaration, so that");
	line("// `never_monomorphize` has something to be applied to: `T` is a comptime");
	line("// parameter, and every copy of these would emit the same instruction with");
	line("// one immediate changed.");
	line("load_immediate_t : type = (T : type, v : T) -> T");
	line("_ : type = compiler.never_monomorphize(load_immediate_t)");
	line("immediate_op_t : type = (T : type) -> void");
	line("_ : type = compiler.never_monomorphize(immediate_op_t)");
	blank();

	line("load_immediate : load_immediate_t = {}");
	line("load_upper_immediate : load_immediate_t = {}");
	line("// A Mizu immediate is 32 bits, so a value wider than that takes both");
	line("// instructions - and `load_upper_immediate` on its own would encode the");
	line("// *low* half of whatever it is handed, since the pass that expands it");
	line("// truncates. These two do the pair, picking the halves apart themselves:");
	line("// `load_u64_immediate` reads the value as an integer, `load_f64_immediate`");
	line("// as the bit pattern of the double, which is what a float immediate is.");
	line("load_u64_immediate : load_immediate_t = {}");
	line("load_f64_immediate : load_immediate_t = {}");
	line("label : () -> compiler.assembler.register = {}");
	blank();

	line("load_immediate_op : immediate_op_t = {");
	++indent;
	emitOpcodeId("loadImmediate");
	line("_ : T = compiler.indicate_return(T)");
	--indent;
	line("}");

	line("load_upper_immediate_op : immediate_op_t = {");
	++indent;
	emitOpcodeId("loadUpperImmediate");
	line("_ : T = compiler.indicate_return(T)");
	--indent;
	line("}");

	line("label_op : () -> void = {");
	++indent;
	emitOpcodeId("label");
	line("_ : void = compiler.indicate_return(void)");
	--indent;
	line("}");

	foreach (name; program) {
		blank();
		emitInstruction(name);
	}

	// DOIR's own, namespaced so a program spells them `mizu.doir.execute`
	// and so on.
	blank();
	line("doir : namespace = {");
	++indent;
	foreach (i, name; doirProgram) {
		if (i) blank();
		emitInstruction(name);
	}
	blank();
	emitFlagConstants();
	--indent;
	line("}");
	blank();

	foreach (i; 0 .. 257) {
		tabs();
		printf("x%zu : compiler.assembler.register = %zu\n", cast(size_t) i, cast(size_t) i);
	}
	blank();

	// The same registers under Mizu's ABI names (`mizu.opcode`'s `Registers`:
	// RISC-V's layout, x0 zero, t0..t19, ra, then a0 onwards). Second
	// declarations rather than aliases, so each is the same shape as the `x`
	// name above it - and emitted in full rather than up to some argument
	// count, because a generated file that mirrors the dependency exactly is
	// one nobody has to check against it.
	line("zero : compiler.assembler.register = 0");
	foreach (i; 0 .. 20) {
		tabs();
		printf("t%zu : compiler.assembler.register = %zu\n", cast(size_t) i, cast(size_t) i + 1);
	}
	line("ra : compiler.assembler.register = 21");
	foreach (i; 0 .. 257 - 22) {
		tabs();
		printf("a%zu : compiler.assembler.register = %zu\n", cast(size_t) i, cast(size_t) i + 22);
	}
	blank();

	// The machine's register classes, which the compiler does not get to
	// decide (`doir.register_classes`). Mizu's layout is RISC-V's: `zero` and
	// `ra` are reserved, `t0`..`t19` are scratch, and everything from `a0` up
	// is an argument slot - so the set the allocator may use has two holes in
	// it, which is why the classes are declared as separate ranges rather than
	// one span.
	line("// The register classes, which the compiler does not get to decide. Two");
	line("// registers are in no class at all and so never handed out: x0 reads as");
	line("// zero on every Mizu machine, and x21 (`ra`) holds the return address a");
	line("// `jump_to` left in it. That is what makes the allocatable set");
	line("// discontiguous, and why each class is declared as its own range.");
	line("_ : compiler.assembler.register = compiler.assembler.caller_saved_registers(t0, t19)");
	line("// Eight argument registers, which is a choice rather than a property of");
	line("// the machine - `Registers.a(i)` goes on as far as the register file does.");
	line("_ : compiler.assembler.register = compiler.assembler.argument_registers(a0, a7)");
	line("// The rest of the argument space, used as callee-saved scratch.");
	tabs();
	printf("_ : compiler.assembler.register = compiler.assembler.callee_saved_registers(a8, a%zu)\n",
		cast(size_t) 257 - 22 - 1);
	blank();

	emitSchedule();
	--indent;
	printf("}\n");
	blank();

	printf("_ : compiler.byte = compiler.emit_bytes(mizu.binary_header)\n");
	// The schedule again, as the fallback every including module inherits.
	printf("_ : compiler.pointer_sized = compiler.override_fallback_schedule(mizu.schedule)\n");
	printf("_ : mizu.u64 = compiler.assembler.begin_register_allocation()\n");
	return 0;
}
