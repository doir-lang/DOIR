/// pegcheck: checks libparse grammars for DOIR2.
///
/// Usage: pegcheck [--start=rule] grammar.peg [overlay.peg ...] [--accept] doc ... [--reject] doc ...
/// Documents after `--accept` (the default) must parse cleanly and reprint byte for byte;
/// documents after `--reject` must produce at least one diagnostic.
module app;

static import core.stdc.stdio;
static import core.stdc.stdlib;
static import core.stdc.string;
static import diagnose.render;
static import fp.dynarray;
static import fp.string;
static import parse.cst;
static import parse.editor;
static import parse.fixit;
static import parse.grammar;
static import parse.peg;
static import parse.vm;

@nogc nothrow:

private const(char)[] readWhole(const(char)* path) @trusted {
	auto file = core.stdc.stdio.fopen(path, "rb");
	if (file is null) return null;
	scope(exit) core.stdc.stdio.fclose(file);
	core.stdc.stdio.fseek(file, 0, core.stdc.stdio.SEEK_END);
	immutable length = cast(size_t) core.stdc.stdio.ftell(file);
	core.stdc.stdio.fseek(file, 0, core.stdc.stdio.SEEK_SET);
	auto buffer = cast(char*) core.stdc.stdlib.malloc(length + 1);
	if (buffer is null) return null;
	if (core.stdc.stdio.fread(buffer, 1, length, file) != length) return null;
	return buffer[0 .. length];
}

private void lineColumn(const(char)[] text, size_t offset, out size_t line, out size_t column) {
	line = 1;
	column = 1;
	foreach (index; 0 .. (offset < text.length ? offset : text.length)) {
		if (text[index] == '\n') { line += 1; column = 1; } else column += 1;
	}
}

private void print(const(char)[] text) @trusted {
	core.stdc.stdio.fwrite(text.ptr, 1, text.length, core.stdc.stdio.stdout);
}

private immutable string[] warningNames = ["prefixShadowing", "unreachableAlternative", "uncommittedKeyword", "leftRecursion", "undefinedRule", "invalidPratt", "undefinedHook", "unboundBackref"];

private immutable string[] verifyNames = ["unknownMetaRule", "unboundGoodVariable", "missingSampleBinding", "badExampleAccepted", "fixitDidNotTrigger", "fixitOutputMismatch", "goodExampleRejected", "fingerprintCollision"];

extern(C) int main(int argumentCount, const(char)** argumentValues) @trusted {
	parse.grammar.Grammar grammar;
	scope(exit) parse.grammar.free(grammar);
	const(char)[] startRule = null;
	bool grammarsDone = false;
	bool expectReject = false;
	int failures = 0;
	parse.grammar.CompiledGrammar compiled;
	parse.fixit.FixitTable table;
	bool compiledReady = false;

	foreach (index; 1 .. cast(size_t) argumentCount) {
		const argument = argumentValues[index][0 .. core.stdc.string.strlen(argumentValues[index])];
		if (argument.length > 8 && argument[0 .. 8] == "--start=") { startRule = argument[8 .. $]; continue; }
		if (argument == "--accept" || argument == "--reject") {
			grammarsDone = true;
			expectReject = argument == "--reject";
			continue;
		}
		const text = readWhole(argumentValues[index]);
		if (text is null && argument.length > 0) {
			core.stdc.stdio.printf("error: cannot read %s\n", argumentValues[index]);
			return 2;
		}
		if (!grammarsDone && argument.length > 4 && argument[$ - 4 .. $] == ".peg") {
			auto loaded = parse.peg.parsePegInto(grammar, text);
			scope(exit) parse.peg.free(loaded);
			if (!loaded.ok) {
				size_t line, column;
				lineColumn(text, loaded.errorOffset, line, column);
				core.stdc.stdio.printf("%s:%zu:%zu: peg error: ", argumentValues[index], line, column);
				print(fp.string.slice(loaded.errorMessage));
				print("\n");
				return 2;
			}
			continue;
		}
		if (!compiledReady) {
			if (startRule !is null) {
				immutable rule = parse.grammar.findRule(grammar, startRule);
				if (rule == parse.grammar.invalidRule) { print("error: unknown start rule\n"); return 2; }
				parse.grammar.setStartRule(grammar, rule);
			}
			compiled = parse.grammar.compileGrammar(grammar);
			foreach (warning; fp.dynarray.slice(compiled.warnings)) {
				core.stdc.stdio.printf("warning [%s] ", warningNames[warning.kind].ptr);
				if (warning.ruleId < fp.dynarray.size(grammar.rules)) print(fp.string.slice(grammar.rules[warning.ruleId].name));
				print(": ");
				print(fp.string.slice(warning.detail));
				print("\n");
			}
			if (!compiled.ok) { print("error: grammar did not compile\n"); return 2; }
			table = parse.fixit.compileFixits(compiled, grammar.fixits);
			if (!table.ok) { print("error: fix-its did not compile\n"); return 2; }
			auto report = parse.fixit.verifyFixits(compiled, grammar.fixits, table);
			scope(exit) parse.fixit.free(report);
			core.stdc.stdio.printf("grammar: %zu rules, %zu warnings, %zu fix-its %s\n", fp.dynarray.size(compiled.rules), fp.dynarray.size(compiled.warnings), fp.dynarray.size(grammar.fixits.examples), report.ok ? "verified".ptr : "FAILED verification".ptr);
			if (!report.ok) failures += 1;
			foreach (failure; fp.dynarray.slice(report.failures)) {
				core.stdc.stdio.printf("fix-it %zu [%s]: ", failure.exampleIndex, verifyNames[failure.kind].ptr);
				print(fp.string.slice(failure.detail));
				print("\n");
			}
			compiledReady = true;
		}
		auto parsed = parse.fixit.parseWithFixits(compiled, table, text);
		scope(exit) parse.vm.free(parsed);
		auto printed = parse.cst.printLossless(parsed.tree.store, parsed.tree.root);
		immutable lossless = !printed.isNull && fp.string.slice(printed.get) == text;
		if (!printed.isNull) fp.string.free(printed.get);
		immutable passed = expectReject ? !parsed.ok : parsed.ok;
		core.stdc.stdio.printf("%s %s%s\n", passed && lossless ? "ok  ".ptr : "FAIL".ptr, argumentValues[index], lossless ? "".ptr : " (not lossless)".ptr);
		if (!passed || !lossless) failures += 1;
		if (!parsed.ok) {
			auto rendered = parse.editor.renderDiagnostics(argument, parsed.tree.store, parsed.tree.root, diagnose.render.RenderConfig(4, diagnose.render.ColorMode.plain, diagnose.render.CharSet.ascii));
			if (!rendered.isNull) { print(fp.string.slice(rendered.get)); fp.string.free(rendered.get); }
		}
	}
	if (compiledReady) { parse.fixit.free(table); parse.grammar.free(compiled); }
	core.stdc.stdio.printf("%s\n", failures == 0 ? "pegcheck: ok".ptr : "pegcheck: FAILED".ptr);
	return failures == 0 ? 0 : 1;
}
