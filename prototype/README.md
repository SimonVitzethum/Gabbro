# The prototype: a checker and a test compiler for trying the language

> **Temporary.** This folder is here only for playing with the language, testing it and planning it. It is replaced
> as soon as the Lean model in `core/` is finished and the checker and compiler that belong to it exist; then the
> folder is deleted. Nothing here is verified, nothing here belongs to the trusted base, and no statement of the
> project rests on it. "The prototype accepts a program" is not "the program has the guarantees of Gabbro".
> Where the prototype and the model disagree, the model is right and the prototype has a fault.

`gab` is written in Rust without dependencies. It reads the language of `dokumente/SYNTAX.md`, checks it, and
translates it to LLVM IR for x86-64 processes and to PTX for GPUs.

| Folder | What |
|---|---|
| `gab/` | the program |
| `tests/` | programs with refusals: a line that ends in `// name` must be refused by this name, every other line accepted |
| `programs/` | small programs that are run |

All commands start in the root of the repository. The build needs `cargo`, running programs needs `clang`.

```
cargo build --release --manifest-path prototype/gab/Cargo.toml
gab=prototype/gab/target/release/gab
$gab                          the language document, the library and all examples
$gab path/to/x.gab -x         the findings of one file
$gab run path/to/x.gab        translate and run a program
$gab build path/to/x.gab      translate it to an executable
$gab check path/to/crate      every module of the crate whose `crate.gab` stands in this folder
$gab build path/to/crate -o out [--program net.tool] [--flag trace]    its programs
$gab run-tests                run every `on test` function of the library and the examples
$gab run-tests --check        the same with a check of every access to memory
$gab test                     the files in tests/ (20 s, about 4 GB of memory)
```

[tests/crates/app](tests/crates/app/crate.gab) is a crate with two programs and two libraries in folders below it.
Dependencies come from folders alone: there is no network and so no `crate.lock`. `modules` is read and not used, and of
the descriptions in `on` only `platform.linux_x86_64` is built.

What it does not do yet: some operations have no translation (it names them), and the checks of the test compiler
find faults of the checker rather than replace a proof.
