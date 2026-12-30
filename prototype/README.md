# The prototype: a checker and a test compiler for trying the language

> **Temporary.** This folder is here only for playing with the language, testing it and planning it. It is replaced
> as soon as the Lean model in `core/` is finished and the checker and compiler that belong to it exist; then the
> folder is deleted. Nothing here is verified, nothing here belongs to the trusted base, and no statement of the
> project rests on it. "The prototype accepts a program" is not "the program has the guarantees of Gabbro".
> Where the prototype and the model disagree, the model is right and the prototype has a fault.

`gab` is written in Rust without dependencies. It reads the language of `dokumente/SYNTAX.md`, checks it, and
translates it to LLVM IR for x86-64 processes and to PTX for GPUs.

`selfc` is the second compiler, written in Gabbro and with stages of its own: graph (GIR), passes, machine code. It
writes the image for the card (Cubin, SM 12.0) and the bytes of x86-64 itself, without LLVM and without PTX. So far it
takes kernels and single functions as graphs that `gab gir` writes; it reads no source text and checks nothing. There is
no checker in Gabbro yet: the checker is the one in `gab`.

| Folder | What |
|---|---|
| `gab/` | the checker and the test compiler, in Rust |
| `gab/back/` | the first passes of the graph in Rust, a simulator of kernels and random kernels: the yardstick for `selfc` |
| `selfc/` | the compiler in Gabbro, a crate |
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

The compiler in Gabbro, built by `gab` (about two minutes), and a kernel through it:

```
$gab build prototype/selfc -o selfc
$gab gir path/to/kernel.gab --out graphs      a graph for every kernel
./selfc image out.cubin graphs/*.gir          one image for the card with all of them
./selfc host graphs/one.gir out.txt           the code for x86-64, for one lane
GAB_SELFC=./selfc GAB_OWN=name $gab build x.gab    one function of a program translated by selfc, the rest by LLVM
cargo build --release --manifest-path prototype/gab/back/Cargo.toml     `passes`, which compares both
```

[tests/crates/app](tests/crates/app/crate.gab) is a crate with two programs and two libraries in folders below it.
Dependencies come from folders alone: there is no network and so no `crate.lock`. `modules` is read and not used, and of
the descriptions in `on` only `platform.linux_x86_64` is built.

**Known fault:** the code of `selfc host` is wrong for some kernels. Of 120 random kernels (`passes wild`) it translates
44, and 14 of these compute something else than the simulator (`passes cpu`); on the card all 120 agree
(`passes start`). Use it for trying only.

A question with `items` (SYNTAX 12.3) is read and treated like one without it: a decision on an earlier answer is
refused.

What it does not do yet: some operations have no translation (it names them), and the checks of the test compiler
find faults of the checker rather than replace a proof.
