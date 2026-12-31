# `lean_export`: Gabbro programs as Lean definitions, by a program in Gabbro

It reads the crates of a program and writes one Lean page for each file, with up to 16 workers. Logic proofs about the
program are then written about these definitions. It translates itself, and `proofs/` proves the translator about its own pages.

| Crate | What it does |
|---|---|
| `desk` | the tables all workers read, and the desk of each worker |
| `lex` | bytes into tokens |
| `parse` | tokens into source trees; names, `use`, the order of declarations |
| `source`, `pattern` | the rows of the source trees; the Lean text of each row of the Lean trees |
| `lower` | source trees into Lean trees: loops with their variables, `&mut` as values out, functions that call each other |
| `tree`, `print` | trees in one array of words; a tree as text |
| `translate` | the page of a file |
| `src/main.gab` | files, memory, threads |

## What is proved

`Same.program_means` (`proofs/ProgramMeaning.lean`), with the axioms `propext`, `Classical.choice`, `Quot.sound`. For every run
of the translator, any number of workers and any split of the files among them:

- every page is its first lines and then pieces, and each declaration of the file is in one of them;
- a piece is comments about declarations that are left out, or the text of the Lean trees of what the grammar reads;
- if the definitions of a piece hold, each of its functions computes what the function in the program computes, values
  given back through `&mut` included, and each constant is what it is in the program.

## What a reader trusts

- `Grammar*.lean`, `Lexer.lean`: what a text says. `Runs.lean`: what a program computes.
- `Means.lean`, `Defines.lean`: what the Lean text of each row says. That Lean reads the text so is not proved; `tests/run.py`
  runs translated programs in Lean and natively and compares.
- `Same.Checked`: facts the checker of Gabbro shows. The variable of a `for` is not written; a call whose value is used
  and that has no failure lends a place; the measures of functions that call each other fall; no other declaration has their module and name.
- A run that leaves its function without a result (`Runs.function … = none`) is not spoken of.
- `src/main.gab`: that the files it reads lie on the desk as `Laid` says, and that it writes the pages it is given.
- The compiler that builds the translator.

## Limits

Left out, each with a comment on its page: waiting, heap, rights, atomics, floats, signed numbers, `match` with values, methods,
generics, and calls whose places may overlap (`both(&mut xs[i], &mut i)`).

`check.mk` builds pages and proofs. `tests/tests.py` and `tests/run.py` compare native runs with runs in Lean.
