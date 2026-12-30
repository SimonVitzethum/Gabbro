# Credits

The syntax of Gabbro ([SYNTAX.md](dokumente/SYNTAX.md)) uses forms that other languages introduced or made common. This
list names them and says what Gabbro changed. The projects named here have no part in Gabbro and do not endorse it.

## Rust

Rust is the largest source of the surface syntax and of the idea that ownership is checked at compile time.

| Form from Rust | In Gabbro |
|---|---|
| `fn f(x: T) -> R { ... }` | the same head; failure (`else E`) and clauses follow it; no expression at the end of a body is its result, `return` is written |
| `let`, `let mut` | the same; a name cannot be declared twice while it is known |
| `let x = e else { ... }` | the `else` receives every failure of `e`; it is the only path a failure takes besides `?` |
| `let Some(x) = e else { ... }`, `if let` | `let .some(x) = e else { ... }`, `if let .some(x) = e { ... }`, for one case of a union only |
| `e?` | the same; a new error type says by `caused_by` what it makes of the other, and one that is a case of a union is put there |
| ownership, moves, `&T`, `&mut T` | the same distinction of one writer or many readers; no lifetime parameters: a result names its source with `from`; owned values are ended by a written call, not at the end of a scope; `&out T` is new |
| `&[T]`, `[T; N]`, `[v; N]` | slices and arrays with the length in front, `&[]T`, `[N]T`; `[v; N]` as a value is the same |
| `u8` to `u128`, `i8` to `i128`, `usize`, `isize`, `f32`, `f64`, `bool` | the same names; a range can be part of the type, `u32 in 0 ..< 64` |
| `e as T` | only where the value fits; a conversion that loses bits has a name of its own |
| `match e { pattern => ... }`, `_`, `\|` between patterns | cases are written `.name(...)`; an arm is always a block |
| `enum` with data in its variants | `union`, with cases |
| `struct R;` without fields | `record R;` |
| `impl Trait for Type`, `dyn Trait` and which traits it admits, `Trait::f(&x)` | `implement I for T`, `dyn I`, `I.f(&x)`; `interface` for `trait` |
| closures, `\|a, b\| a.x < b.x`, each with a type of its own, kept in a type parameter | the same writing for an argument whose type is `F` with `[F: Less[T]]`; it borrows what it reads and changes none of it, and there are no other kinds |
| functions of a trait with a body, traits that ask for others, `T::Item`, `Vec<T, A = Global>` | functions of an interface with a body, `interface Key: copied`, `S.T` for the parameter `T` of the interface that `S` implements, `[T: type, H: heap = heap]` |
| patterns inside patterns, `match (a, b)`, an arm that returns | the same, `match a, b`; an arm that leaves is one of `return`, `break`, `continue` |
| a `struct` that holds references; iterators, `Iterator::next`, `for x in it` | a record that holds borrows, or a list of them, is a borrow itself, and `from` at a parameter names what it takes up; `implement Walk[T]`, whose `next` lends one element until the next call; `for x in it` |
| `f::<T>(x)` | `f::[T](x)`; generic arguments stand in `[ ]` everywhere, the mark `::` only in expressions |
| `loop`, `for x in xs`, `a..=b`, labelled loops | the same; `a ..= b`, labels without `'` |
| `pub`, `use`, `use ... as n`, `const`, `static` | the same words; paths use `.`; a `static` that changes has the type of what protects it |
| `///` before a declaration | the same |
| `std::thread::available_parallelism` | `cpu.available()`, which a pool asks by itself |

## Other languages

| Language | Form | In Gabbro |
|---|---|---|
| Eiffel | contracts of a routine, class invariants, `old` | clauses in the head of a function, `invariant` in a record; they are decided; only one that its author writes as `check` can run |
| Dafny | the words `requires`, `ensures`, `invariant`, `decreases`; `==>`, `forall`, `exists`, `unchanged` in clauses | the same words; every clause that can be written is decided, so there are no proofs and no hints for a prover beyond `assert`; `unchanged(e)` names values, not objects |
| Dafny, SPARK | functions and values that only clauses use, and a function that is called for its `ensures` | `assert` begins every such statement, `assert let`, `assert f(x);`, and a use by code is refused |
| Dafny, SPARK | `int` and `Big_Integer`, numbers without a width in specifications; one step of a recursive function known where it is called | the result `integer` of a function that nobody runs; exactly one step, written into the clause language |
| Zig | `+%`, `-%`, `*%` for wrapping and `+\|`, `-\|`, `*\|` for saturating arithmetic | the same operators; `+?`, `-?`, `*?` are new: they fail when the result does not fit |
| ispc, OpenMP `simd` | a loop written for one element that runs in the lanes of vectors | `for x in xs on lanes { }`; what cannot run so is refused, the order of a sum of floats is stated, `lanes(16)`, and the same word stands beside a pool of workers |
| Zig | `enum(u2) { five = 0, _ }` | `union Length: u2 { five = 0; other(u2); }`, a union like every other whose cases have codes in a layout; no conversion from a number |
| Rust | `Arc`; a field named like the local that fills it, `Point { x, y }` | `own[common[T], H]` keeps the heap in the type, and one that could come to own itself is refused; `Point(x, y: 2)` |
| D, C++ | `inout` functions, `this auto&& self`: one function for the constant and the changeable argument | `&mut?` at a parameter and at the result declares `f` and `f_mut`; both are checked where they are declared, and the name at the call says which one it is |
| Zig | `errdefer` | `defer else { ... }`, for the values that are still there; a call that fails gives them back under their names |
| Rust | `{name}` in the text of `format!`, a trait for what a type prints | a text with holes is an array of parts and an ordinary value; a type gives as many parts as it says; no macro, no formatting before the call that writes |
| Rust | `pub use`, a module that shows names of another | the same words, for sets of effects too; a set that is private there stays private |
| Rust | `if` and `match` as values | behind `=` and `return` only, one value per arm, so no statement hides in an expression |
| Rust, Go | a project file with dependencies by name, a lock file written by the tool, sums of the texts | the file is a declaration of the language; a hash stands in the lock file alone, with the rights that a library asks for |
| Rust, Go | `std::process::Command`, `os/exec`: a file, arguments that stay apart, streams that are named | an order is one record; nothing else that is open goes over, and how the program ended must be taken |
| Zig | fields of a record with a value of their own, `test` | `port: u16 = 80;`, a constant; `on test`, an entry like the others |
| Go | `defer`; the length before the element in `[]T` and `[N]T` | `defer x.free();` runs at the end of its block, not of its function |
| Go | a deadline as a value that every wait below takes, as in its `context` | `until:` and the type `deadline`, a name for a moment that the program cannot read |
| Swift, Zig | `throw e`, `return error.E`: leaving by an error is written differently from a result | `fail e;` returns a value of the error type; no error leaves a function whose head does not name it |
| Rust | `#[must_use]`; methods that a trait gives to every iterator; `if let ... && ...` | no result is lost without `let _ =`, of whatever type; `Chained` for every walk, known where a file uses its module; a condition behind the one case of an `if let` |
| Rust, C++ | `Borrow`, lookup in a map of owned texts by a borrowed one; transparent comparison | the key states what names it, `Key[N]`, and one lookup takes that name |
| Abseil | a lock taken when a condition holds, `Mutex::LockWhen` | `lock_when`; who leaves wakes one waiter, who wakes the next |
| Rust | `impl From<E> for F`, by which `?` turns one error into another | `implement caused_by[E] for F`; `?` looks there first |
| Rust, C with GCC | `#[cold]`; `__builtin_expect_with_probability` for a branch that nobody foresees | `@inline(.rare)`; `select`, which is never a branch; ways that fail are rare by themselves |
| Rust | a channel as `Sender` and `Receiver`; `split` of a queue into two halves; `..` for the fields that a pattern leaves out | an end holds a common owner, and only through it an atomic gives or takes, so the rule holds for every structure of a program; `_` as the last part |
| Rust, C++26, Zig | derived serialisation, reflection, `inline for` over fields | `T: fields[I]`, `f.of(y)`, `f.of_mut(y)`, checked once against the interface of the fields |
| Zig | `f() catch \|e\| switch (e) { ... }` | `f() else e => match e { ... }`: an arm that gives a value or leaves |
| Go, Zig, Rust | `for i, x := range xs`, `for (xs, 0..) \|x, i\|`, `enumerate` | `for i, x in xs`; the invariants of the loop name `i` |
| C, Rust, Ada | the number of an enumeration by `as` or as the index of an array | `NEXT[door as usize]` for a union without parts; the bound of the index follows from the cases |
| Rust | `for x in vec` consumes the vector | a linear source is consumed by its loop, which ends it by `Draining.end`; nothing is dropped without a call |
| Koka | a name for a set of effects | `type Disk = uses wait event, ask host.system;`, used as `uses of Disk`, within one module; a caller elsewhere sees the items |
| Swift | `a ..< b`; `.name` for a member of the expected type; arguments with the name of their parameter | the same |
| Python | `with` for a block that holds something | `with q = queue.lock() { ... }`; the value is a right and cannot leave the block |
| C | blocks in braces, `;`, compound assignment, most operators | `&`, `\|`, `^` and shifts are not mixed with other operators without parentheses |
| C++ | the names of the orders of atomic accesses: `relaxed`, `acquire`, `release` | written `.relaxed`, `.acquire`, `.release` |

Similar to, without a claim of origin: number types with a range and Ada's subtypes; `protocol` and session types;
`uses` in a head and effect systems; `on grid` and the grids of accelerator languages.

The search described in CLAUSE-SEARCH.md puts known methods together: search that learns
a clause from each contradiction, the simplex method with bounds, Bland's rule, Gomory cuts, and instances of properties
of arrays at index terms.

The rights that are values (`lend` and `take_back`, `cpu.quiet`, `ticket`), devices, layouts of registers, platform
descriptions and the clauses `uses` and `costs` have the form that Gabbro's own model asks for.

## The prototype

The places of the fields in the instructions for SM 12.0, in `prototype/selfc/src/encode.gab` and
`prototype/gab/back/src/nv/enc.rs`, follow NAK, the open compiler for NVIDIA cards in Mesa (MIT licence).
