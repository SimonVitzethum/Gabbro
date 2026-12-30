# The syntax of Gabbro

**Draft.** No checker or compiler of the whole language exists yet; those of its first stage (appendix A.1) are the Lean
definitions in `core/Core/Lang/M0a`.

This document defines the written form of Gabbro and the static rules that belong to each form; syntax is defined
nowhere else. What a form means, and the guarantees, are defined by the model of [PERFECT-MODEL.md](PERFECT-MODEL.md),
which wins over this one. A refusal of the checker is written as `[name]`; section 27 lists every refusal. The status of
a form in the model is given in section 23: *core* (its core instructions exist), *library* (Gabbro code or a device
program over core instructions), or *extension Xn* (the named addition to the core instructions is needed first). A form
whose extension is missing is refused with [`not-in-model`]; it is never accepted on trust.

| To | Read |
|---|---|
| write a program | sections 1 and 2, then the path at the end of section 2 |
| write programs that talk to others, keep secrets or survive crashes | besides 12, 13, 10.6 and 15 |
| write a kernel, a driver, a monitor | the path in section 16, then 17, 18, 21 and 24 |
| write kernels for accelerators, or draw | the path in section 19, then 20 |
| build the parser, the checker or the compiler | part III; its first two stages are appendix A |

# Part I: The language

## 1. Principles

Six ideas carry the language. Every rule in this document follows from them.

1. **Few forms; everything else is a function.** The grammar has forms for structure: declarations, control flow,
   scopes, clauses, one form for each meaning. What a machine can *compute* is a function whose body in Gabbro is its
   meaning (section 24.1). What it can *do to the world* is an operation of the language that needs a right. A new
   ability of hardware adds a function or an operation, never a keyword. The library holds what is left, and that a
   program could have written itself.
2. **A right is a value.** One verb acquires a right and returns a value whose type names the thing, its holder and the
   right. What needs the right accepts only that type, and the counterpart of the verb ends it. A wrong use has no
   spelling: it is a type error at the place of the mistake, not a rule to remember. A number never becomes a right, and
   what proves something is never copied like a number.
3. **One writer.** At every moment a place that can be written through one name can be reached through no other. Names
   for reading only may coincide, since nothing changes under them. Memory that several contexts or parties really
   change has types of its own, listed in section 7.3, and the rule ends only there. It holds for all types alike, so
   neither equal types nor another view of the same bytes make an exception.
4. **What is decided costs nothing.** Clauses (`requires`, `ensures`, `invariant`, `assert`, `decreases`, `uses`,
   `costs`) are decided by the checker and erased by the compiler; what runs is a test that is written, an `if` or a
   `check`. What a program cannot do is a fact that saves run time everywhere; nobody promises it, and nothing
   is undefined when someone is wrong (section 26).
5. **What costs or can fail is written.** No operation checks, allocates, copies, locks, waits, dispatches indirectly or
   initialises without a word in the source that says so. A failure leaves a call only through `else` and `?`.
6. **The outside is not believed.** What another program, a device, a host or a fault delivers is a value of its type
   and nothing more: no clause holds of it before the program has tested it, and a wait for it has an end.

Little is written: a clause is required only on a `pub` function; elsewhere it is inferred, and where inference fails
the refusal names the one place at which a clause is needed [`clause-needed`]. A name states a meaning, never a vendor
or an instruction set. Every refusal points at a source span, in generated text at the form that produced it.

## 2. Tour

A program is a set of modules. The root module declares what exists for the whole run. This one runs under a system:

```gabbro
use std.files;

declare app: domain(memory: 64 * MiB, ready: 16 * MiB);

fn main() -> u8 on start {
    files.print("hello\n") else return 1;
    return 0;
}
```

The next one needs no system: `console` is somebody outside, reached by a channel. The way there names the platform
(section 12.3).

```gabbro
declare app: domain(memory: 8 * MiB);
declare console: party;
declare log: channel[u64] to console;

fn main() on start {
    let mut numbers = memory.allocate_slice::[u64](100) else {
        log.send(0);
        return;
    }
    for i in 0 ..< numbers.len {
        let n = i as u64;
        numbers[i] = n * n;
    }
    let mut total: u64 = 0;
    for x in &numbers { total +%= *x; }
    log.send(total);
    numbers.free();
}
```

`allocate_slice` can fail, so its call has an `else`. The index `i` lies below `numbers.len` by the loop header, so the
store needs no test. `+%` wraps; a plain `+` whose result might not fit is refused. Every path frees `numbers`.

Shared data lives inside the lock that protects it:

```gabbro
record Counter {
    value: u32;
    limit: u32;
    invariant value <= limit;
}

static counter: locked[Counter] = locked.new(Counter(value: 0, limit: 1000));

pub fn increment() -> u32 else AtLimit
    ensures result >= 1
    uses lock counter, wait
{
    with c = counter.lock() {
        if c.value == c.limit { fail AtLimit(); }
        c.value += 1;
        return c.value;
    }
}

pub record AtLimit;
```

`with` holds the lock for the block and releases it on every exit. A `locked` value lets a waiting context sleep, so
`increment` may wait and its header says so (section 11.2). There is no other way to reach the data, so there is no list
of protected names. The invariant is decided where the block ends; no code is emitted for it.

Two names never mean the same memory while one of them can write:

```gabbro
fn add_scaled(total: &mut []f32, xs: &[]f32, factor: &f32) requires total.len == xs.len {
    for i in 0 ..< total.len {
        total[i] += xs[i] * *factor;
    }
}
```

A store to `total` changes neither `xs` nor `factor`. So `factor` is loaded once and the loop runs on vectors, without a
test for overlap. The call `add_scaled(&mut a, &a, &f)` is refused where it stands [`borrow-conflict`].

A right to use something is always a value with a type that tells who holds what. Memory for a device shows it:

```gabbro
layout Nic {
    buffer: register[device_address[board.nic, .write, 2048], .write] at 0x00;
    go: register[u32, .starts] at 0x08;
    received: register[u32, .read] at 0x0C;
}

interface Board {
    declare nic: device[Nic];
    declare nic_line: interrupt;
}

declare board: platform[Board];
declare arrived: question[u32, u32](start: .go, by: board.nic_line, value: .received) to board.nic;

fn receive() -> own[pages] else Failed {
    let packet = pages.allocate(1)?;
    defer else packet.free();
    let loan = lend packet to board.nic for .write?;
    defer else loan.free();
    board.nic.buffer.write(loan.address(0, 2048));
    let pending = arrived.begin(1)?;
    let size = pending.wait(until: time.seconds(1).from_now()) else 0;
    let filled = loan.take_back()?;
    if size == 0 {
        filled.free();
        fail Failed();
    }
    return filled;
}
```

`loan` has the type `lent[pages, board.nic, .write]`: these pages, lent to this device, for writing. `lend` is the only
source of such a value, the register `buffer` accepts nothing but an address inside one, and `take_back` ends it. While
the device has the pages, `packet` does not exist for the program. A plain number in the register, a loan to another
device, a use of the pages too early and a loan that is never ended are type errors. Every right follows this pattern:

| Verb | Value | Ended by |
|---|---|---|
| `memory.allocate(v)`, `b.make(v)` | `own[T]` | `x.free()`, `x.take_apart()` |
| `lend p to nic for .write` | `lent[pages, nic, .write]` | `take_back()` |
| `lend p to space[a] for .read` | `lent[pages, space, .read]`: a mapping | `take_back()` |
| `lend xs to gpu for .read` | `lent[[]f32, gpu, .read]` | `take_back()` |
| `with q = queue.lock()` | `&mut Queue` | the end of the block |
| `with q = cpu.interrupts_off()` | `&mut cpu.quiet` | the end of the block |
| `cpu.switch(q, next, then)` | `own[execution]`, given to `then` | the next `switch` to it |
| `resolve.ask(name)` | `pending[resolve]` | `wait`, `abandon` |
| `f.start(a)`, `k.dispatch(q, a)` | `started[f]`, `ticket[k, A]` with the type of `a` | `wait` |

**A path through part I.** Each step is a few pages. Its first program is short, whole and uses nothing from a later
step; the programs in the last column are larger and may. `&xs` lends a value to a function that reads it, `&mut xs` to
one that changes it; step 3 has the rest of that.

| Step | You can then write | Read | First program | Then |
|---|---|---|---|---|
| 1 | a function on numbers and arrays that cannot leave them | 6.1, 6.2, 6.7, 9.1, 9.3 | [start/largest](../examples/language/start/largest.gab) | |
| 2 | records, cases, and calls that fail | 6.4, 6.5, 8 | [start/shapes](../examples/language/start/shapes.gab) | |
| 3 | objects with an owner, and lend them to functions | 10.1, the table in 7.3 | [start/letter](../examples/language/start/letter.gab) | |
| 4 | modules, interfaces and code for many types | 5, 7.4, 7.5 | [start/boxes](../examples/language/start/boxes.gab) | [std/sort](../std/sort.gab), [std/short](../std/short.gab) |
| 5 | lists, trees and graphs | 10.2, 10.7 | the program in 10.7 | [std/list](../std/list.gab), [tools/formula](../examples/language/tools/formula.gab) |
| 6 | clauses, and tell a false one from an undecided one | 7.1, 7.2 | [start/account](../examples/language/start/account.gab) | [std/map](../std/map.gab) |
| 7 | a tool with files, a client, a deadline | 12.5, 14.3, 15 | [start/lines](../examples/language/start/lines.gab) | [tools/words](../examples/language/tools/words.gab) |
| 8 | several contexts and the data they share | 9.2, 11.1 to 11.3 | [start/counters](../examples/language/start/counters.gab) | [server/main](../examples/language/server/main.gab) |
| 9 | a program with secrets | 13.1 to 13.3 | the program in 13.1 | [net/client](../examples/language/net/client.gab) |

**The entry part.** A program that computes, reads and writes files, talks over the network and uses several threads
needs the forms of this table and no other. The programs in `start` and `tools` are written with them alone. What is not
here is for devices, kernels, accelerators, secrets, other formats of memory, or for a library that wants more speed;
whoever does not use it does not meet its refusals either.

<!-- entry -->
| What | In the entry part |
|---|---|
| declarations | `use`, `pub`, `const`, `static`, `type`, `record`, `union`, `fn`, `interface`, `implement`, `for`, `declare` with `domain`, `workers` and `party` |
| statements | `let`, `mut`, `if`, `else`, `match`, `while`, `loop`, `bounded`, `break`, `continue`, `return`, `fail`, `defer`, `with`, `on` |
| expressions | calls, `as`, `in`, `true`, `false`, `f(x)?`, `f(x) else v`, `&x`, `&mut x`, a function `\|a, b\| e` where it is used |
| clauses, when the checker asks for one | `requires`, `ensures`, `invariant`, `assert`, `forall`, `exists`, `decreases`, `uses`, `from` |
| types | numbers, `bool`, `[N]T`, `&T`, `&mut T`, `&[]T`, `optional[T]`, `own[T]`, `arena[T]`, `locked[T]`, `atomic[T]`, and from the library `List[T]`, `Map[K, V]` |
| refusals of names and types | `syntax-error`, `name-unknown`, `name-twice`, `access-private`, `type-mismatch`, `type-needed`, `argument-mismatch`, `return-missing`, `assign-immutable`, `match-inexact`, `value-unused`, `failure-unhandled`, `handler-falls-through` |
| of values | `overflow-possible`, `division-by-zero`, `index-unproven`, `length-mismatch`, `read-before-write`, `requires-unproven`, `ensures-unproven`, `assert-unproven`, `invariant-broken`, `clause-needed`, `clause-undecided`, `no-measure` |
| of memory and threads | `borrow-conflict`, `borrow-escapes`, `source-missing`, `used-after-move`, `value-leaked`, `contract-missing`, `unshared-static`, `race-possible`, `passes-conflict`, `lock-order` |
<!-- end -->

After step 4 the rest can be read in any order. A kernel has a path of its own at the beginning of section 16, code for
accelerators one at the beginning of section 19. Section 3 has all words, marks, kinds and types in tables, section 27
the refusals and what to do about each.

## 3. All forms

### 3.1 Words and marks

<!-- reserved -->
| Words | Written | Read |
|---|---|---|
| `use`, `pub`, `folder` | `use net.ring;` | brings a module or declaration into scope; `pub` shows a declaration to other modules, `pub(folder)` to its folder and the module of that name (5) |
| `const`, `static` | `static x: atomic[u32] = atomic.new(0);` | a value known at compile time; a place for the whole run, whose type says how it is shared (11.1) |
| `type`, `record`, `union`, `layout` | `union U { a(n: u8); b; }` | a name for a type; fields; exactly one of the cases; fields at fixed bytes (6) |
| `fn` | `fn f(x: T) -> R else E { }` | a function that gives an `R` or fails with an `E` (7, 8) |
| `interface`, `implement`, `for` | `implement I for T { }` | functions a type must have; their bodies for `T`; `T: I` is any `T` that has them (7.4) |
| `dyn` | `&dyn I` | a value of unknown type with the functions of `I` (7.5) |
| `declare`, `to` | `declare c: channel[u64] to p;` | an entity outside the code or for the whole run (3.3) |
| `protocol` | `protocol P { s: send M -> t; t: ; }` | the states of a conversation (12.4) |
| `when`, `needs` | `when target.has(c) { }` | selected at compile time; the ability the code asks of the hardware (5) |
| `requires`, `ensures` | `ensures result < n` | what the caller owes; what holds after (7.1) |
| `invariant`, `assert`, `decreases` | `invariant count <= N;` | what holds for every value or before every pass; what holds here; the measure by which a loop or recursion ends (7.2, 9.3) |
| `check` | `check a *% b == 1 else return;` | a test with the words of a clause (7.2) |
| `forall`, `exists`, `in`, `sum_of` | `forall i in 0 ..< n: xs[i] < 9` | for every, for some; the sum of the terms; in clauses only (7.2) |
| `uses`, `costs` | `uses lock table, wait` | what the function touches or waits for; its most steps (7.1) |
| `on` | `fn main() on start` | an entry, started by the system, by `start`, by the hardware or by a dispatch (11.1); `for ... on` runs passes on several workers (9.4) |
| `let`, `mut`, `uninit` | `let mut x: [8]u8 = uninit;` | a value; one that changes; memory without contents (9.1, 10.1) |
| `if`, `else`, `match` | `match u { .a(n) => { } .b => { } }` | branches; `else` also stands behind whatever can fail (8), and runs once that has not kept what its line promises; what ran before has run |
| `while`, `loop`, `bounded`, `backwards` | `loop bounded n { } else { }` | repeats; at most `n` passes, then the `else` block; a `for` that begins at the end, `for i in 0 ..< n backwards { }` (9.3) |
| `break`, `continue`, `return`, `fail` | `if n == 0 { fail E(); }` | leaves a loop, a pass, the function with its result, the function with an error (8) |
| `defer`, `with` | `with g = l.lock() { }` | a block that runs at every exit; a right for one block (8, 9.2) |
| `lend`, `out` | `lend p to nic for .write`, `&out x` | memory for a device, space or guest (10.5); memory lent to be written first (7.3) |
| `as` | `x as u32` | the same value in another type, or refused (6.2) |
| `at`, `from`, `after` | `-> &T from self` | the place in a layout (6.6); what a result borrows or a parameter takes up (7.3); the order of locks (11.2) |
| `true`, `false` | `let on = true;` | the two values of `bool` |
<!-- end -->

| Mark | Read |
|---|---|
| `f(x)?`; `f(x) else v`; `f(x) else e { ... }`; `f(x) else e => v` | if `f` fails: fail as it does; take `v`; run the block with the error `e`; take `v`, made of `e` (8) |
| `&x`, `&mut x` | lent for reading; for reading and writing, exclusively (7.3) |
| `.b`, `T.b` | the case `b` of the union expected here, of the union `T` (6.5) |
| `u32 in 0 ..< n`, `a ..= b` | a number with a range; the second end included (6.1) |
| `f::[u64](x)`, `Ring[u32, 64]` | with these types and numbers for the names in `[ ]` of the declaration (7.4) |
| `sort.by(xs, \|a, b\| a.x < b.x)` | a function where it is used (7.5) |
| `+%`, `+\|`, `+?` | wraps, stops at the end of the range, can fail; plain `+` is exact or refused (6.2) |
| `==>`, `result`, `old(e)`, `unchanged(e)` | in clauses: implies; the result; `e` as it was before; `e` is as it was before (7.2) |
| `_`; `name:` before a loop | nothing is bound; a label for `break` and `continue` |

### 3.2 Attributes

An attribute controls representation, speed or protection, never a result. The set is closed [`name-unknown`]; one that
cannot be honoured is refused [`attribute-impossible`], and so are `@guard`, `@fresh`, `@error` and
`@outside` outside the language.
Several stand in the order of this table, each once [`syntax-error`].

| Attribute | Effect |
|---|---|
| `@align(n)` | a field or static starts at a multiple of `n` bytes, and nothing else lies in the blocks of `n` bytes that it uses; `@align(target.cache_line)` keeps two contexts from disturbing each other |
| `@size(n)`, `@bank(n)` | a layout has `n` bytes (6.6); a register that a mode bit of the device selects (17.1) |
| `@clause_effort(n)` | behind the first word of a clause: how many times the effort of one clause may be spent on it (7.2) |
| `@inline(.always)`, `@inline(.never)`, `@inline(.rare)`, `@tail` | code generation of a function (7.5) |
| `@protected(.detect)`, `@protected(.correct)` | a function or a block runs more than once and compares (13.5, X29) |
| `@constant_time` | the function takes labelled arguments: nothing in it takes longer for one value than for another (13.1); in an interface, every implementation has it |
| `@opaque(.linear)`, `@opaque(.unique)` | the kind of a record that is a right although its parts are none (6.4, X30); the types of section 3.4 have it, those also with `.plain` and `.borrow` |
| `@ends` | in some outcome a right that the function takes ends without another in its place; every other gives back each right it takes, in its result, there also as another, or in its error |
| `@guard` | the result exists only behind `with` (9.2) |
| `@fresh` | an operation where a right of the language begins |
| `@field` | read like a field, without parentheses, `xs.len`; costs one step; in a program for a method that gives a field of `self` |
| `@error(...)` | the bound of an approximate operation (6.3) |
| `@outside` | what the operation gives or writes is an outside value (19.5) |

### 3.3 Kinds of `declare`

An argument with `?` may be left out; `to p` stands behind the declaration.

<!-- kinds -->
| Kind | Arguments | Declares |
|---|---|---|
| `level` | `above: level_name` | a security level above a named one; `level.public` and `level.secret` exist (13.1) |
| `domain` | `memory: usize, ready?: usize, level?: level_name, share?: u8, isolated?: bool, node?: u16` | an isolation domain, `.public` if no `level` is given, with limits of memory, in bytes, and of processor time (15, 18.4); `ready` of the `memory` is really there before the entry begins, and more `ready` than `memory` is [`budget-exceeded`]; the node its memory comes from (16.12) |
| `party` | `level?: level_name, domain?: domain, signs?: [32]u8` | somebody outside: a service, a peer, a host, a person; `level` is what it may learn, `.public` if none is given, `signs` the key that its signatures fit |
| `channel[T: wire]` | `level?: level_name` | `to p`: messages in one direction; `level` is the highest that is sent, without it that of `p` (12.3) |
| `question[Q: wire, R: wire]` | `level?: level_name, items?, random?: random.Source, start?: register_name, by?: interrupt, value?: register_name` | `to p`: a request with an answer (12.3, 13.4, 17.1) |
| `signed_question[Q: wire, R: wire]` | `level?: level_name` | the same with a proof of origin (13.3) |
| `session[P: protocol_name]` | `side: session_side, level?: level_name, authentic?: bool` | `to p`: a connection by the protocol `P` (12.4) |
| `outside_call[F: function_type]` | `name: &[]u8` | `to p`: a call into the system or the firmware below, as the platform describes it (12.5, 16.10) |
| `tag_context` | `both_sides?: bool, raw?: bool` | a purpose of tags (13.3) |
| `traffic_keys` | `began: &[]u8, answered: &[]u8, prefix?: &[]u8` | `to p`: the labels by which a protocol with the party `p` tells what the end that began sends from what the other does (13.3) |
| `reveal` | `from_level: level_name, by: function, through?: channel_name, times?: u64, values?: u64, loss?: u32` | which function may lower a label, and how often (13.2) |
| `policy` | `deterministic?: bool, open_channel?: timing_channel, faults?: fault_kind, most_faults?: u32, hold_steps?: u64, instances?: u32, clause_effort?: u32, function_effort?: u32, checks?: u32, constant_steps?: u64, vectors?: &[]usize` | rules and limits for the whole program, in its program file (6.3, 7.2, 7.4, 9.4, 11.2, 13.1, 13.5, 22.7) |
| `workers` | `domain?: domain, count?: usize, stack?: usize, tasks?: usize` | a pool of contexts, as many as there are processors for the program or as `count` says; with `tasks` it runs tasks (9.4, 11.9) |
| `driver[I: interface_name]` | `implementation?: I` | the value or static that serves a role: a device of the board, the heap, the pages, the scheduler (21.1, 16.11, 16.5) |
| `crate` | `source?: &[]u8, library?: &[]u8, programs?: &[]crate.Program, modules?: &[]crate.Module, dependencies?: &[]crate.Dependency, flags?: &[]&[]u8, clause_effort?: u32, function_effort?: u32` | what is built from a source tree, in its file `crate.gab` (21.5) |
| `platform[I: interface_name]` | those of section 21.1 | a board |
| `device[L: register_layout]` | `window?: u64, ports?: u16, transfers?: transfers, address_bits?: u8, in_memory?: bool` | a device with the registers `L` (17) |
| `interrupt` | `number: u32, trigger?: Trigger` | an interrupt line (16.3) |
| `messages` | `count: u32` | interrupts that a device sends as messages (16.3) |
| `system_register[L: register_layout]` | `number: u32` | a register of the processor (16.7) |
| `executable` | `format: ExecutableFormat, entry: function, base?: u64` | the image (16.1) |
| `provides[I: interface_name]` | `from_world: world` | services for the software above (18.2) |
| `static_choice` | `initial: bool` | a branch that is patched when its value changes (18.3) |
| `accelerator` | `units?: units, most?: usize` | devices that run kernels (19.7) |
| `pipeline` | `vertex: function, fragment: function, cull: graphics.Facing, depth?: graphics.DepthTest, keep_depth?: bool, stencil?: graphics.Stencil, samples?: usize, blend?: graphics.Blending` | how triangles are drawn (20) |
<!-- end -->

### 3.4 Types with a rule of their own

Their contents are hidden; what can be done with them are the operations of their section. *Linear* ones are consumed
exactly once (6.4). Each has a rule that no declaration of a program could state. What needs no more than to be linear
or unique, or that only its module makes it, is an ordinary record of its module (6.4): `counters.Counter`,
`guest.Machine`, `crypto.Sealer`, `time.Duration`.

<!-- types -->
| Types for | Section | linear | unique | plain | borrow |
|---|---|---|---|---|---|
| values | 6.3, 6.7, 14.2 | - | `view[T: type, R: usize]` | `flushed[T: floating]`, `cleared[T: plain]` | `simd.chunk[T: number, N: usize]`, `passes[T: type]` |
| memory | 10.1 to 10.4, 16.11 | `own[T: type, H: heap]`, `slot[P: named_place]` | `unwritten[T: type]`, `block`, `memory.arena[T: copied]`, `pool[T: type, N: usize]`, `common[T: type]`, `pages` | `handle[P: named_place]`, `memory.item[T: type]` | - |
| loans | 10.5 | `lent[T: type, Y: holder, R: right]`, `loans.batch_of[N: usize, T: type, Y: holder, R: right]`, `drain[T: type]` | `shared.exposed[T: type]` | `device_address[Y: holder, R: right, N: usize]`, `device_part[Y: holder, R: right]` | - |
| memory that survives | 10.6 | - | `durable[L: wire]` | - | - |
| locks and shared data | 11.2 to 11.5, 11.8, 16.4 | `retired[T: type]` | `locked[T: type, K: lock_use]`, `atomic[T: atomic_word]`, `published[T: type, W: static_place]`, `writer[W: static_place]`, `readers.section`, `per_context[T: type]`, `per_cpu[T: type]` | - | `cursor[T: type, W: static_place]` |
| contexts, messages | 9.4, 11.1, 11.6, 11.7, 11.9 | `started[F: function]` | `parallel.job_scope`, `atomics.chain[T: type]`, `atomics.linked[T: type]` | - | - |
| the outside | 12 | `pending[Q: question_name]`, `link[S: session_name, X: state_name]` | - | - | - |
| secrets | 13 | `key[P: key_purpose]`, `crypto.session_secret[S: Side]` | - | `secret[T: plain, L: level_name]`, `protected[T: plain, H: protection]` | - |
| time, targets | 15, 21 | - | - | `target.capability`, `deadline` | - |
| start, spaces | 16.1, 16.2 | `boot.memory`, `boot.window`, `space` | `translation.table` | - | - |
| processors, interrupts | 16.3, 16.4 | `interrupts.line` | `cpu.quiet`, `cpu.steady`, `cpu.fault`, `cpu.tally` | `interrupts.message_target` | `cpu.paused` |
| threads, user programs, tracing | 16.5, 16.6, 16.8 | `execution`, `ended` | - | - | - |
| devices | 17 | `window.region[L: register_layout, D: device_name]` | `register[T: register_value, A: RegisterAccess]` | - | - |
| guests, loaded code | 18 | - | `world.world` | - | - |
| kernels | 19.1, 19.2 | `copying` | `offsets`, `appender[T: plain]`, `lane_id`, `group_id`, `grid_id`, `subgroup_id`, `rank` | - | `group_memory[T: zeroable, N: usize]` |
| dispatch, memory of accelerators | 19.3, 19.4 | `accelerator.queue[D: device_name]`, `accelerator.ticket[K: function, H: type]`, `accelerator.moving[L: type]`, `resources.resources[R: type, N: usize, D: device_name]` | - | `accelerator.launch[K: function, D: device_name, P: LaunchPart]` | - |
| matrices, images, rays, video, drawing | 19.5, 19.9, 19.10, 20 | - | `texture.image[F: PixelFormat, R: usize]`, `texture.samples[F: PixelFormat]`, `texture.cube[F: PixelFormat]`, `rays.scene`, `video.decoder`, `video.encoder`, `video.stream` | `matrix.tile[T: number, R: usize, C: usize]`, `matrix.f6`, `matrix.f6_wide`, `matrix.f4`, `video.picture`, `graphics.clip_position`, `graphics.smooth[T: wide[number]]`, `graphics.flat[T: wide[number]]` | - |
<!-- end -->

### 3.5 Which form for what

Where two forms could say nearly the same, one of them is the usual one. The other says something that the first cannot,
which the last column names; where that does not hold, the first is what a reader expects.

| Meant | Written | The other form, and what it says more |
|---|---|---|
| it cannot be done | `else E`, `fail E();` | `optional[T]`: nothing went wrong, there is none. Never `false`, 0 or a number out of range, which a caller can overlook |
| hand a failure on | `f()?` | `else e => fail .b(e);`: another case than `?` would choose, or more in it than the cause |
| go on with another value | `f() else v` | `else e => v`: the value depends on the error; `else { ... }`: more is to be done |
| only this case | `let .some(x) = o else return;` | `if let .some(x) = o { }`: the others need nothing; `match`: each has its own way |
| several cases alike | `.halted \| .interrupted => { }` | `_ => { }`: also every case that is added later |
| every element | `for x in xs`, `for i, x in xs` | `for i in 0 ..< n`: the index leads into several arrays or to a neighbour |
| until something holds | `while c { }`, whose measure is found where `c` compares numbers | `decreases e`: another measure; `loop bounded n { } else { }`: none is known, and `else` says what happens then |
| a tree of any depth | a parameter `depth: usize in 0 ..= N` that each call lowers | `decreases depth_of(*t)`: the depth is a property of the data |
| one of two values | `if c { a } else { b }` | `select(c, a, b)`: both are computed, and the time does not tell which; the choice in a clause |
| another number type | `x as u32`, exact or refused | `convert::[u32](x) else v`: may not fit; `wrap`, `saturate`: another value is meant |
| a sum | `a + b`, exact or refused | `a +? b` can fail, `a +% b` wraps, `a +\| b` stops at the end |
| a part under a short name | `let r = &mut x.f;` | `with g = l.lock() { }`: a right that is given back at the end of the block |
| the same value twice | `&x` | `x.copy()`: two that change apart, and above 64 bytes a cost that is seen |
| a value of a record | `T(a: 1, b)` in its module | `T.new(...)`, `create`, `of`, `open`: for others, with what may fail in the header (6.4) |
| it holds here | nothing, where the checker finds it | `assert p;`: a step it needs; `requires p`: the caller sees to it; `check p else ...`: it cannot be decided, and the test runs |
| the same effects in many headers | a set with a name (7.1) | the effects one by one, where they differ |
| numbers and parts out of bytes | `Source` and `Target` of `std.bytes`, a `layout` where the place of each field is fixed | an index that is counted along by hand: a format that jumps |

## 4. Programs

The folder [examples/language](../examples/language) is one source tree: `kernel/main.gab` there is the module
`kernel.main`. Every name is declared in the tree, in the library [std](../std/README.md) or belongs to the language.
The programs to begin with stand in the paths of sections 2, 16 and 19; these are larger:

| Program | Files | It shows |
|---|---|---|
| The values of a kernel; a scheduler | [kernel/tour](../examples/language/kernel/tour.gab), [kernel/threads](../examples/language/kernel/threads.gab), [kernel/shares](../examples/language/kernel/shares.gab) | `quiet`, a loan, a thread; ownership of threads, `cpu.switch`, clauses with `forall`; a queue for each processor |
| One kernel, three boards | [kernel/main](../examples/language/kernel/main.gab), [kernel/board](../examples/language/kernel/board.gab), [drivers/ns16550](../examples/language/drivers/ns16550.gab), [drivers/pl011](../examples/language/drivers/pl011.gab), [platform/pc](../examples/language/platform/pc.gab), [platform/virt_arm](../examples/language/platform/virt_arm.gab), [platform/vision_five_2](../examples/language/platform/vision_five_2.gab) | start, address spaces, two user programs, timer, system calls; a new board is one file |
| A second processor | [kernel/processors](../examples/language/kernel/processors.gab), [drivers/claim_controller](../examples/language/drivers/claim_controller.gab), [drivers/compare_timer](../examples/language/drivers/compare_timer.gab), [platform/pair](../examples/language/platform/pair.gab) | an interrupt controller and a timer that are of no known kind |
| Mapping one page; a heap | [kernel/mapper](../examples/language/kernel/mapper.gab), [std/slabs](../std/slabs.gab) | page tables of any number of levels, `rank`, waiting after the lock; a list inside the freed memory, an invariant |
| Receiving from a network device, sending to one | [kernel/network](../examples/language/kernel/network.gab), [drivers/sender](../examples/language/drivers/sender.gab) | buffers lent to a device, taken back in batches; a ring of descriptors, one `start` for many |
| Rings without locks | [std/ring](../std/ring.gab), [std/queue](../std/queue.gab) | `given` and `given_empty`, an end for each side; several contexts that compete for one place |
| A server | [server/main](../examples/language/server/main.gab), [server/echo](../examples/language/server/echo.gab), [std/linux/calls](../std/linux/calls.gab), [std/linux/files](../std/linux/files.gab), [std/linux/sockets](../std/linux/sockets.gab), [std/linux/ready](../std/linux/ready.gab), [platform/linux_x86_64](../examples/language/platform/linux_x86_64.gab), [platform/linux_aarch64](../examples/language/platform/linux_aarch64.gab) | workers, a shared map and requests with a deadline; the library of its system |
| Keys and records of TLS 1.3 | [net/handshake](../examples/language/net/handshake.gab), [net/records](../examples/language/net/records.gab), [net/client](../examples/language/net/client.gab) | a whole key schedule, a sealer that owns its nonce, a program file that opens a channel |
| A log on a disk | [storage/log](../examples/language/storage/log.gab) | an `ondisk` layout, order by `flush`, what a crash leaves |
| Parts for others | [net/pool](../examples/language/net/pool.gab), [storage/btree](../examples/language/storage/btree.gab), [net/phases](../examples/language/net/phases.gab) | connections of any kind behind an interface, `lock_when`; nodes in an arena, a cursor; a protocol as one `match`, with a deadline in each phase |
| Words of a file; list, map, short text, sorting | [tools/words](../examples/language/tools/words.gab), [std/list](../std/list.gab), [std/map](../std/map.gab), [std/short](../std/short.gab), [std/sort](../std/sort.gab) | an application; library modules whole, with linear elements |
| Many operations for one call | [tools/copies](../examples/language/tools/copies.gab), [std/linux/rings](../std/linux/rings.gab) | memory shared with the system, answers that fit one operation only |
| Bytes from the fields of a record, a parser from its form | [tools/packed](../examples/language/tools/packed.gab), [tools/scan](../examples/language/tools/scan.gab) | `fields`, one function for every record; a type as the description of an input |
| A store with a rule for what leaves it, a chain without allocation | [tools/cache](../examples/language/tools/cache.gab), [tools/chain](../examples/language/tools/chain.gab) | the rule and the heap as parameters; steps that take a step |
| Texts that get numbers, looked up without a copy | [tools/names](../examples/language/tools/names.gab) | keys that own memory, `K.N` |
| Matrices whose shapes fit, kernels for every width | [tools/shapes](../examples/language/tools/shapes.gab), [compute/widths](../examples/language/compute/widths.gab) | constants in types; one text for all widths |
| A parser with its grammar, sums of any length | [tools/exact](../examples/language/tools/exact.gab) | the full promise, `integer`, statements about values |
| A tree in an arena, a test | [tools/formula](../examples/language/tools/formula.gab), [tools/json](../examples/language/tools/json.gab) | `item`, the measure of a recursion |
| Steps that are a table, computed when the program is compiled | [tools/states](../examples/language/tools/states.gab) | `NEXT[door as usize]`, a constant made by a function |
| Parsers made of parsers; a matrix over its cells | [tools/parsers](../examples/language/tools/parsers.gab), [tools/matrix](../examples/language/tools/matrix.gab) | functions kept as values, `A.V`, functions that an interface writes itself |
| Settings read into a record and shown | [tools/settings](../examples/language/tools/settings.gab) | `fields`, one function for every record |
| The shortest ways through a net | [tools/ways](../examples/language/tools/ways.gab), [std/ranking](../std/ranking.gab) | an order given as a function, a loop with a bound |
| A table whose extents the run decides | [tools/table](../examples/language/tools/table.gab) | a product of two unknown numbers in an invariant, `forall` around `exists` |
| Programs that run side by side, and how each ended; an open file handed over | [tools/together](../examples/language/tools/together.gab), [tools/handed](../examples/language/tools/handed.gab), [std/linux/programs](../std/linux/programs.gab), [std/linux/local](../std/linux/local.gab) | other programs, arguments that stay apart, an owner that must be waited for |
| Asking others | [net/nearest](../examples/language/net/nearest.gab), [net/datagrams](../examples/language/net/datagrams.gab), [net/login](../examples/language/net/login.gab), [sync/routes](../examples/language/sync/routes.gab) | two tasks of which the first counts, the way to a party, a protocol, a list read without waiting |
| A device found at run time; a guest with a disk | [drivers/card](../examples/language/drivers/card.gab), [guest/disk](../examples/language/guest/disk.gab) | a bus, a message as interrupt, loans whose type names a local (17.4); `guest.run`, one answer for each access |
| Counting, matrix products on every family | [compute/histogram](../examples/language/compute/histogram.gab), [platform/workstation](../examples/language/platform/workstation.gab), [compute/product](../examples/language/compute/product.gab), [compute/sparse](../examples/language/compute/sparse.gab) | shared atomics, dispatch, tiles, a matrix unit; indices from data without a test in the kernel |
| Loops in vectors | [compute/lanes](../examples/language/compute/lanes.gab) | products, limits, pixels, a search, neighbours |
| Kernels and batches | [compute/scaled](../examples/language/compute/scaled.gab), [compute/smooth](../examples/language/compute/smooth.gab), [compute/keep](../examples/language/compute/keep.gab), [compute/service](../examples/language/compute/service.gab) | dispatch, `hand_over`, group memory, reserving, several devices with batches on their way |
| Light followed through a scene | [compute/light](../examples/language/compute/light.gab) | a scene built by a batch, rays, a hit as an index without a test |
| Drawing; sorting | [graphics/picture](../examples/language/graphics/picture.gab), [compute/radix](../examples/language/compute/radix.gab) | stages, a pipeline, a pass; places chosen by data, passes in one command list |
| A chat server; a file server | [programs/chat](../examples/language/programs/chat.gab), [programs/http](../examples/language/programs/http.gab) | lines from many talkers sent by one worker; a path that cannot leave its root |
| A store that survives a crash; a tree on pages | [programs/kv](../examples/language/programs/kv.gab), [programs/btree](../examples/language/programs/btree.gab) | a log replayed at the start, a key found by its text; pages read and written by number |
| A log that survives a crash; a lock-free queue; a slab allocator | [low/wal](../examples/language/low/wal.gab), [low/mpsc](../examples/language/low/mpsc.gab), [low/slab](../examples/language/low/slab.gab) | two headers in turn; a chain of links pushed by many; a magazine for each context |
| A network card; page tables; a sandbox; a scheduler | [low/virtio](../examples/language/low/virtio.gab), [low/pagetable](../examples/language/low/pagetable.gab), [low/sandbox](../examples/language/low/sandbox.gab), [low/sched](../examples/language/low/sched.gab) | rings shared with a device; a walk under one lock; a program that is not trusted; fixed priorities |
| A display, sound, a matrix product, bodies in motion | [low/console](../examples/language/low/console.gab), [low/mixer](../examples/language/low/mixer.gab), [low/matmul](../examples/language/low/matmul.gab), [low/accel](../examples/language/low/accel.gab) | a picture lent while it is drawn; a deadline for every block; workers and lanes; a kernel over nine arrays |
| A password | [low/password](../examples/language/low/password.gab) | the same time for every wrong answer |
| Packing, an archive, an editor buffer | [programs/lz77](../examples/language/programs/lz77.gab), [programs/tar](../examples/language/programs/tar.gab), [programs/piece](../examples/language/programs/piece.gab) | distances checked against what was made; a name and a size in every block; pieces that move without copying |
| Secrets, words, names | [programs/crypto](../examples/language/programs/crypto.gab), [programs/grep](../examples/language/programs/grep.gab), [programs/dns](../examples/language/programs/dns.gab) | a hash and a sealed text; a matcher with fuel; a message taken apart by its lengths |
| A picture, a game, tasks, a build | [programs/ray](../examples/language/programs/ray.gab), [programs/tetris](../examples/language/programs/tetris.gab), [programs/scheduler](../examples/language/programs/scheduler.gab), [programs/build](../examples/language/programs/build.gab) | lanes over a picture; a board no index leaves; priorities that hold; steps started as programs |

## 5. Modules and configurations

**Modules.** A file is a module; its path below the source root is its name (`net/records.gab` is `net.records`), so
each part of the path is a name, and `std` and `gabbro` begin none [`name-twice`]. `use net.records;` brings the name
`records` into scope, `use net.records.Sender;` one declaration, `use ... as n;` renames, `pub use` re-exports: the
declaration has a name in this module too and stays the same one. The first name of a path may be a dependency named in
the crate file (section 21.5), and then no module or folder of the crate has this name [`name-twice`]. Declarations and
record fields are private unless `pub` [`access-private`]; a record with a private field is built and taken apart only
in its module. Of a dependency a program reaches what its first module, the one that `library` names, declares or
re-exports, so `pub` in its other modules is for the dependency itself, and so are the dependencies that it has
[`access-private`]. `pub(folder)` shows a declaration to the modules of its own folder and those below it, to the module
that has the name of the folder, and to nobody else [`access-private`]; at the source root that is the whole crate. The
first module of the library is the table of [std/README.md](../std/README.md); the calls of a system under it belong to
no program. Another module is checked against the `pub` declarations, their clauses and the layouts, statics and lock
order they mention, so a change of a body never rechecks its users.

**Crates.** A crate is a source tree with a file `crate.gab` (section 21.5), and it is what is built, shared and given a
name by others: a library, programs, or both. Its modules stand in folders. A module that grew too large is split
without a change to its users: `net/records.gab` stays, its parts go into the folder `net/records/`, show each other and
`net.records` what they share by `pub(folder)`, and `net.records` shows again what is for all:

```gabbro
// visits.gab
/// What the rest of the crate sees.
pub use visits.table.seen;

use visits.table;

pub fn note(visitors: u32) uses of table costs 400 { table.add(visitors.min(1000)); }
```

```gabbro
// visits/table.gab
/// The part of `visits` that holds the numbers.
static total: atomic[u64] = atomic.new(0);

pub(folder) fn add(n: u32) uses write total costs 200 { total.add(n as u64, .relaxed); }

pub fn seen() -> u64 uses read total costs 200 { return total.load(.relaxed); }
```

What has users of its own becomes a crate of its own. Several crates may stand in one repository, each in its folder,
and name each other as dependencies; like modules they form no cycle [`declaration-cycle`].

**Names.** A name is looked up in this order: locals and parameters, generic parameters, declarations of the module,
names brought by `use`, names of the language; one that none has is refused [`name-unknown`]. A local is known from its
declaration to the end of its block. A name of the language may be hidden by any other, so a new operation of the
language changes no program that exists; no other name that is known at a place may be declared there again
[`name-twice`]. A `use` of a declaration brings the name of its module too: after `use std.sockets.Address;` both
`Address` and `sockets.HERE` are known, and where two modules so have one name, that name needs a `use` of its own
[`name-ambiguous`]. The name of a module counts only before a `.`, and there too a local of the same name comes first:
beside `thread: own[execution]` is `thread.number` the number of this thread. The order of declarations in a module has
no meaning.

**Language and library.** The operations of the language are always in reach, without `use`: some by a bare name, such
as `size_of` (section 14.1), most behind the name of their field, `simd.chunks(xs)`, `time.now()`, `cpu.quiet`. Section
23.1 lists all of them. Which of them a program can call is a question of the abilities of its target, never of an
import. `use gabbro.thread as threads;` gives a field another name, `use gabbro.memory.arena;` brings one of its names
alone; no dependency is called `gabbro` or `std`.

An operation is part of the language if the compiler or the checker has to know it: it gives or takes a right, has a
rule of its own, or is the way to an instruction. A few more are here because the compiler makes them faster than any
Gabbro text can be, the same on every hardware and system; each has a Gabbro function as its meaning. All else is
library: the modules `std...`, brought by `use` like those of a program. They are ordinary Gabbro text and use nothing
that a program cannot use. The library is the folder [std](../std/README.md) beside the compiler, `std/list.gab` the
module `std.list`; it comes with the compiler, in its version, so a source tree neither holds nor names it, and one with
a folder `std` or `gabbro` of its own is refused [`name-twice`].

Upper and lower case tell a reader what a name is, the compiler gives them no meaning. Constants are written
`LIKE_THIS`. Functions, values and modules are small, and so are the types that belong to the forms of the language: the
numbers, the opaque types of section 3.4, and what these and the forms are told in one word, `right`, `order`,
`lock_use`. Every other type begins with a capital letter: `boot.Handoff`, `FileError`, but `own`, `lent`, `cpu.quiet`.

**Nothing needs itself.** Modules form no cycle, and the value of a constant and the meaning of a type name do not lead
back to themselves. A type is no part of itself either, since it would have no size: `record Node { next:
optional[Node]; }` is refused, and what only refers to a `Node` ends the chain, an owner, a handle, an item or a
`published`: `next: optional[own[Node]];`. What a function type says in `uses` ends it too, so it may name the lock of
the table that holds such functions. All of these are [`declaration-cycle`], and the report prints the way round.

**Configurations.** `when c { ... } else { ... }` selects declarations or statements at compile time, by facts of
`target` and flags; a condition on a run-time value is refused [`not-constant`]:

```gabbro
const TRACE: bool = target.flag("trace", default: false);

when TRACE { const TRACE_SLOTS: usize = 4096; } else { const TRACE_SLOTS: usize = 1; }
```

**Constant values.** The compiler knows literals, constants, generic arguments, facts of `target`, and what operators
and functions without an effect make of these. It needs such a value for the length in `[N]T`, the bounds of a range in
a type, the places of a layout, the arguments of a generic name, an attribute or a declaration, the value of a `const`
or `static`, and a `when`. A run-time value there is refused [`not-constant`]: a slice carries its length, a `requires`
relates two parameters.

A constant may borrow, for what it borrows is constant too and lives as long as the program: a text, a list `&[2, 3,
5]`, a table of texts `const NAMES: [3]&[]u8 = ["red", "green", "blue"];`. A function that returns a part of it names
its module as the source, `-> &[]u8 from colors`. A `static` is no such value, and it holds no borrow [`borrow-stored`].

Every configuration that the flags allow is accepted or refused, also the ones that are never built; the refusal names
the flag values. Each branch is checked once under its condition, and its names are visible where the condition holds. A
name that both branches declare may be used outside of them. It means there what the branch that is built declares, so
that code is checked with each of the two, and with every pair where it uses names of two such `when`.

**Capabilities.** `needs c;` states that a module needs the ability, instruction or promise `c` of section 24; `fn
f(...) needs c` states it for one function. On a target without `c` the module, or the call of `f`, is refused
[`capability-missing`] unless it stands under `when target.has(c)`, a fact of the image, or `if cpu.has(c)`, a fact of
the processors: it is true only where all have `c` on which the context may run. A form that rests on a capability needs
it without a word, and a function what its body needs: `needs` is written where no body says it, or to hold a body to
it, which then needs nothing else [`contract-missing`]. The refusal names the calls that lead to the form. To test once
instead of at every call, a program stores a function value (section 7.5). A promise about the hardware
(`.device_coherent`, `.persist_atomic`) becomes the row of the catalogue it names; a program can rely on no other
hardware fact. What depends on a board stands in a platform description (section 21.1).

```gabbro
// gabbro/target.gab
pub const address_bits: u32 in 64 ..= 64;  // The widths of the table of architectures
pub const half: usize = 1 << (address_bits - 1);  // Above every length
pub const cache_line: usize;
pub const ray_bits: u32;  // How near the units for rays come (19.9)
pub const vector_bytes: usize;
pub fn has(c: capability) -> bool;
pub fn flag(name: &[]u8, default: bool) -> bool;
```

```gabbro
// gabbro/core.gab, continued
pub const KiB: usize = 1 << 10;
pub const MiB: usize = 1 << 20;
pub const GiB: usize = 1 << 30;
pub const TiB: usize = 1 << 40;
```

## 6. Types and values

### 6.1 The types

| Type | Meaning |
|---|---|
| `bool`, `unit`, `never` | truth value; the type with one value; the type of a call that does not return |
| `u1` ... `u128`, `i2` ... `i128`, `usize`, `isize` | integers of that many bits (an `i1` would hold only 0 and -1 and is no type); `usize` has the width of an address of the target, `target.address_bits`, whose range is all that the checker knows: 64 for every architecture there is, so `u64` and `usize` convert both ways without a refusal |
| `u32 in 0 ..< N` | an integer with a range; the range is part of a type that is written, and what is known of a value goes with the value, so `let mut p = q.head;` is a plain number that may leave the range of `head` (section 22.6) |
| `f16`, `bf16`, `f32`, `f64` | IEEE 754 binary floating point |
| `f8`, `f8_wide` | floats of 8 bits, both with `-0.0`: 4 exponent and 3 fraction bits, up to 448, one NaN of each sign and no infinity; 5 and 2, with infinities and NaNs as in IEEE 754; elements of matrices. They implement `number`, not `floating`: elsewhere they are stored, compared and converted |
| `matrix.f6`, `matrix.f6_wide`, `matrix.f4` | floats of 6 and 4 bits with `-0.0`, without infinities and NaNs: 2 exponent and 3 fraction bits, up to 7.5; 3 and 2, up to 28; 2 and 1, up to 6. The first two take a byte each. They implement `number` like `f8`; `float.round_to` gives the largest, with the sign, for what lies beyond it and for a NaN |
| `flushed[f32]`, of the other floats too | the same numbers with operators that may count a subnormal one as zero (section 6.3) |
| `vec[T, N]`, `mask[N]` | a vector of `N` lanes; one truth value per lane |
| `[N]T`, `[]T` | an array of `N` elements; a slice, always behind a borrow or an owner |
| `view[T, R]` | elements in `R` dimensions with run-time extents, behind a borrow or an owner (section 6.7) |
| record, union, layout; `be[T]` and other ways to store a field | section 6.4 to 6.6 |
| `&T`, `&mut T`, `&out T` | borrow to read, to read and write exclusively, to write memory without contents |
| `own[T]` | the owner of a heap object; `own[[]T]` of a heap array |
| `dyn I`; a name declared by `type N = fn ...` | a value of unknown type that implements `I`, always behind a borrow or an owner; a function value with a contract |

Types with a rule of their own are in section 3.4; the type of each expression and the nine coercions in section 22.6.
There is no null, no pointer arithmetic and no conversion between a number and a borrow.

### 6.2 Integers

The operator says what happens when a result does not fit; nothing is tested unseen. The costs are those of numbers up
to 64 bits; wider ones take a few operations for each, and a routine for `/` and `%` (section 26.2).

| Written | Meaning | Cost |
|---|---|---|
| `a + b`, `-`, `*`, `<<`, `-a` | the exact result; the checker decides that it fits, else [`overflow-possible`] | one operation |
| `a +% b`, `-%`, `*%`, `<<%` | the number of the type that equals the result modulo two to the width | one operation |
| `a +\| b`, `-\|`, `*\|` | the nearest value that fits | the target's saturating form or a selection |
| `a +? b`, `-?`, `*?` | the exact result, or the `else` channel of type `Overflow` | an overflow test |
| `a / b`, `a % b` | rounds toward zero, so the rest has the sign of `a`, in clauses too; the checker decides `b != 0`, and no `MIN / -1` [`division-by-zero`] | one operation; a routine on vectors and accelerators (section 26.2) |
| `a >> b` | shift; copies the sign of a signed value | one operation |
| `a & b`, `\|`, `^`, `~a` | bit by bit; `&`, `\|` and `^` also of two `bool`, both computed, where `&&` and `\|\|` skip the second | one operation |

The count of every shift, `<<` and `<<%` too, is decided to lie below the width [`overflow-possible`], since processors
do not agree on what a larger one does. Both operands of an operator have the same base type [`type-mismatch`]. A
comparison in a condition narrows the ranges in the branch: after `if i < xs.len {`, `xs[i]` is accepted. An index that
nothing proves is refused [`index-unproven`]; write a condition or `xs.get(i)`.

**Which of them.** `+` where a fact bounds the result, `+?` where the numbers come from outside, `+%` where the number
is one of a circle. `+|` fits where the nearest value is still a right one: a volume, a color, a tally that is only
shown. A place in a file or how many are still under way is none of these: held at the end of its type it is wrong, and
no clause notices.

**Literals.** An expression of whole-number literals with `+ - * / % << >>` is computed at compile time as if numbers
had no width, and only its result has to fit: `300 - 100` is a `u8`. Every other operator, each one on floats and each
one with a named constant is the operation of the expected type: `~0` has all its bits, and `0.1 + 0.2` adds two rounded
numbers, as it does with variables. A whole number where a float is expected is exact in it, `16_777_217` is no `f32`; a
fraction is rounded to nearest, and one that this makes infinite is refused, both with [`overflow-possible`].

Conversions: `x as T` keeps the value and is decided like `+` [`overflow-possible`], from an integer to a float too: a
`u16` or a `u32 in 0 ..= 1 << 24` is exact in `f32`. From a float it leads only to a float that holds every value of the
first [`type-mismatch`]. Of a union whose cases have no parts it gives the code of the case, or its place among them,
from 0; so `NEXT[state as usize]` with `NEXT: [4]State` is decided from the four cases. What rounds says how:
`float.round_to::[f32](x, .nearest)` from an integer or a wider float, and `float.round_to_int` to a whole number.
`convert::[T](x)` returns `T` or takes the `else` channel. `wrap::[T](x)` keeps the low bits, `saturate::[T](x)` gives
the nearest value (zero for a NaN), `bits_as::[T](x)` the same bit pattern in a type of the same width, lane 0 of a
`vec` in the lowest bits.

```gabbro
pub fn mix(x: u32, y: u32) -> u32 {
    let mut h = (x ^ (y >> 15)) *% 0x9E37_79B1;
    h &= ~(1 <<% 31);
    return bits.rotate_left(h, 7);
}

pub fn blend(level: u8, gain: u8, floor: u8) -> u8 else Overflow {
    let mut out_level = (level *? gain)? +| 16 -| floor;
    out_level %= 200;
    return (out_level +? 3)?;
}
```

Bit operations are functions of `bits`: counts, rotations, fields, wide products, carries. All of them, and every
operator, accept a `vec` and then work lane by lane. For `T: floating` each instance rounds a literal.

### 6.3 Floating point, vectors, selection

Operators on floats round to nearest, ties to even. No mode changes results: no reassociation, no flush of small values,
no contraction. `fma` rounds once. Directed rounding is an operation, `float.add(a, b, .up)`, also `sub`, `mul`, `div`,
`sqrt` and `fma`. A sum in a loop has the order of its passes, or the one that `on lanes(8)` states (section 9.4).

A computed NaN is a quiet NaN whose sign and payload the hardware chooses; under `declare rules: policy(deterministic:
true);` they are 0 where a clause, `same_bits` or a store to a layout reads the bits, and the hardware's NaN elsewhere:
the test that fixes the payload is paid only where the bits are seen. Copies, `-x` and `select`
keep the bits they find. A comparison with a NaN is false, `!=` is true, and `-0.0 == 0.0`; `same_bits(a, b)` compares
the patterns. `a.min(b)` and `a.max(b)` give the other operand when one is a NaN and take `-0.0` as less than `0.0`.
Clauses compare floats exactly as the program does. Integer ranges do not apply to floats, and of the operators they
have `+`, `-`, `*`, `/` and the comparisons [`type-mismatch`]; the rest of a division is `math.remainder`.

**Small numbers.** `flushed[f32]` is an `f32` whose operators may count a subnormal argument or result as zero of its
sign, and whose `/` and `sqrt` are four bits less exact, `relative: precision::[T]() - 4`. It has all operators and
functions of a float, and `as` converts both ways without a cost. A product that only goes into a sum need not be a
value of the type, so `a * b + c` may be one instruction with one rounding. On accelerators its operators are always
instructions; `/` and `sqrt` of `f32` are code of many steps there, and all its operators on a family without
`.float32_subnormals` (section 26.2). The same exists for `f16`, `bf16` and `f64`.

**Exact and approximate operations.** Operators, `fma`, `sqrt` and the functions of `math` have one exact result on
every target: the correctly rounded one. Everything else, and every operator of `flushed[T]`, is *approximate*: it
returns some value within a stated error, which may differ between targets and between two runs. The accuracy is part of
the call: `approx.exp::[20](x)` takes the fastest instructions with 20 bits. The bound is the `@error` of the signature:

| `@error` | How far the result is from `y`, the exact one |
|---|---|
| `relative: n`, `absolute: n`, `larger: n` | at most `2^-n * abs(y)`; `2^-n`; the larger of both |
| `products: n` | at most `(1 + 2^-p)^(K + n) - 1` times the sum of the absolute values of `K` products, `p` the bits that the type holds, after each operand below the smallest normal number of its type became zero, plus `K + n` times the smallest normal number of the result; if that sum is above the largest number, any value |
| `inputs: n` | it is the exact result for other arguments: each coordinate, counted in texels or pixels, each level and each weight is at most `2^-n` away; for rays section 19.9 |
| `domain: d` | the bound holds for arguments from `-d` to `d`; outside, any finite value the function can take |

A `y` above the largest finite number gives that number or infinity, one below the smallest normal number anything from
zero to that number, of its sign; a NaN gives a NaN, infinities the exact result. The correctly rounded result lies
within every bound, so there is always one. A clause knows only its type.

**Speed before sameness.** `deterministic` binds what the program writes exact — an exact operator, `multiply_add`, an
order it states (`lanes(N)`, `subgroup: N`) — and nothing else. An approximate operation, whose `@error` bound the
program took by writing it, keeps its bound also under `deterministic` and takes the fastest result within it on the
target that runs it: the dot product of a tensor unit instead of lane after lane, the subgroup the target has instead
of a named one, the hardware's NaN where no clause reads its bits. Where no bound stands — the third kind of section
19.7, `@outside` — `deterministic` refuses [`approximate-result`]. Where a program wants one result everywhere, it
writes the exact form or states the order; the policy alone does not buy sameness at the price of the slow row.

**Vectors.** Most vectors are written as a loop, whose body speaks of one element (section 9.4). The types of this
section are for what depends on the place in a vector: shuffles, tables, packing. `vec[T, N]` holds `N` numbers. It is
written like an array, `[a, b, c, d]` or `[0; 16]`, its lanes are read and assigned as `v[i]`, and `as` converts between
it and an array. It has the operators of `T` lane by lane, with the same overflow rules for all lanes, and implements
`number`, `integer` or `floating` when `T` does, so every function over these interfaces takes vectors: `math.sqrt(v)`,
`v as vec[u32, 8]`, `float.round_to::[f16](v, .nearest)`.

Only single numbers have an order: `v < w` is refused [`type-mismatch`], since it may hold in some lanes and not in
others, and `simd.less(v, w)` gives the mask. So `T: integer` is one integer, and a function that takes vectors as well
says `T: wide[integer]`.

Where a vector is expected, a number of its lane type stands for that number in every lane: `v * 2.0`. `secret[vec[u32,
4]]` is a labelled vector; there is no vector of labelled lanes. `vec` of `i4`, `u4` or `matrix.f4` packs two lanes
into a byte, the first into the lower half; memory has such numbers nowhere else. A `vec` of constant length that fills
whole bytes is `wire`.

A fixed `N` that the target has no registers for is compiled into several, visible in `target.vector_bytes`. `vec[T,
.native]` has the length of the registers of the processor that runs the program, `v.len`, which may be known only at
its start and is at most 256 bytes. It has twice as many lanes of `u8` as of `u16`, so `simd.widen_low`, `pack` and
`dot` lead from one to the other at any length; as a local value it is no part of a record, array or layout
[`not-constant`]. Results that depend on `v.len`, such as the sum of the lanes of a float vector, keep that dependence
also under `deterministic`: the program wrote `.native`; a fixed `N` gives one sum everywhere. `simd.chunks(xs)` walks
a slice in vectors
of that length, `simd.chunks_of::[16](xs)` in vectors of 16. The last chunk may be shorter: `part.load()` is for full
ones, `part.len == N` decided [`requires-unproven`], `part.load_or(v)` puts `v` into the lanes without an element,
`part.present()` is the mask of the others, and `store` leaves those lanes out.

```gabbro
const FIRST: [16]usize = [0, 16, 1, 17, 2, 18, 3, 19, 4, 20, 5, 21, 6, 22, 7, 23];
const SECOND: [16]usize = [8, 24, 9, 25, 10, 26, 11, 27, 12, 28, 13, 29, 14, 30, 15, 31];

/// Each byte as two digits: a lookup in every lane, then the lanes of both halves in turn.
pub fn to_hexadecimal(bytes: vec[u8, 16], text: &mut [32]u8) costs 4000 {
    let digits = simd.load::[16]("0123456789abcdef");
    let high = simd.table_lookup(digits, bytes >> 4);
    let low = simd.table_lookup(digits, bytes & 15);
    simd.store(&mut text[0 ..< 16], simd.shuffle::[FIRST](high, low));
    simd.store(&mut text[16 ..< 32], simd.shuffle::[SECOND](high, low));
}
```

`select(c, a, b)` evaluates `a` and `b` and picks one, and the compiler makes no branch of it: it is the choice for a
`c` that the processor cannot foresee, as an `if` is for one that it can. Any other choice of a value is an `if` with
`else` or a `match` behind `=` or `return`: `let size: u32 = if wide { 8 } else { 4 }`, `return match way { .up => x +
1; .down => x - 1; }`. Without a type behind `let` the first arm gives it. An arm is one value; what needs statements is
written with them. A `let` without a value is assigned once on every path before it is read [`read-before-write`].

### 6.4 Records

```gabbro
@align(64)
pub record Range {
    pub start: u64;
    pub count: u64 in 0 ..= 1 << 20;
    invariant start <= 1 << 48;
}

fn Range.end(self: &Range) -> u64 { return self.start + self.count; }

fn sample() -> u64 {
    let r = Range(start: 4096, count: 16);
    return r.end();
}
```

A record is built by naming every field, `Point(x: 1, y: 2)`. A name alone stands for the field of that name: after `let
x = 1;` the same is `Point(x, y: 2)`. A field may have a constant, `port: u16 = 80;`, which it takes where the call
leaves it out; any other field left out is refused [`argument-mismatch`]. The compiler may reorder fields and choose
padding; exact placement is a `layout`. `fn R.f(self: ...)` declares a method; it must stand in the module of `R`
[`foreign-method`]. `x.f(a)` calls it and borrows `x` as `self` asks. A method and a field of one record have different
names [`name-twice`].

**Which function `x.f(a)` calls** does not depend on the arguments. The types of `x` are looked through from the outside
inward: its own, then what it reaches as a borrow, an owner, a loan or a guard. The first with an `f` decides. A
function for exactly this type stands before one for all of its shape, so on an `own[space]` `space.free(self:
own[space])` before `own.free`; what every place has, such as `replace`, comes last. An `f` is a method of the type or a
function of an interface that it implements, for a type parameter one that its bounds name. If two are left, the call is
refused [`name-ambiguous`], and the program names the interface or the type: `Weighed.weight(&stone)`. A function of an
interface counts where the file names the module of the interface or something of it in a `use`, in that module itself,
and where the module of the type implements it [`name-unknown`]. So no module elsewhere in the program changes what a
call means.

An `invariant` may be broken only while one function works on the value. It holds again [`invariant-broken`]

- where the value is given whole to a call, by itself or inside something else, and before a call that reaches it
  through its `uses`;
- where a record, union or array is built with it, and where it is assigned whole into a place;
- where a borrow of the whole value or a `with` over it ends;
- at the end of each pass of a loop that takes it whole at its head, at `break` and `continue` there, and before the
  first pass;
- at every `return`, `fail` and `?`.

A call that is given only a part of the value, or nothing, does not ask for it: `larger.place(item)` stands between two
changes of `self`. `at.replace(v)` asks for `v`; `at.take()`, `at.is_some()` and the `free` of an owner ask for nothing.

**Kinds of values.** Every type has one of four kinds. A record, union or array has the strictest kind among its parts;
an opaque one states its own, as those of section 3.4 do.

| Kind | Copied | Ends | Examples |
|---|---|---|---|
| plain | yes, by use | by itself | numbers, `bool`, function values, handles, deadlines, instants, addresses of loans |
| unique | no | with its place, once nothing linear is in it | `atomic`, `locked`, `pool`, `cpu.quiet` |
| linear | no | when an operation consumes it, exactly once on every path [`value-leaked`], [`used-after-move`] | `own`, `lent`, `started`, `pending`, `key` |
| borrow | a `&` yes, a `&mut` no | after its last use, at the latest with its block; it stands in nothing that outlives it (section 7.3) | `&T`, `&mut T`, parts of a slice, a record or list of them |

**Rights of a program.** A record that gives a right although its parts are plain says so: `@opaque(.linear)`, or
`@opaque(.unique)` for one that has no copy and need not be given back. Only its module makes one [`access-private`],
and a linear one ends only where a function of this module, marked `@ends`, takes it by value; at each exit of that
function its linear parts have gone too [`value-leaked`]. So the number of a channel, a port or a file of the system is
given back once, used by nobody afterwards and never invented, and at run time it is still the number. What a call gives
gets a name before it is borrowed or a part of it is read: in `names()?.len` nothing could end the list
[`value-leaked`].

**The words that end a right** say what happens to it, in the language as in a program. `free` ends what only the
program knows of: memory, a key, a line of interrupts. `close` ends what another party learns of: a connection, a queue,
a device. `take_back` ends a loan and returns what was lent; `wait` returns the result of what is under way, and
`abandon` and `detach` give it up. `finish` takes the last step of what was built or sent in parts, and `into_...` makes
one right of another. `stop` takes effect whatever the other side does; `ask_to_stop` may find no answer.

**The words that make a value** say whether it can fail. `new` puts one together from its parts, takes no memory and
cannot fail, so it may be the first value of a static. `create(room)` gives an empty one with memory of its own, `of(x)`
one that holds or shows what `x` holds, `open` the right to something outside; two ends which belong together come as
the two parts of one result. In a call the value that changes comes first as `self`; a function without one takes what
it reads before what it writes, `shared.copy_in(&theirs, &mut mine)`. `text.write` and `text.append` name the line
first, as a method would. `len` is how many elements a value has. `get` looks at one and leaves it, `take`, `pop` and
`remove` move it out; `push` puts one at an end, `put` at a key, `add` where there is room, and tells the place.

```gabbro
static free_channels: locked[u8] = locked.new(0xFF);

/// One channel of the controller, for whoever has it alone.
@opaque(.linear) pub record Channel { number: u8 in 0 ..< 8; }

pub fn Channel.take() -> Channel else Busy uses lock free_channels, wait {
    with free = free_channels.lock() {
        if *free == 0 { fail Busy(); }
        let number = bits.trailing_zeros(*free);
        *free &= ~(1 << number);
        return Channel(number);
    }
}

@ends pub fn Channel.free(self: Channel) uses lock free_channels, wait {
    with free = free_channels.lock() { *free |= 1 << self.number; }
}
```

Before a call that never returns, and before an endless loop without `break`, a linear value need not be consumed: it
stays in use there. A call with `finish` in its `uses` is the exception, since nobody would have the value any more:
before it everything linear is consumed, also what an open `defer` would end [`value-leaked`]. What gives a right or
proves something is never plain: a loan, a key, the rank of a lane among others (section 19.8). So no copy of it exists,
nothing makes one from bytes, and none comes back from outside as itself. What a plain value tells of a right, as an
address, a handle or an index does, whoever takes it tests, or a loan confines him (section 10.5). The interface `plain`
is implemented by exactly the plain types, `readable` by those of them that hold no label, function value or `deadline`:
two functions with one body may be one, so nothing asks whether they are the same. `==` of arrays, records and unions
compares part by part.

A plain value is copied by use. The last use of a local is a move and copies nothing. Reading a value above 64 bytes out
of a place that stays in use is written `x.copy()` [`large-copy`]. The interface `copied` is implemented by every type
whose values have a copy and end by themselves: the plain ones, a `&`, and what consists of them. A generic body copies
them only by `copy()`, so the question is decided once and not per instance. Such a body moves values and learns nothing
of them; one that compares them by `==` or looks at their bits needs `T: readable` (section 13.1).

A body over `T: number` has `==`, `min`, `max`, the literals 0 and 1, storing and the order `<`; arithmetic needs `T:
integer` or `T: floating`. A place of any type is exchanged with `place.replace(new)`, which returns the old value, and
a place of type `optional[T]` with `place.take()`, which leaves `none`. So a linear value can leave a record or an array
that stays.

**Types that name a place.** `slot[nodes]` names a pool, `lent[Ring, nic, .shared]` and `region[L, nic]` a device. The
name is that of a static or a declared entity, an immutable local, a parameter or an earlier field of the same record,
and fields behind it; a guard stands for what it guards, so `n.insert(x)` behind `with n = nodes.lock()` gives a
`slot[nodes]`. What is named stays: a pool, a device, a region, and a record or an array that holds one, is not
assigned, not exchanged by `replace`, and no type parameter behind `&mut` stands for it [`place-named`]. It moves only
by its name, out of a local or a field of one, and together with all that names it, into a record whose fields say the
same. What an `optional` or another union holds has a name only inside its `match`, so an `optional[Card]` is emptied by
`take` like any other. Therefore a slot needs no test, and a loan never outlives the device that holds it.

### 6.5 Unions and `match`

```gabbro
union Request {
    read(block: u64, count: u32);
    write(block: u64, count: u32);
    flush;
}

fn blocks(r: &Request) -> u64 {
    return match r {
        .read(count, _) | .write(count, _) => *count as u64;
        .flush => 0;
    }
}
```

A union value is one case with its fields. The compiler chooses how the case is stored and uses unused values of a field
where possible; a format prescribed from outside is a layout with a number in it (section 6.6). The fields of a case
have names, as `block` here; a single one that the name of the case explains needs none: `some(T)` is declared,
`.some(x)` built and `.some(x)` matched. A pattern `.name(a, b)` binds the fields `a` and `b`, and `.name(a: x)` the
field `a` to the name `x`. `_` as the last part stands for every field that is not named: a pattern that leaves one out
without it is refused [`match-inexact`], so a field that is added later is seen in every `match`. A name that is no
field is refused [`name-unknown`]; a field behind `_` holds nothing linear [`value-leaked`]. A `match` on a value binds
the fields as values, one on a borrow, as `r` here, binds borrows of the fields, `&mut` ones behind a `&mut`: `*count`
is the number. `match` covers every case [`match-inexact`]; `_` matches the rest. Integers match literals and ranges, a
`bool` matches `true` and `false`. A `&[]u8` matches texts, `match verb { "get" => ...; _ => ...; }`, one after another,
each at the cost of `slice.same`; labelled bytes do not [`secret-timing`].

**Deeper, and side by side.** A part may be a pattern itself, `.some(.read(block, count: 0))`, and `match a, b` compares
several values, with one pattern for each. The first arm that fits is taken, and one that nothing reaches is refused
[`match-inexact`]. A name in a part is always a new one, never a constant that it is compared with: the name of a
constant there is refused like every name that is known already [`name-twice`]. A value is moved into the parts only
when the whole pattern fits.

```gabbro
union State { waiting; running(u32); ended; }
union Event { start(processor: u32); stop; }

fn after(s: State, e: Event) -> State {
    return match s, e {
        .waiting, .start(processor) => .running(processor);
        .running(_), .stop => .ended;
        _, _ => s;
    }
}
```

An arm is a block, or one call, one assignment or one statement that leaves: `return`, `fail`, `break`, `continue`.
Where the arms give a value, one of them may leave instead:

```gabbro
union Unit { bytes; kilobytes; }

record NoUnit;

fn unit(text: &[]u8) -> Unit else NoUnit {
    let found: Unit = match text {
        "B" => .bytes;
        "KiB" => .kilobytes;
        _ => fail NoUnit();
    }
    return found;
}
```

Where one case counts, it stands alone. `let .some(x) = e else { ... }` binds what the case holds for the rest of the
block; the `else` runs for every other case and does not reach its end [`handler-falls-through`]. Where the checker
decides that no other case is there, the `else` is left out, `let .some(x) = self.places[i].take();`; if one can be,
that is refused with its values [`assert-unproven`]. `if let .some(x) = e { ... } else { ... }` binds it for the first
block, and the `else` may be missing. Conditions on what it holds follow, `if let .some(old) = least && old.rank <= rank
{ ... }`; then the `else` runs where the case or one of them is missing. If `e` can also fail, it has its `?`. Both are
the `match` with that case and `_`. An arm of a `match` has no condition: so its patterns alone show that every case has
its arm, and what an arm asks stands in its body. A field of a case is reached in these three ways only.

```gabbro
fn first_even(xs: &[]optional[u32]) -> optional[u32] {
    for x in xs {
        let .some(n) = x else continue;
        if *n % 2 == 0 { return .some(*n); }
    }
    return .none;
}
```

`.name` is short for `T.name` where the expected type `T` is known: arguments, assignments with a declared type,
patterns, returns. Elsewhere the type is written: `Request.flush`. `optional[T]` is the union `some(T)`, `none`. It has
the size of `T` where `T` has an unused value, which holds for owners, slots and ranged integers. `x.is_some()` and
`x.is_none()` test, `x.or(v)` gives the value or `v`. It is for what is kept, handed on or exchanged. A function that
looks for something and may not find it fails, `list.pop() else break;`, `map.remove(&key)?`, so a call says at once
what then happens.

### 6.6 Layouts

A layout fixes every byte. It serves for data on a wire, for durable contents, for structures shared with hardware and
for device registers. Everything that crosses the boundary of the program is a layout (section 12.2).

```gabbro
@size(20)
layout Ipv4Header {
    version_and_length: u8 at 0 {
        length_words: u4 at 0;
        version: u4 at 4;
    }
    total_length: be[u16] at 2;
    fragment: be[u16] at 6;
    time_to_live: u8 at 8;
    next_protocol: u8 at 9;
    source: be[u32] at 12;
    destination: be[u32] at 16;
    invariant version_and_length.version == 4;
}
```

`at n` is the byte offset; inside the braces of an integer field it is the bit offset, counted from the least
significant bit, and the width comes from the type. Fields do not overlap, except the parts of one integer, and lie
inside `@size` [`field-misplaced`]. Bytes without a field are gaps: they cannot be read, and are written as zero. Memory
holds numbers in little byte order on every target, those of a layout as all others; so the bytes that a program sees of
a number never depend on the processor. `size_of::[L]()` is the size.

**A value in other bits.** A type that implements `stored[V]` holds a `V` in bits of its own. A field of this type, in a
layout or a record, is read and written as a `V`; the conversion belongs to the access, and that `load` gives back what
`store` took is decided once. The language brings `be[T]` for the big byte order, `inverted[bool]` for the opposite
sense, `less_one[T]` for a value stored minus one and `units[N, T]` for a multiple of `N` stored divided by it. A
program writes its own in the same way:

```gabbro
/// Tenths of a degree, from 40 degrees below zero.
record Tenths { raw: i32; }

implement stored[i32] for Tenths {
    fn load(self: &Self) -> i32 { return self.raw -% 400; }
    fn store(value: i32) -> Self {
        return Tenths(raw: value +% 400);
    }
}

@size(12)
layout Report { place: be[u32] at 0; outside: Tenths at 4; inside: Tenths at 8; }

fn warmer_inside(r: &Report) -> bool { return r.inside > r.outside; }
```

**Fields with names in place of numbers.** A union whose cases have codes is a field of the width of the codes, in a
register as in a message:

```gabbro
union Length: u2 { five = 0; six = 1; seven = 2; eight = 3; }
union Speed: u3 { one = 0; two = 1; four = 2; other(u3); }

layout Line {
    control: register[u32, .write] at 0x00 { length: Length at 5; }
    state: register[u32, .read] at 0x04 { speed: Speed at 0; }
}

fn open(line: &device[Line]) -> u32 {
    line.control.write(length: .eight);
    return match line.state.speed.read() {
        .one => 1;
        .two => 2;
        .four => 4;
        .other(n) => 8 + n as u32;
    }
}
```

The codes are different constants of the type behind the `:`. One case may have a field of that type and no code: it
stands for all codes that no other case has, and to build it with one of those is refused [`requires-unproven`]. A union
in which every code has a case is read without a test; one with gaps is a field as `bool` or a range is, tested by
`decode`, and no field of a register that is read [`type-mismatch`]. But for the `optional` of an address a union
without codes is no field of a layout, and in one with codes no other case is without [`case-code`]. Outside a layout it
is a union like every other; in one it is a number of its type.

A layout may have generic parameters and use them in places and types; that nothing overlaps is decided once for all
arguments of their types, as for the registers of `layout Bank[W: register_word, STEP: usize in 1 ..= 64]` at multiples
of `STEP * size_of::[W]()`. A `register_word` has at least 8 bits.

**Alignment.** A layout may begin at any byte. So on a target without `.unaligned_access` each field of more than one
byte is read and written bytewise. `@align(8)` before a layout says that it always begins at a multiple of 8; then its
fields that lie at a multiple of their size are accessed at once on every target. A layout with a `register` or an
`atomic` in it is aligned to the largest of its fields without being told.

Bytes become a typed value in one way: `decode::[L](bytes) -> &L else Malformed` takes the first `size_of::[L]()` bytes
and fails if there are fewer. It tests the alignment if `L` has one, and the invariants of `L`, and returns a view of
the same bytes, without a copy. What stands behind them is the caller's: `bytes.len == size_of::[L]()` where nothing
may. `bytes_of(&x)` is the opposite direction. The pages of a program have the views `as_layout` and `as_slice` without
a test, so only for types that implement `any_bits`, of which every bit pattern is a value (section 12.2)
[`outside-type`]; one with a range or an `invariant` comes from pages by `decode` too.

### 6.7 Arrays and slices

`[N]T` is a value of `N` elements; `[a, b, c]` and `[v; N]` build it. `xs.len` is its length. No object is larger than
half the address space, so a length and a `size_of` lie below `target.half` and the sum of two never overflows. `&xs[a
..< b]` borrows a part, `&xs[a ..]` the rest from `a` on. `xs.split(n) -> (left: ..., right: ...)` gives two disjoint
parts of a borrow to read, `xs.split_mut(n)` of a `&mut` slice, `xs.swap(i, j)` exchanges two elements, `xs.get(i) else
...` tests. `xs.copy_from(&ys)` copies, decided or refused when the lengths may differ [`length-mismatch`]; `xs.fill(v)`
fills; `xs.move_within(source: a, target: b, count: n)` copies overlapping parts. `[v; N]` puts one value into several
places, as `per_cpu.new(v)` and `per_context.new(v)` do: a `v` that is copied is evaluated once, `[x + 1; 4]`; any
other, `[locked.new(0); 4]`, is a constant expression that is evaluated in each place [`not-constant`], so no two places
ever share an owner or a lock. An index has any unsigned integer type.

A matrix or tensor of constant size is an array of arrays, `[M][N]f32`. With run-time extents it is a `view[T, R]` of
`R` dimensions. `memory.allocate_view::[f32]([rows, columns])` owns one, `view.of(&xs, [rows, columns]) else ...` sees a
slice as one. `v.extents[k]` is the extent of dimension `k`. An element is `v[i, j]`, a part `&v[a ..< b, c ..< d]` is a
view of the same rank, `v.row(i)` of a view of two dimensions a slice, `v.plane(i)` of one with three a view of two.
Every index is decided against its own extent, and two parts are disjoint when they are so in one dimension; so no index
is multiplied by hand. The elements of the last dimension lie side by side.

## 7. Functions and contracts

### 7.1 Header

The header has a fixed order: name, generic parameters, parameters, result, failure, `on`, then the clauses. A function
that gives nothing back has no `->`: `fn flush(self: &mut Log) else Full`. Its result is `unit`, which a type parameter
may stand for and which no header spells out [`value-unused`]. A private function that nothing calls is refused the same
way, like a constant that nothing names: the conditions its body leaves to its callers would be checked nowhere. A call,
a place as a value, or a name in a test, a platform or an attribute counts as a use; an entry, an implementation and a
literal stand on their own.

```gabbro
declare app: domain(memory: 1 * MiB);

fn counted(x: u32) -> u32 { return x + 1; }
fn never_called(x: u32) -> u32 { return x + 2; } // refused [value-unused]
fn start_here() on start { let _ = counted(1); }
```

```gabbro
pub fn find(xs: &[]u32, x: u32) -> usize else NotFound
    requires forall i, j in 0 ..< xs.len: i <= j ==> xs[i] <= xs[j]
    ensures result < xs.len && xs[result] == x
    ensures else forall i in 0 ..< xs.len: xs[i] != x
    costs 64 * 48
{
    let mut low: usize = 0;
    let mut high: usize = xs.len;
    while low < high
        invariant low <= high && high <= xs.len
        invariant forall i in 0 ..< low: xs[i] < x
        invariant forall i in high ..< xs.len: xs[i] > x
        decreases high - low
    {
        let middle = low + (high - low) / 2;
        if xs[middle] == x { return middle; }
        if xs[middle] < x { low = middle + 1; } else { high = middle; }
    }
    fail NotFound();
}

pub record NotFound;
```

| Clause | Meaning | Without it |
|---|---|---|
| `requires p` | the caller establishes `p` | inferred for a function that is not `pub` and does not call itself, by itself or through others; else `true` |
| `ensures p` | holds at a normal return; `result` is the result, `old(e)` the value at entry, `unchanged(e)` says that `e` still has it | inferred; on `pub`: `true` |
| `ensures else p` | holds at a failing return; `error` is the error value | the same |
| `uses ...` | everything the function may touch besides its parameters, and the atomics it uses through a `&` parameter | inferred; required on `pub` if not empty |
| `costs n` | at most `n` steps (section 15); `costs steps: n, stack: m, memory: k` also at most `m` bytes of stack and `k` bytes that it allocates. On `pub` it is a promise as `ensures` is: a library writes what it will keep, not what it takes today | inferred; on `pub`: no bound is known |
| `decreases e` | the measure of a recursion: a whole number, never below 0, that no call back makes larger and every way round makes smaller | inferred for a parameter that falls by a constant (section 7.5) |
| `on e` | the function is an entry: where and when it runs (section 11.1) | an ordinary function |
| `needs c` | capability | inferred from the body, on `pub` too (section 5) |

A missing clause on a `pub` function is refused only when the function needs it: a body that requires more than
`requires` says or touches more than `uses` says [`contract-missing`]. A clause that is written binds everywhere, on a
private function too: nothing is inferred beside it, the caller knows what it says, and a body that does more is refused
in the same way.

The items of `uses` are `read P`, `write P` (a static or a part of it), `lock L`, `shared L`, `send C`, `ask Q` for a
question or a host call, `ask p` for a party `p` (all of them to it), `device D`, `allocate`, `wait`, `wait
confirmation`, `wait event` (section 11.2; the first two are parts of the third), `dispatch x` (work of an accelerator
may hold the loan behind the borrow `x`; section 19.3), `start F` and `join F` (may start the entry `F`, may wait for
its end), `switch` (may give the processor to another thread), `finish` (may end the thread or fibre that runs), `quiet`
(turns interrupts off for a right of its own), `random`, `clock`, `machine` (what is neither memory nor a declared
device: timer, interrupt lines, other processors, the order in which others see accesses, traces, the name of a moment),
and `of X`: what `X` uses, a function given as a parameter, a type by the functions of its interfaces, or another module
by its private state, or a set of effects with a name. A lock that is reached through a parameter counts too, though the
parameter is there: `uses lock self.receiving`, or `uses lock l` for an `l: &locked[T]`. For a call the argument stands
in its place.

**A set of effects with a name.** Where several headers of a module name the same effects, the module says them once:

```gabbro
static asked: atomic[u32] = atomic.new(0);
static told: atomic[u32] = atomic.new(0);

type Marks = uses write asked, write told;

pub fn ask_all(count: u32) uses of Marks {
    asked.add(count, .release);
    asked.wake(count as usize);
}

pub fn tell(count: u32) uses of Marks {
    told.add(count, .release);
}
```

`of Marks` stands for its items, as if they were written there. A set may contain another one, but not itself
[`name-unknown`]. A `pub` set has its name in the other modules of the program or library too, so each layer says once
what its functions may cost, and the layer above builds on that:

```gabbro
// shelf/pages.gab
use std.files.FileError, std.files.Writer;

pub type Storage = uses allocate, wait event, ask host.system;

pub fn put(to: &mut Writer, bytes: &[]u8) else FileError uses of Storage {
    to.write(bytes)?;
    to.flush()?;
}
```

```gabbro
// shelf/table.gab
use shelf.pages, std.files.FileError, std.files.Writer;

static rows: atomic[u64] = atomic.new(0);

pub type Work = uses of pages.Storage, write rows;

pub fn insert(to: &mut Writer, row: &[]u8) else FileError uses of Work {
    pages.put(to, row)?;
    rows.add(1, .relaxed);
}
```

```gabbro
// shelf/front.gab
pub use shelf.table.insert as put_row, shelf.table.Work;
```

```gabbro
// shelf/keeper.gab
use shelf.front, std.files.FileError, std.files.Writer;

pub fn keep(to: &mut Writer, row: &[]u8) else FileError uses of front.Work {
    front.put_row(to, row)?;
}
```

A module above writes `uses of table.Work`. When the lowest layer begins to read the clock, `clock` is added to
`Storage` and no other header changes; a function that must not read it, such as a handler or one with a list of its
own, is refused where it stands. What a set names that is private stays private: above, `write rows` counts as `of
table`, as in the next paragraph. A header that names a set of another library is refused [`name-unknown`]: what that
library does stands there item by item, so nothing is added unseen (section 21.6).

**What is private stays so.** A static that is not `pub` has no name outside its module, and a field or a method that is
not `pub` has none either. A `pub` header says everything a caller needs in names that he can write, so its types, with
their bounds and lengths, and its `requires` name no record, union, layout, field, constant or function that is private
[`access-private`]: nobody can establish what he cannot read. The same holds for a `pub` function type and the functions
of a `pub` interface. A private name for another type, `type words = lent[...]`, is only short for it and may stand
there. An `ensures` may name what is private, to say something to the functions of its own module; what follows from it
for the `pub` names is known to every caller, and `gabbro describe M` leaves it out. That command prints what a user of
`M` reads: the first paragraph of its head comment, up to an empty `//`, and each `pub` declaration with its comment,
without a body. A function that reaches one by a call says `of M` with the module `M` that it calls; it stands for the
private statics of `M`, the locks and atomics in private fields of its records and every `of` in the `uses` of `M`. So
`Listener.accept` of `std.linux.sockets`, which waits through `std.linux.ready`, has `of ready`, and who calls it `of
sockets`. For the order of locks, races and handlers the checker counts what stands behind the name, and the report
prints it.

Another first word is refused [`name-unknown`]. A function without `wait` never blocks. An interface function with `uses
of Self` leaves its effects to the implementation: a caller has those of the type at hand in its own `uses`, a generic
one `of T`. A function parameter that no `uses of F` covers has none.

**Effects.** A call has an effect if its function has a `uses`, written or inferred, or a parameter through which others
notice it: a `&mut`, a `&out`, a linear value, or a `&` of what others may change while it is borrowed, which are the
types at the end of section 7.3, what contains one, and a right that waits for somebody, such as `pending`, `ticket`,
`started` or a `group` of lanes. Any other call depends on its arguments alone, and what a `&` reaches counts as an
argument. Only such calls are merged, moved, dropped or run at once (section 26.1).

**Calls.** Arguments are given in the order of the parameters; the first `n` without names, the rest with `name: value`.
Behind the first `name:` a name alone stands for the parameter of that name, as in a record: `pass(keys, sorted: other,
counts, shift)`. So `n: n` is written only where the parameter is not in its place and no name stands before it, `f(b:
b, a: 1)`; where `n` alone says the same it is refused [`argument-mismatch`]. `true` and `false` for a parameter of type
`bool` always carry its name, `r.change(line, active: false)`: alone they do not say what they decide. A missing,
surplus, repeated or wrongly named argument is refused [`argument-mismatch`]. So is a bare name before that which stands
in the place of one parameter and is the name of another, `f(b, a)` for `fn f(a: usize, b: usize)`, since it reads as if
it were in its place: `f(a: b, b: a)`. One that stands in its own place too is meant, `f(a, a)`. The same holds where a
`let` takes parts apart (section 9.1). The operands of an operator and the arguments of a call are evaluated from left
to right, and in an assignment the place first, then the value: `xs[f()] = g();` calls `f`, then `g`, then stores; a
place that a call gives, `t.first().n = g();`, is lent until then. The call begins when all its arguments are there, and
until then an owned one still belongs to the caller. So in `f(file, g()?)`, `Pair(file, n: g()?)` and `return file, n:
g()?;` a failure of `g` finds `file` as it was: a `defer else file.close();` before it ends the file, and without one
the line is refused [`value-leaked`]. A function with a result returns on every path, or the path ends in a call of type
`never` or in `assert false;` [`return-missing`]. A name that is assigned, borrowed with `&mut` or passed as a `&mut
self` receiver is declared `mut`, unless it is itself a `&mut` borrow [`assign-immutable`]. A parameter given by value
may be so too, `fn f(mut n: u32) { ... }`; it concerns the body alone and is refused where there is none
[`syntax-error`].

### 7.2 The clause language

A clause is an expression of type `bool` over parameters, locals, statics the function holds, `result`, `error` and
`old(...)`. `unchanged(a, b)` is `same_bits(a, old(a)) && same_bits(b, old(b))`, and `unchanged(elements(xs))` is
`elements(xs) == old(elements(xs))`. These four speak about the end, so a `requires`, a bound and a `decreases` do not
know them [`name-unknown`]. `assert p;` is a clause inside a body: decided there, then known. It never runs and is the
usual answer to [`clause-needed`]. `assert false;` states that its place is never reached and ends the path. In a header
a parameter is the one that the caller gave, also where the body has set it anew, and an `ensures` holds after the last
`defer`. In a clause integers have no width: `a + b` cannot overflow, `a - b` may lie below 0 for a `u32` too, `a << n`
is `a * 2^n` and `a >> n` is `a / 2^n` rounded down for every `n`, and `a as T` is `a`. `~a`, `a <<% n`, `a +% b` and
their like have the width of their operands there too, so their result is that of the program. Of an element beyond the
length and of the result of a division by 0 a clause knows nothing.

```gabbro
record Accounts {
    balance: [64]u64 in 0 ..= 1 << 40;
    frozen: [64]bool;
    invariant sum_of(i in 0 ..< 64: balance[i]) <= 1 << 46;
    invariant forall i in 0 ..< 64: frozen[i] ==> balance[i] == 0;
}

fn Accounts.move(self: &mut Accounts, source: usize, target: usize, amount: u64)
    requires source < 64 && target < 64 && source != target && !self.frozen[target]
    requires amount <= self.balance[source] && self.balance[target] + amount <= 1 << 40
    ensures unchanged(sum_of(i in 0 ..< 64: self.balance[i]))
{
    self.balance[source] -= amount;
    self.balance[target] += amount;
    assert exists i in 0 ..< 64: !self.frozen[i];
}
```

A clause adds, subtracts, multiplies, divides and compares numbers as it likes. It speaks about all elements of an
array, `forall i in 0 ..< n: a[i] < b`, about two, `i <= j ==> a[i] <= a[j]`, about each of one and some of another,
`forall i in 0 ..< a.len: exists j in 0 ..< b.len: a[i] == b[j]`, about those that others name, as every place in a list
of free ones, `forall i in 0 ..< count: !used[free[i]]`, about their sum, and about bit patterns of words. It calls
functions of the program that have no effect and no loop. Section 22.7 has the exact set; the rest is refused by its
form [`clause-form`], such as an index worked out inside a property, `a[i + 1]`. Sums and orders are decided with
enough steps; what needs more of a product of two unknown numbers than the facts of that section, or goes back and forth
between `forall` and `exists` or along `a[b[i]]`, may end undecided. A false clause is refused with values that break
it: [`requires-unproven`] at a call, [`ensures-unproven`] at a return, [`assert-unproven`], [`invariant-broken`] where
others see the value.

**The limit.** A checker spends on one clause a fixed number of steps, its *effort*, counted alike on every machine. One
that is not decided by then is refused by that name [`clause-undecided`], and never called false. A clause that is worth
more says how many times as much, behind its first word, `assert @clause_effort(4) p;`, and the build report shows it.
`clause_effort` of the policy says it for all. All questions about one function together, those about indices, overflow
and the candidates of section 22.8 included, take at most `function_effort` times the effort of one clause, and beside
them what its clauses name for themselves. So the program file and the text bound the time to check a program. What
every checker decides with the effort 1 says section 22.7.

**A clause in steps.** What the checker does not find in one step is written in several, without a proof by hand. Every
statement that is for the checker alone begins with `assert`, so nothing without it is without code:

- *A name.* `assert let before = sum_of(...);` holds the value for later clauses, also of what only a clause can say:
  `forall`, `sum_of`, `==>`, `old`. Code that uses such a value or name is refused [`check-impossible`].
- *A predicate.* A function that returns such a value, `fn sorted(xs: &[]u32) -> bool`, is a function for clauses. It
  has no effect and no loop.
- *A meaning.* So is a function with the result `integer`, a whole number without a width, which no variable, field
  or parameter of code holds [`check-impossible`] (extension X35); a name of `assert let` and a parameter of a function
  for clauses may. It calls itself where the meaning is made of that of a part, and stands in a clause for one step of
  its body: `meaning(text, i + 1)` is `meaning(text, i) * 10` and the last digit.
- *A statement about values.* A function without effect, result and failure is run by nobody. `assert sum_splits(xs,
  m);` gives its `ensures`, for which its `requires` are proven there; without `assert` the call is refused
  [`value-unused`]. In its body a loop with its `invariant` counts one element after the other, and a call of the
  function itself, with its measure, does the same for a tree.

```gabbro
/// The sum over a slice is that over its two parts.
fn sum_splits(xs: &[]u32, m: usize)
    requires m <= xs.len
    ensures sum_of(i in 0 ..< xs.len: xs[i]) == sum_of(i in 0 ..< m: xs[i]) + sum_of(i in m ..< xs.len: xs[i])
{
    for k in m ..< xs.len
        invariant sum_of(i in 0 ..< k: xs[i]) == sum_of(i in 0 ..< m: xs[i]) + sum_of(i in m ..< k: xs[i])
    {
    }
}

fn clear_first(xs: &mut []u32)
    requires xs.len > 0
    ensures sum_of(i in 0 ..< xs.len: xs[i]) == old(sum_of(i in 0 ..< xs.len: xs[i])) - old(xs[0])
{
    assert let before = sum_of(i in 0 ..< xs.len: xs[i]);
    let first = xs[0];
    xs[0] = 0;
    assert sum_of(i in 0 ..< xs.len: xs[i]) == before - first;
}
```

With a meaning a header says all that a parser does, which texts it takes and what it makes of them. The way out of the
loop needs that more digits mean no less, a statement whose body is one call of itself:

```gabbro
// tools/exact.gab, excerpt
/// The number that the first `n` digits mean.
fn meaning(text: &[]u8, n: usize) -> integer
    requires n <= text.len && all_digits(text, n)
    ensures result >= 0
{
    if n == 0 { return 0; }
    return meaning(text, n - 1) * 10 + (text[n - 1] - '0');
}

/// More digits mean no less.
fn grows(text: &[]u8, m: usize, n: usize)
    requires m <= n && n <= text.len
    ensures all_digits(text, n) ==> meaning(text, m) <= meaning(text, n)
{
    if m < n { assert grows(text, m, n - 1); }
}

/// Fails for a text that is no number, and for nothing else but one above 64 bits.
pub fn number(text: &[]u8) -> u64 else Unread
    ensures text.len > 0 && all_digits(text, text.len) && result == meaning(text, text.len)
    ensures else text.len == 0 || !all_digits(text, text.len) || meaning(text, text.len) >= 1 << 64
{
    if text.len == 0 { fail Unread(); }
    let mut value: u64 = 0;
    for i in 0 ..< text.len
        invariant all_digits(text, i) && value == meaning(text, i)
    {
        if text[i] < '0' || text[i] > '9' { fail Unread(); }
        assert grows(text, i + 1, text.len);
        value = ((value *? 10)? +? (text[i] - '0') as u64)?;
    }
    return value;
}
```

**A test in the words of a clause.** `check p else { ... }` tests `p` when it is reached. It is for a condition that
always holds as far as the author knows, and that a checker may not decide:

```gabbro
/// The inverse of an odd number modulo 2^64.
pub fn inverse_of(n: u64) -> u64 else Failed
    requires n % 2 == 1
    ensures n *% result == 1
{
    let mut x = n;
    for i in 0 ..< 5 { x = x *% (2 -% n *% x); }
    check n *% x == 1 else fail Failed();
    return x;
}
```

If `p` is false the block runs, which leaves [`handler-falls-through`]; behind it `p` is known, as behind an `if`. That
is all it means, whatever a checker finds. When one proves `p`, the compiler leaves the test out and the report calls
the `check` needless; when it finds values for which `p` is false, it warns with them, since what data may make false is
clearer as an `if`.

`p` holds only what code can compute, so no `old`, `unchanged`, `written`, `given` and the like [`check-impossible`],
and nothing labelled [`secret-timing`]. A quantifier runs as a loop over its range, numbers have no width there either,
and what it reads is proven as in any expression. The steps count in `costs`. No other clause ever runs and the compiler
adds none; a caller may write a `check` before a call. A `check` with a `forall` before a loop takes the place of a test
in each pass, `check forall i in 0 ..< n: place[i] < xs.len else { ... }`, and runs in vectors. Each stands in the build
report with its cost, and `checks: n` of the policy is the most that the text of a program may have, 0 for none
[`check-limit`].

### 7.3 Borrows

A parameter `x: &T` lends `T` for reading, `&mut T` for exclusive reading and writing, `&out T` for writing memory that
holds no value yet; the callee writes all of it before it returns [`out-unwritten`], or states the written prefix with
`ensures written(x) == n`, and the caller reads no more than that [`read-before-write`]. After a failing return the
memory counts as unwritten. Calls show it: `f(&a, &mut b, &out c)`.

**One writer.** While a `&mut` borrow lives, its place is reached through nothing else, and while a `&` borrow lives,
nothing writes, moves, frees or lends its place as `&mut` [`borrow-conflict`]. This covers arguments of one call,
locals, guards, and what a called function reaches through `uses`. Two places are different when their paths differ in a
field, when they belong to different owners, or when their indices or ranges are decided to be so. Parts needed together
are named:

| Needed at once | Written |
|---|---|
| two fields | `f(&mut r.left, &mut r.right)` |
| two elements | `f(&mut xs[i], &mut xs[j])`, with `i != j` decided from the facts at the call; `xs.swap(i, j)` for any two |
| two ranges | `f(&mut xs[0 ..< m], &xs[m ..< n])`; `xs.split_mut(m)` where both parts are kept |
| parts of a matrix | `f(&mut c[i ..< i + 8, j ..< k], &a[...])`, different when one dimension is |
| an element and the rest | move it out: `let x = xs[i].take();`, `place.replace(new)` |

An owner that grows is a field of a record or is moved in and out, since what a `&mut` reaches keeps its size.

A `&mut` result comes from a `&mut` argument. From a `&` argument it comes in three ways, each visible in the signature:
`@guard`, the result exists only behind `with` and the operation admits one at a time; `@fresh`, each call returns
memory without another name; or a `&mut` argument that is the right itself, such as `cpu.quiet` [`source-missing`]. The
rule of one writer ends at the following types, and nowhere else: `atomic`; the registers of a device; loans for
`.shared`, whose plain fields are only written and copied; memory of `durable` regions that survives a crash, for the
run after it; `group_memory` (section 19.1); and the types that are built on atomics and used through a `&`, such as
`published`, `atomics.chain` and `cpu.tally`. Their operations read memory again each time and keep nothing. Everything
that is only guarded (`locked`, `per_cpu`, `per_context`) follows the rule while its guard lives, and so do pages mapped
twice.

**Whoever has a `&mut` may write any value of its type.** So a place with a range is lent as a plain `u32` only where
what comes back is decided to lie in the range [`overflow-possible`], elements with a range only under the same type
[`type-mismatch`], and a part that an `invariant` reads leaves a function as its result only if every value keeps the
invariant [`invariant-broken`]. After a call whose result is or holds a `&mut`, nothing is known any more of the parts
of its sources that have the type it reaches, not even from its `ensures`; the rest of them stays known, and so does
their size.

**The other rules of borrows:**

| | Rule | Refused |
|---|---|---|
| Where | a borrow is a parameter, a local, a result, or a part of another value, which is then a borrow too, below. It stands in no static and behind no `own[dyn I]`: what is stored there is an owner, a handle (10.3), an item (10.7) or an index | `borrow-stored` |
| Begin | the borrows of a call begin together, when all its arguments have been computed from left to right. Until then a later argument may read what an earlier one names, `f(r, r.len())`, and not change it: in `f(&mut p.x, change(p))` what `p.x` reaches might be gone when `f` begins; so `let v = change(p);` stands before | `borrow-conflict` |
| End | after its last use on the way taken, which may be a later part of the same statement (with `let t = &p.x;`, `add(t, change(p))` is refused and `if c { return change(p); }` is not), at the latest with its block; what a variable held before it is given another borrow has its last use before that; a borrow that came as a result keeps its sources lent until then, and one that `f.spawn(jobs, ...)` was given lasts until the scope of these jobs has ended | |
| Reach | it does not outlive its place, and is given to nothing that runs later, below | `borrow-escapes` |
| Lending on | a name `r` of type `&mut T` is lent on where a `&mut T` or `&T` is expected, as a receiver, and by `let a = r;`; `r` rests until the new borrow has ended and serves again then. It is written `r`, never `&mut *r`; a part is `&mut r.f` | `borrow-conflict` |
| Moving forward | a `let mut` borrow is set to a borrow of a part of what it reached, `here = here.child(i) else ...`; the old one ends there | `borrow-conflict` |
| Results | a result that borrows names its sources, `-> &V from self` or `from a, b`; one that names none lives as long as the program, like a text of the program itself, and a `&mut` always names one; what stands for a function type or for a function of an interface names no more than that does; `from self.text` names what the `&` in the field `text` reaches, and leaves `self` free; a result `N` of an interface names the source for the `N` that contain a borrow | `source-missing` |
| Parts | where one part of a value, a result or a call is borrowed for writing, no other reaches the same place: `Pair(a: &mut xs[0], b: &mut xs[1])`. Of two indices that are no numbers a call asks `i != j`; in a value or a result they are no such parts, but `xs[0 ..< k]` and `xs[k ..< n]` are. So what a `let` takes apart stays apart | `borrow-conflict` |
| Size | behind a `&mut` parameter the length, the number of pages, the extents and the numbers of a `rays.scene` are at every return those of the call | `length-mismatch` |

**One declaration for both borrows.** Many functions give a part of what they are given, once to read and once to write.
They are written once, with `&mut?` at the parameter and at the result:

```gabbro
use std.list.List;

pub record Grid { cells: List[u32]; wide: usize in 1 ..= 64; }

pub fn Grid.row(self: &mut? Self, y: usize) -> &mut? []u32 from self else Outside
    ensures result.len == self.wide
{
    let cells = &mut? self.cells.items();
    if y >= cells.len / self.wide { fail Outside(); }
    return &mut? cells[y * self.wide ..< y * self.wide + self.wide];
}

fn copy_down(g: &mut Grid, y: usize) else Outside {
    if y == 0 { fail Outside(); }
    let first = g.row(y - 1)?[0];
    g.row_mut(y)?[0] = first;
}
```

This declares two functions: `row`, in which each `&mut?` is `&`, and `row_mut`, in which it is `&mut`. Both are
checked, header, body and clauses, as if each had been written out; so the pair can do nothing that two declarations
could not, and a call that lends for writing still says so by its name. Directly behind `&mut?` in the body stands a
place, and the functions called on the way to it are those of its kind: `&mut? self.cells.items()` is
`self.cells.items()` in `row` and `self.cells.items_mut()` in `row_mut`. The mark needs both ends, a parameter and the
result of one function, and stands nowhere else [`kind-misplaced`]. In an interface it asks for both functions, and an
implementation gives both with it.

**A value that holds borrows is a borrow.** The borrow may be a field of a record, a case of a union, an element, or
what a type parameter stands for: `optional[&Node]`, `List[&[]u8]`, `Map[&[]u8, u64]`.

```gabbro
use std.text;

/// Goes through the words of a text.
pub record Words { rest: &[]u8; }

pub fn Words.of(text: &[]u8) -> Words from text { return Words(rest: text); }

implement Walk[[]u8] for Words {
    fn left(self: &Words) -> usize { return self.rest.len; }
    fn next(self: &mut Words) -> &[]u8 from self.rest else Empty {
        if self.rest.len == 0 { fail Empty(); }
        let (first, rest) = text.field(self.rest, separator: ' ');
        self.rest = rest;
        return first;
    }
}

fn longest(line: &[]u8) -> &[]u8 from line {
    let mut best: &[]u8 = "";
    let mut words = Words.of(line);
    for word in words { if word.len > best.len { best = word; } }
    return best;
}
```

The loop borrows from `line` and not from `words`: a call of an implementation counts by the header that it has itself,
here `from self.rest`, which may promise more than the interface.

All rules above hold for the whole as for its parts. It lives as long as the one that ends first, has a copy if all its
parts have one, so not with a `&mut`, and a function that returns it names its sources; where they are several, each of
its borrows counts as one of all. A linear part makes it linear as well: a `List[&[]u8]` owns its memory and is freed
before the texts end. In a parameter `c: &Cursor` a `&mut` part serves for reading only.

**What a value takes up is lent to it.** A call puts a borrow into a value behind `&mut`, or behind a `&` if a guard or
an operation of the type changes it there (`locked`, `Fifo`), only if its header shows it: both have one type parameter,
as in `words.push(word)` with `push(self: &mut List[T], value: T)`, or the parameter names what it takes from, `words:
&mut List[&[]u8] from row` [`source-missing`]. From then on the value borrows that place too.

```gabbro
use std.list.List, std.text;

fn collect(row: &[]u8, words: &mut List[&[]u8] from row) else Failed {
    for word in text.words(row) { words.push(word)?; }
}

fn first_words(row: &mut [64]u8) else Failed {
    let mut words = List.create::[&[]u8](8)?;
    defer words.free();
    collect(row, &mut words)?;
    row[0] = 0; // refused [borrow-conflict]: `words` borrows `row` from the call on
    let count = words.len;
}
```

Without a call, a part of such a value is set to a borrow of what it reached before, as under *moving forward*, of what
the header names so, or of a text of the program, and never to one of the value itself, which may move
[`borrow-stored`]. A generic body is checked for every type, so where it would let a `T: type` outlive its borrow,
below, `T` needs a bound that no borrow meets, such as `plain`.

**What runs later takes values.** Code may run when the frame of whoever named it is gone: a context that `start`,
`spawn` or `prepare` makes, a kernel that is dispatched, an entry, and each function that a signature takes as `F:
later`, such as the one after a `cpu.switch`. No borrow reaches it from there [`borrow-escapes`]: what it is given is a
plain value, which is copied, or a linear one, which is moved. Two exceptions have a wall around them. The block of
`parallel.scope()` ends only when all it started has ended, so there an argument may borrow what outlives the block. A
dispatch may borrow a loan (section 19.3): the ticket is linear and holds the borrow, so it ends before the loan does. A
`wait` that fails ends the borrow and not the work, so the loan is then in quarantine and can only be freed. Jobs that a
loop starts, as many as a run decides, rest on the extension X31. Rights without a place in memory, `&mut cpu.quiet` or
the `&cpu.fault` of a handler, come from the processor itself and not from a caller.

### 7.4 Generics

```gabbro
pub interface Ordered { fn less(self: &Self, other: &Self) -> bool; }

pub record Heap[T: Ordered, N: usize] {
    items: [N]optional[T];
    count: usize in 0 ..= N;
}

implement Ordered for u64 {
    fn less(self: &u64, other: &u64) -> bool { return *self < *other; }
}

pub fn smaller[T: Ordered](a: &T, b: &T) -> bool { return a.less(b); }
```

A parameter is a type (`T: type`, or `T: I + J` with the interfaces it implements), a constant (`N: usize`) or a
function (`F: Less[T]`, section 7.5). A generic body is checked once against the interfaces, not per instance; a
constant parameter is an unknown number of which the clauses of the header are known, and an `if` over it leaves one
branch in each instance. One that occurs only in clauses stands for every value at once: it needs no argument and makes
no instance.

**Numbers of any type.** `T: integer` admits every integer type, `u1` to `u128`, `i2` to `i128`, `usize` and `isize`;
`T: register_word` admits `u8`, `u16`, `u32` and `u64`. There is no interface for the signed ones or the others: a
clause says it where it matters. Since the body is checked once, an operation that is exact owes its fit for each type
that the interface admits [`overflow-possible`]. What it needs of `T` is named by `bits.smallest::[T]()`,
`bits.largest::[T]()` and `bits.width::[T]()`, for a concrete type its own numbers:

```gabbro
pub fn sum_both[T: integer](a: T, b: T) -> T
    requires bits.smallest::[T]() <= a + b && a + b <= bits.largest::[T]()
{
    return a + b;
}

pub fn above[T: integer](a: T, count: u32) -> T requires count < bits.width::[T]() {
    return a >> count;
}

fn both_small(x: u8, y: u8) -> u8 requires x < 100 && y < 100 { return sum_both(x, y); }
```

In the clause `a + b` has no width, so it cannot overflow there; the call with `u8` owes it with 0 and 255. A private
function gets such a clause from its body, like every other (section 22.8), and its calls owe it too. By operation:

| In a body with `T: integer` | Owes |
|---|---|
| `a + b`, `a - b`, `a * b`, `-a`, `a << n` | the exact result lies from the smallest to the largest number of `T`; so `-a` is refused without a clause, for an unsigned `T` fits only 0 |
| `a / b`, `a % b` | `b != 0`, and for `/` that the result is not above the largest: the smallest number divided by -1 |
| `a << n`, `a >> n`, `<<%` | `n < bits.width::[T]()` too |
| a literal as a `T`, also one beside a `T`, `x == 2` | that every admitted type holds it: 0 and 1 for `integer`, 0 to 255 for `register_word` |
| `x as T`, `a as u8` | that the value lies in the target type, `x <= bits.largest::[T]()`; `convert::[T](x)` tests it |
| `+%`, `+\|`, `+?`, `&`, `^`, `~`, a comparison, `min`, `wrap`, `saturate` | nothing |

A `T: wide[integer]` owes the same for each lane. For `T: floating` nothing overflows; there each instance rounds.

**What follows from a type.** The parameter of an interface is a type that the implementing type brings with it, for a
type implements an interface once. So `S: Walk` is enough, and `S.T` is what `S` gives for the `T` of `Walk[T]`; the
argument is written where it is fixed, `S: Walk[u32]`. A function of the interface without `self` is called by the type,
`C.connect(&to, until)`. So a type can say by what others ask for it: the maps of `std` look for a `K: Key` by its
`K.N`, which `Key[N]` gives, for a number the number itself and for a `List[u8]` a text. The header stays `Map.get(self:
&mut? Self, key: K.N)`, and `lines.get("main")` makes no list to find one. A parameter with `= x` behind it may be left
out from the end of the list, as the language does with `own[T, H: heap = heap]`: `List[u8]` uses the heap of the
program and `List[u8, packets]` the one named `packets` (section 16.11).

**What an implementation owes.** Each function has the parameters, the result and the errors that the interface names,
with the implementing type for `Self` and its arguments for the parameters [`contract-mismatch`]. A result `&mut T`
serves where the interface gives `&T`.

**What an interface brings.** `interface Hashed: copied { ... }` asks for `copied` too: who implements `Hashed`
implements both [`contract-mismatch`], and `K: Hashed` promises both. One that asks for nothing of the kind promises
nothing: a `T: Shape` may be an owner, so a body ends it, gives it on or takes a `&T` [`value-leaked`]. An interface
without a function of its own is only a name for those behind its colon, and every type that has them has it. A function
that the interface writes with a body is there for every implementation that does not write it, and is checked once,
with what the interface says and no more:

```gabbro
interface Shape {
    fn width(self: &Self) -> u32;
    fn height(self: &Self) -> u32;
    fn area(self: &Self) -> u64 { return self.width() as u64 * self.height() as u64; }
}

interface Placed { fn at(self: &Self) -> (x: u32, y: u32); }

interface Drawable: Shape + Placed {}

fn covers[D: Drawable](d: &D) -> u64 {
    let (x, y) = d.at();
    return if x < 640 && y < 480 { d.area() } else { 0 }
}
```

An instance made by an instance, and so on, goes at most 16 deep, and a program has at most the `instances` of its
policy [`limit-exceeded`]. `implement` stands in the module of the interface or of the type, and one type implements an
interface once [`made-twice`]. One for a type parameter serves every type that meets its bound and says nothing itself:
`implement[T: integer] Hashed for T` and `implement[T: fields[Hashed]] Hashed for T` of `std.map` give a hash to each
number and to each record whose fields have one, and one for the record `Track` itself goes before. Two of them whose
bounds one type could meet are refused in the same way. A method has the parameters of its type, and `Self` is the type
with them: `fn Heap.push(self: &mut Self, item: T)`. One that it declares under the same name takes its place with a
tighter bound: `fn List.free[T: plain](self: Self)`; with the same bound it is refused [`name-twice`].

**An operation from the fields of a type.** `T: fields[I]` stands for every record and array whose fields all implement
`I`. `for f in fields::[T]()` takes one field after the other: `f.name` is its name in the text, `f.of(x)` this field of
the value `x`, `f.of_mut(x)` the same to be written, and the body knows of its type that it implements `I`. So one
function serves for every type, checked once like any generic body, and nothing of it is left at run time but the fields
in turn. [tools/packed](../examples/language/tools/packed.gab) makes bytes of any record and back,
[tools/settings](../examples/language/tools/settings.gab) reads and prints one:

```gabbro
use std.map.Hashed;

/// Whether all fields are equal.
pub fn fields_equal[T: fields[Hashed]](a: &T, b: &T) -> bool {
    for f in fields::[T]() { if !f.of(a).equals(f.of(b)) { return false; } }
    return true;
}
```

`T` has private fields only inside its module [`access-private`].

**Code that differs between types.** What a type can do better than others is a function of the interface that has a
body and that this type writes anew; what depends on a constant of the type is an `if` over it, `if size_of::[T]() <=
4`, of which each instance keeps one branch. A body never asks whether its type has an interface that the header does
not name, so the header says all that the function does with the values.

### 7.5 Function values, dispatch, recursion

```gabbro
pub type Handler = fn(event: u32) -> bool
    requires event < 64
    uses lock table
    costs 200;

static table: locked[[64]Handler] = locked.new([ignore; 64]);

fn ignore(event: u32) -> bool { return event > 0; }

fn deliver(event: u32 in 0 ..< 64) -> bool {
    let handler: Handler;
    with t = table.lock() { handler = t[event]; }
    return handler(event);
}
```

A function value has a declared type with a contract. A function becomes such a value only if its own contract conforms:
it requires no more, ensures no less, uses and costs no more, decided once where the value is formed
[`contract-mismatch`]. The call through the value is checked against the type. The cost is one indirect call.

`&dyn I` and `own[dyn I]` carry a value with the function table of its type; every call through it is an indirect call.
The clauses of the interface functions are the contract. An `implement` has them without repeating them; what it writes
itself conforms to them by the same decision. Behind `dyn I` nobody sees the implementation, so one that uses more than
the items beside `of Self` say becomes no `dyn I` [`contract-mismatch`]. Nor does anybody see the type. So `dyn I`
exists only if every function of `I` takes `self` behind a borrow or an owner, `self: own[Self]`, names `Self` nowhere
else and has no parameters in brackets, and `I` has no constants [`dyn-form`]; one that has a body is left out instead,
and is not called behind `dyn`: `less(self: &Self, other: &Self)` of `Ordered` would compare values of two types.

**The end behind `dyn`.** Only the type knows what a value still holds. If a function of `I` takes `self: own[Self]`,
such a call ends an `own[dyn I]`, and `free` does not. If there is none, `free` ends it, and an object that holds linear
values becomes no `own[dyn I]` [`value-leaked`].

```gabbro
pub interface Sink { fn write(self: &mut Self, bytes: &[]u8) else Rejected[usize]; }

fn greet(target: &mut dyn Sink) else Rejected[usize] { target.write("hello\n")?; }
```

**A function as an argument.** A parameter whose type is a type parameter bounded by a function type, `less: F` with
`[F: Less[T], T: type]`, takes a function: its name, `sort.by(rows, more_frequent)`, or the function itself, `|a, b|`,
then an expression, which is its result, or a block. The types of its parameters are those that the call gives, and an
instance is compiled for each function, so `less(a, b)` in the body is a direct call.

```gabbro
use std.sort;

record Row { cells: [8]u32; }

fn by_column(rows: &mut []Row, column: usize in 0 ..< 8) {
    sort.by(rows, |a, b| a.cells[column] < b.cells[column]);
}
```

Such a function is a value like any other. It consists of the names around it that it reads, none for the name of a
function, and it holds each of them for reading, also one that is itself a borrow for writing: what the function writes
is a parameter of it. So it follows the rules of borrows (section 7.3): `|a, b| a.cells[column] < rows[0].cells[column]`
is refused above [`borrow-conflict`], and it changes none of these names [`assign-immutable`]. It may be kept in a
record with a parameter for its type, and lives as long as the names it reads. Nothing is allocated. Written in this way
a function is only an argument. One that a `let`, a table or a `return` hands on has a name: a function value is one
address and carries no names around it, and the deepest way of calls, a refusal and the report of the costs call it by
that name.

This makes a walk out of a walk. One `implement` gives the functions of `Chained` to every walk, so a chain reads in the
order in which it runs:

```gabbro
// std/walks.gab, excerpt
pub interface Chained: Walk {
    fn kept[F: Test[Self.T]](self: Self, test: F) -> Kept[Self, F] {
        return Kept(source: self, test);
    }
    ...
}

implement[S: Walk] Chained for S { }

pub record Kept[S: Walk, F: Test[S.T]] { source: S; test: F; }

implement[S: Walk, F: Test[S.T]] Walk[S.T] for Kept[S, F] {
    ...
    fn next(self: &mut Self) -> &S.T from self else Empty {
```

```gabbro
use std.text, std.walks;

fn letters(line: &[]u8, limit: usize) -> usize {
    let mut count: usize = 0;
    for word in text.words(line).kept(|w| w.len > limit) { count = count +| word.len; }
    return count;
}
```

[tools/parsers](../examples/language/tools/parsers.gab) builds parsers from parsers in this way. In a type the name of a
function stands for its type, `Heap[Row, by_age]`; a function with names around it has no name, so what holds it is not
stored in a static. One that is chosen at run time is a function value, above, or an `own[dyn I]` that carries its data.
For a parameter `F: later` (section 7.3) the names are given by value, moved or copied, only copied if the call may fail
[`type-mismatch`], and a borrow is refused [`borrow-escapes`]: `cpu.switch(q, next, |old, now| park(old, now, place))`.
What a function should change or collect it is handed by the call, as any function: `fn visit[C: type](tree: &Tree,
context: &mut C, ...)`, where `C` may be a list of borrows.

**The code of a function.** `@inline(.always)` puts the body in the place of each call, `@inline(.never)` makes a call
of each. `@inline(.rare)` says beside this that the call is seldom reached: the ways that lead to it lie apart from the
others and give way to them in the choice of registers. A way that ends in `fail`, in the `else` of a call or in a
function with the result `never` counts as rare by itself. None of these changes a result or the `costs`.

A function that calls itself, by itself or through others, has a measure. No call that leads back to it makes the
measure larger, and every way round makes it smaller [`no-measure`]: `value(n)` may call `chain(n)` if `chain(n)` calls
`value(n - 1)`. Such a parameter, of one name in all functions of the circle and set by none, needs no clause; any other
measure is written, `decreases depth_of(*tree)`. A `requires` or the type limits it, `n <= 64` or `depth: usize in 0 ..=
DEEPEST`, unless every call to itself is a jump (`@tail`, below); both together bound the stack:

```gabbro
const DEEPEST: usize = 32;
record TooDeep;
record Node { left: usize; right: usize; }

/// How many nodes stand on the longest way down from `at`; a place behind the last node is none.
fn height(nodes: &[]Node, at: usize, depth: usize in 0 ..= DEEPEST) -> usize else TooDeep {
    return if at < nodes.len { 1 +| higher(nodes, &nodes[at], depth)? } else { 0 }
}

/// The depth falls here alone; `height` hands it on as it is.
fn higher(nodes: &[]Node, node: &Node, depth: usize in 0 ..= DEEPEST) -> usize else TooDeep {
    if depth == 0 { fail TooDeep(); }
    let left = height(nodes, node.left, depth - 1)?;
    let right = height(nodes, node.right, depth - 1)?;
    return left.max(right);
}
```

**The stack.** The need of every entry is finite and fits the stack that stands there [`stack-too-small`]; that nothing
overflows is decided and rests on no guard page and on no promise of a system. The need is that of the deepest way of
calls: of each function on it the parameters, locals, results given by value, bindings and temporaries, a recursion as
often as its limit allows, so one without a limit fits nowhere. Where handlers interrupt on the same stack, the largest
one of each priority and the largest exception handler come on top; the tasks and passes of a pool count against the
stack of its workers. The checker counts the frames from the types. The build puts the measured frames of the translated
code in their place and refuses by the same rule, with the way of calls. A call through a function value or a `dyn`
counts as a call of every function that became such a value in the program or implements the interface, and the `next`
of a `for` as a call in each pass. If that closes a cycle, the function type or the function of the interface has a
measure like a function, `decreases left`, and a function that becomes such a value has none larger:

```gabbro
type Step = fn(m: &mut Counter, left: usize) else Overflow
    costs 100 + 100 * left
    decreases left;

record Counter { steps: [2]Step; sum: u32; }

@tail fn add(m: &mut Counter, left: usize) else Overflow decreases left {
    m.sum = (m.sum +? 1)?;
    if left == 0 { return; }
    return m.steps[left % 2](m, left - 1)?;
}
```

In a function marked `@tail` every `return f(x);`, and every `return f(x)?;` with the error type of the function itself,
compiles to a jump, since nothing is left to do: the failure of `f` is the failure of the function. It is refused where
something remains, a `defer`, the end of a `with` or another error type [`attribute-impossible`].

**As deep as its input.** Three forms go through nested data, and what happens at too much depth decides between them:

| Form | When | Too deep |
|---|---|---|
| a recursion with a limit, `depth: usize in 0 ..= DEEPEST` | the format or the author limits the depth: an expression, a balanced tree | a failure of its own, `TooDeep`; the stack is paid for the limit, not for the input |
| `@tail` | nothing is left to do behind the call: states, a list, the way down to one key | never; it is a loop |
| a loop with a list of open work, [std/trees](../std/trees.gab) | the input decides the depth, and no limit would be right | the list grows in a domain, and its failure is that of any memory, `OutOfMemory` |

### 7.6 Signatures

Each section from here on ends with the signatures of its operations, those of a field of the language under a line `//
gabbro/<field>.gab`, the bare names under `// gabbro/core.gab`; values and computing are section 14. About authority
(rights, devices, order, waiting, the state of the machine) they are complete; about computation they are a beginning,
which any program continues (section 24.1). How to read them:

- The attributes are those of section 3.2, the types without fields those of section 3.4.
- `costs` bounds the steps of the body in core text, beside 32 that each call may take, for an empty slice too; a
  signature of `gabbro` without `costs`, with its body or not, takes at most 32 in `core` and 256 elsewhere, and 16 more
  for each byte of a value of a type parameter that it moves. Where a slice stands for `T`, `size_of::[T]()` is the size
  of all its elements. `costs_of::[F]()` is the bound of a function given as a parameter; one of an interface what the
  body costs.
- `// also: g, h` behind a signature declares `g` and `h` with the same one.
- `F: function` is a function whose parameters the comment or the section states; the operation calls it while it runs.
  `F: later` says that it runs after the call has given its stack away (section 7.3). Where such a call can fail, what
  `F` reads around it is plain, so a failure loses nothing.
- A type parameter that is a place (`D: device`) is given by the name of a declared entity or static. So the
  `pending[question[Q, R]]` of a signature is `pending[q]` in a program, with the name of the question.
- A parameter of type `unit` is left out at a call.

Five rules hold for every signature, also where its text does not repeat them:

1. *A function that is handed over.* A call with a parameter `F: function` or `F: later` has everything that `F` has in
   its `uses` and `costs`, but for `paused.switch` (section 16.3). One that runs under a lock, as that of `lock_when`,
   uses nothing [`contract-mismatch`].
2. *Nothing linear is lost.* No operation drops what holds something linear [`value-leaked`].
3. *A failure changes nothing* but what the error or a comment says, and gives linear arguments back; one marked `@ends`
   has ended its argument all the same. An `&out` parameter then counts as not written.
4. *This processor.* What sets or reads the state of the processor takes a `cpu.quiet` or `cpu.steady`, which hold it.
5. *Who has to let go.* What takes a translation, a right or old code away has `wait confirmation` in its `uses` and
   stands under no spinning lock. Where processors confirm, asking `cpu.count()` of them is in its `costs`.

**Derived operations.** These follow from a function `f` of the program with the parameters `args`:

| Operation | Result and failure | `uses`, core |
|---|---|---|
| `f.start(args)`, `f` on `worker` | `started[f] else NotStarted[f]`, whose `arguments` are the arguments | `start f`; `spawn` |
| `f.spawn(e, args)`, `f` on `task` | `started[f] else NotStarted[f]` | `start f`; library, X7 |
| `f.prepare(args, stack: own[pages])`, `f` with result `never` | `own[execution] else NotStarted[f]`, whose `arguments` include `stack`; it fails when `stack` holds less than the bound of `f` (section 11.1) | none; X6 |
| `k.dispatch(q, args)`, `k` on `grid` or `batch` | `ticket[k, H...] else NotStarted[k, H...]`, where `H...` are the types given for the parameters of `k` behind a borrow, in order; a ticket holds a `moving[L]` as `L` | `device` of `q`; library |
| `t.wait(until:)`, `t` a `ticket[k, H...]` | a record of the `H...` that are no borrow, by the names of the parameters, `else Failed` | `wait event` |
| `k.run(q, args, until:)`, `k` on `grid` or `batch` | dispatches and waits: the record of `t.wait`, or nothing if all is borrowed, `else Failed`. An `own[T, pages]` for a parameter behind a borrow is lent before and taken back after, so the record has it as an owner again. A failure ends what was given, as one of `t.wait` | `device` of `q`, `wait event`; library |
| `t.hand_over()`, no `H` a borrow | the same record, each `H` as `moving[H]` | none |
| in a batch: `k(args)`, `k.indirect(groups:, args)`, `p.draw(count:, instances:, args)`, `p.draw_indexed(indices:, instances:, args)`, `p.indirect(counts:, args)` (20) | none | library |
| `f.spawn(jobs, args)`, `jobs` from `parallel.scope()`, `f` on `worker` | none, `else NotStarted[f]`; `args` may borrow what outlives the `with`, and `f` has neither result nor failure | `start f`, and `join f` at the end of the block; `spawn` |
| `y.reveal(x)`, `x` of type `own[[]secret[T], pages]` (13.2) | `lent[[]T, Y, .read] else Rejected[own[[]secret[T], pages]]` | none; `grant`, released |
| `lend x to y for r` | `lent[T, Y, r] else Rejected[own[T]]` | as section 10.5; `grant`, or `share` for `.shared` |

## 8. Failure

A function that can fail says so with `else E`; to ignore it is refused [`failure-unhandled`].

```gabbro
union StoreError {
    full;
    too_large(u32);
}

fn put(size: u32) -> u32 else StoreError {
    if size > 512 { fail .too_large(512); }
    return size;
}

fn use_it() -> u32 else StoreError {
    let a = put(8)?;
    let b = put(9) else 0;
    let c = put(10) else error => match error {
        .full => 0;
        .too_large(limit) => limit;
    }
    return a +| b +| c;
}
```

- `f()?` fails as `f` did. The error type of the function is that of `f`; or a union with exactly one case whose only
  field has that type, and the error is wrapped in it; or `Failed`, which says that the caller learns no more, and the
  error is dropped. Otherwise `?` is refused [`type-mismatch`]. A type that says itself how such an error becomes one of
  its own, `caused_by` below, comes before the last two.
- `f() else v` gives `v` instead. `v` is evaluated only on failure.
- An `else` behind a statement belongs to the whole expression before it, in an assignment to that on the right side,
  whose last operation is what fails: a call, `a +? b`, a `lend`. So `sum += f() else 0;` adds 0 where `f` fails. A part
  inside that can fail has a `?` or its own `else` in parentheses, `x = a + (f() else 0);`, else it is refused
  [`failure-unhandled`]; so is `a + f() else 0`, and a `?` or an `else` where nothing fails [`value-unused`].
- `f() else e { ... }` runs the block with the error in `e`. The name may be omitted. A block after `let x =` does not
  reach its end [`handler-falls-through`]; after a plain call or `let _ =` it may.
- `f() else e => v` is an arm for the error, as in a `match`: a value made of it, a choice, or a statement that leaves,
  `let n = f() else e => match e { .full => 0; .too_large(limit) => limit; }`, `else e => fail .system(e);`.
- `fail e;` leaves the function with the error `e`, as `return x;` leaves it with the result `x`.
- Behind this `else`, that of a loop, a `with`, a `check` and a `let .case(x) = e`, one `return`, `fail`, `break` or
  `continue` stands without braces, `let x = q.pop() else fail Timeout();`, as behind the `=>` of a `match`. The
  branches of an `if` are always blocks.

**One error out of another.** Where a module knows better than a case with the old error in it, it says so once, for the
type, and each `?` of that error uses it. The function has no effect and cannot fail; it runs only on the way of the
failure, and its steps count:

```gabbro
record NoAnswer { cause: u32; }

union LoadError {
    missing;
    system(NoAnswer);
}

implement caused_by[NoAnswer] for LoadError {
    fn of(error: NoAnswer) -> Self {
        return if error.cause == 2 { .missing } else { .system(error) }
    }
}

fn ask(place: u32) -> u32 else NoAnswer {
    if place > 9 { fail NoAnswer(cause: 2); }
    return place;
}

/// Fails with `.missing` and not with `.system`, though that case has the type of the error of `ask`.
fn load(place: u32) -> u32 else LoadError { return ask(place)? +% 1; }
```

A type has this for one error, like every interface; any other goes into the one case that has its type, by `?` alone.
Written out it is `fail LoadError.of(e);`.

The error type of a function of the program contains no borrow. A linear value handed to a call that fails comes back in
the error: `Rejected[T]` holds it as `value`, `Apart[T]` two of them, `NotStarted[f]` the arguments, borrows among them.
It comes back as it was, so what was written as `.none` in it needs no handling. Where the error has no name, by an
`else` without one or a `?` that drops it, each value in it is back under the name of the local or field from which the
call took it: `queue.add(thread) else { thread.free(); }`. If one has no such name, or the error does not tell which of
two arguments of its type it holds, the error must be named [`value-leaked`]; a `NotStarted` tells each by its name.
Only an operation that ends its argument in any case keeps it, such as `take_back` or a `wait`; those carry `@ends` in
their signatures. A failure is a flag beside the result and costs one test where it is handled.

`defer x.free();`, or `defer { ... }`, runs when the enclosing block is left, on every exit, the last one first. `defer
else { ... }` runs only when a failure leaves the block, by `fail` or `?`: it takes back what a function has begun and
cannot finish, on each failing way on which all values that it ends are still there. Where they were handed on they are
no longer its concern, and it does not run; where only some of them were, it is refused [`used-after-move`] and becomes
two. Both contain no `return`, `?`, `break` or `continue` out of themselves [`exit-impossible`]. The value of a `return`
is computed before they run, and a borrow that it returns lives meanwhile, so none of them changes what the caller gets
to see. What a `defer` names it uses where it runs, not where it stands. One without `else` runs at every exit, so at
each exit all these values are still there: not moved, not ended and not without contents, [`used-after-move`] or
[`read-before-write`] at the `defer`, and lent to nobody who still needs it there [`borrow-conflict`]. `defer { sum +%=
one.value; } one.free();` is refused. What a `defer` consumes counts as consumed, for `defer else` on the ways that
fail; on the others it is handed on:

```gabbro
union ParseError {
    no_memory(OutOfMemory);
    empty;
}

fn parse(input: &[]u8) -> u32 else ParseError {
    let mut work = memory.allocate_slice::[u32](input.len)?;
    defer work.free();
    let first = input.first() else fail .empty;
    work[0] = *first as u32;
    return work[0];
}

/// Room for a text and for its index, or neither.
fn rooms(size: usize) -> (text: own[[]u8], index: own[[]u32]) else OutOfMemory {
    let text = memory.allocate_slice::[u8](size)?;
    defer else text.free();
    let index = memory.allocate_slice::[u32](size)?;
    return text, index;
}
```

A result with named parts is returned part by part: a name alone gives the part of that name, `text`, another value is
written behind it, `return text, index: spare;`.

What only ends a value does not fail: `x.free()`, `file.close()`, `queue.close(until)`. Where the end can lose
something, a second operation ends the value and tells it: `file.finish()`, `loan.take_back()`.

## 9. Statements and loops

### 9.1 Binding and assignment

`let x = e;` binds a value once; `let mut x = e;` a variable. `let (left, right) = xs.split(n);` takes apart a result
with named parts, in their order and by their names; another name is given as in a pattern, `let (left: low, right:
high) = xs.split(n);`, and a name that is not the part at its place is refused [`argument-mismatch`]. Such a function
returns with `return left: a, right: b;`.

**No result is lost unseen.** A call stands as a statement only if it gives nothing; every other expression alone is
refused, `x == 3;` as well as `child.wait()?;`, whose `Ending` may say that the child failed [`value-unused`]. Who does
not want a value says so: `let _ = child.wait()?;`. `_` drops a plain value, never a linear one [`value-leaked`], and
since nothing needs a value there, a block behind it may reach its end: `let _ = child.wait() else { }`. Where the value
is seldom wanted the operation has two names, `fetch_add` and `add` of an atomic. A statement that no way reaches is
refused too [`value-unused`].

**Assignment.** `x op= e` means `x = x op e` with `x` evaluated once, and its `else` belongs to `e`. The left side, and
what `&mut` borrows, is a place: a variable, a part of one or the end of a reference [`not-a-place`].

### 9.2 Scopes: `with`

`with g = e { ... }` acquires `e` for the block and gives it back on every exit. The operand is an operation marked
`@guard`: a lock, a reader section, masked interrupts, access to user memory, a timed section, a task scope. What it
gives is always a borrow that ends with the block, so `g` is written like every borrow, `ready.mine_mut(g)`, in the
block as in a function that got it as a parameter, and cannot be stored or returned [`borrow-escapes`]. Several are
acquired from left to right and released in the opposite order. If an acquisition can fail, `else` follows the block and
runs without the guard, or `e?` hands the error on: an `else` runs where the guard did not keep its promise.
`time.limit` promises when the block ends and is the one that breaks its promise there, so its `else` runs behind the
block, like that of a bounded loop. `else e` names the error, which has one type: where several guards can fail in
different ways, the name is refused [`type-mismatch`], and one `with` stands inside the other.

### 9.3 Loops and termination

| Form | Runs |
|---|---|
| `for i in a ..< b { }` | once per integer; `a ..= b` includes `b` |
| `for x in &a { }`, `for x in &mut a { }` | once per element of the array or slice, `x` a borrow of it; a variable that is a borrow already is named alone, `for x in xs` |
| `for x in xs { }`, `xs` an array or the owner of one, or a field of such a type | once per element, and `x` is the element itself; an owner frees its memory at the end |
| `for i, x in &a { }` | the same with the number of the pass in `i`, a `usize` from 0; so for every source but a range [`type-mismatch`] |
| `for x in it { }` | until `it.next()` fails with `Empty`, for a type that implements `Sequence[T]` or, where it gives a borrow of each `T`, `Walk[T]` (7.3); a `next` with the result `&mut T` lets the body write. Its `left()` falls. Two types of the language do it: `passes[T]` gives a borrow of each `T`, as `simd.chunks(xs)` and `text.fields(line, separator: ' ')` do, `drain[T]` is linear and gives each `T` itself, as `jobs.take_all()` of a `List` does |
| `for x in all { }`, `all` linear with `Draining[T]` (14.1) | the same, and `x` is the `T` itself; the loop then ends the source by its `end`, as with a `Deque`, or with `map.take_all()` |
| `for i in a ..< b backwards { }`, `for x in &a backwards { }` | the same passes, the last one first; not for a source with `next` [`type-mismatch`] |
| `while c { }` | while `c` holds |
| `loop { }` | until `break` or `return` |

The bounds and the source of a `for` are evaluated once. A source that counts by itself, one with `next`, is held by the
loop: a value belongs to it, and a place is lent to it `&mut` until it ends, so the body does not touch the place
[`borrow-conflict`]. Afterwards the place stands where the loop left it, so behind a `break` the next `for` over it goes
on with the element that follows. A source that is linear, `for area in areas { area.free(); }` with `areas:
own[[]own[pages]]`, is consumed by the loop, which then is left at its end only, by no `break`, `return` or `?`
[`value-leaked`]; one that is linear and has no `Draining` is no source, and no linear type implements `Walk` or
`Sequence` [`value-leaked`]. Every loop ends: a `for` does; a `while` or `loop` needs a measure, a whole number that is
not below 0 when a pass begins and that each pass, its condition included, makes smaller, inferred or written with
`decreases` [`no-measure`]. Where the end depends on something outside the program, the loop has a bound, tested at run
time, and an `else` for the case that it is used up:

```gabbro statements
while !flag.load(.acquire) bounded 1000 {
    cpu.relax();
} else fail Timeout();
```

`bounded n` keeps a counter; the `else` block runs when `n` passes are used up, and not after `break` or when the
condition became false. Where nobody knows a number, the bound is a time: `loop bounded until { ... }` with a `deadline`
begins no pass after it. Such a loop reads the clock before each pass and counts as a wait: it has `wait event`, stands
under no lock, and its steps have no number. A bounded loop without `else` is refused, unless the bound suffices, and so
is an `else` behind a loop that is not bounded [`failure-unhandled`].

The outermost loops of a function that returns `never`, or of an entry declared `endless: true`, may run for ever,
though under no guard that somebody may wait for: around them stand only a `quiet` and the scope of jobs [`no-measure`].
Each of their passes waits, asks, synchronises or runs a user program or guest at least once [`loop-without-progress`].

`invariant p` holds before the condition is evaluated, each time. In a `for` it may name the variable of a range or the
number of the pass, which stands for the pass about to begin and, after the last one, for the end of the range;
`backwards` that is one less than its begin. It is written only where the checker asks for it. `break name;` and
`continue name;` refer to a loop labelled `name:`.

### 9.4 Loops in vectors and over several workers

The forms of this section expand (section 22.9): `on p` into jobs of the workers, whose number a run decides (X31), `on
lanes` into the core, where a body has nothing else.

`on` behind the source of a `for` says who computes: `on lanes` the lanes of vectors, `on p` the workers of the pool
`p`, `on p, lanes` the workers, each with vectors. The body stays the one of a single element.

```gabbro
declare app: domain(memory: 8 * MiB);
declare crew: workers;

fn scale(xs: &mut []f32, factor: f32) {
    for x in xs on lanes { *x *= factor; }
}

fn scale_large(xs: &mut []f32, factor: f32) uses wait {
    for x in xs on crew, lanes { *x *= factor; }
}

fn product(a: &[]f32, b: &[]f32) -> f32 requires a.len == b.len {
    let mut total: f32 = 0.0;
    for i in 0 ..< a.len on lanes(16) { total += a[i] * b[i]; }
    return total;
}
```

| Written | What is promised |
|---|---|
| `for x in xs { }` | the result of the passes one after the other. The compiler uses vectors where it can and where it pays, and the result is the same bit for bit; the build report says which loops became vectors and what kept the others from it |
| `for x in xs on lanes { }` | the same result, computed in the longest vectors of the processor that runs the program, and one pass after another where it has none. A loop that can never run in lanes is refused, with the line that prevents it |
| `vec[T, N]`, `vec[T, .native]` (6.3) | each lane is where the program puts it |

**What a pass may be.** `if` and `match` become masks, an index that the data gives a load or store in many places, a
call the body of its function, an inner loop one that runs until the last lane is done; elements of different widths and
the fields of a record stand in one body. What has no instruction for vectors is computed lane after lane. Nothing has
to be written for a length that no vector divides. In a kernel of section 19, whose lanes are vectors already, the
passes run one after another. Refused is only what others could see or wait for, and what no compiler can expand
[`kernel-form`]: anything that `uses` something, a guard, an operation of an `atomic`, a call through a function value
or a `dyn`. Labelled values keep the rules of every loop (section 13.1): they choose no branch, no address and no number
of passes, so none of them shows in a mask, a place or a length.

**One place, two passes.** Two passes `on` a pool never write the same place, and none reads what another writes
[`passes-conflict`], decided from the index expressions; so the result is the same on every schedule and for every
number of workers. In lanes the passes keep their order, and one more thing is allowed: a pass may read what a later one
writes, if it reads before it writes anything itself, `for i in 1 ..< n on lanes { xs[i - 1] = xs[i]; }`. Places chosen
by data are section 19.8.

**Sums and other folds.** A variable from before the loop that the passes change by one operation only, and read nowhere
else, is folded: every lane and worker has a part of its own, and the parts are put together at the end. The operation
is an assignment such as `total += e;`, or `m = f(m, e);` and `m = m.f(e);` with a function of two values of one type
[`passes-conflict`], such as `m.max(e)` or one of the program; `m = fma(a, b, m)` is a `+` whose product is not rounded
before, so a part begins with `a * b`. For whole numbers the order of `+=`, `*=`, their wrapping forms, `+|=` without a
sign, `&=`, `|=` and `^=` does not matter, nor that of `min` and `max`. For all others, `+` and `*` of floats among
them, `lanes(N)` states it: the passes are taken in blocks of `1024 * N`; in a block those with one `i % N`, counted
from its start, are folded in order into one of `N` parts, which begins with its first value; the parts that are not
empty are put together in order, then the blocks, and the value from before the loop stands in front of all. So `f` need
not be associative and has no neutral value to name, and the result is one for every processor, length of vector and
number of workers. Without `N` such a fold keeps the order of the passes in lanes, which costs one operation after the
other, and is refused `on` a pool [`approximate-result`]. `N` is a constant and changes nothing else. Four to eight
times the elements of the longest vector keep all units of a processor busy: `lanes(64)` for `f32` in vectors of 32
bytes; more only costs memory.

**The end.** In lanes a `break`, `return` or `?` leaves the loop with the first pass that reaches it, and what a later
one would have done has not happened:

```gabbro
record NotFound;

fn find(text: &[]u8, wanted: u8) -> usize else NotFound {
    for i in 0 ..< text.len on lanes {
        if text[i] == wanted { return i; }
    }
    fail NotFound();
}
```

`on` a pool it is refused [`exit-impossible`], since others run at the same time. A pass ends for itself alone, at its
end or by `continue`; what it finds or cannot do it stores in its own place or folds.
[compute/lanes.gab](../examples/language/compute/lanes.gab) has more of these loops.

**Which vectors.** The image holds every function with such a loop, or with a `.native` vector, once for each length of
the policy, `declare rules: policy(vectors: &[16, 32, 64]);` in bytes, and when it starts the longest that the processor
has is chosen for the whole run; no loop asks. Without the line it is every length of the architecture (section 24.1).
Where processors have vectors whose length the program learns, one version serves all. A function whose row in section
24.1 only some processors of a length have is there with the row and without it.

**How many.** A pool has as many workers as `cpu.available()` gives when it is first used: the processors on which this
program may run now. `count: n` in the declaration sets another number and is the most, and `crew.resize(n)` changes it
while the program runs, to a number of its configuration for instance. A worker beyond the new number ends after the
part or up to the next wait of the task it has begun; a new one begins with the next loop or task.

```gabbro
use std.text;

declare app: domain(memory: 8 * MiB);
declare crew: workers;

fn sum(xs: &[]u64, handoff: &host.Handoff) -> u64 uses wait, machine {
    let given = handoff.argument(1) else "";
    let named = text.read_integer::[usize](given) else cpu.available();
    crew.resize(named.max(1));
    let mut total: u64 = 0;
    for x in xs on crew, lanes { total +%= *x; }
    return total;
}
```

The context that begins the loop works too and takes over every part that no worker has begun. So a pool that is busy,
one for whose workers the system has no memory, or a loop inside a loop of the same pool, costs time and never stands
still. It waits like for the end of a function (section 11.2): no sleeping lock is held that a pass takes.

```gabbro
// gabbro/parallel.gab
/// From now on `n` workers, or as many as the `count:` of the pool where that is less.
pub fn workers.resize(self: &workers, n: usize)
    requires n > 0
    uses machine
    costs 8000;
@guard pub fn scope() -> &mut job_scope from parallel;
pub fn slice.parts[T: type](self: &mut []T, by: &offsets) -> passes[[]T] from self;
```

## 10. Memory and ownership

### 10.1 Owners

`memory.allocate(v)` makes an object that holds `v` and returns its owner, `own[T]`; `allocate_slice::[T](n)` makes an
array. `x.f`, `x[i]`, `*x` and `&x` reach through an owner. A freed owner is moved, so no use can follow, and no borrow
is alive when it is freed [`borrow-conflict`]. A record or array is consumed when every linear part has been moved out
or is `none`. A linear place is assigned only when it is moved out or `none`.

**Memory without contents.** `let mut buffer: [4096]u8 = uninit;` reserves space and writes nothing. Of an array the
front is written: `written(buffer)` elements from the first on. A write that begins in the front or right behind it
moves its end; one further back is allowed and does not count. What is read, lent or copied lies in the front
[`read-before-write`]. `written(x)` stands in clauses of loops and functions like a length, and a loop that writes one
element after the other finds `written(x) == i` by itself (22.8). The space is passed on as `&out buffer`, and what the
callee says of `written` holds afterwards. A type that holds something linear is never `uninit` and no `&out` parameter
has it [`value-leaked`]: of a place that is written again nobody could say whether an owner stood there. Such places are
`optional` and begin as `.none`.

```gabbro
pub fn take_line(source: &[]u8, line: &out []u8) -> usize
    requires source.len <= line.len
    ensures result == written(line)
{
    for i in 0 ..< source.len {
        if source[i] == '\n' { return i; }
        line[i] = source[i];
    }
    return source.len;
}
```

`own[T]` is short for `own[T, heap]`: the type of an owner remembers where its memory goes back to. The heap of a
program is `std.slabs` or one of its own (section 16.11).

**Whole pages.** The `memory` of a domain limits, in bytes, what its host gives it: the pages of the program itself and
all it was given and has not returned. The host gives whole pages, in a kernel those of the smallest size of the target.
The heap of the library is [std/slabs.gab](../std/slabs.gab): it cuts a page into blocks of one size, 32 bytes and each
power of two up to 2048, and gives an object the smallest block that holds it; a larger one takes whole pages. So a tree
of 100 nodes of 32 bytes takes one page. A page that was cut stays with the heap, for objects of its size. Each domain
has a heap of its own, and so has each label in it: no page holds objects of two domains, or labelled bytes beside
others, and a block of labelled bytes is erased when it comes back (section 13.4). The free blocks of a heap lie under
spinning locks of level `.interrupt`, so memory is freed under every other lock, and there are several, chosen by the
processor (`cpu.nearby`), so contexts rarely wait for each other.

**Cost of an allocation.** An operation with `allocate` in its `uses` and no `costs` takes at most `800 + 2 * b` steps,
`b` the bytes of its result that it writes; one that returns `unwritten` memory writes none.

```gabbro
// gabbro/core.gab, continued
/// Ends the object; every linear part was moved out or is `none` [`value-leaked`].
@ends pub fn own.free(self: Self) costs 800;
@field pub fn unwritten.len(self: &Self) -> usize;
// gabbro/memory.gab
@fresh pub fn allocate[T: type, H: heap = heap](value: T) -> own[T, H] else Rejected[T]
    ensures same_bits(*result, value)
    uses allocate;
/// All bytes are zero, and zero bytes are a value of `T`. That holds for a number whose range has 0, for `bool`, for an
/// address of a loan in a layout, which then leads nowhere, for an atomic of these, and for vectors, arrays, records
/// and layouts of such types that have no `invariant`.
@fresh pub fn allocate_slice[T: zeroable, H: heap = heap](count: usize) -> own[[]T, H] else OutOfMemory
    ensures result.len == count
    uses allocate;
@fresh pub fn allocate_view[T: zeroable, R: usize, H: heap = heap](
    extents: [R]usize
) -> own[view[T, R], H] else OutOfMemory
    ensures forall k in 0 ..< R: result.extents[k] == extents[k]
    uses allocate;
@fresh pub fn allocate_empty[T: type, H: heap = heap](count: usize) -> own[[]optional[T], H] else OutOfMemory
    ensures result.len == count
    ensures forall i in 0 ..< count: result[i].is_none()
    uses allocate;
/// Element `i` is `element(i)`, and what this ensures is known of each; for every other `T`.
@fresh pub fn allocate_with[F: function, T: type, H: heap = heap](
    count: usize,
    element: F
) -> own[[]T, H] else OutOfMemory
    ensures result.len == count
    uses allocate
    costs 800 + count * (32 + costs_of::[F]());
/// Without contents; filled in order by `write`.
@fresh pub fn allocate_unwritten[T: type, H: heap = heap](count: usize) -> own[unwritten[T], H] else OutOfMemory
    ensures result.len == count && written(result) == 0
    uses allocate;
pub fn unwritten.write(self: &mut Self, index: usize, value: T)
    requires index == written(self) && index < self.len
    ensures written(self) == index + 1 && same_bits(self.filled()[index], value)
    ensures same_bits(&self.filled()[0 ..< index], old(self.filled()));
/// Copies of `source` behind what is written, as one block.
pub fn unwritten.append[T: copied](self: &mut Self, source: &[]T)
    requires source.len <= self.len - written(self)
    ensures written(self) == old(written(self)) + source.len
    ensures same_bits(&self.filled()[0 ..< old(written(self))], old(self.filled()))
    ensures same_bits(&self.filled()[old(written(self)) ..< written(self)], source);
/// The part that is written.
pub fn unwritten.filled(self: &mut? Self) -> &mut? []T from self
    ensures result.len == written(self) && unchanged(written(self));
pub fn unwritten.take_last(self: &mut Self) -> T
    requires written(self) > 0
    ensures written(self) == old(written(self)) - 1 && same_bits(result, old(self.filled()[written(self) - 1]))
    ensures same_bits(self.filled(), old(&self.filled()[0 ..< written(self) - 1]));
/// Moves everything that `source` holds behind what is written here.
pub fn unwritten.move_from(self: &mut Self, source: &mut Self)
    requires written(source) <= self.len - written(self)
    ensures written(self) == old(written(self)) + old(written(source)) && written(source) == 0
    ensures same_bits(&self.filled()[0 ..< old(written(self))], old(self.filled()))
    ensures same_bits(&self.filled()[old(written(self)) ..< written(self)], old(source.filled()))
    costs 16 * source.len * size_of::[T]();
pub fn unwritten.forget[T: copied](self: &mut Self) ensures written(self) == 0;
/// The memory as an array, once all of it is written.
pub fn unwritten.finish(self: own[Self, H]) -> own[[]T, H]
    requires written(self) == self.len
    ensures result.len == old(self.len) && same_bits(&result[0 ..< result.len], old(self.filled()));
/// Each value that is written, the first one first, for a `for`, which frees the memory at its end.
@ends pub fn unwritten.take_all(self: own[Self, H]) -> drain[T];
pub union AccessKind { read; write; }
/// Change speed, never a value: load early, leave a nearer cache.
pub fn prefetch[T: type](x: &T, kind: AccessKind);
pub fn demote[T: type](x: &T);
/// The stores into `xs` up to the end of this function may go past the caches, for large memory that is not read soon.
/// No value and no order changes: they stay plain stores. Whatever orders earlier plain stores, towards a context a
/// `.release` store, the end of a lock or of a context, towards a device `start`, `before_device` or `lend`, orders
/// these too, and at the return they are as visible as any other.
pub fn write_past[T: plain](xs: &mut []T);
pub record MemoryFault { pub copied: usize; }
/// For memory that may be broken: an error the hardware cannot correct ends the copy and raises no `.memory_error`.
pub fn copy_tolerant(source: &[]u8, target: &out []u8) else MemoryFault
    requires source.len == target.len
    costs 16 * source.len;
```

### 10.2 Arenas

An arena holds many objects of one type that end together, at most `1 << 32`. `a.add(v)` takes the next place, at the
cost of an addition and a comparison, and gives its `item[T]`, a plain value of 8 bytes that holds no `T` and no borrow
and that a record may keep, so objects of an arena point to one another (section 10.7). An item is a number that the
program gives once in its run: each arena counts on through a stretch of numbers of 64 bits that belongs to no other,
and after a `reset` goes on behind those it has given. `a.get(i)` subtracts the number of the first object and compares
with the count, so an item of another arena or of the time before a `reset` is always `Outside`. `a.index(i)` is that
difference. Should all numbers be used up, `allocate_arena` fails, and an arena that `reset` finds no stretch for takes
no more objects.

```gabbro
// gabbro/memory.gab, continued
@fresh pub fn allocate_arena[T: copied](capacity: usize) -> own[arena[T]] else OutOfMemory
    ensures result.len == 0
    uses allocate;
@field pub fn arena.len(self: &Self) -> usize ensures result <= 1 << 32;
pub fn arena.add(self: &mut Self, value: T) -> item[T] else OutOfMemory
    ensures self.index(result) == old(self.len) && self.len == old(self.len) + 1
    ensures same_bits(self.objects()[old(self.len)], value)
    ensures same_bits(&self.objects()[0 ..< old(self.len)], old(self.objects()))
    ensures else unchanged(self.objects());
/// Objects side by side, as many as there are values.
pub fn arena.add_all(self: &mut Self, values: &[]T) -> item[[]T] else OutOfMemory
    ensures else unchanged(self.objects())
    costs 32 + 16 * size_of::[[]T]();
pub fn arena.get(self: &mut? Self, i: item[T]) -> &mut? T from self else Outside
    ensures self.index(i) < self.len && same_bits(*result, self.objects()[self.index(i)]);
pub fn arena.get_all(self: &mut? Self, i: item[[]T]) -> &mut? []T from self else Outside;
/// All objects in the order in which they were added.
pub fn arena.objects(self: &mut? Self) -> &mut? []T from self ensures result.len == self.len;
pub fn arena.reset(self: &mut Self) ensures self.len == 0;
/// The place of the object, for an item of this arena; an object added later has a larger one.
pub fn arena.index(self: &Self, i: item[T]) -> usize;
```

### 10.3 Pools, slots and handles

`pool[T, N]` holds up to `N` objects at fixed places. Two kinds of reference exist:

- `slot[P]` is the owner of one place of the pool `P`. It is linear and its pool stays (section 6.4), so `P[s]` needs no
  test.
- `handle[P]` is a number with a generation, copied freely, maybe stale. A place whose generations are used up is lost.

A slot or handle used with another pool is refused [`type-mismatch`]. Without removals an array is enough. `P` is a
static, a local, a parameter or an earlier field of the same record (section 6.4), so a pool need not be a static: a
record may hold one together with the slots of its objects. Only the objects themselves cannot name a pool that is no
static, since their type stands outside of it; they point to one another as items of an arena (section 10.2).

```gabbro
record Timer { ends: u64; }

/// The timers of one connection, at most eight, and the one that ends first.
record Timers {
    all: pool[Timer, 8];
    first: optional[slot[all]];
}

fn take_first(t: &mut Timers) -> optional[Timer] {
    let .some(place) = t.first.take() else return .none;
    return .some(t.all.remove(place));
}
```

```gabbro
pub record Node {
    key: u32;
    next: optional[slot[nodes]];
}

static nodes: locked[pool[Node, 1024]] = locked.new(pool.new());

pub fn add_first(first: optional[slot[nodes]], key: u32) -> slot[nodes] else Rejected[Node]
    uses lock nodes, wait
{
    with n = nodes.lock() { return n.insert(Node(key, next: first))?; }
}
```

```gabbro
// gabbro/core.gab, continued
pub record Stale;
pub fn pool.new() -> Self;
/// The place of the object, which is taken until `remove`.
pub fn pool.insert[P: named_place](self: &mut Self, value: T) -> slot[P] else Rejected[T];
pub fn pool.remove[P: named_place](self: &mut Self, s: slot[P]) -> T;
pub fn pool.handle[P: named_place](self: &Self, s: &slot[P]) -> handle[P];
/// Compares the generation, one test for each access.
pub fn pool.get[P: named_place](self: &mut? Self, h: handle[P]) -> &mut? T from self else Stale;
```

### 10.4 Pages

Memory that a device, a guest or another party may reach consists of whole pages [`memory-kind`], `own[pages]`.

```gabbro
// gabbro/core.gab, continued
pub fn pages.dereference(self: &mut? pages) -> &mut? []u8 from self;
// gabbro/pages.gab
/// The page size, constant while the program runs, and the number of pages for `bytes` bytes.
pub fn size() -> usize ensures result >= 4096 && result <= 1 << 16 && result % 4096 == 0;
pub fn needed(bytes: usize) -> usize ensures result * size() >= bytes && result <= bytes / 4096 + 1;
/// Side by side in physical memory; filled with zeros, as all but `allocate_unwritten`.
@fresh pub fn allocate(count: usize) -> own[pages] else OutOfMemory
    requires count > 0
    ensures result.count == count
    uses allocate;
/// Only to be filled or lent for `.write`; freed by this domain or cleared, so nothing of another one is in them.
@fresh pub fn allocate_unwritten(count: usize) -> own[unwritten[pages]] else OutOfMemory
    ensures result.count == count
    uses allocate;
@fresh pub fn allocate_slice[T: zeroable](count: usize) -> own[[]T, pages] else OutOfMemory
    ensures result.len == count
    uses allocate;
/// Element `i` is `element(i)`; for a `T` that zeros are no value of, a union or a record with an invariant.
@fresh pub fn allocate_with[F: function, T: type](count: usize, element: F) -> own[[]T, pages] else OutOfMemory
    ensures result.len == count
    uses allocate
    costs 800 + count * (32 + costs_of::[F]());
@fresh pub fn allocate_value[T: zeroable]() -> own[T, pages] else OutOfMemory uses allocate;
pub fn join(a: own[pages], b: own[pages]) -> own[pages] else Apart[own[pages]]
    ensures result.count == old(a.count) + old(b.count);
@field pub fn pages.count(self: &pages) -> usize
    ensures result > 0 && result * size() < target.half;
@field pub fn unwritten.count(self: &unwritten[pages]) -> usize;
/// The number of the first page; pages side by side have numbers side by side. It gives no right to anything.
@field pub fn pages.number(self: &pages) -> u64;
@field pub fn pages.len(self: &pages) -> usize
    ensures result >= 4096 && result == self.count * size();
pub fn pages.bytes(self: &mut? pages) -> &mut? []u8 from self ensures result.len == self.len;
/// Another type takes `decode`.
pub fn pages.as_slice[T: wire + any_bits](self: &mut? pages) -> &mut? []T from self
    requires size_of::[T]() > 0
    ensures result.len == self.len / size_of::[T]();
pub fn pages.as_layout[L: wire + any_bits](self: &mut? pages) -> &mut? L from self
    requires size_of::[L]() <= self.len;
pub fn pages.write(self: &mut pages, offset: usize, bytes: &[]u8)
    requires offset + bytes.len <= self.len
    costs 16 * bytes.len;
/// One object of several owners, at addresses side by side: ordinary memory of the program, no page memory. Its `free`
/// takes the addresses away: `uses wait confirmation costs 800 + 240 * parts.len + 400 * cpu.count()`.
pub fn map_joined(parts: own[[]own[pages]]) -> own[[]u8, .mapped] else Rejected[own[[]own[pages]]]
    uses allocate
    costs 800 + 240 * parts.len;
pub fn pages.split(self: own[pages], count: usize) -> (left: own[pages], right: own[pages])
    requires count > 0 && count < self.count
    ensures result.left.count == count && result.right.count == old(self.count) - count;
```

### 10.5 Loans

`lend x to y for r` gives memory to someone else for a time, in its place: it never copies. `x` is an owner of whole
pages, `own[pages]` or `own[T, pages]` [`memory-kind`]; it moves into the loan. The value has the type `lent[T, Y, r]`
and is linear. A device `own[device[L]]` whose registers fill whole pages is lent to a space or guest in the same way:
who runs there drives it.

```gabbro
layout Port { go: register[u32, .starts] at 0; }

interface Office {
    declare printer: device[Port];
    declare scanner: device[Port];
}

declare office: platform[Office];

fn print(p: own[pages]) -> own[pages] else Quarantined {
    let loan = lend p to office.printer for .read else return p;
    look_at(&loan);
    return loan.take_back()?;
}

fn look_at(p: &pages) { }

fn use_what_is_lent(p: own[pages]) -> own[pages] else Quarantined {
    let loan = lend p to office.printer for .read else return p;
    look_at(&p); // refused [used-after-move]: p is the loan now
    return loan.take_back()?;
}

fn write_what_is_read(p: own[pages]) -> own[pages] else Quarantined {
    let mut loan = lend p to office.printer for .read else return p;
    fill(&mut loan); // refused [type-mismatch]: the printer still reads
    return loan.take_back()?;
}

fn fill(p: &mut pages) { }

fn forget(p: own[pages]) {
    let loan = lend p to office.printer for .read
    else { return p.free(); } // refused [value-leaked]
}

fn mix_up(p: own[pages]) -> own[pages] else Quarantined {
    let loan = lend p to office.printer for .read else return p;
    return scanned(loan)?; // refused [type-mismatch]: a loan names its holder
}

fn scanned(loan: lent[pages, office.scanner, .read]) -> own[pages] else Quarantined {
    return loan.take_back()?;
}
```

| `y` | `Y` | Meaning |
|---|---|---|
| a device or accelerator | its name, declared or local (section 17.1) | the device may access the memory (sections 17.2, 19.4) |
| `s[a]` for a space `s` | `space` | the memory is mapped at address `a` (section 16.2) |
| `g[a]` for a guest `g` | `guest` | the guest sees it at `a` (section 18.1) |

| `r` | The holder may | The program meanwhile |
|---|---|---|
| `.read` | read | may read: `&loan` is a `&T` |
| `.watched` | read | may read and write: `&mut loan` is a `&mut T`, and the holder sees each store at some time |
| `.write`, `.read_write` | write; read and write | nothing; in a space or guest it is the mapped code that uses it |
| `.execute` | read and execute | may read |
| `.shared` | read and write at any time | may store: `&mut loan` is a `&mut shared.exposed[T]`, which is read as section 12.2 says |

- `loan.address(offset, n)` lies inside the loan by its `requires`. Its type `device_address[Y, r, n]` stands in the
  layouts and registers of the device, and nothing else can be stored there [`type-mismatch`]. Where a device reads the
  length from another field, both are one field of type `device_part[Y, r]`, whose braces place `address` and `length`,
  so they cannot disagree. A field for `.read` accepts a loan for `.read_write`, a shorter field a longer part. An
  address is built by a loan and by nothing else: a layout with one is not `wire`, so no bytes become one by `decode`,
  `as_layout` or `copy_in`, and in memory to which its holder can write a field with one is stored and never loaded
  [`shared-access`].
- `loan.take_back()` ends the right as the table below says, and caches are maintained where the holder does not see
  them. The length stays; what was lent for writing has unknown contents. `T` keeps its type if it is `wire` and
  `any_bits`, else such memory returns as `pages`, `offsets` as `[]u32` (section 19.8), and an `appender` as itself, a
  count above its length as the length.
- Where a loan is while work of an accelerator uses it, and what a `wait` that fails leaves, says a table in section
  19.3.
- Before a `lend` for `.execute` returns, caches are cleaned and every processor that may run there fetches anew.
- What was stored before the `lend` is visible to the holder, what he stored is visible after `take_back`. While a loan
  for `.shared` or `.watched` lives, both sides access it, and the order towards a device is section 17.2.
- A holder that does not see the caches of the processor (no `.device_coherent`) gets memory for `.shared` and
  `.watched` past the caches (section 16.11); else caches are cleaned at `lend` and invalidated at `take_back`.
- Memory without contents, `own[unwritten[T], pages]` or `own[unwritten[pages]]`, is lent only for `.write`; the loan is
  `lent[[]T, Y, .write]` or `lent[pages, Y, .write]`, since the holder writes it.
- `loan.allow::[S]()` changes the right in place. Only a space or guest gets a wider one, and none gets `.execute`
  [`type-mismatch`]. A processor that still keeps a narrower right forgets it at the fault and repeats the access; from
  a holder that writes, a narrower one is taken like the loan itself, so this can fail too.
- `lend` fails when the translation of the holder has no room, or for a wrong place; the error has `x` as `value`.
- `let mut r = loans.batch::[64, pages, nic, .write]();`, `r.add(loan)` for each, then `for p in r.finish() { ... }`
  ends up to 64 loans to one holder with one invalidation. The loop gets an `optional[own[T]]` for each, `none` in
  quarantine.
- A right that is known only at run time, `for wanted`, gives `lent[T, Y, .any]`, whose `right()` can be asked. A field
  for `.any` accepts a loan for every right: the command beside it says what the device does.
- **Several owners.** `memory.allocate(common.new(value))` makes an object with a count of its owners, and
  `into_common()` one of an owner of pages or of a loan for `.read_write`. `x.another()` gives one owner more.
  `x.free()` ends one, and the last frees the object; `x.leave()` ends one, and gives the last the object back, so it
  may own what has to be ended itself; `x.only()` gives it back only if no other is left. `another` and the end of an
  owner cost one atomic operation on a line that all owners write, everything else nothing. Nobody writes what is
  common, so `&x` is a `&T`; what changes in it is `locked` or `atomic`. A record that could come to own itself this
  way, with a `common` and such a cell on the way round, would never end and is refused [`declaration-cycle`]. A loan of
  common memory for `.read` has `another` too, so several pieces of work, spaces or devices use one object at once. Only
  `common[pages]` can also be lent to spaces for writing, and is read by copies, `x.read(...)`.
- `loan.len` is the length in elements for a slice and in bytes else. What the clauses know of the length, the extents
  and the device of a loan stays known when it changes its form: `allow`, `another`, `into_common`, a ticket. While
  nobody may write it, in a loan for `.read` or `.execute`, this holds for the contents too, before and after.

**Who ends a right.** Inside the program the types do: no name outlives what it names. A holder outside keeps numbers
that no type reaches, addresses in its registers, in descriptors, in its own memory. So something must stop him:

| Holder | Kept to its loans by | `take_back` waits for | What he still has afterwards |
|---|---|---|---|
| a space, a guest | the translation of the processors | every processor that ran it | addresses that fault, or reach what is lent to the same holder |
| a device or accelerator behind a translation unit, also one that translates by a space | the unit | the unit | the same |
| a device or accelerator that a hosted program reaches through its system | the system, where its description promises `.lend_in_place(y)` | the system | the same |
| a device that no unit stands before (17.1), a party, the system itself | nothing | - | everything he ever got |

1. *Who cannot be stopped gets no memory of the program*, so `own[T, pages]` means in every program that nobody else
   reaches the memory. A `lend` to a holder of the last row could only copy, and it is refused: every `lend` to a device
   rests on the capability `.lend_in_place(y)` [`capability-missing`]. Such a holder has memory of his own for the whole
   run, his *room*. `loans.room::[y](n)` gives pages of it as a loan for `.shared`; the program copies in and out by
   `shared.copy_in` and `copy_out`, whose cost is written there. Its `take_back` is refused [`capability-missing`]; its
   `free` gives the pages back to the room, and nobody else ever gets them.
2. *One place is under one value.* What is lent is reached in no other way: a table gives out no entry of a loan
   (section 16.2).
3. *Taking away can fail.* What takes a right from a holder outside, or a part of it, returns when he has confirmed. How
   long a processor or a unit takes for that at most is a duration row of the target, a system answers in its call. Who
   needs longer is broken: the loan is `Quarantined`, and nothing is reused while an access may arrive.
4. *A number is no address.* Which registers of a device and which arguments of the system or the firmware are addresses
   says the platform (sections 12.5, 17.1), and there the program has a loan or a `device_address`.

A driver for both kinds of boards asks. The other branch is no part of the image:

```gabbro
layout Sender {
    buffer: register[device_address[wire_board.sender, .read, 2048], .write] at 0x00;
    go: register[u32, .starts] at 0x08;
}

interface WireBoard { declare sender: device[Sender]; }

declare wire_board: platform[WireBoard];

when target.has(.lend_in_place(wire_board.sender)) {
    type Outgoing = lent[pages, wire_board.sender, .read];

    fn outgoing(p: own[pages]) -> Outgoing else Failed {
        defer else p.free();
        return lend p to wire_board.sender for .read?;
    }
} else {
    type Outgoing = lent[pages, wire_board.sender, .shared];

    fn outgoing(p: own[pages]) -> Outgoing else Failed {
        defer p.free();
        let mut copy = loans.room::[wire_board.sender](p.count)?;
        shared.copy_out(p.bytes(), &mut copy.bytes_mut()[0 ..< p.len]);
        copy.before_device();
        return copy;
    }
}

fn send(p: own[pages]) -> Outgoing else Failed {
    let loan = outgoing(p)?;
    wire_board.sender.buffer.write(loan.address(0, 2048));
    wire_board.sender.go.start(1);
    return loan;
}
```

**One rule for waiting and cost.** `lend`, `take_back`, `free`, `split` and `allow` of a loan and `finish` of a batch
take at most `1600 + 240 * p + 16 * b + 400 * c` steps for `n` bytes. `p` is the number of pages, `n / pages.size()`
rounded up. `b` is `n` where caches are maintained, which is for a device without `.device_coherent` and for `.execute`;
else 0. `c` is `cpu.count()` where every processor has to confirm: where a space or guest loses a right or `split` cuts
a large page of one, and at a `lend` for `.execute`; else 0. A batch counts `c` once. The time until a unit has
confirmed is no step of the processor, like every wait. All of them but a `lend` for another right than `.execute` have
`wait confirmation` in their `uses`, whoever the holder is, so a function that is generic in it says the same.

```gabbro
// gabbro/core.gab, continued
pub union right { read; watched; write; read_write; execute; shared; any; }
@field pub fn lent.len(self: &Self) -> usize;
@ends pub fn lent.take_back(self: Self) -> own[T, pages] else Quarantined;
@ends pub fn lent.free(self: Self);  // Ends both; memory whose holder does not confirm stays in quarantine
/// The address for the holder of the `count` bytes from `offset`.
pub fn lent.address[N: usize](self: &Self, offset: usize, count: usize) -> device_address[Y, R, N]
    requires offset + count <= self.len && count >= N;
pub fn lent.part(self: &Self, offset: usize, count: usize) -> device_part[Y, R]
    requires offset + count <= self.len;
/// Into a field of a layout, with the ordinary fields in its braces, `slot.data.write(loan.part(0, n), last: true)`.
/// One that is not named is 0.
pub fn device_address.write(self: &mut Self, value: Self);
pub fn device_part.write(self: &mut Self, value: Self);
/// All stores so far come before every later access to the device, in a loan to one for `.shared` or `.watched` (17.2).
pub fn lent.before_device(self: &Self);
/// All stores into the loan so far come before every later load from it, as the device sees them.
pub fn lent.before_reading(self: &Self);
/// The type of the memory from now on, one that may have atomics (section 11.3) and addresses.
pub fn lent.typed[L: any_bits](self: lent[pages, Y, .shared]) -> lent[L, Y, .shared]
    requires size_of::[L]() <= self.len;
/// The same for a page that several spaces share, such as the clock of a kernel that every program reads.
pub fn lent.typed_common[L: any_bits](self: lent[common[pages], Y, .shared]) -> lent[common[L], Y, .shared]
    requires size_of::[L]() <= self.len;
@ends pub fn lent.allow[S: right](self: Self) -> lent[T, Y, S] else Quarantined;
pub fn lent.right(self: &lent[T, Y, .any]) -> right;
/// Two loans, of the first `count` elements and of the others, at a boundary of a page.
pub fn lent.split(self: Self, count: usize) -> (left: Self, right: Self)
    requires count < self.len && count * size_of::[T]() % pages.size() == 0
    ensures result.left.len == count && result.right.len == old(self.len) - count;
pub fn lent.join(a: Self, b: Self) -> Self else Apart[Self]
    ensures result.len == old(a.len) + old(b.len);
pub fn own.into_common(self: own[T, pages]) -> own[common[T], pages];
pub fn common.new(value: T) -> Self;
@fresh pub fn own.another[U: type](self: &own[common[U], H]) -> own[common[U], H];
pub fn own.only[U: type](self: own[common[U], H]) -> own[U, H] else Rejected[own[common[U], H]];
pub fn own.leave[U: type](self: own[common[U], H]) -> optional[own[U, H]];
@ends pub fn lent.into_common(self: lent[T, Y, .read_write]) -> lent[common[T], Y, .read] else Quarantined;
@fresh pub fn lent.another[U: type](self: &lent[common[U], Y, .read]) -> lent[common[U], Y, .read];
/// What the hardware or its emulation recorded of a loan to a space or guest since `clear_usage`. An access is recorded
/// for certain only after a `refresh` of the holder that follows the clearing, one for any number of loans.
pub fn lent.usage[Y: mapping](self: &lent[T, Y, .read_write]) -> Usage;
pub fn lent.clear_usage[Y: mapping](self: &lent[T, Y, .read_write]);
pub record Usage { pub accessed: bool; pub written: bool; }
// gabbro/loans.gab
@fresh pub fn batch[N: usize, T: type, Y: holder, R: right]() -> batch_of[N, T, Y, R]
    ensures result.len == 0;
pub fn batch_of.add(self: &mut Self, loan: lent[T, Y, R])
    requires self.len < N
    ensures self.len == old(self.len) + 1;
@field pub fn batch_of.len(self: &Self) -> usize;
pub fn batch_of.finish(self: Self) -> drain[optional[own[T]]];
/// Pages that `Y` has for the whole run, for a holder that nothing stops; all zero, or what he left there.
@fresh pub fn room[Y: holder](count: usize) -> lent[pages, Y, .shared] else OutOfMemory
    requires count > 0
    ensures result.len == count * pages.size()
    uses allocate
    costs 1600 + 240 * count;
```

### 10.6 Durable memory

A static of type `durable[T]` keeps its contents over a crash.

```gabbro
layout Journal {
    committed: u64 at 0;
    entries: [512]u64 at 64;
    invariant committed <= 512;
}

static journal: durable[Journal] = durable.region(name: "journal", version: 1);

pub fn append(value: u64) else JournalFull uses lock journal, wait {
    with j = journal.lock() {
        let n = j.committed;
        if n == 512 { fail JournalFull(); }
        j.entries[n] = value;
        journal.persist(&j.entries[n]);
        j.committed = n + 1;
        journal.persist(&j.committed);
    }
}

pub record JournalFull;
```

A crash can come between any two steps. The contents that remain are, for every word, the last persisted value or a
later one. The invariant of `T` holds for each of these contents, decided at every store and `persist`; `persist` is
ordered: what follows is not durable before it, so every store lies in the part that the next `persist` under the same
guard names, or in one that a `write_back` after the store named [`crash-unsafe`]; several parts cost one wait. Without
the first `persist` above, `committed` could count an entry not kept. A word is indivisible (`.persist_atomic`).

After a crash every `on start` entry begins again and reads the durable contents under the invariant. At the first start
the region is zero, which satisfies the invariant or is refused [`crash-unsafe`]. The contents are a layout, so a
program compiled again finds every field where the old one wrote it [`outside-type`]. A region is guarded like a
`locked` value; it is never lent, shared or mapped for another party [`memory-kind`]. A file or block device is not
durable memory but a party: after a crash the program learns by reading what is there; nothing says that a write whose
answer came was kept, unless a later flush was answered, nor that a sector is whole.
[storage/log.gab](../examples/language/storage/log.gab) is built on that.

```gabbro
// gabbro/core.gab, continued
/// A name stands at one region of the program [`made-twice`].
pub fn durable.region(name: &[]u8, version: u32) -> Self;
/// `F` turns the contents of an older version into this one; after any crash either of them is present.
pub fn durable.region_from[F: later](name: &[]u8, version: u32, first: F) -> Self;
@guard pub fn durable.lock(self: &Self) -> &mut L from self uses wait;
/// Begins to keep `part` as it is now, durable at the next `persist`.
pub fn durable.write_back[T: plain](self: &Self, part: &T) costs 16 * size_of::[T]();
/// What follows is not durable before `part`, a place inside the region.
pub fn durable.persist[T: plain](self: &Self, part: &T) costs 400 + 16 * size_of::[T]();
```

### 10.7 Linked data

Which form objects take that point to one another follows from who ends them:

| The objects | Form | What a record keeps |
|---|---|---|
| each is held by one other: a list, a tree whose parts are cut off and moved | owners | `optional[own[Node]]` |
| are made one after another and end together: a syntax tree, a graph, all that one request needs | `arena[T]` (section 10.2) | `item[T]`, tested at each use |
| come and go one by one while others point to them | `pool[T, N]` (section 10.3), or `Slots[T]` of `std.slots` made at run time | `handle[P]` or `Name`, tested at each use |
| are used by several contexts, and end with the last one | `own[common[T]]` (section 10.5), with a count | `own[common[T]]` |

**Owners.** In clauses `objects_of(x)` is the number of owned objects that hang on `x`, and `depth_of(x)` the length of
the longest way through owners. Both are 0 for `.none` and smaller for a part than for the whole, so they are measures:
a loop goes down with a borrow that moves forward, `decreases objects_of(*here)`, and a recursion over the parts has
`decreases depth_of(*tree)`, with a limit in its `requires`, since a tree may be as deep as it has nodes. `x.free_all()`
frees an owner and everything that hangs on it, one object after another and without a stack.

```gabbro
record Node {
    key: u64;
    left: optional[own[Node]];
    right: optional[own[Node]];
}

fn insert(root: &mut optional[own[Node]], key: u64) else OutOfMemory {
    let mut here = root;
    loop decreases objects_of(*here) {
        match here {
            .some(node) => {
                if key < node.key { here = &mut node.left; } else { here = &mut node.right; }
            }
            .none => break;
        }
    }
    let fresh = memory.allocate(Node(key, left: .none, right: .none)) else fail OutOfMemory();
    *here = .some(fresh);
}

fn sum(tree: &optional[own[Node]], deepest: usize) -> u64 else Outside
    requires deepest <= 64
    decreases deepest
{
    match tree {
        .none => return 0;
        .some(node) => {
            if deepest == 0 { fail Outside(); }
            return node.key +% sum(&node.left, deepest - 1)? +% sum(&node.right, deepest - 1)?;
        }
    }
}
```

The nodes lie side by side in the pages that the heap has cut (section 10.1). Another heap changes no line of the tree.

**Items.** In an arena a part is a plain value, so a union or record holds as many as it likes, `item[[]T]` for a list
of unknown length among them, and copying the tree is copying its array. A node is added after its parts; so the part
has the smaller `index`, which one function shows by a comparison and which then is the measure.
[tools/formula.gab](../examples/language/tools/formula.gab) reads, computes and prints a formula in this way:

```gabbro
// tools/formula.gab, excerpt
pub union Formula {
    number(u64);
    pair(operation: Operation, left: item[Formula], right: item[Formula]);
}

fn before(tree: &arena[Formula], part: item[Formula], whole: item[Formula]) -> item[Formula] else Failed
    ensures tree.index(result) < tree.index(whole)
{
    if tree.index(part) >= tree.index(whole) { fail Failed(); }
    return part;
}

// ... in the `match` of value_of
        .pair(operation, left, right) => {
            let a = value_of(tree, before(tree, *left, at)?)?;
            let b = value_of(tree, before(tree, *right, at)?)?;
```

The recursion is right here because a formula has a largest size. A tree without one is walked by `std.trees`: its list
of open objects lies in the domain and has room for the whole arena from the beginning, so `trees.create` is the only
place that can fail, and an object that two others name is told as `.again` and never walked twice:

```gabbro
use gabbro.memory.arena, gabbro.memory.item, std.trees, std.trees.Branches;

record Folder { size: u64; inside: optional[item[Folder]]; beside: optional[item[Folder]]; }

implement Branches for Folder {
    fn branch(self: &Self, n: usize) -> item[Self] else Empty {
        let place = match n {
            0 => self.inside;
            1 => self.beside;
            _ => .none;
        }
        let .some(below) = place else fail Empty();
        return below;
    }
}

fn total(tree: &arena[Folder], root: item[Folder]) -> u64 else Failed uses allocate {
    let mut sum: u64 = 0;
    let mut way = trees.create(tree, root)?;
    defer way.free();
    for step in way.steps() {
        if let .enter(at) = step { sum = (sum +? tree.get(at)?.size)?; }
    }
    return sum;
}
```

```gabbro
// gabbro/core.gab, continued
/// Frees an owner and all owners that it holds, those in `published` cells too. Everything else in them
/// is `plain` [`value-leaked`].
@ends pub fn own.free_all(self: Self) costs 1600 * objects_of(self);
```

## 11. Concurrency

### 11.1 Entries and contexts

A function with an `on` clause is an *entry*. It is started, not called [`entry-called`].

| Clause | Starts |
|---|---|
| `on start(domain: d)`, `on start`; also `stack: s`, `endless: true` | when the program starts, and again after a crash; of a hosted program it may return a `u8`, the status that its caller sees, of several the largest |
| `on worker(domain: d)`, `on worker`; also `count: n`, `stack: s`, `endless: true` | by `f.start(args)`, at most `n` at once, any number of times one after another |
| `on test`; also `domain: d`, `stack: s` | when the tests of a program are run, `gabbro test`; no image for use contains it. It has no parameters. Failed is the one that returns `false`, fails, crashes or has not ended after a minute |
| `on task` | as a task of a pool of workers (section 11.9) |
| `on interrupt(...)`, `on exception(...)`, `on arrival(...)` | by the processor (section 16) |
| `on grid(...)`, `on batch`, `on vertices(...)`, `on fragments` | by a dispatch on an accelerator (sections 19, 20) |

A clause holds for all values, and a test shows that the program means what its reader expects. Each test starts anew,
with its statics and memory as at the start of the program, and none runs beside another. The report of one that failed
names the `return`, the `fail` or the `?` by which it ended and the error. A module without a domain, such as a library
or a driver, has its tests in one of their own with 16 MiB:

```gabbro
use std.text;

declare app: domain(memory: 8 * MiB);

fn reads_numbers() -> bool on test { return (text.read_integer::[u64]("17") else 0) == 17; }
```

In a module that declares exactly one domain, the entries and pools without `domain:` belong to it; elsewhere all but
tests name theirs [`declaration-argument`]. `f.start(args)` starts a worker; a refused start returns the arguments in
the error, `NotStarted`. `s.wait()` waits for the end and returns the result, or fails as `f` does (order of joins:
section 11.2). A `started` is waited for, or given up with `s.detach()`, which only a task and a worker declared
`endless: true` allow [`value-leaked`].

```gabbro
declare app: domain(memory: 8 * MiB);

fn count_all(xs: own[[]u64]) -> u64 on worker(count: 4) {
    let mut n: u64 = 0;
    for x in &xs { n +%= bits.count_ones(*x) as u64; }
    xs.free();
    return n;
}

pub fn run(xs: own[[]u64]) -> u64 uses join count_all, wait {
    let job = count_all.start(xs) else {
        xs.free();
        return 0;
    }
    return job.wait();
}
```

**How many contexts.** `count:` is a number of the program text. Without it an entry runs as often at once as the
`memory` of its domain allows: a start takes the stack and the state of the context from there, so the domain is the
bound that the checker uses, and one start too many is refused like every other, `NotStarted`. How many a program starts
it decides while it runs, `for _ in 0 ..< cpu.available()`. An entry without `count:` counts as several contexts
wherever the rules ask for one, as for a device.

**Stacks.** The need of an entry or a pool is known: the deepest way of calls in the entry, in each task and in each
pass that runs there (section 7.5). Without `stack:` a context gets exactly that; `stack: n` states a limit that the
need must keep [`stack-too-small`]. There is no guard page and no growth, since no program uses more. The first context
of a hosted program is no exception: what the system gives it as a stack has a size that nobody states, so it takes its
own from the `memory` of its domain, before anything else runs.

**Contexts without a stack.** With `stack: 0`, at an entry or a pool, every call is put in place, so what a context
keeps is its registers and a frame of a few dozen or hundred bytes, whose size is known when the program is built. The
frames of all `count:` contexts lie in the image; so `count:` is stated here, and no start is refused for memory.
Recursion and calls through a function value or a `dyn` have no place to go back to: `stack-too-small`, with the call.
The code grows, since a function stands wherever it is called. An interrupt uses the stack of the processor (section
16.3), a call of the system the system's own; a hosted program has no signals (section 12.5).

| | A worker takes at least | With `stack: 0` |
|---|---|---|
| under a system | its stack in whole pages, 4 KiB on most, beside what the system keeps for a thread, about 20 KiB on Linux; a start costs two calls of the system | the frame, and one call |
| in a kernel | `cpu.execution_size()` bytes, 200 to 3000, and its stack | the frame |
| on an accelerator | a lane has no stack at all | the same |

Three levels follow, from the least to the most: a *task* where many activities wait (11.9), it holds no processor and
no stack; a context with `stack: 0` where many short jobs or one watching loop run in parallel with the rest, or where
there is no memory yet, as at the start of a processor (16.1); a *worker* for everything else. The registers of all
three pass through memory of the kernel when the processor is taken away, so `stack: 0` is no protection for a secret.

```gabbro
use std.queue.Shared;

declare app: domain(memory: 8 * MiB);

static requests: Shared[u64, 256] = Shared.new();
static answered: atomic[u64] = atomic.new(0);

/// Waits for work without sleeping, for answers within a microsecond.
fn watch() on worker(count: 2, stack: 0, endless: true) {
    loop {
        let request = requests.pop() else {
            cpu.relax();
            continue;
        }
        answered.add(request & 1, .relaxed);
    }
}
```

An owner passed to `start` moves to the new context, and no borrow goes there (section 7.3), except inside `with t =
parallel.scope() { ... }`, where `f.spawn(t, args)` takes borrows and the block ends after all jobs. Nobody waits for a
single one, so such an `f` has no result and no `else` in its header [`type-mismatch`]: it writes what it found, also
that it failed, through a `&mut` argument. A loop may start several jobs, `for k in 0 ..< found.len { count.spawn(t, xs,
&mut found[k]) else { } }`: whether two passes lend one place is decided as in section 9.4, for two starts of one pass
as for the arguments of one call [`borrow-conflict`].

A `static` is a constant value, has one of the types below, which carry their own rule for sharing, or is an array or
record of such [`unshared-static`]. There is no plain mutable global.

```gabbro
// gabbro/core.gab, continued
@ends pub fn started.wait(self: Self) -> result_of[F] uses join F, wait;  // Fails as `F` does
@ends pub fn started.detach(self: Self);  // Nobody learns how it ended; its result and its error hold nothing linear
```

### 11.2 Locks

The type of a lock says what a context does while it waits, and what it may do while it holds.

| Type | Waiting | While held | `uses` | Fits |
|---|---|---|---|---|
| `locked[T]`, short for `locked[T, .inside]` | the context sleeps, also for a condition | may allocate, may take further locks; it can be preempted; no `wait event` | `lock L`, `wait` | threads |
| `locked[T, .outside]` | sleeps, until a deadline only | the same, and may wait for a device or party | `lock L`, `wait` | a device that serves one request at a time |
| `locked[T, .readers]` | sleeps | the same; many readers with `&T` or one writer | `lock L` or `shared L`, `wait` | threads |
| `locked[T, .thread]` | the processor spins | preemption is off; no wait, no sleeping lock | `lock L` | short sections of threads |
| `locked[T, .interrupt]` | spins | interrupts of this processor are off; no wait, no sleeping lock | `lock L` | data shared with interrupt entries |
| `locked[T, .unmaskable]` | nobody waits: `try_lock` enters or fails at once, and `lock()` does not exist, also not behind a parameter | as before, and no lock but others of this level | `lock L` | data shared with unmaskable and exception entries |

The guard is the data: `with q = queue.lock() { q.head += 1; }`. A function that must run under the lock takes `&mut T`.

One order, and three programs that are refused in the line where the wait would begin:

```gabbro
static account: locked[u64] = locked.new(0);
static beats: locked[u64, .interrupt] after account = locked.new(0);

pub fn right_order() uses lock account, lock beats, wait {
    with t = account.lock() { with n = beats.lock() { *t +|= *n; } }
}

pub fn wrong_order() uses lock account, lock beats, wait {
    with n = beats.lock() {
        with t = account.lock() { *t +|= *n; } // refused [wait-misplaced]: beats would wait for a sleeper
    }
}

pub fn pause(until: deadline) uses lock account, wait event {
    with n = account.lock() { time.sleep_until(until); } // refused [wait-misplaced]: nobody knows how long
}

fn count() on interrupt(line: .timer, priority: 1) {
    with n = beats.lock() { *n +|= 1; }
    with t = account.lock() { *t +|= 1; } // refused [wait-misplaced]: the holder may be the thread it interrupted
}
```

**What the type decides.** A `locked` value cannot be taken while a spinning lock is held or preemption or interrupts
are off, nor in an interrupt entry, which neither waits nor switches [`wait-misplaced`] and takes only `locked[T,
.interrupt]` and `locked[T, .unmaskable]`. An unmaskable entry, and `on exception`, comes where the code it interrupts
may hold any lock, so it takes only the last kind, which has no `lock()` and needs no `after`, since nobody ever waits
for it. All this is refused with [`interrupt-deadlock`]. To allocate and to free is a call like any other: it is allowed
where the provider of the heap takes no other locks than these, as that of the library, and its `costs` count for the
bound of the handler.

**Guards and others who run.** No guard is held where its context goes away or gives the processor to another one: at a
wait of a task, at a switch, at a call that never returns, in a loop that may run for ever; and what `per_context` or
`per_cpu` gives, at no wait at all. Only a `quiet` stays, at a switch the one that it takes, and the guards of sleeping
locks stay at a wait of the table below that allows them, in a task too.

**Kinds of waiting.** This table has all of them. Holding something else than it says is refused [`wait-misplaced`].

| Waits for | `uses` | Ended by | May be held |
|---|---|---|---|
| a spinning lock | `lock L` | the holder, after a bounded number of steps | spinning locks before `L`, `cpu.quiet`; under one of level `.interrupt` only others of that level [`interrupt-deadlock`] |
| a sleeping lock, readers (`reclaim`) | `wait` | the holder, who waits only for later locks or until a deadline | sleeping locks before it |
| the passes of a loop `on` a pool | `wait` | its workers, and the context itself for parts that none began | sleeping locks that no pass takes |
| the end of `F`, or of the first of several, `tasks.next` | `join F`, `wait` | `F`, which ends; one declared `endless` is waited for by an entry that is so itself [`deadline-missing`] | sleeping locks that `F` does not take; for an `endless` one as in the last row |
| who has to let go, until he has confirmed: the end of a loan or a part of its right, `invalidate` of `translation`, a loan for `.execute`, `code.publish` | `wait confirmation` | every other processor, at its next instruction with interrupts on; the translation unit or the system, for a device; each within its duration row | sleeping locks; no spinning lock, no `cpu.quiet` |
| an answer, a message, a condition, a deadline, an interrupt, a call of the system, a user program or guest | `wait event` | somebody the program does not control, or a deadline | no lock but `locked[T, .outside]` |

Two shapes write all of them. `x.wait(until: t)` ends the right `x` and gives what it stands for; where nothing outside
is involved the deadline is missing, `started.wait()`. What stays is asked with a twin, `lock()` and `lock_until(t)`,
`read()` and `read_until(t)`, `done()` and `done_until(t)`.

`locked[T, .outside]` has no `lock()`: whoever wants it states with `lock_until(t)` how long the holder's wait may delay
him. In a hosted program both levels of a spinning lock are the same: the system may take the processor from the holder,
so who waits sleeps after some turns until the lock is free. A processor with interrupts off confirms nothing, and one
that spins for a lock may have them off; therefore an entry of a table is taken under the lock and its `stale` ended
after it.

**Order.** `static b: locked[B] after a = ...;` allows `b` to be taken while `a` is held. A lock in a record says it at
its field and is named by it, for every object: `pages: locked[Pages] after Node.size;`, and the lock of a static may
stand `after Node.pages`. Taking a lock while holding one that is not before it is refused [`lock-order`], also by a
call, and so is a cycle of `after`. Two locks of one name are in one array, taken in ascending index order, decided, or
all together by `locks.all(&shards)`, or in two objects, taken by `locks.both(&x.size, &y.size)`, which fails if they
are one. A borrow has no name of its own here: behind `let l = &x.size;` the lock is `Node.size`, and one that may be
one of several counts as each of them. A lock in a container has the name of the place where the container lies, so
`self.parts.items()[i].lock()` is a lock of `self.parts`, as `self.parts[i].lock()` of an array is.

**Joins** belong to the same order. `join F` counts as taking every lock that `F` uses and joining all that `F` joins,
also when the `started[F]` comes out of a queue or a record, since the type names `F`. So no join stands under a lock
that `F` may take, and the graph of who joins whom has no cycle [`lock-order`]. An entry that starts and joins itself
divides its work with `parallel.scope`, whose jobs are nested. The same holds for a task.

**Why nothing stands still.** The holder of a spinning lock is not interrupted by an entry that wants it and not
switched away: an entry gets the interrupted thread as a value only when it holds none (section 16.3). It does not wait,
and has a bound of steps; waiters are served in the order of arrival. The holder of a sleeping lock waits only for locks
later in the order or until a deadline, and is resumed by the scheduler; one that is Gabbro code is obliged to that by
the clauses of `thread.Scheduler` (section 16.5). So no circle of contexts, processors and scheduler waits.

**Hold time.** The number of steps under a spinning lock is bounded, inferred, and at most the `hold_steps` of the
policy [`hold-too-long`]. A thread that needs a device for longer than a deadline can bound keeps the *state* of the
device under the lock, not the lock: it sets `d.busy` in one `with`, waits, and clears it in a second. So a driver that
waits for each byte it prints is used by threads, or without a lock, and not under a spinning one.

**Conditions.** `lock_when(p, until: t)` of a `locked` value waits until the predicate holds and enters with the lock
held. It has a deadline, because no local rule decides that another context will make the predicate true
[`deadline-missing`]. No wake-up is lost and nobody sleeps past a change that should wake him: the lock keeps the list
of those who wait so, the highest priority first and then the longest wait, and with each whether he has looked since
the last change. *Every* way out of the lock ends with one step under it: it wakes the first in the list who has not
looked, if he is not on his way yet. That holds for a block that ends or is left, for a predicate that does not hold,
and for one whose time is over or whose task is stopped, since he takes the lock once more to leave the list. So a
wake-up is never something that one context has to carry on: who is slow delays those behind him, by his priority, and
who gives up passes it on. No context disappears in between, because nobody ends one from outside; a crash ends the
domain with the lock and all who wait.

```gabbro
const CAPACITY: usize = 16;

record Queue {
    items: [CAPACITY]u64;
    head: usize in 0 ..< CAPACITY;
    count: usize in 0 ..= CAPACITY;
}

static queue: locked[Queue] = locked.new(Queue(items: [0; CAPACITY], head: 0, count: 0));

pub fn put(value: u64, until: deadline) else Timeout uses lock queue, wait event {
    with q = queue.lock_when(|q| q.count < CAPACITY, until)? {
        q.items[(q.head + q.count) % CAPACITY] = value;
        q.count += 1;
    }
}
```

```gabbro
// gabbro/core.gab, continued
pub union lock_use { inside; outside; readers; thread; interrupt; unmaskable; }
pub fn locked.new(value: T) -> Self;
/// For who has `&mut` to the lock itself, so that nobody else reaches it: no guard, no lock.
pub fn locked.contents(self: &mut Self) -> &mut T from self;
pub fn locked.into_contents(self: Self) -> T;  // Ends the lock
@guard pub fn locked.lock(self: &locked[T, .inside]) -> &mut T from self uses wait;
@guard pub fn locked.lock(self: &locked[T, .thread]) -> &mut T from self;  // And for `.interrupt`
/// Neither sleeps nor spins. All that a lock for `.unmaskable` has.
@guard pub fn locked.try_lock(self: &Self) -> &mut T from self else Busy;
@guard pub fn locked.lock_until(self: &Self, until: deadline) -> &mut T from self else Timeout
    uses wait;
@guard pub fn locked.write(self: &locked[T, .readers]) -> &mut T from self uses wait;  // also: write_until
@guard pub fn locked.read(self: &locked[T, .readers]) -> &T from self uses wait;
@guard pub fn locked.read_until(self: &locked[T, .readers], until: deadline) -> &T from self else Timeout
    uses wait;
/// Enters when `P` holds.
@guard pub fn locked.lock_when[P: predicate](self: &Self, ready: P, until: deadline) -> &mut T from self else Timeout
    ensures P(result)
    uses wait event
    costs 240 + costs_of::[P]();
// gabbro/locks.gab
/// All of an array at once, in ascending order of their index, however many they are.
@guard pub fn all[T: type, N: usize](xs: &[N]locked[T]) -> [N]&mut T from xs uses wait, lock xs;
pub record SameLock;
pub record Both[T: type] { pub first: &mut T; pub second: &mut T; }
@guard pub fn both[T: type](a: &locked[T], b: &locked[T]) -> Both[T] from a, b else SameLock
    uses wait, lock a, lock b;
```

### 11.3 Atomics

`atomic[T]` holds an integer, a float, `bool`, a small plain union, an optional handle, the address of a loan, or an
owner (section 11.4), if the target accesses it in one piece. The order of an operation is always written:

| Order | Meaning |
|---|---|
| `.relaxed` | the access is indivisible and orders nothing |
| `.acquire` | what the writer did before its release is visible after this load |
| `.release` | what was done before is visible to a load that acquires this store |
| `.acquire_release` | both, for operations that read and write |
| `.sequential` | additionally one order of all sequential accesses |

An order that the operation cannot have is refused [`order-invalid`]; a target that does not order `.sequential`
accesses refuses them [`capability-missing`]. A value can never justify itself: what a `.relaxed` operation has read is
settled before a later store that others may see without an order, one that is itself `.relaxed` or goes to a device or
to the outside. On weakly ordered processors a branch or an address that depends on the value has this effect, so most
programs pay nothing: a loop that tries again, a flag that is asked, an index that is used. Where neither stands in
between, the compiler adds a branch that is never taken, one for all loads before the store, and an accelerator waits
for the value (section 26.2). A store into plain memory needs none of this, since nobody reads it before an order that
also covers the load. With the capability `.atomic_double` an atomic holds two words as well, `atomic[[2]u64]`, for
`load` and `compare_exchange`. A loop that waits by loads is bounded (section 9.3), or uses `wait_while`. What an atomic
holds is known only where nobody else can change it: in a record that the function has behind `&mut` or as an `own`, if
it neither lends the record out nor names it in passes that run at the same time. Everywhere else a load may give any
value.

**One instruction.** Each of these operations accesses memory in one instruction and never repeats, so it ends after a
number of steps that nobody else changes. Every target has one for `load` and `store`, and for integers of 4 and 8 bytes
for `fetch_add`, `fetch_sub`, `swap`, single bits, and `add`, `sub`, `and`, `or`, `xor`, which give no value back. The
others are abilities:

| Ability | One instruction for |
|---|---|
| `.atomic_bits` | `fetch_and`, `fetch_or` and `fetch_xor` |
| `.atomic_min` | `min`, `max`, `fetch_min` and `fetch_max` |
| `.atomic_exchange` | `compare_exchange` |
| `.atomic_small` | what changes a place of 1 or 2 bytes, single bits aside |
| `.atomic_float` | `add`, `min`, `max` of floats, with `fetch_` and without |

Where one is missing the program says itself how often it tries, with `compare_exchange_weak` in a loop with a bound. It
exists on every target, for 4 and 8 bytes, and the language itself uses no other exchange. No loop is hidden behind an
operation of an atomic.

**A failed exchange** writes nothing and is a load. It has the reading half of the order that is written: `.acquire` for
`.acquire` and `.acquire_release`, `.sequential` for `.sequential`, `.relaxed` for the others. What it found can be an
old value like that of every load; the next try goes on with it and needs no load of its own.

**In the core.** `load`, `store` and `fence` are instructions of the core. All others are its one instruction `rmw`:
`fetch_sub` adds the negative number, `add` and its like leave out what comes back, `set_bit` and `clear_bit` are `or`
and `and` with one bit, whose value before is tested. Places of 16 bytes need the extension X4, floats X10, sleeping X7.

**One width.** What an atomic does while an access of another width touches a part of it, vendors leave open. So a place
that is atomic is accessed as a whole, at one width, for as long as the memory has its type [`atomic-width`]: it lies at
a multiple of its size, `T` is no `wire` where it contains an `atomic`, so `bytes_of`, `as_layout`, `as_slice` and
`copy_in` make no second view of it. Memory that comes as `pages`, as from a call of the system, gets such a type once,
by `loan.typed::[L]()`. Plain data that is not aligned is read and written in parts.

```gabbro
// gabbro/core.gab, continued
pub union order { relaxed; acquire; release; acquire_release; sequential; }
pub fn atomic.new(value: T) -> Self;
pub fn atomic.load(self: &Self, o: order) -> T;
pub fn atomic.store(self: &Self, value: T, o: order);
/// Writes `value` if it finds `expected`, bit for bit; else it fails with what it found.
pub fn atomic.compare_exchange(self: &Self, expected: T, value: T, o: order) else T
    ensures else !same_bits(error, expected);
/// May also fail without a reason, and then the error can be `expected`.
pub fn atomic.compare_exchange_weak(self: &Self, expected: T, value: T, o: order) else T;
/// The value before. Integers wrap. Floats have `add`, `min` and `max`; the result depends on the order of the
/// contexts; the order is one the program does not state, so float `add` and `fetch_add` keep it also under
/// `deterministic`, within no bound but the values the contexts write.
pub fn atomic.fetch_add(self: &Self, value: T, o: order) -> T;
// also: swap, fetch_sub, fetch_and, fetch_or, fetch_xor, fetch_min, fetch_max
/// The same step where nobody wants the value before: a shorter instruction, and on an accelerator no way back.
pub fn atomic.add(self: &Self, value: T, o: order);
// also: sub, and, or, xor, min, max
/// Bit `n` before, which is 1 or 0 after it, of a `T` of 4 or 8 bytes.
pub fn atomic.set_bit[T: integer](self: &Self, n: u32, o: order) -> bool
    requires n as usize < 8 * size_of::[T]();
// also: clear_bit
/// Sleeps while the atomic holds `value`; `wake` wakes up to `count` sleepers.
pub fn atomic.wait_while(self: &Self, value: T, until: deadline) else Timeout uses wait event;
pub fn atomic.wake(self: &Self, count: usize) costs 32 + 160 * count;
// gabbro/atomics.gab
/// Orders the accesses around it. Not on an accelerator, where an atomic or a barrier says whose are meant
/// [`kernel-form`].
pub fn fence(o: order) uses machine;
```

### 11.4 Handing over data with an atomic

An atomic can hand plain memory from one context to another without a lock. An invariant says which places go when, as
in [std/ring.gab](../std/ring.gab):

```gabbro
// std/ring.gab, excerpt
pub record Ring[T: copied, N: usize] {
    slots: [N]T;
    @align(target.cache_line)
    head: atomic[usize];
    @align(target.cache_line)
    tail: atomic[usize];
    invariant bits.is_power_of_two(N) && tail -% head <= N;
    invariant given(ring(slots, head, tail), tail);
    invariant given_empty(ring(slots, tail, head +% N), head);
}
```

`ring(a, from, to)` is the set of places `a[k % a.len]` for `k` counted from `from` up to `to` with wrap-around; the
length of `a` is a power of two [`clause-form`]. `given(P, a)` reads: the places `P`, taken at a value of `a`, belong to
the context that reads this value; they were handed over by the store that wrote it. A set `P` is a place, an array part
or a `ring`. With a condition, `p ==> given(P, a)`, only the values of `a` for which `p` holds give `P`, the others
nothing. `given_empty(P, a)` hands over places without contents: whoever gets them writes them first, and gives them
away again after moving the value out. So the elements may be linear, and no element is initialised or tested. The
checker applies these rules, and only they give or take places:

1. **One giver, by the type.** An *end* is a record of the module that holds a common owner of the structure in a
   private field, as `Sender` does below; so it is linear, and one context at a time has it. A `store` to `a`, and an
   `.acquire` load that takes by `a`, stand only in functions that reach the structure through a `&mut` of an end: one
   end for all stores to `a`, one for all such loads. Each end is made in one place, in the function that builds the
   structure, and not in a loop [`handover-conflict`]. So a second giver would need a second value, and there is none:
   the module is judged by itself, whoever uses it. The giver knows `a` exactly. Where several compete instead, the
   winner of a `compare_exchange` gives: by the exchange itself, or by one `store` later if no other operation of the
   module on `a` begins at the value that he wrote.
2. **Giving.** At `a.store(v, .release)` the giver holds every place in `P(v)` that is not in `P(old)`; after it, it
   holds none of them. A store of another order that adds a place is refused [`order-invalid`].
3. **Taking.** `let v = a.load(.acquire)` gives the places in `P(v)` to the reader if it is the only context that takes
   by `a` and the giver of all other atomics in `P`. A `.relaxed` load gives nothing. Where several contexts compete for
   `a` itself, the one whose `a.compare_exchange(v, w, .acquire)`, or its weak form, succeeds holds what is in `P(v)`
   and not in `P(w)`. In `Shared` of [std/queue.gab](../std/queue.gab) he writes `.held`, from which nobody else goes
   on, and later stores `.full` or `.empty` with `.release`. So nobody reads a place before it is his.
4. **Old values.** A `load` may return an older value than the last one. So where one takes by `a`, the invariant only
   grows: with the other atomics fixed, a later value `v'` of `a` has `P(v)` inside `P(v')`, decided at the record
   [`handover-conflict`]. An old value then gives fewer places, never wrong ones. An exchange reads the last value and
   needs no such rule.
5. **Start and end.** When the record is built, the builder holds all places and gives them by the values it writes;
   places given empty are built as `uninit`. Who has the record itself, by value or `&mut`, is alone with it, gives and
   takes without an end, and reads in an atomic what was written last. A record with linear values ends only where the
   facts show that no place has contents, `requires self.head == self.tail` [`value-leaked`].

In the ring the giver of `tail` is the sender and the giver of `head` the receiver; the two sets are disjoint and
together are all slots, since `tail -% head <= N`. A place that a context holds this way is written through a `&` borrow
of the record; a plain access to one it does not hold is refused [`race-possible`].

```gabbro
use std.ring, std.ring.Receiver, std.ring.Sender;

declare app: domain(memory: 8 * MiB);

fn measure(mut to: Sender[u32, 64]) on worker {
    for i in 0 ..< 1000 { to.push(i as u32) else { } }  // Full: this value is lost
    to.free();
}

fn main() on start {
    let (sender, receiver: mut from) = ring.pair::[u32, 64]() else return;
    let work = measure.start(sender) else e {
        e.arguments.to.free();
        from.free();
        return;
    }
    work.wait();
    let mut sum: u64 = 0;
    loop bounded 64 {
        let value = from.pop() else break;
        sum +%= value as u64;
    } else { }
    from.free();
}
```

An end is a value like another: it moves into a worker, a record or a message, and an interrupt entry keeps it in a
static, `static heard: locked[optional[Sender[u32, 64]], .interrupt] = locked.new(.none);`. That lock costs what the
others of its kind do (section 26.2).

**An owner in an atomic.** Where what is handed over is one object, or all that it owns, no invariant is needed:
`atomic[optional[own[T]]]` has the one operation `swap`, with `.acquire_release` or `.sequential` [`order-invalid`]. The
new object goes in, the old one comes out and belongs to who gets it, so none is lost [`value-leaked`] and none has two
owners. The newest picture, of which the reader misses some and never sees half a one:

```gabbro
record Picture { pixels: [4096]u32; }

static newest: atomic[optional[own[Picture]]] = atomic.new(.none);

/// Gives back the picture that nobody has fetched, to draw the next one in it.
fn show(p: own[Picture]) -> optional[own[Picture]] {
    return newest.swap(.some(p), .acquire_release);
}

fn fetch() -> optional[own[Picture]] { return newest.swap(.none, .acquire_release); }
```

### 11.5 Read-copy-update

`published[T, W]` is a cell with one `own[T]` or none, which many contexts read without waiting. It may be a field of
`T` itself, so lists and trees are built of such cells. In a section nothing that was read is reclaimed; it does not
wait [`wait-misplaced`]. `W` names the static that holds the right to write the cells, a `locked[writer[W]]`. A
`writer.new()` of this type stands only in the first value of `W` itself [`made-twice`], so each structure has one
writer, and the line that makes it shows this.

**The writer goes through the structure with a cursor.** It begins at a cell that is a static or a part of one
[`borrow-escapes`] and moves on along `F`, the cell of an object that leads further. The cursor borrows the writer, so
there is one at a time, and after `remove` it stands where it stood. So no cell of an object that was taken out is ever
changed, and none leads to an object that is gone. Other objects may hang on an object that is removed, as in a tree:
they go with it.

```gabbro
// gabbro/core.gab, continued
pub record Empty;
pub fn published.empty() -> Self;
pub fn published.new(value: own[T]) -> Self;
/// What it returned stays alive until the section ends, and the cell as long.
pub fn published.get(self: &Self, r: &readers.section) -> &T from self, r else Empty;
/// The way of the writer, which begins at this cell.
pub fn published.cursor(self: &Self, w: &mut writer[W]) -> cursor[T, W] from self, w;
/// What the cell of the cursor holds.
pub fn cursor.get(self: &Self) -> &T from self else Empty;
/// On to the cell `F` of the object that this one holds; without an object the cursor stays.
pub fn cursor.advance[F: function](self: &mut Self, next: F) else Empty;
/// Puts what this cell holds into the cell `F` of `value`, and then `value` into this one, so readers see the old way
/// or the new one. Fails if the cell of `value` is not empty.
pub fn cursor.insert[F: function](self: &mut Self, value: own[T], next: F) else Rejected[own[T]];
/// Takes the object out and puts what its cell `F` holds in its place, so readers inside find a way on. The cell of the
/// object is empty as soon as `reclaim` gives it back.
pub fn cursor.remove[F: function](self: &mut Self, next: F) -> retired[T] else Empty;
/// Takes the object out with all that hangs on it.
pub fn cursor.exchange(self: &mut Self, value: own[T]) -> optional[retired[T]];
/// For who has `&mut` to the cell, as before it is published or after `reclaim`: no reader, no writer.
pub fn published.contents(self: &mut Self) -> &mut optional[own[T]] from self;
pub fn writer.new() -> Self;
/// Waits until every section that may see the object has ended; the second form leaves it to a worker.
pub fn retired.reclaim(self: Self) -> own[T] uses wait;
@ends pub fn retired.reclaim_later(self: Self);  // And frees it as `free_all` does
// gabbro/readers.gab
@guard pub fn enter() -> &section from readers;
```

### 11.6 Messages inside a program

[std/queue.gab](../std/queue.gab) has two queues, written like any program. `Fifo[T, N]` keeps the order; its `push` and
`pop` fail at once like those of every container, and `wait_push` and `wait_pop` wait for room or for a message, over
`lock_when`. `Shared[T, N]` is the queue of 11.4 for many contexts at both ends: it never waits, so interrupt handlers
use it too, and it keeps no order.

```gabbro
use std.queue.Fifo;

static orders: Fifo[u64, 32] = Fifo.new();

fn order(number: u64) else Rejected[u64] {
    orders.wait_push(number, until: time.milliseconds(50).from_now())?;
}
```

An `atomics.chain[T]` has no limit: any number of contexts put work into it, interrupt handlers too, and one takes all
that is there. The room for the link is made before, so a `push` neither fails nor waits.

```gabbro
// gabbro/atomics.gab, continued
/// `value` with room for the link.
@fresh pub fn link[T: type](value: T) -> own[linked[T]] else Rejected[T] uses allocate;
pub fn chain.new() -> Self;
pub fn chain.push(self: &Self, node: own[linked[T]]) costs 160;
/// Everything that was pushed, in no order that counts; what comes meanwhile stays for the next call. A `for` over it
/// gives the values and frees their links.
pub fn chain.take_all(self: &Self) -> drain[T]
    uses allocate
    costs 64 * cpu.count();
```

```gabbro
static faults: atomics.chain[u32] = atomics.chain.new();

fn report(number: u32) else Rejected[u32] { faults.push(atomics.link(number)?); }

fn sum_of_faults() -> u64 {
    let mut sum: u64 = 0;
    for number in faults.take_all() { sum +|= number as u64; }
    return sum;
}
```

A chain has one head for each processor, or each context under a system, so `push` tries again only where a handler of
the same processor or a `take_all` came between, once for each of them; like the wait for a lock this is not in its
`costs`. Each context may take; no link is read by one that does not own it.

### 11.7 Work stealing

One queue for each worker, and who finds its own empty asks the next:

```gabbro
use std.queue.Shared;

const WORKERS: usize = 4;

static jobs: [WORKERS]Shared[u64, 64] = [Shared.new(); WORKERS];

fn next_job(me: usize) -> u64 else Empty {
    for k in 0 ..< WORKERS {
        return jobs[(me % WORKERS + k) % WORKERS].pop() else continue;
    }
    fail Empty();
}
```

### 11.8 Data per context

`per_context[T]` has one `T` for each context. `with m = x.mine() { ... }` gives it as `&mut T` at no cost; for the
checker it is a lock of its own, so nobody takes it twice [`guard-twice`], and it ends before a wait (section 11.2). The
place is taken with the stack of the context. When that ends, the next one that starts gets the place as it was left, so
there are never more places than contexts were alive at once, and what a place owns is not lost. An interrupt entry runs
in the middle of a context and has no place [`interrupt-deadlock`]; what it keeps from one interrupt to the next is
`per_cpu` (section 16.4).

```gabbro
// gabbro/core.gab, continued
pub fn per_context.new(value: T) -> Self;  // The first value of each place, as in `[v; N]` (6.7)
@guard pub fn per_context.mine(self: &Self) -> &mut T from self;
```

### 11.9 Tasks

A function `on task` waits without occupying a worker.

```gabbro
// net/nearest.gab, excerpt
declare crew: workers(tasks: 256);

fn look_up(first: u64, second: u64) -> u64 else Failed on task {
    let a = look.spawn(crew, first)?;
    defer else {
        a.stop();
        a.detach();
    }
    let b = look.spawn(crew, second)?;
    return match tasks.first(a, b)? {
        .left(value) | .right(value) => value;
    }
}
```

`f.spawn(e, args)` takes a place for the state of the task, of a size known at compile time, where it waits through a
`dyn` or a function value that of the largest in the program that may stand there, from the pool `e`, workers declared
with `tasks:`. The value is a `started[f]` like that of a worker. Between waits, which `uses` and the call show, a task
runs without interruption by other tasks of its worker. A borrow is held across a wait only of the task's own state.
Nobody ends a task from outside: `t.stop()` lets its waits fail, so it leaves by its own `?` and `else`, its `defer`
blocks run and its owners are freed. Who does not want the result adds `t.detach()`.

A pool of which the system lets no worker start refuses each `spawn`. A waiting task has its state and no stack, some
hundred bytes instead of the pages of a worker, and all tasks of a pool run on the stacks of its workers. In a kernel
too: a pool there has one worker for each processor, whose stack any number of waiting activities share, and only
handlers and faults have stacks beside it (section 16.3).

Such workers take ready tasks from queues as in 11.7, one for each worker. A wait for an accelerator, a question, an
atomic or a lock in a task frees the worker; a host call that waits holds it. So `std.sockets` never waits in a call of
its own when one worker of the program has an open `ready.Attendant`: this worker asks the system for all connections at
once and wakes the tasks that wait for them. A thousand idle peers cost no worker and no work: the system keeps the list
and tells only what is ready, and a wait costs two calls to enter it and to leave, as in
[server/echo.gab](../examples/language/server/echo.gab).

```gabbro
// gabbro/tasks.gab
/// For an `F` on `task`. Its current and later waits that can fail do so, with `Timeout`, and it ends through its own
/// code; one for a lock or an entry, which cannot, goes on until that has ended. `wait` takes the result.
pub fn started.stop(self: &Self);
/// Waits for the first of two that succeeds; the other is stopped and given up, so neither result nor error holds
/// anything linear. Fails when both fail.
@ends pub fn first[A: function, B: function](
    a: started[A],
    b: started[B]
) -> either[result_of[A], result_of[B]] else Failed
    uses join A, join B, wait;
/// Waits until one of the tasks has ended and tells which; all stay where they are.
pub fn next[F: function](running: &[]optional[started[F]], until: deadline) -> usize else Timeout
    ensures result < running.len && running[result].is_some()
    uses join F, wait
    costs 64 * running.len;
```

## 12. The outside

### 12.1 Declared entities

Everything that is not code of the program and everything that exists for the whole run has a name, given in the root
module or in a module it uses: `declare NAME: kind(...);`. There are no numbers for channels, levels, domains or
hardware rows in a source; the compiler assigns them and reports the assignment with the image.

An argument that a kind does not have, or a missing one it needs, is refused [`declaration-argument`], and so is one of
the wrong class (`level_name`, `function`, `areas` and the like name classes of names and constants). A declaration that
nothing uses is refused as well [`value-unused`], but for policies, images and drivers of a role.

### 12.2 What the outside may do

An outside party answers anything, at any time or never, changes shared memory while it is read, and enters at will:

1. What crosses the boundary has a type that implements `wire`: `unit`, integers and floats of 8 to 64 bits, vectors
   that fill whole bytes, layouts without borrows, owners, atomics and addresses of a loan, and arrays and slices of
   these; memory for `.shared` has `atomic` fields and addresses too, and a call of the system has a layout with
   addresses where its description names it, `holds:` (section 12.5). An integer crosses in little byte order, a layout
   as its bytes. A `record` or `union` does not cross, because the compiler chooses its bytes [`outside-type`]. This
   holds for channels, questions, sessions, host calls, shared pages and durable memory. A value that comes *in* also
   has a type that implements `any_bits`, of which every bit pattern is a value: no range, no `invariant`, no union with
   gaps, and a `bool` only as one bit of a layout [`outside-type`]. A narrower type is obtained by a comparison,
   `convert`, or `decode`; memory of another type that was lent for writing comes back as `pages` (section 10.5).
2. Every wait for the outside has a deadline and an `else`, or stands in an entry whose function type is `never` or that
   is declared `endless`. A wait without `until:`, and `wait_endless` elsewhere, are refused [`deadline-missing`]. One
   wait has none: a host call holds its context until the system returns (section 12.5), so a read or write of a file
   takes as long as the disk does. A program at the other end of a pipe may never read or write, so the operations of
   `std.pipes` take `until:` like those of a connection. The standard input may be anything: where that matters
   `Reader.ready` stands before the read and has the deadline (section 14.3).
3. Memory that a party can write is `shared.exposed[T]`: so is what a loan for `.shared` borrows, each part of it that
   is not `atomic`, and what `as_layout`, `as_slice`, `bytes` and `array` make of it. It is read through its `atomic`
   fields, or copied once by `shared.copy_in(&s, &mut mine)` and judged as the copy; any other read, and passing it
   where a `&T` is expected, is refused [`shared-access`]. A plain store to it is allowed and orders nothing: a program
   sees it after an `.acquire` load of what a later `.release` store wrote, a device as section 17.2 says.

Durable memory, keys and secrets above the party's level stay inside [`memory-kind`], [`flow-forbidden`].

```gabbro
// gabbro/shared.gab
pub fn copy_in[T: wire](source: &exposed[T], target: &out T) costs 16 * size_of::[T]();
pub fn copy_out[T: wire](source: &T, target: &mut exposed[T]) costs 16 * size_of::[T]();
```

### 12.3 Channels and questions

```gabbro
layout Lookup { name_hash: be[u64] at 0; }
layout Address { value: be[u32] at 0; }

declare resolver: party;
declare resolve: question[Lookup, Address] to resolver;

pub fn address_of(name_hash: u64) -> u32 else Timeout uses ask resolve, wait event, machine {
    let pending = resolve.ask(Lookup(name_hash));
    return pending.wait(until: time.seconds(2).from_now())?.value;
}
```

A `pending` is linear. An answer belongs to its question: it cannot be taken for another one, and a decision that rests
on it uses the answer taken last [`answer-stale`]. Where no answer replaces an earlier one, because each is an item of its
own (a request, a line, a row), the question says `items`, and earlier answers may be kept and computed with; what an
effect is authorised by is the answer taken last there too. A random question is one of these. A message carries the
number of its question, so an answer that comes after its wait has failed is dropped; what holds for a device is in
section 17.1.

**The way to a party.** A device is reached through its registers, `host.system` through its calls. For any other party
the program or its platform names a *carrier*, a value that takes messages there and brings the answers, over a
connection, a pipe or shared pages: `declare near_link: driver[carrier.Carrier[near_store]](link);`. Without one, a
channel, question or session to this party is refused for the target [`role-unfilled`]. So a module that asks says whom
and what, and only the program says how. The language puts a `Header` before each message. Two entities of one party
whose names give the same eight bytes there are refused when the program is built [`name-twice`]; one gets another name.
One waiting context receives for all and gives each answer to the question that it names; what fits none is dropped. A
carrier may lose, repeat or change messages like the way itself: its answers are outside values, and who must know that
they come from the party uses a `signed_question` (section 13.3). Its effects are covered by `ask` and `send`. Messages
are sent under any lock, so its `send` takes only locks that a driver may take [`lock-order`]; its `receive` runs where
a wait for the outside may stand. [net/datagrams.gab](../examples/language/net/datagrams.gab) is a carrier over packets
of the network, and [net/nearest.gab](../examples/language/net/nearest.gab) a program that asks over it.

```gabbro
// gabbro/carrier.gab
/// The first eight bytes of the SHA-256 of the full name, as `net.nearest.ask_near`, and the number of the question
/// from 1 on, which its answer repeats; 0 on a channel.
pub layout Header { entity: u64 at 0; number: u64 at 8; }
pub interface Carrier[P: party] {
    /// Takes the message at once; one for which there is no room is lost, and the wait for its answer ends in time.
    fn send(self: &Self, message: &[]u8) uses of Self;
    /// The bytes of the next message, whole, and their number.
    fn receive(self: &Self, message: &out []u8, until: deadline) -> usize else Timeout
        ensures written(message) == result
        uses of Self;
}
```

A question declared with `random: .secret` draws from the hardware's random source; its answer is secret unless
revealed.

```gabbro
// gabbro/core.gab, continued
/// Its fields, on the processor where `q` holds; `Unsupported` where that processor has none.
pub fn system_register.find(self: &Self, q: &cpu.quiet) -> &L from q else Unsupported;
pub fn channel.send(self: &Self, value: T);  // Hands the value over and does not wait
pub fn channel.reveal[L: level_name](self: &Self, value: secret[T, L]);
@fresh pub fn question.ask(self: &Self, value: Q) -> pending[Self];
/// In the place of `ask` where the declaration has `start:` (17.1). `restart` drops the answer that is still missing.
@fresh pub fn question.begin(self: &Self, value: Q) -> pending[Self] else Busy;
pub fn question.restart(self: &Self);
/// Takes the newest answer; `wait_endless` is for entries that never end, `poll` looks `times` times without a clock.
@ends pub fn pending.wait[Q: wire, R: wire](self: pending[question[Q, R]], until: deadline) -> R else Timeout
    uses wait event;
@ends pub fn pending.wait_endless[Q: wire, R: wire](self: pending[question[Q, R]]) -> R
    uses wait event;
@ends pub fn pending.poll[Q: wire, R: wire](self: pending[question[Q, R]], times: u64) -> R else Timeout
    requires times > 0
    costs 64 * times;
pub fn pending.ready(self: &Self) -> bool;
@ends pub fn pending.abandon(self: Self);
```

### 12.4 Sessions between programs

```gabbro
// net/login.gab, excerpt
protocol Login {
    start: send Challenge -> waiting;
    waiting: receive Proof -> start | receive Refusal -> closed;
    closed: ;
}
```

A protocol lists its states; each move names a direction, a message type and the next state, seen from the side that has
`side: .first`. `log_in` in the same file has the conversation. The state of a session is the type of its value,
`link[login, .start]`. `send` consumes the value and returns the next state; `receive` returns a union with one case per
message that can arrive, named like its type in lower case, with the message and the next state. A message that the
state does not have is no operation of its type [`type-mismatch`]. `close` exists in the first state and in states
without moves, so a conversation cannot be left in the middle [`value-leaked`]. When `receive` fails the session starts
again, as after a restart of either side.

Two accepted programs whose ends are opposite sides of one protocol compose: the guarantees, freedom from deadlock
included, hold for the pair. A peer that is not such a program is a `party` and gives no such promise.

```gabbro
// gabbro/core.gab, continued
@fresh pub fn session.open(self: &Self, until: deadline) -> link[Self, .first_state] else Timeout
    uses wait event;
pub union session_side { first; second; }
pub fn link.send[M: wire](self: Self, message: M) -> link[S, .next_state];
@ends pub fn link.receive(self: Self, until: deadline) -> received[S, X] else Timeout
    uses wait event;
@ends pub fn link.close(self: Self);
```

### 12.5 Hosted programs

The system below a hosted program is a party with a declared contract. The language knows no system's interface; a
module of the program or of a library declares the calls it uses:

```gabbro
type WriteCall = fn(file: u32, data: &pages, count: usize) -> i64 else host.Refused;

pub declare system_write: outside_call[WriteCall](name: "write") to host.system;

pub fn write_all(p: &pages) -> i64 else host.Refused uses ask system_write, wait event {
    return system_write(1, p, p.len)?;
}

pub fn write_more(p: &pages) -> i64 else host.Refused uses ask system_write, wait event {
    return system_write(1, p, p.len + 1)?; // refused [requires-unproven]
}

type WrongCall = fn(file: u32, data: u64, count: usize) -> i64 else host.Refused;

declare by_number: outside_call[WrongCall](name: "write") to host.system; // refused [outside-type]
```

The platform description says for each name what the system does with each argument, `calls: [call(name: "write",
number: 1, arguments: [.number, .reads(length: 2), .number]), ...]`, and the declaration agrees [`outside-type`]:

| Argument, counted from 0 | What the declaration has there |
|---|---|
| `.number` | a number, which the system never takes for an address |
| `.reads(length: i)`, `.writes(length: i)` | `&pages` or `&mut pages`, of which the system uses as many bytes as argument `i` says, with `each: k` that many times `k`; the call has the condition that they lie inside |
| `.reads(most: n)`, `.writes(most: n)` | the same, at most `n` bytes, such as a name that a zero ends; the condition is `n <= p.len` |
| `.keeps(length: i)` | `&lent[...]`, a loan to `host.system`: the system uses it after the call too |
| `.parts(length: i)` | `&[]&[]u8`, texts of which the system reads the first `i`, each where it stands |
| `.words([...])` | what its own words have: the address of a row of 8 bytes for each, which the compiler fills as it would the arguments. They count on among the others |
| `.exactly(n)`, `.length_of(i)` | nothing: the compiler passes the constant, or the address of a word of its own with the length of argument `i` |
| `.takes(length: i)` | nothing: memory that the system removes, in a call that only `end:` names |
| `.until(at: n)` | a `deadline`: the system gets it in seconds and nanoseconds behind `n` bytes of zero, such as for a timer that it waits for together with files |

Memory in which the system looks for further addresses is described with the layout, `.reads(length: 1, holds: Part)`,
whose addresses are fields of type `device_address` or `device_part`, and argument `i` of `length: i` counts the
layouts. So no number of a program is ever an address. A call that none of these words describes, such as one with an
address of code, is missing there, and its declaration is refused. So is one after which two programs go on from one
state, `fork` and its like: the description may not have it, since every program rests on `noRestore`.

A platform description also gives the constants that differ between architectures, `values: [value(name: "O_DIRECTORY",
is: 0x1_0000)]`, read as `host.value("O_DIRECTORY")`; so the program is one text for all architectures of a system. A
host call is a question to the system and a `wait event`, since it may wait for another program, so it stands under no
lock (section 11.2), unless the description says `waits: false` of a call that returns at once.

A call fails when the system reports an error, answers outside the declared type, was interrupted, or does not know the
call. A declared type without a result says that the system answers 0. It has no deadline of its own, since the system
holds the context; a call that must end in time has a time argument by its contract. Its result is an outside value.
`host.Refused` has the number that the system gives as the cause. All calls go to one party, `host.system`. `system:
linux` in the platform description says that a module which `std` itself does not hold is taken from its folder
`std/linux`: `std.files` is `std/linux/files.gab`; so a program that uses it names no system. A system that the library
does not know has its folder in the source tree of the program.

**What a peer cannot do.** A system may end a program by a signal because of what a stranger did, such as a peer that
closes its connection before the answer is written. The description of a hosted platform lists these signals,
`ignored_signals: [13, 25]`; the start of the program tells the system to ignore them, and the call then fails like any
other. That the list is complete and what the calls do is the contract of the system: the description is its text, and
nothing else is believed of the system but this: memory that the program did not share is read and written by nobody and
nothing outside it, by whatever way, a file such as `/proc/self/mem` that the program itself opens included.

A program with a label takes one line more, which the build report lists: how long a call takes, and what it leaves in a
cache, may follow the place and the size of what the system is given, and not what stands in it.

Who has the right to end the program can do so: that is a crash. A system that asks first does it by a signal,
`stop_signals: [2, 15]`; then the program goes on, `host.asked_to_stop()` says so, and it can end its work and destroy
keys.

**What the language needs of a system.** A worker, a lock that sleeps and a deadline are calls too. The language knows
none of them; the description names them in `library: library_calls(...)`:

| Role | Used by |
|---|---|
| `start_thread`, `end_thread` | an entry `on worker`, a pool of `workers` |
| `processors` | `cpu.available`: a call that writes the set of processors on which the program may run; with it `quota: "/sys/fs/cgroup/cpu.max"`, a file with a share of time and its period, read through the entries `openat`, `read` and `close` |
| `sleep`, `wake` | `locked`, `locked_groups`, `wait_while`, `wait` of a worker or task, `sleep_until`, `parallel` |
| `clock` | `time.now`, `from_now`, `time.passed` and `time.limit`: where the description of the platform names a counter (section 21), one read of it and a multiplication, else a call of the system each time, some hundred instructions; the source is the same. In a domain above `.public` always the call, whose answer is public (section 13.1). A wait with `until:` hands the time over and needs neither |
| `date` | `time.date` |
| `random` | `random` in a program without a source of its own; the keys that `crypto` makes |
| `end_program` | every program: the end of its entry `on start` |
| `start_program`, `clear_program` | `host.start`, below `std.programs`: the calls that make a new program, in their order, and the one that takes back what is left when one of them failed (below) |

A program that uses a form whose role the description lacks is refused with the names of the form and the role
[`role-unfilled`]; what no program uses may be missing. The calls are entries of `calls:` like any other, and for their
own arguments there are more words, which stand in no other call [`outside-type`] but for `.until`:

| Argument | What is passed and the system promises |
|---|---|
| `.stack` | the end of memory that becomes the stack of a new thread; the compiler generates its first and last instructions |
| `.cleared` | a word of 4 bytes that the system sets to 0, with a `wake` for it, when the thread has left its stack |
| `.word` | a word of 4 bytes. `sleep` waits only while it has the value of the next `.number`, tested together with the start of the wait, so no `wake` in between is lost; it may return early, and the wait looks again |
| `.until` | the deadline, a time of the `clock` in seconds and nanoseconds, at which `sleep` returns, or 0 for never |
| `.time` | the place for a time, seconds and nanoseconds |
| `.program(flags: f)` | what a new program begins with: `f`, an empty stack of its own, and the place for its handle; the caller is held until the program runs or its start has failed |
| `.file`, `.folder`, `.arguments`, `.variables` | these texts of the order, each ended by a zero; the last two as a list of addresses |
| `.handle`, `.place`, `.places` | the call is made for each handle that is given; the place it gets, from 0; the number of places. What a call with `.handle` answers is the handle from then on, unless it has a `.place` |
| `.signal`, `.zeros(n)`, `.started` | the call is made for each of the `ignored_signals`; `n` bytes of zero; the handle of the new program |

`gives: .memory(length: 1, end: "munmap")` of a call says that the answer is memory of the size in argument 1, whose
`free` is the call `end`; one outside free address space is `Failed`. What the system maps there may be a ring that it
writes or memory of another program, whatever the other arguments say, so the result of such a call is `lent[pages,
host.system, .shared]`, and one that promises an `own` is refused [`outside-type`]. Where the system takes addresses out
of this memory later, as from a ring of commands, the description says by which layout, `holds: rings.Entry`, and the
result is a loan of this layout or an array of it, never of `pages`, in which a number could be written. A file is read
by calls, since a read of a mapped one that somebody shortens ends the program.

**Many operations for one call.** A system with such a ring reads and writes after the call has returned, so the memory
of an operation must be his until its own answer has come. No type could know that answer: its number stands in memory
that he writes. `std.linux.rings` therefore keeps all memory of operations in the room of the system (section 10.5). A
wrong, second or late answer mixes up bytes of the room at worst, and an operation is counted as ended only when the
place and its turn both fit. A file belongs to the rings while an operation may name its number.

| For `n` operations | Calls | Copies of the bytes by the program |
|---|---|---|
| `Reader`, `Writer`, blocks of 64 KiB | `n` | 1, out of or into the buffer |
| `std.linux.rings` | 1 with `submit(least)`; with a deadline 1, and 2 or 4 to wait | 1, out of or into the room |
| the same rings in C, in registered memory | 1 | 0 |
| `Connection.write`, `write_all` of up to 1024 texts, `write_file`, `Local.send` with files | 1 each, as in C | 0 |
| `Connection.read`, `Packets.send`, `Packets.receive`, `Local.receive` | 1 each, as in C | 1, in C 0 |
| `n` waits for a connection, with an `Attendant` | 2 each, and 1 for up to 256 that are ready; without one 4 | - |

**Another program.** `std.programs` starts one (section 14.3); below it stands `host.start`, one operation of the
language, since between the first call and the new program no text of a program may run. A description that names the
role `start_program` promises this, and with fewer words it is refused [`role-unfilled`]:

- *Nothing goes over.* The new program gets its file, its arguments, its environment, its folder and the handles of the
  order, and nothing else that is open here, whoever opened it. Ignored and blocked signals are as in a fresh program.
- *No state twice.* Between the calls runs only code of the compiler, on a stack of its own, while the caller is held.
  It reads the texts and numbers of the order and writes one word, the number of the call that failed. So no copy of a
  running program ever goes on, and `noRestore` stands.
- *Exactly or not at all.* Every text arrives as it stands, or the start fails with `inexact`: one with a zero in it,
  and on a system that takes one line for all arguments one that its rules cannot bring back, which is each argument of
  a file that other rules read, as those for command files do. Nothing is guessed, and no text is read by a shell.
- *One program, one handle.* The answer names this program until `clear_program` or the wait for its end has taken it
  back, also when the system gives its number to another one. A system that knows programs by number alone meets this
  where a number stays taken until its end was asked for.
- *It is outside.* What is given to it is given to `host.system`, at the level of the handle, and a text with a label is
  refused as everywhere [`type-mismatch`]. What it sends is a value of the outside (section 12.2).

[platform/linux_x86_64](../examples/language/platform/linux_x86_64.gab) meets it with `clone3`, sharing the memory, with
the caller held and a handle asked for; then signals, folder and handles are put in place, `close_range` closes all
others, and `execveat` runs the file. A system with one call for all of it, such as `posix_spawn` with the flag that
closes what is not named, or `CreateProcessW` with a list of handles, would have a list of one call, and a word that
names the rules by which its one line is taken apart. Both are functions of a library of their maker, so section 25
stands before them, and nothing is claimed for them.

Memory of the program alone comes from `pages.allocate`. In a hosted program it rests on one row of the platform
description, `memory: .from_system(take: "mmap", arguments: [0, .bytes, 3, 0x22, 0xFFFF_FFFF, 0], give: "munmap")`. It
fixes every argument but the size, and for these constants the contract of the system promises zeroed, private pages.
What the system passes to the program at its start comes as the parameter of the entry, `fn main(handoff: host.Handoff)
on start`: outside values, copied before the entry begins.

```gabbro
// gabbro/host.gab
@opaque(.unique) pub record Handoff;
pub declare system: party;
pub record Unknown;
/// The number with which the system refused a call; 0 for a call that was interrupted or answered outside its type.
pub record Refused { pub cause: u32; }
/// A constant of the platform description, known to the compiler; a name that it lacks is refused [`role-unfilled`].
pub fn value(name: &[]u8) -> u32;
/// Starts another program by the role `start_program`, with these texts, and with `handles[i]` as its handle `i` and no
/// other. `room` holds the texts for the call. The answer is a handle for the program that no other one ever gets.
pub fn start(
    file: &[]u8,
    arguments: &[]&[]u8,
    variables: &[]&[]u8,
    folder: &[]u8,
    handles: &[]u32,
    room: &mut pages
) -> u32 else NotStarted
    uses wait event, ask host.system;
/// `inexact`: the system would not hand over a text as it stands. `refused` has the first call that failed.
pub union NotStarted { inexact; no_room; refused(Refused); }
/// Somebody asked the program to end. The second one waits for that.
pub fn asked_to_stop() -> bool uses ask host.system;
pub fn wait_for_stop(until: deadline) else Timeout uses wait event;
/// The number of arguments, one of them, and a variable of the environment.
pub fn Handoff.count(self: &Handoff) -> usize ensures result < target.half;
pub fn Handoff.argument(self: &Handoff, i: usize) -> &[]u8 from self else Outside;
/// A handle that the program was given at its start, once for each number from 3 on.
pub fn Handoff.handle(self: &mut Handoff, number: u32) -> u32 else Unknown;
pub fn Handoff.variable(self: &Handoff, name: &[]u8) -> &[]u8 from self else Unknown costs 16000;
```

### 12.6 Foreign code

Foreign code runs only outside the address space of the program: as a process or guest behind channels, questions and
lent pages. There is no declaration of a foreign function. Where control comes back from foreign code (`on arrival`, `on
interrupt`, and the return of `user.run` and `guest.run`), the compiler emits boundary code: the program's own stack,
only the declared values, and no register of the program visible to the other side.

## 13. Secrets and cryptography

### 13.1 Labels

`secret[T]` is a `T` that only domains of level `secret` may hold and only parties of that level may learn; `secret[T,
l]` does the same for a declared level `l`. Every result computed from a labelled value has its label, and so does what
is assigned under a condition on it. Labelled operands are taken by the operators, `as`, and every function marked
`@constant_time`: its body is accepted as if all that its parameters hold, lengths aside, were labelled
[`secret-timing`].

A call of it with a labelled argument gives labelled results, and what it writes is labelled too: each `&mut` parameter
then takes memory of labelled elements. Inside a module the mark is inferred. `select`, `wrap`, `bits_as`, `bytes_of`,
`min`, `max`, `bits`, `cipher` and what cannot fail in `simd` have it. A flow to a lower level is refused with the path
of the flow [`flow-forbidden`]. Only the operations of 13.2 lower a label.

**Levels in order.** `level.public` is below `level.secret`, and `declare hi: level(above: .secret);` puts the level it
names above the one it stands after. A value of a lower level stands where a higher one is expected, and no value stands
where a lower one is expected than its own: that is a flow to a lower level [`flow-forbidden`]. Behind `&mut` or `&out`
a level does not rise: the borrow stands for memory of exactly its level, for whoever writes through it puts their level
there [`flow-forbidden`]. Where two labelled values meet in an operation or a comparison, the result has the higher of
their levels; where no declared level stands above both, the operation is refused [`type-mismatch`]. A channel or
question takes a value labelled up to its level (12.3, 22.6 rule 6).

**The level of a domain** says who may see what its contexts load and how long they take. A labelled value is therefore
held and computed on only in a domain that has its level, `declare vault: domain(level: .secret, ...)`; elsewhere a
function that touches one is refused where it is started [`flow-forbidden`]. And the time of such a domain is not for
everybody: a reading of the clock there has the level of the domain, since it may tell how long the work with the
secrets took. What has `clock` in its `uses` is refused there [`secret-timing`]. Keys are labelled too, so they live
only in such a domain.

**A deadline needs no clock.** `d.from_now()` gives a `deadline`, the moment `d` from now as whoever keeps the time
names it: the system, or the timer of the kernel. The program passes it to each `until:`, stores and copies it, and
cannot look at it. Two things are seen of it: the program learns one bit, whether it is over, and whoever keeps the time
sees the moment at which it is made, like that of every question. Both are of level `.public`: no branch on a secret
decides whether a deadline is made or asked for. When this happens may still follow a secret through an open channel of
the hardware, below. So a program with secrets has time limits in the one domain that holds the secrets:

```gabbro
declare vault: domain(level: .secret, memory: 8 * MiB);
declare clerk: party;
declare next_number: question[u64, u64] to clerk;
declare friend: party(level: .secret);
declare numbers: channel[u64] to friend;

fn keep() on start {
    let until = time.seconds(2).from_now();
    let first = next_number.ask(0).wait(until) else 0;
    let second = next_number.ask(first).wait(until) else 0; // Both together take two seconds at most
    numbers.send(first +| second);
}

fn keep_time() on start { // refused [secret-timing]: the time of the vault may tell its secrets
    let begin = time.now();
    let number = next_number.ask(0).wait(until: time.seconds(1).from_now()) else 0;
    numbers.send(number +| time.between(begin, time.now()).whole_milliseconds());
}
```

**Generic code.** A labelled type stands for a type parameter only where nothing but moving is asked of it: it
implements `plain`, `copied` and `zeroable` as its contents do and no other interface of `core`, neither `readable`,
which has `==`, nor `number`, `wire` or `atomic_word` [`type-mismatch`]. So a list, a queue or a lock holds secrets like
numbers, `replace` and `copy_from` move them, and a body that compares its values, takes their bytes or calculates with
them gets none, unless its function is marked `@constant_time`. An interface of the program is implemented for a
labelled type like for any other, by a body that keeps to this section. A layout has no labelled field [`outside-type`];
of a `secret[L]` each field and `bytes_of` are labelled.

```gabbro
declare app: domain(level: .secret, memory: 8 * MiB);
declare friend: party(level: .secret);
declare anybody: party;
declare letters: channel[u64] to friend;
declare news: channel[u64] to anybody;

fn larger(a: secret[u64], b: secret[u64]) -> secret[u64] { return select(a > b, a, b); }

fn larger_by_time(a: secret[u64], b: secret[u64]) -> secret[u64] {
    if a > b { return a; } // refused [secret-timing]: the two ways take different times
    return b;
}

fn look_up(table: &[256]u64, key: secret[u8]) -> secret[u64] {
    return table[key as usize]; // refused [secret-timing]: the cache shows which place was read
}

fn how_long(key: &[]secret[u8]) -> usize { return key.len; }

fn same[T: plain](a: T, b: T) -> bool {
    return a == b; // refused [type-mismatch]: T may be a secret; T: readable has `==` and takes none
}

fn tell(x: secret[u64]) {
    letters.send(x);
    news.send(bits.rotate_left(x, 7)); // refused [flow-forbidden]: a result of x is as secret as x
}
```

**Constant time.** No branch, loop bound, index, address, failure, or operand of `/` and `%` depends on a labelled
value, and no operator or function of floats takes one, since small numbers take longer on many processors
[`secret-timing`]: labelled fractions are whole numbers with a fixed point. A clause may read a labelled value: it is
decided once for all values and nothing of it runs, while a `check` runs and is a branch. This holds in every function
of every program; no clause or policy switches it on or off. `select` and `bits` serve instead, `a | b` for two labelled
truth values, and `a == b` of labelled values or arrays is a `secret[bool]` that is computed without an early end. The
platform description names further instructions whose time is known to vary, such as `variable_time: [.multiply_wide]`;
the compiler computes them for labelled values by others.

This is the base. It rests on how the code computes and on no setting of the processor, so it holds on every target.

**Channels of the hardware.** Two things remain that the code cannot decide. Each is *closed*, or the program says that
it is *open*:

| Channel | While it is open | Closed for |
|---|---|---|
| `.clock_frequency` | seconds, though not cycles, may tell something about labelled values, since the frequency follows the power that the work takes | the whole machine |
| `.instruction_time` | an instruction that is listed as constant, an addition or a multiplication, may take longer for some values, and a prefetcher may take a labelled value in memory for an address. The frequency is open too, since what shows in cycles shows in seconds | code that handles labels; for the prefetcher the address space, as long as it holds a label |

The platform description says for each what this target has: `.closed(c)` in its `has:`, the channel never exists there;
`.closable(c)`, software at the place of this program can close it. Then the compiler does so itself, for the code of
the last column and on this hardware thread alone where the setting belongs to one. What is neither, the *program file*
names, the module with the entry `on start`, or `on arrival(.kernel)`:

```gabbro
declare rules: policy(open_channel: .instruction_time);
```

```gabbro
// gabbro/core.gab, continued
pub union timing_channel { clock_frequency; instruction_time; }
```

A program with a label or an operation under a key, for which a channel is neither closed, closable nor named is refused
[`policy-missing`], and the report gives the line to write. One name is enough, since `.instruction_time` has the other
channel in it. A channel that is named and yet closed on one of the targets stays closed there; the build report lists
for each target what is open. A module that relies on a channel being closed says `needs .closed(.clock_frequency);`,
and is refused where it is open [`capability-missing`]. Only the program file opens a channel [`declaration-argument`],
so no library does it for a program.

*What an open channel means.* Where `.instruction_time` is open and the processor has no fixed instruction times, a
public domain of the program may learn a secret from its clock: two readings around the wait for a worker that adds
labelled numbers may differ with the numbers. The readings have no label, so it may store them, send them or decide by
them; each look at a deadline tells every domain one bit of such a kind, whether it is over, so many deadlines are a
clock, and so is a number that another context counts up without a pause. Levels, the budgets of a `reveal`, privacy
budgets and bounds on guessing do not limit what is learned so. A program without readings, deadlines and such counters
tells it only to who measures its answers from outside. `.clock_frequency` alone opens the same way, but through the
frequency only: a count of cycles beside a clock of constant rate. Everything else in this section holds with every
channel open: no branch, address or number of steps depends on a labelled value.

*What is never open.* A load may for a moment see what was there before an earlier store, such as a secret that was just
erased. The compiler excludes this for every program with a label, by a setting of the processor or a barrier; a target
that has neither and does not promise `.no_store_bypass` is refused [`capability-missing`]. The end of a labelled value
also erases it in registers and buffers of the processor.

`user.run` and `guest.run` restore the settings that the program or guest had; `state.constant_time(true)` closes for a
user program what its kernel can close.

*What the compiler may do about an open channel.* It can store labelled values combined by `^` with a random word, so
that no prefetcher finds an address in them. Section 26.2 has the cost. This makes the channel narrower and is no
promise: it stays open and is named.

**An answer at a fixed time** hides from who waits for it how long the work took. The deadline began with the guess:

```gabbro
declare visitor: party;
declare verdicts: channel[u8](level: .public) to visitor;
declare verdict: reveal(from_level: .secret, by: judge, times: 1 << 40);

fn judge(guess: &[32]u8, answer_at: deadline, right: &[32]secret[u8]) {
    let fits = verdict.open(*guess == *right) else false;
    time.sleep_until(answer_at);
    verdicts.send(select::[u8](fits, 1, 0));
}
```

The work must have ended by then, which its `costs` and the duration rows of the target show; else the answer comes late
by as much as it took too long. Other threads of the same machine may still measure the work itself.

**Speculation.** Secret data is not reachable by a mispredicted path: the compiler places a barrier where an index or
branch could be passed speculatively before an access to a secret. `cpu.speculation_barrier()` is the operation.

### 13.2 Reveal

`declare login_result: reveal(from_level: .secret, through: answers, by: check_login);` permits the function
`check_login`, and those it calls, to reveal on `answers` with `answers.reveal(v)`; elsewhere it is refused
[`reveal-undeclared`]. A `reveal` has one of `through:`, `times:`, `values:` and `loss:` [`declaration-argument`].
Sealed messages and the verdicts of `verify` and `open` are public.

| Declared with | Operation | It lowers |
|---|---|---|
| `through: c` | `c.reveal(v)`, on a channel; `y.reveal(pages)`, a `lend` for `.read` to a device `y` that gives the loan without the label | what goes to one receiver; a plain `lend` of labelled memory is refused [`flow-forbidden`] |
| `times: n` | `r.open(v) -> bool else Spent` | one bit on which the program itself branches, such as whether a tag fits; at most `n` since the start, and behind a barrier, so no mispredicted path sees it earlier |
| `values: n` | `r.publish(v) -> T else Spent` | a value that is public by its construction, such as a ciphertext that the program computes itself; at most `n` |
| `loss: n` | `r.noisy(v, scale: s)` | a statistic: noise of the distribution of Laplace is added. One person changes `v` by no more than the width `w` of its range, so one call loses `w / s`; all calls, and all declarations over one source, lose at most `n` thousandths (differential privacy) |

```gabbro
declare tag_fits: reveal(from_level: .secret, by: accept, times: 1 << 40);

fn accept(mine: &[16]secret[u8], theirs: &[16]u8) else crypto.Forged {
    let fits = tag_fits.open(*mine == *theirs) else fail crypto.Forged();
    if !fits { fail crypto.Forged(); }
}
```

```gabbro
// gabbro/core.gab, continued
/// Raises a value to the level `L`. Behind `&` nothing is needed: `&[]u8` is accepted as `&[]secret[u8]` (22.6).
pub fn secret.new(value: T) -> Self;
pub fn reveal.open(self: &reveal, value: secret[bool]) -> bool else Spent;
pub fn reveal.publish[T: plain](self: &reveal, value: secret[T]) -> T else Spent
    costs 160 + 16 * size_of::[T]();
/// Saturated to `T`; fails when `loss` is used up.
pub fn reveal.noisy[T: integer](self: &reveal, value: secret[T], scale: u32) -> T else Spent
    requires scale > 0
    uses random
    costs 800;
pub record Spent;
```

### 13.3 Keys and authentication

`key[p]` holds a key of 32 bytes for one purpose `p`: `.authenticate`, `.wrap`, `.sign`, `.derive`. Like everything that
holds one, a `sealer` or a `session_secret`, it counts as labelled, so a domain of level `.public` holds none
[`flow-forbidden`]: whoever sees what a cipher loads sees the key. It is linear and not readable; an operation of
another purpose is refused [`key-misuse`]. The purpose goes into the key: `import`, `derive` and `unwrap` give keys that
depend on it, so the same bytes imported for two purposes are two keys. Only `.authenticate_raw` and `.sign_raw`, for
what a foreign protocol prescribes, take the bytes as they are. A key for encryption has the type of what it does and
names its algorithm: `crypto.Sealer[A]`, `crypto.Opener[A]`, `key[.sector]`. `A` is a type with the sizes `KEY`, `NONCE`
and `TAG`, `crypto.Aes128Gcm`, `Aes256Gcm` or `ChaCha20Poly1305`; no party chooses it.

**Sealing** needs a nonce that is never used twice with one key. So the right to seal is a `crypto.Sealer[A]`: the only
copy of a fresh key together with its counter. No signature takes a nonce for sealing, and an imported key is an
`crypto.Opener[A]`, which opens but does not seal. The receiver knows the nonce from the message or its number.

A sealer ends, with `Exhausted`, after its last number or after `A.MOST` bytes, the amount up to which RFC 8446 (section
5.5) finds AES-GCM safe. That a message arrives twice is seen by its number, which the receiver compares. The nonce of
message `n` is `n` as a whole number of `A.NONCE` bytes, the highest first, combined by `^` with the start value of the
sealer, which is 0 for one from `generate`; `crypto.nonce` calculates it for who opens. Numbers begin at 0 (RFC 8446,
section 5.3).

**The other end.** Who shares a key with this program can tell everybody what is sealed under it. So keys that somebody
else knows name him, and his level reaches `.secret` [`flow-forbidden`]. Nothing is believed of what he does with them.
What holds, whatever he does, is said of each run of this program: it never seals two messages with one key and number.
That a run is one run is no property of a text. It rests on the row `noRestore`, which excludes that a snapshot, a
copied guest or a `fork` lets two go on from one state, and that their keys differ rests on `freshRandom`.

**Where a sealer comes from.** Only from this run: from `generate`, or from an agreement to which this run gave its half
(below). Bytes alone never make one, not from a file, a disk or another program, since nobody could tell whether they
had sealed before. So the program that does the handshake of a connection seals for it too, and a kernel that seals for
its programs does the agreement itself. A key that outlives the run is one for opening: `opener.wrap` keeps it.

**Sectors** of a disk have no room for a tag and are written again under the same key. A `key[.sector]` hides the
contents and no more: the same text in one sector looks the same, and a changed sector opens to other text.

**Agreement** is X25519 (RFC 7748). One end begins, `crypto.exchange_begin::[p]()` with the party `p`, sends its public
half and calls `mine.finish(...)` with the one that comes back; the other has that half before it does anything, and
`crypto.exchange_answer::[p](theirs, ...)` is all it calls. Both get the same secret, and its type says which end this
is, `session_secret[.began]` or `session_secret[.answered]`. It is HKDF-Extract (RFC 5869) over the common value, a
`salt` and what stands `before` and `behind` it, such as a key both had already or the secret of a second agreement. An
own protocol leaves these empty, `""`, and `s.directions("data", c)` makes two secrets of the one: `mine`, under which
only this end seals, and `theirs`, under which only the other does.

The public half of the end that seals goes into each, so both ends run the same text and still never seal under one key;
halves that are equal are `Forged`. Only a `session_secret[.mine]` has `sealer`, only a `session_secret[.theirs]` has
`opener`. `derive` gives a further secret of the same direction, `mac_key` one for tags and `export` one as bytes, with
which nothing seals; each is HKDF-Expand-Label of RFC 8446, section 7.1, and a secret gives one value for each label.

**A foreign protocol** has a schedule: `s.extract(input)` is its next stage, with `s` as the salt. It tells the
directions apart by labels, `declare data: traffic_keys(began: "c ap traffic", answered: "s ap traffic") to server;`,
and `data.directions(&mut s, c)` uses them; `prefix: "quic "` stands before `key` and `iv` where a protocol wants it. A
label counts as used with its prefix. The declaration copies the protocol and reads the same at both ends, so programs
of the two share it; which label is `mine` follows from the type of the secret and is written nowhere. The end that
begins cannot take the other side by mistake, since `exchange_answer` wants the half that it does not have yet. What
remains is a declaration that contradicts the protocol, or a program that begins where the protocol has it answer: it
opens nothing that comes, but what it sends before it has heard anything is sealed as the other end would. No text of
one program shows that; a statement about both ends does (X23).
[net/handshake.gab](../examples/language/net/handshake.gab) is the whole key schedule of TLS 1.3,
[net/records.gab](../examples/language/net/records.gab) the protection of its records:

```gabbro
// net/handshake.gab, excerpt
/// `hello` is the hash of all messages up to the hello of the server.
pub fn Handshake.begin(mine: key[.exchange], theirs: &[32]u8, hello: &[32]u8) -> Handshake else Failed {
    let nothing = crypto.hash("");
    let first = crypto.expand(&crypto.extract("", &[0; 32]), "derived", &nothing);
    let mut agreed = mine.finish(theirs, salt: &first, before: "", behind: "")?;
    defer agreed.free();
    let next = agreed.derive("derived", &nothing)?;
    defer else next.free();
    let (mine: mine_now, theirs: theirs_now) = hello_keys.directions(&mut agreed, hello)?;
    return Handshake(mine: mine_now, theirs: theirs_now, master: next.extract(&[0; 32]));
}
```

**Tags have a purpose and a direction.** `tag` is HMAC-SHA-256 cut to 16 bytes, `tag_raw` all 32, `sign` Ed25519, `hash`
SHA-256. They take a `tag_context`, whose name goes before the data, as one byte for its length and then its bytes, so a
tag made for one context never verifies in another. Before the data of a context with `raw: true` goes nothing; it is
accepted only with a key `[.authenticate_raw]` or `[.sign_raw]`, and no other context with those [`key-misuse`]. A
program that makes tags in a context for what it sends must not verify what it receives in the same context
[`key-misuse`]; `both_sides: true` permits it for data that the program stores and reads again. `hash`, `tag` and `sign`
are `@constant_time`: of labelled data they give a labelled result, since a guess can be tested against it.

**Signed questions.** A `signed_question` between two parties with a common key adds to every message a header with the
name of the question, the direction, the number of the request and 16 random bytes that the program draws when it
starts, and to every tag the same. A reflected request, an answer to another question and an answer to an older request
all end as `forged`, also one from before a restart, whose numbers begin anew while the key may be the old one:

```gabbro
layout Transfer { number: u64 at 0; amount: u64 at 8; }
layout Receipt { balance: u64 at 0; }

declare bank: party;
declare ask_bank: signed_question[Transfer, Receipt] to bank;

pub fn transfer(k: &key[.authenticate], number: u64, amount: u64) -> u64 else crypto.AnswerError
    uses ask ask_bank, wait event, machine
{
    let pending = ask_bank.ask(Transfer(number, amount), key: k);
    return pending.wait_signed(until: time.seconds(3).from_now())?.balance;
}
```

**Cost.** An operation of a signed question, of a key or of `crypto` without `costs` takes at most `16_000 + 1200 * b`
steps, `b` the bytes of its slices, and `3_200_000` more if it signs, verifies a signature or belongs to an exchange.

```gabbro
// gabbro/core.gab, continued
pub union key_purpose { authenticate; wrap; sign; derive; authenticate_raw; sign_raw; exchange; sector; }
/// Signs the request; `wait_signed` verifies, and returns only the answer to this request.
@fresh pub fn signed_question.ask(self: &Self, value: Q, key: &key[.authenticate]) -> pending[Self];
@ends pub fn pending.wait_signed[Q: wire, R: wire](
    self: pending[signed_question[Q, R]],
    until: deadline
) -> R else crypto.AnswerError
    uses wait event;
// gabbro/crypto.gab
/// Hides and signs; it owns the counter that makes each nonce, so none is used twice.
@opaque(.linear) pub record Sealer[A: Sealing];
@opaque(.linear) pub record Opener[A: Sealing];
pub record Forged; pub record Used; pub record Exhausted;
pub union AnswerError { timeout(Timeout); forged(Forged); }
/// `LONGEST` bytes in one message, `MOST` under one key.
pub interface Sealing {
    const KEY: usize; const NONCE: usize in 8 ..= 24; const TAG: usize; const LONGEST: usize; const MOST: u64;
}
pub record Aes128Gcm; pub record Aes256Gcm; pub record ChaCha20Poly1305;
implement Sealing for Aes128Gcm {
    const KEY: usize = 16; const NONCE: usize = 12; const TAG: usize = 16; const LONGEST: usize = 0xF_FFFF_FFE0;
    const MOST: u64 = 1 << 38;
}
implement Sealing for Aes256Gcm {
    const KEY: usize = 32; const NONCE: usize = 12; const TAG: usize = 16; const LONGEST: usize = 0xF_FFFF_FFE0;
    const MOST: u64 = 1 << 38;
}
implement Sealing for ChaCha20Poly1305 {
    const KEY: usize = 32; const NONCE: usize = 12; const TAG: usize = 16; const LONGEST: usize = 0x3F_FFFF_FFC0;
    const MOST: u64 = 1 << 62;
}
@ends pub fn key.free(self: Self);
// also: Opener.free, Sealer.free, session_secret.free
@fresh pub fn key.generate() -> Self uses random;
/// For a key that comes from outside. The expected type tells the purpose, `let k: key[.sign] = key.import(&bytes);`.
@fresh pub fn key.import(bytes: &[32]secret[u8]) -> Self;
@fresh pub fn key.derive(self: &key[.derive], context: tag_context_name) -> Self;
/// The purpose of `other` goes into the key that wraps it, so the bytes unwrap to nothing else.
pub fn key.wrap(self: &key[.wrap], other: &Self) -> [40]u8;
@fresh pub fn key.unwrap(self: &key[.wrap], bytes: &[40]u8) -> Self else Forged;
@constant_time pub fn key.tag(self: &key[.authenticate], context: tag_context_name, data: &[]u8) -> [16]u8;
pub fn key.verify(self: &key[.authenticate], context: tag_context_name, data: &[]u8, tag: &[16]u8) else Forged;
@constant_time pub fn key.sign(self: &key[.sign], context: tag_context_name, data: &[]u8) -> [64]u8;
pub fn key.public(self: &key[.sign]) -> [32]u8;
/// The same for a context with `raw: true`.
@constant_time pub fn key.tag_raw(self: &key[.authenticate_raw], context: tag_context_name, data: &[]u8) -> [32]u8;
/// `tag` is the first bytes of it, as many as the protocol sends.
pub fn key.verify_raw(self: &key[.authenticate_raw], context: tag_context_name, data: &[]u8, tag: &[]u8) else Forged
    requires tag.len >= 16 && tag.len <= 32;
@constant_time pub fn key.sign_raw(self: &key[.sign_raw], context: tag_context_name, data: &[]u8) -> [64]u8;
pub fn key.public_raw(self: &key[.sign_raw]) -> [32]u8;
pub fn verify_signature(public: &[32]u8, context: tag_context_name, data: &[]u8, signature: &[64]u8) else Forged;
@constant_time pub fn hash(data: &[]u8) -> [32]u8;
@fresh pub fn key.import_sector(bytes: &[64]secret[u8]) -> key[.sector];
/// XTS-AES-256 with the number of the sector as tweak.
pub fn key.seal_sector(self: &key[.sector], number: u128, text: &[]secret[u8], sealed: &out []u8)
    requires sealed.len == text.len && text.len % 16 == 0 && text.len > 0;
pub fn key.open_sector(self: &key[.sector], number: u128, sealed: &[]u8, text: &out []secret[u8])
    requires text.len == sealed.len && sealed.len % 16 == 0 && sealed.len > 0;
@fresh pub fn Sealer.generate() -> (sealer: Self, opener: Opener[A]) uses random;
@fresh pub fn Opener.import(bytes: &[A.KEY]secret[u8]) -> Self;
/// As `key.wrap`, with the algorithm in the place of the purpose.
pub fn Opener.wrap(self: &Self, by: &key[.wrap]) -> [A.KEY + 8]u8;
@fresh pub fn Opener.unwrap(by: &key[.wrap], bytes: &[A.KEY + 8]u8) -> Self else Forged;
pub fn nonce[A: Sealing](start: &[A.NONCE]u8, number: u64) -> [A.NONCE]u8;  // The nonce of message `number`
/// Encrypts `text`, covers `data` as well, and returns the number of the message and the tag.
pub fn Sealer.seal(
    self: &mut Self,
    data: &[]u8,
    text: &[]secret[u8],
    sealed: &out []u8
) -> (number: u64, tag: [A.TAG]u8) else Exhausted
    requires text.len == sealed.len && text.len <= A.LONGEST;
/// Before the tag is verified nothing of the text is visible.
pub fn Opener.open(
    self: &Self,
    nonce: &[A.NONCE]u8,
    data: &[]u8,
    sealed: &[]u8,
    tag: &[A.TAG]u8,
    text: &out []secret[u8]
) else Forged
    requires text.len == sealed.len && text.len <= A.LONGEST;
/// A secret half and a public one.
@fresh pub fn exchange_begin[P: party]() -> (mine: key[.exchange], public: [32]u8) uses random;
/// Forged for a half that makes the common value zero.
@ends pub fn key.finish(
    self: key[.exchange],
    theirs: &[32]u8,
    salt: &[]secret[u8],
    before: &[]secret[u8],
    behind: &[]secret[u8]
) -> session_secret[.began] else Forged;
/// The whole part of the end that answers; `public` goes back.
@fresh pub fn exchange_answer[P: party](
    theirs: &[32]u8,
    salt: &[]secret[u8],
    before: &[]secret[u8],
    behind: &[]secret[u8]
) -> (agreed: session_secret[.answered], public: [32]u8) else Forged
    uses random;
/// What this end knows of a secret: that both have it and which of them it is, or who seals under it.
pub union Side { began; answered; mine; theirs; }
/// Fails for a label used before, as the next ones do; `sealer` and `opener` use the labels `key` and `iv`.
@fresh pub fn session_secret.derive(self: &mut Self, label: &[]u8, context: &[]u8) -> Self else Used
    requires label.len <= 249 && context.len <= 255;
/// With an empty context.
@fresh pub fn session_secret.mac_key(self: &mut Self, label: &[]u8) -> key[.authenticate_raw] else Used
    requires label.len <= 249;
pub fn session_secret.export(self: &mut Self, label: &[]u8, context: &[]u8) -> [32]secret[u8] else Used
    requires label.len <= 249 && context.len <= 255;
@fresh pub fn session_secret.directions(
    self: &mut Self,
    label: &[]u8,
    context: &[]u8
) -> (mine: session_secret[.mine], theirs: session_secret[.theirs]) else Used
    requires (S == .began || S == .answered) && label.len <= 249 && context.len <= 255;
@fresh pub fn traffic_keys.directions[S: Side](
    self: &traffic_keys,
    s: &mut session_secret[S],
    context: &[]u8
) -> (mine: session_secret[.mine], theirs: session_secret[.theirs]) else Used
    requires (S == .began || S == .answered) && context.len <= 255;
pub fn session_secret.extract(self: Self, input: &[]secret[u8]) -> Self;  // HKDF-Extract with this secret as the salt
/// The same two steps on bytes, for what a protocol does before the agreement.
@constant_time pub fn extract(salt: &[]u8, input: &[]u8) -> [32]u8;
@constant_time pub fn expand(from_secret: &[32]u8, label: &[]u8, context: &[]u8) -> [32]u8
    requires label.len <= 249 && context.len <= 255;
/// With the start value, from the labels `key` and `iv`.
@fresh pub fn session_secret.sealer[A: Sealing](
    self: &mut session_secret[.mine]
) -> (sealer: Sealer[A], start: [A.NONCE]u8) else Used;
@fresh pub fn session_secret.opener[A: Sealing](
    self: &mut session_secret[.theirs]
) -> (opener: Opener[A], start: [A.NONCE]u8) else Used;
```

### 13.4 Erasure, randomness, attestation

Memory and registers that held a labelled value are overwritten when the value ends there: at `free`, at the end of a
block, at the end of a context, in the place that it leaves when it is moved, and before a call that never returns or an
endless loop without `break`, of all that the rest does not use. That costs 16 steps more for each byte. `erase(&mut x)`
does it earlier.

`random.fill(&out x)` and `random.next::[T]()` draw from the declared random source, `declare rng: question[unit,
u64](random: .secret) to random_unit;`, a hosted program without one from its system; the results are secret.

`random.public::[T]()` gives a number for everyone to see, such as the seed of a map. It asks a question of its own,
`declare seeds: question[unit, u64](random: .public) to random_unit;`, which is like any other of level `.public`: the
answer is a word from outside, about which nothing is known, not even that it differs from the last. So a program that
only draws seeds holds no secret and pays for none. What rests on numbers that nobody can guess draws them itself from
the secret source and takes none as an argument: `generate`, `exchange_begin`, `noisy`. And `import` refuses bytes that
become labelled only at the call, since they were public [`key-misuse`].

```gabbro
// gabbro/random.gab
pub union Source { secret; public; }
pub fn fill(x: &out []secret[u8])
    uses random
    costs 1200 * x.len;
pub fn next[T: integer]() -> secret[T] uses random;
pub fn public[T: integer]() -> T uses random;
// gabbro/attest.gab
pub record Proof { bytes: [4096]u8; }
/// States which image runs; `verify` checks the proof of another machine, `extend` records a stage of the start.
pub fn quote(challenge: &[32]u8, until: deadline) -> Proof else Unsupported
    uses wait event
    costs 3_200_000;
pub fn verify(p: &Proof, expected: &[32]u8, challenge: &[32]u8) else crypto.Forged costs 3_200_000;
pub fn extend(measurement: &[32]u8) uses machine;
```

### 13.5 Faults

`protected[T, .detect]`, `.correct` and `.authenticated` store a value with a check, with enough copies to repair it, or
with a tag, in memory as on the stack. Every read has an `else Fault`. What is protected is a value from its `write` to
its `read`; what a program computes in between stays under the promise `.reliable_processor`, or runs more than once, as
below. `declare rules: policy(faults: .single_bit, most_faults: 1);` selects the kind of fault that is masked and how
many of them meet one value or one protected run, one where the policy does not say; without `faults:` `protected` is
refused [`policy-missing`].

```gabbro
// gabbro/core.gab, continued
pub union protection { detect; correct; authenticated; }
pub union fault_kind { single_bit; double_bit; }  // In one word between two reads
pub record Fault;
pub fn protected.new(value: T) -> Self;
pub fn protected.read(self: &Self) -> T else Fault;
pub fn protected.write(self: &mut Self, value: T);
```

**Work that runs more than once** (X29, section 23). `@protected(.detect)` or `@protected(.correct)` stands before a
function or a block. How often it runs follows from the policy and is written nowhere: with at most `f` faults `f + 1`
times to detect one, when all results must agree, and `2f + 1` times to correct them, when the result of more than `f`
runs is taken. Every run reads its inputs again; its stack, its return addresses and its code are under the same check.
A comparison without a result takes the `else` path that the source writes: a function fails with the error `Fault`,
which its error type is or holds, and a block has an `else` behind it.

```gabbro
@protected(.correct)
fn walk(tables: &[512]protected[u64, .correct], at: usize) -> u64 else Fault requires at < 512 {
    return tables[at].read()?;
}
fn entry_of(tables: &[512]protected[u64, .correct]) -> u64 {
    let mut found: u64 = 0;
    @protected(.detect) {
        found = walk(tables, 3) else 0;
    } else {
        return 0;
    }
    return found;
}
```

What a run writes reaches the variables outside only after the comparison. So a protected function or block does nothing
that cannot be repeated: no `uses` but reading, no wait, no message, and no linear value consumed that began outside
[`attribute-impossible`]. A block without `else`, and a function whose error type has no `Fault`, are refused by the
same name.

## 14. Values and computing

### 14.1 The bare names

```gabbro
// gabbro/core.gab, continued
pub interface plain { } pub interface readable { } pub interface copied { } pub interface zeroable { }
pub interface wire { } pub interface any_bits { } pub interface number { } pub interface wide[I: type] { }
pub interface integer { }
pub interface register_word: integer { }
pub interface atomic_word { } pub interface register_value { } pub interface floating { }
pub union optional[T: type] { some(T); none; }
pub union either[A: type, B: type] { left(A); right(B); }
pub record Overflow;
pub record Failed;  // It did not work, and there is no more to say; `?` turns every error into it
pub record Timeout; pub record Busy; pub record Malformed; pub record Unsupported; pub record OutOfMemory;
pub record Outside; pub record Quarantined;
pub record Rejected[T: type] { pub value: T; }
pub record Apart[T: type] { pub left: T; pub right: T; }
pub record NotStarted[F: function] { pub arguments: arguments[F]; }
pub interface Sequence[T: type] {
    /// At most so many values come. It falls with each, so a loop ends.
    fn left(self: &Self) -> usize;
    fn next(self: &mut Self) -> T else Empty ensures self.left() < old(self.left());
}
/// A source that holds something linear. The `for` that it belongs to ends it by `end` (9.3).
pub interface Draining[T: type] {
    fn left(self: &Self) -> usize;
    fn next(self: &mut Self) -> T else Empty
        ensures self.left() < old(self.left())
        ensures else self.left() == 0;
    @ends fn end(self: Self) requires self.left() == 0;
}
pub interface Walk[T: type] {
    fn left(self: &Self) -> usize;
    fn next(self: &mut Self) -> &T from self else Empty ensures self.left() < old(self.left());
}
/// One field of the type `S`, of the type `T`; `fields` stands only as the source of a `for`, for an `S: fields[I]`
/// (section 7.4).
pub record Field[S: type, T: type] { pub name: &[]u8; }
pub fn Field.of(self: &Self, value: &mut? S) -> &mut? T from value;
pub fn fields[S: type]() -> &[]Field[S, S] from core;
/// An error type that makes one of its own of an `E`, for each `?` (section 8).
pub interface caused_by[E: type] { fn of(error: E) -> Self; }
/// A type that keeps a `V` in bits of its own (section 6.6).
pub interface stored[V: plain] {
    fn load(self: &Self) -> V;
    fn store(value: V) -> Self ensures same_bits(result.load(), value);
}
pub record be[T: integer] { raw: T; } pub record inverted[T: plain] { raw: T; }
pub record less_one[T: integer] { raw: T; } pub record units[N: usize, T: integer] { raw: T; }
@constant_time pub fn select[T: plain](condition: bool, yes: T, no: T) -> T;
pub fn same_bits[T: readable](a: T, b: T) -> bool costs 16 * size_of::[T]();
pub fn convert[T: integer, S: integer](x: S) -> T else Overflow;
pub fn wrap[T: integer, S: integer](x: S) -> T;
pub fn saturate[T: number, S: number](x: S) -> T;
pub fn bits_as[T: number, S: number](x: S) -> T;
pub fn size_of[T: type]() -> usize ensures result < target.half;
pub fn precision[T: floating]() -> u32 ensures result >= 8 && result <= 53;
pub fn align_of[T: type]() -> usize ensures result > 0 && result <= 4096;
pub fn costs_of[F: function]() -> usize;
pub fn decode[L: wire](bytes: &mut? []u8) -> &mut? L from bytes else Malformed
    costs 32 + 16 * size_of::[L]();
@constant_time pub fn bytes_of[L: wire](x: &L) -> &[]u8 from x ensures result.len == size_of::[L]();
pub fn erase[T: plain](x: &mut T) costs 16 * size_of::[T]();
pub fn fma[T: wide[floating]](a: T, b: T, c: T) -> T;
pub fn optional.is_some(self: &Self) -> bool {
    return match self {
        .some(_) => true;
        .none => false;
    }
}
pub fn optional.is_none(self: &Self) -> bool { return !self.is_some(); }
pub fn optional.take(self: &mut Self) -> Self
    ensures same_bits(result, old(*self)) && self.is_none();
pub fn optional.or[T: copied](self: Self, value: T) -> T {
    return match self {
        .some(x) => x;
        .none => value;
    }
}
pub fn place.replace[T: type](self: &mut T, value: T) -> T
    ensures same_bits(result, old(*self)) && same_bits(*self, value)
    costs 16 + 4 * size_of::[T]();
pub fn value.copy[T: copied](self: &T) -> T
    ensures same_bits(result, *self)
    costs 16 + 4 * size_of::[T]();
pub fn integer.min[T: wide[number]](self: T, other: T) -> T;  // also: max
@field pub fn slice.len[T: type](self: &[]T) -> usize;
pub fn slice.get[T: type](self: &mut? []T, index: usize) -> &mut? T from self else Outside
    ensures index < self.len && same_bits(*result, self[index])
    ensures else index >= self.len
{
    if index >= self.len { fail Outside(); }
    return &mut? self[index];
}
pub fn slice.first[T: type](self: &mut? []T) -> &mut? T from self else Outside
    ensures self.len > 0 && same_bits(*result, self[0])
    ensures else self.len == 0
{
    return &mut? self.get(0)?;
}
pub fn slice.split[T: type](self: &mut? []T, at_index: usize) -> (left: &mut? []T, right: &mut? []T) from self
    requires at_index <= self.len
{
    return left: &mut? self[0 ..< at_index], right: &mut? self[at_index ..];
}
pub fn slice.swap[T: type](self: &mut []T, i: usize, j: usize)
    requires i < self.len && j < self.len
    ensures same_bits(self[i], old(self[j])) && same_bits(self[j], old(self[i]))
    ensures forall k in 0 ..< self.len: k != i && k != j ==> unchanged(self[k])
    ensures unchanged(elements(self));
/// The bytes are equal; the time tells how many.
pub fn slice.same(self: &[]u8, other: &[]u8) -> bool
    ensures result ==> same_bits(self, other)
    costs 400 + 64 * self.len
{
    if self.len != other.len { return false; }
    for i, x in self
        invariant forall j in 0 ..< i: self[j] == other[j]
    {
        if *x != other[i] { return false; }
    }
    return true;
}
/// Where `value` stands first.
pub fn slice.position(self: &[]u8, value: u8) -> usize else Outside
    ensures result < self.len && self[result] == value
    ensures forall i in 0 ..< result: self[i] != value
    ensures else forall i in 0 ..< self.len: self[i] != value
    costs 400 + 64 * self.len
{
    for i, x in self
        invariant forall j in 0 ..< i: self[j] != value
    {
        if *x == value { return i; }
    }
    fail Outside();
}
pub fn slice.array[N: usize, T: type](self: &mut? []T) -> &mut? [N]T from self
    requires self.len == N
    ensures same_bits(&result[0 ..< N], self);
pub fn slice.fill[T: copied](self: &mut []T, value: T)
    ensures forall i in 0 ..< self.len: same_bits(self[i], value)
    costs 16 * self.len;
pub fn slice.copy_from[T: copied](self: &mut []T, source: &[]T)
    requires self.len == source.len
    ensures forall i in 0 ..< self.len: same_bits(self[i], source[i])
    costs 16 * self.len;
pub fn slice.move_within[T: copied](self: &mut []T, source: usize, target: usize, count: usize)
    requires source + count <= self.len && target + count <= self.len
    ensures same_bits(&self[target ..< target + count], old(&self[source ..< source + count]))
    ensures forall i in 0 ..< self.len: i < target || i >= target + count ==> unchanged(self[i])
    costs 16 * count;
@field pub fn view.extents(self: &Self) -> &[R]usize from self;
@field pub fn view.len(self: &Self) -> usize;
pub fn view.count_of(extents: [R]usize) -> usize costs 16 * R;
pub fn view.of(xs: &mut? []T, extents: [R]usize) -> &mut? Self from xs else Outside
    ensures forall k in 0 ..< R: result.extents[k] == extents[k]
    costs 32 + 32 * R;
pub fn view.row(self: &mut? view[T, 2], i: usize) -> &mut? []T from self
    requires i < self.extents[0]
    ensures result.len == self.extents[1];
pub fn view.plane(self: &mut? view[T, 3], i: usize) -> &mut? view[T, 2] from self
    requires i < self.extents[0]
    ensures result.extents[0] == self.extents[1] && result.extents[1] == self.extents[2];
```

The interfaces of the first lines are implemented by the compiler: `plain`, `readable` and `copied` (section 6.4),
`zeroable` (10.1), `wire` and `any_bits` (12.2), `number`, `integer`, `floating` and `register_word` (`u8` to `u64`) by
the types their names say, `wide[number]`, `wide[integer]` and `wide[floating]` by them and by their vectors,
`atomic_word` by what an atomic holds (11.3), `register_value` by `wire` types, the address of a loan, a
`message_target` and, as part of a register, `bool` and integers of any width. `decode` uses the clause `invariant` of
`L` as its test. `x.replace` is an operation of every mutable place, `copy` of every one that has a copy, `min` and
`max` of every number. Only clauses have `old`, `unchanged`, `written`, `elements`, `distinct`, `ring`, `given`,
`given_empty`, `uniform`, `together`, `objects_of`, `depth_of`.

A type with a range, `u32 in 1 ..= 9`, is `plain`, `copied` and `readable`, and `zeroable` if 0 lies in it. It
implements none of the interfaces with which one computes, `number`, `integer`, `floating`, `register_word` and
`atomic_word`, because their results leave the range: an argument found from a value is the type without its range, and
one that is written is refused [`type-mismatch`]. Only `convert::[u32 in 1 ..= 9](x)` takes it, which fails for what
lies outside.

### 14.2 Computing

Everything in this section is an ordinary function (section 24.1) with the meaning of the middle column, and costs at
most the steps of the last column where no instruction does it. `T` is an integer type of `w` bits in the first table,
but no `i2`, which cannot hold its own width, and a floating type in the next two; a `vec` or `tile` is worked lane by
lane, a clause of a row holds for each lane, and what can fail does so if one lane does. Above 64 bits it is four times
the steps.

**`bits`**

<!-- signatures gabbro.bits | T: integer | w -->
| Function | Result | Steps |
|---|---|---|
| `largest() -> T`, `smallest` | the largest and the smallest number of `T`, `bits.largest::[u32]()` | 0 |
| `width[T: integer]() -> u32` | how many bits a `T` has, `bits.width::[u32]()` is 32 | 0 |
| `count_ones(x: T) -> T ensures result <= w` | how many bits of `x` are 1 | 32 |
| `leading_zeros(x: T) -> T ensures result <= w && (x != 0 ==> result < w)`, `trailing_zeros` | the zeros above the highest, below the lowest 1; `w` for 0 | 64 |
| `is_power_of_two(x: T) -> bool ensures result == (x != 0 && x & (x -% 1) == 0)` | exactly one bit of `x` is 1 | 24 |
| `rotate_left(x: T, count: u32) -> T`, `rotate_right` | bit `i` moves to place `(i + count) % w`, `(i - count) % w` | 24 |
| `choose(m: T, a: T, b: T) -> T` | the bits of `a` where `m` is 1, of `b` where it is 0 | 8 |
| `reverse_bits(x: T) -> T`, `reverse_bytes` | bit `i` moves to place `w - 1 - i`; the same for bytes | 72 |
| `extract(x: T, low: u32, count: u32) -> T requires low + count <= w` | the `count` bits of `x` from bit `low`, moved to bit 0 | 24 |
| `insert(x: T, low: u32, count: u32, value: T) -> T requires low + count <= w` | `x` with those bits replaced by the lowest of `value` | 40 |
| `deposit(x: T, mask: T) -> T` | the lowest bits of `x`, in order, at the places where `mask` is 1; 0 elsewhere | 32 * w |
| `collect(x: T, mask: T) -> T` | the inverse: the bits of `x` at the places where `mask` is 1, side by side from bit 0 | 32 * w |
| `multiply_wide(a: T, b: T) -> (low: T, high: T)` | `a * b == high * 2^w + low` | 12 |
| `divide_wide(high: T, low: T, by: T) -> (quotient: T, rest: T) requires high < by` | `high * 2^w + low == quotient * by + rest`, `rest < by` | 32 * w |
| `add_carry[T: register_word](a: T, b: T, carry: bool) -> (sum: T, carry: bool) ensures result.sum + select(result.carry, 1 << w, 0) == a + b + select(carry, 1, 0)` | the sum of `w` bits and the carry above it | 24 |
| `sub_borrow[T: register_word](a: T, b: T, borrow: bool) -> (difference: T, borrow: bool) ensures result.difference - select(result.borrow, 1 << w, 0) == a - b - select(borrow, 1, 0)` | the difference, and whether it lay below 0 | 24 |
| `add_words[T: register_word, N: usize](sum: &mut [N]T, a: &[N]T, b: &[N]T, carry: bool) -> bool`, `sub_words` | `add_carry` for each word from the lowest, the carry kept in the flags where there are some; the last carry | 32 * N |
| `multiply_add_words[T: register_word, N: usize](sum: &mut [N]T, a: &[N]T, b: T, carry: T) -> T` | `sum + a * b + carry`, the words from the lowest; the word above the last. Both rows of carries stay in the flags where there are two | 48 * N |
| `carryless_multiply(a: T, b: T) -> (low: T, high: T)` | the product of `a` and `b` as polynomials over single bits | 32 * w |
| `checksum32c(state: u32, x: T) -> u32` | the remainder by the polynomial `0x1EDC6F41`, bits reflected, bytes of `x` from the lowest; no inversion | 24 * w |
| `checksum32(state: u32, x: T) -> u32` | the same by the polynomial `0x04C11DB7`, that of Ethernet and zlib | 48 * w |

**`float` and `math`.** `S`, `I` are types of the result; `.nearest` takes the even one of two equally near.

```gabbro
// gabbro/float.gab
pub union Rounding { nearest; up; down; toward_zero; }
```

<!-- signatures gabbro.float | T: floating -->
| Function | Result | Steps |
|---|---|---|
| `add(a: T, b: T, r: Rounding) -> T`, `sub`, `mul`, `div` | the exact result, rounded to `r` | 1200 |
| `sqrt(a: T, r: Rounding) -> T` | the exact root, rounded to `r`; NaN below zero | 2000 |
| `fma(a: T, b: T, c: T, r: Rounding) -> T` | `a * b + c`, rounded once | 1200 |
| `round_to_int(x: T, r: Rounding) -> T` | the whole number next to `x` towards `r` | 20 |
| `round_to[S: number, T: wide[number]](x: T, r: Rounding) -> S` | `x`, an integer or a float, in the float type `S` | 20 |
| `to_integer[I: integer](x: T, r: Rounding) -> I else Overflow` | the same as an integer; fails for a NaN or a result outside `I` | 20 |
| `is_nan[T: floating](x: T) -> bool` | `x != x`; for vectors `simd.equal(v, v)` is the mask of the others | 8 |
| `infinity() -> T`, `largest`, `smallest_normal` | positive infinity; the largest finite number; the smallest that is not subnormal | 0 |

<!-- signatures gabbro.math | T: floating -->
| Function | Result | Steps |
|---|---|---|
| `sqrt(x: T) -> T` | as `float.sqrt(x, .nearest)` | 2000 |
| `copy_sign(x: T, sign: T) -> T`, `abs(x: T) -> T` | `x` with the sign of `sign`; without a sign | 8 |
| `sin(x: T) -> T`, `cos`, `tan`, `arc_sine`, `arc_cosine`, `tanh`, `exp`, `exp2`, `log`, `log2` | the exact value of the function, rounded to nearest; NaN outside its domain | 12_000 |
| `exp_less_one(x: T) -> T`, `log_one_plus`, `log10`, `error_function` | `exp(x) - 1`, `log(1 + x)`, the logarithm to base 10, erf, in the same way | 12_000 |
| `power(x: T, y: T) -> T`, `arc_tangent` | `x` to the power `y`; the angle of the point with the coordinates `y` and `x` | 24_000 |
| `remainder(x: T, y: T) -> T` | `x - n * y`, exact, `n` the quotient rounded toward zero; NaN for `y == 0` | 24_000 |

From `sin` to `arc_tangent` the steps hold for `f16`, `bf16` and `f32`; for `f64` these functions have no bound that the
checker knows. Rounding to nearest takes as many digits as the argument needs, and how many that are at most is not
known for all of them. Code of `f64` that owes a bound (section 22.8) calls `approx`.

**`approx`.** Each gives some value within the bound of its row for `n = BITS` (section 6.3). `precision::[T]()` is the
number of bits a `T` holds: 11 for `f16`, 8 for `bf16`, 24 for `f32`, 53 for `f64`.

<!-- signatures gabbro.approx | T: floating | error -->
| Function | Bound | Domain | Steps |
|---|---|---|---|
| `reciprocal[BITS: u32](x: T) -> T requires BITS <= precision::[T]() - 2`, `reciprocal_sqrt`, `exp`, `exp2`, `tanh` | relative | - | 4000 |
| `log[BITS: u32](x: T) -> T requires BITS <= precision::[T]() - 2`, `log2` | larger | - | 4000 |
| `sin[BITS: u32](x: T) -> T requires BITS <= precision::[T]() - 2`, `cos` | absolute | 128.0 | 4000 |
| `power[BITS: u32](x: T, y: T) -> T requires BITS <= precision::[T]() - 2` | relative | - | 8000 |

**`simd`.** A vector is built, read and combined without a function (section 6.3); these move lanes and memory.

```gabbro
// gabbro/simd.gab
pub fn chunks[T: number](xs: &[]T) -> passes[chunk[T, .native]] from xs;
pub fn chunks_of[N: usize, T: number](xs: &[]T) -> passes[chunk[T, N]] from xs requires N > 0;
@field pub fn chunk.start(self: &Self) -> usize ensures result < target.half;
@field pub fn chunk.len(self: &Self) -> usize ensures result > 0;
pub fn chunk.load(self: &Self) -> vec[T, N]
    requires self.len == N
    costs 16 * N;
pub fn chunk.load_or(self: &Self, fill: T) -> vec[T, N] costs 16 * N;
pub fn chunk.present(self: &Self) -> mask[N] costs 16 * N;
pub fn chunk.store(self: &mut Self, value: vec[T, N]) costs 16 * N;
pub fn load[N: usize, T: number](xs: &[]T) -> vec[T, N]
    requires xs.len >= N
    costs 16 * N;
/// For elements that lie in groups of K, such as the colours of a pixel: lane i of vector k is xs[K * i + k].
pub fn load_groups[K: usize, N: usize, T: number](xs: &[]T) -> [K]vec[T, N]
    requires xs.len >= K * N
    costs 16 * K * N;
pub fn store_groups[T: number, K: usize, N: usize](xs: &mut []T, parts: &[K]vec[T, N])
    requires xs.len >= K * N
    costs 16 * K * N;
/// The first N elements; lanes past the end of xs hold fill.
pub fn load_or[N: usize, T: number](xs: &[]T, fill: T) -> vec[T, N] costs 16 * N;
pub fn store[T: number, N: usize](xs: &mut []T, value: vec[T, N])
    requires xs.len >= N
    costs 16 * N;
pub fn load_at[T: number, N: usize](xs: &[]T, index: vec[u32, N]) -> vec[T, N] else Outside
    costs 16 * N;
/// Stores nothing if one index is outside; of equal indices the highest lane wins.
pub fn store_at[T: number, N: usize](xs: &mut []T, index: vec[u32, N], value: vec[T, N]) else Outside
    costs 16 * N;
```

<!-- signatures gabbro.simd | T: number, N: usize -->
| Function | Result | Steps |
|---|---|---|
| `equal(a: vec[T, N], b: vec[T, N]) -> mask[N]`, `less` | lane `i` is `a[i] == b[i]`, `a[i] < b[i]` | 16 * N |
| `mask.to_bits(self: mask[N]) -> bits_of[N] requires N <= 128`; `mask.from_bits(bits: bits_of[N]) -> mask[N]` | bit `i` is lane `i` | 16 * N |
| `mask.any(self: mask[N]) -> bool`, `mask.all` | one lane, every lane is true | 16 * N |
| `mask.count(self: mask[N]) -> usize ensures result <= N` | how many lanes are true | 16 * N |
| `mask.first(self: mask[N]) -> usize else Outside ensures result < N && result < 65_536` | the first true lane | 16 * N |
| `choose(m: mask[N], yes: vec[T, N], no: vec[T, N]) -> vec[T, N]` | lane `i` is `select(m[i], yes[i], no[i])` | 16 * N |
| `shuffle[P: lane_pattern](a: vec[T, N], b: vec[T, N]) -> vec[T, N]` | lane `i` is lane `P[i]` of `a` followed by `b` | 16 * N |
| `table_lookup[I: integer, M: usize](table: vec[T, N], index: vec[I, M]) -> vec[T, M]` | lane `i` is `table[index[i]]`, or 0 where `N` or more, or less than 0, stands in `index[i]` | 16 * M |
| `compress(v: vec[T, N], m: mask[N]) -> vec[T, N]` | the lanes where `m` is true, side by side from lane 0; then 0 | 16 * N |
| `expand(v: vec[T, N], m: mask[N]) -> vec[T, N]` | the inverse: the first lanes of `v` at the places where `m` is true; 0 elsewhere | 16 * N |
| `reduce_add(v: vec[T, N]) -> T`, `reduce_min`, `reduce_max` | neighbours are combined in pairs until one lane is left; integers wrap | 16 * N |
| `widen_low[W: number, H: usize](v: vec[T, N]) -> vec[W, H] requires N == 2 * H`, `widen_high` | the lower, the upper half of the lanes in the wider type `W` | 16 * N |
| `pack[S: number, D: usize](a: vec[T, N], b: vec[T, N]) -> vec[S, D] requires D == 2 * N` | `saturate` of each lane of `a`, then of `b` | 32 * N |
| `multiply_high[T: wide[integer]](a: vec[T, N], b: vec[T, N]) -> vec[T, N]` | `(a[i] * b[i]) >> w` | 16 * N |
| `multiply_fixed[T: wide[integer]](a: vec[T, N], b: vec[T, N]) -> vec[T, N]` | the product of fractions, `(a[i] * b[i] + 2^(w - 2)) >> (w - 1)`, and the largest `T` where both are the smallest one; `T` is signed | 32 * N |
| `multiply_fixed_wrapping[T: wide[integer]](a: vec[T, N], b: vec[T, N]) -> vec[T, N]` | the same, but the smallest `T` in that case | 32 * N |
| `average[T: wide[integer]](a: vec[T, N], b: vec[T, N]) -> vec[T, N]` | `(a[i] + b[i] + 1) >> 1`, exact | 16 * N |
| `absolute_difference(a: vec[T, N], b: vec[T, N]) -> vec[T, N]` | the distance of `a[i]` and `b[i]`; wraps for signed lanes | 16 * N |
| `sum_differences[S: integer, M: usize, T: integer](total: vec[S, N], a: vec[T, M], b: vec[T, M]) -> vec[S, N] requires M % N == 0` | lane `i` is `total[i]` plus the `M / N` distances of `a[k]` and `b[k]` of its part, wrapping | 32 * M |
| `affine_bytes[M: usize](v: vec[u8, N], rows: vec[u64, M], add: u8) -> vec[u8, N] requires N == 8 * M` | bit `k` of byte `i` is the parity of `v[i] & r`, `r` byte `7 - k` of `rows[i / 8]`, exchanged where bit `k` of `add` is 1 | 160 * N |
| `dot[S: integer, U: integer, M: usize, T: integer](total: vec[S, N], a: vec[T, M], b: vec[U, M]) -> vec[S, N] requires M % N == 0` | lane `i` is `total[i]` plus the `M / N` products `a[k] * b[k]` of its part, wrapping | 32 * M |

A `&mut` slice gives chunks that can be stored to. `bits_of[N]` is the unsigned type of at least `N` bits, `u8` to
`u128`. A `lane_pattern` is a constant `[N]usize` with numbers below `2 * N`, `const EVEN: [4]usize = [0, 2, 4, 6];`.

**`std.text`.** Text is a row of bytes, by convention UTF-8. A line is a list of parts, each of which says what it is,
and one call writes them all or, where the memory does not suffice, nothing. So it fails in one place, and `write` needs
no heap. A text with holes is that list: `{e}` stands for the parts of `e.printed()`, where `e` is an expression without
a `STRING` in it. The holes are computed from left to right before the call, as arguments are, and none holds a `?`: a
way out of the function stands in the code, never in a text [`exit-impossible`]. Where `[N]Part` is expected, a text
gives an array: its parts, then empty ones; more than `N` are refused [`type-mismatch`]. What a type prints is its
implementation of `Printed`, found when the program is translated; a `secret` has none, so no secret gets into a line.
No number is turned into text before the call that writes it, and nothing is kept behind the caller's back:

```gabbro
// std/text.gab
/// A part of a line. A number has decimal digits, `.hexadecimal` all 16 of them, a fraction the fewest from which
/// `read_float` makes the same number, with an `e` where that is shorter.
pub union Part { text(&[]u8); number(u64); signed(i64); hexadecimal(u64); spaces(usize); fraction(f64);
    fraction_32(f32); rounded(value: f64, digits: u8); }

/// Implemented for every integer type of at most 64 bits, `f32`, `f64`, `&[]u8` and `Part`.
pub interface Printed[N: usize = 1] { fn printed(self: &Self) -> [N]Part from self costs 16 * N; }
```

```gabbro
use std.text.Part, std.text.Printed;

record Point { x: i32; y: i32; }

implement Printed[5] for Point {
    fn printed(self: &Self) -> [5]Part from self {
        return "({self.x}, {self.y})";
    }
}

fn state_of(target: &mut []u8, name: &[]u8, at: Point) -> &[]u8 from target else Outside {
    return text.write(target, "{name} is at {at}\n")?;
}
```

<!-- signatures std.text | -->
| Function | Result | Steps |
|---|---|---|
| `before(a: &[]u8, b: &[]u8) -> bool` | `a` stands before `b` in a dictionary of bytes | 32 * a.len |
| `starts_with(bytes: &[]u8, part: &[]u8) -> bool ensures result ==> part.len <= bytes.len` | the first bytes are `part` | 32 * part.len |
| `find(bytes: &[]u8, part: &[]u8) -> usize else Outside ensures result <= bytes.len && part.len <= bytes.len - result` | where `part` stands first | 32 * bytes.len * (part.len + 1) |
| `field(bytes: &[]u8, separator: u8) -> (first: &[]u8, rest: &[]u8) from bytes ensures result.first.len + result.rest.len <= bytes.len && (bytes.len > 0 ==> result.rest.len < bytes.len)` | what stands before the first `separator` and behind it; all and nothing if there is none | 32 * bytes.len |
| `fields(bytes: &[]u8, separator: u8) -> passes[[]u8] from bytes` | for a `for`: what `field` gives as `first`, again and again, until nothing is left | 64 * bytes.len |
| `words(bytes: &[]u8) -> passes[[]u8] from bytes` | for a `for`: the parts between spaces, tabs and ends of lines, none of them empty | 64 * bytes.len |
| `trim(bytes: &[]u8) -> &[]u8 from bytes ensures result.len <= bytes.len` | without spaces, tabs and line ends at both ends | 32 * bytes.len |
| `is_utf8(bytes: &[]u8) -> bool` | the bytes are UTF-8 | 64 * bytes.len |
| `hash(bytes: &[]u8, seed: u64) -> u64` | SipHash-2-4 with `seed` as both halves of the key | 2400 + 64 * bytes.len |
| `read_integer[I: integer](bytes: &[]u8) -> I else Malformed` | the decimal number that all of `bytes` write | 200 * bytes.len |
| `read_float[F: floating](bytes: &[]u8) -> F else Malformed` | the same for a decimal fraction, `1.5`, `-2`, `1.0e300`, rounded to nearest, and for `inf`, `-inf`, `nan` | unbounded |
| `hexadecimal(value: u64) -> Part from text`, `spaces(count: usize) -> Part from text` | the part of this kind, for a hole: `{text.hexadecimal(x)}`, `{text.spaces(8 -\| name.len)}` | 16 |
| `rounded(value: f64, digits: u8) -> Part from text` | with exactly `digits` digits behind the point, to nearest and of two equally near the even one: `{text.rounded(0.125, 2)}` is `0.12` | 16 |
| `read_hexadecimal(bytes: &[]u8) -> u64 else Malformed` | the number that all of `bytes`, 1 to 16 digits `0` to `9`, `a` to `f` and `A` to `F`, write | 200 * bytes.len |
| `size(parts: &[]Part) -> usize` | the bytes that the parts take | 700 * parts.len |
| `append(target: &mut list.List[u8], parts: &[]Part) else OutOfMemory uses allocate` | all parts behind what `target` holds | 5000 + 1000 * parts.len + 32 * (target.len + size(parts)) |
| `write(target: &mut []u8, parts: &[]Part) -> &[]u8 from target else Outside` | the parts from the start of `target` on; the result is what was written | 1000 * parts.len + 32 * target.len |

**`cipher`.** The steps of FIPS 197, 180-4 and 202 in the names used there, in constant time.

<!-- signatures gabbro.cipher | -->
| Function | Result | Steps |
|---|---|---|
| `aes_round[N: usize](state: vec[u8, N], key: vec[u8, N]) -> vec[u8, N] requires N % 16 == 0`, `aes_last_round` | `MixColumns(ShiftRows(SubBytes(state))) ^ key`, each 16 bytes for themselves; the last without `MixColumns` | 125 * N |
| `aes_inverse_round[N: usize](state: vec[u8, N], key: vec[u8, N]) -> vec[u8, N] requires N % 16 == 0`, `aes_inverse_last_round` | `InvMixColumns(InvSubBytes(InvShiftRows(state))) ^ key`; the last without `InvMixColumns` | 125 * N |
| `aes_key_step[R: usize](key: vec[u8, 16]) -> vec[u8, 16]` | the next round key of AES-128 with the round constant `R` | 1000 |
| `sha256_rounds(state: vec[u32, 8], words: vec[u32, 4]) -> vec[u32, 8]` | four rounds: `state` is `a` to `h`, `words[t]` is `K[t] + W[t]` | 500 |
| `sha256_schedule(a: vec[u32, 8], b: vec[u32, 8]) -> vec[u32, 4]` | the four words after the sixteen `a`, `b` | 500 |
| `sha512_rounds(state: vec[u64, 8], words: vec[u64, 2]) -> vec[u64, 8]` | two rounds of SHA-512 in the same way | 500 |
| `sha512_schedule(a: vec[u64, 8], b: vec[u64, 8]) -> vec[u64, 2]` | the two words after the sixteen `a`, `b` | 500 |
| `keccak_round(state: [25]u64, constant: u64) -> [25]u64` | one round of FIPS 202, lane `x, y` at `x + 5 * y`, with its round constant | 4000 |
| `multiply_add_low_52[N: usize](total: vec[u64, N], a: vec[u64, N], b: vec[u64, N]) -> vec[u64, N]`, `multiply_add_high_52` | `total[i]` plus bits 0 to 51, 52 to 103 of the product of the lowest 52 bits of `a[i]` and `b[i]`, wrapping | 32 * N |

### 14.3 Collections, files, connections

These modules are ordinary Gabbro text in the folder [std](../std/README.md). Their types own memory, so each ends by
`free` or `close`, or is taken apart where its values are linear.

| Module | Type | Operations |
|---|---|---|
| [`std.list`](../std/list.gab) | `List[T]`, an array that grows | `List.create(room)`, `List.of(&xs)`, `push(v)`, `append(&xs)`, `pop()`, `swap_remove(i)`, `items()`, `items_mut()`, `len`, `reserve(n)`, `clear()` |
| [`std.deque`](../std/deque.gab) | `Deque[T]`, a row that grows and shrinks at both ends | `Deque.create(room)`, `push_back(v)`, `push_front(v)`, `pop_front()`, `pop_back()`, `get(i)`, `len`; `for v in row { }` empties it |
| [`std.map`](../std/map.gab) | `Map[K, V]`; a `K: Key` is looked up by what names it, `K.N`: a number by itself, a `List[u8]` or `Short` by a text | `Map.create(room, seed)`, `get(n)`, `get_mut(n)`, `has(n)`, `get_or_put(k, v)`, `put(k, v)`, `remove(n)`, `entries()`, `len`, `take_all()` |
| [`std.ordered`](../std/ordered.gab) | `OrderedMap[K, V, F]`, entries in the order of a `Less[K.N]`, balanced | `OrderedMap.create(f)`, `get(n)`, `get_mut(n)`, `put(k, v)`, `remove(n)`, `first()`, `last()`, `next_key(n)`, `entries()`, `range(lo, hi)`, `len` |
| [`std.sorted`](../std/sorted.gab) | `Sorted[K, V, N]`, at most `N` entries in the order of whole-number keys, in place | `Sorted.new(k, v)`, `put(k, v)`, `get(k)`, `remove(k)`, `holds(k, v)`, `lacks(k)`, `len` |
| [`std.slots`](../std/slots.gab) | `Slots[T]`, objects that come and go in any order, each with a plain `Name` that finds nothing once its object is gone | `Slots.create(room)`, `add(v)`, `get(name)`, `get_mut(name)`, `remove(name)`, `take_all()` |
| [`std.short`](../std/short.gab) | `Short[N]`, text of at most `N` bytes, a `Key` | `Short.of::[N](bytes)`, `text()` |
| [`std.sort`](../std/sort.gab) | `Less[T]`, the type of an order | `sort.ascending(&mut xs)`, `sort.by(&mut xs, f)`; the same `_by_heap` for code that owes a bound |
| [`std.ranking`](../std/ranking.gab) | `Ranking[T, F]`, whose first value in the order `F` is at hand | `Ranking.create(room, f)`, `push(v)`, `pop()`, `first()`, `len` |
| [`std.walks`](../std/walks.gab) | `Chained`, what every walk can do: `kept(test)` leaves out, `turned(f)` changes; `parts(&xs, n)` | `for word in text.words(line).kept(\|a\| a.len > 3) { }` |
| [`std.trees`](../std/trees.gab) | `Way[T]`, a walk through a tree in an arena, however deep it is; `Branches`, what an object names below itself | `trees.create(&tree, root)`, `for step in way.steps() { match step { .enter(i) => ...; .between(i) => ...; .leave(i) => ...; .again(i) => ...; } }` |
| [`std.files`](../std/linux/files.gab), [`std.sockets`](../std/linux/sockets.gab), [`std.ready`](../std/linux/ready.gab) | `Reader`, `Writer`, `Listener`, `Connection`, `Packets`, `Attendant` | below, and in the files |
| [`std.local`](../std/linux/local.gab) | `Local`, `Door`, messages with open files between programs of one machine | `local.pair()`, `Local.open(name)`, `accept(until)`, `send(bytes, files, until)`, `receive(&mut text, &mut files, until)` |
| [`std.rings`](../std/linux/rings.gab) | `Rings`, many reads and writes for one call | `add(file)`, `read(file, at, count)`, `write(file, at, bytes)`, `submit(least)`, `under_way()`, `wait(until)`, `next()`, `ask_to_stop(file)` |
| [`std.programs`](../std/linux/programs.gab) | `Order`, `Running`, `Ending`, other programs | `programs.start(order)`, `ended(until)`, `wait_or_stop(until)`, `stop()`, `ask_to_stop()` |
| [`std.pipes`](../std/linux/pipes.gab) | `Incoming`, `Outgoing`, the end of a pipe that stays here | `pipes.incoming()`, `pipes.outgoing()` give it with the end for the other program; `read`, `read_line`, `write` with `until:`, as of a connection |

**What a container says of its contents** is what a clause has a form for (section 22.7). After `xs.push(v)` a `List`
has `v` last and every older element where it was. What `t.put(k, v)` has put into a `Sorted`, `t.get(k)` returns, and
where `get` fails, nothing is held under `k`; its invariant says that the keys ascend and differ. The library's own
check proves that, a caller gets it with each call. `Map` and `OrderedMap` state their length alone: where a key is
found depends there on the way of its hash through the slots or on a path down a tree, and no clause speaks of either.
Nor does one say that a `put` leaves the entries under all other keys as they were, since it would have to find a place
for each key inside a property over all of them.

```gabbro
use std.sorted.Sorted;

fn remembers(t: &mut Sorted[u32, u64, 64], key: u32) {
    t.put(key, 7) else return;
    let v = t.get(key) else { assert false; }  // `put` has said that `key` is held
    assert v == 7;
}
```

A file is open for one thing, and its type says for which: a `Reader` has no `write`. An error names its cause, so a
program can answer a missing file otherwise than a full disk. A name is text without a zero byte; no file has one with
it, `.not_found`. Bytes that are read are added to a list of the caller, at most `most` where that is a parameter. Every
wait for a connection takes the deadline at which it ends, so many small steps never add up to more. In `uses` each has
`allocate`, `ask host.system` and, unless the call returns at once, `wait event`.

```gabbro
// std/linux/files.gab, signatures
/// In a text `{e}` tells it in words.
pub union FileError { not_found; not_allowed; name_taken; no_room; too_long; no_memory(OutOfMemory);
    other(host.Refused); }
pub fn Reader.open(name: &[]u8) -> Reader else FileError;
pub fn Reader.input() -> Reader else FileError;  // The standard input
pub fn Reader.read(self: &mut Reader, target: &mut List[u8]) -> usize else FileError;  // How many came; 0 is the end
/// The whole file, if it has no more than `most` bytes.
pub fn read_all(name: &[]u8, most: usize) -> List[u8] else FileError ensures result.len <= most;
/// For a file that holds a key: the bytes are labelled, and the buffer is erased. Not after `read` or `read_line`.
pub fn Reader.read_secret(self: &mut Reader, target: &mut List[secret[u8]]) -> usize else FileError;
/// Returns when `read` finds something or the end: for the standard input, where somebody else may write.
pub fn Reader.ready(self: &mut Reader, until: deadline) else Timeout;
/// `line` becomes the next line without its end; false at the end of the file. So
/// `while file.read_line(&mut line, most: 4096)? { }` runs over all lines; its measure is `left`, `1 << 62` at first.
pub fn Reader.read_line(self: &mut Reader, line: &mut List[u8], most: usize) -> bool else FileError
    ensures result ==> self.left() < old(self.left());
pub fn Reader.left(self: &Reader) -> u64;
pub fn Reader.size(self: &Reader) -> u64 else FileError;  // also: Writer.size
/// The next byte that is read or written is `place`, counted from the start.
pub fn Reader.seek(self: &mut Reader, place: u64) else FileError requires place < 1 << 63;
pub fn Writer.seek(self: &mut Writer, place: u64) else FileError requires place < 1 << 63;
pub fn Reader.close(self: Reader);
pub fn Writer.create(name: &[]u8) -> Writer else FileError;  // Empty; what the file held before is gone
pub fn Writer.append_to(name: &[]u8) -> Writer else FileError;
/// The standard output. What is written waits in a buffer until it is full, or until `flush` or `finish`.
pub fn Writer.output() -> Writer else FileError;
pub fn Writer.write(self: &mut Writer, bytes: &[]u8) else FileError;
pub fn Writer.print(self: &mut Writer, parts: &[]text.Part) else FileError;  // A text with holes
pub fn Writer.flush(self: &mut Writer) else FileError;
/// Returns when what was written would survive a loss of power, as far as the system and the disk keep their word.
pub fn Writer.sync(self: &mut Writer) else FileError;
/// Ends the file whatever happens; the error is that of the last bytes in the buffer.
pub fn Writer.finish(self: Writer) else FileError;
pub fn Writer.discard(self: Writer);  // What waits in the buffer is lost: the way out after a failure
/// One text to the standard output, at once. Many of them go through `Writer.output()`.
pub fn print(parts: &[]text.Part) else FileError;
/// A word to whoever runs the program. If the system does not take it, nobody is left to be told, so it is lost.
pub fn print_error(parts: &[]text.Part);
/// The same as the last word of a program that did not do its work: the result is 1, for `return files.give_up(...)`.
pub fn give_up(parts: &[]text.Part) -> u8;
pub fn remove(name: &[]u8) else FileError;  // also: create_folder, remove_folder
pub fn rename(old: &[]u8, new: &[]u8) else FileError;  // `new` replaces a file of that name in one step
/// Returns when what was made, renamed or removed in `folder` would survive a loss of power as well.
pub fn sync_folder(folder: &[]u8) else FileError;
/// The names in a folder, each with a zero behind it.
pub fn names_in(folder: &[]u8, target: &mut List[u8]) else FileError;
/// A `Handle` is an open file or an end of a pipe that is not used here: it is given to a program, closed by `close`,
/// or becomes a `Reader` or `Writer` by `reader` or `writer`.
pub fn Handle.open(name: &[]u8) -> Handle else FileError;
pub fn Handle.nothing() -> Handle else FileError;  // Reads nothing, and what is written is gone
// std/linux/programs.gab, signatures
pub record Order {
    pub file: &[]u8;  // From `folder` if it does not begin with `/`; never looked for in PATH
    pub arguments: &[]&[]u8 = &[];
    pub variables: &[]&[]u8 = &[];  // Its whole environment, each `NAME=value`
    pub folder: &[]u8 = ".";
    pub input: Stream = .nothing;
    pub output: Stream;
    pub errors: Stream;
}
pub union Stream { nothing; same; given(files.Handle); }
pub fn start(order: Order) -> Running else StartError;
pub const MOST: usize = 16;  // Handles of one program, its three streams included
/// The same with `others` as the handles 3, 4 and so on.
pub fn start_giving(order: Order, mut others: List[files.Handle]) -> Running else StartError
    requires others.len <= MOST - 3;
pub fn Running.ended(self: &mut Running, until: deadline) else Timeout;
pub fn Running.ask_to_stop(self: &Running);
/// The two ways to be rid of a program; both tell how it ended. One that still runs at `until` is stopped.
pub fn Running.wait_or_stop(self: Running, until: deadline) -> Ending else host.Refused;
pub fn Running.stop(self: Running) -> Ending else host.Refused;  // At once, where it stands
pub union Ending { code(u32); stopped(u32); }
// std/linux/pipes.gab, signatures
/// A pipe to another program. `there` is given away; `here` is a `Reading`, or a `Writing`, as below, and has `close`.
pub fn incoming() -> (here: Incoming, there: files.Handle) else sockets.SocketError;
pub fn outgoing() -> (here: Outgoing, there: files.Handle) else sockets.SocketError;
// std/linux/sockets.gab, signatures
/// `{e}` tells it in words too.
pub union SocketError { timeout(Timeout); closed; refused; unreachable; in_use; not_allowed; too_long;
    no_memory(OutOfMemory); other(host.Refused); }
pub union Host { four(u32); six([16]u8); }
pub record Address { pub host: Host; pub port: u16; }
pub const EVERY: Host = .six([0; 16]);  // All addresses of this machine; the machine itself
pub const HERE: Host = .four(0x7F00_0001);
/// Several contexts may listen at one address, each with a listener of its own.
pub fn Listener.open(address: Address) -> Listener else SocketError;
pub fn Listener.accept(self: &mut Listener, until: deadline) -> Connection else SocketError;
pub fn Listener.close(self: Listener);  // also: Connection.close, Incoming.close, Outgoing.close, Packets.close
/// `c.peer` is the address of the other end.
pub fn Connection.open(address: Address, until: deadline) -> Connection else SocketError;
/// A `Connection`, its half `Incoming`, and a pipe that is read.
pub interface Reading {
    /// Its socket, and what has arrived and is not yet read.
    fn source(self: &mut Self) -> Source from self;
    /// Appends what has arrived to `target` and tells how many bytes; waits for the first, 0 is the end.
    fn read(self: &mut Self, target: &mut List[u8], until: deadline) -> usize else SocketError;
    /// Fills `target`; an end of the connection before that is `.closed`.
    fn read_exactly(self: &mut Self, target: &out []u8, until: deadline) else SocketError;
    fn read_line(self: &mut Self, line: &mut List[u8], most: usize, until: deadline) else SocketError;
}
/// A `Connection`, its half `Outgoing`, and a pipe that is written.
pub interface Writing {
    fn sink(self: &mut Self) -> Sink from self;
    /// Returns when the system has taken all bytes; whether they arrive only an answer of the other side tells.
    fn write(self: &mut Self, bytes: &[]u8, until: deadline) else SocketError;
    fn write_all(self: &mut Self, parts: &[]&[]u8, until: deadline) else SocketError;  // The parts in one call
    fn write_file(self: &mut Self, file: &files.Handle, count: usize, until: deadline) -> usize else SocketError;
}
pub fn Connection.finish(self: &mut Connection);  // Nothing more comes from here; reading goes on
/// Two halves, so that one context reads while another one writes; `outgoing.finish()` ends its half.
pub fn Connection.split(self: Connection) -> (incoming: Incoming, outgoing: Outgoing) else Rejected[Connection];
/// Single messages of at most `LONGEST` bytes, which may be lost, doubled or overtaken.
pub fn Packets.open(address: Address) -> Packets else SocketError;
pub fn Packets.send(self: &mut Packets, to: Address, bytes: &[]u8) else SocketError;  // Does not wait
/// Tells who sent the message, as far as the network can be believed.
pub fn Packets.receive(
    self: &mut Packets,
    target: &out []u8,
    until: deadline
) -> (length: usize, from: Address) else SocketError
    ensures written(target) == result.length;
/// A second owner of the same address, so that one context receives while another one sends.
pub fn Packets.twin(self: &Packets) -> Packets else SocketError;
```

**Other programs.** The arguments are values and stay apart, whatever stands in them; there is no shell and no form that
takes one line. What a program gives away it no longer has, so whoever reads the other end of a pipe finds its end:

```gabbro
use std.list.List, std.pipes, std.pipes.Incoming, std.programs.Order;

declare app: domain(memory: 8 * MiB);

/// What the compiler `file` says of itself.
fn version_of(file: &[]u8) -> List[u8] else Failed {
    let (here: mut answer, there) = pipes.incoming()?;
    defer answer.close();
    let order = Order(file, arguments: &["--version"], output: .given(there), errors: .nothing);
    let program = programs.start(order)?;
    defer { let _ = program.stop() else { } }
    let mut said = List.create::[u8](256)?;
    defer else said.free();
    let until = time.seconds(5).from_now();
    loop bounded until {
        if answer.read(&mut said, until)? == 0 { return said; }
    } else fail Failed();
}
```

A `Running` is linear, so no program is started and forgotten [`value-leaked`], and both ways to be rid of one come to
an end: a program can fill a pipe that nobody reads any more, or wait for input that never comes, so none waits for its
end without a deadline. If the program that started it ends first, by a crash for instance, the new one goes on.
[tools/together](../examples/language/tools/together.gab) runs the lines of a file side by side.

## 15. Time and budgets

Every operation that may wait takes `until:`, a `deadline`, which is passed on as a value and not renewed at every
level. A deadline is a name for a moment: it has no `==` and no order and does not cross to a party [`type-mismatch`],
[`outside-type`]; section 13.1 says who learns what from it.

**An `Instant`** is a reading of the clock, for programs that measure. Instants are compared, `time.between(a, b)` is
the time from one to the other, and `d.read()` tells which one a deadline names, as a wheel of timers needs. `time.now`
and `d.read` need `clock`, so a domain above `.public` has neither (section 13.1).

**Who ends the wait.** In a kernel a deadline is the time of the counter that the timer compares, in a hosted program
that of the clock of its system. Each wait hands this moment over, to the timer, as `.until` to the system, or to a
timer of the system that is waited for together with the connection, as in
[std/linux/ready.gab](../std/linux/ready.gab). Nobody computes how much is left, so no wait reads the clock.

`with time.limit(d) { ... } else { ... }` runs a block that must end within `d`: interrupts and preemption are off, no
wait, no allocation and no unbounded loop occurs in it, and its bound follows from the duration rows of the target
[`time-unproven`]. If a non-maskable event delays it, the `else` block runs after it. `time.pause_at_least(d)` bounds
from below. `declare control: domain(memory: 512 * KiB, share: 20);` gives a domain at most `memory` bytes and at least
`share` hundredths of each period. The sum of the shares of a processor is at most 100 [`budget-exceeded`]. `ready`
states how many of the `memory` bytes are really there before the entry begins: the host gives them when the program
starts, and if it cannot, the program does not start and says so. More than `memory` is refused [`budget-exceeded`].
Without `ready` nothing is taken before it is used. An allocation takes from the memory that the domain already has
first, and `free` gives back to it. So `ready` changes durations, never a result.

**Steps.** `costs`, `hold_steps`, `share` and `deadline` count the same thing, instructions of the core text:

| Core text | Steps |
|---|---|
| `r = e` | one for each number, each register and each operator in `e`; for an operator on a number of more than 64 bits 8, for its `/` and `%` 200 |
| `if r {`, `while r {` | 1 if the block is entered, else 2 |
| `} else {`, `}`; an instruction, also one that waits; clauses | 1; 1, without the time it waits; 0 |

The `costs` of a kernel are the steps of one lane, those of a batch what the processor does to record it. How long one
step takes at most is a duration row of the target.

**Work that comes back every period** is a loop, so what one pass leaves for the next is a local. The next moment is
counted from the last one and not from now, so it does not drift, and a pass that was late is made up for at once:

```gabbro
declare control: domain(memory: 512 * KiB, share: 20);

layout Motor { position: register[u32, .read] at 0; power: register[u32, .write] at 4; }
interface Axis { declare motor: device[Motor]; }
declare axis: platform[Axis];

fn steer(goal: u32) -> never on worker(count: 1, endless: true) {
    let period = time.milliseconds(1);
    let mut power: u32 = 0;
    let mut next = period.from_now();
    loop {
        time.sleep_until(next);
        next = next.plus(period);
        with time.limit(time.microseconds(50)) {
            let position = axis.motor.position.read();
            power = power -| position / 16 +| goal / 16;
            axis.motor.power.write(power);
        } else { axis.motor.power.write(0); }
    }
}
```

When a pass begins is up to the scheduler, which orders threads and promises no time. What must happen within a fixed
time after a tick is the handler of a timer line with `period:` and `deadline:` (section 16.3).

```gabbro
// gabbro/time.gab
pub record Duration { nanoseconds: u64; }
pub fn Duration.from_now(self: Duration) -> deadline uses machine;
pub record Instant { nanoseconds: u64; }
/// The longest span, about 584 years, where `n` of them are more.
pub fn nanoseconds(n: u64) -> Duration;  // also: microseconds, milliseconds, seconds
pub fn passed(until: deadline) -> bool uses machine;
/// `d` later; the last moment that the clock can show where that is beyond it.
pub fn deadline.plus(self: deadline, d: Duration) -> deadline;
pub fn deadline.read(self: deadline) -> Instant uses clock;
pub fn now() -> Instant uses clock;  // Never runs backwards (row `.monotonic_clock`)
pub fn between(a: Instant, b: Instant) -> Duration;  // Zero where `b` is not after `a`
pub fn Duration.whole_milliseconds(self: Duration) -> u64;  // also: whole_nanoseconds
/// Seconds since the beginning of 1970, UTC, as somebody set them: they may jump, and nothing follows from them.
pub fn date() -> i64 else Unsupported uses clock;
pub fn sleep_until(until: deadline) uses wait event;
@guard pub fn limit(d: Duration) else Timeout uses machine;
pub fn pause_at_least(d: Duration) uses machine;
pub fn pause_until(until: deadline) uses machine;
```

# Part II: Machines

## 16. Kernel

The operations of this section have one meaning on every target; [LANGUAGE.md](LANGUAGE.md) shows how each is realised.
A kernel begins small. This one is whole: it prints a line and halts, and if something goes wrong it says where.

```gabbro
// kernel/hello.gab, whole
use kernel.board.Board, std.text;

declare board: platform[Board];
declare hello: executable(format: .platform, entry: first);

fn first() -> never on arrival(.kernel, stack: 16384) {
    board.console.write("hello\n");
    cpu.stop();
}

/// No lock and no memory: the code that failed may hold the one and have used up the other.
fn broken(x: &cpu.fault) -> never on exception(.fatal, stack: 8192) {
    let mut line: [32]u8 = [0; 32];
    let message = text.write(&mut line, "broken at {text.hexadecimal(x.position())}\n") else { cpu.stop(); }
    board.console.write(message);
    cpu.stop();
}
```

`first` is where the machine enters it, `board` a description that says what the machine has, so the kernel names no
address. **The path from here:**

| Step | The kernel | Read | Program |
|---|---|---|---|
| 1 | prints a line and halts | 21.1, 16.1, 17.1 to its second table, *Faults* in 16.3 | [kernel/hello](../examples/language/kernel/hello.gab), [drivers/ns16550](../examples/language/drivers/ns16550.gab), [platform/virt_arm](../examples/language/platform/virt_arm.gab) |
| 2 | has a timer | the rest of 16.3 to *Levels*, 16.4 to its table | [kernel/ticks](../examples/language/kernel/ticks.gab) |
| 3 | changes between threads | 16.5 to *The scheduler* | [kernel/turns](../examples/language/kernel/turns.gab) |
| 4 | maps memory and runs user programs | 10.4, 10.5, 16.2, 16.6 | [kernel/main](../examples/language/kernel/main.gab) |
| 5 | drives a device that uses memory | 17.1 to 17.4 | [drivers/card](../examples/language/drivers/card.gab) |
| 6 | runs on several processors | 11.2, 16.4 | [kernel/processors](../examples/language/kernel/processors.gab) |

[kernel/tour](../examples/language/kernel/tour.gab) has a short function for each of the first four rows here:

| I want to | I use | Section |
|---|---|---|
| keep interrupts off, reach data of this processor | `with q = cpu.interrupts_off()`; `x.mine_mut(q)` | 16.4 |
| map memory for a program, guest or device | `lend x to y for r`, a `lent[T, Y, r]`, until `take_back` | 10.5, 16.2 |
| start a thread, change to another | `f.prepare(...)`, an `own[execution]`; `cpu.switch(q, next, then)` | 16.5 |
| take the processor from the thread a handler interrupted | `cpu.interrupted(q)`, a `cpu.paused`; `running.switch(next, then)` | 16.3 |
| share data with an interrupt handler; between threads | `locked[T, .interrupt]`; `locked[T]`, or `published[T]` for many readers | 11.2, 11.5 |
| wait for a device or a deadline | a `question` with `by:` its line, or `line.wait(until:)`; `sleep_until` | 12.3, 16.3, 15 |
| write page tables myself | `space.tables()`, `take`, `invalidate`, `set_leaf` | 16.2 |
| run a user program, read its memory | `match user.run(&mut state, &space)`; `user.copy_in` | 16.6 |
| drive a device; tell it to begin | a `layout` with registers; a declared `device[L]`, or `bus.open` for one found at run time; `r.start(v)` | 17.1, 17.4 |
| let a device use memory; take many buffers back | `enable_transfers`, `lend ... for .write` or, for a ring, `.shared`; `loan.address`; `loans.batch` | 17.2, 10.5 |
| choose or build an allocator | `declare heap:`, `declare frames:`; `block` | 16.11 |
| run a guest; load code | `guest.run`; `code.load`, `publish` | 18.1, 18.3 |
| move to another board; use an accelerator | one platform description; `on grid`, `k.dispatch(q, ...)` | 21.1, 19 |

### 16.1 Start

`fn first(handoff: boot.Handoff, q: &mut cpu.quiet) -> never on arrival(.kernel, stack: 16384)` is entered in kernel
mode with translation on, the declared stack, all fields of the parameter filled and interrupts off, which the parameter
`q` states (section 16.4); `on arrival(.processor, stack: n)` is the entry of each further processor, after
`cpu.start(n)`. With `stack: 0` such an entry begins before there is memory for stacks, one frame for each processor in
the image, and goes on by `cpu.continue_in` once it has pages.
[kernel/processors.gab](../examples/language/kernel/processors.gab) has both. An entry of sections 16.1 and 16.3 leaves
out the parameters that it does not use.

The entries of sections 16.1 and 16.3 belong to the domain given by `domain: d`, and without it to one domain `kernel`
of level `public` that holds all memory of the handoff. How control gets there is data of the platform description
(`boot: .direct`, `.firmware`, `.sector`, `.reset`): the compiler generates the path from the state at the entry. A
hosted program has `.hosted` there and starts by `on start`. `boot.Handoff` contains `memory`, which is free and which
`pages.begin` hands to the page allocator, `devices: own[boot.window]` for everything else, and `tables` (section
16.10).

Code that itself runs in an earlier state, such as a loader or a firmware, is written with `on arrival(.mode(width: 16,
translation: false))`. `cpu.continue_in(.kernel, &s, next, stack: k)` changes the state, enters `next`, a function of
the same image, and does not return; every step of the generated sequence is one of the states of the model. `declare
kernel_file: executable(format: .direct, entry: first);` describes a file to build [`limit-exceeded`].

```gabbro
// gabbro/core.gab, continued
/// `.platform` is the file that fits `boot:` of the description.
pub union ExecutableFormat { platform; direct; firmware; sector; reset; hosted; }
// gabbro/boot.gab
pub record Tables { blob: &[]u8; }
pub record Handoff { pub memory: memory; pub devices: own[window]; pub tables: Tables; }
// gabbro/embedded.gab
pub fn program(name: &[]u8) -> &[]u8 from embedded ensures result.len > 0;
pub fn bytes(name: &[]u8) -> &[]u8 from embedded;
// gabbro/cpu.gab
pub union Mode { kernel; monitor; hypervisor; mode(width: u8, translation: bool); }
pub fn continue_in[F: later](m: Mode, s: &space, then: F, stack: own[pages]) -> never uses of F;
```

### 16.2 Address spaces

A mapping is a loan of pages to a place in a space, `lend stack to memory[place] for .read_write` (section 10.5). A page
that is writable and executable at once has no spelling, because `.execute` excludes `.write`; a right that a target
cannot express is refused for that target [`capability-missing`]. A page that a space may write and not read is none
that every processor can express, so `.write` to a space or a guest is refused on every target. `space.activate(q)`
makes a processor translate by a space, and `take_back` invalidates on other processors only where the space was active.
The depth of the tables, the size of large pages and the tags of the translation cache are facts of the platform; a loan
uses the largest page that fits. Several threads may run in one space at the same time: `s.another()` gives one more
owner of it, as for common memory (section 10.5), and every operation but `free` takes a `&space`.

**Tables of the program.** A program that writes its own mapper edits the tables of a space with `translation`, under
the lock inside the space that `with t = s.tables()` takes. An entry owns what it names, so a page is in one entry at
most, and a forgotten table is a leak. [kernel/mapper.gab](../examples/language/kernel/mapper.gab) is such a mapper.

**One translation at a time.** No processor may meet two translations of one address; several architectures leave open
what it then does. So `take` makes an entry `.leaving`, at which `set_leaf` and `set_branch` fail, and it is
`.empty` only when `stale.invalidate` has ended; a mapper can give up the lock before it waits.

Every change of the frame, of the size of a page or of its kind of memory goes this way, in the spaces of programs,
guests and devices. Only a right changes in place, `loan.allow`. `loan.split` inside a large page takes the entry,
waits, and sets smaller ones; an access that comes in between faults, finds `s.state(a)` to be `.leaving`, and is
repeated when the handler returns. A device cannot repeat one, so its loans use large pages only where its unit cuts
them in place (`.device_large_pages`). The kernel cannot wait for itself: a loan to `space.kernel()` uses the smallest
pages, and the kernel's own map of the memory behind `pages` changes only in entries that hold nothing but the pages at
hand.

```gabbro
// gabbro/space.gab
/// The space of the kernel itself; a loan to a place in it maps for the kernel, on every processor.
pub fn kernel() -> &space from space;
@fresh pub fn create() -> own[space] else OutOfMemory uses allocate costs 2400;  // Empty, for a user program or a guest
@fresh pub fn create_guest() -> own[space] else Unsupported
    uses allocate
    costs 2400
    needs .guests;
pub fn space.activate(self: &space, q: &mut cpu.quiet);
pub fn space.state(self: &space, a: u64) -> translation.State;
/// Every processor forgets what it kept of the translation. `machine.refresh` does the same for a guest.
pub fn space.refresh(self: &space)
    uses wait confirmation
    costs 1600 + 400 * cpu.count();
@fresh pub fn space.another(self: &space) -> own[space];
/// The first table, under a sleeping lock. While this guard lives its context lends nothing to the space
/// [`borrow-conflict`].
@guard pub fn space.tables(self: &space) -> &mut translation.table from self uses wait;
/// Ends an owner; the last one only when no loan, entry, `stale` or device needs the space, and no processor has it
/// activated or runs a program in it.
@ends pub fn space.free(self: own[space]) else Rejected[own[space]] costs 2400;
// gabbro/translation.gab
/// Pages that a processor may still reach by an old entry.
@opaque(.linear) pub record Stale;
pub record NoTable;
pub union State { empty; leaving; lent; reserved; branch; leaf(allowed: right, usage: Usage); }
pub union Removed { frame(own[pages]); common(own[common[pages]]); table(own[table]); }
pub const levels: usize in 2 ..= 6;
/// The bytes that one entry of this level maps.
pub fn span(level: usize) -> usize
    requires level < levels
    ensures level == 0 ==> result == pages.size();
@fresh pub fn create(level: usize) -> own[table] else OutOfMemory
    requires level < levels - 1
    ensures result.level == level
    uses allocate
    costs 4000;
@field pub fn table.level(self: &table) -> usize ensures result < levels;
/// The first table may be smaller or larger than the others, and that of a guest again another.
@field pub fn table.entries(self: &table) -> usize ensures result >= 2 && result <= 1 << 16;
/// The entry that leads to address `a`.
pub fn table.index(self: &table, a: u64) -> usize ensures result < self.entries;
/// `reserved` is an entry of the kernel, `lent` one that belongs to a loan. `.leaving` ends by itself and a loan comes
/// from anywhere, so no fact tells of an entry: `set_leaf` and its like look at it themselves and fail unless it is
/// empty.
pub fn table.state(self: &table, i: usize) -> State requires i < self.entries;
pub fn table.child(self: &mut table, i: usize) -> &mut table from self else NoTable
    requires i < self.entries && self.level > 0
    ensures result.level == old(self.level) - 1;
pub fn table.set_leaf(self: &mut table, i: usize, frame: own[pages], allowed: right) else Rejected[own[pages]]
    requires i < self.entries && frame.len == span(self.level)
    requires allowed == .read || allowed == .read_write
    ensures unchanged(self.level, self.entries)
    ensures else unchanged(self.level, self.entries);
/// The same for pages that several entries name.
pub fn table.set_common_leaf(
    self: &mut table,
    i: usize,
    frame: own[common[pages]],
    allowed: right
) else Rejected[own[common[pages]]]
    requires i < self.entries && frame.len == span(self.level)
    requires allowed == .read || allowed == .read_write
    ensures unchanged(self.level, self.entries)
    ensures else unchanged(self.level, self.entries);
/// For `.execute`, as a loan for it: caches are cleaned and every processor fetches anew before it returns.
pub fn table.set_code_leaf(self: &mut table, i: usize, frame: own[common[pages]]) else Rejected[own[common[pages]]]
    requires i < self.entries && frame.len == span(self.level)
    ensures unchanged(self.level, self.entries)
    ensures else unchanged(self.level, self.entries)
    uses wait confirmation
    costs 1600 + 16 * frame.len + 400 * cpu.count();
pub fn table.set_branch(self: &mut table, i: usize, child: own[table]) else Rejected[own[table]]
    requires i < self.entries && child.level + 1 == self.level
    ensures unchanged(self.level, self.entries)
    ensures else unchanged(self.level, self.entries);
pub fn table.clear_usage(self: &mut table, i: usize)
    requires i < self.entries
    ensures unchanged(self.level, self.entries);
/// The entry is `.leaving` until `invalidate` gives the pages or the table, which no processor can reach then. So
/// `state` is asked again before another page is set there. NoTable for an entry that is empty, leaving, lent or
/// reserved, and for a table in which not every entry is empty.
pub fn table.take(self: &mut table, i: usize) -> Stale else NoTable
    requires i < self.entries
    ensures unchanged(self.level, self.entries)
    ensures else unchanged(self.level, self.entries);
@ends pub fn Stale.invalidate(self: Stale) -> Removed else Quarantined
    uses wait confirmation
    costs 1600 + 400 * cpu.count();
```

### 16.3 Interrupts and exceptions

| Form | Meaning |
|---|---|
| `fn f(q: &mut cpu.quiet) on interrupt(line: l, priority: p)` | handler of a line of the platform |
| `line: .timer`, `line: .call`, `line: .counter`, `line: .device_fault` | the timer of this processor; a call from another processor; a counter that ran over (section 16.8); a device that met no page (section 17.3) |
| `fn f() on interrupt(line: l, priority: p, nested: true)` | handler that lines of higher priority interrupt |
| `fn f(index: usize) on interrupt(line: .messages(m), priority: p)` | handler of the messages `m`; `index` tells which and lies below the `count` of `m` |
| `fn f(x: &mut cpu.fault) on exception(.page_fault)` | also `.illegal_instruction`, `.arithmetic`, `.breakpoint`, `.watchpoint`, `.memory_error` |
| `fn f(x: &cpu.fault, q: &mut cpu.quiet) -> never on exception(.fatal, stack: n)` | an event that nothing recovers from |
| `fn f() on interrupt(line: .unmaskable, stack: n)` | cannot be held off, so it gets no `quiet` and takes only `locked[T, .unmaskable]` (section 11.2); the hardware raises it, or another processor by `interrupts.call_unmaskable` |

The compiler generates vectors, frames, the acknowledgement and the end of the interrupt. A handler runs with interrupts
off and has a bound (section 22.8); which locks it takes, and that it never waits, is in section 11.2. A way that ends
in a call of type `never`, such as one that stops the machine after an error, returns to nobody, so its waits and steps
are not counted; the entry `.fatal` consists of such ways. `priority` says which waiting line comes first and what
`cpu.priority(p)` holds off. A handler hands work on through an atomic or `wake`. A line has one handler [`made-twice`].

**Levels.** No line interrupts a handler unless it is `nested: true`; then those of higher `priority` do, and need
`.interrupt_priorities`. Such a handler is given no `quiet` and takes one for a section, `with q =
cpu.interrupts_off()`; a lock of level `.interrupt` lends whoever holds it the highest level, here as everywhere. It
takes the processor from nobody [`wait-misplaced`]. The stack of a processor has room for the largest handler of each
priority [`stack-too-small`].

**A bound for the answer.** `period: p` holds a line off until `p` has passed since its handler began, so no device
takes the whole processor. `deadline: d` lets the checker decide that the handler has ended `d` after its line was
raised [`time-unproven`]: it adds the longest section with interrupts off, the handler, and those of the same and of
higher priority, as often as their `period` admits. The waits at spinning locks are in each of these: waiters are served
in the order of arrival, so one wait is at most `cpu.most - 1` times the longest hold of that lock, which has the waits
inside it. The same sum is taken for a `time.limit`, and for the longest section with interrupts off.

**Faults.** A handler `on exception` runs in the context in whose code the fault arose. `x.cause()` says what happened
and `x.position()` where, a place in the text of the image; `x.address()` is the place in memory, `x.register(r)` a
register of the code, in a program without labels [`flow-forbidden`]. To return is to repeat the access. So a handler
of `.page_fault` mends the cause first, by a `lend` for instance, or ends in a call that never returns; if nothing has
changed, the fault comes again. The code it interrupted may hold anything, so it takes no `quiet`, but the one that a
`.fatal` entry is given, and nothing of `per_context` or `per_cpu` [`guard-twice`]. It takes no lock (section 11.2) and
so allocates nothing: what it lends, it holds before the fault comes, a page per processor for instance. After
`.breakpoint` and `.watchpoint` the program goes on. Accepted code raises a fault only at a place whose translation is
being changed (section 16.2), in memory that fails, or where the hardware does. A fault in a handler, or when a stack
is used up, is `.fatal`. That handler has a stack of its own, can rely on nothing that others hold, and halts. It
prints through a driver whose functions take `&Self`, so without a lock, as `broken` in
[kernel/hello.gab](../examples/language/kernel/hello.gab) does.

**The end of a processor.** `cpu.stop()` ends the processor that calls it. In a handler it ends all of them, for the
code that was interrupted may hold what the others wait for, and nobody will give it back. They end at once where the
target has `.unmaskable_interrupts`, and elsewhere at the next instruction with interrupts on.

**When it runs.** Whenever the line is not held off, a handler may start: early, twice, or without a cause. So no clause
knows how often it ran, and what a device has done tells a register or a flag in memory, not the interrupt. That a line
raised while it is enabled is delivered at least once afterwards is the promise `.interrupts_delivered`; only what is
said of the end of a wait without a deadline rests on it.

**Preemption.** `cpu.interrupted(q)` gives the thread that a handler interrupted as a `cpu.paused`, and
`running.switch(next, then)` continues another one in its place, as `cpu.switch` does (section 16.5), after the
interrupt has been acknowledged. The handler has ended then: `then` runs on the stack of `next`, still with interrupts
off, and what it waits or costs is no part of the handler. It fails with `Held` while the interrupted code holds a
spinning lock, a `quiet` or a `steady`, or is no thread but an `on arrival` entry; the line is then raised again
afterwards.

**Messages.** A device that signals by writing a message gets its lines when it is found: `declare nic_messages:
messages(count: 16);` reserves them, `interrupts.bind(nic_messages, &d) else Unsupported` connects them to one device,
and `nic_messages.target(i, cpu) -> interrupts.message_target` gives the address and value for the device's table. A
register or field for them has this type, and nothing else makes one; it takes 12 bytes, the address at 0 and the value
at 8, or its braces place `address`, or `address_low` and `address_high`, and `value: u32`.

**Controllers and timers.** One that the compiler does not know is a record that implements `interrupts.Controller` or
`timer.Driver`, named in the platform description. `prepare` runs once before the first entry, `prepare_processor(n)` on
each processor before its `on arrival`; `take` and `finish` surround a handler, `called` acknowledges a call from
another processor, `rate` gives the steps of the timer in a second, and `route`, `set_priority`, `set_mask` and `call`
stand behind the operations of the table. Their calls are direct. What acts on a processor gets the `quiet` of the one
it runs on, so its registers may be those of the processor itself (section 16.7) and two stores that belong together
stay together. [platform/pair.gab](../examples/language/platform/pair.gab) uses both.

```gabbro
// gabbro/core.gab, continued
pub union Trigger { level; level_low; edge; edge_falling; }
// gabbro/cpu.gab, continued
pub record Held;
pub record FaultAddress { pub value: u64; pub write: bool; }
@guard pub fn interrupts_off() -> &mut quiet from cpu uses quiet;
@guard pub fn preemption_off() -> &steady from cpu;
/// Holds off lines up to priority `p` as well.
@guard pub fn priority(p: u8) -> &steady from cpu needs .interrupt_priorities;
pub fn interrupted(q: &mut quiet) -> paused from q else Held;  // The thread that the running handler interrupted
pub fn interrupted_position(q: &quiet) -> u64;  // As that of a fault, for any code that was interrupted
/// Idles until a handler ran and returns with interrupts off; one that came in before ends it at once, so none is lost.
pub fn wait_for_interrupt(q: &mut quiet) uses wait event;
/// `other` has the number of the architecture.
pub union FaultCause { no_mapping; no_right; bad_instruction; division; breakpoint; watchpoint; broken_memory;
    stack_full; other(u64); }
pub fn fault.cause(self: &fault) -> FaultCause;
pub fn fault.position(self: &fault) -> u64;  // In the text of the image, or above it for no place there
pub fn fault.address(self: &fault) -> FaultAddress;  // 0 for a fault that is not of memory
pub fn fault.register(self: &fault, r: Register) -> u64;
// gabbro/interrupts.gab
pub interface Controller {
    fn lines(self: &Self) -> u32;
    fn prepare(self: &mut Self) else drivers.NotReady;
    fn prepare_processor(self: &Self, processor: usize, q: &cpu.quiet) else drivers.NotReady
        requires processor < cpu.most;
    fn enable(self: &Self, line: u32)
        requires line < self.lines()
        uses of Self;
    fn disable(self: &Self, line: u32)
        requires line < self.lines()
        uses of Self;
    fn route(self: &Self, line: u32, processor: usize)
        requires line < self.lines() && processor < cpu.most
        uses of Self;
    fn set_priority(self: &Self, line: u32, level: u8) requires line < self.lines();
    fn set_mask(self: &Self, processor: usize, level: u8, q: &cpu.quiet)
        requires processor < cpu.most;
    fn take(self: &Self, processor: usize, q: &cpu.quiet) -> optional[u32]
        requires processor < cpu.most;
    fn finish(self: &Self, processor: usize, line: u32, q: &cpu.quiet)
        requires processor < cpu.most;
    fn call(self: &Self, processor: usize, q: &cpu.quiet) requires processor < cpu.most;
    fn called(self: &Self, processor: usize, q: &cpu.quiet) requires processor < cpu.most;
}
pub fn enable(line: interrupt_name) uses machine;  // also: disable
pub fn route(line: interrupt_name, processor: usize)
    requires processor < cpu.count()
    uses machine;
pub fn call(cpus: cpu.Set) uses machine;  // Raises the line `.call` on other processors
/// The line `.unmaskable`, also where interrupts are off. Unsupported where the controller has none, as a `.driver`, or
/// the program no entry for it.
pub fn call_unmaskable(cpus: cpu.Set) else Unsupported uses machine;
pub record NoLine;
/// A line that firmware tables name at run time.
@fresh pub fn line_of(w: &mut own[boot.window], number: u32) -> own[line] else NoLine;
pub fn line.enable(self: &line) uses machine;  // also: disable
pub fn line.route(self: &line, processor: usize)
    requires processor < cpu.count()
    uses machine;
pub fn line.wait(self: &line, until: deadline) else Timeout uses wait event;
@ends pub fn line.free(self: own[line]);
pub fn bind[L: register_layout](m: messages_name, d: &device[L]) else Unsupported
    needs .interrupt_messages;
pub fn messages.target(self: &messages, index: usize, cpu: usize) -> message_target;
```

### 16.4 Processors, their data, power

`power.suspend` needs all other processors stopped, lent pages back, and the device values [`suspend-with-live-device`].

**Data per processor.** `per_cpu[T]` has one `T` for each processor. The contexts of one processor share it, and
interrupt entries interrupt them, so access needs a proof that nothing comes between. The proof is a value:

| Guard | Type | Effect | Gives |
|---|---|---|---|
| `with q = cpu.interrupts_off()` | `&mut cpu.quiet` | no maskable interrupt, no preemption | `x.mine_mut(q)`, `x.mine(q)` |
| `with s = cpu.preemption_off()` | `&cpu.steady` | no other context of this processor; interrupts still arrive | `x.shared(s)`, for a `T` made of atomics only; `x.add(s, n)`, which no interrupt divides, for a `cpu.tally` |

The stronger proof serves wherever the weaker is asked for: `&cpu.quiet` as `&cpu.steady`, and a `cpu.paused`, which
holds the thread that a handler interrupted (section 16.3), as `&mut cpu.quiet`. An interrupt entry receives its `quiet`
as a parameter, `fn tick(q: &mut cpu.quiet) on interrupt(...)`. A processor has one: `cpu.interrupts_off()` stands as
`quiet` in `uses` and is refused where a `quiet` exists, also in the caller [`guard-twice`]; such a function takes it as
a parameter. While a `&mut T` from `q` lives, `q` is in use, so there is no second one [`borrow-conflict`]; data used
together stands in one record. An operation that opens interrupts or switches the thread takes a `&mut quiet`, so no
such borrow lives across it. An unmaskable entry has `x.shared_unmaskable()`.

```gabbro
// gabbro/core.gab, continued
pub fn per_cpu.new(value: T) -> Self;  // The first value for each processor, as in `[v; N]` (6.7)
pub fn per_cpu.mine(self: &Self, q: &mut? cpu.quiet) -> &mut? T from self, q;
/// `atomics_only`: an atomic, or an array or record of such types, which others may use at any time.
pub fn per_cpu.shared[T: atomics_only](self: &Self, s: &cpu.steady) -> &T from self, s;
pub fn per_cpu.shared_unmaskable[T: atomics_only](self: &Self) -> &T from self;
pub fn per_cpu.counter() -> per_cpu[cpu.tally];  // A count with a part for each processor, and its sum
pub fn per_cpu.add(self: &per_cpu[cpu.tally], s: &cpu.steady, n: u64);
pub fn per_cpu.total(self: &per_cpu[cpu.tally]) -> u64 costs 16 * cpu.most;
/// The copies of all processors, for a loop.
pub fn per_cpu.all[T: atomics_only](self: &Self) -> passes[T] from self;
// gabbro/cpu.gab, continued
pub union Level { core; cache; package; }
pub union Register { general(u8); program_counter; stack_pointer; status; thread_pointer; system(u32); }
pub const vector_state_bytes: usize in 0 ..= 12288;
pub const most: usize in 1 ..= 4096;
/// The processors of the machine or guest: the numbers below it are their names. It never changes in a run.
pub fn count() -> usize ensures result > 0 && result <= most;
/// The processors that this program may use now: under a system those of its affinity, not more than its quota of time
/// pays for, rounded up; in a kernel or guest those that have been started. It may differ from call to call, so it is
/// a number to share work by and never the name of a processor. Under a system it costs some calls.
pub fn available() -> usize
    ensures result > 0 && result <= count()
    uses machine
    costs 40_000;
pub fn current(q: &quiet) -> usize ensures result < count();
/// The processor that this context runs on or ran on a moment ago: a hint to choose one of several places by.
pub fn nearby() -> usize
    ensures result < most
    uses machine;
/// Some of the processors.
pub record Set { words: [64]u64; }
pub fn only(processor: usize) -> Set requires processor < count();
pub fn others() -> Set;
/// The processors that share a core, a cache or a package with this one.
pub fn topology(processor: usize, l: Level) -> Set requires processor < count();
pub fn Set.plus(self: Set, processor: usize) -> Set requires processor < count();
pub fn Set.has(self: &Set, processor: usize) -> bool;
/// Runs `on arrival(.processor)` on processor `n`; Unsupported too for one that runs. `stop` ends this processor,
/// in a handler all of them (section 16.3).
pub fn start(n: usize) else Unsupported
    requires n < count()
    uses machine
    costs 4000;
pub fn stop() -> never uses switch;
pub fn stopped(n: usize) -> bool uses machine;
pub fn idle(q: &mut quiet, depth: u8) uses wait event;  // May lose state of the processor, which the operation restores
pub fn relax();  // For a short spin
pub fn set_performance(q: &quiet, p: u8)
    uses machine;  // Refused where `.clock_frequency` is closed [`capability-missing`]
pub fn has(c: target.capability) -> bool;
pub fn speculation_barrier() uses machine;
pub fn switch_domain(q: &mut quiet, d: domain_name) costs 8000;  // section 18.4
pub fn zero_lines(x: &out []u8) costs 16 * x.len;
// gabbro/timer.gab
pub fn set(q: &cpu.quiet, at: deadline) uses machine;  // The next interrupt `.timer` of this processor
pub fn clear(q: &cpu.quiet) uses machine;
pub interface Driver {
    fn prepare_processor(self: &Self, processor: usize, q: &cpu.quiet) else drivers.NotReady
        requires processor < cpu.most;
    fn rate(self: &Self) -> u64;
    fn steps(self: &Self, q: &cpu.quiet) -> u64;
    fn set(self: &Self, processor: usize, at_step: u64, q: &cpu.quiet)
        requires processor < cpu.most;
    fn clear(self: &Self, processor: usize, q: &cpu.quiet) requires processor < cpu.most;
}
// gabbro/power.gab
/// Continues in `F` after waking; then every device is in the state `reset`.
pub fn suspend[F: later](q: &mut cpu.quiet, woken: F) else Failed
    uses wait event, of F
    costs 400_000;
pub fn off() -> never uses machine;  // also: restart
```

### 16.5 Threads of kernel code

`own[execution]` holds the registers of a thread and its stack. `f.prepare(args, stack: p)` makes one that begins at
`f`, a function with result `never`, with interrupts on. Registers of vectors and floats belong to it only if `f`, or
what `f` calls, computes with them; a switch saves and loads no others. The `costs` of a switch hold for every thread.

`cpu.switch(q, next, then)` suspends the running thread, hands it to `then` and continues `next`. `q` is the `&mut
cpu.quiet` of the caller; `then` is a function of the program, `fn then(old: own[execution], q: &mut cpu.quiet)`, which
runs on the stack of `next`, after every register of the old thread has been saved. After `finish` it receives an
`ended` with `old.stack() -> own[pages]`; at that call neither the function that makes it nor one that called it holds a
linear value (section 6.4). When the thread is resumed the call returns.

`then` runs when the old thread may already go on elsewhere, or has no stack any more. So what it needs from there is a
value (section 7.3):

```gabbro
static parked: locked[[8]optional[own[execution]], .interrupt] = locked.new([.none; 8]);

fn park(old: own[execution], q: &mut cpu.quiet, place: usize in 0 ..< 8) {
    let before: optional[own[execution]];
    with p = parked.lock() { before = p[place].replace(.some(old)); }
    let .none = before else { cpu.stop(); }
}

fn sleep_at(place: usize in 0 ..< 8, q: &mut cpu.quiet, next: own[execution]) {
    cpu.switch(q, next, |old, now| park(old, now, place));
}

fn sleep_near(place: &usize, q: &mut cpu.quiet, next: own[execution]) {
    cpu.switch(q, next, |old, now| park(old, now, *place % 8)); // refused [borrow-escapes]: the lender may be gone
}
```

**The scheduler.** Sleeping locks, `sleep_until` and every `wait` suspend threads. In a kernel they use the scheduler of
the program, `declare threads: driver[thread.Scheduler](queues);`, where `queues` is a static of type `per_cpu[S]` or
`locked[S, .interrupt]` and `S` implements the interface `thread.Scheduler`. `add` takes a thread and returns its place,
`next` gives the one to run. `holds(p, n)` says that place `p` holds the thread with number `n`, and `ahead(p)` how many
calls of `next` come before it. The clauses follow one thread: `add` neither moves nor delays a waiting one, `next`
returns it or brings it nearer. So every ready thread is resumed after a number of calls that was fixed when it came in:
this scheduler is *fair*.

A further function of the module that takes `&mut S`, to remove a thread for instance, carries the clause of `add` for
every other thread. A stack instead of a queue is refused, and so are fixed priorities, under which later threads
overtake without limit; weights, shares and priorities that rise by waiting are free. `FairQueue[N]` in
[std/schedulers.gab](../std/schedulers.gab) is one that a program takes or changes, beside `PriorityQueue[N]` for the
next paragraph.

**Fixed priorities** are the other interface, `declare threads: driver[thread.PriorityScheduler](queues);`. It promises
one thing: `next(least)` gives the waiting thread of the highest priority, and among equals the one that came first; it
fails if none has at least the priority `least`. A thread waits with its `level`, the priority, and its `turn`; one that
is added has a later turn than all that wait, only `raise` changes a level, and whoever has a thread before it still
waits after `next`. A thread below is promised nothing; that it never runs is what the program says by its priorities,
and no error.

A tick asks with the priority of the thread it interrupted. Nothing else can go on in its place: under fixed priorities
`paused.switch` takes only a thread that is not below it, a clause of the operation.

```gabbro
use std.schedulers.PriorityQueue;

static waiting: per_cpu[PriorityQueue[64]] = per_cpu.new(PriorityQueue.new());
declare threads: driver[thread.PriorityScheduler](waiting);

fn tick(q: &mut cpu.quiet) on interrupt(line: .timer, priority: 1) {
    timer.set(q, time.milliseconds(5).from_now());
    let mut running = cpu.interrupted(q) else return;
    let least = running.priority;
    let next = waiting.mine_mut(&mut running).next(least) else return;
    running.switch(next, |old, now| { let _ = waiting.mine_mut(now).add(old) else { cpu.stop(); } });
}
```

Two rules keep others from waiting on a thread without an end:

- Who holds a `locked` value or is joined by `wait` *inherits* the highest priority of those that wait for it, until it
  releases or ends. What it inherits counts as its own: if it waits too, the holder of that lock inherits it, and so on
  along the chain, which ends since locks and joins have an order. The last one alone can run, so the language raises it
  by `raise` where it is in a queue; each other gets its `level` when it is added. At a release a thread keeps the
  highest priority of those that still wait for something it holds. With `low` in `a`, `middle` in `b` waiting for `a`,
  and `high` waiting for `b`, `low` runs at the priority of `high`, before every thread between them. A section of
  readers is not interrupted by another thread.
- Every other wait has a deadline here, also in entries that are `endless`, else it is refused [`deadline-missing`].

```gabbro
use std.schedulers.PriorityQueue;

static ready: per_cpu[PriorityQueue[64]] = per_cpu.new(PriorityQueue.new());
declare threads: driver[thread.PriorityScheduler](ready);

fn steer() -> never {
    loop { time.sleep_until(time.milliseconds(2).from_now()); }
}

fn begin_to_steer(stack: own[pages], q: &mut cpu.quiet) else Failed {
    defer else stack.free();
    let mut thread = steer.prepare(stack)?;
    thread.set_priority(200);
    let _ = ready.mine_mut(q).add(thread) else { cpu.stop(); }
}
```

A program names one of the two interfaces, so it has fair threads or fixed priorities. In both, work that must be done
by a certain time is a handler with a `deadline:` (section 16.3).

**Threads without a kernel.** The same values serve user-space fibres: `fiber.switch(next, then)` and
`fiber.finish(next, then)` in a context of a hosted program. A fibre may continue in another context.

```gabbro
// gabbro/core.gab, continued
@field pub fn execution.number(self: &execution) -> u64;
// gabbro/thread.gab
pub interface Scheduler {
    fn holds(self: &Self, place: usize, number: u64) -> bool;
    fn ahead(self: &Self, place: usize) -> usize;
    fn add[P: usize, N: u64](self: &mut Self, thread: own[execution]) -> usize else Rejected[own[execution]]
        ensures self.holds(result, old(thread.number))
        ensures old(self.holds(P, N)) ==> self.holds(P, N) && self.ahead(P) <= old(self.ahead(P))
        ensures else old(self.holds(P, N)) ==> self.holds(P, N) && self.ahead(P) <= old(self.ahead(P));
    fn next[P: usize, N: u64](self: &mut Self) -> own[execution] else Empty
        ensures old(self.holds(P, N)) ==> result.number == N || self.holds(P, N) && self.ahead(P) < old(self.ahead(P))
        ensures else !old(self.holds(P, N));
}
pub fn is(x: &optional[own[execution]], number: u64) -> bool {
    let .some(t) = x else return false;
    return t.number == number;
}
/// A number that the program keeps with the thread, 0 at first, such as the time it has used or its place in a table.
pub fn execution.set_note(self: &mut execution, note: u64);
@field pub fn execution.note(self: &execution) -> u64;
/// A thread has priority 0 until this; a greater number comes first.
pub fn execution.set_priority(self: &mut execution, priority: u8);
@field pub fn execution.priority(self: &execution) -> u8;
/// Raises a thread that leaves the queue to the level it had there; what it inherited ends with a release.
pub fn execution.inherit(self: &mut execution, level: u8)
    ensures self.priority == old(self.priority).max(level) && unchanged(self.number, self.note);
pub interface PriorityScheduler {
    fn holds(self: &Self, place: usize, number: u64) -> bool;
    fn level(self: &Self, place: usize) -> u8;
    /// Among threads of one priority the lower turn goes first.
    fn turn(self: &Self, place: usize) -> u64;
    fn add[P: usize, N: u64](self: &mut Self, thread: own[execution]) -> usize else Rejected[own[execution]]
        ensures self.holds(result, old(thread.number)) && self.level(result) == old(thread.priority)
        ensures old(self.holds(P, N))
            ==> self.holds(P, N) && unchanged(self.level(P), self.turn(P)) && self.turn(P) < self.turn(result)
        ensures else old(self.holds(P, N)) ==> self.holds(P, N) && unchanged(self.level(P), self.turn(P));
    fn next[P: usize, N: u64, Q: usize, M: u64](self: &mut Self, least: u8) -> own[execution] else Empty
        ensures result.priority >= least
        ensures old(self.holds(P, N))
            ==> result.number == N || self.holds(P, N) && unchanged(self.level(P), self.turn(P))
        ensures old(self.holds(P, N) && self.holds(Q, M)
            && (self.level(P) < self.level(Q) || self.level(P) == self.level(Q) && self.turn(Q) < self.turn(P)))
            ==> self.holds(P, N)
        ensures else old(self.holds(P, N))
            ==> self.holds(P, N) && unchanged(self.level(P), self.turn(P)) && self.level(P) < least;
    /// Gives the waiting thread `number` at least this priority; its turn stays.
    fn raise[P: usize, N: u64](self: &mut Self, number: u64, priority: u8)
        ensures old(self.holds(P, N)) ==> self.holds(P, N) && unchanged(self.turn(P))
        ensures old(self.holds(P, N)) && N != number ==> unchanged(self.level(P))
        ensures old(self.holds(P, number)) ==> self.level(P) == old(self.level(P)).max(priority);
}
/// Whether the program declares a `PriorityScheduler`; a library is checked for both.
pub const by_priority: bool;
// gabbro/fiber.gab
@ends pub fn switch[F: later](next: own[execution], then: F)
    uses switch, of F
    costs 480 + 4 * cpu.execution_size();
@ends pub fn finish[F: later](next: own[execution], then: F) -> never
    uses switch, finish, of F
    costs 480 + 4 * cpu.execution_size();
// gabbro/cpu.gab, continued
@ends pub fn switch[F: later](q: &mut quiet, next: own[execution], then: F)
    uses switch, of F
    costs 480 + 4 * execution_size();
/// The priority of the interrupted thread, with what it inherits.
@field pub fn paused.priority(self: &paused) -> u8;
/// `F` runs after the end of the handler; only its locks count there.
@ends pub fn paused.switch[F: later](self: paused, next: own[execution], then: F)
    requires thread.by_priority ==> next.priority >= self.priority
    costs 480 + 4 * execution_size();
/// Ends the running thread and continues `next`; `begin` leaves an `on arrival` entry for the first thread.
@ends pub fn finish[F: later](q: &mut quiet, next: own[execution], then: F) -> never
    uses switch, finish, of F
    costs 480 + 4 * execution_size();
@ends pub fn begin(q: &mut quiet, next: own[execution]) -> never
    uses switch
    costs 480 + 4 * execution_size();
pub fn execution_size() -> usize ensures result <= 1 << 17;  // The bytes of all registers a thread can have
pub fn ended.stack(self: ended) -> own[pages];
```

### 16.6 User programs

`user.run(&mut state, &space) -> user.Exit` lowers the privilege and runs, translating by the space, until the program
calls, faults or is interrupted. Once it has returned, the processor uses the space no more; what its translation cache
still holds serves the next `run` and is dropped before the space is freed. A call has a number and six word arguments;
`set_result` stores the answer and steps past the call. A fault tells the address, whether it was a read, write or
execution, and whether the place was mapped, which is what copy on write, growing stacks and loading on demand need;
after the mapping `run` repeats the instruction. `match user.run(&mut state, &space)` has an arm for each
([kernel/main.gab](../examples/language/kernel/main.gab)).

The vectors and floats of a user program stay in the processor until another state runs or code of the kernel computes
with such numbers; only then they are exchanged, at the next `run` or at the start of that code, whose cost this is.
`state.get` and `state.set` reach every register of the stopped program, `get_vectors` and `set_vectors` those of
vectors and floats. A user program is an outside party of level `public`; its answers and registers are outside values.
Its bytes are only copied. A copy fails with `user.Fault`, which holds the number of bytes done, when the program has no
right to the place. A second copy from one address is another value, of which nothing is known from the first.

```gabbro
// gabbro/user.gab
/// The registers of a program outside the kernel; none of them gives a right in the kernel.
pub record State { registers: [48]u64; vectors: [cpu.vector_state_bytes]u8; }
pub record Fault { pub done: usize; }
pub union Exit { call(number: u64, arguments: [6]u64); interrupted;
    fault(at_address: u64, access: FaultAccess, mapped: bool); illegal; }
pub union FaultAccess { read; write; execute; broken_memory; }
pub union Exchange[T: atomic_word] { fault; found(T); }
pub fn State.new(entry: u64, stack: u64, argument: u64) -> State;
pub fn State.set_result(self: &mut State, value: u64);
/// Messages to this target interrupt the program while it runs, without the kernel.
pub fn State.accept(self: &mut State, target: interrupts.message_target) needs .user_interrupts;
pub fn State.constant_time(self: &mut State, on: bool);  // While it is on the program runs in the mode of section 13.1
/// `set` fails for a register that would change the rights of the kernel.
pub fn State.get(self: &State, r: cpu.Register) -> u64 else Unsupported;
pub fn State.set(self: &mut State, r: cpu.Register, value: u64) else Unsupported;
pub fn State.get_vectors(self: &State, target: &out [cpu.vector_state_bytes]u8)
    costs 16 * cpu.vector_state_bytes;
pub fn State.set_vectors(self: &mut State, source: &[cpu.vector_state_bytes]u8) else Malformed
    costs 16 * cpu.vector_state_bytes;
pub fn run(s: &mut State, memory: &space) -> Exit
    uses wait event
    costs 800 + 8 * cpu.vector_state_bytes;
/// Runs one instruction; `.interrupted` where nothing else ended it.
pub fn step(s: &mut State, memory: &space) -> Exit
    uses wait event
    costs 800 + 8 * cpu.vector_state_bytes;
/// Copies a layout, an array or a slice.
pub fn copy_in[T: wire](memory: &space, a: u64, target: &out T) else Fault
    costs 160 + 16 * size_of::[T]();
pub fn copy_out[T: wire](memory: &space, a: u64, source: &T) else Fault
    costs 160 + 16 * size_of::[T]();
/// One word of memory shared with the program, indivisibly; with `compare_exchange` for locks that sleep in the kernel.
/// If the program writes parts of it at another width, any value may be found.
pub fn load[T: atomic_word](memory: &space, a: u64, o: order) -> T else Fault;
pub fn compare_exchange[T: atomic_word](memory: &space, a: u64, expected: T, value: T, o: order) else Exchange[T];
```

### 16.7 Registers of the processor

What a register does is expressed by an operation: translation, interrupts, state, timers, counters, features. A
register without such a meaning (a vendor's thermal reading, an erratum's switch) stands in the platform description,
`declare throttle: system_register[Throttle](number: 0x19C);` with a `layout Throttle`, and is used like a device
register after `throttle.find(q) else ...`. A register that one of the operations manages cannot be declared
[`register-access`]. Ports are a window of a device, `declare com1: device[Uart](ports: 0x3F8, transfers: .none);`.

### 16.8 Counters, debugging, tracing

A running counter and a watched place are rights with an end like any other. A counter counts on this processor while a
`cpu.steady` keeps the thread there. One that is started with `start_every(s, e, n)` raises the line `.counter` after
every `n` events; `cpu.interrupted_position(q)` tells the handler where the processor was, which is all that a profile
by samples needs. What is watched is borrowed, so only what a lock or atomic holds changes.

```gabbro
// gabbro/counters.gab
/// A counter of this processor, which counts until it is ended.
@opaque(.linear) pub record Counter;
pub record NoCounter;
pub union Event { cycles; instructions; cache_misses; branch_misses; raw(u32); }
@fresh pub fn start(s: &cpu.steady, e: Event) -> Counter from s else NoCounter;
@fresh pub fn start_every(s: &cpu.steady, e: Event, count: u64) -> Counter from s else NoCounter
    requires count >= 1000;
pub fn Counter.read(self: &Counter) -> u64 uses clock;
@ends pub fn Counter.stop(self: Counter) -> u64 uses clock;
// gabbro/debug.gab
/// A register of the processor that watches a place.
@opaque(.linear) pub record Watchpoint;
pub record NoSlot;
pub record Frame { pub position: u32; }
/// Raises `.watchpoint` on every processor at a write to `x`, or when `f` is entered.
@fresh pub fn watch[T: type](x: &T) -> Watchpoint from x else NoSlot
    uses wait confirmation
    costs 400 * cpu.count();
@fresh pub fn break_at(f: function_name) -> Watchpoint else NoSlot
    uses wait confirmation
    costs 400 * cpu.count();
@ends pub fn Watchpoint.free(self: Watchpoint)
    uses wait confirmation
    costs 400 * cpu.count();
/// The calls of the current stack, in every handler too.
pub fn backtrace(frames: &out []Frame) -> usize
    ensures result <= frames.len
    costs 32 * frames.len;
// gabbro/trace.gab
/// Writes to a buffer of this processor; a no-op of zero bytes where tracing is configured off.
pub fn point(name: &[]u8, a: u64, b: u64) uses machine;
```

### 16.9 Machine integrity

The platform's memory states how it resists disturbance by repeated activation: `disturbance: .hardware` or
`.guard_rows(n)`, a part of the row `reliable`. In the second case pages of two domains lie at least `n` rows apart; so
in a program of several domains every allocation of pages says whose they are, `pages.allocate_at(count, .rows_of(d))`
[`rows-shared`].

### 16.10 Firmware

Tables of the firmware are bytes; `firmware` holds layouts for the device tree and the configuration tables, and returns
windows, lines and processors as values taken from the handoff. A service of the firmware is a `party`; its calls are
declared and described like host calls (section 12.5), `declare set_time: outside_call[SetTime](name: "set_time") to
firmware;` with `call(name: "set_time", number: 0, extension: 0x5449_4D45, arguments: [.number])`, or, where the
firmware hands over tables of functions, `call(name: "set_time", table: .runtime, slot: 8, arguments: [...])`. So a call
that starts a processor at an address is none of a program: that is `cpu.start`.

Which level answers a number, and so the instruction of the call, is `firmware_calls:` of the platform description.
Firmware that keeps running after the start is a party that may act at any time inside the memory the platform reserves
for it.

```gabbro
// gabbro/firmware.gab
pub layout MemoryArea { start: u64 at 0; size: u64 at 8; }
pub fn areas(t: &boot.Tables) -> &[]MemoryArea from t;
pub fn find(t: &boot.Tables, compatible: &[]u8) -> &[]u8 from t else Outside costs 40000;
```

### 16.11 Memory of a kernel

**Placement.** `pages.allocate_at(n, .near(node))` takes the memory of a processor. Caching follows from the use:

| Use | Cached | Repeatable | Combined |
|---|---|---|---|
| memory of the program; a loan to a holder that sees the caches | yes | yes | yes |
| a loan for `.shared` to a holder that does not | no | yes | no |
| a loan for `.watched` to a holder that does not, such as a picture for a screen; reading it is slow | no | yes | yes |
| registers of a device | no | no | no |

*Repeatable* memory may be read twice, early or in vain. Stores that are *combined* may wait and merge; they have left
the processor when the `&mut` borrow ends. Memory keeps its kind as long as it has its owner. An atomic in it that a
device reaches has `load` and `store` on every board, which is all that a ring of descriptors asks for. What reads and
writes in one step, and a `wait`, work on memory of the first kind alone and need `.device_coherent` there
[`capability-missing`]. A loan for `.watched`, whose stores merge, holds no atomics on any board [`memory-kind`]. The
compiler may write a whole copy past the caches; it ends with the barrier that this needs, so no program sees it.

A processor may load what no program asked for, by prediction or in advance, and a register that is read may lose its
value. So a description maps memory of devices as repeatable or combined only where reading has no effect, and says so
by the promise `.device_reads_quiet`. A machine whose description fills a role with a device, a driver or a party, or
has `buses`, and lacks it is refused [`capability-missing`]; for a hosted program the contract of the system says it.

**Heaps.** `memory` is the heap `slabs.blocks` of the library over `pages`, on a bare target as under a system, unless
`declare heap: driver[memory.Provider](nodes);` names another static whose type implements `memory.Provider`. A type
whose size is above its `largest` or whose alignment is above its `unit` takes whole pages. A second heap is a static
too, and types name it: `let x: own[T, packets] = memory.allocate(v)?;`, or a whole list in it, `List[Row, packets]`,
and `x.free()` returns the memory to it. The name is part of the type, so no owner carries a pointer to its heap, and a
list of the usual heap is compiled as before. Pages come from the allocator of the language or from `declare frames:
driver[pages.Provider](buddy);`, a static whose type implements `pages.Provider`: `begin` receives the free areas at the
start, `take` and `give` move runs of pages. From `p.number` a buddy allocator knows the neighbour with which
`pages.join` succeeds.

**Building a heap.** A `block` is a piece of memory without type and contents, held by its owner. Blocks come from whole
pages by `p.into_block(unit: u)`, are cut and joined, become objects by `b.make(v)` and come back by `x.take_apart()`. A
free block of a list holds an object that contains the owner of the next one, so a free list needs no memory of its own.
`b.number` and `b.offset` say where a block lies, so a table with an entry for each page knows without a search which
page is whole again. The heap of the library is written with nothing else.

```gabbro
// gabbro/core.gab, continued
@field pub fn own.room(self: &own[T, .block]) -> usize;
/// The place and the size are multiples of it, a power of two.
@field pub fn own.unit(self: &own[T, .block]) -> usize ensures bits.is_power_of_two(result);
/// Ends the object and returns its contents and its memory.
pub fn own.take_apart(self: own[T, .block]) -> (value: T, rest: own[block])
    ensures result.rest.size == old(self.room) && result.rest.unit == old(self.unit);
@field pub fn block.size(self: &block) -> usize;
@field pub fn block.unit(self: &block) -> usize ensures bits.is_power_of_two(result);
/// Where it lies, as numbers: the page of its first byte, as `p.number`, and the place in this page.
@field pub fn block.number(self: &block) -> u64;
@field pub fn block.offset(self: &block) -> usize
    ensures result < pages.size() && result % self.unit == 0;
/// Cuts after `count` bytes. The size of a block is a multiple of its unit.
pub fn block.split(self: own[block], count: usize) -> (left: own[block], right: own[block])
    requires count > 0 && count < self.size && count % self.unit == 0
    ensures result.left.size == count && result.right.size == old(self.size) - count
    ensures result.right.size >= old(self.unit)
    ensures result.left.unit == old(self.unit) && result.right.unit == old(self.unit);
pub fn block.make[T: type](self: own[block], value: T) -> own[T, .block]
    requires size_of::[T]() <= self.size && align_of::[T]() <= self.unit
    ensures result.room == old(self.size) && result.unit == old(self.unit);
/// An array without contents, of a length settled at run time.
pub fn block.make_unwritten[T: type](self: own[block], count: usize) -> own[unwritten[T], .block]
    requires count * size_of::[T]() <= self.size && align_of::[T]() <= self.unit
    ensures result.len == count && written(result) == 0;
pub fn block.join(a: own[block], b: own[block]) -> own[block] else Apart[own[block]]
    requires a.unit == b.unit
    ensures result.size == old(a.size) + old(b.size) && result.unit == old(a.unit);
pub fn block.into_pages(self: own[block]) -> own[pages] else Rejected[own[block]];
// gabbro/memory.gab, continued
pub interface Provider {
    fn largest(self: &Self) -> usize;
    fn fit(self: &Self, size: usize) -> usize
        requires size <= self.largest()
        ensures result >= size && result <= self.largest() && self.fit(result) == result;
    fn unit(self: &Self, size: usize) -> usize;
    fn take(self: &Self, size: usize) -> own[block] else OutOfMemory
        requires size <= self.largest() && self.fit(size) == size
        ensures result.size == size && result.unit == self.unit(size)
        uses of Self;
    fn give(self: &Self, b: own[block])
        requires b.size <= self.largest() && self.fit(b.size) == b.size && b.unit == self.unit(b.size)
        uses of Self;
}
// gabbro/pages.gab, continued
/// The memory node of a processor; nodes are named by numbers, as processors are.
pub fn node_of(processor: usize) -> usize requires processor < cpu.count();
pub union Placement { near(usize); colors_of(domain_name); rows_of(domain_name); }
@fresh pub fn allocate_at(count: usize, where: Placement) -> own[pages] else OutOfMemory
    uses allocate;
@ends pub fn begin(memory: boot.memory) costs 4000;
@field pub fn common.len(self: &common[pages]) -> usize ensures result >= 4096;
/// A copy, since a space may hold the pages for writing; into other pages with `fresh.bytes_mut()` as the target.
pub fn common.read(self: &common[pages], offset: usize, target: &mut []u8)
    requires offset + target.len <= self.len
    costs 16 * target.len;
pub interface Provider {
    fn begin(self: &Self, areas: own[[]own[pages]]) uses of Self;
    fn take(self: &Self, count: usize) -> own[pages] else OutOfMemory
        requires count > 0
        ensures result.count == count
        uses of Self;
    fn give(self: &Self, p: own[pages]) uses of Self;
}
pub fn pages.into_block(self: own[pages], unit: usize) -> own[block]
    requires bits.is_power_of_two(unit) && unit <= 4096
    ensures result.size == old(self.len) && result.unit == unit;
```

### 16.12 Machines that are large, change or fail

| What a machine has | Form |
|---|---|
| several memory nodes | `pages.node_of(p)`, `pages.allocate_at(n, .near(node))`; `domain(..., node: 1)`, whose memory comes from that node of the platform. Where memory lies changes durations, never a result |
| memory that comes or goes | `pages.begin` once more, for what firmware or a host adds; `pages.retire(node, until: t)` gives out no more pages of the node and ends when all have come back |
| memory that fails | the access gives no value but the fault `.memory_error`. In a user program it is the `.fault` of `user.run` with `.broken_memory`, and the kernel ends that program; in code of its own the handler never returns, but halts or starts the machine again. That page is never given out again. `memory.copy_tolerant` meets the same error as a failure |
| processors of several kinds | `has:` of the platform lists what all of them can do. What some can do stands behind a question that a `cpu.steady` keeps true: `with s = cpu.preemption_off() { if cpu.has_here(s, .matrix_unit) { ... } }` [`capability-missing`] |
| processors that leave | the program moves the threads of the processor's queue and routes its lines elsewhere, `cpu.stop()` ends it, `cpu.stopped(n)` tells, `cpu.start(n)` brings it back |
| clocks that disagree | a `deadline` and an `Instant` need the promise `.monotonic_clock`, which covers all processors; without it there is `cpu.ticks(s)`, the counter of this processor, which means nothing on another |
| a watchdog | a driver of the program that its device resets the machine without; a loop with a period (section 15) serves it. A reset is for the program a loss of power, which can come at any time (section 10.6) |
| addresses of another width, other page sizes | `target.address_bits`, `pages.size()`; limits follow from them |

```gabbro
// gabbro/pages.gab, continued
/// Gives the memory of a node back, once every page of it was freed. A failure leaves the node in use.
@fresh pub fn retire(node: usize, until: deadline) -> boot.memory else Timeout uses wait event;
// gabbro/cpu.gab, continued
pub fn has_here(s: &steady, c: target.capability) -> bool;
pub fn ticks(s: &steady) -> u64 uses clock;
```

## 17. Devices

### 17.1 Registers

A device is a value with authority over one window. `declare n: device[L](window: a, transfers: t)` in the platform
description gives it once to the program. It is used by its name in the one entry whose `uses` contain it, or it is
moved into a lock; a second entry that names it is refused [`race-possible`]. Only the record of a driver, whose
functions take `&Self`, is reached by all processors: each access to a register is one access, several need a lock.

| Register type | Allowed |
|---|---|
| `register[T, .read]`, `.write`, `.read_write` | `d.r.read()`, `d.r.write(v)`, and for fields `d.r.f.read()`; `let s = d.r.read();` reads all fields at once, `s.f` |
| `register[T, .read_clears]` | `d.r.take()`: the read changes the device |
| `register[T, .write_ones]` | `d.r.clear(v)`: ones clear bits |
| `register[T, .starts]` | `d.r.start(v)`: the device begins to work on what memory holds (section 17.2). `d.r.read()` too |
| `register[T, .whole]` | `d.r.write_whole(v)`: the same, with a value of 16 to 64 bytes in one store; capability `.whole_store` |
| `register[T, .answered]` | `d.r.submit(v) else ...`: the same, with a store that the device takes or refuses, `Busy` |

`d.r.write(f: 1, g: 2)` writes a whole register from its fields; the fields not named are zero. `d.r.change(f: 1)`
reads, replaces and writes; a bit that a 1 clears has the type `cleared[bool]` where it stands beside others, and
`change` writes 0 to it unless it is named. The accesses of one context to one device keep their order; none is
repeated, merged or made early. A wrong access is refused [`register-access`]. Registers of a bus that say where a
window lies are in no window of a program: the language keeps them.

**Who confines a device.** Whether a device can begin transfers, and by what, no layout shows. So the platform says it
of each, `transfers:`, and a declaration without it is refused [`declaration-argument`]:

| `transfers:` | Meaning | Selected row |
|---|---|---|
| `.none` | it never accesses memory; a `device_address` in its layout is refused [`device-unconfined`] | `confined`, to nothing |
| `.translated` | a unit translates every address it uses, also one that a driver took for a number | `confined`, by the unit |
| `.within(pages: n, layouts: [Dma, Descriptor])` | no unit; it takes addresses only from the fields for them in these layouts, in its registers and in memory lent to it for `.shared`. It has `n` pages for the whole run, its room (section 10.5) | `confined`, to these pages |

A device `.within` has one of its `layouts`, and what is lent to it for `.shared` is written through no other, neither
as bytes nor as numbers [`device-unconfined`]. So a layout that hides an address in a number is refused where no unit
stands before the device, and the text of a driver is one for all boards.

**Devices found at run time** have the same types. A bus says what is plugged in, `bus.at(&w, i)`, plain numbers, and
`bus.open::[L](&mut w, &found, region: r)` gives the registers of one; `window.open::[L](&mut w, a)` does so for an
address that a table of the firmware tells. Both give only devices that a unit stands before or whose transfers the
language can switch off at the bus; any other needs a declaration.

The name of the device stands as the holder in the types that depend on it (section 6.4). In a layout `self` is the
device: the one with these registers, or, in a layout for memory, the holder of the loan through which it is seen. A
second card is another name, so its loans fit no register of the first [`type-mismatch`].

**A driver under test.** `declare line: device[L](in_memory: true);` is a device whose registers are plain memory of the
same layout, all bits 0 when a test starts. It has the type of every other device, so the driver is tested as it is
built, and since only a function `on test` names it, no image for use contains anything of it. The test is the other
side: `line.status.show(can_send: true)` puts there what the driver reads next, and `line.data.seen()` gives what it
wrote last, for a register of any access. Elsewhere both are refused [`register-access`]:

```gabbro
layout Lamp { power: register[u32, .write] at 0; state: register[u32, .read] at 4 { hot: bool at 0; } }

fn light(lamp: &device[Lamp]) -> bool {
    if lamp.state.hot.read() { return false; }
    lamp.power.write(1);
    return true;
}

declare bench: device[Lamp](in_memory: true);

fn stays_dark_while_hot() -> bool on test {
    bench.state.show(hot: true);
    return !light(&bench) && bench.power.seen() == 0;
}
```

Such a test shows what the driver writes and how it takes an answer. It does not show time, nor what an access itself
sets off, such as a bit that a read clears, a queue behind a register or a transfer.

**Several windows.** Further registers of a device, in another window or at a place that it tells, are a
`window.region[L, d]`, `let rings = found.region::[Rings](&mut w, base + offset)`. It has the operations of a device,
and `self` in its layout is `d`: loans, `enable_transfers` and the translation belong to the device, whichever of its
registers takes the address. A region names its device, so all of them are closed before it.

What a device returns is an outside value (section 12.2). A register that is only read and one that is only written may
stand at one place, because many devices give one address both meanings. Two registers at one place, chosen by a mode
bit of the device, carry `@bank(n)` with different `n`. No other registers overlap [`field-misplaced`]. A register that
is read until a bit appears stands in a bounded loop with an `else`. To need an answer is to ask:

```gabbro
pub declare transfer: question[u32, u32](start: .command, by: board.disk_line, value: .interrupt_status) to board.disk;
```

`transfer.begin(v)?` notes the question and then writes `v` to the register `start:`, whose type is `.starts`; nothing
else starts it [`register-access`], so an answer that comes at once is not missed. `by:` is the line that announces the
answer and `value:` the register that holds it. An answer of a device has no number that tells its question. So a
question with `start:` has no `ask`, and `begin` fails with `Busy` while one is open, and after a wait that failed until
the late answer has come or `transfer.restart()` says that the device was reset. Without `start:` the device acts by
itself: `ask()` has no argument and never fails, and any later event answers it.

```gabbro
// gabbro/core.gab, continued
pub union RegisterAccess { read; write; read_write; read_clears; write_ones; starts; whole; answered; }
pub fn register.read(self: &register[T, .read]) -> T;
pub fn register.write(self: &register[T, .write], value: T);
pub fn register.write_whole(self: &register[T, .whole], value: T) needs .whole_store;
pub fn register.take(self: &register[T, .read_clears]) -> T;
pub fn register.clear(self: &register[T, .write_ones], value: T);
pub fn register.start(self: &register[T, .starts], value: T);
pub fn register.submit(self: &register[T, .answered], value: T) else Busy needs .answered_store;
/// Two accesses, so nobody else writes the register between them.
pub fn register.change(self: &mut register[T, .read_write], fields: fields_of[T]);
/// Of a device `in_memory`, in a test: what the next read finds, for a register of any access, and what was written.
pub fn register.show(self: &Self, value: T);
pub fn register.seen(self: &Self) -> T;
// gabbro/drivers.gab
pub record NotReady;
pub interface Prepared { fn prepare(self: &mut Self) else NotReady; }
// gabbro/window.gab
pub record NotOwned; pub record Unconfined;
/// Cuts a device out of a window that the program holds.
@fresh pub fn open[L: register_layout](w: &mut own[boot.window], address: u64) -> own[device[L]] else NotOwned;
pub fn window.join(self: &mut boot.window, other: own[boot.window]);
// gabbro/bus.gab
/// What a device on a bus says of itself.
pub record Found { pub place: u32; pub vendor: u16; pub product: u16; pub class: u32; }
pub fn count(w: &boot.window) -> usize ensures result <= 1 << 16;
pub fn at(w: &boot.window, i: usize) -> Found requires i < count(w);
/// Its window number `region`, which the bus is told to answer from now on.
@fresh pub fn open[L: register_layout](
    w: &mut own[boot.window],
    found: &Found,
    region: u8
) -> own[device[L]] else window.NotOwned;
// gabbro/window.gab, continued
/// Fails also where the bus did not give this address to the same device.
@fresh pub fn device.region[R: register_layout](
    self: &Self,
    w: &mut own[boot.window],
    address: u64
) -> own[region[R, self]] else NotOwned;
/// Every loan to the device was taken back, and it may begin no transfer any more.
pub fn device.close(self: own[Self]) -> own[boot.window];  // also: region.close
/// Fails for a device `.none`, and for one found at run time that no unit stands before.
pub fn device.enable_transfers(self: &Self) else Unconfined;
```

### 17.2 Memory for devices

A device reaches only pages that are lent to it, `lend p to nic for .write` (section 10.5), and it learns their address
only from a `device_address` or `device_part` made by the loan. So a descriptor names only what is lent.

Devices store an address in many ways, and the braces of the field say which. `address: T` is the whole address, or
`address_low: u32` and `address_high: u32` are its halves; `length: T` is the length of a `device_part`; every other
name is an ordinary bit field of the device in the same word. `units` serves for an address stored without its low bits
and for a length in blocks, `less_one` for a length stored minus one. Without braces a `device_address` is a `u64`.

The program writes such a field, in a register or in memory, by `write`: the address or part first, then the ordinary
fields as in every register. An assignment gives an address alone, so it is refused where ordinary fields stand beside
it [`type-mismatch`]. Two halves of a register that lie in different words are two stores, in the order of the braces. A
field for the low half alone needs a device declared with `address_bits: 32`, whose loans lie below that limit.

```gabbro
layout Controller {
    commands: register[device_address[self, .shared, 4096], .write] at 0x98 {
        address: units[64, u58] at 6;
        cycle: u1 at 0;
    }
}

layout Region {
    data: device_part[self, .read_write] at 0 {
        address_low: u32 at 0;
        address_high: u32 at 32;
        length: less_one[u22] at 96;
        interrupt: u1 at 127;
    }
}
```

So a command in memory and one in a register are written alike, `region.data.write(packet.part(0, n), interrupt: 1)` and
`c.commands.write(loan.address(0, 4096), cycle: 1)`, each at once.

A field that may be empty, as the second buffer of a command or the end of a chain, has the type
`optional[device_address[...]]` or `optional[device_part[...]]`; `.none` is stored as 0. No loan begins at address 0 of
a device, so no other value looks like it.

A buffer that stays with the device for ever, such as a ring of descriptors, is lent once `for .shared`; small packets
can be copied out of shared buffers with `copy_in`, which costs no invalidation. Transfers from one device to another
lend the window of the second. A device begins transfers only after `d.enable_transfers()`.

**Order.** Nothing orders what the program and a device do with memory they share but three fences:

| Fence | Meaning | Part of |
|---|---|---|
| before the device | what was stored before is visible to the device when it gets this access | `start` of a register, `begin` of a question, `write_whole`, `submit`, a `.release` store into the loan; alone, `loan.before_device()` |
| after the device | what the device wrote before it gave this value is visible from here on | `read`, `take`, `change`, an answer with `value:`, an `.acquire` load from the loan |
| before reading | what was stored in the loan before is visible to the device before a later load from the loan | alone, `loan.before_reading()` |

So a data sheet that has a register as `.write`, `.read_write` or `.write_ones` says that the device looks at no memory
because of it. Two rules ask for the first two, for each device and its loans for `.shared` and `.watched`
[`order-missing`]:

1. *After a store* into a loan the first fence stands before any other store into a register of the device, and before
   the function returns; but where the loan, or a part of it, is a `&mut` parameter, it is the caller that has stored.
2. *Before a copy* out of a loan, or before `&` of it is passed on, the second fence stands on every way from the start
   of the function, and from the last `start`.

Two stores into the loan itself have no order: the device may see the second first, and the checker does not know which
place it polls. So an index, an owner bit or a flag that tells the device about other memory is an `atomic` field of the
layout. Its `store(n, .release)` is the first fence, and what the device writes of this kind is read with
`load(.acquire)`, the second.

```gabbro
layout Engine {
    work: register[device_address[board.engine, .shared, 8], .write] at 0x00;
    speed: register[u32, .write] at 0x08;
    go: register[u32, .starts] at 0x0C;
    done: register[u32, .read] at 0x10;
}

layout Work { input: u32 at 0; output: u32 at 4; }

interface EngineBoard { declare engine: device[Engine]; }

declare board: platform[EngineBoard];

fn compute(work: &mut lent[Work, board.engine, .shared], answer: &mut Work) {
    work.input = 7;
    board.engine.speed.write(2); // refused [order-missing]: it may arrive before the 7
    board.engine.go.start(1);
    shared.copy_in(work, &out *answer); // refused [order-missing]: nothing was heard of the device since it began
    if board.engine.done.read() == 1 { shared.copy_in(work, &out *answer); }
}
```

The third fence is for the question whether the device still looks: the program stores its new index, then loads the
place where the device says from which index on it wants a `start`. No rule can ask for it, since a program without it
reads nothing wrong; it may only omit a `start`, and its wait ends by the deadline.

An interrupt gives no order by itself: what a device wrote may arrive after it. One that is itself a store of the
device, a message, comes after its other stores where the platform promises `.message_ordered`; with `needs
.message_ordered` its handler starts behind the second fence.

### 17.3 Translation for devices

`iommu.group(&d)` gives the devices that cannot be told apart, and `g.attach(&s)` a space of their own. Faults arrive at
`on interrupt(line: .device_fault, priority: p)`. It is an interrupt of the unit and not a fault of the code that runs,
so its handler is held off and takes locks like any other, asks `g.next_fault(q)` until nothing is left, lends each
missing page and returns. A translation cache in a device is used only with the promise `.translation_flush`.

```gabbro
// gabbro/iommu.gab
/// The devices of one group, which cannot be told apart.
@opaque(.linear) pub record Devices[D: device_name, S: Place];
pub record NotIsolated;
/// At `group`, `attach` and `detach` no loan to the device lives [`borrow-conflict`]: it was made for one translation.
pub union Place { free; attached; }
@fresh pub fn group[L: register_layout](d: &device[L]) -> Devices[d, .free] else NotIsolated;
@ends pub fn Devices.free(self: Devices[D, .free]);
/// The devices translate by `s` from now on, and `lend ... to d` uses it by itself. What takes a right in `s` away then
/// waits for their unit too.
pub fn Devices.attach(self: Devices[D, .free], s: &space) -> Devices[D, .attached] costs 1600;
/// The next access that met no page.
pub record Missing { address: usize; writes: bool; }
pub fn Devices.next_fault(self: &Devices[D, .attached], q: &mut cpu.quiet) -> Missing else Empty;
@ends pub fn Devices.detach(self: Devices[D, .attached]) -> Devices[D, .free] else Quarantined
    uses wait confirmation
    costs 1600;
```

### 17.4 A driver, line by line

[drivers/card.gab](../examples/language/drivers/card.gab) reads sectors of a card that the bus finds, and that announces
an answer by a message:

```gabbro
// drivers/card.gab, excerpt
pub record Card {
    registers: own[device[Registers]];
    memory: lent[pages, registers, .shared];
    invariant memory.len >= 4096;
}

pub fn Card.open(w: &mut own[boot.window], found: &bus.Found, memory: own[pages]) -> Card else own[pages] {
    let card = bus.open::[Registers](w, found, region: 0) else fail memory;
    defer else w.join(card.close());
    prepare(&card) else fail memory;
    let loan = lend memory to card for .shared else refused { fail refused.value; }
    card.memory.write(loan.address(0, 4096));
    card.message.write(card_messages.target(0, cpu: 0));
    return Card(registers: card, memory: loan);
}

pub fn Card.read(self: &mut Card, number: u31, target: &out [512]u8) else Failed
    uses read answers, wait event, machine
{
    let until = time.seconds(1).from_now();
    let mut seen = answers.load(.acquire);
    self.registers.sector.start(number as u32);
    let mut answer = self.registers.done.read();
    while answer.number != number bounded 16 {
        answers.wait_while(seen, until)?;
        seen = answers.load(.acquire);
        answer = self.registers.done.read();
    } else fail Failed();
    if answer.failed { fail Failed(); }
    shared.copy_in(&self.memory.as_layout::[Sector]().bytes, target);
}
```

- `Registers` is the data sheet: an address that only a loan to this very device can give (`self`), a register whose
  store starts the work and clears `done`, `done` with two parts read at once, and a place for the message.
- `Card` keeps the device and the memory it may reach together. The type of `memory` names the field before it.
- `find` in the same file compares the numbers of maker and product, which give no right. `Card.open` cuts the registers
  out of the window that the program holds. `prepare` binds the message and calls `enable_transfers`, before anything is
  lent: a device that nothing confines gets neither. A failure gives back window and pages. The register for the memory
  takes only the address of the loan, the one for the message only a `message_target`.
- `lend ... for .shared` lasts as long as the driver, so no sector costs an invalidation. `Card.close` ends it before
  the window goes back; if the device cannot be stopped the pages stay in quarantine.
- In `Card.read` the handler of the message adds 1 to `answers` and wakes who waits. `seen` is read before the start, so
  an answer that comes at once ends the wait. The loop has a bound for messages of an earlier sector or without a cause,
  the wait a deadline, since a device may never answer. The message says only that looking is worthwhile: `done.read()`
  tells what is ready, and it is the fence without which `copy_in` would be refused.

### 17.5 What else devices do

None of this has a verb of its own; each row says which forms of the sections before cover it.

| | Form |
|---|---|
| a device vanishes | its registers give any value of their type, its questions end by their deadline, and `take_back` returns when the unit has cut it off. `d.close()` ends it; `bus.at` tells what is there now |
| a device hangs | the program resets it by its registers and calls `transfer.restart()`; an accelerator by `queue.reset(until: t)`. Work that was open ends as `Failed`, and its loans can be taken back |
| one device in several parts, for several holders | each part that has a number on the bus is found by `bus.at` and is a device of its own, with its own translation (section 17.3); a queue with registers of its own is a `region` |
| a device that translates by the space of a program | `g.attach(&s)`. A place without a page is the interrupt `.device_fault`; its handler lends the page and returns, and the device repeats the access, or the transfer fails |
| devices that reach one another | the window of the second is lent to the first (section 17.2) |
| memory reached from another machine | the network device holds the loan, `lend p to nic for .shared`, and serves the other machine out of it. What is written there is an outside value that may come at any time; an answer by a question orders it, a session says from whom it is, and `take_back` ends it |
| logic that is loaded (FPGA) | the device that loads is a device like others: the design, `embedded.bytes("filter.design")`, is lent to it for `.read`, and a question tells that it runs. Its registers are a `region` then, and what the design does is confined like any device |
| storage in zones, forced writes | a question that appends and answers with the place; durable is what a `flush` answered (section 10.6) |
| interrupts that reach a user program | `on interrupt(line: .messages(m), priority: 1)` in a hosted program, with `.user_interrupts`; its kernel hands over the target, `state.accept(m.target(i, cpu))` |
| a running program that is replaced or moved | the old one sends its state over a channel or a session, the new one tests it like any outside value (sections 12.4, 18.3). Two that go on from one state are excluded by the row `noRestore` |

## 18. Guests, monitors and loaded code

### 18.1 Virtual processors

`guest.run(&mut v, until: t)` runs a virtual processor like `user.run`. Its cases:

| Case | Then |
|---|---|
| `.memory(access)`, `.port(access)`, `.register(access)` | the guest touched a place that is not its memory; `access` is linear |
| `.call(access)` | the guest asked the host; `access.arguments()` |
| `.halted`, `.interrupted`, `.stopped` | it waits for an interrupt, and the next `run` sleeps until one is there or `t` has passed; an interrupt of the host arrived, or `t` has passed; `g.stop(i)` |

An `access` is consumed by exactly one of its operations `complete_read`, `complete_write`, `complete_call`, `retry` and
`reject` [`value-leaked`]. It borrows the processor, so `v` cannot run before the answer. The host decodes nothing:
where a processor does not say which access it was, `guest.run` reads the instruction, at most 400 steps that its
`costs` contain. The whole program is [guest/disk.gab](../examples/language/guest/disk.gab). `v.state()` has the
registers of the guest, and its memory is read and written, as in section 16.6. That memory is a `space` made with
`space.create_guest()`, of which `guest.create(s)` makes the machine. A device goes to a guest with its group (17.3). A
guest that itself runs guests needs `.nested_guests`. For a confidential guest the host is a `party`; `attest.quote`
proves its image.

```gabbro
// gabbro/guest.gab
@opaque(.linear) pub record Machine;
@opaque(.linear) pub record Processor;
/// An access that the guest waits for; it is answered once.
@opaque(.linear) pub record Access;
pub record Stopped;
pub union Exit { memory(Access); port(Access); register(Access); call(Access);
    halted; interrupted; stopped; }
pub union Reason { timer; counters; random; debug; system(u32); }
pub fn create(memory: own[space]) -> own[Machine] else Rejected[own[space]]
    uses allocate
    costs 2400
    needs .guests;
/// The host cannot read the memory, which `accept` gives page by page; pages for exchange are `shared`.
pub fn create_confidential(memory: own[space]) -> own[Machine] else Rejected[own[space]]
    uses allocate
    costs 2400
    needs .confidential_guests;
pub fn Machine.accept(self: &mut Machine, p: own[pages])
    uses wait confirmation
    costs 1600 + 400 * cpu.count()
    needs .confidential_guests;
@ends pub fn Machine.into_space(self: own[Machine]) -> own[space] else Rejected[own[Machine]]
    costs 2400;
/// More accesses that leave the guest; those to state of the host always do.
pub fn Machine.trap(self: &mut Machine, r: Reason);
pub fn Machine.refresh(self: &Machine)
    uses wait confirmation
    costs 1600 + 400 * cpu.count();
@fresh pub fn Machine.processor(self: &Machine, index: u32, start: u64) -> own[Processor] else Busy;
@ends pub fn Processor.free(self: own[Processor]);
/// From any context: inject an interrupt, force the processor out.
pub fn Machine.interrupt(self: &Machine, index: u32, number: u32);
pub fn Machine.stop(self: &Machine, index: u32);
pub fn run(v: &mut Processor, until: deadline) -> Exit from v
    uses wait event
    costs 2000 + 8 * cpu.vector_state_bytes;
pub fn Processor.state(self: &mut Processor) -> &mut user.State from self;
pub fn Access.address(self: &Access) -> u64;  // also: value
/// A longer access of the guest arrives as several, in the order of the addresses.
pub fn Access.size(self: &Access) -> usize ensures result <= 8;
pub fn Access.is_write(self: &Access) -> bool;
pub fn Access.arguments(self: &Access) -> [4]u64;
pub fn Access.register(self: &Access) -> cpu.Register;
pub fn Access.processor(self: &mut Access) -> &mut Processor from self;
/// Writes the value where the instruction wants it and steps past the instruction.
@ends pub fn Access.complete_read(self: Access, value: u64);
@ends pub fn Access.complete_write(self: Access);
@ends pub fn Access.complete_call(self: Access, results: [4]u64);
/// Repeats the instruction after the host has mapped the place; `reject` raises the fault of the guest's hardware.
@ends pub fn Access.retry(self: Access);  // also: reject
pub fn copy_in[T: wire](m: &Machine, a: u64, target: &out T) else user.Fault
    costs 160 + 16 * size_of::[T]();
pub fn copy_out[T: wire](m: &Machine, a: u64, source: &T) else user.Fault
    costs 160 + 16 * size_of::[T]();
```

### 18.2 Monitor

A program below the kernel runs `on arrival(.monitor)`, and the software above it in worlds. `declare services:
provides[Power](from_world: normal);` implements an interface for the software above.

```gabbro
// gabbro/world.gab
pub fn new(entry: u64) -> world;
pub fn world.state(self: &mut world) -> &mut user.State from self;
pub fn run(w: &mut world) -> user.Exit
    uses wait event
    costs 1600 + 8 * cpu.vector_state_bytes;
/// Memory that belongs to the world.
pub fn protect(p: own[pages], for_world: &world) -> lent[pages, world, .read_write]
    uses wait confirmation
    costs 1600 + 400 * cpu.count();
```

### 18.3 Code that is loaded

A module that is compiled separately is loaded against an interface `I`, and calls go through the function values of `I`
and its contracts. Whether bytes are the output of the compiler cannot be seen in them, so who compiles signs: the
program declares whom it believes, `declare builder: party(signs: BUILDER_KEY);`, and `code.load::[I, builder](bytes,
into: p)` accepts nothing else.

A caller of `I` knows no body, so each function of an `interface` that is loaded states `costs` with `steps:` and
`stack:` [`contract-missing`]. A call through the module counts with these numbers, the depth of a stack with `stack:`
too (section 11.1), and `load` fails for a module whose code was compiled with a larger bound.

The signature covers the code, the text of `I`, the target, the version of the language and a number that rises with
each release; `load` compares them, refuses a number below `least`, and fails for the rest. That the owner of this key
signs nothing but what the compiler made is the row `imageIntact`, which says the same of the image. Nothing that leads
into a module outlives it: a function of it is called through the module and is no value to keep [`borrow-stored`], and
no function of `I` gives away a function value or a `dyn` [`borrow-escapes`].

**Generated code.** Machine code that a program makes for itself has no text that the checker has seen, so it does not
run inside the program. A generator can produce Gabbro text and give it to the checker and compiler as a library,
`code.build::[I](text, into: p, steps: n)`; the result is a checked module like any other. Its output can also run as a
user program, entered by `user.run`, or, below a hosted program, in another process. `declare tracing:
static_choice(initial: false);` is read by `if tracing.is_on() {`, a jump that `set` rewrites.

```gabbro
// gabbro/code.gab
/// Code beside the program, from its loading until it runs.
@opaque(.linear) pub record Module[I: interface_name, S: Loading];
pub union Loading { loaded; running; }
pub record Kept[I: interface_name] { pub old: Module[I, .running]; pub new: Module[I, .loaded]; }
/// `least` is the lowest release that is accepted; the program keeps it where an old one must not come back.
pub fn load[I: interface_name, S: party](
    bytes: &[]u8,
    into: own[pages],
    least: u64
) -> Module[I, .loaded] else Rejected[own[pages]]
    costs 3_200_000 + 560 * bytes.len;
/// Fails also when checking and compiling take more than `steps`.
pub fn build[I: interface_name](
    text: &[]u8,
    into: own[pages],
    steps: usize
) -> Module[I, .loaded] else Rejected[own[pages]]
    costs steps;
/// Makes the module executable on every processor.
pub fn publish[I: interface_name](l: Module[I, .loaded]) -> Module[I, .running]
    uses wait confirmation
    costs 8000 + 400 * cpu.count();
pub fn Module.into_pages(self: Module[I, .loaded]) -> own[pages];
/// Waits until no call is inside.
pub fn Module.unload(self: Self, until: deadline) -> own[pages] else Rejected[Self]
    uses wait event
    costs 8000;
/// Callers see the old or the new module; `F` takes over the state.
pub fn Module.exchange[F: function](
    self: Module[I, .running],
    new: Module[I, .loaded],
    convert: F,
    until: deadline
) -> Self else Kept[I]
    uses wait event
    costs 8000;
pub fn static_choice.is_on(self: &static_choice) -> bool;
pub fn static_choice.set(self: &static_choice, value: bool)
    uses wait confirmation
    costs 8000 + 400 * cpu.count();
```

### 18.4 Isolation in time

Domains declared `isolated: true` share no state that a clock could reveal. Memory for them is taken with
`pages.allocate_at(count, .colors_of(d))`. `cpu.switch_domain(q, d)`, when one of the two domains is isolated, clears
the state the hardware's row names and takes a fixed time; `q` is the `cpu.quiet` of the caller. Threads of one
processor core belong to one domain at each moment.

## 19. Accelerators

An accelerator is a device that runs Gabbro functions: a graphics, tensor or signal processor, with one set of forms.
Such a function is a *kernel*. A whole program with one, which doubles 1024 numbers:

```gabbro
// compute/first.gab, whole
use compute.histogram.ComputeBoard;

declare app: domain(memory: 8 * MiB);
declare board: platform[ComputeBoard];

/// Runs once for each place of `xs`, 64 lanes side by side.
fn double(xs: &mut []u32) on grid(xs.len, group: 64) { xs[lane.index] *%= 2; }

fn main() -> u8 on start {
    let last = run() else return 1;
    if last != 2046 { return 2; }
    return 0;
}

fn run() -> u32 else Failed {
    let limit = time.seconds(1).from_now();
    let mut queue = accelerator.open::[board.gpu](0, slots: 1, until: limit)?;
    defer queue.close(limit);
    let mut numbers = pages.allocate_slice::[u32](1024)?;
    for i in 0 ..< numbers.len { numbers[i] = i as u32; }
    let done = double.run(&mut queue, xs: numbers, until: limit)?;
    defer done.xs.free();
    return done.xs[1023];
}
```

`run` is a call of a kernel: the numbers go in and come back in `done`, by the name of the parameter. What it does is
three steps that a program can also write alone, to start several kernels before it waits: `lend` gives memory to the
device, as to any other (section 10.5), `dispatch` starts the kernel, `wait` ends it. **The path from here:**

| Step | You can then | Read | Program |
|---|---|---|---|
| 1 | run one kernel | 19.1 to *Memory*, the first example of 19.3 | [compute/first](../examples/language/compute/first.gab) |
| 2 | let the lanes of a group work together | the rest of 19.1 | [compute/histogram](../examples/language/compute/histogram.gab) |
| 3 | record several kernels at once, and chain work without waiting | the rest of 19.3 | [compute/scaled](../examples/language/compute/scaled.gab) |
| 4 | keep memory at the device, use several devices | 19.4, 19.7 | [compute/service](../examples/language/compute/service.gab) |
| 5 | choose places by data; use the units for matrices | 19.8; 19.5 | [compute/radix](../examples/language/compute/radix.gab), [compute/product](../examples/language/compute/product.gab) |
| 6 | follow rays through a scene | 19.9 | [compute/light](../examples/language/compute/light.gab) |

### 19.1 Kernels

```gabbro
// compute/scaled.gab, excerpt
fn add_scaled(a: f32, x: &[]f32, y: &mut []f32) on grid(y.len, group: 64) requires x.len == y.len {
    y[lane.index] = fma(a, x[lane.index], y[lane.index]);
}
```

`on grid(n, group: g)` runs the body once for each of `n` lanes, in groups of `g`. `grid(rows, columns, group: [8, 32])`
has two dimensions, `grid(planes, rows, columns)` three, in the order of a view: `v[lane.row, lane.column]`. **What a
kernel changes comes through `&mut`**, an atomic or an appender too; through `&` it only reads, `load` and `get`
included [`kernel-form`]. It gives no result, does not fail, and `uses` nothing: no allocation, lock, clock or static,
no call through a function value or a `dyn`, no recursion [`kernel-form`]. The same holds for what it calls and for the
stages of section 20, except that a function which a kernel calls may give a result and fail.

| Name | Value |
|---|---|
| `lane.index`, or `lane.plane`, `lane.row`, `lane.column` | the lane's place in the grid |
| `group.index`, or `group.plane`, `group.row`, `group.column` | the group's place among the groups |
| `group.lane`, `group.size` | the lane in its group, the written number of lanes |
| `group.present`, `group.first` | how many lanes the group has, fewer than `group.size` at the end of a grid that is no multiple; how many the groups before it have |
| `subgroup.index`, `subgroup.lane`, `subgroup.size`, `subgroup.present` | the set of lanes that run together, the same way |

A grid without `group:` leaves the size of the group to the device. A kernel that uses subgroups names their size,
`subgroup: 32`, or writes `subgroup: .native` and is checked for every size from 4 to 128 that divides the group; a
group of fewer lanes has no subgroup [`kernel-form`]. The names of the table exist in kernels only [`name-unknown`]; a
function that a kernel calls gets them as parameters, `g: &group_id`. They are not plain, so no lane is handed the place
of another.

**Numbering.** Lanes are numbered without gaps, the last extent fastest, as the elements of a view lie: the lanes of a
subgroup read `v[lane.row, lane.column]` side by side. The checker knows for `on grid(n, group: g)` that `lane.index ==
group.first + group.lane`, `group.first == group.index * g`, `group.first + group.present <= n` and `group.lane ==
subgroup.index * subgroup.size + subgroup.lane`; for `group: [8, 32]` that `group.row == lane.row / 8` and `group.column
== lane.column / 32`, and that two lanes with the same `group.row` and `group.column` are of one group. So `lane.row %
8` and `lane.column % 32` are a place in the group. No extent is above `1 << 32`: a dispatch with a larger one, or one
above the limit of the device, fails. So an index is a `usize` that the compiler computes in 32 bits.

**Memory.** Parameters that borrow are memory of the device, locals are memory of the lane, and `group.memory::[f32,
64]()` is memory of the group, `group_memory[f32, 64]`. Every lane writes to it, `row[i] = x`, without a `mut` because
the name is one of a memory that all share. An element is read after a barrier before which some lane has written it
[`read-before-write`]: the index of a write is solved for the place of the writing lane, in a sum such as `32 * i + j`
for the part with the largest factor first. Only a condition that speaks of the place alone may stand around that write,
and a loop around it whose passes all run counts with each of its numbers. An element of type `atomic` begins with a
`store` in the same way. More of it than a listed family has is refused [`capability-missing`]. `&near[a ..< b]` borrows
a part of it like a slice. [compute/smooth.gab](../examples/language/compute/smooth.gab) takes a mean of neighbours,
with the unit for copies, and [compute/heat.gab](../examples/language/compute/heat.gab) one of a plane, with tiles in
the memory of the group.

**Five kernels.** The first three are accepted, the others not; the two rules behind them follow.

```gabbro
fn smooth_once(x: &[]f32, y: &mut []f32) on grid(y.len, group: 64) requires x.len == y.len {
    let row = group.memory::[f32, 64]();
    row[group.lane] = x[lane.index];
    group.barrier();
    let next = row[(group.lane + 1) % group.present];
    y[lane.index] = 0.5 * (x[lane.index] + next);
}

fn until_settled(xs: &mut []u32) on grid(xs.len, group: 64) {
    let mut left = xs[lane.index];
    // All lanes of the group ask the same and go on together.
    while group.any(left > 0) bounded 32 { left /= 2; } else { left = 0; }
    xs[lane.index] = left;
}

fn agreed(a: f32, y: &mut []f32) on grid(y.len, group: 64) {
    let e = group.broadcast(approx.exp::[20](a), 0); // the value of lane 0 for all
    if e > 1.0 { group.barrier(); }
    y[lane.index] = e;
}

fn read_too_early(x: &[]f32, y: &mut []f32) on grid(y.len, group: 64) requires x.len == y.len {
    y[lane.index] = x[lane.index];
    group.barrier(); // for the lanes of one group only
    y[lane.index] += y[(lane.index + 64) % y.len]; // refused [passes-conflict]: a lane of another group writes it
}

fn disagree(a: f32, y: &mut []f32) on grid(y.len, group: 64) {
    if approx.exp::[20](a) > 1.0 {
        group.barrier(); // refused [barrier-divergent]: each lane may get another value within the bound
    }
    y[lane.index] = a;
}
```

**Disjoint access.** Two lanes do not write the same place, and none reads what another writes, unless every way through
the text from the one access to the other passes a barrier for both of them: `group.barrier()` for lanes that are
decided to be of one group, else `grid.barrier()` [`passes-conflict`]. It is decided from the index expressions as in
section 9.4. A call counts as an access to everything that its arguments borrow, a write for `&mut`, whatever its body
does; so a function that writes gets a part, `helper(&mut y[lane.index])`.

**Functions of a group.** One whose header says `requires together(.group)` is called by the group as one. What it gets
as `requires uniform(near, .group)` is one borrow for all lanes, `&mut near` or `group.part(y)`: the call is one access
of the group, with a barrier between it and what the lanes did before or do after. Its body is checked like that of a
kernel with one group, `g.lane` in the place of `group.lane`.

A `&mut` parameter is one borrow that the whole grid holds; this rule divides it. `group.part(y)` gives a group its
part, and a kernel that takes it reaches the array in no other way [`passes-conflict`]. Shared counters are `atomic`;
the group sees those in its memory and in its part, the device all others, so no scope is written. Places chosen by data
are section 19.8. The place given to `image.store`, the argument of `row_mut` and the ends of a range are indices in
this sense.

**Barriers.** `group.barrier()` waits for all lanes of the group and makes their writes visible to each other;
`grid.barrier() else Unsupported` does so for the whole grid. What lanes do as one says so in its signature, `requires
together(.group)` or `requires uniform(x, .group)`, and is refused where some may not arrive or bring another `x`
[`barrier-divergent`]. The checker walks through the text once with one scope, the largest in which all lanes reach the
place: `.lane`, `.subgroup`, `.group` or `.grid`, at first `.grid`.

1. A constant, a parameter of the kernel and `group.size` are uniform in `.grid`; the other names of `group` but
   `group.lane` in `.group`; `subgroup.index`, `.size` and `.present` in `.subgroup`; `subgroup.lane` and `lane` in
   `.lane`; a parameter of another function as its `requires uniform` says, else in `.lane`. A borrow is like its place
   and length, a load like its index; from an array that a lane writes at most `.group`, and `.lane` where such a write
   may stand since the last `group.barrier()`. An atomic operation is `.lane`. So is an approximate result (section
   6.3), an operation of `flushed` and the bits of a computed NaN, also of uniform arguments, because each lane may get
   another one of the admitted values; `group.broadcast` makes one of them. The result of another call is as its
   `ensures uniform` says, else like its arguments, of which `group` and `subgroup` count as `.lane`; every other
   expression is like its least uniform part.
2. A variable is as uniform as the least of its values and of the scopes in which it is assigned.
3. Inside a branch, a `match` or a loop, the scope is the smaller of the one before and that of the condition.
4. After a branch that can leave by `return`, by `?` or by a failure, the scope stays that small to the end of the
   function; after one with `break` or `continue`, to the end of the loop, for all its passes.
5. `together(s)` holds where the scope is at least `s`.

```gabbro
// gabbro/core.gab, continued
pub const lane: lane_id;
pub const group: group_id;
pub const grid: grid_id;
pub union ScanKind { inclusive; exclusive; }
pub union LaneScope { subgroup; group; grid; }
@field pub fn lane_id.index(self: &lane_id) -> usize;  // also: row, column, plane
@field pub fn group_id.index(self: &group_id) -> usize;  // also: row, column, plane, first, lane
@field pub fn group_id.size(self: &group_id) -> usize ensures result > 0;
@field pub fn group_id.present(self: &group_id) -> usize ensures result > 0 && result <= self.size;
pub fn group_id.barrier(self: &group_id) requires together(.group);
pub fn grid_id.barrier(self: &grid_id) else Unsupported
    requires together(.grid)
    needs .cooperative_grid;
pub fn group_id.memory[T: zeroable, N: usize](self: &group_id) -> group_memory[T, N] from self
    ensures uniform(result, .group);
/// The elements from self.first on, one for each lane that the group has.
pub fn group_id.part[T: type](self: &group_id, xs: &mut []T) -> &mut []T from xs
    requires self.first + self.present <= xs.len
    ensures uniform(result, .group)
    ensures result.len == self.present;
/// One lane, every lane of the group has p; the sum, x of one lane.
pub fn group_id.any(self: &group_id, p: bool) -> bool requires together(.group) ensures uniform(result, .group)
    costs 800;  // also: all
/// Floats in pairs, in the order of the lanes.
pub fn group_id.add[T: number](self: &group_id, x: T) -> T
    requires together(.group)
    ensures uniform(result, .group)
    costs 800;
/// The smallest of them, and so with `max` the largest.
pub fn group_id.min[T: number](self: &group_id, x: T) -> T
    requires together(.group)
    ensures uniform(result, .group) && !(result > x)
    costs 800;
pub fn group_id.max[T: number](self: &group_id, x: T) -> T
    requires together(.group)
    ensures uniform(result, .group) && !(result < x)
    costs 800;
/// Puts the values together as `add` does its numbers, by a function of two of them; it need not be associative.
pub fn group_id.fold[F: function, T: plain](self: &group_id, x: T, combine: F) -> T
    requires together(.group)
    ensures uniform(result, .group)
    costs 800;
/// The `add` of the lanes before this one, with .inclusive also its own; zero where there is none.
pub fn group_id.scan_add[T: number](self: &group_id, x: T, kind: ScanKind) -> T
    requires together(.group)
    costs 1600;
/// The same over the lanes of the grid: the groups before one after the other, then those of this group. A group waits
/// until the ones before it have come here.
pub fn grid_id.scan_add[T: number](self: &grid_id, x: T, kind: ScanKind) -> T
    requires together(.grid)
    costs 3200
    needs .ordered_groups;
pub fn group_id.broadcast[T: plain](self: &group_id, x: T, lane: usize) -> T
    requires together(.group) && uniform(lane, .group) && lane < self.present
    ensures uniform(result, .group)
    costs 800;
/// How many lanes before this one in the group have the same bucket; takes 4 * buckets bytes of group memory.
pub fn group_id.rank_by(self: &group_id, bucket: usize, buckets: usize) -> rank
    requires bucket < buckets && uniform(buckets, .group) && together(.group)
    ensures result.bucket == bucket
    costs 64 + 32 * self.size;
@field pub fn rank.bucket(self: &rank) -> usize;
/// The unit for copies moves the first min(source.len, target.len) elements once for the group while its lanes go on.
@fresh pub fn group_id.copy_start[T: plain](
    self: &group_id,
    source: &[]T,
    target: &mut []T
) -> copying from source, target
    requires together(.group) && uniform(source, .group) && uniform(target, .group)
    costs 16 * source.len;
/// A barrier of the group for `target`, whose copied elements are written then.
@ends pub fn copying.wait(self: copying) requires together(.group);
/// The element starts[block] + rank; Outside where the block has fewer or xs ends before, two comparisons.
pub fn slice.place[T: plain](
    self: &mut []T,
    starts: &offsets,
    block: usize,
    rank: &rank
) -> &mut T from self else Outside
    requires block < starts.blocks;
/// The prefix sum of the counts.
@fresh pub fn offsets.of(counts: &[]u32) -> own[offsets] else OutOfMemory
    ensures result.blocks == counts.len
    uses allocate
    costs 800 + 16 * counts.len;
@fresh pub fn offsets.allocate_on[D: device_name](
    queue: &accelerator.queue[D],
    blocks: usize
) -> lent[offsets, D, .read_write] else OutOfMemory
    ensures result.blocks == blocks && result.serves(queue.device)
    uses allocate;
/// For sums that come back from a device: tests that none is less than the one before.
pub fn offsets.from_sums(sums: own[[]u32, pages]) -> own[offsets, pages] else Rejected[own[[]u32, pages]]
    requires sums.len > 0
    ensures result.blocks == old(sums.len) - 1
    costs 800 + 16 * sums.len;
@field pub fn offsets.blocks(self: &offsets) -> usize;
pub fn appender.of(xs: own[[]T, pages]) -> own[Self, pages] requires xs.len <= 1 << 31;
/// The array and how many of its elements were reserved, all of them after a `reserve` that failed.
pub fn appender.finish(self: own[Self, pages]) -> (items: own[[]T, pages], count: usize);
/// One load, and one addition where the load finds room; no lane waits for another. Fails if fewer than `count` are
/// left, and nobody gets these.
@fresh pub fn appender.reserve(self: &Self, count: usize) -> &mut []T from self else Rejected[usize]
    requires count <= 1024
    ensures result.len == count;
/// All lanes of the grid come here, each with its own count, 0 where it has nothing. The elements lie in the order of
/// the groups, in a group in that of the lanes, so the array is the same after every run.
@fresh pub fn appender.reserve_in_order(self: &Self, count: usize) -> &mut []T from self else Rejected[usize]
    requires count <= 1024 && together(.grid)
    ensures result.len == count
    costs 3200
    needs .ordered_groups;
/// An element that an earlier kernel reserved; one that reserves from the same array reads none [`passes-conflict`].
pub fn appender.get(self: &Self, index: usize) -> &T from self else Outside;
pub fn appender.clear(self: &mut Self) on batch;
@field pub fn appender.len(self: &Self) -> usize ensures result <= 1 << 31;
```

### 19.2 Operations of a subgroup

The lanes of a subgroup that exist, `subgroup.present` of them, combine their values without memory. A lane that shall
not take part gives the neutral value, `subgroup.add(select(p, x, 0))`. Results of floats depend on the size of the
subgroup, so under `deterministic` a kernel that adds floats either names it, `subgroup: 32`, and gets one sum
everywhere, or takes the subgroup of the target that runs it.

```gabbro
// gabbro/core.gab, continued
pub const subgroup: subgroup_id;
@field pub fn subgroup_id.index(self: &subgroup_id) -> usize;  // also: lane
@field pub fn subgroup_id.size(self: &subgroup_id) -> usize ensures result >= 4 && result <= 128;
@field pub fn subgroup_id.present(self: &subgroup_id) -> usize
    ensures result > 0 && result <= self.size;
/// Floats in pairs: lane 0 with 1, 2 with 3, then these results, until one is left.
pub fn subgroup_id.add[T: number](self: &subgroup_id, x: T) -> T requires together(.subgroup)
    ensures uniform(result, .subgroup);  // also: multiply
pub fn subgroup_id.min[T: number](self: &subgroup_id, x: T) -> T
    requires together(.subgroup)
    ensures uniform(result, .subgroup) && !(result > x);
pub fn subgroup_id.max[T: number](self: &subgroup_id, x: T) -> T
    requires together(.subgroup)
    ensures uniform(result, .subgroup) && !(result < x);
pub fn subgroup_id.and[T: integer](self: &subgroup_id, x: T) -> T requires together(.subgroup)
    ensures uniform(result, .subgroup);  // also: or, xor
/// In any order; all lanes get the same result.
@error(products: 0) pub fn subgroup_id.add_approx[T: floating](self: &subgroup_id, x: T) -> T
    requires together(.subgroup)
    ensures uniform(result, .subgroup);
pub fn subgroup_id.fold[F: function, T: plain](self: &subgroup_id, x: T, combine: F) -> T
    requires together(.subgroup)
    ensures uniform(result, .subgroup);
/// The `add` of the lanes before this one, with .inclusive also its own; zero where there is none.
pub fn subgroup_id.scan_add[T: number](self: &subgroup_id, x: T, kind: ScanKind) -> T
    requires together(.subgroup);
// also: scan_min, scan_max
pub fn subgroup_id.any(self: &subgroup_id, p: bool) -> bool requires together(.subgroup)
    ensures uniform(result, .subgroup);  // also: all
/// bit i is p of lane i, 0 for a lane that does not exist.
pub fn subgroup_id.ballot(self: &subgroup_id, p: bool) -> [4]u32
    requires together(.subgroup)
    ensures uniform(result, .subgroup);
/// All lanes have the same x.
pub fn subgroup_id.same[T: readable](self: &subgroup_id, x: T) -> bool
    requires together(.subgroup)
    ensures uniform(result, .subgroup);
pub fn subgroup_id.broadcast[T: plain](self: &subgroup_id, x: T, lane: usize) -> T
    requires together(.subgroup) && uniform(lane, .subgroup) && lane < self.present
    ensures uniform(result, .subgroup);
/// x of the lane that this lane names; Outside where it does not exist.
pub fn subgroup_id.shuffle[T: plain](self: &subgroup_id, x: T, lane: usize) -> T else Outside
    requires together(.subgroup);
/// x of the lane by places further, counted around self.present.
pub fn subgroup_id.rotate[T: plain](self: &subgroup_id, x: T, by: usize) -> T
    requires together(.subgroup);
```

### 19.3 Dispatch

```gabbro
// compute/scaled.gab, excerpt
pub fn run_on_device(
    queue: &mut accelerator.queue[board.gpu],
    x: &lent[[]f32, board.gpu, .read],
    y: &mut lent[[]f32, board.gpu, .read_write]
) else Failed
    requires x.len == y.len
{
    add_scaled.run(queue, a: 2.0, x, y, until: time.milliseconds(50).from_now())?;
}
```

`k.run(q, ..., until: t)` is a call that ends when the kernel has. The arguments are those of the kernel, where a
parameter `&T` takes a loan of `T` to the queue's device for `.read`, and `&mut T` one for `.read_write`
[`type-mismatch`]; `run` also takes the owner of whole pages, lends it and takes it back. `requires` is decided here.
`k.dispatch(q, ...)` with the same arguments, but loans only, returns at once with a *ticket*; one that is refused, as
where all `slots:` of the queue are taken, gives them back like any other call (section 8). A kernel may be generic like
every function, `scale::[f32].run(...)`, and is compiled for each instance that the program names; names of the function
around it are handed on by value, as arguments. A type or a constant that only the run knows chooses among instances by
a `match` at the host, `.wide => blur::[9].run(...)`, so nothing is compiled while the program runs.

**Facts.** What a kernel ensures is known to the calls after it in the same batch, and after the `wait` to later
dispatches for as long as no kernel gets the loan to write, for ever after `into_common()`; not at the host, where what
comes back from a device is an outside value. So a kernel that needs a fact about contents, such as indices below a
length, gets it from a loan of program memory for `.read` (section 10.5), or from one `accelerator.copy`, which
`ensures` that the copy is equal. A family without `.checked_code` (section 19.7) gives no `ensures`: there a kernel
reads such indices from a loan of program memory, or uses `get`. For a copy the contract of the driver can say more:
`needs .copies_exactly(board.gpu)` selects that line of the platform (section 24.2), and `accelerator.copy` ensures
equality there too. [compute/sparse.gab](../examples/language/compute/sparse.gab) does so.

A ticket is linear. What it was given, a loan borrowed or moved into it, is in one of four places at a time:

| The loan is | From | The program may | It leaves by |
|---|---|---|---|
| lent | `lend`, `allocate_slice` | what its right leaves (section 10.5), and dispatch | `dispatch`, `take_back`, `free` |
| at work | a `dispatch` that succeeds, `run` while it waits | nothing beside the ticket; `done`, `done_until` and `hand_over` leave it there | `wait`, which gives it back, lent, once the work has ended; if `wait` or `run` fails, into quarantine |
| in quarantine | the work was given up and may still go on | end it with `free`, which waits for nothing; every other use, also a move, is refused [`borrow-conflict`] | `free`: the memory goes back to the system when the work has ended; `queue.reset`: lent again, what was lent for writing with unknown contents, a `rays.scene`, `video.decoder` or `video.encoder` as it was made |
| ended | `take_back`, `free` | use the memory, after `take_back` | |

A loan that was only borrowed for the work keeps its name in quarantine; one that was moved into the ticket has none
after a `wait` that failed, and its memory goes back to the system when the work has ended. To go on waiting is
`ticket.done_until(t)`, which keeps the ticket. `moving.wait`, `take_back`, `allow` and `into_common` that fail do the
same to their loan, whether it was given by value or behind a borrow.

A header says where the quarantine is, and nothing of it is written. A function returns only when no loan in its result
or behind one of its borrows is in quarantine [`borrow-conflict`]: until then it has reset the queue, or it fails. A
function that gives a loan behind a borrow to work of an accelerator says so, `uses dispatch xs`; when it fails, its
caller finds this loan in quarantine, as after a `run`, and every other loan as it was:

```gabbro
use compute.histogram.ComputeBoard;

declare board: platform[ComputeBoard];

type words = lent[[]u32, board.gpu, .read_write];

fn double(xs: &mut []u32) on grid(xs.len, group: 64) { xs[lane.index] *%= 2; }

fn doubled(q: &mut accelerator.queue[board.gpu], xs: &mut words) else Failed
    uses machine, wait event, dispatch xs
{
    double.run(q, xs, until: time.seconds(1).from_now())?;
}

pub fn twice(q: &mut accelerator.queue[board.gpu], mut xs: words) else Failed
    uses machine, wait event
{
    defer xs.free(); // Also in quarantine
    doubled(q, &mut xs) else {
        q.reset(until: time.seconds(5).from_now())?;
        doubled(q, &mut xs)?; // Lent again
    }
}
```

The type of a ticket names what it holds, one type for each parameter behind a borrow. A `loan` that is given moves into
the ticket, `ticket[k, lent[...], lent[...]]`, and `wait` returns it in a record with the names of the parameters; such
a ticket lies in a record, a ring or a static, so several pieces of work are on their way while the program goes on, and
share what all of them read by `another()` (section 10.5). A ticket with `&loan` or `&mut loan` is a borrow.

**Batches.** Work that belongs together is a function `on batch`. Its body calls kernels, draws and other batches:

```gabbro
// compute/scaled.gab, excerpt
fn blur_often(front: &mut []f32, back: &mut []f32, times: usize in 0 ..< 1000) on batch
    requires front.len == back.len
{
    for _ in 0 ..< times {
        blur(x: front, y: back);
        blur(x: back, y: front);
    }
}
```

A batch is dispatched like a kernel. Its body runs on the processor and only records: parameters behind a borrow are
memory of the device, which it passes on and never reads or writes [`kernel-form`]; numbers it computes with as usual.
Their extents it knows, and so it may name a part of them or see them in another shape, `&mut data[a ..< b]`,
`data.split_mut(n)`, `view.of_mut(data, [rows, columns]) else ...`: what depends on place and extents alone touches no
memory, here and in a kernel, and two calls share memory only where their parts do. Calls that share memory one of them
writes take effect in the written order, the others at the same time and, where the device has them, on separate units;
the program writes no barrier. The device is notified once. `k.indirect(groups: &g, ...)` in a batch takes the number of
groups in each dimension from memory of the device, `g: [R]atomic[u32]`, and never runs more than the grid of the header
has. The language has batches too, `accelerator.copy` and `fill_zero`.

**Work that waits for work.** `ticket.hand_over()` gives the loans back at once, each `L` as `moving[L]`: on its way,
and usable for nothing but the next dispatch, on whichever queue, `m.free()`, or `m.wait(until: t) -> L else Failed`. A
dispatch that takes a `moving` loan runs after the work the loan comes from, without the processor. `&m` lends it to
several readers, on several queues at the same time; `loan.split(n)` makes two loans, which two kernels may write.
`blur_and_add` in [compute/scaled.gab](../examples/language/compute/scaled.gab) does so: `add_scaled.dispatch(second, a:
1.0, x: held.back, y: held.front)`, with `held = blurred.hand_over()`.

A program that drives the hardware itself uses two values instead of a queue, `accelerator.code::[k, d]() -> launch[k,
d, .code]` and, with loans to `d`, `k.arguments(...) -> launch[k, d, .arguments]`, and writes them into the packet
layout of `d` (section 17). A layout that has a field of one of the two types has exactly one of each, for the same `k`
and `d`, and none inside an array or an optional [`kernel-mismatch`]. The queue, rings, tables, doorbells and fences of
the language are Gabbro code of this kind.

```gabbro
// gabbro/accelerator.gab
/// How many devices of D the machine has, at most the `most` of its declaration.
pub fn count_of[D: device_name]() -> usize;
/// The device has the ability, instruction or promise `c` (section 24).
pub fn has[D: device_name](index: usize, c: target.capability) -> bool
    requires index < count_of::[D]();
/// A queue of the device index, for `slots` pieces of work at a time; one more is not started, and its dispatch fails.
/// Unsupported where the machine has no such device of the listed families.
@fresh pub fn open[D: device_name](index: usize, slots: usize, until: deadline) -> own[queue[D]] else Unsupported
    requires slots > 0
    uses allocate, wait event
    costs 40000;
/// Memory of work that has not ended by `until` stays in quarantine.
@ends pub fn queue.close(self: own[Self], until: deadline)
    uses wait event
    costs 40000;
@field pub fn queue.device(self: &Self) -> usize;
pub fn lent.serves(self: &Self, device: usize) -> bool;
/// Stops and clears the device and ends the quarantine of its memory; work on its way has failed, as `wait` tells.
pub fn queue.reset(self: &mut Self, until: deadline) else Failed
    uses wait event
    costs 40000;
@fresh pub fn queue.allocate_slice[T: zeroable](self: &Self, count: usize) -> lent[[]T, D, .read_write] else OutOfMemory
    ensures result.len == count && result.serves(self.device)
    uses allocate;
@fresh pub fn queue.allocate_view[T: zeroable, R: usize](
    self: &Self,
    extents: [R]usize
) -> lent[view[T, R], D, .read_write] else OutOfMemory
    ensures result.serves(self.device)
    ensures forall k in 0 ..< R: result.extents[k] == extents[k]
    uses allocate;
@ends pub fn ticket.wait(self: Self, until: deadline) -> arguments[K, H] else Failed
    uses wait event;
@ends pub fn NotStarted.free(self: Self);  // Ends every loan that a refused dispatch returns, as `moving.free` does
pub fn ticket.hand_over(self: Self) -> moving_arguments[K, H];
pub fn ticket.done(self: &Self) -> bool;
/// Waits like `wait` and leaves the ticket as it is.
pub fn ticket.done_until(self: &Self, until: deadline) -> bool uses wait event;
@ends pub fn moving.wait(self: Self, until: deadline) -> L else Failed uses wait event;
@ends pub fn moving.free(self: Self);  // Ends the loan and the memory when the work has ended, without waiting for it
pub fn fill_zero[T: zeroable](target: &mut []T) on batch;
pub fn copy[T: plain](source: &[]T, target: &mut []T) on batch
    requires source.len == target.len
    ensures forall i in 0 ..< source.len: same_bits(target[i], source[i]);
pub fn write_time(target: &mut u64) on batch;  // The clock of the device; ticks_per_second is its rate
pub fn ticks_per_second[D: device_name]() -> u64;
pub union LaunchPart { code; arguments; }
pub fn code[K: function, D: device_name]() -> launch[K, D, .code];
```

### 19.4 Device memory

`queue.allocate_slice` gives memory at the device from the start; `x.free()` ends it. Memory of the program becomes
visible by `lend xs to d for .read`. No copy is made; without `.unified_memory` each access crosses the bus. Where the
hardware moves pages to whoever uses them, this changes no value, only the time, and has no form. `resources[R, N, d]`
is a table of buffers or images that a kernel indexes with any value, `r.get(i) else Outside`. The table owns the loans,
so an entry never names memory that is not lent. A kernel has the parameter `t: &resources[R, N, d]`, a dispatch the
argument `&t`; while work that was given up may still read the table, its operations fail with `Quarantined`. Lanes of a
subgroup that name different entries take one step for each entry on some families.

**Streams.** What the program writes or reads again and again stays lent, for `.watched` on the way in and `.shared` on
the way out. Such a loan is an argument of `accelerator.copy`, or of a batch whose parameter has the type `&lent[T, d,
.watched]` or `&mut lent[T, d, .shared]` and that hands it on to `copy`; no other kernel takes one, and that copy
ensures nothing about contents.

The program stores the input before the dispatch, which makes it visible, and takes the output by `shared.copy_in` after
`wait`; so a batch needs no `lend`, no `take_back` and no invalidation. `take_back` of memory that began at the device
copies nothing either: the pages stay where they are, and the program reads them over the bus. Who reads much lets
`accelerator.copy` bring it into a loan of its own memory first.
[compute/service.gab](../examples/language/compute/service.gab) answers that way.

```gabbro
// gabbro/resources.gab
@ends pub fn resources.close(self: Self) -> [N]optional[lent[R, D, .read]] else Quarantined
    costs 240 + 32 * N;
@fresh pub fn resources.new() -> Self costs 240 + 32 * N;
pub fn resources.get(self: &Self, index: usize) -> &R from self else Outside;
/// Puts a loan in and returns the one before.
pub fn resources.set(
    self: &mut Self,
    index: usize,
    value: lent[R, D, .read]
) -> optional[lent[R, D, .read]] else Rejected[lent[R, D, .read]]
    requires index < N;
pub fn resources.take(self: &mut Self, index: usize) -> optional[lent[R, D, .read]] else Quarantined
    requires index < N;
```

### 19.5 Units with a fixed function

A unit is reached by functions that exist on every target; where the unit is missing, the body runs (section 24.1).

**What a unit may answer.** Units of two makers do not always give the same result, nor does one of them in two runs.
That keeps no unit out: the meaning names every answer that is allowed, and each of them is safe. There are three kinds:

| The answer is | Written | Examples |
|---|---|---|
| exact | nothing | `multiply_add`, `requantize`, `packing.unpack`, a copy |
| any within a bound | `@error(...)`, section 6.3 | `multiply_add_approx`, a texel, a ray that meets a triangle |
| any value of its type | `@outside` | a picture or a stream of a video unit |

In all three a number that comes out of a unit and leads to a place is compared with the length before a program gets
it or, in the third, before it is an index. The comparison is part of the instructions of the row, so no family trusts
the unit for it. What a unit reads and writes itself is held to the loans by whoever stands before the device (section
10.5). So a unit that is wrong, or whose maker tells little of it, makes a wrong picture and no access that the program
has not lent. A `deterministic` program has the first and the second kind — the kind it writes: `multiply_add` exact,
`multiply_add_approx` within its bound on the unit of the target — and not the third [`approximate-result`].

**Matrices.** A `tile` is the value that the unit takes.
`matrix.rows::[S, T, U]()`, `columns` and `inner` tell the shape that the family multiplies at once for these types, and
are 1 where it has no unit: a tile is one element then, and a lane computes it alone. So one kernel fits all shapes, in
its header too, `on grid(parts(n, matrix.rows::[S, T, U]()))`, and the checker decides it for each shape of the families
it is built for. Units that add outer products step by step compute the exact `multiply_add`; those that add a dot
product at once differ in their order, as `multiply_add_approx`.

Element types are `f64` to `f16`, `bf16`, `f8`, `f8_wide`, `matrix.f6`, `matrix.f6_wide`, `matrix.f4`, `i8` and `i4`.
Lanes that part ways multiply too: a tile of one column is a vector, and each lane may bring another matrix. Where the
unit has a mode or needs a permission of the operating system, the operations of `matrix` enter and leave it and the
start of the program asks for it; `vec[T, .native]` keeps the length it has outside, and a target whose system refuses
has no row. [compute/product.gab](../examples/language/compute/product.gab) multiplies matrices of any size on every
family.

`texel[F]` is what an image of the format `F` holds: `vec[f32, 4]`, for formats of whole numbers `u32` or `i32` or a
vector of them, with fewer channels a shorter vector, with one a number. An image has up to `levels` sizes, each half
the one before; `upload` or `texture.fill_levels` gives a level its contents. A `resources` table of images stands for
an image with layers.

```gabbro
// gabbro/matrix.gab
/// 1, 2, 4, 8, 16, 32 or 64.
pub fn rows[S: number, T: number, U: number]() -> usize ensures result > 0 && result <= 64;  // also: columns, inner
pub fn load[R: usize, C: usize, T: number](part: &view[T, 2]) -> tile[T, R, C]
    requires part.extents[0] == R && part.extents[1] == C
    costs 16 * R * C;
/// Elements that part does not have are fill.
pub fn load_or[R: usize, C: usize, T: number](part: &view[T, 2], fill: T) -> tile[T, R, C]
    costs 16 * R * C;
/// From rows of small vectors, for elements of 4 bits.
pub fn load_packed[R: usize, C: usize, P: usize, T: number](part: &view[vec[T, P], 2]) -> tile[T, R, C]
    requires part.extents[0] == R && part.extents[1] * P == C
    costs 16 * R * C;
/// t[P * k + p, j] is part[k, j][p]: the order that units with sums of P products take as it lies. Who multiplies by
/// one matrix often brings it into this order once.
pub fn load_grouped[R: usize, C: usize, P: usize, T: number](part: &view[vec[T, P], 2]) -> tile[T, R, C]
    requires part.extents[0] * P == R && part.extents[1] == C
    costs 16 * R * C;
/// Elements of t that part has no place for are left out.
pub fn store[T: number, R: usize, C: usize](part: &mut view[T, 2], t: &tile[T, R, C])
    costs 16 * R * C;
pub fn transpose[T: number, R: usize, C: usize](t: &tile[T, R, C]) -> tile[T, C, R]
    costs 16 * R * C;
/// total[i, j] = fma(a[i, k] as S, b[k, j] as S, total[i, j]) for k from 0; S holds every T and U; integers wrap.
pub fn multiply_add[S: number, T: number, U: number, R: usize, C: usize, K: usize](
    a: &tile[T, R, K],
    b: &tile[U, K, C],
    total: &mut tile[S, R, C]
)
    costs 16 * R * C * K;
/// The same sum in any order, where small values may count as zero.
@error(products: 1) pub fn multiply_add_approx[S: number, T: number, U: number, R: usize, C: usize, K: usize](
    a: &tile[T, R, K],
    b: &tile[U, K, C],
    total: &mut tile[S, R, C]
)
    costs 16 * R * C * K;
/// (t[i, j] * scale[j] + 2^(shift[j] - 1)) >> shift[j], computed exactly, plus zero, saturated to S.
pub fn requantize[S: integer, R: usize, C: usize](
    t: &tile[i32, R, C],
    scale: &[C]i32,
    shift: &[C]u8,
    zero: S
) -> tile[S, R, C]
    requires forall j in 0 ..< C: shift[j] > 0 && shift[j] < 63
    costs 32 * R * C;
// gabbro/texture.gab
pub union Filter { nearest; linear; }
pub union Edge { clamp; repeat; mirror; zero; }
pub record Sampler { pub smaller: Filter; pub larger: Filter; pub between_levels: Filter; pub edges: Edge; }
pub union PixelFormat { r8; rg8; rgba8; rgba8_srgb; bgra8; r16; rg16; r16_float; rg16_float; rgba16_float; r32_float;
    rg32_float; rgba32_float; rgb10_a2; rg11_b10_float; r8_uint; r32_uint; rg32_uint; rgba32_uint; r32_int; d16; d32;
    bc1; bc3; bc4; bc5; bc6h; bc7; astc_4x4; }
/// An image with zeros at the device of the queue.
@fresh pub fn create[F: PixelFormat, R: usize, D: device_name](
    queue: &accelerator.queue[D],
    extents: [R]usize,
    levels: u8
) -> lent[image[F, R], D, .read_write] else OutOfMemory
    requires R == 2 || R == 3
    uses allocate;
/// For a pipeline with `samples: 4`.
@fresh pub fn create_samples[F: PixelFormat, D: device_name](
    queue: &accelerator.queue[D],
    extents: [2]usize
) -> lent[samples[F], D, .read_write] else OutOfMemory
    uses allocate;
@error(inputs: 8) pub fn resolve[F: PixelFormat](source: &samples[F], target: &mut image[F, 2]) on batch;
/// Six square images around a point, for the directions x, -x, y, -y, z and -z.
@fresh pub fn create_cube[F: PixelFormat, D: device_name](
    queue: &accelerator.queue[D],
    size: usize,
    levels: u8
) -> lent[cube[F], D, .read_write] else OutOfMemory
    uses allocate;
pub fn upload_face[F: PixelFormat](source: &[]u8, target: &mut cube[F], face: usize in 0 ..< 6, level: u8) on batch;
/// The face is that of the greatest amount among x, y and z, any of them where two are equal; m is this amount.
/// The place on it is ((s / m + 1) / 2, (t / m + 1) / 2) with (s, t) = (-z, -y), (z, -y), (x, z), (x, -z), (x, -y)
/// and (-x, -y) for the six faces. Texels beyond an edge are those of the face there.
@error(inputs: target.texel_bits) pub fn sample_cube[F: PixelFormat](
    t: &cube[F],
    s: &Sampler,
    direction: vec[f32, 3],
    level: f32
) -> texel[F];
pub fn upload[F: PixelFormat](source: &[]u8, target: &mut image[F, 2], level: u8) on batch;
pub fn clear[F: PixelFormat](target: &mut image[F, 2], value: [4]f32) on batch;
/// Fills each level from the one before, every texel with the mean of four.
@error(inputs: 8) pub fn fill_levels[F: PixelFormat](target: &mut image[F, 2]) on batch;
/// The level is the logarithm of the longer of across and down, counted in texels, at most 0.5 more or less. For this
/// and the next two, a coordinate is at most 2^-target.texel_bits away, a level 2^-target.level_bits.
@error(inputs: target.texel_bits) pub fn sample[F: PixelFormat, R: usize](
    t: &image[F, R],
    s: &Sampler,
    uv: vec[f32, R],
    across: vec[f32, R],
    down: vec[f32, R]
) -> texel[F];
@error(inputs: target.texel_bits) pub fn sample_level[F: PixelFormat, R: usize](
    t: &image[F, R],
    s: &Sampler,
    uv: vec[f32, R],
    level: f32
) -> texel[F];
/// `sample` with up to `most` samples along the longer of across and down, for surfaces seen from the side; how many
/// and with which weights is open. The level is that of the shorter one, or higher where more samples would be needed.
@error(inputs: target.texel_bits) pub fn sample_along[F: PixelFormat](
    t: &image[F, 2],
    s: &Sampler,
    uv: vec[f32, 2],
    across: vec[f32, 2],
    down: vec[f32, 2],
    most: u32 in 1 ..= 16
) -> texel[F];
/// Each of the four texels of level 0 counts as 1 where `reference < texel`, else 0, and these are filtered: how much
/// light passes.
@error(inputs: target.texel_bits) pub fn sample_nearer[F: PixelFormat](
    t: &image[F, 2],
    s: &Sampler,
    uv: vec[f32, 2],
    reference: f32
) -> f32
    requires F == .d16 || F == .d32;
/// The first channel of the four texels around uv.
@error(inputs: target.texel_bits) pub fn gather[F: PixelFormat](
    t: &image[F, 2],
    s: &Sampler,
    uv: vec[f32, 2]
) -> vec[f32, 4];
pub fn image.load(self: &Self, at: [R]usize) -> texel[F] else Outside;
/// Not for `d16`, `d32`, `rgba8_srgb` and the formats in blocks, `bc1` to `astc_4x4` [`capability-missing`].
pub fn image.store(self: &mut Self, at: [R]usize, value: texel[F]) else Outside;
pub fn image.fetch_add(self: &image[.r32_uint, R], at: [R]usize, value: u32, o: order) -> u32 else Outside;
pub fn image.add(self: &image[.r32_uint, R], at: [R]usize, value: u32, o: order) else Outside;
```

### 19.6 Views, tiles, sparse data

Matrices in memory are views (section 6.7). `tile[T, R, C]` is a value of `R` rows and `C` columns in the registers of a
lane, subgroup or unit; the compiler places it. It computes like a number, element by element, `t * 0.5 + u`, a number
where a tile is expected stands for all its elements, and `t[i, j]` is one element. `tile[T, .native, .native]` has the
shape of the unit in the processor that runs the program, `t.rows` and `t.columns`, with the limits of `vec[T, .native]`
(section 6.3). `matrix.load(&a[i ..< i + R, j ..< j + C])` fills one, in the order of elements that the unit wants, and
`matrix.store(&mut c[...], &t)` writes one back. A sparse format is a few arrays whose index arrays are bounded by a
`requires` with `forall`; [compute/sparse.gab](../examples/language/compute/sparse.gab) multiplies by one.

### 19.7 Several families

A kernel names no family. The platform description lists the kinds of devices that may fill the role, of any makers,
each with its family and the way it is found, and the image contains each kernel compiled for each of them:

```gabbro
// platform/workstation.gab, excerpt
        declare gpu: accelerator(
            units: [
                unit(family: .gfx11, window: .through(system_driver)),
                unit(family: .xe2, window: .through(system_driver)),
                unit(family: .ga100, window: .through(vendor_driver)),
                unit(family: .processor)
            ]
        );
```

A family is, like an architecture, a row of the compiler's table: its lowering, the sizes of its subgroups, its group
memory, its abilities. What a kernel needs (`needs .float64`, a subgroup size) is checked for each listed one
[`capability-missing`]. In a kernel, in its header and in what both call, `target` speaks of the family it is being
compiled for, and a dispatch evaluates the header for the family of its queue; everywhere else, constants of a module
included, it speaks of the processor, and a kernel that names such a constant is refused [`kernel-form`].

The host asks `accelerator.has::[board.gpu](index, c)` what a device can do. The family `.processor` is the program's
own processor, present on every machine: its contexts run the groups one after another. The build report names, for each
family, every operator, call, load and index that takes more than one instruction, with its place and their number:
divisions, small floats, an index of 64 bits, a table read by entries, a tile reordered, a view that the lanes of a
subgroup do not walk along its last dimension.

**Several devices.** The interface says how many devices the program can use, `declare gpu: accelerator(most: 4);`, one
if it says nothing. `board.gpu` is one holder for all of them, `accelerator.count_of::[board.gpu]()` are present, and a
queue belongs to one, `accelerator.open::[board.gpu](index: i, slots: 8, until: t)`. Memory that a queue allocates lies
at its device, `queue.device`, which never changes. A dispatch asks of each of its loans that this device reaches it,
`x.serves(q.device)` [`requires-unproven`]: every device reaches memory of the program, and memory of another one where
`target.has(.device_to_device)`. With one device there is nothing to write.

A family whose final code comes from a compiler of its vendor lacks the ability `.checked_code`. That compiler is an
outside party: its code reaches only what is lent to the device, and writes outside values.

`window:` is an address, `.discovered` for a device on a bus that the program drives itself, or `.through(p)` for a
party `p`, a driver in a process or kernel of its own, as every hosted program needs it. The row of a family lists the
numbers of maker and product of its devices, so nothing else tells a device that is discovered from another of the same
maker. Then the image of a kernel and the arguments of a dispatch are messages to `p`, memory is lent to `p` and to the
device, one question is sent for each batch, and the device lacks `.checked_code`.

The rest of the program stays. What a device needs before its first queue, such as firmware of its maker, the driver of
the family takes from the image and hands to the device; that firmware reaches no more than the device.

**What a guarantee costs here.** Bounds, races and lifetimes cost nothing in a kernel. These cost time, and each can be
given up where a program does not need it, in the text and for one value or one place:

| Cost | The guarantee behind it | Without it |
|---|---|---|
| `/`, `sqrt` and small `f32` in several steps | one exact result on every device | `flushed[f32]`, `approx.exp::[20](x)`, `multiply_add_approx` (6.3) |
| a sum of floats in a fixed order | the same sum in every run | `subgroup.add_approx`; for arrays none is needed, the order runs in parallel |
| the test of an index that comes from data | no access outside | none where a `requires` with `forall` covers the array, and the host that lends it proves it once; `rank`, `offsets`, `reserve` give places that need no index |
| a wait behind a `.relaxed` load | no value justifies itself | a plain load, where no one writes at the time |
| zeros in new memory of a device | nobody reads what another program left | memory that is allocated once and used again |
| an access over the bus | `lend` never copies | `accelerator.copy` into memory of the device, once; `.watched` and `.shared` loans for what is sent again and again |
| subgroups of one written size | a result that does not depend on the device | `subgroup: .native`, checked for each size |

### 19.8 Places chosen by data

Sorting, compaction and the building of trees write to a place computed from data. Two forms keep the lanes apart:

**By counting.** `offsets` holds the exclusive prefix sum of an array of counts, and only `offsets.of` on the processor
and `scan.sums` in a batch fill it. Its blocks `starts[b] ..< starts[b] + counts[b]` do not overlap, because it is a
prefix sum; sums that do not fit stay at the largest number. A `rank` holds the bucket of a lane and how many lanes
before it in the group have the same one. `out.place(&starts, block: b, rank: k)` is then a place of its own for every
lane: two lanes of a group with one bucket differ in the rank, and lanes with another bucket or group must differ in
`b`, decided from `b` as an index made of `k.bucket` and `group.index` and from what the branches around it say of these
[`passes-conflict`].

Ranks from two calls of `rank_by` do not differ in this sense, and no lane gets the rank of another, since a rank is not
plain. The result is deterministic. `xs.parts(&starts)` gives the blocks to the passes of a `for ... on` on the
processor. Sums that a device wrote prove nothing there: `take_back` returns them as `[]u32`, of which
`offsets.from_sums` makes `offsets` again by one pass.

**By reserving.** `appender[T]` is an array with an atomic counter, from which each lane reserves elements that nobody
else gets, `let place = kept.reserve(1) else return;`; one that it does not write keeps what it held. A family has at
most `1 << 21` lanes that have begun and not ended, stopped ones included, so the counter of 32 bits passes the end by
less than it can hold. The order of the elements depends on the schedule; `reserve` states no order, so it keeps that
also under `deterministic`. With `.ordered_groups` a family starts the groups in order and lets each that has begun
run on;
there `reserve_in_order` gives the elements in the order of the lanes, and `grid.scan_add` sums over the grid in one
pass. What a kernel has to tell, a wrong input or a message, it reserves in an appender of records.
[compute/radix.gab](../examples/language/compute/radix.gab) sorts with the first form,
[compute/keep.gab](../examples/language/compute/keep.gab) filters with the second.

```gabbro
// gabbro/scan.gab
pub fn sums(counts: &[]atomic[u32], starts: &mut offsets) on batch
    requires starts.blocks == counts.len;
/// The array is cut into blocks of 256, each is put together like the lanes of a group by `add`, and the results are an
/// array for which the same holds. So the sum of floats is one on every device.
pub fn total[T: number](xs: &[]T, sum: &mut T) on batch;  // also: least, greatest
/// The same with a function of two values, which need not be associative.
pub fn fold[F: function, T: plain](xs: &[]T, into: &mut T, combine: F) on batch requires xs.len > 0;
/// sums[i] is the sum of the blocks before that of i, by the same rule, plus that of its block up to xs[i].
pub fn prefix[T: number](xs: &[]T, sums: &mut []T) on batch requires sums.len == xs.len;
pub fn exclusive[T: number](xs: &mut []T) -> T costs 16 * xs.len;
```

### 19.9 Rays

A ray meets the triangles of a scene; the question is which one first. Many families have units that walk a tree of
boxes and test triangles, and `rays` reaches them. Where a family has none, the same functions run their bodies, so a
program is written once. This one follows light through a scene, one path for each lane:

```gabbro
// compute/light.gab, excerpt
    for _ in 0 ..< 5 {
        let hit = scene.nearest(&ray, 255) else {
            bright = weight * (0.75 + 0.25 * ray.direction[1]);
            break;
        }
        let surface = &surfaces[hit.triangle as usize];
        weight *= surface.shine;
        ray = bounced(&ray, &hit, surface, &mut state);
    }
```

The whole program is [compute/light.gab](../examples/language/compute/light.gab). `surfaces[hit.triangle as usize]` has
no test of its own: `nearest` ensures a number below `scene.triangles`, and the kernel requires that `surfaces` is as
long.

**The scene.** A `rays.scene` is one piece of memory of the device with *parts* and *places*. A part is a set of
triangles or of boxes, built from arrays; a place puts a part somewhere, turned and scaled, and many places may name
one part. All lies in one loan, so nothing in it can name memory that has ended. Only the functions of this module see
how it is laid out. `build` makes a part anew, `move_part` keeps its tree and takes other corners, which is faster to
do and slower to search; `arrange` sets the places and comes after both: where it is missing or older than a part, a
search meets what was there before, or nothing. In a new scene nothing is met, nor in one that `queue.reset` gives
back: a tree that was written in part is never searched.

**Numbers.** The triangles are counted through all parts, those of part 0 first, each part with the room that it was
created with. `create` fixes these numbers, like the length of a slice, and the program knows them without reading
memory of the device. So one array describes the surfaces of a whole scene, and one comparison of lengths covers every
hit.

**What a hit is.** The two units of two makers do not agree on every ray: at an edge one finds the left triangle, one
the right. The meaning admits both. `@error(inputs: n)` says here that the answer is the exact one for a ray and
corners that are a little different: each coordinate of the direction by at most `2^-n` of its largest one; each of the
origin and of a corner, and each number of a matrix, by at most `2^-n` of the largest amount among origin and corners,
before and after the place has moved them. A corner that several triangles of a part name is moved once for all of
them. So no ray passes between two triangles of one part that share an edge, and which of them it meets stays open, as
does which of two at one distance. `target.ray_bits` is `n` for the family. What is open is a number, a distance or a
hit instead of a miss close to an edge, never an access.

A ray with a coordinate that is not finite, a direction of zero, a `least` below 0 or one above `most` meets nothing.
The instructions of the row test this before the unit gets the ray, except what the checker has decided. Whether a hit
at exactly `least` or `most` counts is open.

**A choice for each candidate.** `scene.search(&ray, mask, |c| ...)` asks a function `(c: &Hit) -> optional[f32]` about
what the ray meets, in any order, and each at most twice: leaves with holes, or shapes that a program computes itself
in the boxes of a part. `.none` lets the ray pass. For a triangle any number accepts it, at `c.distance`; for a box the
number is the distance of the hit, and one outside the box or outside `least` to `most` counts as `.none`. A unit
leaves out what lies behind a hit that it has, and where the function answers a second time otherwise, either answer
may count. It captures by `&` only, changes nothing and cannot fail, and the scope inside it is `.lane`
[`kernel-form`]: so how often it runs does not show.

**Lanes that part ways.** After a hit each lane goes on with another surface, and a subgroup takes one step for each
kind. `lane.regroup(key)` lets the device put lanes with equal keys together before they go on; a family without that
ability does nothing. A lane keeps its place and all its values, so no result changes. A kernel that calls it has
neither `group:` nor `subgroup:` in its header, uses `lane` alone of the names of section 19.1, and no operation that
needs lanes together [`kernel-form`].

```gabbro
// gabbro/rays.gab
pub record Ray {
    pub origin: vec[f32, 3];
    pub direction: vec[f32, 3];  // Of any length; distances count in it
    pub least: f32;
    pub most: f32;
}
pub record Hit {
    pub distance: f32;
    pub place: u32;
    pub triangle: u32;  // Through all parts; in a part of boxes the number of the box
    pub u: f32;
    pub v: f32;  // The point is (1 - u - v) * a + u * b + v * c
    pub front: bool;  // The corners are counter-clockwise from where the ray comes
}
pub record Place {
    pub part: u32;
    pub matrix: [3][4]f32;  // From the part to the scene
    pub mask: u8;  // Met by a ray whose mask has a bit in common
}
/// Nothing between `least` and `most`.
pub record Missed;
/// A scene with rooms[p] triangles or boxes in part p, and up to `places` places. Nothing is in it yet.
/// More triangles in all or in one part, or more places, than the device can hold are OutOfMemory.
@fresh pub fn create[D: device_name](
    queue: &accelerator.queue[D],
    rooms: &[]usize,
    places: usize
) -> lent[scene, D, .read_write] else OutOfMemory
    requires rooms.len > 0 && places > 0
    ensures result.rooms.len == rooms.len && result.places == places && result.serves(queue.device)
    ensures forall p in 0 ..< rooms.len: result.rooms[p] == rooms[p]
    ensures result.triangles == sum_of(p in 0 ..< rooms.len: rooms[p])
    uses allocate;
/// How many triangles or boxes each part has room for.
@field pub fn scene.rooms(self: &scene) -> &[]usize from self;
@field pub fn scene.places(self: &scene) -> usize;
/// The sum of all rooms.
@field pub fn scene.triangles(self: &scene) -> usize ensures result <= 1 << 31;
/// A triangle that names no corner, or one whose corner is not finite, is never met.
pub fn build(target: &mut scene, part: usize, corners: &[][3]f32, triangles: &[][3]u32) on batch
    requires part < target.rooms.len && triangles.len <= target.rooms[part];
/// The least and the greatest corner of each box.
pub fn build_boxes(target: &mut scene, part: usize, boxes: &[][2][3]f32) on batch
    requires part < target.rooms.len && boxes.len <= target.rooms[part];
/// The triangles of the last `build` with other corners; a part that has none stays as it is. A triangle that names no
/// corner now or did not at the `build` is never met, nor one with a corner that is or was not finite.
pub fn move_part(target: &mut scene, part: usize, corners: &[][3]f32) on batch
    requires part < target.rooms.len;
/// A place that names no part, or whose matrix has no inverse, is empty.
pub fn arrange(target: &mut scene, places: &[]Place) on batch requires places.len <= target.places;
/// The nearest triangle; boxes are passed over.
@error(inputs: target.ray_bits) pub fn scene.nearest(self: &scene, ray: &Ray, mask: u8) -> Hit else Missed
    ensures result.triangle as usize < self.triangles && result.place as usize < self.places
    costs 400 + 200 * self.places * (1 + self.triangles);
/// Whether there is any triangle, for shadows.
@error(inputs: target.ray_bits) pub fn scene.blocked(self: &scene, ray: &Ray, mask: u8) -> bool
    costs 400 + 200 * self.places * (1 + self.triangles);
/// Whether there is anything that `take` accepts.
@error(inputs: target.ray_bits) pub fn scene.blocked_by[F: function](self: &scene, ray: &Ray, mask: u8, take: F) -> bool
    costs 400 + (200 + 2 * costs_of::[F]()) * self.places * (1 + self.triangles);
/// The nearest hit that `take` accepts. For a box `c.distance` is where the ray enters it, u and v are 0 and front is
/// false.
@error(inputs: target.ray_bits) pub fn scene.search[F: function](
    self: &scene,
    ray: &Ray,
    mask: u8,
    take: F
) -> Hit else Missed
    ensures result.triangle as usize < self.triangles && result.place as usize < self.places
    costs 400 + (200 + 2 * costs_of::[F]()) * self.places * (1 + self.triangles);
// gabbro/core.gab, continued
pub fn lane_id.regroup(self: &lane_id, key: u32);
```

### 19.10 Pictures in motion, packed data

Units for video take a stream or pictures and give the other. No body stands behind them, since no text says which of
many right streams an encoder makes; what they write is an *outside value*, and `@outside` marks it. A program needs the
ability, `needs .video_decode(.av1)`, or asks the device with `accelerator.has`.

A decoder is memory of the device that holds the pictures to which later ones refer. They are zeros at first, so a
stream that refers to one that it never sent shows zeros. A stream comes from outside and may be anything.
`video.read_headers` takes one picture with its headers apart on the processor, in Gabbro, and `video.decode` gets what
it found, as the drivers of all makers want it. The unit reads `source` and its own memory, writes the two images and
`state`, and nothing else is in its reach; a stream or an image with other extents than the decoder leaves the images
as they were and sets `broken`.

`video.encode` never writes behind `target`; `made.bytes` is an outside value like the rest, so a program compares it
with `target.len` before it takes that part. `video.motion` tells for each square of 4 by 4 texels where it was in the
picture before; a square for which `moved` has no place is left out, a place without a square is zero.

`packing.unpack` is exact on every device. A block is broken if its end lies before that of the block before or beyond
`source`, if it is not well formed by the text of its packing, or if it gives more than `block` bytes. The ends are
compared before a unit gets them. What a block does not fill of its `block` bytes is zeros, and a broken one is zeros
as a whole. A unit has a row only where its answer is this one for broken blocks too.

```gabbro
// gabbro/video.gab
pub union Coding { h264; h265; av1; vp9; jpeg; }
pub union NotOpened { unsupported; no_memory; }  // The device has no unit for this coding or these extents
pub record Broken;
pub layout Decoded { bytes: u32 at 0; shown: u32 at 4; broken: u32 at 8; }  // 0 is no
pub layout Encoded { bytes: u32 at 0; whole: u32 at 4; }
/// For pictures of these extents, rows and columns, with 8 or 10 bits; `kept` earlier ones stay at hand.
@fresh pub fn open_decoder[D: device_name](
    queue: &accelerator.queue[D],
    coding: Coding,
    extents: [2]usize,
    kept: usize
) -> lent[decoder, D, .read_write] else NotOpened
    requires kept <= 16
    uses allocate;
@fresh pub fn open_encoder[D: device_name](
    queue: &accelerator.queue[D],
    coding: Coding,
    extents: [2]usize,
    bits_each_second: u64
) -> lent[encoder, D, .read_write] else NotOpened
    uses allocate;
pub fn new_stream(coding: Coding) -> stream;
/// `source` holds exactly one picture with its headers.
pub fn read_headers(stream: &mut stream, source: &[]u8) -> picture else Broken
    costs 4000 + 64 * source.len;
/// One picture: its brightness, and at half the size its two colors.
@outside pub fn decode[F: texture.PixelFormat, G: texture.PixelFormat](
    decoder: &mut decoder,
    picture: picture,
    source: &[]u8,
    bright: &mut texture.image[F, 2],
    color: &mut texture.image[G, 2],
    state: &mut Decoded
) on batch
    requires F == .r8 && G == .rg8 || F == .r16 && G == .rg16;
@outside pub fn encode[F: texture.PixelFormat, G: texture.PixelFormat](
    encoder: &mut encoder,
    bright: &texture.image[F, 2],
    color: &texture.image[G, 2],
    whole_picture: bool,
    target: &mut []u8,
    made: &mut Encoded
) on batch
    requires F == .r8 && G == .rg8 || F == .r16 && G == .rg16;
/// How far each square has moved, rows and columns in quarters of a texel.
@outside pub fn motion[F: texture.PixelFormat](
    before: &texture.image[F, 2],
    after: &texture.image[F, 2],
    moved: &mut view[[2]i16, 2]
) on batch;
// gabbro/packing.gab
pub union Packing { deflate; lz4; snappy; }  // Raw deflate, a block of lz4, raw snappy: no frame, no checksum
pub layout Unpacked { bytes: u32 at 0; whole: u32 at 4; }
/// Block i lies in source before ends[i] and behind the block before, and its bytes go to target from i * block on.
pub fn unpack(source: &[]u8, ends: &[]u32, packing: Packing, block: usize, target: &mut []u8, made: &mut []Unpacked)
    on batch
    requires block > 0 && made.len == ends.len && ends.len <= target.len / block;
```

## 20. Graphics

A *pass* turns triangles into pixels of an image with the units that a graphics processor has for it. Everything else is
a kernel: geometry that is made or culled goes into a slice first, and what follows a picture reads the image.

```gabbro
// graphics/picture.gab, excerpt
fn corner(vertices: &[]Vertex) -> Corner on vertices(vertices.len) {
    let v = &vertices[lane.index];
    return Corner(place: graphics.position(v.place as vec[f32, 4]), uv: v.uv as vec[f32, 2], layer: v.layer);
}

fn shade(c: Corner, picture: &texture.image[.rgba8, 2], linear: texture.Sampler) -> optional[vec[f32, 4]] on fragments {
    if c.layer == 0 { return .none; }
    return .some(texture.sample(picture, &linear, c.uv, c.uv.across(), c.uv.down()));
}

declare solid: pipeline(vertex: corner, fragment: shade, cull: .back, depth: .less, blend: .replace);
```

The whole program is [graphics/picture.gab](../examples/language/graphics/picture.gab).

**Stages.** A stage reads its parameters, gives a result and does nothing else: no write, no barrier, no subgroup
[`kernel-form`]. The one `on vertices(n)` runs for each vertex of each instance, `lane.index`, which is below `n`, and
`.instance`; the one `on fragments` for each pixel that a triangle covers. Its first parameter is the record of the
vertex stage: one `clip_position`, and fields that are `smooth` or `flat`, written and read as a `T`. Its result is the
color, or an optional one, where `.none` leaves the pixel as it is. A result with named parts writes several images. A
stage without a result writes depth alone, as for shadows; its pipeline has no `blend`, its draw no `color:`.

**Drawing.** `p.draw(count:, instances:, ...)` stands in a batch. It takes the parameters of both stages by name, an
image for the result, `color:` or the names of its parts, and `depth:` exactly if the pipeline tests it; all have the
same extents [`requires-unproven`].

Every three vertices are a triangle, so `count % 3 == 0`, and `count` is at most the `n` of the stage;
`draw_indexed(indices:, instances:, ...)` takes them from an `&[][3]u32`, and a vertex whose index is not below `n`
drops its triangle. `p.indirect(counts: &c, ...)` takes both numbers from memory of the device, `c: [2]atomic[u32]`, for
example after a kernel that culls; more than `n` counts as `n`. What the stages give and take, the formats and the state
fit together where the pipeline is declared [`kernel-mismatch`]. An image is read or drawn to, not both in one call
[`borrow-conflict`], so no change of layout is written.

**Stencil.** A pipeline with `stencil: graphics.Stencil(pass: .equal, then: .replace)` also takes `stencil: &mut
texture.image[.r8_uint, 2]` and a `reference: u8` with each draw. A fragment is dropped where the reference and the
stored number fail the comparison `pass`, the reference on the left; where it and the depth pass, `then` changes the
number.

**Several samples.** With `samples: 4` a pixel has four places, at `(-2, -6)`, `(6, -2)`, `(-6, 2)` and `(2, 6)`
sixteenths from its center, `y` downwards, and coverage, depth and stencil are decided for each. The fragment stage runs
once for a pixel, with the values at its center, also where that lies outside the triangle, and its color goes to the
places that remain. Color and depth are then `texture.samples[F]`, which are only drawn to; `texture.resolve(&s, target:
&mut picture)` gives each pixel the mean of its four.

**Meaning.** The part of a triangle with `0 <= z <= w` is kept, and `x / w`, `y / w` from -1 to 1 span the image, `y`
upwards. A pixel is covered when its center lies inside; a center on an edge that two triangles share belongs to one of
them. The front is counter-clockwise. A `smooth` value is interpolated with perspective, and `v.across()`, `v.down()`
tell how much it changes between two pixels side by side, one above the other, in the square of four around this one; a
`flat` one comes from the first vertex.

The fragment is dropped if its depth fails the comparison with the image, else it replaces that depth, unless the
pipeline says `keep_depth: true`, as for glass in front of what is drawn before. Results reach a pixel in the order of
the draws, instances and triangles. `.replace` stores the color `c`, `.add` stores `c + d` over the old `d`, `.alpha` `c
* a + d * (1 - a)` and `.premultiplied` `c + d * (1 - a)` with `a` the last channel of `c`; whole numbers are only
replaced. Positions are exact to 1/16 of a pixel, and interpolation, depth and blending as `inputs: 8` says (section
6.3): within that bound also under `deterministic`; the `@outside` answers of a video unit are not.

```gabbro
// gabbro/graphics.gab
@error(inputs: 8) pub fn smooth.across(self: &Self) -> T;
@error(inputs: 8) pub fn smooth.down(self: &Self) -> T;
@field pub fn lane_id.instance(self: &lane_id) -> u32;  // For `on vertices`, where lane.index is the vertex
pub fn position(v: vec[f32, 4]) -> clip_position;  // x, y, z and w of a corner
pub union Facing { none; front; back; }
pub union DepthTest { always; less; less_or_equal; equal; greater_or_equal; greater; }
pub union Blending { replace; add; alpha; premultiplied; }
pub union Change { keep; zero; replace; add_one; subtract_one; invert; }  // `replace` stores the reference; no wrap
pub record Stencil { pub pass: DepthTest; pub then: Change; }
```

## 21. Platforms and portability

### 21.1 Platform descriptions

Everything that depends on an architecture or a board stands in one place, a *platform description*. The program states
in an interface which roles it needs; the description fills them; `declare board: platform[Board];` binds the name
through which the program uses them. The build chooses the description.

```gabbro
// program/board.gab
pub interface Board {
    const uart_clock: u32;
    declare console: device[Uart];
    declare console_line: interrupt;
    layout Uart {
        data: register[u8, .write];
        status: register[u8, .read] { can_send: bool; }
    }
}

declare board: platform[Board];
```

```gabbro
// platform/arm_board.gab
use program.board.Board;

declare arm_board: platform(
    architecture: .aarch64,
    page_sizes: [4096],
    translation_levels: 4,
    processors: 4,
    boot: .direct,
    interrupt_controller: .distributor(shared: 0x0800_0000, processor: 0x0801_0000),
    timer: .per_processor(line: 30),
    memory: [area(start: 0x4000_0000, size: 0x0800_0000)],
    has: [.unaligned_access, .address_tags, .device_reads_quiet]
);

implement Board for arm_board {
    const uart_clock: u32 = 24_000_000;
    declare console: device[Uart](window: 0x0900_0000, transfers: .none);
    declare console_line: interrupt(number: 33, trigger: .level);
    layout Uart {
        data: register[u8, .write] at 0x00;
        status: register[u32, .read] at 0x18 { can_send: inverted[bool] at 5; }
    }
}
```

A role layout names fields without places. The description gives the places, may use a wider register than the role asks
for (the rest is written as zero and read as nothing), and may state that a bit has the opposite sense (`inverted`).
Devices that differ in how they are driven, or that need steps before the first use, are a *driver role*: `declare
console: driver[Console];`, filled with a record that implements the interface, `declare console:
driver[Console](Pl011(uart: uart0, divisor: 833));`.

Calls to it are direct, and its `prepare` runs before the first entry;
[kernel/main.gab](../examples/language/kernel/main.gab) uses one. The operations of the language over a driver
(`memory`, `pages`, `interrupts`, `timer`, the scheduler) stand under any lock and do not name what it uses; so such a
driver takes only spinning locks of level `.interrupt`, and none of them while it holds one [`lock-order`].

Every role is filled exactly once with a value of its type [`role-unfilled`]. An interface has roles or functions, never
both [`interface-mixed`]: `interface Drive[P: party]` has functions over any party. *Addresses, port and line numbers*
stand only in a description [`platform-fact-outside`]; a `layout` with registers may stand in any module, because it
belongs to the standard of the device. There is no `when` on `target.architecture`: a program asks for an ability.

Every description has `architecture`, `boot` and `has`; a hosted one also `system`, `memory`, `calls`, `library` and
`ignored_signals`; any other also `page_sizes`, `translation_levels`, `processors`, `memory`, `interrupt_controller` and
`timer`. A missing one is refused [`role-unfilled`].

| Argument of `platform` | Values |
|---|---|
| `architecture` | a name of the compiler's table of instruction sets, today `.x86_64`, `.aarch64`, `.riscv64`; each runs in little byte order (section 6.6) |
| `page_sizes`, `translation_levels` | sizes in bytes, smallest first; depth |
| `processors`, `processor_ids` | largest number; the hardware's number of each, `[0, 1, ...]` if absent |
| `buses` | `.from_firmware`, or a list of `bus(configuration:)`, where devices are found at run time (section 17.1) |
| `boot`, `memory` | how control arrives (section 16.1); list of `area(start:, size:)`, `.from_firmware`, or `.from_system(take:, arguments:, give:)` (section 12.5) |
| `interrupt_controller` | one of the kinds below, with its addresses |
| `timer` | `.per_processor(line:)`, `.registers(address:, line:)`, `.firmware(line:)`, `.driver(value, line:)` for a record that implements `timer.Driver`; `line: .own` for a timer that reaches the processor past the interrupt controller |
| `start_processors` | `.firmware`, `.interrupt`, `.release_address([a, b, ...])` with one place for each processor, `.none`: how `cpu.start` reaches a processor |
| `like` | another description, whose arguments hold where this one has none |
| `system`, `calls` | the folder with the modules of a hosting system; the calls of the system or firmware, `[call(name:, number:, arguments:), ...]`, where needed with `extension:`, `table:` and `slot:`, `waits:`, `gives:` (sections 12.5, 16.10) |
| `clock` | in a hosted system `.call`, the entry `clock` of the platform, which holds where nothing is said; or `.counter(scale:)`, a counter that a program reads without a call, `scale: .own` where the processor tells its frequency, else the nanoseconds of `1 << 32` steps. It needs `.monotonic_clock` (section 15) |
| `variable_time` | instructions whose duration follows their operands, beside division (section 13.1) |
| `library` | `library_calls(start_thread:, end_thread:, sleep:, wake:, clock:, date:, random:, end_program:, start_program:, clear_program:, processors:, quota:)`, each but the last the name of an entry of `calls`, `start_program` a list of them (section 12.5) |
| `values`, `ignored_signals`, `stop_signals` | constants of the system that differ between architectures; the signals that a stranger can cause; those that ask the program to end (section 12.5) |
| `firmware_calls` | `.monitor` or `.hypervisor`, the level that answers calls by number (section 16.10); absent where the architecture has one way |
| `has` | abilities and promises of section 24 |
| `disturbance`, `reserved`, `idle_states` | sections 16.9, 16.10, 16.4; `reserved` lists areas of `memory` that firmware keeps |

| Kind of interrupt controller | Hardware |
|---|---|
| `.local_and_shared(local:, shared:)` | one part per processor in its registers or memory, one shared part, messages |
| `.distributor(shared:, processor:)` | a shared part and a part per processor, both in memory |
| `.distributor_registers(shared:, local:, translator:)` | a shared part, a part per processor reached by its registers, optionally messages |
| `.platform_level(address:, contexts:)` | one controller with claim and complete; `contexts` has the number of the part of each processor, in the order of `processor_ids` |
| `.message_files(machine:, supervisor:, wired:)` | messages into files of each processor, optionally a part for wires |
| `.driver(value)` | any other controller: a record that implements `interrupts.Controller` |

The set of architectures grows by a row in the compiler's table with its lowering. That firmware keeps to the areas in
`reserved` is a part of the row `noUndeclaredAccess`; with `memory: .from_firmware` the list is its own.

### 21.2 What may differ between two targets

An accepted program behaves the same on every target whose description fills the same roles, up to the answers of the
outside, the durations, the refusals of allocations and starts, and which body a `when target.has` selects.
`pages.size()`, `cpu.count()`, `cpu.execution_size()` and the length of `vec[T, .native]` are constants of the run.

### 21.3 What is checked how often

The program is checked once, against the interface: both bodies of every `when`, each fact of the platform for every
value in the range of its type, a kernel for every subgroup size it admits. For each target remains that the description
fills every role, that its layouts are wide enough and do not overlap, that abilities, rights, memory kinds and image
formats exist, that kernels fit each family, and that stacks, deadlines and budgets hold in the generated code.

**After a change** only this is checked again. A result is kept under the hash of the function, the headers that it
names and its limits of steps, so a second machine takes it from the first.

| Changed | Checked again |
|---|---|
| a body | this function; nobody who calls it. If a clause of a private function was found in the body (section 22.8) and comes out different, the callers in the module that rely on it, up to the first written header |
| the header of a private function | it and its callers, all in this module |
| the header of a `pub` function | it and its callers in every module that names it; for one item more in `uses`, a caller only until a header is reached whose named set holds it already (section 7.1) |
| one clause of a header | a `requires`: the callers and the body; an `ensures`: the body, and the callers that used it |
| a field or an `invariant` of a record | the functions that name the record; a private field, only those of its module |
| the body of a generic function | this body, once; each instance is compiled again |
| the program file | the joins below; a library keeps its own limits of steps |
| the description of a target | nothing of the program but the facts named above |

**What is joined.** No rule reads a body again to judge the program. Each function leaves a short summary, and the
program adds these up, with work that grows with the number of functions and calls:

| Rule | A function leaves | The program |
|---|---|---|
| order of locks (11.2) | which locks it takes while it holds which | one order of all `after`, without a circle |
| races on a static, handlers (11.1) | its `uses`, which stands in the header | pairs the entries that meet there |
| stack | the bytes of its own code, and whom it calls | takes the deepest way of each entry |
| time under a lock, deadlines, budgets | `costs`, else the steps of its code | adds them up |
| calls through a function value or `dyn` (7.5) | which functions became such a value | looks for a circle without a measure |
| waits for the end of an entry (11.2) | whom it joins, and what it holds then | looks for a circle |
| abilities, declared entities | `needs`, `uses` | compares them with the description |

Two rules need no join, because of where a declaration may stand: an `implement` stands beside the type or the
interface, so no two modules can disagree, and a declaration that differs between the branches of a `when` is checked
for both where it stands and with each `when` over the same condition that uses it, not for every choice of all flags.

### 21.4 The weakest contract

A program is written for the weakest hardware, and the compiler leaves out what a stronger one gives: an order at every
atomic, `lend` around every use by a device, `invalidate` before a changed translation. Three things have a word because
only the program knows whether they matter: `flushed[f32]`, where small floats do not; the policy `deterministic`, where
the bits of a NaN do; `load_grouped`, where memory already has the order of a matrix unit. Section 26.2 says what each
costs, and where nothing.

### 21.5 The crate file

A crate has one file `crate.gab` above its source root, the folder `src` where `source` names no other. It says what is
built from which texts, in the words of the language, and nothing in it runs: its arguments are constants, it asks no
system and searches no network. It holds one declaration and no other [`declaration-argument`]:

```gabbro
// crate.gab
declare gather: crate(
    programs: &[crate.Program(file: "gather.main", on: &["platform.linux_x86_64", "platform.linux_aarch64"])],
    dependencies: &[
        crate.Dependency(name: "report", from: "https://code.example/report-2.1.tar"),
        crate.Dependency(name: "tallies", from: "crates/tallies")
    ],
    flags: &["trace"]
);
```

```gabbro
// crates/tallies/crate.gab
declare tallies: crate(library: "tallies");
```

```gabbro
// gabbro/crate.gab
/// An image for each description in `on`; `file` is the program file, the module with the entries and the policy.
pub record Program { pub file: &[]u8; pub on: &[]&[]u8; }
/// Code that `code.load` accepts (section 18.3): the functions of the interface `of`, filled by the module `file`.
pub record Module { pub file: &[]u8; pub of: &[]u8; pub on: &[]&[]u8; }
/// The name by which the texts of this crate call it, and where its own crate file stands.
pub record Dependency { pub name: &[]u8; pub from: &[]u8; pub flags: &[]&[]u8 = &[]; }
```

`library: "report"` names the first module of a library, the one that its users see. A library has no program file and
so no policy: it is checked with the `clause_effort` and `function_effort` of its own crate file, which count for all
its modules but the program files, and a program that uses it spends none of its own steps on it. A crate without a
library has them in the policies of its programs alone [`declaration-argument`]. A `flag` is a `bool`,
`target.flag("trace", ...)`, and one that is not in the list is refused [`declaration-argument`]; a number that a
program chooses is a constant of its program file, so every configuration is checked (section 5).

**The commands.** `gabbro build` makes an image of each program for each description in `on`; `--program net.tool` names
one of them, and `--flag trace` gives a flag the value true, `--flag trace=false` the other; all others keep their
default. For a dependency its `flags` say this in the same words. The build report holds both. `gabbro check` decides
every module below the source root, also those that no program reaches, and of a dependency what is reached. `from` is a
folder, seen from the crate file that names it, or an address. A folder below the source root with a `crate.gab` of its
own is another crate and no part of this one; `source` never leaves the folder of the crate file.

**The lock file.** `gabbro fetch` is the one command that uses the network. It brings the texts of all dependencies that
have an address, those of dependencies too, and writes `crate.lock`, one line for each: the SHA-256 of its files with
their names, the way of names to it, `report.tallies`, the place, and what it asks of the outside: calls of the system,
devices and rows of the catalogue. Every other command refuses such a text where its hash does not stand there
[`declaration-argument`]. A crate in a folder is text of the same author and needs no line. So the same crates, lock
file, texts and compiler give the same bytes, wherever and whenever. The hash stands in this file alone, so no two
places can disagree about it. Where a new version asks for more, `fetch` prints the difference and writes it only with
the word `accept`.

### 21.6 Libraries

**Names.** A dependency is called by the name that this crate file gives it, and a text never names a version. Two
versions are two dependencies with two names, `store` and `old_store`. A type belongs to the module that declares it,
not to its name: that of one library is refused for that of the other [`type-mismatch`]. A library is the same one where
its crate file, or its hash, and its flags are the same: reached on two ways it is one, with one set of statics, and
with other flags it is another, with statics and types of its own. A library sees the names of its own files and its own
dependencies, never those of its user, and brings no name into their texts but by their `use`.

```gabbro
// tallies.gab
/// How often each of `N` things was seen, counted by any number of contexts.
pub record Tallies[N: usize] { counts: [N]atomic[u64]; }

pub fn Tallies.new() -> Self { return Tallies(counts: [atomic.new(0); N]); }

pub fn Tallies.add(self: &Self, thing: usize)
    requires thing < N
    uses write self.counts
    costs 200
{
    self.counts[thing].add(1, .relaxed);
}

pub fn Tallies.of(self: &Self, thing: usize) -> u64
    requires thing < N
    uses read self.counts
    costs 200
{
    return self.counts[thing].load(.relaxed);
}
```

```gabbro
// report.gab
use tallies, std.text;

/// The line for one thing in `target`; fails where it has no room.
pub fn line[N: usize](
    target: &mut []u8,
    name: &[]u8,
    counted: &tallies.Tallies[N],
    thing: usize
) -> &[]u8 from target else Outside
    requires thing < N
    uses of tallies
{
    return text.write(target, "{name}: {counted.of(thing)}\n")?;
}
```

```gabbro
// gather/main.gab, the program file for both targets
use report, std.files, std.text, tallies.Tallies;

declare app: domain(memory: 8 * MiB);

static visits: Tallies[4] = Tallies.new();

/// Counts how often a word of the text has one, two, three or more bytes.
fn main(handoff: host.Handoff) -> u8 on start {
    let given = handoff.argument(1) else "";
    for word in text.words(given) { visits.add(word.len.min(4) -| 1); }
    let mut room: [80]u8 = [0; 80];
    let line = report.line(&mut room, "long words", &visits, 3) else return 1;
    files.print("{line}") else return 1;
    return 0;
}
```

**Checked once.** A library is checked against its own interface, the `pub` declarations that its first module shows,
and its user against this interface alone. What the user gets to know is all that they can rely on, and what the library
does beyond it is an error of the library:

| Crosses the border | How | What the checker does with it for a program |
|---|---|---|
| contracts, invariants, failures, rights | in the header of the function and the type | decides the call as one within a module |
| what is touched | `uses`; private statics as `of report` | races, handlers, sources of values |
| lock order | the locks behind `uses` with their `after` | one order over all libraries [`lock-order`] |
| time and memory | `costs`; without it no bound is known | budgets, `hold_steps`, deadlines |
| stack | the number of the compiled function, not written | the deepest path of each entry [`stack-too-small`] |
| statics | their size, their start values | the image holds them once for each library |
| abilities, promises, open channels | `needs`, also where it was inferred | the description has them, or the build is refused [`capability-missing`] |

A body changes without a new check of its users; a changed interface has them checked again. A generic function is
checked once for all arguments, and its text is part of the library, so each program has the code for its own.

**One image.** The core texts of the program and its libraries are put together into one, in which each name carries the
hash of its library, and the image is compiled from that. No linker chooses a definition by a symbol, so nothing has to
be believed of one. The statement about the program is made of this one text, as if it had been written in one tree; the
interface saves work and is no premise. That what was decided against interfaces holds in the whole text is extension
X34.

**What a library may do to its user** is what its interface says. It has no entry that starts by itself, no policy, and
no device, which only a description gives. If a new version sends where the old one did not, a `pub` function lacks it
in its `uses` [`contract-missing`] or shows it, and then the header of the caller lacks it, up to the first function
that allows it. A function without `uses` can do nothing but compute.

**Foreign object files** have no place in an image (section 12.6). In their stead stand another program with its own
address space, started by `std.programs` and asked over a pipe or pages in common; the calls of the system; and a
function with a body in Gabbro that becomes one instruction where a row says so (section 24.1). A library that exists
only as an object file is thus a service, and each request costs two changes of the running program.

# Part III: The definition

## 22. Grammar, typing, clauses

### 22.1 Lexis

A source file is ASCII text; in a comment and a `STRING` other characters may stand, as UTF-8, except those that are
invisible or change the direction of writing. Tokens are formed by longest match. White space and comments separate
tokens and have no other meaning; a comment runs from `//` to the end of the line. A comment that starts with `///`
documents the declaration after it. Comments are not part of the syntax tree; the formatter keeps them.

| Token | Form | Examples |
|---|---|---|
| `IDENT` | a letter, then letters, digits and `_`; no reserved word | `head`, `Queue`, `u32` |
| `INT` | decimal digits, the first not 0 where there are more, `0x` and hexadecimal or `0b` and binary ones; `_` between digits | `1_000`, `0xFF`, `0b1010` |
| `FLOAT` | digits, `.`, digits; then or not `e`, a sign or none, digits | `1.0`, `2.5e-3`, `1.0e5` |
| `STRING` | characters between `"`, on one line; escapes `\n \t \r \0 \\ \" \' \xHH`; its type is `&[]u8`; `{e}` is a hole and `{{`, `}}` are braces (section 14.2) | `"ok\n"`, `"{name}: {count}\n"` |
| `CHAR` | one ASCII character other than `'` and `\`, or one escape, between `'`; its type is `u8` | `'a'` |

A number has no suffix; its type comes from where it is used, so it has no method either: `x.max(5)`, and `5.max(x)` is
refused [`name-unknown`]. A `-` before one is an operator. In `0 ..< n` the zero is an `INT`.

Of the 56 reserved words (section 3.1) the five that only join two parts, `at`, `to`, `from`, `after` and `on`, are
names as well, `span.from`: they stand only where a part is complete and no name could follow. There are no other words
with grammatical meaning. The names of standard types and operations (`u32`, `atomic`, `locked`, `.acquire`) are
ordinary names of the language, which a program may declare anew for itself (section 5).

Punctuation: `{ } ( ) [ ] ; , : . :: @ _ -> =>`; operators are listed in section 22.3. Notation: `"x"` is a token,
`UPPER` a token class of section 22.1, `[ a ]` optional, `{ a }` repeated, `|` a choice.

### 22.2 Declarations

```ebnf
file            = { item } ;
item            = when_item | needs_item | implement_item | declaration ;
when_item       = "when" expr "{" { item } "}" [ "else" ( when_item | "{" { item } "}" ) ] ;
needs_item      = "needs" expr { "," expr } ";" ;
implement_item  = "implement" [ generic_params ] name_type "for" type "{" { implement_part } "}" ;
implement_part  = { attribute } ( fn_item | const_item | declare_item | layout_item ) ;
declaration     = { attribute } [ visible ]
                  ( use_item | const_item | static_item | type_item | record_item | union_item | layout_item
                  | interface_item | fn_item | declare_item | protocol_item ) ;
attribute       = "@" IDENT [ "(" [ arguments ] ")" ] ;

visible         = "pub" [ "(" "folder" ")" ] ;
use_item        = "use" used { "," used } ";" ;
used            = path [ "as" IDENT ] ;
const_item      = "const" IDENT ":" type [ "=" expr ] ";" ;
static_item     = "static" IDENT ":" type [ "after" path { "," path } ] "=" expr ";" ;
type_item       = "type" IDENT [ generic_params ] "=" ( type | fn_type | "uses" use { "," use } ) ";" ;
fn_type         = "fn" signature ;
record_item     = "record" IDENT [ generic_params ] ( ";" | "{" member { member } "}" ) ;
member          = "invariant" clause ";" | { attribute } [ visible ] IDENT ":" type [ "=" expr ]
                  [ "after" path { "," path } ] ";" ;
union_item      = "union" IDENT [ generic_params ] [ ":" type ] "{" { case } "}" ;
case            = IDENT [ "(" ( type | field { "," field } ) ")" | "=" expr ] ";" ;
layout_item     = "layout" IDENT [ generic_params ] "{" { place } "}" ;
place           = "invariant" clause ";"
                | { attribute } IDENT ":" type "at" expr ( ";" | "{" { place } "}" ) ;
interface_item  = "interface" IDENT [ generic_params ] [ ":" name_type { "+" name_type } ] "{" { interface_part } "}" ;
interface_part  = { attribute } "fn" IDENT [ generic_params ] signature ( block | ";" ) | "const" IDENT ":" type ";"
                | "declare" IDENT ":" name_type [ "(" [ arguments ] ")" ] ";" | "layout" IDENT "{" { role } "}" ;
role            = IDENT ":" type ( ";" | "{" { role } "}" ) ;
declare_item    = "declare" IDENT ":" name_type [ "(" [ arguments ] ")" ] [ "to" expr ] ";" ;
protocol_item   = "protocol" IDENT "{" { protocol_state } "}" ;
protocol_state  = IDENT ":" [ move { "|" move } ] ";" ;
move            = IDENT type "->" IDENT ;

fn_item         = "fn" IDENT [ "." IDENT ] [ generic_params ] signature ( block | ";" ) ;
generic_params  = "[" generic_param { "," generic_param } "]" ;
generic_param   = IDENT ":" ( "type" | name_type { "+" name_type } [ "in" range ] ) [ "=" generic_arg ] ;
signature       = "(" [ params ] ")" [ "->" result ] [ "else" type ] clauses ;
params          = param { "," param } ;  param = [ "mut" ] IDENT ":" type { "from" path } ;
result          = ( type | "(" field { "," field } ")" ) [ "from" path { "," path } ] ;  field = IDENT ":" type ;
clauses         = [ "on" expr ] { "requires" clause } { "ensures" [ "else" ] clause } [ "uses" use { "," use } ]
                  [ "costs" arguments ] [ "decreases" clause ] [ "needs" expr { "," expr } ] ;
clause          = [ "@" IDENT "(" arguments ")" ] expr ;
use             = IDENT [ use_place ] ;  use_place = IDENT { "." IDENT | "[" expr "]" } ;
```

### 22.3 Types and expressions

```ebnf
type            = name_type [ "in" range ] | "&" [ "mut" [ "?" ] | "out" ] type | "[" [ expr ] "]" type
                | "dyn" name_type ;
name_type       = path [ "[" generic_args "]" ] ;  path = IDENT { "." IDENT } ;
range           = quantity range_op quantity ;  range_op = "..<" | "..=" ;
generic_args    = generic_arg { "," generic_arg } ;
generic_arg     = type | literal | "." IDENT | "(" expr ")" ;
function_literal = ( "||" | "|" IDENT { "," IDENT } "|" ) ( block | expr ) ;

expr            = ( "forall" | "exists" ) IDENT { "," IDENT } "in" source ":" expr | disjunction [ "==>" expr ] ;
disjunction     = conjunction { "||" conjunction } ;
conjunction     = comparison { "&&" comparison } ;
comparison      = quantity [ ( "==" | "!=" | "<" | "<=" | ">" | ">=" ) quantity ] ;
quantity        = converted ( bits | { times converted } { plus converted { times converted } } ) ;
bits            = "&" converted { "&" converted } | "|" converted { "|" converted } | "^" converted { "^" converted }
                | ( "<<" | "<<%" | ">>" ) converted ;
times           = "*" | "/" | "%" | "*%" | "*|" | "*?" ;
plus            = "+" | "-" | "+%" | "-%" | "+|" | "-|" | "+?" | "-?" ;
converted       = unary { "as" value_type } ;
value_type      = name_type | "[" [ expr ] "]" value_type ;
unary           = ( "-" | "!" | "~" | "*" | "&" [ "mut" [ "?" ] | "out" ] ) unary
                | "lend" unary "to" unary "for" [ "." ] IDENT [ "?" ] | postfix ;
postfix         = primary { "." IDENT | "(" [ arguments ] ")" | "[" index { "," index } "]"
                  | "::" "[" generic_args "]" | "?" } ;
primary         = IDENT | literal | "." IDENT | "uninit" | "(" expr [ "else" expr ] ")" | "[" [ elements ] "]"
                | "sum_of" "(" IDENT "in" source ":" expr ")" ;
elements        = expr ( ";" expr | { "," expr } ) ;  source = quantity [ range_op quantity ] ;
index           = quantity [ range_op quantity | ".." ] ;
arguments       = argument { "," argument } ;  argument = [ IDENT ":" ] ( expr [ "else" expr ] | function_literal ) ;
literal         = INT | FLOAT | STRING | CHAR | "true" | "false" ;
```

| Level | Operators | Grouping |
|---|---|---|
| 1 (weakest) | `forall`, `exists` | the body extends as far as possible |
| 2 | `==>` | to the right |
| 3, 4 | `\|\|`, then `&&` | to the left |
| 5 | `== != < <= > >=` | none: `a < b < c` is no expression |
| 6, 7 | `+ - +% -% +\| -\| +? -?`, then `* / % *% *\| *?` | to the left |
| 6 and 7 together, or one of `&`, `\|`, `^`, or one shift | bit operators | a bit operator is mixed with no other operator below level 5 without parentheses |
| 8 | `as` | to the left |
| 9 | prefix `- ! ~ * & &mut &mut? &out`, `lend x to y for r` with `r` one word and maybe a `?` | to the right |
| 10 (strongest) | `. ( ) [ ] ::[ ] ?` | to the left |

So `a && b ==> c` is `(a && b) ==> c`, `x & m == 0` is `(x & m) == 0`, `*p as u32` is `(*p) as u32`, `a + b << 2` is an
error, and the `?` of `lend x to y for .read?` belongs to the whole `lend`, since a right is a word. A `forall` or
`exists` behind an operator stands in parentheses, `a && (forall i in 0 ..< n: p)`.

### 22.4 Statements

```ebnf
block           = "{" { statement } "}" ;
statement       = let_stmt | if_stmt | match_stmt | with_stmt | when_stmt | loop_stmt | block
                | "defer" [ "else" ] ( block | expr ";" ) | "assert" ( clause | "let" IDENT "=" clause ) ";"
                | "check" clause "else" other | leave | attribute block [ "else" [ IDENT ] block ]
                | expr ( assign_op tail | end ) ;
let_stmt        = "let" ( binding [ ":" type ] ( ";" | "=" tail ) | one_case "=" expr ( ";" | "else" other ) ) ;
binding         = [ "mut" ] IDENT | "_" | "(" named { "," named } ")" ;  named = [ IDENT ":" ] binding ;
tail            = expr end | choice ;
choice          = value_if | "match" expr { "," expr } "{" { row { "|" row } "=>" ( tail | leave ) } "}" ;
value_if        = "if" condition "{" value "}" "else" ( value_if | "{" value "}" ) ;
value           = expr | leave ;
end             = ";" | "else" ( IDENT ( block | "=>" ( choice | leave | expr ";" ) ) | other | expr ";" ) ;
other           = block | leave ;
assign_op       = "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "&=" | "|=" | "^=" | "<<=" | ">>=" | "+%=" | "-%="
                | "*%=" | "<<%=" | "+|=" | "-|=" | "*|=" ;
leave           = return_stmt | "fail" expr ";" | ( "break" | "continue" ) [ IDENT ] ";" ;
return_stmt     = "return" ( ";" | IDENT ( ":" expr | "," given ) { "," given } ";" | tail ) ;
given           = IDENT [ ":" expr ] ;
if_stmt         = "if" condition block [ "else" ( if_stmt | block ) ] ;
condition       = "let" one_case "=" quantity { "&&" comparison } | expr ;
when_stmt       = "when" expr block [ "else" ( when_stmt | block ) ] ;
match_stmt      = "match" expr { "," expr } "{" { row { "|" row } "=>" act } "}" ;
act             = block | leave | expr ( assign_op tail | end ) ;  row = pattern { "," pattern } ;
one_case        = "." IDENT [ "(" part { "," part } ")" ] ;
pattern         = "_" | one_case | bound [ range_op bound ] ;
part            = [ IDENT ":" ] ( binding | one_case | number [ range_op number ] ) ;
bound           = number | path ;  number = [ "-" ] literal ;
with_stmt       = "with" guard { "," guard } block [ "else" ( IDENT block | other ) ] ;
guard           = [ IDENT "=" ] expr ;
loop_stmt       = [ IDENT ":" ] ( ( "while" expr | "loop" ) [ bounded ] { invariant } [ decreases ] block
                    [ "else" other ]
                  | "for" [ IDENT "," ] ( IDENT | "_" ) "in" source [ "backwards" | "on" expr [ "," expr ] ]
                    { invariant } block ) ;
bounded         = "bounded" expr ;  invariant = "invariant" clause ;  decreases = "decreases" clause ;
```

**One semicolon rule.** A statement or declaration ends with `;` unless its last token is `}`. Lists have no comma after
the last element, so every program has one canonical text. Other text is refused with the tokens that could have
followed [`syntax-error`].

**Four rules beside the grammar**, each refused as `syntax-error`. A function without a body, a constant without a value
and `mut` before a parameter of a function without a body stand only where they are signatures, in an interface and in
the modules of the language: one grammar reads both. Attributes stand in the order of section 3.2, each once, and a row
of a `match` over several values has a pattern for each: a grammar cannot count.

### 22.5 Determinism

The grammar is strong LL(2): for every nonterminal and every pair of next tokens at most one alternative applies, the
five joining words of section 22.1 admitted wherever an `IDENT` stands. So it is unambiguous. Four choices make it so:

- `{` never starts or continues an expression; records are built with a call, `Point(x: 1, y: 2)`.
- After a name in an expression `[` is an index, and generic arguments take `::` first; a type has no index. An argument
  that is calculated stands in parentheses, `f::[(N - 1)]`.
- A function type with clauses stands only behind `type N =`, and `else` inside an expression stands in parentheses, its
  own or those of a call.
- `f::[N]`, `x.y` and `f(x)` are one tree node each, whatever kind of thing the names denote; declarations decide.

**Where one token is not enough.** Nine rules begin with a name of which the second token says what it is: `:` behind it
makes it the name of a part or a label, in `argument`, `named`, `part`, `case`, `return_stmt` and, before a loop,
`statement` and `loop_stmt`; `=` the name of a right, in `guard`; `{` or `=>` the name of a failure, in `end`. All
others are decided by the token at hand, and none by what a name denotes.

**Where one sign means two things** its place tells them apart: before a value it is a prefix, between two values an
operator.

| Sign | Before a value or a type | Behind a value or between two | Elsewhere |
|---|---|---|---|
| `&` | a borrow | the bits of both | |
| `*` | what a borrow leads to | the product | |
| `-` | the opposite number | the difference | |
| `\|` | the parameters of a function, `\|x\| x + 1` | the bits of one or the other | between the rows of one `match` arm, or the moves of a protocol |
| `[` | an array or the type of one | a place, `xs[i]`; behind `::` or the name of a type its arguments | parameters in a declaration |
| `.` | a case of the expected union, `.full` | a field, a method or a name of a module | |
| `?` | | hands a failure on | `&mut?`, a borrow of either kind |
| `:` | | between a name and its value, or its type | a label; a state of a protocol |

They stay because each is what readers of other languages expect at its place, and because the first group has no value
before it and the second always has one: no text can be read both ways.

The syntax tree has no node for parentheses. The printer writes the parentheses that the table requires and no others,
one canonical spacing and no optional token. A line has at most 120 columns. A line that ends inside a list has one part
of the list per line and the closing bracket on a line of its own; the parameters of a function are the first list taken
apart, then the longest; a list of plain values fills its lines instead. The head of a function stands on one line if
that has at most 100 columns and one clause; else each clause has a line of its own and `{` stands alone below them, so
a reader sees name and types first and a change of one clause touches one line. Behind the head of a loop, which says
what ends it, each `invariant` has a line of its own. A clause that is still too long goes on before what binds least,
`==>`, then `||`, then `&&`. A body of one simple statement stands on the line of its head if that has at most 100
columns, the body of a loop never; several statements never share a line, so what leaves a function stands at the start
of one. Parsing its output gives the same tree. Parser and printer instantiate `core/Core/Text/Syntax.lean`, whose
fields `reads`, `unique` and `reads_print` are the obligations.

### 22.6 Typing rules

Every expression has one type, found from the inside out, with the *expected* type handed inwards. A type is expected by
a declared type, a parameter, a field, the place of an assignment, the result of the function after `return`, the other
operand of an operator, and, for a literal, by `as T`, which expects `T`, and by an index, which expects `usize`.

| Expression | Type |
|---|---|
| `INT` | the expected integer or float type, else refused [`type-needed`]; the type holds exactly this value, else [`overflow-possible`] |
| `FLOAT` | the expected float type, else refused [`type-needed`]; rounded to nearest, a finite number [`overflow-possible`] |
| `a ..< b` in a `for` | the type of the bound that has one; `usize` when both are literals |
| `a op b`, arithmetic and bits | the common type of both operands after removing ranges; both are numbers of one type or `vec` of one type; for `& \| ^` also `bool`, or `mask` of one length |
| `a << n`, `a >> n` | the type of `a`; `n` has any unsigned type |
| `a == b`, `a != b` | `bool`; for operands of one `readable` type, or of the same slice type in clauses and for `readable` elements; for labelled ones a labelled `bool` |
| `a < b` and the other orders | `bool`; for single numbers of one type, a parameter `T: number` among them |
| `!a`, `a && b`, `a \|\| b`, `a ==> b`; `-a`, `~a` | `bool`, `==>` only in clauses, and `!a` of a labelled `a` is labelled; the type of `a`, signed or float, in clauses any integer, integer or `mask` |
| `*a` | `T` for `a: &T`, `&mut T`; a copy unless it is assigned to |
| `&a`, `&mut a`, `&out a` | the borrow; `a` is a place, for `&mut` a mutable one [`assign-immutable`]; for `&` also a value: a constant one (section 5) lives as long as the program, `let v = &["a", "b"];`, another one to the end of the statement |
| `a.f` | the type of field `f` of the record, layout or role, or of the part `f` of a result with named parts; through borrows and owners without a mark |
| `a[i]`, `a[i ..< j]`, `a[i, j ..< k]`; `P[s]` | the element; the object that `s: slot[P]` owns in the pool `P`; a part, which stands only behind `&`, `&mut`, `&out` or before a method |
| `f(a, b)` | the result of `f`; `never` for a function that does not return |
| `R(f: a)`, `.case(f: a)` | the record; the union that is expected |
| `[a, b]`, `[v; N]` | an array of the type of the elements |
| `e?`, `(e else v)` | the result without its failure |
| `e as T` | `T`, both numbers; no type that carries a right comes from a number |
| `lend x to y for r` | `lent[T, Y, r]`, for `x: own[T]` in whole pages; can fail (section 10.5) |

**Ranges.** A type that is found and not written has no range: that of a `let` without a type, and that of a type
parameter which an argument has by itself, `memory.allocate(q.head)`. What is known of the value stays known, so it goes
back into a place with the range without a test. Behind a borrow and in an array a range belongs to the memory and
stays.

**Coercions.** A value of type `A` is accepted where `B` is expected in these cases and no other [`type-mismatch`]. All
but the last leave the value as it is and take only from what is known of it or allowed with it:

1. *A range.* `T in r` as `T`, also behind `&`, `&[]` and `&[N]`, which only read; `T` as `T in r` when the checker
   decides that the value lies in `r` [`overflow-possible`].
2. *A narrower right.* `&mut T` as `&T`; the first stays borrowed as long as the second lives. `&lent[T, Y,
   .read_write]` as `&lent[T, Y, .read]`, which a dispatch does also to a loan that is moved; `&cpu.quiet` as
   `&cpu.steady`, and `&mut cpu.paused` as `&mut cpu.quiet` or as either of these (section 16.4); `device_address[Y, r,
   n]` and `device_part` as those of a narrower right, the first also of a shorter length.
3. *An array as a slice.* `&[N]T` as `&[]T`, and the same for `&mut` and `&out`.
4. *A holder as its object.* `&own[T]` as `&T`, `&own[[]T]` as `&[]T`, and the same for `&mut`; `&common[T]` too, `T`
   not `pages`. A loan as what it lets the program do (section 10.5): `&lent[T, Y, r]` as `&T` for `.read`, `.watched`
   and `.execute`; `&mut lent[T, Y, .watched]` as `&mut T`; for `.shared` as `&shared.exposed[T]`, with `&mut` as
   `&mut`.
5. *A value as its interface.* `&x` as `&dyn I`, and `own[T]` as `own[dyn I]`, when `T` implements `I`; an owner as
   section 7.5 says. A function name as a function value whose contract it meets.
6. *A label rises.* `T` as `secret[T, l]` and, for `plain` `T`, `[N]T` as `[N]secret[T, l]`; also `&T`, `&[]T`, `&[N]T`
   as the same borrow of `secret[T, l]`. Not behind `&mut` or for an `atomic`, where a secret could be stored in public
   memory. A channel or question of level `l` takes `secret[T, l]` for its `T`. Rule 1 holds behind the label too,
   `secret[u64]` as `secret[u64 in 0 ..< n]`: that `n` bounds the value is decided for all its values at once.
7. *A field that holds a value in bits of its own.* A type that implements `stored[V]` as `V` and back, `cleared[T]` as
   `T`, `graphics.smooth[T]` and `graphics.flat[T]` as `T` and back, where the field is read or written, never behind a
   borrow.
8. *What never comes.* `never` as every type.
9. *One value as the simplest that holds it.* A number of type `T` as `vec[T, N]` or `matrix.tile[T, R, C]`, that number
   in every lane; a `STRING` without a hole as `&[]P`, its one part, for a union `P` with a case `text(&[]u8)` (section
   14.2).

One may follow another, also inside `shared.exposed`: `&own[[8]u8, pages]` is a `&[]u8` by 4 and 3. No two orders give
different values, so the checker needs none.

**Generic arguments** of a call are found by matching each parameter type with the type of its argument, from left to
right, numbers without a vector type last, so that `fma(2.0, v, w)` and `fma(a, v, w)` work on vectors; then the result
with the expected type, then the bound of a parameter that is known, `T` from `[S: Sequence[T], T: type]`, since a type
implements an interface once. What is still open is written with `::[...]` [`type-needed`]. The written ones stand for
the first parameters in the order of the declaration, and only the rest is found. So inference is one pass.

### 22.7 The admitted clauses

A clause (section 7.2) is an expression of this grammar. It is read over syntax trees, so it needs no rule for grouping.
A clause outside it is refused with the smallest expression that leaves it [`clause-form`].

```ebnf clause
formula     = formula ( "&&" | "||" | "==>" | "&" | "|" | "^" ) formula | "!" formula | truth | property
            | number ( "==" | "!=" | "<" | "<=" | ">" | ">=" ) number
            | word ( "==" | "!=" | "<" | "<=" | ">" | ">=" ) word
            | float ( "==" | "!=" | "<" | "<=" | ">" | ">=" ) float | "same_bits" "(" same ")"
            | value ( "==" | "!=" ) value | elements ( "==" | "!=" ) elements | "distinct" "(" slice ")"
            | range "==" range
            | ( "given" | "given_empty" ) "(" places "," place ")" ;
property    = ( "forall" | "exists" ) INDEX [ "," INDEX ] "in" number "..<" number ":" [ guard "==>" ] body ;
same        = value "," value | range "," range ;                (* `&` before a range changes nothing *)
guard       = guard ( "&&" | "||" ) guard | INDEX ( "<=" | "==" ) INDEX
            | ( INDEX | above ) ( "<" | "<=" | "==" | "!=" | ">=" | ">" ) number ;
above       = "(" INDEX "-" "1" ")" "/" "2" ;
body        = formula ;
range       = slice "[" number "..<" number "]" ;
number      = INT | single | slice ".len" | "-" number | number "as" TYPE | number ( "+" | "-" | "*" ) number
            | number ( "/" | "%" ) number | number ( "<<" | ">>" ) word | "select" "(" formula "," number "," number ")"
            | "sum_of" "(" INDEX "in" number "..<" number ":" number ")" ;
word        = single | INT | "~" word | word ( "&" | "|" | "^" | "<<%" | "+%" | "-%" | "*%" ) word ;
elements    = "elements" "(" slice ")" | "old" "(" elements ")" ;
places      = place | slice "[" number "..<" number "]" | "ring" "(" slice "," word "," word ")" ;
float       = single | FLOAT ;
```

`single`, `truth`, `value`, `slice` and `place` are paths (`a.b[n].c`), constants, `true`, `false`, a case without
parts (`state == .full`), `old` of a path, `unchanged` as what it stands for (7.2), and calls of functions of the
program without `uses`, loops and failure, which are unfolded, a `match` or `if` as a choice between its branches. A
call that is not unfolded, because it is recursive or an operation of a type of section 3.4, is an unknown function of
its arguments of which its `ensures` are known where the arguments meet its `requires`; but `min` and `max` of whole
numbers are the choice between the two, and `wrap` is the rest modulo two to the width. Of a recursive one whose body
has a form that is unfolded, one step is known too, where its `requires` hold: that the call is the value of the body,
in which the calls of the function itself are unknown and bring no further step. The measure makes that a definition,
so no such fact contradicts another. A call whose body is one `return` of a `&mut` part of an argument is unfolded at
its caller too, as is `filled_mut`: what is written through `xs.items_mut()` is what `xs.items()` then reads. `value`
is of any plain or opaque type without floats, whole arrays included; `same_bits` compares values and `range`s of every
type, linear ones too, and is `==` for those without floats. Two `range`s are equal when they are equally long and each
place holds what the same place of the other holds. Four side conditions complete the grammar:

1. In a `body` an index `i` occurs in four ways only: as a whole subscript, `a[i]`, `a[i].f` or `a[i][n]` with a number
   `n` without an index, and where such an element is an index itself, `a[b[i]]`, there too; in a comparison that a
   guard could hold, `a[i].is_some() == (i < n)`, which stands for the two properties with this guard and with its
   opposite; alone on one side of a comparison with an element, `a[i] <= i + n`, where the body holds nothing but
   comparisons without factors; and as the place above in a heap, where the body is `a[(i - 1) / 2] <= a[i]` or the same
   with `>=`. `a[i + 1]`, `a[b[i] + 1]` and `i < j` for two indices are not admitted. "Sorted" is therefore written with
   two indices, `i <= j ==> a[i] <= a[j]`, "all different" with `distinct`, and a shift by `n` places with two ranges,
   `a[0 ..< m] == old(a[n ..< n + m])`.
2. A property may stand in the body of another. Rule 1 holds for each index by itself, in all bodies around the place:
   `forall i in 0 ..< a.len: exists j in 0 ..< b.len: a[i] == b[j]`. A `forall` that is chosen true and an `exists` that
   is chosen false give an instance for each term an index is compared with; the other two choices give a new unknown
   index. An instance may bring such an unknown, or an element that is an index, and that a new instance, so a clause
   that goes back and forth may use up its steps. A range with constant bounds and at most 64 elements is written out,
   without rule 1.
3. In `a * b` where one factor, and in `a / b` and `a % b` where the divisor, is a constant or a number to which the
   facts leave at most 64 values, these are tried one by one. With two unknowns the result is a number of its own, in a
   clause as in the program, where `n *% n` is the same number if that fits. A checker knows of it at least:
   - `a * b == b * a`; `0 * b == 0` and `(a + 1) * b == a * b + b`;
   - for numbers that are not negative and every two products or quotients of the condition, `a <= c && b <= d ==> a * b
     <= c * d` and `a <= c && d <= b ==> a / b <= c / d`, where a number `x` is also the product `x * 1`;
   - with `l <= a <= h` and `m <= b <= k` for the bounds of `a` and `b`: `l * b <= a * b <= h * b` for `b >= 0`, the
     other way round for `b <= 0`, and the same with `a` and `b` exchanged; `a * b` lies between the smallest and the
     largest of `l * m`, `l * k`, `h * m`, `h * k`; `l / k <= a / b <= h / m` for `l >= 0`, `m > 0`;
   - `a < c && b >= 0 ==> a * b + b <= c * b` for every two products with a factor in common, which makes the element
     `[row * columns + column]` of a table a place inside it;
   - for `a >= 0` and `n > 0`: `a == (a / n) * n + a % n`, `0 <= a % n < n`, `a % n <= a` and `a / n <= a`; any other
     sign goes back to this one as the program computes it, toward zero: `-a / n == -(a / n)`, `-a % n == -(a % n)`, `a
     / -n == -(a / n)`, `a % -n == a % n`.
   - every identity of sums and products: both sides are multiplied out and compared, also after known equations were
     added to them, each times a constant or a number that an `assert let` names for this. So limbs times limbs are the
     product of the numbers they mean, and `x == q * p + y` gives the rest of `x * z` modulo `p`.

   The same holds of words under `^`: two words that are built with `^`, `&` and shifts or rotations by constants, and
   calls, are equal when both are the same `^` of the same parts at each bit. The *bounds* of a number are what the
   facts of its place leave for it.
4. The summand of a `sum_of` reads arrays at the index as a `body` does, or is a constant, `select(p, 1, 0)` to count.

**Three kinds of facts.** What a clause can say about whole arrays is of the kind *order*, the properties with two
indices and equal ranges, of the kind *heap*, those with the place above, or of the kind *count*, with `sum_of`,
`elements` and `distinct`. Properties with one index and everything without one belong to each kind. No procedure is
known that always ends when facts of two kinds meet, so a program counts on the facts of one for each goal; nothing is
refused for standing beside the others. A heap has its largest element at 0: with a fact `a[i] <=
a[(i - 1) / 2]` for all `i in 1 ..< n` stands `a[i] <= a[0]` for the same `i`, and with `>=` the same the other way. A
goal of a kind counts on that kind, a goal of none on any one of them. One goal that itself speaks of two
kinds is refused by its form; it is written as two clauses, as `sort.ascending_by_heap` does:

```gabbro
// std/sort.gab, excerpt
pub fn ascending_by_heap[T: integer](xs: &mut []T)
    ensures forall i, j in 0 ..< xs.len: i <= j ==> xs[i] <= xs[j]
    ensures unchanged(elements(xs))
    costs 21_000 + 400_000 * xs.len
{
    let n = xs.len;
    for done in 0 ..< n / 2
        invariant forall i in 2 * (n / 2 - done) + 1 ..< n: xs[i] <= xs[(i - 1) / 2]
    {
        lower(xs, n / 2 - 1 - done, n);
    }
    for done in 1 ..< n
        invariant forall i in 1 ..< n - done + 1: xs[i] <= xs[(i - 1) / 2]
        invariant forall i in 0 ..< n - done + 1: done > 1 ==> xs[i] <= xs[n - done + 1]
        invariant forall i, j in n - done + 1 ..< n: i <= j ==> xs[i] <= xs[j]
    {
        let last = n - done;
        xs.swap(0, last);
        lower(xs, 0, last);
    }
}
```

The first two invariants of the second loop are of the kind heap and of none, the third is an order. The count is the
second `ensures`, which each loop keeps without a word (section 22.8).

**Equal, and the same.** The `==` of a clause is the one of the program: for floats it is false of a NaN and true of the
two zeros, and a `T: copied` has none. Every equality that the checker makes itself says `same_bits` instead: that a
variable has the value just stored, that ways meet with one, that equal arguments give equal results, and all of section
22.8 below. From `same_bits` follows `==` for every type without a float in it, and nothing else follows from a float `a
== b` but that neither is a NaN and that both have one place in the order. The bits of a computed NaN are chosen anew at
each operation (section 6.3). So `a + b` twice is the same twice only where it is a number, a call that computes with
floats likewise, and one that also looks at bits, with `bits_as` or `same_bits`, may give two results for the same
arguments; in a clause the bits of a computed NaN are 0, and under the policy `deterministic` they are so where the
clause reads them.

**What a checker owes.** A verification condition is one goal with the facts known at its place. This document says
which clauses can be written, what they mean, and which facts are known where; how a checker searches is its own
choice, and none of the rules here depends on it. It owes four things: it accepts only what holds; it calls a clause
false only with values that show it; its answer depends on the text and the limit alone, never on the clock, the memory
or the number of threads; and it decides at least what stands below.

There are three answers:

| Answer | When | Then |
|---|---|---|
| it holds | a proof was found | accepted |
| it is false | values break it: computed exactly, every known fact is true with them and the goal is not | refused with them, by the name of its clause (section 7.2) |
| not decided | neither was found within the limit | [`clause-undecided`], and a hint at an `assert` of what is missing and at `check` |

Two kinds of goals may end undecided whatever the limit: one that needs facts of two kinds together, for which an
`assert` of one kind between them says what it needs of the other, and one that needs more of a product or quotient of
two unknowns than rule 3 says, for which an `if` or a `check` in the program supplies the fact. An operation whose
condition is not decided is refused by its own name.

**What every checker decides**, with the effort 1. A condition that, functions unfolded, short ranges written out, has
at most 1000 different expressions and leaves at most 12 comparisons open is decided when it is built of

- comparisons of `x`, `x + n` and `x - y + n` for unknown numbers and constants `n`;
- equality of values, cases and calls with equal arguments;
- words with at most 16 unknown bits in all;
- properties with one index, or with two for an order, over these, none inside another, with at most 8 index terms.

The candidates of section 22.8 built of these belong to it. A checker decides far more, and `std` and the examples show
how much; but a program that counts on more counts on its checker, and another one may refuse it. It never accepts
something false. A checker describes its effort and its own limits with itself ([CLAUSE-SEARCH.md](CLAUSE-SEARCH.md)).

**Numbers without width on a machine with words.** Every `number` has a range that follows from the types of its parts.
The core text of a clause represents it by as many words as that range needs, at most four, so no intermediate result
wraps; a clause whose range needs more than 255 bits is refused [`clause-form`]. The value of a function with the result
`integer` has no such range, and a clause with one has its core form by extension X35. `old(e)` is saved at the entry of
the function, a quantifier is a loop over its range. The compiler erases all of it but the test of a `check`
(section 23).

### 22.8 What is inferred

A checker finds at least what stands here, so a program knows what it need not write. Nothing is inferred across
modules; the `pub` clauses are all that is known there. What a policy leaves out is `hold_steps: 100_000`, `instances:
4096`, `clause_effort: 1`, `function_effort: 10`, `constant_steps: 10_000_000` and `checks` without a limit; an entry or
pool without `stack:` gets what it needs.

**Loops.** For a loop let `V` be the integer variables that a pass changes, with the length of each borrow of a slice
that it sets, and `T` the terms *value of `v` before the loop*, the operands of the comparisons in the loop's condition,
`xs.len` for every array indexed in the loop, and the bounds of the types. The candidates are, in this order:

1. `v <= t`, `t <= v` for `v` in `V`, `t` in `T`; `v < xs.len` for every `xs[v]` in the loop; `v - w == v0 - w0` for two
   of `V` changed by the same constant;
2. `p` for every comparison `p` over unchanged places that holds before the loop; in a `for`, `v0 + a * k <= v` and `v
   <= v0 + b * k` after `k` passes, for each `v` that the body changes by `v += e` and `v -= e`: `a` and `b` are the
   least and the most that one way through the body adds, each `e` taken at the ends of its type, behind an `as` of the
   type before it, and as itself where it is a number of the text or a place that the loop does not change. A `for` in
   the body whose ends the loop does not change adds what its passes add together, from nothing on where a way leaves it
   early. `k` is a whole number without a width, from 0 to the number of passes;
3. for an array written in the loop only at `xs[i]`, `i` the variable of an enclosing `for i in a ..< b`: `forall j in a
   ..< i: q(xs[j])`, `q` the fact known of the value stored; and that `xs[j]` is the old value from `i` on;
4. `x.is_some()`, `x == c` and the case of a union for places that a pass leaves in the case it found;
5. each `ensures` and `ensures else` of the function that speaks of a place that a pass changes and of no `result`,
   `error` or `written`, read as if the function returned here.

So what a function promises to keep, the rest of an array or `elements(xs)`, is written in its header and in no loop.

A `&mut` that a pass sets to another place may reach, at the start of the next one, whatever the loop lends for writing.
So nothing is known there of those places, not even from a candidate or an `invariant`. Behind the loop holds what the
last pass has found out on its way to the end, where every way out has it: if the only `break` stands in the arm `.none`
of `match here`, then `*here` is `none` there, and `*here = .some(fresh);` loses nothing, as in section 10.7.

Known in the loop is the greatest set of these candidates that hold before it and that each pass keeps, whatever the
order in which they are tried; one about which a question is not decided is not in it. If the set does not suffice, the
refusal lists it and names the condition that failed [`clause-needed`].

**Measures**, tried in this order: `b - a` for a condition `a < b`, `b - a + 1` for `a <= b`, `v` for a condition `v >
0` or `v != 0`, `p.left()` for a place `p` whose method the condition calls, if its type has a `left`; for recursion the
first integer parameter that every call makes smaller, then the first length, then `depth_of` of the first parameter
that holds owners.

**Steps.** The bound of a body is computed bottom-up: statements add, `if` and `match` count the most expensive branch,
a call the bound of its callee for these arguments, a loop its passes times the bound of one pass. The passes are the
length of the range, array or slice of a `for`, `it.left()` for a `Sequence` or `Walk`, `n` for `bounded n`, and
otherwise the value of the measure before the loop plus one; or, where the checker decides `2 * m1 <= m0` for the
measure `m0` at the start and `m1` at the end of each pass, or `v0 >= 0 && v1 >= 2 * v0 + 1` for a variable of the
condition that its other side bounds, the bits of the type plus one, as in `find` of section 7.1 and in
[std/sort.gab](../std/sort.gab).

A bound that needs an answer which the checker did not find is not used. So what is inferred is at worst too large, and
what a header or a policy asks for is then refused.

An endless loop or a callee without a bound has none. That is refused only where one is owed: a written `costs`
[`ensures-unproven`], a spinning lock [`hold-too-long`], a `time.limit` or interrupt handler, a `deadline:` of a handler
[`time-unproven`].

**Private functions.** An entry owes its caller nothing that is inferred: `on start`, `on interrupt` and every other
entry, and a function that fills an interface, get no `requires`, and what they need is proved in the body. `uses` is
computed from the body, bottom-up, and `needs` for every function that has one. `requires` is the conjunction of the
conditions of the partial operations of the body that are not proven there and that can be written over the parameters
by substitution along the statements before the first loop, at most eight. `ensures` is `same_bits(result, e)` when the
body is free of loops and has one `return e;`, the range of the result otherwise, and `unchanged(p)` for every place
behind a `&mut` parameter that the body does not write. Here `e` is written by the same substitution over the
parameters as they were given, and over the places behind them in the state in which `e` was computed; if a `defer` or
the body changes one of these afterwards, or a step has no form there, the range is what remains. Members of a cycle of
calls write their clauses: a call that leads back would not owe a condition that is only inferred. So a condition that
such a function needs and does not state is refused where it arises [`index-unproven`, `requires-unproven`, ...].

### 22.9 Expansions

These forms add convenience, not meaning. `lower` replaces each by the text on the right before anything else happens;
its theorem states that both mean the same. Spans of the result point at the original. No row but the first writes a
part of the program twice, and that one never inside itself, so the result grows in proportion to the text; a jump that
the compiler sees through, as from an exit to its `defer` and on, costs nothing. So a form of this table is no extension
of its own; it needs those on which its expansion rests, and its section names them.

| Form | Expansion |
|---|---|
| `x op= e;`, `x op= f() else v;` | `x = x op e;`, `x = x op (f() else v);` with the place of `x` evaluated once |
| `fn f(x: &mut? T) -> &mut? U from x { B }` | `fn f(x: &T) -> &U from x { B }` with `&` for each `&mut?` in `B`; beside it `f_mut`, the same with `&mut`, and with `g_mut` for each `g` called on the way to a place behind `&mut?` |
| `x = if c { a } else { b }`, `x = match e { p => a; }`, the same with `return`, `x += ` | `if c { x = a; } else { x = b; }`, `match e { p => x = a; }`; `let x = ` is `let x: T;` before it, with the type of the first arm if none is written |
| `let x = f()?;` | `let x = f() else e { fail e; }`; with another error type `T.of(e)` if it is `caused_by` this one, else `.case(e)` of the one case that fits, or `Failed()` |
| `x = f() else e => v;`, the same with `let x =`, `return`, `x += ` | the call, whose success does this with its result, and whose handler does it with `v` |
| `let x = f() else v;` | `let x: T;` then the call, whose success assigns the result and whose handler assigns `v` |
| `(f() else v)` inside an expression, `g(f() else v)` | the same with a fresh name before the statement |
| `for i in a ..< b { B }` | `let mut i = a; let end = b; while i < end decreases end - i { B; i += 1; }` with fresh names; `continue` goes to the increment |
| `for i in a ..< b backwards { B }` | `for k in a ..< b { let i = a + (b - 1 - k); B }` with a fresh name `k`; `a ..= b` and the elements of an array the same way |
| `for i in a ..= b { B }` | `let mut i = a; let end = b; if i <= end { loop decreases end - i { B; if i == end { break; } i += 1; } }`, so `b` may be the largest value of its type |
| `forall i in a ..= b: p`, `exists`, `sum_of` | the same over `a ..< b + 1`; a clause has no largest value |
| `for x in &xs { B }`, `forall x in xs: p` | `for i in 0 ..< xs.len { let x = &xs[i]; B }`; the same for `p` |
| `for x in it { B }` | `let s = &mut it; loop { let x = s.next() else break; B }` with `decreases s.left()` and a fresh name `s`; `it` may be a value |
| `while c { B }` | `loop { if c { B } else { break; } }` |
| `loop bounded n { B } else { E }` | a counter of `n` tested before each pass, for a `deadline` `time.passed(n)`; `E` when it is used up |
| `a && b` | `let mut r = a; if r { r = b; }`, then `r`; the right operand is evaluated only if needed |
| `a \|\| b` | `let mut r = a; if !r { r = b; }`, then `r` |
| `let .c(x) = e else { E }` and the rest `R` of the block; `if let .c(x) = e { S } else { E }`; with `&& p` behind `e`; `let .c(x) = e;` | `match e { .c(x) => { R } _ => { E } }`; `match e { .c(x) => { S } _ => { E } }`; `if p { S } else { E }` for that `S`, `E` compiled once; `let .c(x) = e else { assert false; }` |
| `match` on a union | a branch on the tag, and access to the payload in the branch |
| `match e, f { .c(.d(x)), 1 => { A } _ => { E } }`, patterns in patterns and several values | `e` and `f` get names, a tree of tests, each on a tag or number that was not tested on the way, sets `way` to the number of the first arm that fits; `match way` has each body once and binds the parts at its begin |
| `match s { "a" => { A } _ => { E } }` | `if s.same("a") { A } else { E }`, with `s` evaluated once |
| `defer { D }`, `defer else { D }` | each exit of the block sets `way` to its number and goes to the end of the block; there `D` stands once, for `defer else` behind `if` over the numbers of the failing exits on which its values are still there, the last `defer` first; then a `match` on `way` goes on. The value of a `return` is computed before |
| `with g = e { B }`, with `else { E }` | acquire, `B`, and the release as a `defer`; `E` stands once, behind a flag for the failure of the acquisition, for `time.limit` that of the end |
| `R(a: x)` for a record `R` with `b: T = c;` | `R(a: x, b: c)` |
| `x.f(a)` for a method | `T.f(&x, a)`, `T.f(&mut x, a)` or `T.f(x, a)` as `self` says |
| `g(x, \|a\| e)`, `e` with the names `c` around it | a private `record R { c: &C; }` and `fn R.call(self: &R, a: A)` with the body `e`; `g(x, R(c: &c))`, and in this instance of `g` each `f(a)` is `f.call(a)`. For `F: later` the fields are values |
| `lock_when(p, until: t)` | lock; while `p` fails: enter the list, leave the lock as every way out does, sleep on a word of its own, lock; when the time is over: lock, leave the list, leave the lock, fail |
| `for ... on p` | a queue of equal parts, taken by the workers of `p` and the context itself, and a join; for a fold a part of its own for each block, put together in order |
| `for ... on lanes` | the same `for`; for a sum of floats in `lanes(N)` an array of `N` parts, `parts[(i - a) % N] += e;`, and a loop that puts them together at the end of a block |
| a task | a union of its states, one per wait, and a function that advances it |
| `dyn I` | a record of a borrow and a borrow of the function table |
| `"a {e} b"` | `&[.text("a "), p[0], .text(" b")]` with `let p = e.printed();` before it, for `N` parts `p[0]` to `p[N - 1]`; text of length 0 is left out; as an `[N]Part` without the `&`, filled up with `.text("")` |
| `lend x to y for r` | `y.accept(x, r)`, a function of the holder's module over sections 16.2, 17.2 |

## 23. Core image

"Instr" is `core/Core/Trusted/Instr.lean`; "declare" is a line of `core/Core/Trusted/Decl/Text.lean`; "derived" is code
over the core that the compiler brings along.

Clauses become core code that computes a value and ends in `assert`. It writes only registers and cells of its own, so
no other instruction depends on it; the checker reads it, the compiler erases it, and no bound of steps counts it. A
`check` is an ordinary `branch` over the code of its condition; the compiler leaves it out where the condition is
proved.

| Clause form | Core code | Status |
|---|---|---|
| `requires p`, `ensures p`, `ensures else p`, `assert p` | code of `p` and `assert` at each call or entry, each return, each failing return, in its place | core |
| `invariant p`; `decreases e` | the same where the value becomes visible, before each pass, before each `unlock`; `e` kept in a register and compared at the next pass or call | core |
| `uses`, `needs`; `given(P, a)` | nothing at run time: `declare` and the checker; the race leg of machine B over the edges of `a` | core |
| `costs`, `hold_steps` | `declare holdlimit`, `declare budget`; `clock` at both ends | core |
| comparisons, `+ - *`, `/ %` by a constant | `arith` on one to four words, exact: carries by `lt`, `div` and `mod` digit by digit | core |
| words: `&`, `\|`, `+%`, `-%`, `*%` | `arith` | core; `^ ~ << >>` X3 |
| `forall`, `exists`, `sum_of`; `select`; pure functions | a loop over the range that joins the values of the body; `branch`; their code | core |
| a function with the result `integer`, one that calls itself | its value and one step of its body | X35 |
| `old(e)` | a register filled at the entry; for an array a cell of the clause's own, copied at the entry | core |
| `elements`, `distinct` | loops that count equal ones | core |
| one writer (section 7.3) at a call with a `&mut` | for each other reference that could reach the same cell: `assert` that the cells differ or the ranges do not meet; the result of a borrow has the cell and range of its source | X19 |

| Form | Image | Status |
|---|---|---|
| literals, `let`, assignment; `+ - * / %`, `== <`, `&`, `\|` on words | `const`, `arith` on registers | core |
| `+%`, `+\|`, `+?`, narrower integers; `^ ~ << >>`, signed compare and division, wide product | `arith` and a mask or comparison; `arith` with new operations | core; X3 |
| `if`, `while`, `for`, `match`, `break`; direct call | `branch`, `jump`; the placed text of the callee | core |
| call that keeps one copy of the code, function value, `dyn` | call, return, indirect call | X5 |
| `memory.allocate...`, `pages.allocate`, `free` with the heap `std.slabs` | `allocS`, `allocP`, `free` | core |
| `@opaque(.linear)` and `@ends` on a record of a program | its fields, and an owned cell that only the checker sees: made with it, ended by `@ends`, erased by the compiler | the fields core; the cell without bytes X30 |
| `block`, `make`, `take_apart`, a heap of the program | a cell carved out of a page's cell, with its own generation, and given back | X16 |
| `place.replace`, `take`; `protect`, read-only sharing | `load`, `store`; `protect` | core |
| the layout of an object in the core text; a gap of it | a layout number in the allocation line; a field that holds zeros and that no line reads | X1 |
| field and index access | `load`, `store` with `ty` and `width` | core; 16 bytes in one access X4 |
| pool, arena, slot, handle | one cell per object, or `allocS` from the supply; inside given memory X16 | core |
| `atomic` load, store, `swap`, `fence` | `load`, `store`, `swap`, `fence` with an order | core |
| `compare_exchange`, `fetch_...`, `set_bit` | one access that reads and writes | core; of 16 bytes X4, of floats X10 |
| `locked`, `lock()` | `lock`, `unlock` with rank from `after`; `declare holdlimit` | core; preemption and interrupts X6 |
| `try_lock`, `lock_until`, `.readers`, arrays of locks | lock instructions with status, mode and register name | X8 |
| `atomics.chain` | one cell for each processor with the first block of a list | X28 |
| `lock_when`, `wait_while`, `wake`; `published`, `readers.enter` | sleep and wake on a word; a grace period | X7; X9 |
| `on start`, `on worker`, `start`, `wait` | `declare entry`, `declare domain`, `declare terminates`, `declare expected`, `spawn st c d`, `join`, `stop`; a refused start is `st = 0`. A stack is no part of the core: that it suffices, or is not needed, is a statement about the translation | core; a number that the run decides X31 |
| `per_context`; tasks | a cell per context, whose guard is a check only; code over atomics | core; X7 |
| `per_cpu`, `cpu.quiet`, interrupt entries, `execution`, `cpu.switch`, `fiber.switch`, schedulers | interrupt delivery, masks and suspended threads as owned values | X6; `nested:` and `deadline:` X26 |
| `channel.send`, `reveal`; `session` | `send` with label, channel, released; `declare session`, `sends`, `asks` | core |
| `question.ask`, `begin`, `ready`, `wait`, `poll` | `send`, `ask`, `take`, `msgPresent`, `msgPayload`; to a party with a carrier the calls of `Carrier`, whose devices or system are the outside then | core; derived |
| `from_now`, the end of a wait at its deadline | in a public domain `clock`; in one above it, and for every wait that sleeps, a question at label 0 to whoever keeps the time, whose answer is the moment or that it is over. It is asked where nothing that depends on a label decides (`FlowsWithin`), and its answer is one that every observer knows (`inputs`), so no step is labelled | core |
| `outside_call`; with `stack:`; with `size:` | `declare os`, a question, `share` and `revoke` of the pages; `spawn`; `allocP` | core |
| `arguments:` of a call to a system or firmware, `ignored_signals:` | the kind of each argument in `declare os`; the row `noSignals`, selected, for a system that was told to ignore them | X22; until then only numbers and pages |
| `level`, `domain`, `party`, `reveal`, `policy` | `declare level`, `channel`, `budget`, `memlimit`, `share`, `outside`, `release`, `consttime` (for every text with a label), `deterministic` | core |
| `key`, `Sealer`, `session_secret` | cells of kind 1; the counter of a sealer makes the cells of kind 2; a raw key has a purpose number that no context with a name has | core |
| `directions`, `traffic_keys(began:, answered:)`; `A.MOST` | the end that seals as a part of the purpose; the bytes sealed beside the number of messages | X23, for a peer that is a program too |
| `tag`, `verify`, `seal`, `open`, `wrap`, `hash`; `signed_question` | `mac` with the number of the context in `purpose`, `ctEq`, `crypto`, `wrap`, `hash` | core |
| erasure; `random`; `time.now`; single cipher rounds | `erase`; `declare random` and its question; `clock`; code on words | core; the rounds over X3 |
| `durable`, `persist` | `declare durable`, `recover`, `persist` | core for whole cells and equalities or orders of words, X15 beyond |
| `time.limit`, `share` | `clock`, the row `bounded`, `declare budget` | core; the interrupt part X6 |
| `cpu.switch_domain` | `switchDomain`, `declare switch`; `flushTiming` for isolated domains | core |
| `translation.table`: `.leaving`, `take`, `stale.invalidate`, `set_leaf` | an entry as a value; a processor may use the old one until it has confirmed | X24; `lend` and `take_back` are core |
| `set_code_leaf`, a loan for `.execute` | cells with the executable flag; a processor may run the old bytes until it has confirmed | X24, X5 |
| `space`, `iommu`; `interrupts`, `timer`, `power`, `counters`, `debug` | the translation engine of libAB with `grant` and `revoke`; its device programs | derived, entries X6 |
| device registers; a question with `start:` | `load` and `store` of a shared window; one question open at a time | core; whole stores X18 |
| `r.open(v)`, `r.publish(v)` | a counter compared with `times`, `ctEq r v 1`, `fence`, `declare reveal C N`; for each bit of `v`, `N` the bits of all `values` | core |
| `y.reveal(x)` for a device `y` | `reveal` of the cell, then `grant` or `share` | X20 |
| `lend`, `take_back`, `batch` | `grant`, `revoke`, `quarantine`; a batch is one `revoke` per cell, whose invalidation the compiler joins | core; a device on a target without `.device_coherent` X13, until then refused there [`not-in-model`] |
| `loans.room`; `transfers: .none`, `.within` | `load` and `store` of cells that are granted to the holder once and never freed; the row `confined` for the pages named there | core |
| `matrix.rows`, `columns`, `inner` | a constant of the family | core |
| message lines | a word the device writes, delivered as an interrupt | derived, over X6 |
| `on arrival` other than the kernel's | machine modes | X14 |
| `user.run`, `guest.run`, `world.run` | the virtual processor of libAB, `preempt` | derived, privilege X14 |
| `code.load`, `publish`, `code.build` | cells with the executable flag | derived, calls into them X5 |
| exact floats | arithmetic of IEEE 754 | X10 |
| `approx`, `..._approx`, `texture.sample`, `rays` | an outside choice within a bound, tested by the reference | X17 |
| `video` | a device to which the images are lent for writing; what it writes is the outside's choice | derived, as other devices |
| `offsets`, `place`, `appender` | cells per block; `rmw` add for `appender` | derived |
| `vec`, `mask` | operations on several registers | X11, or lane by lane without speed |
| `on grid`, barriers, subgroups, scoped atomics | contexts per lane, group cells, a barrier of a scope | X12 |
| `dispatch`, `ticket` | the command processor of libAB and a question | derived |
| matrix and texture units; graphics stages | device programs of libAB with the exact meaning | derived, over X10 and X12 |
| `protected` | the rows for faults, `declare faults`, checks in code | core; functions and blocks that repeat their work, and a bound for `.authenticated`, X29 |
| labels | `declare consttime`; for `.instruction_time` the row `dataIndependent` or `declare opentiming`, for `.clock_frequency` the row `fixedFrequency` or `declare openfrequency`, of each two one, for the whole machine and run | core; settings for parts of the program, or left in `user.run` and `guest.run`, X21: until then they stay on |

### 23.1 The operations of the language

Every operation that the language adds to its forms, by the names of section 5; `a.b*` stands for all names that begin
so and have no longer entry. The table is closed: what it lacks is no operation of the language, and a program or
library writes it. The third column says why an operation is here: *right*, the checker gives or takes a right by it or
has a rule of its own for it; *machine*, it is the only way to an instruction, a register or a state of the hardware; or
what the compiler gains that no Gabbro code can have. "Body" as an image means a function in Gabbro, which every target
runs and which a row of section 24.1 replaces by instructions.

<!-- operations -->
| Operations | What they do | Why no library | Image |
|---|---|---|---|
| `target.*` | facts of the target | known while the program is built | value |
| `convert`, `wrap`, `saturate`, `bits_as`, `integer.*`, `select`, `same_bits`, `fma` | numbers | types and clauses are read with them | body; `select` core; `fma` X10 |
| `size_of`, `align_of`, `costs_of*`, `precision` | facts of a type or function | the compiler chooses them | value |
| `fields`, `Field.*` | the fields of a type in turn | known while the program is built | core |
| `decode*`, `bytes_of` | bytes read as a layout, a layout as bytes | the checker compares the layouts | core |
| `erase` | writes zeros that no pass of the compiler drops | machine | core |
| `optional.*`, `place.*`, `value.*` | move a value in place | right: no place is left empty | core |
| `slice.len`, `slice.get*`, `slice.first*`, `slice.split*`, `slice.array*`, `view.*` | a part of a borrow | right: the borrow of the part | core |
| `slice.swap`, `slice.fill`, `slice.copy_from`, `slice.move_within` | ranges at once | the method by length, alignment and processor; the two ranges are known to be apart; joined with the `erase`, the loop or the kernel beside it | body |
| `slice.same`, `slice.position` | two ranges compared, a byte searched | whole registers at a time, also past the end within a page, which no access of a program may do | body |
| `memory.allocate*`, `own.free*`, `unwritten.*`, `memory.unwritten.*` | memory with one owner | right | core |
| `memory.arena.*`, `pool.*` | memory in given memory | right: an index stands for a place | core, X16 |
| `own.room`, `own.unit`, `own.take_apart`, `block.*`, `pages.pages.into_block` | a heap of the program | right | X16 |
| `memory.prefetch`, `memory.demote`, `memory.write_past`, `memory.copy_tolerant` | hints; a copy that meets broken memory | machine | body; `copy_tolerant` X27 |
| `pages.*`, `pages.dereference` | whole pages | right | core |
| `lent.*`, `device_address.write`, `device_part.write`, `common.*`, `own.into_common`, `own.another`, `own.only`, `own.leave`, `loans.*` | loans | right | core; devices without `.device_coherent` X13 |
| `durable.*` | memory that survives | machine | core, X15 |
| `started.*`, `tasks.*` | contexts that end | right | core, X31; tasks X7 |
| `parallel.*` | a scope of jobs, parts for passes, a fold, the size of a pool | right: the passes are known to be apart; a fold has one bracketing | core, X31 |
| `locked.*`, `locks.all`, `locks.both` | locks | right | core; `lock_when` X7; the others X8 |
| `atomic.*`, `atomics.fence` | accesses that contexts share | machine | core; of 16 bytes X4, of floats X10; `wait_while`, `wake` X7 |
| `atomics.link`, `atomics.chain.*` | a list that is handed over whole | right | X28 |
| `published.*`, `cursor.*`, `writer.*`, `retired.*`, `readers.*` | reading without a lock | right | X9 |
| `per_context.*`, `per_cpu.*` | one place for each context, each processor | right | core; `per_cpu` X6 |
| `shared.*` | copies of memory that others write | right: the value may be torn | core |
| `channel.*`, `question.*`, `pending.*`, `session.*`, `link.*`, `system_register.*` | the declared outside | right | core; registers X14 |
| `host.*` | what every hosted system has | right | core |
| `secret.*`, `reveal.*`, `signed_question.*`, `crypto.*`, `random.*` | labels and keys | right | core; `directions` X23 |
| `attest.*` | proof of what runs | machine | X14 |
| `protected.*` | memory with a check | right | core |
| `bits.*` | functions of words | flags, carries and wide results have no value in Gabbro | body over X3 |
| `bits.carryless_multiply`, `bits.checksum32`, `bits.checksum32c`, `cipher.*` | products of polynomials, checksums, rounds | one instruction for hundreds of steps; time that depends on nothing where a table would leak | body over X3 |
| `float.*`, `math.*` | exact floats | the checker computes with them | X10 |
| `approx.*` | estimates | right: any value within a bound | X17 |
| `simd.*` | lanes | the number of lanes, masks and moves of the processor | body; one instruction each X11 |
| `time.*` | clock and deadlines | machine; a deadline is no number | core |
| `embedded.*` | bytes in the image | known while the program is built | value |
| `cpu.*`, `interrupts.*`, `timer.*`, `fiber.*`, `execution.*`, `thread.*` | processors, interruption, suspended threads | right, machine | X6; `continue_in` X14 |
| `power.*`, `user.*`, `guest.*`, `world.*` | other modes | right, machine | X14 |
| `space.*`, `translation.*`, `iommu.*` | translation | right, machine | core, X24 |
| `counters.*`, `debug.*`, `trace.*` | observing a run | right, machine | X14; `trace` core |
| `firmware.*`, `window.*`, `bus.*`, `register.*` | what a board has | right, machine | core, X18; `show`, `seen` X36 |
| `code.*` | code that arrives | right | X5, X24 |
| `lane_id.*`, `group_id.*`, `grid_id.*`, `subgroup_id.*`, `rank.*`, `copying.*` | lanes of a kernel | right | X12 |
| `slice.place`, `offsets.*`, `appender.*`, `scan.*` | places reserved for lanes | right | core |
| `accelerator.*`, `resources.*` | dispatch | right, machine | core |
| `matrix.*` | the units for tiles | machine | body; the units X17 |
| `rays.*` | the units for rays | right: only they see how a scene is laid out; machine | body; the units X17 |
| `packing.*` | the units that unpack | machine | body |
| `video.*` | the units for video | machine | a device program; `read_headers` body |
| `texture.*`, `graphics.*` | the units for images and drawing | machine | X17 |
<!-- end -->

**The library**, `std`, is Gabbro text that a program could contain: it uses no operation, attribute or permission that
a program has not, and a program may copy a module and change it.

| Module | Holds |
|---|---|
| `std.list`, `std.deque`, `std.map`, `std.ordered`, `std.short`, `std.sort`, `std.ranking`, `std.text` | collections and text (14.3) |
| `std.slabs` | the heap behind `memory` where a program names none (16.11) |
| `std.queue` | queues between contexts (11.6) |
| `std.schedulers` | ready queues of a kernel (16.5) |
| `std.files`, `std.sockets`, `std.local`, `std.rings`, `std.ready`, `std.programs` | files, connections and programs over the calls of a system (12.5) |
| `std.ring`, `std.slots`, `std.walks` | one sender and one receiver, objects by name, walks made of walks (14.3) |

### 23.2 Extensions of the core

The extensions, in the order in which they are worth having:

| | Extension | Exact content | Needed by |
|---|---|---|---|
| X1 | layout of a cell in the core text | `alloc` lines carry the number of a declared layout; `elaborate` passes it to the existing `layout` argument of `allocS` | typed memory, so stage M0.0b; M0.0a runs with and without it |
| X3 | bit and signed arithmetic | `xor`, `shl`, `shr`, `sar`, `slt`, `sdiv`, `srem`, `mulhi`; constants for `not`; the product without carries and single rounds of ciphers and hashes, as total functions on words | drivers, hashing, cryptography |
| X4 | access of 16 bytes | an access of 1, 2, 4 or 8 bytes of a word is in the core; this one covers two words and is atomic at that width; in B both words name the same store | `atomic` of 16 bytes, a pointer with its count |
| X5 | call and return | `call`, `ret` with a return stack that data cannot reach; `callr` through a table of declared targets | code size, `dyn`, loaded modules |
| X6 | interruption | a mask, and delivery between two instructions into an entry of the same processor whenever the line is not held off, early, twice or without a cause; only the progress legs use the row that a raised line is delivered; suspended threads as handles that `switch` consumes and that carry registers and stack | every kernel, fibres |
| X7 | sleep on a word | `sleep k off v` that waits while the word is `v`, `wake`; both progress | conditions, tasks |
| X16 | cells in cells | `carve k off size` ends a range of a live page cell and creates a cell with its own generation there; `uncarve` is the inverse once the inner cell has ended | heaps and pools of the program |
| X19 | cells compared | `same r k k'`: `1` if both handles name one cell, else `0`, for clause code only | one writer as a leg of the goal instead of a lemma about the checker; after stage M0.0b |
| X8 | richer locks | a lock named by a register within a declared class, shared mode, an attempt with status | reader locks, lock arrays |
| X9 | grace period | sections of readers and a wait for those begun before | `published`, unload |
| X10 | floats | the IEEE operations as total functions on words; the bits of a computed NaN are a choice of the hardware and part of its history, or 0 under a policy | numerics, accelerators |
| X17 | bounded results | `approx r op a b`: `r` is any value within the bound of `op`, chosen by the hardware for each lane and part of its history | matrix and texture units, estimates |
| X11 | vectors | registers of several words and lane-wise operations | speed of the same meaning |
| X12 | scopes | barriers that name their set of contexts, atomics with a scope, where two scopes that do not contain each other race, cells of a group; groups that begin in the order of their numbers and run on | accelerators |
| X13 | kinds of memory | cells of a device and the orders before and after them are in the core; left are `before reading` between a store and a load that a device observes, stores that wait and merge until a fence, and devices that see memory only after a clean, so that the row `dmaCoherent` is owed only for targets that have it | rings that a device polls, boards without `.device_coherent` |
| X14 | modes | entry modes, privilege, continuation in another mode | loaders, firmware, kernels |
| X15 | durable ranges | `persist` of a part; recovery conditions over ranges | logs in durable memory |
| X18 | special stores | one store of 16 to 64 bytes to a device; a store with an answer | queues of recent devices |
| X21 | settings against channels for a part of a run | the row `dataIndependent` as a state of each hardware thread: on in the steps that handle labels and until their last erasure is visible, for the prefetcher in all steps of an address space with a label; off elsewhere, in user programs and guests too | full speed beside a label |
| X22 | arguments of the outside | `declare os`, for a system or firmware, gives for each argument a number, a constant, or a cell to read, to write or to keep; a call that differs is refused | hosted programs with calls of their own |
| X23 | ends of a key | a secret that two programs share names the end that seals; machine B refuses two that seal under one | two programs in one statement |
| X24 | entries of a translation | the states empty, present, lent and leaving; each processor keeps an entry until it confirms, and an access by an old one is an event | mappers, code that is made executable |
| X25 | what a load may see | a row `noStoreBypass`: no load passes an earlier store to its place, also not for a moment | programs with a label on a target that has neither a setting nor a barrier for it |
| X28 | lists that are handed over | a cell that holds the first block of a list: one `swap` hands over this block and all that its owners reach, and an exchange with a new first block gives that block the old ones | `atomics.chain`, an owner in an `atomic`; until then [`not-in-model`] |
| X26 | levels of interrupts | a mask with a level; delivery inside a handler of a lower level; a lock of level `.interrupt` raises the mask to the highest; time bounds count the handlers above | `nested: true`, `deadline:` of a handler; until then [`not-in-model`] |
| X27 | parts that come, go or fail | a node with its own limit that appears and leaves when nothing of it is in use; an access that ends in the event *memory lost* for the holder of the page; an ability that holds on a set of processors | the first four rows of section 16.12 |
| X29 | faults of a run | `@protected(.detect)` and `@protected(.correct)` on a function or a block: `f + 1` runs that agree, or `2f + 1` runs of which more than `f` agree, with the inputs read again, and stack, return addresses and code under a check; the size of the tag of `.authenticated` and the probability at which a change passes | kernels under radiation or where neighbouring rows of memory are disturbed |
| X30 | rights without bytes | an owned cell of no bytes, `allocS 0` and its `free`, with a place in a record and in a lease as any owner, erased by the compiler | a record of a program that is `@opaque(.linear)`: until then its fields are in the core, and that it is given back once is counted by the checker on the text |
| X31 | contexts that a run chooses | the core has the parts: one entry line stands for the contexts from `C` up to `C + N`, each starts at most once in a start of the program, and `spawn` and `join` take the number from a register. What is missing is the translation above them: a counter in an atomic cell gives each start the next number, one that never began, so a number is not given again and a handle names one context for ever; when they are used up, the start is refused. How many run at once is bounded by the form, `count: n`, a pool or the memory of the domain | pools and entries whose number a run decides |
| X32 | copies by a driver | a row `copyExact`: the memory that a copy of a batch wrote on a named accelerator holds, when the batch has ended, what its source held when it began | indices in memory of a device behind a driver |
| X33 | start of a program | a second flow of the compiler's own instructions over the memory of a held context, which reads one block, writes one word of it and ends in a program of the outside; its handle as an owner of the outside | `host.start` and `std.programs`; until then a program asks a service that runs, over a socket |
| X34 | parts of a program | the relation between a core text and the interfaces of its parts, and the theorem that parts accepted against each other's interfaces, with one order of locks and one sum of budgets, make an accepted whole | libraries (21.6), changes that do not recheck users |
| X35 | meanings | numbers without a width, also as parameters, and functions that call themselves with a smaller measure, in the clauses of a core text: values that no register holds, defined by one step of the body, with a theorem that such a definition contradicts nothing | functions with the result `integer`, recursive functions in clauses (7.2) |
| X36 | a device in memory | a device whose registers are a cell of the program: a read and a write are accesses of an atomic there, and the outside does nothing to it | drivers under test, `in_memory:` (17.1) |
| X20 | released loan | the end of a declared release lowers the label of the cell itself, so an ordinary `grant` or `share` carries it to this holder | labelled memory for a device (13.2) |

## 24. Capabilities

### 24.1 An instruction is a function

Whatever a processor or a unit can *compute* is a function with a body in Gabbro. The body is the whole meaning: ties,
saturation, NaN, the order of the steps, for every argument. The compiler has a table of rows, each a function, a target
and the instructions that give the result of this body there for all arguments, with a proof. A call of a function that
has a row becomes those instructions. The key of a row is the core text of the function, compared as it is, so a
function of the language has no advantage over the same text in a program. A program that misses an operation therefore
writes it: it is right on every target at once, and fast where the compiler has a row.

```gabbro
// signal/pairs.gab
/// Lane i is the sum of two products, held within the ends of i16.
pub fn add_pairs(a: vec[u8, 32], b: vec[i8, 32]) -> vec[i16, 16] costs 2000 {
    let mut sums: vec[i16, 16] = [0; 16];
    for i in 0 ..< 16 {
        let first = a[2 * i] as i32 * b[2 * i] as i32;
        let second = a[2 * i + 1] as i32 * b[2 * i + 1] as i32;
        sums[i] = saturate::[i16](first + second);
    }
    return sums;
}
```

The bodies that have rows are public, so a program copies or calls them. Such modules, beside sections 14.2 and 19.5:

| Module | Kind of rows | x86-64 | AArch64 | RISC-V | accelerators |
|---|---|---|---|---|---|
| `bits` | counts, fields, carries, wide products, `bits.choose(m, a, b)` | `BMI`, `ADX`, `VPTERNLOG` | base, `CSSC`, `BSL` | `Zb*` | bit field and 24-bit products |
| `simd` and loops `on lanes` | vectors of 16, 32, 64 bytes; 16, or a length learned at the start, up to 256; learned at the start: selection, lookup, packing, reduction, dot products, sums of distances, `load_groups` of 2 to 4 | `AVX2`, `AVX-512`, `VNNI`, `GFNI` | `NEON`, `SVE`, `DotProd` | `V` | subgroup shuffles, packed dot products |
| `cipher`, `bits.carryless_multiply`, `bits.checksum32c`, `checksum32` | rounds, polynomials, products of 52 bits | `AES`, `SHA`, `PCLMUL`, `SSE4.2`, `IFMA` | `Crypto`, `CRC32` | `Zk*`, `Zvk*` | - |
| `approx` | estimates with a refinement | `RCP14`, `RSQRT14` | `FRECPE`, `FRSQRTE` | `V` | native functions |
| `matrix` | outer and dot products of tiles | `AMX` | `SME` | - | matrix cores |
| `rays` | a walk through a tree of boxes with tests of triangles | - | - | - | ray units |
| `packing` | unpacking of blocks | - | - | - | copy units that unpack |

The name of a function is a capability: `target.has(add_pairs)` is true where a row exists, and `needs add_pairs`
refuses the program where it does not and names the nearest row with the same types. The build report lists each call
that runs its body because the processor has no row, with its place and its steps, as it does for accelerators (section
19.7). With type arguments the question is about that instance, `needs bits.deposit::[u64]`. For labelled arguments only
a row whose duration does not depend on them counts. An estimate (`approx`, names in `_approx`) has a bound in place of
a body, proved for its row.

What a machine does to the *world*, to memory of others, devices, order, waiting or its own state, is no function with a
body. It is an operation of the language that needs a right, and there the list is closed (section 23.1).

### 24.2 Abilities and promises

*Ability*: the target can do it; without it the form is refused, or stands under `when`. *Promise*: a row of the
catalogue in `core/Core/Trusted/Platform/Hardware.lean`, or one that comes there with the extension named beside it; it
is selected by `needs` or by the form that rests on it.

| Capability | Kind | Meaning or row |
|---|---|---|
| `.atomic_exchange`, `.atomic_bits`, `.atomic_min`, `.atomic_small`, `.atomic_float` | ability | one instruction for the operation (section 11.3). x86-64 has the first and the fourth; AArch64, a target from version 8.1 on, the first four, and the last with `FEAT_LSFE`; RISC-V the second and third, the first with `Zacas`, the fourth with `Zabha`; accelerators as their family says |
| `.atomic_double`, `.unaligned_access`, `.registers_wait` | ability | update of two words; any alignment for plain accesses; a processor can sleep until a word changes |
| `.float16`, `.float64` (accelerators), `.bfloat16` | ability | the type exists |
| `.address_tags`, `.global_pages`, `.large_pages`, `.device_large_pages`, `.execute_only` | ability | translation; all but the last change speed only |
| `.interrupt_messages`, `.interrupt_priorities`, `.unmaskable_interrupts`, `.user_interrupts`; `.whole_store`, `.answered_store`; `.guests`, `.nested_guests`, `.confidential_guests` | ability | sections 16.3, 17.5; 17.1; 18.1 |
| `.memory_tags`, `.pointer_authentication`, `.shadow_stack` | ability | used by the compiler as a second defence; no meaning in the language |
| `.subgroup(n)`, `.cooperative_grid`, `.ordered_groups`, `.unified_memory`, `.device_to_device` | ability | accelerators |
| `.lane_regrouping` | ability | `lane.regroup` puts equal keys together (section 19.9); without it, speed is lost and nothing else |
| `.video_decode(c)`, `.video_encode(c)`, `.motion_search` | ability | a unit for the coding `c`; for `video.motion` (section 19.10) |
| `.checked_code` | ability | the final code of the family comes from the verified compiler (section 19.7) |
| `.float32_subnormals` | ability | without it, small floats are computed by code of several steps (section 26.2) |
| `.confined`, `.isolated_memory`, `.partitioned` | promise | `confined`, `isolated`, `partitioned`; selected with devices, parties and isolated domains |
| `.reliable_memory`, `.reliable_processor` | promise | `reliable`, selected without a fault policy; `reliableCompute`, always |
| `.bounded_time`, `.monotonic_clock` | promise | `bounded`, `monotonicClock`; selected with limits and clock reads |
| `.closed(c)`, for the channel `c` of section 13.1 | promise | `fixedFrequency` for `.clock_frequency`; `dataIndependent` for `.instruction_time` |
| `.closable(c)` | ability | the program or the system below it has a setting that closes `c`; the compiler uses it |
| `.no_store_bypass` | promise | `noStoreBypass`, with X25: no load passes an earlier store to its place; needed for labels only where the architecture has neither a setting nor a barrier for it, on RISC-V (section 13.1) |
| `.equal_time_compare` | promise | `compare` |
| `.speculation_barrier`, `.speculation_follows_code`, `.buffer_sampling_off` | promise | rows of the same names |
| `.time_flush` | promise | `timingFlush` |
| `.lend_in_place(y)` | promise | `confined`, for the device or accelerator `y`: a unit stands before it (`transfers: .translated`), or the contract of the system says that it takes the right back. Every `lend` to a device selects it; one found at run time has it (17.1) |
| `.copies_exactly(y)` | promise | `copyExact`, with X32: when a batch has ended, what `accelerator.copy` wrote on the accelerator `y` equals its source; selected by `needs` (19.3), and not said of loans for `.watched` and `.shared` (19.4). With `.checked_code` it holds without the line |
| `.device_coherent`, `.translation_flush` | promise | `dmaCoherent`, `iommuFlush` |
| `.device_reads_quiet` | promise | `deviceReadsQuiet`: no access that the program did not make changes a word of device memory (section 16.11); selected with devices, parties and memory for devices |
| `.message_ordered`, `.interrupts_delivered` | promise | `messageOrdered`: a message comes after the earlier stores of its device (17.2); `lineDelivered`, with X6, selected by an entry `on interrupt` (16.3) |
| `.persist_atomic` | promise | `persistAtomic` |
| `.random_source`, `.cryptography`, `.authentic_link` | promise | `freshRandom`, `crypto`, `authenticLink` |
| `.no_signals`, `.no_crash`, `.multi_copy_atomic` | promise | `noSignals`, `noCrash`, `multiCopyAtomic` |

**Nothing else is assumed.** What a declaration says about the outside is a row of the catalogue, to which the facts of
a board in its description belong, a line of the contract that the description of a hosted system states, or it is
refused. A party promises nothing. The build report lists the selected rows and lines, and each has its reason in the
source: the capability, the declaration or the form.

Every program selects `reliableCompute`, `imageIntact`, `fair`, `noUndeclaredAccess`, `residentPrivate`,
`noPhysicalObservation`, `noRestore`, `stableHw`, `noPartialReset` and `zeroesFresh` without naming them.

## 25. What is not covered

There is no assembly in Gabbro and no intrinsic of a compiler. These tasks have no form, or one with a limit:

- *Memory controller training and cache used as memory* before main memory works: unreliable memory has no model.
- *Transactional memory*: its fall-back path is a lock. *Code with an exact encoding*: only data is placed exactly.
- *Handing the machine to another image*, as a loader of foreign systems does: the image that follows holds all memory
  with every right, so nothing said here would outlast it.
- *New microcode for a running processor*: the rows are facts about one state of it. *Atomic accesses of another width
  to the same place* (section 11.3): a lock exchanges its whole word.
- *Names of machines*: `std.sockets` takes addresses. A program asks a name server of its choice by `Packets`.
- *Transfers without a copy to a device that no translation unit stands before*, and those that the system below a
  hosted program goes on with after the call: nothing could end the loan but a number that he writes. They have a room
  of their own (section 10.5), at the price of one copy: rings of the system, sending with a late report, and rings of
  packets as `AF_XDP` has them, whose heads a program reads there and copies what it keeps. A call that ends before it
  returns copies nothing more than in C: texts from where they stand, `write_all`, and a file into a connection,
  `write_file`.
- *Memory that a network card of another machine writes*, RDMA: its commands to the system hold lists of addresses in a
  form of each maker, for which the words of section 12.5 are too few.
- *Libraries of a system's maker*, which are foreign code inside the program (section 12.6). Every other system is
  reached by its calls, as section 12.5 says: its platform description and its folder are written once, and a program
  over `std` stays as it is. Where the maker changes the numbers of the calls between versions, as Windows and macOS
  may, a description is for the versions that it names.
- *A copy of a running program*, `fork` and its like: the description of a system may not have it (section 12.5).
  Another program is started by `std.programs`.
- *Kinds and times of files, calendars, certificates of web servers*: `std` has nothing for them. A program declares the
  calls (section 12.5), and writes the rest, such as RSA and the curves of NIST, in Gabbro.
- *Channels of the hardware* that the program file names as open, the clock frequency before all (section 13.1). Who can
  start the work again and again and measures its seconds, or the power it takes, may then find out bits of a key, which
  has been done over a network. Order, addresses and numbers of cycles still tell nothing. The program file and the
  build report show it.
- *A bound on guessing*, `declare guess` of the core text, is written by no program: how often a secret may be tried is
  `times:` of its `reveal` (section 13.2), and how many values it has is seen from its type.
- *Floats on labelled values*; *SHA-384* and *BLAKE2*, and so the suites of TLS and the handshake of WireGuard that need
  them: `crypto` has SHA-256. A program may write such a cipher with `cipher` and `bits` on labelled values and gives
  its output away by a `reveal`. That no number repeats under a key is then its own `invariant`.
- *AArch64 before version 8.1*, such as Cortex-A53 and A72: it has neither single instructions for the operations of
  section 11.3 nor `.atomic_exchange`, and a loop in their place has no bound that the hardware promises.
- *Writing back a whole cache*: `lend` and `persist` name what they maintain. *The guest side of a confidential
  machine*.
- *Locks taken hand over hand* along a list, the next before the last is given up: a `with` ends inside the one that
  encloses it, which is what gives locks an order. Readers of a list pass without a lock (section 11.5), writers share
  one, or one for each part of a table.
- *Exact cycle counts*, beyond `time.limit` and `pause_at_least`; *machine code that a program makes*; *a place to jump
  back to*, which would leave linear values behind; *an arbitrary address of the kernel*: a debugger runs outside, and
  so does one that writes breakpoints into code: `debug.break_at` takes a register of the processor, of which there are
  few.
- *Stopping inside a kernel* of an accelerator, or text from it: a kernel writes what it wants to show into an array.
  *The clock inside a kernel*: lanes would read it in no order; `accelerator.write_time` stands between the kernels of a
  batch.
- *Numbers of a block that share one scale, views with another order of elements*: a kernel multiplies out, or copies.
- *Undocumented units of an accelerator* have a row only where they reach nothing but what is lent to them for this work
  and what they answer is compared or an outside value (section 19.5); any other is reached through the vendor's own
  component. *Equal lanes of one
  vector, SHA-1, SM3 and SM4* have no row: a program writes them.
- *Drawing beyond section 20*: a kernel makes or divides geometry before `p.indirect` draws it, not a stage; a fragment
  stage for each sample, an exchange between the four pixels of a square beside `across` and `down`, and the way
  of a picture to a screen, which is a driver or a party that gets the image as a loan.
- *Orders between running groups* beside `grid.barrier`, `grid.scan_add` and `reserve_in_order`: groups need not run at
  the same time. *Clusters of groups that read each other's memory*, which one maker has: a larger group, or memory of
  the device.
- *Rays through a scene that moves within one picture, through curves, and tables of holes in a triangle*: several
  scenes, boxes with `search`, and its function. *Images of which only a part is in memory*: a table of images. *Packing
  data by a unit, and sums that the network between devices computes*: kernels. *Units that only run a whole network of
  layers*: a device with questions (section 12.3).
- *A kernel that starts kernels*: the batch does, with `k.indirect` for as much work as a kernel before it has found,
  and none where that is 0. *Derivatives of a function*: the program writes the function that gives them.
- *Lists that several contexts change without a lock*: `atomics.chain` and `published` are the two shapes, everything
  else takes a lock. *Fair threads and fixed priorities in one program* (section 16.5). *Queues for one kind of work, or
  with a priority*: the device orders them. *One loan for `.read` to devices of different roles*: each gets its own, or
  a copy.
- *Protection keys* of pages: a right is held by a type, not by a register. *Targets with addresses of 32 bits*, or with
  protected ranges in place of pages: no rule of the language fixes a width, but the table of architectures has only
  three of 64 bits.
- *Raw identification registers*: `target.has(f)` tells what a program may use. *Probes at any function of a running
  program*: `static_choice` places them. *Flags for inexact floats*: directed rounding and `fma` tell the same.
- *Guests of a different instruction set* need an emulator written in Gabbro. A guest moves to another machine only if
  its interrupt controller and clock are records of the program; the state of those in hardware cannot be read.
- *Sequences of a user program that the kernel restarts when it interrupts them*: the program's text would have to run
  partly and again. A hosted program uses `per_context` data or an uncontended atomic.

## 26. Cost

### 26.1 What the rules save at run time

Each row is a fact that the rules give and the checker decides; the compiler omits tests only from such facts.

| Excluded | Fact | What the compiler does with it | Where it ends |
|---|---|---|---|
| two names for one place, one of them writing (7.3) | every `&mut` and `&` parameter is without alias, inlined or not, in both directions | keeps values in registers across stores and calls; vectorises, reorders and splits loops without a test for overlap or a second version; moves a load out of a loop; drops a second test | a call that takes the place by `&mut` or writes it by `uses`; `with x.lock()` of the object; the types listed in 7.3 |
| overflow, index outside, division by zero, shift too far (6.2) | each operator has its exact result | no tests; a counter in a wider register; addresses computed once per loop | `+?`, `get`, `convert`, which are written tests |
| effects that the header omits (7.1) | a call without an effect depends on its arguments only | merges equal calls, moves one, drops an unused one, since every call ends (9.3), runs two at once | `uses` items; across modules what the header says |
| hidden failure (8) | every exit of a call is in the text | moves code across a call that cannot fail; no tables for unwinding, no landing code | `else` |
| reading memory without contents (10.1) | what is read was written | no zeroing for safety; `uninit` and `allocate_unwritten` cost nothing | `allocate` of `zeroable` arrays, which promises zeros |
| unguarded sharing (11) | what a context or lock holder has, nobody else touches | plain accesses instead of atomic ones; values in registers during the whole `with` block | the end of the block; `atomic`, which gains nothing |
| use after the end, forgotten owners (10.1) | the place where each object ends | frees there; updates a moved value in place; no reference counts, no collector | `common`, `published`, which count or wait by name |
| values outside a contract or range (6.1, 7.1) | `ensures`, `requires`, ranges, invariants | removes branches and cases, narrows the stored width | outside values; across `pub` only what the contract says |
| secrets without a label (13.1) | which values are secret | constant time and barriers only for labelled values; branches everywhere else | results of labelled values; the settings of the machine (13.1), which one label selects for every context |
| a right without its type (idea 2 of section 1) | a module can touch only what it was given | calls between modules that do not trust each other need no copy and no switch of address space | foreign code; secrets of another domain, which need `cpu.switch_domain` against clocks and speculation |

So nothing but the work itself keeps a loop from vectors: no test for overlap, no trap to keep in place, no order of
effects, and whatever lies in a borrowed slice may be read ahead of an exit. What is left is named in the build report:
an effect in the pass, a call through a value, a place that an earlier pass writes, a chain of pointers, a sum of floats
whose order is that of the passes.

No row covers outside values, which are known only by their type, hardware faults outside the selected policy, or
floats: a sum of floats is never reordered but by `lanes(N)`, because its result would change. `size_of::[R]()` of a
record is the size that follows from its fields in descending order of alignment; the compiler may use less, so the
visible number does not fix the order. `debug.backtrace` gives places in the text of the image, not addresses.

### 26.2 What the compiler adds

This table is complete: everything that runs without standing in the source as an operation of its own. Where the table
or a signature gives a number, it is part of `costs`; the rest is in the time of the step it belongs to, which the
duration rows of the target bound (section 15). The build report names each place.

| Where | What is added | Nothing is added |
|---|---|---|
| an atomic, `lock`, a handover | barriers and ordered instructions for the order it has | on strongly ordered processors, but for `.sequential` |
| a `.relaxed` load whose result is used | a branch that is never taken; on an accelerator the wait for the value before the next operation on an atomic or towards a device | on x86-64. On every other target a lemma about its order has to show that no value justifies itself without the branch, and until it is proved the branch stands: where before the next order only stores follow to memory of the program that is not atomic; where a branch or an address of the program depends on the value already |
| a field `be[T]` of a layout, and other bits than the value has | one to five instructions that turn the bytes | where the orders agree |
| a field of more than one byte in a layout without `@align` (section 6.6) | an access for each byte | with `.unaligned_access` |
| an object that is allocated alone | the rest of its block, less than half, or of its last page above 2048 bytes; one lock and four accesses, and a call of the system where a page is taken | in a list, map, arena or pool, but for their own memory |
| leaving a `locked` that somebody waits for asleep or with `lock_when` | the wake-up of one context, in a hosted program a call of the system; a change that no predicate fits is looked at by each who waits, one after the other: a wake-up, the lock twice and the predicate for each | where nobody waits: one comparison; for a spinning lock without `lock_when`. Who waits for different things waits at different locks |
| waiting for a `locked` value, or for the end of a thread, under fixed priorities | the priority of the holder is raised, and of whom he waits for | where the holder has the higher one; under another scheduler |
| `memory.write_past` | one barrier before the next store that hands data over, and before the function returns | where stores past the caches keep their order; where the compiler makes none |
| `/`, `%`, `sqrt` | a routine of 10 to 40 instructions for whole numbers in vectors and for all numbers on accelerators, several times as many there for 64 bits | for single numbers on processors; with `flushed` |
| an operator on a number of more than 64 bits | two to eight instructions; for `/` and `%` a routine of at most 200 | up to 64 bits |
| `min`, `max` of floats, which give the number beside a NaN and order `-0.0` before `0.0` | up to four instructions | where one instruction has this rule |
| `accelerator.queue.allocate_slice`, `allocate_view` | zeros in all of it, one pass of the unit for copies | - |
| `f32` on accelerators | code of several steps for each operation | with `.float32_subnormals`; with `flushed` |
| a loop in vectors | a mask for the last passes, and for those that an `if` leaves out | where the length is a multiple |
| a program whose image has several lengths of vectors | one question to the processor at its start, and calls of the chosen version through a table where it is not reached from another one | with one length |
| a float whose NaN bits are read under the policy `deterministic` | a comparison and a selection | on processors with a single NaN; where no clause, `same_bits` or layout store reads the bits |
| `load_grouped`, `matrix.load` | bringing the tile into the order of the unit | where the unit takes rows as they lie |
| a call that can fail, its `?` or `else` | one comparison and a branch behind the call; the error comes back where the result would | where the call is put in place and cannot fail there |
| `loop bounded n`, `while ... bounded n` | a counter, one comparison a pass | where the compiler sees that the other condition ends it first |
| `loop bounded until` | one reading of the clock a pass, as in the row below | never: a short pass belongs into a loop of its own inside |
| a value that moves into a call, a record, a union or a result | its bytes; above 64 of them only the address of the place where they shall stand, so that they are built or left there | in registers, up to two words |
| `match` on texts | the length and then the bytes, for one text after another | a length that no text has: one comparison each |
| a text with holes | one part of 24 bytes on the stack for each hole and each piece of text; digits are made by the call that writes | a text without holes is a constant |
| `time.now`, `from_now` and what reads the clock, in a hosted program | a call of the system; where the platform names a counter and the domain is public, one read of it and a multiplication | in a kernel; in a wait with `until:` |
| the start of a hosted program | a call of the system for each of its `ignored_signals` and `stop_signals`, and one for each worker that a pool begins with | on bare hardware; for a list that is empty |
| `call`, `enable`, `route` of `interrupts` and what reads the clock, where the controller or timer is a `.driver` | interrupts off around it, two instructions | where they are off already |
| `start`, `read`, `before_device` | the barrier towards the device | where stores and device accesses stay in order, but not for memory whose stores are combined |
| `lend`, `take_back`, `free`, `split` | cleaning and invalidation of caches, the confirmation of all processors and of the unit before the device, as the bound in section 10.5 says | for coherent devices; after an entry was only added; where one instruction reaches all processors, or the space was active on this one only |
| `activate` | invalidation of the old translations | where address spaces have tags |
| the kernel's own map, where a page is replaced by one of another size | small pages from the start | where the hardware replaces it at once |
| `code.publish`, a loan for `.execute` | cleaning of the instruction caches; the serialisation always stays | where the caches are coherent |
| an entry from foreign code, `user.run`, `guest.run` | the change of the stack, clearing the registers that the other side sees; the change of the mode for constant time if the program has it | |
| `user.run`, or code of a kernel that computes with vectors | the exchange of their registers, `8 * cpu.vector_state_bytes` steps | until another state or such code uses them |
| the end of a labelled value | 16 steps for each byte that is overwritten | for a value without a label |
| an access to labelled data that a wrong prediction could reach | a barrier | without labels |
| code that handles labels, where a channel is `.closable` | the setting on, and off again: two writes of a register of the processor, in a hosted program at most one call of the system for each context | where the channel is closed or open |
| labelled values in memory while `.instruction_time` is open | at most `^` with a random word for each load and store | where it is closed |
| code that handles labels, so that no load passes a store | the setting for it, or at most one barrier behind its stores | with `.no_store_bypass`; without labels |

### 26.3 What checking costs

`n` is the size of a function, `c` the size of one clause with the facts it uses. The work is per function, can run in
parallel and is reused until the text or an interface it uses changes. All of it is linear, except:

| Feature | Cost |
|---|---|
| ownership and borrows | `n` times the borrows alive at one time; one query for two indices of one array |
| clauses | one condition for each goal, however many ways lead to it; each at most its effort, and all of a function at most `function_effort` times one (7.2) |
| loop invariants | the candidates of section 22.8, at most `v * t` for each loop, each removed at most once |
| ranges and overflow; disjointness of passes and lanes | one bounded query for each operation that ranges leave open; one for each pair of accesses to one array in a phase |

Of a generic body only types are substituted for each instance; a constant has at most `constant_steps`. There is no
analysis of the whole program: it joins the summaries of section 21.3, linear in the functions and their calls.

## 27. Refusals

A refusal has a stable name, a source span, the declaration it concerns and, where a value decides, the values that show
the error; for a generic instance or a derived form also the chain of spans from the use to the declaration. The last
column has what a program usually changes.

The refusals that a new program meets first, each in the line where it stands:

```gabbro
declare app: domain(memory: 8 * MiB);

interface Desk { declare lamp: device[Lamp]; }

declare desk: platform[Desk];
declare stray: interrupt(number: 7); // refused [platform-fact-outside]: 7 is a fact of one board

layout Lamp { on: register[u32, .write] at 0; }

static total: locked[u64] = locked.new(0);
static count: locked[u64] after total = locked.new(0);
static events: locked[u64, .thread] = locked.new(0);
static ready: locked[[1024]u64, .thread] = locked.new([0; 1024]);
static own_count: per_context[u64] = per_context.new(0);

fn exchange(a: &mut []u32, b: &mut []u32) { }

pub fn twice(xs: &mut []u32) {
    exchange(xs, xs); // refused [borrow-conflict]: a and b would be one place
}

pub fn reset() {
    with t = total.lock() { *t = 0; } // refused [contract-missing]: the header needs `uses lock total, wait`
}

pub fn wrong_way() uses lock count, lock total, wait {
    with c = count.lock() {
        with t = total.lock() { *t = *c; } // refused [lock-order]: count is declared after total
    }
}

fn tick() on interrupt(line: .timer, priority: 1) {
    with e = events.lock() { *e +|= 1; } // refused [interrupt-deadlock]: the thread below may hold it
}

pub fn add_up() -> u64 uses lock ready, wait {
    let mut sum: u64 = 0;
    with r = ready.lock() { // refused [hold-too-long]: 1000 times 1024 passes
        for _ in 0 ..< 1000 { for x in r { sum +%= *x; } }
    }
    return sum;
}

pub fn wait_with_it(until: deadline) uses lock own_count, wait event {
    with n = own_count.mine() { time.sleep_until(until); } // refused [wait-misplaced]: a task gives its worker away
}

fn fill(xs: &mut []u32) on grid(xs.len) {
    let x = memory.allocate(xs.len) else return; // refused [kernel-form]: a lane has no heap
    x.free();
}

pub fn split(xs: &mut []u32) {
    let mut small: usize = 0;
    let mut large: usize = 0;
    for i in 0 ..< xs.len {
        let x = xs[small + large]; // refused [clause-needed]: the loop needs `invariant small + large == i`
        if x < 100 { small += 1; } else { large += 1; }
    }
}

fn blink() on worker(count: 1) { desk.lamp.on.write(1); }

fn shine() on worker(count: 1) { // refused [race-possible]: two entries have the lamp
    desk.lamp.on.write(2);
}
```

```gabbro
// platform/bench.gab
use platform.pc;

interface Bench { declare lamp: party; }

declare bench: platform(like: pc, has: [.unaligned_access, .device_reads_quiet]);

implement Bench for bench { } // refused [role-unfilled]: the lamp of this board is missing
```

`capability-missing` stands where code asks for more than each listed target has: `needs .atomic_double;` in a module
for the board above, or a `lend` to a device that no unit stands before.

<!-- refusals -->
| Name | Refused | Usual repair |
|---|---|---|
| `syntax-error` | text that the grammar does not produce, or a function without its body; the report lists the tokens that could follow | write one of the tokens listed; often a `;` is missing before |
| `name-unknown` | a name that nothing in scope has, an attribute that section 3.2 or an item of `uses` that section 7.1 does not list; the report gives the nearest names | `use` the module, or one of the names given |
| `access-private` | a private declaration, method or field used in another module, or one of a dependency that its first module does not show; one in the types or the `requires` of a `pub` header | a `pub` function of that module, or `pub` at the field |
| `name-twice` | two declarations, or a field and a method, with one name; a module with the name of a dependency, or `std` or `gabbro`; two entities of a party whose full names have one hash (12.3); in stage M0.0a a name of a standard declaration | another name for the inner one, or for one of the two |
| `declaration-cycle` | modules, crates, constants or type names that need each other in a circle, a type that is a part of itself; the report prints the way round | a third module for what both need; `own[T]`, `handle[P]` or `item[T]` in the place of `T` |
| `name-ambiguous` | a call `x.f(a)` for which two interfaces, or a type and an interface, have an `f`; a module by a name that two modules have of which the file uses declarations | `I.f(&x, a)`; `use` of the one that is meant |
| `dyn-form` | `dyn I` for an interface whose functions use `Self` beside `self`, take `self` neither behind a borrow nor as `own[Self]`, or have parameters in brackets, or that has constants | a type parameter, `[T: I]`; an interface of its own for what serves behind `dyn` |
| `foreign-method` | a method declared outside the module of its type | a function with a parameter, or an interface of this module |
| `type-mismatch` | a value of another type than the place expects; one name after `else` for guards that fail in different ways; a slot or handle of another pool | convert (`as`, `convert`), lend (`&x`, `&mut x`) or read (`*x`) |
| `type-needed` | a literal, `.case` or generic argument whose type follows from nothing | `let x: T =`, or `f::[T](...)` |
| `argument-mismatch` | an argument that is missing, surplus, repeated or wrongly named; a part of a result under a name that is not its own | name the arguments and parts as the header does |
| `return-missing` | a function with a result whose end can be reached | a `return` on each way, or `assert false;` where none arrives |
| `assign-immutable` | a change of a name or place that is not `mut` | `let mut`, or `&mut` in the header |
| `attribute-impossible` | an attribute that the compiler cannot honour here | remove it, or do as the report says |
| `not-constant` | a run-time value or a `static` where section 5 asks for a constant, such as `[n]u8` or `when n > 4`; a vector of native length in a record, array, layout or static | `if`; memory of a run-time size from `memory.allocate_slice`; a `requires` in place of a range in a type; a fixed length, `vec[T, 16]` |
| `capability-missing` | use of an ability that the target or the enclosing condition does not provide, such as a `lend` that would have to copy, or rights that its translation cannot express | `needs c;`, or the code under `when target.has(c)` with an `else` |
| `role-unfilled` | a role of an interface that the platform description leaves out, fills twice or fills with another type; a party that is sent to or asked and has no carrier | fill the role in the `implement` of the description; `declare c: driver[carrier.Carrier[p]](...)` |
| `platform-fact-outside` | an address, port or line number outside a platform description | a role in the interface of the board, the number in its description |
| `not-in-model` | a form whose core extension does not exist | the form named in the report, until the extension exists |
| `overflow-possible` | `+ - * << as` whose result may not fit, or a shift by the width or more; the report gives operand values | a range in the type, a `requires`, a test before, or `+%`, `+\|`, `+?` |
| `division-by-zero` | a divisor that may be zero, or a quotient that does not fit | test the divisor, or `n: u32 in 1 ..= m` |
| `index-unproven` | an index that may lie outside; the report gives index and length | test it, `for i in 0 ..< xs.len`, or `xs.get(i)` |
| `length-mismatch` | a copy between parts whose lengths may differ, or another length behind a `&mut` at a return | `requires a.len == b.len`, or copy a part |
| `read-before-write` | a place read before it was written | write it on every way before |
| `large-copy` | an implicit copy of more than 64 bytes | a borrow, or `.copy()` |
| `value-unused` | a call whose result is not used, one of a function without code that has no `assert`, a statement that no way reaches, an expression that stands as a statement, `-> unit` in a header, a declared entity that nothing uses | use it, `let _ =`, or remove it |
| `match-inexact` | a `match` that omits a case, or has one twice, or a `_` for which nothing is left; a field of a case neither named nor covered by a `_` | each case and field once, or `_` for the rest |
| `case-code` | a union with codes whose cases have none, the same one or one that does not fit; one without codes in a layout | a type behind the name, `union Kind: u8 { ... }`, and a code for each case |
| `field-misplaced` | two fields that share bits, or one beyond the size of its layout | other places, a larger `@size`, or `@bank` for registers chosen by a mode |
| `invariant-broken` | an invariant that may not hold where the value becomes visible | change the fields that belong together before the value is passed on, lent whole or left |
| `clause-needed` | a private function or loop for which inference finds no sufficient clause; the span is the place for it | write the clause at the place shown; the candidates found are listed |
| `clause-form` | a clause outside the grammar of section 22.7; the span is the smallest expression that leaves it | name a part with `let`, or `check` |
| `clause-undecided` | a clause that was not decided within its effort or that of its function; one that takes facts of two kinds together, with the fact that was left out, or more of a product of two unknowns than section 22.7 knows | an `assert` of what is missing before it, a step of its own (7.2), or a larger `@clause_effort` |
| `check-impossible` | code, or a `check`, that uses what only clauses have or code cannot compute | a clause, or a condition over values |
| `check-limit` | more `check`s than the policy allows | raise `checks:`, or help the checker with an `assert` |
| `contract-missing` | a `pub` function that needs a clause it does not state, or any function that does more than its `uses` states | add the clause that the report prints |
| `contract-mismatch` | a function or implementation that does not conform to the contract of the type or interface | a weaker `requires`, a stronger `ensures`, fewer `uses` in the function, or another type |
| `interface-mixed` | an interface with roles and functions | two interfaces |
| `lock-order` | a lock taken against the declared order, a join under a lock that the joined entry takes, or entries that join each other in a circle; in a driver that the language calls under any lock, one of another level than `.interrupt` or a second one | take them in the order declared, or declare `after`; a message instead of a join; `locked[T, .interrupt]`, one at a time |
| `requires-unproven` | a call whose `requires` may be false | test before the call, or pass the condition on as an own `requires` |
| `ensures-unproven` | a return at which `ensures` may be false, or a body that may take more than its `costs` | an `assert` or `invariant` that shows it, or a larger bound |
| `assert-unproven` | an `assert` that is false for some values | an `if` where the data may be so; else an `assert` or `invariant` before it |
| `out-unwritten` | an `&out` parameter that is not written completely | write all of it, or `ensures written(x) == n` |
| `borrow-conflict` | a use of a place that is borrowed exclusively, or a change of one that is borrowed | end the first borrow before: use it earlier, name disjoint parts, or copy the value out |
| `source-missing` | a result that borrows from what the header does not name; a `&mut` result or a `&mut` parameter that takes up a borrow without a source; one whose result is `&mut` from a `&` argument that gives no exclusive right | `from a` at the result or the parameter, or a `&mut` parameter |
| `not-a-place` | `=` or a mutable borrow of an expression that is no place, often after a missing `;` | a name on the left side; look at the end of the line before |
| `borrow-escapes` | a borrow or a guard that may outlive its place or its section | return the owner or a copy, work inside the `with`, or start inside a `scope` |
| `kind-misplaced` | `&mut?` in a function whose parameters or whose result have none, or outside of a function | `&` or `&mut`; `&mut?` at the parameter that the result borrows from |
| `borrow-stored` | a borrow, a value that holds one, or a function of a loaded module, in a static or behind `own[dyn I]`; a borrow of a value put into the value itself | an owner, a handle, an item or an index |
| `used-after-move` | a use of a value that was moved or consumed | `&x` at the earlier call, or give the value back |
| `value-leaked` | a linear value that a path does not consume | consume it on that way: `free`, `take_back`, `wait`, or return it |
| `made-twice` | what stands once in a program made at a second place: a writer, a durable region, a handler of a line or exception, an implementation of an interface for a type | make it once; one handler that calls both; a type of its own around it |
| `place-named` | a pool, a device or a region that is assigned, exchanged or given behind `&mut` for a type parameter, alone or in a record | empty it by its own operations; keep it in an `optional` |
| `memory-kind` | a memory kind that the pages or the target cannot have; memory for a device, space or guest that is not whole pages | a loan for `.read_write`, no atomic in the type; `pages.allocate_slice` or `allocate_value` |
| `limit-exceeded` | an item that does not fit the format or place of its image, more or deeper generic instances than declared, a program of the first stage over its limit | another `base:` or place, a parameter of a type `dyn I`, a larger `instances:` |
| `no-measure` | a loop or recursion without a decreasing measure or bound; one that may run for ever, but under a guard | `decreases e`, or `bounded n` with an `else`; the loop outside, the guard in each pass |
| `stack-too-small` | an entry whose stack need exceeds its stack; a recursion whose measure has no limit; with `stack: 0` a recursion or a call through a value | no `stack:`, a larger one, `x.free_all()`, or a loop instead of the recursion |
| `failure-unhandled` | a call that can fail without `else` or `?`, also as a part of a larger expression with an `else`; a bounded loop whose bound may be used up, without `else`; an `else` that nothing can reach | `?`, or an `else`; none where nothing fails |
| `handler-falls-through` | a handler after `let` or an assignment, or the block of a `check`, that reaches its end | `return`, `break`, `continue`, or `else v` |
| `exit-impossible` | a `defer` block that leaves itself by `return`, `?`, `break` or `continue`; a pass of a loop `on` a pool that leaves the loop; a `?` in a hole of a text | a `let` before the text; a value that is set there and tested behind the block, for a pass a fold, `found \|= true;` |
| `loop-without-progress` | an endless loop with a pass that neither waits, asks nor synchronises | a wait with a deadline in each pass, or a bound |
| `passes-conflict` | two passes or lanes that may touch one place, one of them writing; the report gives both. A fold by a function whose values have two types | write only at the index of the pass, or fold (9.4); else section 19.8 |
| `entry-called` | an entry called like a function | `f.start(...)`, or a function that both call |
| `unshared-static` | a mutable static without a sharing type | `locked`, `atomic`, `per_context` or `published` around the type |
| `guard-twice` | a second right to this processor or context while one exists | hand the right on as a parameter, `q: &mut cpu.quiet` |
| `hold-too-long` | a lock held for more steps than allowed | copy out under the lock and work behind it, or a larger `hold_steps:` |
| `wait-misplaced` | a wait where none may be: for the outside under a lock, for a sleeping lock under a spinning one or with preemption off, inside a reader section, in an interrupt handler, or with a guard held across it that section 11.2 does not allow there | end the `with` before the wait, `lock_when`, or `wake` a thread that waits |
| `interrupt-deadlock` | a lock of thread level or the place of a `per_context` in an interrupt entry, or any but a `locked[T, .unmaskable]` in an unmaskable one, and `lock()` of one of these | `locked[T, .interrupt]`; `try_lock` of a `locked[T, .unmaskable]`; or hand the work to a thread |
| `order-invalid` | a memory order that the operation cannot have | the order named in the report |
| `atomic-width` | an atomic wider than the target accesses in one piece, or reached at another width too | a smaller type, or a lock |
| `order-missing` | a store into a register, or a return, that a store into memory of the device may overtake; a copy out of memory of a device that nothing orders after its stores | `loan.before_device()`, or a read of the device before the copy |
| `handover-conflict` | a handover by an atomic that is stored to or taken from without a `&mut` of its one end, an end made in a second place, or a set of places that can shrink | an end for each side, made with the structure; an exchange; a set that only grows |
| `race-possible` | a plain access to a place that another context may touch at the same time | a lock, an atomic, or one context that has it |
| `declaration-argument` | a `declare` with an unknown, missing or wrong argument, or a policy outside the program file; a flag that the crate file does not list; the text of a dependency that has not the hash of the lock file | the arguments of section 3.3 |
| `outside-type` | a type that crosses the boundary without fixed bytes, or comes in with invalid bit patterns | a layout with fixed places, `be[T]`, or `decode` |
| `approximate-result` | an answer of the third kind (`@outside`, no bound) in a deterministic program; a fold `on` a pool whose order counts, such as a sum of floats, written exact without a stated one | the exact function with its order stated, a form with an `@error` bound, or no `deterministic`; `on p, lanes(16)` |
| `deadline-missing` | a wait for the outside without deadline where one is needed | `until: t` |
| `shared-access` | a plain read of memory that another party can write, also by a function that takes it as `&T` | copy it first, `shared.copy_in`, and test the copy |
| `answer-stale` | a decision on an answer that is not the last one taken for its question | decide on the last answer |
| `key-misuse` | bytes for a key that were public before, a key used for another purpose, or tags made and verified in one context that is not declared for both sides | `generate`; a key of that purpose, derived for it; two contexts, or `both_sides: true` |
| `policy-missing` | what the program file has to say and does not: the faults for `protected`, a channel of section 13.1 that a target leaves open while the program has a label | the line that the report gives, `policy(faults: .single_bit)` or `policy(open_channel: ...)` |
| `flow-forbidden` | a value that reaches a lower level; the report lists the path | a channel of that level, or a declared `reveal` |
| `secret-timing` | a branch, index, bound, failure, division or operation of floats that depends on a secret; a reading of the clock in a domain above `.public` | `select`, `bits`, a loop over all elements; a `deadline` |
| `reveal-undeclared` | a `reveal` that no `declare` permits here | `declare r: reveal(...)` for this function |
| `crash-unsafe` | durable contents after some crash that may violate the invariant | persist the data before the word that makes it valid |
| `time-unproven` | a time limit, or the deadline of a handler, that does not follow from the rows of the target | a bound for each loop, less work, shorter holds of the locks it takes, a larger limit, or a `period:` at the lines above it |
| `budget-exceeded` | shares or memory of domains above what the platform or a stage has, or less memory than the arrays of a domain take | smaller shares, less memory, or the number that the message gives |
| `register-access` | an access that the type of the register does not allow, or that belongs to an operation of the language | the operation that the report names, section 17.1 |
| `device-unconfined` | a device with transfers that nothing confines; an address in a layout outside those that its declaration names | `transfers: .translated` behind a unit, or the layout named in `layouts:` |
| `suspend-with-live-device` | a suspend while a device value or lent page is held elsewhere | close the devices and take the loans back before |
| `rows-shared` | pages of two domains that are too close to resist disturbance | `pages.allocate_at(n, .rows_of(d))` |
| `kernel-form` | in a kernel an allocation, lock, clock, static, recursion or call through a value, a result or failure of its own, a change behind `&`, a size of subgroups that the group cannot have; a pass `on lanes` with an effect, a guard, a call through a value or an `atomic` | memory of the caller, `&mut`, `group.memory`, a loop with a bound; the effect before or behind the loop |
| `kernel-mismatch` | arguments of one kernel, or for one device, beside the code of another; stages, targets or state of a pipeline that do not fit | code and arguments of one kernel and one device; the type that the other stage names |
| `barrier-divergent` | a barrier or subgroup operation that not all its lanes reach together | the barrier outside the `if` |
<!-- end -->

# Appendix A: The first two stages

## A.1 Stage M0.0a

One entry on words, with arrays on the heap, loops with a measure, channels and questions. This section is complete:
tokens, grammar, decisions and core text. What the stage accepts, the full language accepts with the same meaning. What
the grammar derives and no rule here describes is refused [`not-in-model`]; what it does not derive [`syntax-error`]. A
text with several faults gets the name of one of them.

**Tokens.** The text is ASCII. A token is the longest of these at its place: `IDENT`, a letter, then letters, digits and
`_`; `INT`, decimal digits with single `_` between them, everywhere below `2^64` [`overflow-possible`]; the marks of the
grammar. The characters 9, 10, 13 and 32 separate tokens, and so does a comment, from `//` to the next character 10 or
the end of the text. No `IDENT` is one of the reserved words

```text
after as assert at backwards bounded break check const continue costs declare decreases defer dyn else ensures
exists fail false fn for folder forall from if implement in interface invariant layout lend let loop match mut needs on
out protocol pub record requires return static sum_of to true type uninit union use uses when while with
```

```ebnf m0a
file            = { declare_item } fn_item ;
declare_item    = "declare" IDENT ":" name_type [ "(" arguments ")" ] [ "to" expr ] ";" ;
fn_item         = "fn" IDENT "(" ")" "on" expr block ;
name_type       = IDENT [ "[" name_type { "," name_type } "]" ] ;
block           = "{" { statement } "}" ;
statement       = "let" [ "mut" ] IDENT [ ":" name_type ] "=" expr end
                | "return" ";" | "assert" expr ";"
                | "if" expr block [ "else" block ]
                | "while" expr { "invariant" expr } "decreases" expr block
                | expr ( "=" expr ";" | ";" ) ;
end             = ";" | "else" block ;
expr            = comparison { "&&" comparison } ;
comparison      = quantity [ ( "==" | "!=" | "<" | "<=" | ">" | ">=" ) quantity ] ;
quantity        = converted { times converted } { plus converted { times converted } } ;
converted       = postfix [ "as" name_type ] ;
times           = "*" | "/" | "%" | "*%" ;
plus            = "+" | "-" | "+%" | "-%" ;
postfix         = primary { "." IDENT | "(" [ arguments ] ")" | "[" expr "]" | "::" "[" name_type "]" } ;
primary         = IDENT | INT | "." IDENT | "(" expr ")" ;
arguments       = argument { "," argument } ;
argument        = [ IDENT ":" ] expr ;
```

**Declarations**, in any order, but the arguments of each in this one: one `d: domain(level: .public, memory: INT)`; at
least one `p: party(level: .public)`; any number of `c: channel[u64] to p` and `q: question[u64, u64] to p`. The entry
is `on start(domain: d)`. Every declared name is used [`value-unused`], so every program sends or asks.

**Names.** A declared name, and so the name of the entry, is known everywhere, a variable from the end of its `let` to
the end of the block that contains it, so not in the `else` block of its own `let`; elsewhere a name is refused
[`name-unknown`]. No name is given while it is known [`name-twice`], nor one of `i1` to `i128`, `u1` to `u128`,
`memory`, or the names of `core` [`name-twice`]:

<!-- core names -->
```text
Apart Busy Draining Empty ExecutableFormat Failed Fault Field GiB KiB LaneScope Malformed MiB NotStarted OutOfMemory
Outside Overflow Quarantined RegisterAccess Rejected ScanKind Sequence Spent Stale TiB Timeout Trigger Unsupported Usage
Walk accelerator align_of any_bits appender atomic atomic_word be bf16 bits_as block bool bytes_of caused_by channel
cleared common convert copied copying costs_of crate cursor deadline decode decode_mut device device_address device_part
domain drain driver durable either ended erase executable execution f16 f32 f64 f8 f8_wide fault_kind fields floating
flushed fma grid grid_id group group_id group_memory handle integer interrupt inverted isize key key_purpose lane
lane_id lent less_one level link lock_use locked memory messages never number offsets optional order outside_call own
pages party passes pending per_context per_cpu pipeline plain platform policy pool precision protected protection
provides published question rank readable register register_value register_word retired reveal right same_bits saturate
secret select session session_side signed_question size_of slot space started static_choice stored subgroup subgroup_id
system_register tag_context timing_channel traffic_keys unit units unwritten usize view wide wire workers wrap writer
zeroable
```
<!-- end -->

**Types.** A variable is a word of type `u64` or `usize`, an array or a pending answer. A *number* `e` is an `INT`, a
word variable, `a.len` of a living array, `(e)`, `e as u64`, `e as usize`, or `e op e` with an operator of `times` or
`plus`. It has a type of its own: none for `INT`; that of the variable; `usize` for `a.len`; that of `e` for `(e)`; `T`
for `e as T`; for `e op e` that of its sides, which are equal if both have one [`type-mismatch`]. Its place asks for a
type: the declared one; the one of the assigned variable; `u64` for a stored or sent word and a question; `usize` for a
length to allocate; none for an index, a measure, a comparison and a `let` without a type. A number with a type of its
own has the asked one, if any [`type-mismatch`]. One without gets the asked one; it is `usize` as an index and `u64` as
a measure, and refused elsewhere [`type-needed`]. The sides of a comparison follow the rule for `e op e`, and one of
them has a type [`type-needed`]. A *condition* is a comparison of two numbers, `c && c` or `(c)`; it stands for its list
of comparisons from left to right. A number is no condition [`type-mismatch`], a condition no number [`not-in-model`]; a
known name of another kind is [`type-mismatch`].

**Facts.** A *term* is `v + k`: `v` is a word variable, an `a.len`, a result or nothing, `k` an integer. A *fact* is `s
<= t + k`. For each `v`, `0 <= v` and `v <= 2^64 - 1` are facts. A fact *follows* if a sum of facts gives it (shortest
paths). To *drop* a `v` is to drop the facts that contain it; what follows from them without it stays. `s < t` is `s <=
t - 1`; `s == t` is both directions and follows if both follow; `s != t` follows if `s < t` or `t < s` follows, and
added it gives `s < t` if `s <= t` follows at that moment, else `t < s` if `t <= s` follows, else nothing, also not
later. If the facts of a place contradict each other (`v <= v - 1` follows), nothing reaches it: every decision about
facts and about `memory` succeeds, and an operator with a side that is no constant gives a new `v`, in a clause too.
Names, types, `mut`, which values live, and an operator between two constants are decided there as everywhere.

The term of `INT`, of a variable and of `a.len` is itself, that of `(e)` and `e as T` is that of `e`. For `e op e` with
terms `a` and `b`, let `a0`, `a1` be the smallest and largest value that follows for `a`, `b0`, `b1` for `b`, `d0`, `d1`
for `a - b`:

| Operator | Decided, else refused | Facts about the result `r` |
|---|---|---|
| `a + b` | `a1 + b1 < 2^64` [`overflow-possible`] | `a + b0 <= r`, `r <= a + b1`, `b + a0 <= r`, `r <= b + a1` |
| `a - b` | `b <= a` [`overflow-possible`] | `d0 <= r`, `r <= d1`, `a - b1 <= r`, `r <= a - b0` |
| `a * b` | `a1 * b1 < 2^64` [`overflow-possible`] | `a0 * b0 <= r`, `r <= a1 * b1`; `a <= r` if `b0 >= 1`; `b <= r` if `a0 >= 1` |
| `a / b` | `b0 >= 1` [`division-by-zero`] | `a0 / b1 <= r`, `r <= a1 / b0`, `r <= a` |
| `a % b` | `b0 >= 1` [`division-by-zero`] | `r <= a`, `r <= b - 1` |
| `a +% b`, `-%`, `*%` | nothing | those of `+`, `-`, `*` if their condition follows, else none |

The result is a new `v`, with three exceptions, where it is a term already known: two constants give a constant; `+`
with a constant on one side shifts the other side; `-` shifts by a constant right side, and gives a constant if both
sides have the same `v`. `+%`, `-%` and `*%` do likewise if their condition follows; if not, the result is a new `v`,
also for two constants.

**Clauses** are the conditions of `assert` and `invariant` and the operands of a measure. The table holds in them too,
but each number has to be a term already known, and a condition of the table that does not follow is [`not-in-model`].
So nothing in a clause wraps, and it means the same over words and over the integers of the full language.

**Where facts hold.** After `let x = e;` holds `x == e`. For `x = e;` a new `y` gets `y == e`, `x` is dropped, and `y`
becomes `x`; so after `x = x - 1;` everything known about `x` is known one lower. A loaded word and an answer have only
the two facts of every `v`. A comparison is decided with those to its left added, and all of them hold in the branch or
the body. If a condition is one comparison, its opposite holds in the `else` branch (a missing one is an empty block)
and after a loop, with the facts about the results in it, as if it were computed at that place. After an `if` whose
branches both reach the end a fact holds if it follows in both; if one ends, the facts of the other hold. A block *ends*
if its last statement is `return`, or an `if` whose two blocks end; a statement after such a one in the same block is
refused [`value-unused`].

**Loops.** The invariants are decided one after another before the loop, each then being a fact [`invariant-broken`].
Then all variables of outside that the body assigns, however deep, are dropped, and the invariants are added one after
another: for each the table is decided again with the facts of that moment, and only then is it a fact itself. These are
the facts at the start of each pass, where the loop condition is added, and after the loop. The measure is a difference
`a - b` if its outermost operator without parentheses and `as` is `-`, else a single `a`; only `a` and `b` are clauses,
the difference itself is never decided. Let `x` and `y` be the values of `a` and `b` at the start of the pass, after the
loop condition. At the end of the pass the invariants are decided again; then `a <= x - 1` for a single `a`, else `b <=
a`, `a <= x`, `y <= b`, and `a <= x - 1` or `y + 1 <= b` [`no-measure`]. These give `y <= x`, so nothing has to follow
about it at the start. All this is decided once for each *way* to the end of the body: if the last statement is an `if`,
each of its blocks that does not end gives its own ways, a missing one gives one, and their facts are not joined. If the
body ends, there is nothing to decide. The same arrays and pending answers live at the end of each way as at the start
[`used-after-move`].

**Limits.** A text keeps any number of values at once: what has no register of the processor has a word of memory, one
for each register of the text and one for each level at which operations are nested in it, where the left side waits for
the right; the header makes room for all of them (below). A core text has at most `2^24` characters, line ends included
[`limit-exceeded`], so that its code fits the machine; the same limit and name hold for the depth of the program, read
as a tree in which a statement holds those after it and a name its characters. An allocation stands outside loops
[`not-in-model`], so the number of its calls of the host is read off the text.

**Core text.** Registers are named `r0`, `r1`, ... in the order in which they first appear in the text. Each that holds
a number or a handle, so all but the `m` of a poll, is written before it is read, on every way through the text and also
straight on past every branch, loop and `stop`. Lines are separated by one character 10, with none after the last; every
`INT` is written in decimal without `_` and leading zeros. A word variable has a register, an array one for its handle
and one for its length, a pending answer one for its question. Every other letter of the tables and of the two rules
below is a new one each time its form is written; of a loop `g`, `x` and `y` are one each, while `r`, `m` and `k` are
new at each place and `r` also for each invariant there. `[e]` is the text of a number: the `INT`; the register of the
variable or the length; `[e]` for `(e)` and `e as T`; `([e] op [e])` with `+`, `-`, `*` for `+%`, `-%`, `*%`. The six
comparisons are `([e] = [f])`, `(([e] = [f]) = 0)`, `([e] < [f])`, `(([f] < [e]) = 0)` for `<=`, `([f] < [e])` for `>`,
`(([e] < [f]) = 0)` for `>=`. A condition is computed into a register `r` by *test* `r`: `r = [c]` for its first
comparison and, for each further one, `if r {`, `r = [c]`, `}`. So a comparison is computed only where those to its left
hold, as in the source; nothing divides by zero in a comparison that is not reached.

| Form | Decided, else refused | Core text |
|---|---|---|
| `let x = e;`, `let mut x: T = e;`, `x = e;` | types; for `x = e;` `x` is `mut` [`assign-immutable`] | `x = [e]` |
| `let x = a[e];`, also `let mut` and `: u64`, `x = a[e];` | `a` lives [`used-after-move`]; `e < a.len` [`index-unproven`]; the type is `u64` | `i = [e]`, `load x a i na 0 1` |
| `a[e] = f;` | the same; `a` is `mut` [`assign-immutable`] | `i = [e]`, `v = [f]`, `store a i v na 0 1` |
| `let a = memory.allocate_slice::[u64](e) else {..}`, also `let mut` | the largest lengths of the living arrays and of this one, each taken where the array was allocated, as at least 1 and in whole pages of the host (512 words each), sum to at most `memory / 8` [`budget-exceeded`]: the host gives away nothing smaller than a page; then `a.len == e` | `n = [e]`, `w = (n + (n = 0))`, `allocS a s w 0 0 0`, `f = (s = 0)`, `if f {`, block, `}` |
| `a.free();` | `a` lives; then it does not | `free a` |
| `c.send(e);` | | `v = [e]`, `z = C`, `send z v 0 C 0` |
| `let p = q.ask(e);`, not `let mut` | one place in the text for each `q`, outside loops [`not-in-model`] | `v = [e]`, `p = Q`, `send p v 0 Q 0`, `ask p`: who asks waits, so the question is sent before |
| `let x = p.poll(INT) else {..}`, also `let mut` and `: u64` | `INT` is not 0 [`requires-unproven`]; `p` lives; then it does not, also in the block | see below |
| `if c {..}`, `if c {..} else {..}` | if both blocks reach the end, the same values live [`value-leaked`] | *test* `r`, `if r {`, block, with `else` the line `} else {` and its block, `}` |
| `while c invariant.. decreases.. {..}` | see above | see below |
| `assert c;` | each comparison follows, then it is a fact [`assert-unproven`] | *test* `r`, `assert r` |
| `return;` | nothing lives [`value-leaked`] | `stop` |

The right side of `=` is exactly one of these forms; a read inside a larger number is [`not-in-model`], and so is
another type after `:` and another number of arguments; but `usize` for a loaded word or an answer is [`type-mismatch`].
A known name of another kind before `.` is [`type-mismatch`]. The block of an `else` after `let` ends
[`handler-falls-through`]; the forms with `else {..}` have one [`failure-unhandled`], the others none [`value-unused`].
An array or answer that a block made does not live at its end [`value-leaked`]. The last line of the text is always a
`stop`, also where the body of the entry ends in a `return` and has its own; if the body does not end, nothing lives
there [`value-leaked`].

- **Poll:** `n = INT`, `h = 0`, `g = 1`, `while g {`, `take m p`, `msgPresent h m`, `n = (n - 1)`, `g = ((h = 0) & (0
  < n))`, `}`, `f = (h = 0)`, `if f {`, block, `}`, `msgPayload x m`. It looks at most `INT` times, never again after
  it found the answer, and reads no clock.
- **Loop:** *test* `r`, `assert r` for each invariant; *test* `g` with the condition; `while g {`; `x = [a]`, `y = [b]`;
  the body; *test* `r`, `assert r` for each invariant; `m = (([a] < [b]) = 0)`, `assert m`, `k = (([a] - [b]) < (x -
  y))`, `assert k`; *test* `g`; `}`. For a single measure `y = [b]` is absent, and `k = ([a] < x)`, `assert k` stand in
  place of the four lines from `m` to `assert k`. After a body that ends only `}` follows.

**Header.** The text starts with these lines and has no blank ones. Parties are numbered `P` from 1 in the order of
their declarations, channels and questions together from 1 in theirs; `C` and `Q` are these numbers.

- `declare domain 0 0`, `declare level 0 0`, `declare memlimit 0 N`, which counts words: `N` is `memory / 8` and the
  whole pages that hold one word for each register of the text, `r0` to the last, and for each `(` of the most that are
  open at one place of it; an `N` above the words a host maps, `2^38`, is refused [`budget-exceeded`];
- `declare row R` for the hardware rows 3, 7, 9, 13, 18, 19, 21, 22, 24, 25, 26, 27, 31, 56; the model asks 9, 13, 21,
  22 and 56 of a program with a party, which every one here has: 56, that no access the program did not make changes a
  word of device memory, because the party may make such memory;
- for one party after the other `declare outside P 0`, `declare domain P P` and `declare confined P`; its memory counts
  in a domain of its own, not against the `memory` of the program;
- for each channel and question, in the order of their numbers `C`, `declare channel C P 0`: its messages go to party
  `P` and may be read at level 0, `.public`. That `P` answers is declared, not known: an answer is any word, whoever
  gave it;
- `declare sends 0` with all these numbers and `declare asks 0` with all `Q`, separated by spaces;
- `declare terminates 0`, if no line of context 0 takes a lock, so in no program that declares one, since `main` places
  the locks. Each loop has then a rank that no outside party can raise: a `while` its measure, a `poll` its looks;
- behind it `declare expected 0 B`, if besides the source has no `while` and `B` is below 2^64: `B` is `(2 * c + 1) * (l
  + 3)`, where `c` counts the lines a run of context 0 takes at most, a `poll` with all its looks, and `l` is the number
  of its instructions on the target. It bounds the steps on every machine.

No line gives the entry of context 0: its code begins behind the header, at the number of its lines.

The line after the header is an instruction, since contexts without an entry start there. The elaboration gives every
cell the layout "one word at each place", so the stage does not wait for X1, and its texts stay as they are with it. The
image owes the text, without any further refusal: a division whose divisor follows to be at least 1; `allocS` with a
size of at least 1, one call of the host for each, whose refusal, or a size beyond the address space, is `s = 0`; unused
arguments of a call of the host set to 0; all registers of the processor and its flags cleared by constants at every
entry, before anything depends on them, and after every `mac`, which this stage has none of.

In these examples `log` is a channel, `second` a question, `n` a word from outside, `i` a `mut` word equal to 0, and
`xs` a `mut` array of 8 words, freed at the end. The domain has 1024 words, two pages, of which `xs` takes one.

<!-- m0a -->
| Form | Accepted | Refused |
|---|---|---|
| `let` | `let mut a: u64 = 5;` | `let a = 5;` [`type-needed`] |
| type | `let a: usize = (xs.len);` | `let a: bool = 5;` [`not-in-model`] |
| type of `(e)` | `let a: u64 = (n) + (1 - 1);` | `let a: u64 = (xs.len);` [`type-mismatch`] |
| `=` | `i = n;` | `n = 1;` [`assign-immutable`] |
| `=` with the old value | `i = n; if i > 0 { i = i - 1; assert i < n; }` | `i = n; i = i - 1;` [`overflow-possible`] |
| `+` | `let a = n % 8 + 1;` | `let a = n + 1;` [`overflow-possible`] |
| `-` | `if i < n { let a = n - i; }` | `let a = i - n;` [`overflow-possible`] |
| `*` | `let a = (n % 8) * 9;` | `let a = n * 9;` [`overflow-possible`] |
| `*%` | `let a = n *% 9;` | `let a = n *% xs.len;` [`type-mismatch`] |
| `/`, `%` | `let a = 9 / (n % 8 + 1);` | `let a = 9 / n;` [`division-by-zero`] |
| `as` | `let a: usize = n as usize;` | `let a: usize = n;` [`type-mismatch`] |
| read | `let a = xs[n as usize % xs.len];` | `let a = xs[n];` [`index-unproven`] |
| write | `if n < 8 { xs[n] = 1; }` | `xs[xs.len] = 1;` [`index-unproven`] |
| allocate | `let ys = memory.allocate_slice::[u64](512) else { xs.free(); return; } ys.free();` | `let ys = memory.allocate_slice::[u64](513) else { xs.free(); return; } ys.free();` [`budget-exceeded 1536`] |
| `else` | `let ys = memory.allocate_slice::[u64](0) else { xs.free(); return; } ys.free();` | `let ys = memory.allocate_slice::[u64](1) else { i = 1; } ys.free();` [`handler-falls-through`] |
| free | `if n == 0 { xs.free(); return; }` | `xs.free();` [`used-after-move`] |
| send | `log.send(xs.len as u64);` | `log.send(xs.len);` [`type-mismatch`] |
| ask | `let p = second.ask(n); let a = p.poll(9) else { xs.free(); return; }` | `let p = second.ask(n);` [`value-leaked`] |
| ask, `mut` | `let p = second.ask(n); let mut a = p.poll(9) else { xs.free(); return; }` | `let mut p = second.ask(n); let a = p.poll(9) else { xs.free(); return; }` [`not-in-model`] |
| poll | `let p = second.ask(1); let mut a = p.poll(1) else { xs.free(); return; } a = 0;` | `let p = second.ask(1); let a = p.poll(9);` [`failure-unhandled`] |
| name | `if i < n { let a = n; i = a; }` | `if i < n { let a = n; } i = a;` [`name-unknown`] |
| `a.len` | `let a = xs.len;` | `let mut ys = memory.allocate_slice::[u64](8) else { xs.free(); return; } ys.free(); let a = ys.len;` [`used-after-move`] |
| `if` | `if n < 8 && xs.len == 8 { i = n; } else { i = 8; } assert i <= 8;` | `if n { i = 1; }` [`type-mismatch`] |
| `while` | `while i < 8 invariant i <= 8 decreases 8 - i { xs[i] = i; i = i + 1; } assert i == 8;` | `while i < n decreases n - i { xs[0] = i; }` [`no-measure`] |
| `invariant` | `while i < n invariant i <= n decreases n - i { i = i + 1; }` | `while i < 8 invariant i < 8 decreases 8 - i { i = i + 1; }` [`invariant-broken`] |
| `invariant` decided again | `while i < 8 invariant i <= 8 invariant i + 1 <= 9 decreases 8 - i { i = i + 1; }` | `while i < 8 invariant i + 1 <= 9 decreases 8 - i { i = i + 1; }` [`not-in-model`] |
| `assert` | `assert i < xs.len as u64;` | `assert n < 8;` [`assert-unproven`] |
| `&&` | `if n > 0 && 8 / n > 1 { i = 8 / n; }` | `if 8 / n > 1 && n > 0 { i = 1; }` [`division-by-zero`] |
| `(c)` | `if (i < n) && (n < 9 && n != 3) { i = n; }` | `if (n) { i = n; }` [`type-mismatch`] |
| literal | `let a = 5 as u64; if a < 2 * 3 { i = xs[7]; }` | `if 3 < 4 { i = 1; }` [`type-needed`] |
| clause | `assert n >= i && i <= 8 * 2;` | `assert i * n == 0;` [`not-in-model`] |
| `return` | `if n > 8 { xs.free(); return; }` | `if n > 8 { return; }` [`value-leaked`] |
| number of looks | `let p = second.ask(1); let a = p.poll(9) else { xs.free(); return; }` | `let p = second.ask(1); let a = p.poll(0) else { xs.free(); return; }` [`requires-unproven`] |
| memory, unreached | `if 1 as u64 > 2 { let ys = memory.allocate_slice::[u64](999) else { xs.free(); return; } ys.free(); }` | `if 2 as u64 > 1 { let ys = memory.allocate_slice::[u64](999) else { xs.free(); return; } ys.free(); }` [`budget-exceeded 1536`] |
| unreached | `if 1 as u64 > 2 { i = n * n; }` | `if 1 as u64 > 2 { xs.free(); }` [`value-leaked`] |
| constants, unreached | `if 1 as u64 > 2 { i = 1 -% 2; }` | `if 1 as u64 > 2 { i = 1 - 2; }` [`overflow-possible`] |
| measure | `while i < 8 decreases (8 - i) as u64 { i = i + 1; }` | `while i < 8 decreases i { i = i + 1; }` [`no-measure`] |
| operands of a measure | `while i < 8 decreases n - i { if n < 9 { xs.free(); return; } i = i + 1; }` | `while i < 8 decreases n * i - i { i = i + 1; }` [`not-in-model`] |
| after a loop | `while i < (n % 8 + 4) / 2 invariant i <= 5 decreases 5 - i { i = i + 1; } assert i >= 2;` | `while i < (n % 8 + 4) / 2 invariant i <= 5 decreases 5 - i { i = i + 1; } assert i >= 3;` [`assert-unproven`] |
| kind of a name | `log.send(1);` | `let a = log.ask(1);` [`type-mismatch`] |
| name of `core` | `let bound = n;` | `let level = n;` [`name-twice`] |
| place of an allocation | `if n > 8 { let ys = memory.allocate_slice::[u64](1) else { xs.free(); return; } ys.free(); }` | `while i < 8 decreases 8 - i { let ys = memory.allocate_slice::[u64](1) else { xs.free(); return; } ys.free(); i = i + 1; }` [`not-in-model`] |
| end | `if n > 8 { i = 1; }` | `if n > 8 { xs.free(); return; i = 1; }` [`value-unused`] |
| ways | `let mut a: u64 = 8; while i < a decreases a - i { if n > a { i = i + 1; } else { a = a - 1; } }` | `let mut a: u64 = 8; while i < a decreases a - i { if n > a { i = i + 1; } else { a = i; i = 0; } }` [`no-measure`] |
<!-- end -->

A program of the stage. Its text has 84 lines; the header (left, then middle) and the lines of the loop:

```gabbro m0a
declare app: domain(level: .public, memory: 8192);
declare peer: party(level: .public);
declare results: channel[u64] to peer;
declare next_size: question[u64, u64] to peer;

fn main() on start(domain: app) {
    let request = next_size.ask(0);
    let size = request.poll(1000) else { return; }
    let count = size % 64 + 1;
    let mut squares = memory.allocate_slice::[u64](count as usize) else {
        results.send(0);
        return;
    }
    let mut i: u64 = 0;
    while i < count invariant i <= count invariant count <= 64 decreases count - i {
        squares[i] = i * i;
        i = i + 1;
    }
    let last = squares[count - 1];
    results.send(last);
    squares.free();
}
```

```text
declare domain 0 0       declare row 25         declare terminates 0      r16 = (r16 + 1)
declare level 0 0        declare row 26         r17 = ((r8 < r16) = 0)    r24 = ((r8 < r16) = 0)
declare memlimit 0 1536  declare row 27         assert r17                assert r24
declare row 3            declare row 31         r18 = ((64 < r8) = 0)     r25 = ((64 < r8) = 0)
declare row 7            declare row 56         assert r18                assert r25
declare row 9            declare outside 1 0    r19 = (r16 < r8)          r26 = ((r8 < r16) = 0)
declare row 13           declare domain 1 1     while r19 {               assert r26
declare row 18           declare confined 1     r20 = r8                  r27 = ((r8 - r16) < (r20 - r21))
declare row 19           declare channel 1 1 0  r21 = r16                 assert r27
declare row 21           declare channel 2 1 0  r22 = r16                 r19 = (r16 < r8)
declare row 22           declare sends 0 1 2    r23 = (r16 * r16)         }
declare row 24           declare asks 0 2       store r11 r22 r23 na 0 1
```

## A.2 Stage M0.0b

The grammar of M0.0a with these additions and replacements, and the rules and images (section 23) of the full language.
Of the steps of the reference machine only `pick`, `mark` and `require` have no form in this stage.

```ebnf m0b
file            = { declare_item | const_item | layout_item | record_item | static_item | fn_item } ;
const_item      = "const" IDENT ":" name_type "=" INT ";" ;
layout_item     = "layout" IDENT "{" { IDENT ":" name_type "at" INT ";" } "}" ;
record_item     = "record" IDENT "{" { "invariant" expr ";" | IDENT ":" name_type ";" } "}" ;
static_item     = "static" IDENT ":" name_type [ "after" IDENT { "," IDENT } ] "=" expr ";" ;
fn_item         = "fn" IDENT "(" [ IDENT ":" param_type { "," IDENT ":" param_type } ] ")" [ "->" name_type ]
                  [ "on" expr ] block ;
param_type      = [ "&" [ "mut" ] ] name_type ;
name_type       = IDENT { "." IDENT } [ "[" type_arg { "," type_arg } "]" ] ;
type_arg        = name_type | INT | "." IDENT ;
statement       = "let" [ "mut" ] IDENT [ ":" name_type ] "=" expr end
                | "return" [ expr ] ";" | "assert" expr ";"
                | "if" expr block [ "else" block ]
                | "while" expr [ "bounded" expr ] { "invariant" expr } [ "decreases" expr ] block [ "else" block ]
                | "with" IDENT "=" expr block
                | expr ( "=" expr ";" | end ) ;
end             = ";" | "else" [ IDENT ] block ;
expr            = conjunction [ "==>" expr ] ;
conjunction     = comparison { "&&" comparison } ;
quantity        = converted ( "&" converted | "|" converted
                | { times converted } { plus converted { times converted } } ) ;
converted       = unary [ "as" name_type ] ;
unary           = "&" [ "mut" ] unary | "lend" unary "to" unary "for" [ "." ] IDENT | postfix ;
postfix         = primary { "." IDENT | "(" [ arguments ] ")" | "[" expr "]" | "::" "[" type_arg "]" } ;
primary         = IDENT | INT | "." IDENT | "true" | "false" | "(" expr ")" ;
```

This stage has no platform descriptions: a device is declared in the root module without an address, and the start of
the program supplies its window. `on worker` and `on start` have no `stack:`; the stage has no calls that need one.
