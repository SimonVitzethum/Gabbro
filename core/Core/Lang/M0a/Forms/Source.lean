module

public import Core.Lang.M0a.Forms.Flags

/-
  The thin forms in the source: statements and declarations. All statements have one shape, `Body.more`: names, numbers,
  a block, the block after `else`, and the statements after it; the constructor says which names and numbers it takes.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

/-- The memory orders. -/
inductive MemOrder where
  | relaxed | acquire | release | acquireRelease | sequential
  deriving DecidableEq, Repr

/-- The statements of the thin forms, with their names and numbers in the order of the text. -/
inductive Form where
  /-- `let j = f.start() else {e}`: names `j f`. `e` runs where no thread started. -/
  | start
  /-- `j.wait();`: name `j`. -/
  | wait
  /-- `j.stop();`: name `j`. -/
  | stop
  /-- `let x = p.wait_endless();`: names `x p`. It is asked twice, under two numbers: one look at the answer to
      the first, then a wait for the answer to the second alone (a question asked again shows its old answer). -/
  | await
  /-- `with g = x.lock() {b}`: names `g x`. -/
  | lock
  /-- `let y = x.load(o);`: names `y x`. -/
  | atomicLoad (o : MemOrder)
  /-- `x.store(v, o);`: name `x`, number `v`. -/
  | atomicStore (o : MemOrder)
  /-- `let y = x.swap(v, o);`: names `y x`, number `v`. -/
  | atomicSwap (o : MemOrder)
  /-- `fence(o);` -/
  | fence (o : MemOrder)
  /-- `with l = lend x to y for .write {b} else {e}`: names `l x y`; `.read` without `write`. -/
  | lend (write : Bool)
  /-- `x.revoke();`: name `x`. -/
  | revoke
  /-- `x.persist(i);`: name `x`, number `i`. -/
  | persist
  /-- `let y = r.open(a == b) else {e}`: names `y r a b`. The comparison takes the same time for all values. -/
  | openEqual
  /-- `let y = k.mac(v);`: names `y k`, number `v`. -/
  | mac
  /-- `k.seal(n, v);`: name `k`, numbers `n`, never used before under `k`, and `v`. -/
  | seal
  /-- `x.erase();`: name `x`. -/
  | erase
  /-- `d.enter();`: name `d`, a domain. -/
  | enter
  /-- `flush();`: the end of a slot of time. -/
  | flush
  /-- `let t = clock();`: name `t`. -/
  | clock
  deriving DecidableEq, Repr

/-- The thin form a statement belongs to. -/
def Form.thin : Form → Thin
  | .start | .wait | .stop => .contexts
  | .await => .waiting
  | .lock => .locks
  | .atomicLoad _ | .atomicStore _ | .atomicSwap _ | .fence _ => .atomics
  | .lend _ | .revoke => .windows
  | .persist => .durable
  | .openEqual => .secrets
  | .mac | .seal | .erase => .keys
  | .enter | .flush => .domains
  | .clock => .time

/-- The stage has the statement. -/
def Form.on (f : Form) : Bool := f.thin.on

theorem Form.on_cases {f : Form} (h : f.on = true) : f = .start ∨ f = .wait ∨ f = .stop ∨ f = .lock := by
  cases f with
  | start => exact .inl rfl
  | wait => exact .inr (.inl rfl)
  | stop => exact .inr (.inr (.inl rfl))
  | lock => exact .inr (.inr (.inr rfl))
  | _ => cases h

/-- The declarations of the thin forms, with their names and numbers in the order of the text. -/
inductive ItemKind where
  /-- `fn f() on worker(domain: d, count: n) {b}`: names `f d`, number `n`. -/
  | worker
  /-- `static x: locked[u64] after y, .. = v;`: names `x y ..`, number `v`; so for the next three. -/
  | locked
  | atomic
  | durable
  | plain
  /-- `declare k: key;`: name `k`. -/
  | key
  /-- `declare r: reveal(from: d, count: n);`: names `r d`, number `n`. -/
  | reveal
  /-- `declare q: question(..., random: true, guess: p / r);`: name `q`, numbers `p r`. -/
  | guess
  /-- `declare q: question(..., privacy: p / r);`: name `q`, numbers `p r`. -/
  | privacy
  /-- `declare d: domain(level: .secret, memory: 8 * n);`: name `d`, number `n`, in words. -/
  | secret
  /-- `declare d: domain(isolated: true, memory: 8 * n);`: name `d`, number `n`, in words. -/
  | isolated
  /-- `declare s: session(...) to p;`: names `s p`, numbers the steps of the protocol, three for each. -/
  | session
  /-- `declare f: terminates;`: name `f`. -/
  | terminates
  /-- `declare f: ends(n, p, r);`: name `f`, numbers `n p r`. -/
  | ends
  /-- `declare f: expected(n);`: name `f`, number `n`. -/
  | expected
  /-- `declare d: share(n);`: name `d`, number `n`. -/
  | share
  /-- `declare d: budget(n);`: name `d`, number `n`. -/
  | budget
  /-- `declare p: deterministic;`: name `p`, that of the entry. -/
  | deterministic
  /-- `declare p: faults(n);`: name `p`, that of the entry, number `n`. -/
  | faults
  /-- `declare r: policy(open_channels: [.clock_frequency]);`: name `r`, number zero; one for the channel
      `.instruction_time`, which opens the frequency too: what shows in cycles shows in seconds. -/
  | openChannels
  deriving DecidableEq, Repr

/-- The thin form a declaration belongs to. -/
def ItemKind.thin : ItemKind → Thin
  | .worker => .contexts
  | .locked => .locks
  | .atomic => .atomics
  | .durable => .durable
  | .plain => .order
  | .key => .keys
  | .reveal | .guess | .privacy | .secret | .openChannels => .secrets
  | .isolated => .domains
  | .session => .sessions
  | .terminates | .ends | .expected | .share | .budget | .deterministic | .faults => .bounds

/-- The stage has the declaration. -/
def ItemKind.on (k : ItemKind) : Bool := k.thin.on

end Gabbro.Core.Lang.M0a
