module

public import Core.Lang.M0a.Code
public import Core.Lang.M0a.Syntax

/-
  The translation of a program into core text, one rule a form. Registers are numbered in the order in which they first
  appear in the text; `n` is the next free number throughout.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The registers of a variable: a word, the handle and the length of an array, the question of an answer, or the
    number of a context. -/
inductive Home where
  | word (r : Nat)
  | arr (h n : Nat)
  | ans (q : Nat)
  /-- The number of a context that was started. -/
  | ctx (r : Nat)
  /-- The guard of a lock that is held: handle register `l` names its place. -/
  | cell (l : Nat)
  deriving DecidableEq

/-- The variables with their registers, from the last to the first. -/
abbrev Homes := List (Name × Home)

/-- The variable `x`. -/
def Homes.find (vs : Homes) (x : Name) : Option Home := (List.find? (fun v => v.1 == x) vs).map Prod.snd
/-- The register of the word `x`. -/
def Homes.word (vs : Homes) (x : Name) : Nat := match vs.find x with | some (.word r) => r | _ => 0
/-- The register of the handle of `a`. -/
def Homes.handle (vs : Homes) (a : Name) : Nat := match vs.find a with | some (.arr h _) => h | _ => 0
/-- The register of the length of `a`. -/
def Homes.len (vs : Homes) (a : Name) : Nat := match vs.find a with | some (.arr _ n) => n | _ => 0
/-- The register of the question of `p`. -/
def Homes.quest (vs : Homes) (p : Name) : Nat := match vs.find p with | some (.ans q) => q | _ => 0

/-- The register of the number of the context `j`. -/
def Homes.context (vs : Homes) (j : Name) : Nat := match vs.find j with | some (.ctx r) => r | _ => 0

/-- The operation of the core text an operator is. -/
def Op.arith : Op → ArithOp
  | .add | .addW => .add
  | .sub | .subW => .sub
  | .mul | .mulW => .mul
  | .div => .div
  | .mod => .mod

/-- The text of a number. -/
def Num.low (vs : Homes) : Num → KExpr
  | .lit n => .lit n
  | .var x => .reg (vs.word x)
  | .len a => .reg (vs.len a)
  | .paren e => e.low vs
  | .cast e _ => e.low vs
  | .bin o a b => .bin o.arith (a.low vs) (b.low vs)

/-- `(e = 0)`. -/
def KExpr.isZero (e : KExpr) : KExpr := .bin .eq e (.lit 0)

/-- The text of a comparison. -/
def Cmp.low (vs : Homes) (c : Cmp) : KExpr :=
  let e := c.a.low vs
  let f := c.b.low vs
  match c.op with
  | .eq => .bin .eq e f
  | .ne => (KExpr.bin .eq e f).isZero
  | .lt => .bin .lt e f
  | .le => (KExpr.bin .lt f e).isZero
  | .gt => .bin .lt f e
  | .ge => (KExpr.bin .lt e f).isZero

/-- The further comparisons of a condition, each computed only where those before it hold. -/
def testMore (vs : Homes) (r : Nat) (k : KCode) : List Cmp → KCode
  | [] => k
  | c :: cs => .cond r (.set r (c.low vs) .done) (testMore vs r k cs)

/-- *test* `r`: the condition computed into `r`, then `k`. -/
def Cond.test (vs : Homes) (r : Nat) (c : Cond) (k : KCode) : KCode :=
  .set r (c.first.low vs) (testMore vs r k c.more)

/-- *test* `r`, `assert r` for each clause, with registers from `n` on, then `k`. -/
def assertAll (vs : Homes) : Nat → List Cond → KCode → KCode
  | _, [], k => k
  | n, c :: cs, k => c.test vs n (.atom (.assert n) (assertAll vs (n + 1) cs k))

/-- The registers of the end of a pass after those of the invariants, for a difference and for a single number. -/
def Num.measureRegs (m : Num) : Nat := match m.measure.2 with | some _ => 2 | none => 1

/-- The lines that check the measure at the end of a pass, with registers from `n` on; `x` and `x + 1` hold its sides
    at the start of the pass. -/
def measureEnd (vs : Homes) (m : Num) (x n : Nat) (k : KCode) : KCode :=
  let a := m.measure.1.low vs
  match m.measure.2 with
  | none => .set n (.bin .lt a (.reg x)) (.atom (.assert n) k)
  | some b =>
    .set n (KExpr.bin .lt a (b.low vs)).isZero (.atom (.assert n)
      (.set (n + 1) (.bin .lt (.bin .sub a (b.low vs)) (.bin .sub (.reg x) (.reg (x + 1))))
        (.atom (.assert (n + 1)) k)))

/-- The lines that keep the measure at the start of a pass in `x` and `x + 1`. -/
def measureStart (vs : Homes) (m : Num) (x : Nat) (k : KCode) : KCode :=
  .set x (m.measure.1.low vs) (match m.measure.2 with
    | none => k
    | some b => .set (x + 1) (b.low vs) k)

/-- The lines that look for the answer to the question in `p` at most `i` times, with registers from `n` on: `n` the
    looks left, `n + 1` whether it was found, `n + 2` whether to go on, `n + 3` the answer. -/
def looks (i p n : Nat) (k : KCode) : KCode :=
  .set n (.lit i) (.set (n + 1) (.lit 0) (.set (n + 2) (.lit 1) (.loop (n + 2)
    (.atom (.take (n + 3) p) (.atom (.present (n + 1) (n + 3)) (.set n (.bin .sub (.reg n) (.lit 1))
      (.set (n + 2) (.bin .land (KExpr.reg (n + 1)).isZero (.bin .lt (.lit 0) (.reg n))) .done))))
    k)))

theorem Form.start_spawn (h : Form.start.on = true) (s c d : Nat) : (Extra.spawn s c d).on = true :=
  Bool.and_eq_true_iff.mpr ⟨h, rfl⟩

theorem Form.wait_join (h : Form.wait.on = true) (c : Nat) : (Extra.join c).on = true :=
  Bool.and_eq_true_iff.mpr ⟨h, rfl⟩

/-- The answer in `y`, or `2 ^ 64 - 4` where `h` says that there is none. -/
def KExpr.answer (h y : Nat) : KExpr :=
  .bin .add (.bin .mul (.bin .sub (.reg h) (.lit 1)) (.lit 4)) (.reg y)

/-- The lines that wait for the answer to question `q`, with registers from `n` on: `n` holds the question and then its
    answer, `n + 1` the word of it, `n + 2` whether it came, and `n + 3` the word, or `2 ^ 64 - 4` where none came. That
    a signal ended the wait and that the outside answered this number are the same to the program. -/
def waitOnce (q n : Nat) (k : KCode) : KCode :=
  .set n (.lit q) (.atom (.take n n) (.atom (.payload (n + 1) n) (.atom (.present (n + 2) n)
    (.set (n + 3) (KExpr.answer (n + 2) (n + 1)) k))))

/-- The lines that send `v` as question `q`, wait for the answer, and leave its word in `n + 3`, with registers from `n`
    on. Where a signal ended the wait, or the word is the one a signal leaves, they send question `q'` and look until
    its answer is there: a question is asked once, so no old answer is taken for a new one. -/
def awaits (q q' v n : Nat) (k : KCode) : KCode :=
  .set (n + 4) (.lit q) (.atom (.send (n + 4) v q) (.atom (.ask (n + 4)) (waitOnce q n
    (.set (n + 4) (.bin .eq (.reg (n + 3)) (.lit (2 ^ 64 - 4))) (.cond (n + 4)
      (.set (n + 5) (.lit q') (.atom (.send (n + 5) v q') (.atom (.ask (n + 5)) (.loop (n + 4)
        (.atom (.take (n + 6) (n + 5)) (.atom (.present (n + 7) (n + 6)) (.set (n + 4) (KExpr.reg (n + 7)).isZero
          (.cond (n + 7) (.atom (.payload (n + 3) (n + 6)) .done) .done)))) .done))))
      k)))))

/-- The lines that hand the places of the locks to the context whose number register `n` holds. -/
def shareAll (n : Nat) : List Nat → KCode
  | [] => .done
  | l :: ls => .atom (.more (.share l n) rfl) (shareAll n ls)

/-- The lines that start context `c`, whose number register `n` holds, with whether it runs in `n + 1`. A context that
    gets places of locks waits at the gate, lock `0`, until it has them. -/
def spawnLines (num : Numbers) (c n : Nat) (h : (Extra.spawn (n + 1) n 0).on = true) (k : KCode) : KCode :=
  match num.gifts c with
  | [] => .atom (.more (.spawn (n + 1) n 0) h) k
  | l :: ls => .atom (.more (.lock 0 0) rfl) (.atom (.more (.spawn (n + 1) n 0) h)
      (.cond (n + 1) (shareAll n (l :: ls).reverse) (.atom (.more (.unlock 0) rfl) k)))

/-- The lines that give up the places of the locks, then `k`. -/
def dropAll : List Nat → KCode → KCode
  | [], k => k
  | l :: ls, k => .atom (.more (.lock l l) rfl) (.atom (.free l) (.atom (.more (.unlock l) rfl) (dropAll ls k)))

/-- The lines that give the handles of the places of the locks back to the context whose number register `n` holds,
    then `k`. -/
def giveAll (n : Nat) : List Nat → KCode → KCode
  | [], k => k
  | l :: ls, k => .atom (.more (.grant l n) rfl) (giveAll n ls k)

/-- The lines with which a context ends. Context `0` gets the handles back; its number comes into register `n`. -/
def Numbers.close (num : Numbers) (n : Nat) : KCode :=
  dropAll num.drops (match num.backs with
    | [] => .atom .stop .done
    | l :: ls => .set n (.lit 0) (giveAll n (l :: ls) (.atom .stop .done)))

/-- The next free register after the lines of the end. -/
def Numbers.past (num : Numbers) (n : Nat) : Nat := match num.backs with
  | [] => n
  | _ => n + 1

/-- The lines of a block and the next free register after it. `num` gives the number of a channel or question, of
    the context a handle stands for, and of a lock, which is its place in the order of locks and its handle register
    too. Of a start, register `n` holds the number of the context, `n + 1` whether it runs, and `n + 2` whether it does
    not. Of a lock, `n` holds the index of its word, `n + 1` the word, as long as the lock is held. -/
def Body.low (num : Numbers) : Body → Homes → Nat → KCode × Nat
  | .done, _, n => (.done, n)
  | .ret, _, n => (num.close n, num.past n)
  | .letNum x _ _ e k, vs, n =>
    let r := k.low num ((x, .word n) :: vs) (n + 1)
    (.set n (e.low vs) r.1, r.2)
  | .setNum x e k, vs, n =>
    let r := k.low num vs n
    (.set (vs.word x) (e.low vs) r.1, r.2)
  | .letLoad x _ a e k, vs, n =>
    let r := k.low num ((x, .word (n + 1)) :: vs) (n + 2)
    (.set n (e.low vs) (.atom (.load (n + 1) (vs.handle a) n) r.1), r.2)
  | .setLoad x a e k, vs, n =>
    let r := k.low num vs (n + 1)
    (.set n (e.low vs) (.atom (.load (vs.word x) (vs.handle a) n) r.1), r.2)
  | .store a e f k, vs, n =>
    let r := k.low num vs (n + 2)
    (.set n (e.low vs) (.set (n + 1) (f.low vs) (.atom (.store (vs.handle a) n (n + 1)) r.1)), r.2)
  | .alloc a _ e h k, vs, n =>
    let s := h.low num vs (n + 5)
    let r := k.low num ((a, .arr (n + 2) n) :: vs) s.2
    (.set n (e.low vs) (.set (n + 1) (.bin .add (.reg n) (KExpr.reg n).isZero)
      (.atom (.allocS (n + 2) (n + 3) (n + 1)) (.set (n + 4) (KExpr.reg (n + 3)).isZero
        (.cond (n + 4) s.1 r.1)))), r.2)
  | .free a k, vs, n =>
    let r := k.low num vs n
    (.atom (.free (vs.handle a)) r.1, r.2)
  | .send c e k, vs, n =>
    let r := k.low num vs (n + 2)
    (.set n (e.low vs) (.set (n + 1) (.lit (num c)) (.atom (.send (n + 1) n (num c)) r.1)), r.2)
  | .ask p q e k, vs, n =>
    let r := k.low num ((p, .ans (n + 1)) :: vs) (n + 2)
    (.set n (e.low vs) (.set (n + 1) (.lit (num q)) (.atom (.send (n + 1) n (num q)) (.atom (.ask (n + 1)) r.1))),
      r.2)
  | .poll x _ p i h k, vs, n =>
    let s := h.low num vs (n + 5)
    let r := k.low num ((x, .word s.2) :: vs) (s.2 + 1)
    (looks i (vs.quest p) n (.set (n + 4) (KExpr.reg (n + 1)).isZero
      (.cond (n + 4) s.1 (.atom (.payload s.2 (n + 3)) r.1))), r.2)
  | .ite c t k, vs, n =>
    let s := t.low num vs (n + 1)
    let r := k.low num vs s.2
    (c.test vs n (.cond n s.1 r.1), r.2)
  | .alt c t e k, vs, n =>
    let s := t.low num vs (n + 1)
    let u := e.low num vs s.2
    let r := k.low num vs u.2
    (c.test vs n (.alt n s.1 u.1 r.1), r.2)
  | .loop c invs m b k, vs, n =>
    let g := n + invs.length
    let s := b.low num vs (g + 1 + m.measureRegs)
    let i := s.2 + invs.length
    let tail := if b.ends then (KCode.done, s.2) else
      (assertAll vs s.2 invs (measureEnd vs m (g + 1) i (c.test vs g .done)), i + m.measureRegs)
    let r := k.low num vs tail.2
    (assertAll vs n invs (c.test vs g (.loop g (measureStart vs m (g + 1) (s.1.app tail.1)) r.1)), r.2)
  | .assert c k, vs, n =>
    let r := k.low num vs (n + 1)
    (c.test vs n (.atom (.assert n) r.1), r.2)
  | .more f h xs _ b e k, vs, n => match f, xs, h with
    | .start, [j, _], h =>
      let s := e.low num vs (n + 3)
      let r := k.low num ((j, .ctx n) :: vs) s.2
      (.set n (.lit (num j)) (spawnLines num (num j) n (Form.start_spawn h _ _ _)
        (.set (n + 2) (KExpr.reg (n + 1)).isZero (.cond (n + 2) s.1 r.1))), r.2)
    | .wait, [j], h =>
      let r := k.low num vs n
      (.atom (.more (.join (vs.context j)) (Form.wait_join h _)) r.1, r.2)
    | .lock, [z, x], _ =>
      let s := b.low num ((guarded z, .word (n + 1)) :: (z, .cell (num x)) :: vs) (n + 2)
      let r := k.low num vs (s.2 + 1)
      (.atom (.more (.lock (num x) (num x)) rfl) (.set n (.lit 0) (.atom (.load (n + 1) (num x) n) (s.1.app
        (.set s.2 (.lit 0) (.atom (.store (num x) s.2 (n + 1)) (.atom (.more (.unlock (num x)) rfl) r.1)))))), r.2)
    | _, _, _ => (.atom .stop .done, n)

/-- The number of the first context the entry starts: those of the parties come before it. -/
def Prog.firstStarted (p : Prog) : Nat := p.parties.length + 1

/-- The number of a channel or question: its place among them, from 1. The number of a lock: its place among them, from
    1. The number of the context a handle of the entry stands for: its place among the starts of the entry, after the
    parties. -/
def Prog.numberOf (p : Prog) (x : Name) : Nat :=
  if (p.links.map Link.name).contains x then (p.links.map Link.name).findIdx (· == x) + 1
  else match p.latches.find? fun l => l.1.name == x with
    | some l => l.2
    | none => p.firstStarted + (p.body.started.map Prod.fst).findIdx (· == x)

/-- The locks whose places a context the entry starts gets: those its body names. -/
def Prog.giftsOf (p : Prog) (b : Body) : List Nat := (p.heldBy b).map Prod.snd

/-- The locks whose places context `c` gets when it is started. -/
def Prog.giftsTo (p : Prog) (c : Nat) : List Nat :=
  if c < p.firstStarted then [] else ((p.crew[c - p.firstStarted]?).map p.giftsOf).getD []

/-- The numbers of the names of a program, as the entry needs them: it makes the places of all locks. -/
def Prog.number (p : Prog) : Numbers where
  of := p.numberOf
  gifts := p.giftsTo
  locks := p.latches.map Prod.snd
  drops := p.latches.map Prod.snd

/-- The numbers of the names of a program, as a context with the body `b` needs them that the entry starts. -/
def Prog.crewNumber (p : Prog) (b : Body) : Numbers where
  of := p.numberOf
  locks := p.giftsOf b
  backs := p.giftsOf b

/-- The instruction line `x`, if the stage has it, then `k`. -/
def lineOf (x : Extra) (k : KCode) : KCode := if h : x.on = true then .atom (.more x h) k else k

/-- The lines that require the points `ps`, then `k`. -/
def requireAll (ps : List Nat) (k : KCode) : KCode := ps.foldr (fun n => lineOf (.require n)) k

/-- The lines of the initialisation of the static variables from the `n`-th on, then `k`. -/
def openLines (point : Name → Nat) : Nat → List Static → KCode → KCode
  | _, [], k => k
  | n, s :: l, k => requireAll (s.after.map point) (lineOf (.mark n) (openLines point (n + 1) l k))

/-- The numbers of a context that has made the places of the locks `d` so far. -/
def madeOf (d : List Nat) : Numbers := { of := fun _ => 0, locks := d, drops := d }

/-- The lines that make the place of each lock and put its value there, then `k`. Each lock is held meanwhile; `d` are
    the locks that have their places, which are given up where a place is refused. Registers `n` to `n + 2` hold the
    numbers of these lines. -/
def placeAll (n : Nat) : List (Nat × Nat) → List Nat → KCode → KCode
  | [], _, k => k
  | (l, v) :: ls, d, k =>
    .atom (.more (.lock l l) rfl) (.set n (.lit 1) (lineOf (.allocL l (n + 1) n 0 0 l)
      (.set (n + 2) (KExpr.reg (n + 1)).isZero (.cond (n + 2) (.atom (.more (.unlock l) rfl) ((madeOf d).close n))
        (.set n (.lit 0) (.set (n + 2) (.lit v) (.atom (.store l n (n + 2)) (.atom (.more (.unlock l) rfl)
          (placeAll n ls (d ++ [l]) k)))))))))

/-- The lines that take up the handles given to this context from the `i`-th on, then `k`. -/
def pickAll (n : Nat) : Nat → List Nat → KCode → KCode
  | _, [], k => k
  | i, l :: ls, k => .set n (.lit i) (.atom (.more (.pick l n) rfl) (pickAll n (i + 1) ls k))

/-- The first lines of a context that gets the places of the locks `ls`: it waits at the gate until it has them, then
    `k`. -/
def pickLines (n : Nat) (ls : List Nat) (k : KCode) : KCode :=
  if ls.isEmpty then k else .atom (.more (.lock 0 0) rfl) (pickAll n 0 ls (.atom (.more (.unlock 0) rfl) k))

/-- The first register for the names of a body: the handle registers of the locks and three more come before. -/
def Prog.base (p : Prog) : Nat := if p.locks.isEmpty then 0 else p.locks.length + 4

/-- The lines of a body for a context with the numbers `num`, and a last `stop`. -/
def Prog.linesOf (p : Prog) (num : Numbers) (b : Body) : KCode := (b.low num [] p.base).1.app (.atom .stop .done)

/-- The lines of the body of the entry and the number of registers it takes. -/
def Prog.lowBody (p : Prog) : KCode × Nat := p.main.low p.number [] p.base

/-- The code of context `0`: the initialisation of the static variables, the places of the locks, and the body of the
    entry. -/
def Prog.code (p : Prog) : KCode :=
  openLines p.point 1 p.statics (placeAll (p.locks.length + 1) p.places [] (p.linesOf p.number p.main))

/-- The code of a context the entry starts: it gets the places of its locks, and relies on every static variable. -/
def Prog.crewCode (p : Prog) (b : Body) : KCode :=
  pickLines (p.locks.length + 1) (p.giftsOf b)
    (requireAll ((List.range p.statics.length).map (· + 1)) (p.linesOf (p.crewNumber b) b))

/-- The code of all contexts: that of context `0`, then that of each context it starts. -/
def Prog.whole (p : Prog) : KCode := p.code.app ((p.crew.map p.crewCode).foldr KCode.app .done)

/-- The most `(` open at one place of the text. -/
def KCode.depth (k : KCode) : Nat := (k.lines.map KLine.depth).foldl max 0

end Gabbro.Core.Lang.M0a
