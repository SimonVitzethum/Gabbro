module

public import Core.Lang.M0a.Instr
public import Core.Lang.M0a.Meaning

/-
  What the lines of a tree of core text do, between the source and the instructions: registers for numbers, handles and
  messages, a handle standing for the words of its living array. The exchanges are those of the source.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The registers of the text: numbers, the arrays of the handles, and the answers of the message registers. -/
structure Regs where
  num : Nat → Nat
  arr : Nat → Option (List Nat)
  msg : Nat → Option Nat
  /-- Handle register `l` names the place of lock `l`. -/
  key : Nat → Bool := fun _ => false
  /-- The locks held, each with its rank. -/
  mine : Nat → Option Nat := fun _ => none
  /-- The locks whose places the context was given before its start, in the order in which it finds the handles. -/
  given : List Nat := []

/-- Write `v` into number register `r`, which keeps its low 64 bits. -/
def Regs.set (R : Regs) (r v : Nat) : Regs := { R with num := upd R.num r (v % wordBound) }
/-- Put an array, or nothing, behind handle register `a`. Where its array ends, the register names no place of a
    lock. -/
def Regs.setArr (R : Regs) (a : Nat) (ws : Option (List Nat)) : Regs :=
  { R with
    arr := upd R.arr a ws
    key := match ws with
      | none => if (R.arr a).isSome then upd R.key a false else R.key
      | some _ => R.key }
/-- Put an answer, or nothing, into message register `m`. -/
def Regs.setMsg (R : Regs) (m : Nat) (w : Option Nat) : Regs := { R with msg := upd R.msg m w }

/-- Lock `l` of rank `n` is taken, and `w` found in its place. -/
def Regs.took (R : Regs) (l n : Nat) (w : Option Nat) : Regs :=
  { R with
    arr := match w with
      | none => R.arr
      | some v => upd R.arr l (some [v])
    mine := upd R.mine l (some n) }
/-- Lock `l` is given back, with `w` in its place. -/
def Regs.gave (R : Regs) (l : Nat) (w : Option Nat) : Regs :=
  { R with
    arr := match w with
      | none => R.arr
      | some _ => upd R.arr l none
    mine := upd R.mine l none }
/-- The handle of the place of lock `l` goes back. From then on the context looks for no handle. -/
def Regs.back (R : Regs) (l : Nat) : Regs :=
  { R with
    key := upd R.key l false
    given := [] }
/-- What the place of lock `l` can hold when it is taken: a word, where register `l` names it. -/
def Regs.Finds (R : Regs) (l : Nat) (w : Option Nat) : Prop := w.isSome = R.key l ∧ ∀ v ∈ w, v < wordBound
/-- What lies in the place of lock `l`, where register `l` names it. -/
def Regs.Leaves (R : Regs) (l : Nat) : Option Nat → Prop
  | none => R.key l = false
  | some v => R.key l = true ∧ R.arr l = some [v]

/-- The value of an expression. -/
def KExpr.val (R : Regs) : KExpr → Nat
  | .lit n => n % wordBound
  | .reg r => R.num r
  | .bin o a b => o.eval (a.val R) (b.val R) % wordBound

/-- What an instruction line of a thin form does, with its exchanges; a start has an outcome for each choice of the
    machine. A form without a line here has no meaning yet (`Extra.Breaks`). -/
inductive Extra.Does : Regs → Extra → List Exchange → Regs → Prop where
  | started {R : Regs} {s c d : Nat} : Extra.Does R (.spawn s c d) [.start (R.num c) true] (R.set s 1)
  | notStarted {R : Regs} {s c d : Nat} : Extra.Does R (.spawn s c d) [.start (R.num c) false] (R.set s 0)
  | join {R : Regs} {c : Nat} : Extra.Does R (.join c) [.wait (R.num c)] R
  | mark {R : Regs} {n : Nat} : Extra.Does R (.mark n) [.mark n] R
  | require {R : Regs} {n : Nat} : Extra.Does R (.require n) [.require n] R
  | lock {R : Regs} {l n : Nat} {w : Option Nat} : R.mine l = none → (∀ k r, R.mine k = some r → r < n) → R.Finds l w →
      Extra.Does R (.lock l n) [.lock l w] (R.took l n w)
  | unlock {R : Regs} {l : Nat} {w : Option Nat} : R.mine l ≠ none → R.Leaves l w →
      Extra.Does R (.unlock l) [.unlock l w] (R.gave l w)
  | placed {R : Regs} {l s w : Nat} : l ≠ 0 → R.num w = 1 → R.mine l ≠ none → R.key l = false →
      Extra.Does R (.allocL l s w 0 0 l) [.room 1 true]
        ({ R.setArr l (some [0]) with key := upd R.key l true }.set s 1)
  | notPlaced {R : Regs} {l s w : Nat} : l ≠ 0 → R.num w = 1 → R.mine l ≠ none → R.key l = false →
      Extra.Does R (.allocL l s w 0 0 l) [.room 1 false] ((R.setArr l none).set s 0)
  | share {R : Regs} {l c : Nat} : R.key l = true → Extra.Does R (.share l c) [.hand l (R.num c)] R
  | pick {R : Regs} {l i : Nat} : R.given[R.num i]? = some l → R.key l = false → (∀ a, R.arr a = none) →
      Extra.Does R (.pick l i) [] { R with key := upd R.key l true }
  | give {R : Regs} {l c : Nat} : R.key l = true → R.mine l = none → R.arr l = none →
      Extra.Does R (.grant l c) [.back l] (R.back l)

/-- What an instruction line does, with its exchanges; an allocation and a look have an outcome for each choice of the
    outside. -/
inductive Atom.Does : Regs → Atom → List Exchange → Regs → Prop where
  | load {R : Regs} {x a i w : Nat} {ws : List Nat} :
      R.arr a = some ws → ws[R.num i]? = some w → Atom.Does R (.load x a i) [] (R.set x w)
  | store {R : Regs} {a i v : Nat} {ws : List Nat} : R.arr a = some ws → R.num i < ws.length →
      Atom.Does R (.store a i v) [] (R.setArr a (some (ws.set (R.num i) (R.num v))))
  | granted {R : Regs} {a s w : Nat} : R.num w ≠ 0 → Atom.Does R (.allocS a s w) [.room (R.num w) true]
      ((R.setArr a (some (List.replicate (R.num w) 0))).set s 1)
  | refused {R : Regs} {a s w : Nat} : R.num w ≠ 0 → Atom.Does R (.allocS a s w) [.room (R.num w) false]
      ((R.setArr a none).set s 0)
  | free {R : Regs} {a : Nat} {ws : List Nat} : R.arr a = some ws → Atom.Does R (.free a) [] (R.setArr a none)
  | send {R : Regs} {z v c : Nat} : R.num z = c → Atom.Does R (.send z v c) [.send c (R.num v)] R
  | ask {R : Regs} {z : Nat} : Atom.Does R (.ask z) [.ask (R.num z)] R
  | take {R : Regs} {m p : Nat} {w : Option Nat} : (∀ x ∈ w, x < wordBound) →
      Atom.Does R (.take m p) [.look (R.num p) w] (R.setMsg m w)
  | present {R : Regs} {h m : Nat} : Atom.Does R (.present h m) [] (R.set h (if (R.msg m).isSome then 1 else 0))
  | payload {R : Regs} {x m : Nat} : Atom.Does R (.payload x m) [] (R.set x ((R.msg m).getD 0))
  | assert {R : Regs} {r : Nat} : R.num r ≠ 0 → Atom.Does R (.assert r) [] R
  | more {R S : Regs} {x : Extra} {h : x.on = true} {ev : List Exchange} : x.Does R ev S →
      Atom.Does R (.more x h) ev S

/-- An instruction line of a thin form that breaks a guarantee, or has no meaning yet. What a start and a point of the
    order need of the other contexts is no matter of one context. -/
def Extra.Breaks (R : Regs) : Extra → Prop
  | .spawn .. | .join _ | .mark _ | .require _ => False
  -- the lock is held, or one of no lower rank is
  | .lock l n => R.mine l ≠ none ∨ ¬ ∀ k r, R.mine k = some r → r < n
  -- the lock is not held, or its place was given up
  | .unlock l => R.mine l = none ∨ ∀ w, ¬ R.Leaves l w
  -- a place of a lock is one word, made once, by who holds the lock
  | .allocL a _ w l k p => l ≠ 0 ∨ k ≠ 0 ∨ p ≠ a ∨ a = 0 ∨ R.num w ≠ 1 ∨ R.mine a = none ∨ R.key a = true
  -- only a place that is named is passed on
  | .share a _ => R.key a = false
  -- the places a context was given are looked up once each, before it has an array
  | .pick a i => R.given[R.num i]? ≠ some a ∨ R.key a = true ∨ ∃ b, R.arr b ≠ none
  -- only a place that is named goes back, and not while its lock is held
  | .grant a _ => R.key a = false ∨ R.mine a ≠ none ∨ R.arr a ≠ none
  | _ => True

/-- An instruction line that breaks a guarantee: an access outside an array, a second `free`, an allocation of nothing,
    a wrong clause. -/
def Atom.Breaks (R : Regs) : Atom → Prop
  | .load _ a i => ∀ ws, R.arr a = some ws → ws.length ≤ R.num i
  | .store a i _ => ∀ ws, R.arr a = some ws → ws.length ≤ R.num i
  | .allocS _ _ w => R.num w = 0
  | .free a => R.arr a = none
  | .send z _ c => R.num z ≠ c
  | .assert r => R.num r = 0
  | .ask _ | .take .. | .present .. | .payload .. | .stop => False
  | .more x _ => x.Breaks R

/-- How the lines of a tree go on: to the end of the tree, to a `stop`, only watched up to here, or to a line that
    breaks a guarantee. -/
inductive End where
  | fin (R : Regs)
  | ret
  | cut
  | wrong

/-- The run does not reach the end of its tree. -/
def End.stops : End → Prop
  | .fin _ => False
  | _ => True

/-- The runs of a tree. -/
inductive Lines : Regs → KCode → List Exchange → End → Prop where
  | cut (R : Regs) (k : KCode) : Lines R k [] .cut
  | done (R : Regs) : Lines R .done [] (.fin R)
  | stop (R : Regs) (k : KCode) : Lines R (.atom .stop k) [] .ret
  | set {R : Regs} {r : Nat} {e : KExpr} {k : KCode} {tr : List Exchange} {o : End} :
      Lines (R.set r (e.val R)) k tr o → Lines R (.set r e k) tr o
  | atom {R S : Regs} {a : Atom} {k : KCode} {ev tr : List Exchange} {o : End} :
      a.Does R ev S → Lines S k tr o → Lines R (.atom a k) (ev ++ tr) o
  | breaks {R : Regs} {a : Atom} {k : KCode} : a.Breaks R → Lines R (.atom a k) [] .wrong
  | cond {R S : Regs} {r : Nat} {x k : KCode} {tr tr' : List Exchange} {o : End} :
      Lines R (if R.num r = 0 then .done else x) tr (.fin S) → Lines S k tr' o → Lines R (.cond r x k) (tr ++ tr') o
  | condStop {R : Regs} {r : Nat} {x k : KCode} {tr : List Exchange} {o : End} :
      Lines R (if R.num r = 0 then .done else x) tr o → o.stops → Lines R (.cond r x k) tr o
  | alt {R S : Regs} {r : Nat} {x e k : KCode} {tr tr' : List Exchange} {o : End} :
      Lines R (if R.num r = 0 then e else x) tr (.fin S) → Lines S k tr' o → Lines R (.alt r x e k) (tr ++ tr') o
  | altStop {R : Regs} {r : Nat} {x e k : KCode} {tr : List Exchange} {o : End} :
      Lines R (if R.num r = 0 then e else x) tr o → o.stops → Lines R (.alt r x e k) tr o
  | loopEnd {R : Regs} {r : Nat} {x k : KCode} {tr : List Exchange} {o : End} :
      R.num r = 0 → Lines R k tr o → Lines R (.loop r x k) tr o
  | loopPass {R S : Regs} {r : Nat} {x k : KCode} {tr tr' : List Exchange} {o : End} :
      R.num r ≠ 0 → Lines R x tr (.fin S) → Lines S (.loop r x k) tr' o → Lines R (.loop r x k) (tr ++ tr') o
  | loopStop {R : Regs} {r : Nat} {x k : KCode} {tr : List Exchange} {o : End} :
      R.num r ≠ 0 → Lines R x tr o → o.stops → Lines R (.loop r x k) tr o

/-- The lines `k` from `R` go on exactly as `m` from `S`: what lies between shows nothing. -/
def Onto (R : Regs) (k : KCode) (S : Regs) (m : KCode) : Prop := ∀ tr o, Lines R k tr o ↔ Lines S m tr o

theorem Onto.refl (R : Regs) (k : KCode) : Onto R k R k := fun _ _ => Iff.rfl

theorem Onto.trans {R S T : Regs} {k m l : KCode} (h : Onto R k S m) (h' : Onto S m T l) : Onto R k T l :=
  fun tr o => (h tr o).trans (h' tr o)

theorem onto_set (R : Regs) (r : Nat) (e : KExpr) (k : KCode) : Onto R (.set r e k) (R.set r (e.val R)) k := by
  intro tr o
  constructor
  · intro h
    cases h with
    | cut => exact .cut _ _
    | set h => exact h
  · exact .set

/-- A line that shows nothing and has one outcome. -/
theorem onto_atom {R S : Regs} {a : Atom} (h : a.Does R [] S) (h1 : ∀ ev T, a.Does R ev T → ev = [] ∧ T = S)
    (h2 : ¬ a.Breaks R) (h3 : a ≠ .stop) (k : KCode) : Onto R (.atom a k) S k := by
  intro tr o
  constructor
  · intro hl
    cases hl with
    | cut => exact .cut _ _
    | stop => exact absurd rfl h3
    | atom hd hl =>
      obtain ⟨rfl, rfl⟩ := h1 _ _ hd
      exact hl
    | breaks hb => exact absurd hb h2
  · exact fun hl => .atom h hl

theorem onto_load {R : Regs} {x a i w : Nat} {ws : List Nat} (h : R.arr a = some ws) (hw : ws[R.num i]? = some w)
    (k : KCode) : Onto R (.atom (.load x a i) k) (R.set x w) k := by
  refine onto_atom (.load h hw) (fun ev T hd => ?_) (fun hb => ?_) (fun e => by cases e) k
  · cases hd with
    | load h' hw' =>
      rw [h] at h'
      cases h'
      rw [hw] at hw'
      cases hw'
      exact ⟨rfl, rfl⟩
  · have := (List.getElem?_eq_some_iff.mp hw).1
    exact absurd (hb ws h) (Nat.not_le.mpr this)

theorem onto_store {R : Regs} {a i v : Nat} {ws : List Nat} (h : R.arr a = some ws) (hi : R.num i < ws.length)
    (k : KCode) : Onto R (.atom (.store a i v) k) (R.setArr a (some (ws.set (R.num i) (R.num v)))) k := by
  refine onto_atom (.store h hi) (fun ev T hd => ?_) (fun hb => absurd (hb ws h) (Nat.not_le.mpr hi))
    (fun e => by cases e) k
  cases hd with
  | store h' _ =>
    rw [h] at h'
    cases h'
    exact ⟨rfl, rfl⟩

theorem onto_free {R : Regs} {a : Nat} {ws : List Nat} (h : R.arr a = some ws) (k : KCode) :
    Onto R (.atom (.free a) k) (R.setArr a none) k := by
  refine onto_atom (.free h) (fun ev T hd => ?_) (fun hb => ?_) (fun e => by cases e) k
  · cases hd
    exact ⟨rfl, rfl⟩
  · rw [Atom.Breaks, h] at hb
    cases hb

theorem onto_present (R : Regs) (h m : Nat) (k : KCode) :
    Onto R (.atom (.present h m) k) (R.set h (if (R.msg m).isSome then 1 else 0)) k :=
  onto_atom .present (fun ev T hd => by cases hd; exact ⟨rfl, rfl⟩) (fun hb => hb) (fun e => by cases e) k

theorem onto_payload (R : Regs) (x m : Nat) (k : KCode) :
    Onto R (.atom (.payload x m) k) (R.set x ((R.msg m).getD 0)) k :=
  onto_atom .payload (fun ev T hd => by cases hd; exact ⟨rfl, rfl⟩) (fun hb => hb) (fun e => by cases e) k

theorem onto_assert {R : Regs} {r : Nat} (h : R.num r ≠ 0) (k : KCode) : Onto R (.atom (.assert r) k) R k :=
  onto_atom (.assert h) (fun ev T hd => by cases hd; exact ⟨rfl, rfl⟩) h (fun e => by cases e) k

/-- A block not entered. -/
theorem onto_skip {R : Regs} {r : Nat} (h : R.num r = 0) (x k : KCode) : Onto R (.cond r x k) R k := by
  intro tr o
  constructor
  · intro hl
    cases hl with
    | cut => exact .cut _ _
    | cond h1 h2 =>
      rw [if_pos h] at h1
      cases h1
      exact h2
    | condStop h1 h2 =>
      rw [if_pos h] at h1
      cases h1
      · exact .cut _ _
      · cases h2
  · intro hl
    exact .cond (tr := []) (by rw [if_pos h]; exact .done R) hl

/-- A block that shows nothing and comes to its end. -/
theorem onto_enter {R S : Regs} {r : Nat} (h : R.num r ≠ 0) {x : KCode} (hx : Onto R x S .done) (k : KCode) :
    Onto R (.cond r x k) S k := by
  intro tr o
  constructor
  · intro hl
    cases hl with
    | cut => exact .cut _ _
    | cond h1 h2 =>
      rw [if_neg h] at h1
      have := (hx _ _).mp h1
      cases this
      exact h2
    | condStop h1 h2 =>
      rw [if_neg h] at h1
      have := (hx _ _).mp h1
      cases this
      · exact .cut _ _
      · cases h2
  · intro hl
    exact .cond (tr := []) (by rw [if_neg h]; exact (hx _ _).mpr (.done S)) hl

end Gabbro.Core.Lang.M0a
