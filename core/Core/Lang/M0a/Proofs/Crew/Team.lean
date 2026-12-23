module

public import Core.Lang.M0a.Proofs.A.Asks
public import Core.Lang.M0a.Proofs.B.Text
public import Core.Lang.M0a.Proofs.Crew.Aside

/-
  A program of several contexts: for each one its lines, from its entry on. What the checker decides of each tree alone,
  and what it decides of the starts among them.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {R : Regs} {u v w : CSys}
  {tr : List Exchange} {M : Nat} {c d : Ctx} {mo : Crowd}

/-- The contexts the exchanges started. -/
def startsOf (tr : List Exchange) : List Nat := tr.filterMap fun e => match e with
  | .start c true => some c
  | _ => none

theorem startsOf_append (t tr : List Exchange) : startsOf (t ++ tr) = startsOf t ++ startsOf tr := List.filterMap_append

/-- Context `c` at a start: its entry, words in its registers, no answer and no cell of its own. -/
structure Fresh (code : Code) (u : CSys) (c : Ctx) : Prop where
  ended : u.ref.ended c = false
  bare : ∀ b x, ¬ Mine u.ref b x c
  ctl : AdmissibleCtlOne code c (u.ctl c) ∨ u.ctl c = Ctl.init code c

/-- The registers of the text context `c` finds. -/
def foundBy (ρ : Nat → Reg) (u : CSys) (c : Ctx) : Regs := ⟨fun r => (u.ctl c).reg (ρ r), fun _ => none, fun _ => none⟩

namespace Fresh

theorem pc (h : Fresh code u c) : (u.ctl c).pc = code.entry c := h.ctl.elim And.left fun h => by rw [h]; rfl

theorem word (h : Fresh code u c) (r : Reg) : (u.ctl c).reg r < wordBound := by
  rcases h.ctl with h | h
  · exact (h.2.1 r).2.2.2.2.2.2.1
  · rw [h]
    exact word_pos

theorem msg (h : Fresh code u c) (r : Reg) : (u.ctl c).msg r = none := by
  rcases h.ctl with h | h
  · exact (h.2.1 r).2.2.2.2.1
  · rw [h]
    rfl

theorem new (h : Fresh code u c) (ρ : Nat → Reg) : (foundBy ρ u c).New :=
  ⟨⟨fun r => h.word (ρ r), fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩, fun _ => rfl⟩

theorem whole (h : Fresh code u c) (hw' : World decl hw.pageWords u.ref mo) (ρ : Nat → Reg) (W : List Nat) (M : Nat) :
    Whole decl hw ρ W M (foundBy ρ u c) u c mo where
  left := {
    world := hw'
    ended := h.ended
    num := fun _ _ => rfl
    word := fun r => h.word (ρ r)
    msg := fun r _ => by rw [h.msg]; rfl
    arr := fun _ _ _ h => by cases h
    apart := fun _ _ _ _ _ h => absurd rfl h
    grip := fun _ _ h => absurd rfl h }
  right := {
    cover := fun b x hx => (h.bare b x hx).elim
    room := fun bs _ hb => by
      cases bs with
      | nil => exact Nat.zero_le _
      | cons b bs => obtain ⟨x, hx⟩ := hb b List.mem_cons_self; exact (h.bare b x hx).elim }

/-- What leaves the context alone leaves it as it was at the start. -/
theorem aside (h : Fresh code u c) (h' : Aside u.ref v.ref c) (hc : v.ctl c = u.ctl c) : Fresh code v c :=
  ⟨h'.ended.trans h.ended, fun b x hx => h.bare b x (h'.firm.mine b x hx), by rw [hc]; exact h.ctl⟩

end Fresh

/-- The lines, the memory and the first register beyond the names of the text of each context,
    which one starts it, how many starts may follow
    below it, in which domain it runs, and
    the points of the order it relies on from its start on. -/
structure Team where
  tree : Ctx → KCode
  room : Ctx → Nat
  marks : Ctx → Nat
  owner : Ctx → Ctx
  depth : Ctx → Nat
  dom : Ctx → Domain
  needs : Ctx → List Nat

/-- What is decided of a program of the contexts `mem`: of each tree alone, that from any registers it breaks no
    guarantee and ends with `stop`; and of the starts, that each context has one place that starts it, in the lines of
    one other context, which goes there once, and is waited for only after that by the one that started it. And of the
    points of the order: a context requires only what it marked or relies on, and starts one that relies on a point only
    where it marked that point or relies on it itself. -/
structure Team.Ok (T : Team) (mem : Ctx → Prop) (code : Code) (decl : Decl) (ρ : Nat → Reg) (t : Reg) (W : List Nat) :
    Prop where
  names : Names ρ t W
  main : mem 0
  form : ∀ {n i}, code.instr n = some i → CrewForm i
  inside : ∀ c, mem c → decl.outside c = false
  holding : ∀ c, mem c → AllAt (Holding code) (code.entry c) ((T.tree c).instrs ρ t (T.marks c) (code.entry c))
  regs : ∀ c, mem c → ∀ r ∈ (T.tree c).regs, r ∈ W
  ends : ∀ c, mem c → ∀ {R tr S}, ¬ Lines R (T.tree c) tr (.fin S)
  lawful : ∀ c, mem c → ∀ {R}, R.New → Through (Lawful decl .many (T.room c)) R (T.tree c)
  member : ∀ c, mem c → ∀ {R tr s x d on S}, R.New → Spot R (T.tree c) tr (.more (.spawn s x d) on) S →
    mem (S.num x) ∧ d = T.dom (S.num x)
  once : ∀ c, mem c → ∀ {R tr o}, R.New → Lines R (T.tree c) tr o →
    (startsOf tr).Nodup ∧ ∀ e ∈ startsOf tr, T.owner e = c ∧ e ≠ 0 ∧ T.depth e < T.depth c
  waits : ∀ c, mem c → ∀ {R tr x on S}, R.New → Spot R (T.tree c) tr (.more (.join x) on) S →
    S.num x ∈ startsOf tr
  bare : T.needs 0 = []
  ready : ∀ c, mem c → ∀ {R tr p on S}, R.New → Spot R (T.tree c) tr (.more (.require p) on) S →
    .mark p ∈ tr ∨ p ∈ T.needs c
  given : ∀ c, mem c → ∀ {R tr s x d on S}, R.New → Spot R (T.tree c) tr (.more (.spawn s x d) on) S →
    ∀ p ∈ T.needs (S.num x), .mark p ∈ tr ∨ p ∈ T.needs c

end Gabbro.Core.Lang.M0a
