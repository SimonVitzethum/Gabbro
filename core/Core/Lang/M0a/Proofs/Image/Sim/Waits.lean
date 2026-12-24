module

public import Core.Lang.M0a.Proofs.Image.Sim.Start
public import Core.Lang.M0a.Proofs.Image.Sim.Typed

/-
  The lines of a whole wait (`awaits`): their registers have roles, they break no guarantee, and they are the only ones
  with loose registers.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core.Ref

variable {y : Option Yard} {ro : Nat → Role} {q q' v n M : Nat} {k : KCode} {R S : Regs} {E : Regs → Prop}

/-- The registers of the wait for the first answer. -/
theorem waitOnce_by (h0 : ro n = .loose) (h1 : ro (n + 1) = .loose) (h2 : ro (n + 2) = .loose)
    (h3 : ro (n + 3) = .num) (hk : By ro .no k) : By ro .no (waitOnce q n k) :=
  .inl ⟨rfl, nofun, .asks n, .inr (.inr ⟨rfl, h0⟩), .waits n, .inr ⟨rfl, rfl, rfl, h0⟩,
    .reads n (n + 1), .inr ⟨rfl, rfl, Nat.succ_ne_self n, h1, h0⟩,
    .got (n + 2) (n + 1), .inr ⟨n + 1, rfl, rfl, Nat.succ_ne_self (n + 1), h2⟩,
    .inr ⟨n + 2, n + 1, rfl, rfl, h2, h1, h3, hk⟩⟩

/-- The registers of the whole wait. -/
theorem awaits_by (hv : ro v = .num) (h0 : ro n = .loose) (h1 : ro (n + 1) = .loose) (h2 : ro (n + 2) = .loose)
    (h3 : ro (n + 3) = .num) (h4 : ro (n + 4) = .num) (h5 : ro (n + 5) = .num) (h6 : ro (n + 6) = .msg)
    (h7 : ro (n + 7) = .num) (hk : By ro .no k) : By ro .no (awaits q q' v n k) := by
  have pass : By ro .no (.atom (.take (n + 6) (n + 5)) (.atom (.present (n + 7) (n + 6))
      (.set (n + 4) (KExpr.reg (n + 7)).isZero (.cond (n + 7) (.atom (.payload (n + 3) (n + 6)) .done) .done)))) :=
    ⟨.took (n + 6), .inl ⟨rfl, rfl, h6, h5⟩, .no, .inl ⟨rfl, rfl, h7⟩,
      by_set h4 (one_by h7) ⟨rfl, h7, ⟨.no, .inl ⟨rfl, rfl, h3, h6⟩, rfl⟩, rfl⟩⟩
  have again : By ro .no (.set (n + 5) (.lit q') (.atom (.send (n + 5) v q') (.atom (.ask (n + 5)) (.loop (n + 4)
      (.atom (.take (n + 6) (n + 5)) (.atom (.present (n + 7) (n + 6)) (.set (n + 4) (KExpr.reg (n + 7)).isZero
        (.cond (n + 7) (.atom (.payload (n + 3) (n + 6)) .done) .done)))) .done)))) :=
    by_set h5 nofun ⟨.no, ⟨rfl, rfl, h5, hv⟩, .no, ⟨rfl, rfl, h5⟩, rfl, h4, pass, rfl⟩
  exact by_set h4 nofun ⟨.no, ⟨rfl, rfl, h4, hv⟩, .no, ⟨rfl, rfl, h4⟩,
    waitOnce_by h0 h1 h2 h3 (by_set h4 (one_by h3) ⟨rfl, h4, again, hk⟩)⟩

theorem awaits_closes (h : Closes k) : Closes (awaits q q' v n k) := .inr (.inr (.inr (.inr (.inr h))))

/-- Lines with a wait may have loose registers. -/
theorem awaits_slack : Slack (awaits q q' v n k) ro := fun _ _ =>
  have h := List.mem_cons_of_mem (KLine.set (n + 4) (.lit q)) <|
    List.mem_cons_of_mem (KLine.atom (.send (n + 4) v q)) <| List.mem_cons_of_mem (KLine.atom (.ask (n + 4))) <|
    List.mem_cons_of_mem (KLine.set n (.lit q)) <| List.mem_cons_self (a := KLine.atom (.take n n)) (l := _)
  have h' := List.mem_cons_of_mem (KLine.set (n + 4) (.lit q)) <|
    List.mem_cons_of_mem (KLine.atom (.send (n + 4) v q)) <| List.mem_cons_of_mem (KLine.atom (.ask (n + 4))) <|
    List.mem_cons_of_mem (KLine.set n (.lit q)) <| List.mem_cons_of_mem (KLine.atom (.take n n)) <|
    List.mem_cons_of_mem (KLine.atom (.payload (n + 1) n)) <| List.mem_cons_of_mem (KLine.atom (.present (n + 2) n)) <|
    List.mem_cons_self (a := KLine.set (n + 3) (.answer (n + 2) (n + 1))) (l := _)
  ⟨⟨n, h⟩, expr_depth (k := awaits q q' v n k) h'⟩

/-- The arrays of `S` and its numbers below `n` are those of `R`. -/
def Keeps (n : Nat) (R S : Regs) : Prop := S.arr = R.arr ∧ ∀ r, r < n → S.num r = R.num r

theorem Keeps.set (h : Keeps n R S) {r w : Nat} (hr : n ≤ r) : Keeps n R (S.set r w) :=
  ⟨h.1, fun x hx => (if_neg (Nat.ne_of_lt (Nat.lt_of_lt_of_le hx hr))).trans (h.2 x hx)⟩

/-- A line that touches no array and breaks nothing. -/
theorem fine_take {m p : Nat} (hS : Keeps n R S) (hk : ∀ T, Keeps n R T → Fine (Sound y M) E T k) :
    Fine (Sound y M) E S (.atom (.take m p) k) :=
  fine_atom ⟨id, trivial, fun _ => trivial⟩ fun ev T hd => by cases hd; exact hk _ hS

theorem fine_present {h m : Nat} (hS : Keeps n R S) (hr : n ≤ h) (hk : ∀ T, Keeps n R T → Fine (Sound y M) E T k) :
    Fine (Sound y M) E S (.atom (.present h m) k) :=
  fine_atom ⟨id, trivial, fun _ => trivial⟩ fun ev T hd => by cases hd; exact hk _ (hS.set hr)

theorem fine_payload {x m : Nat} (hS : Keeps n R S) (hr : n ≤ x) (hk : ∀ T, Keeps n R T → Fine (Sound y M) E T k) :
    Fine (Sound y M) E S (.atom (.payload x m) k) :=
  fine_atom ⟨id, trivial, fun _ => trivial⟩ fun ev T hd => by cases hd; exact hk _ (hS.set hr)

/-- A question: its number goes to a register, it is sent and asked. -/
theorem fine_quest {r : Nat} (hq : q < wordBound) (hS : Keeps n R S) (hr : n ≤ r)
    (hk : ∀ T, Keeps n R T → Fine (Sound y M) E T k) :
    Fine (Sound y M) E S (.set r (.lit q) (.atom (.send r v q) (.atom (.ask r) k))) := by
  have h1 : (S.set r (KExpr.val S (.lit q))).num r = q := by
    show (if r = r then q % wordBound % wordBound else _) = q
    rw [if_pos rfl, Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hq]
  refine fine_set (fine_atom ⟨fun h => h h1, trivial, fun _ => trivial⟩ fun ev T hd => ?_)
  cases hd
  refine fine_atom ⟨id, trivial, fun _ => trivial⟩ fun ev T hd => ?_
  cases hd
  exact hk _ (hS.set hr)

/-- The whole wait breaks no guarantee, and leaves the arrays and the registers before its own as they are. -/
theorem awaits_fine (hq : q < wordBound) (hq' : q' < wordBound)
    (hk : ∀ S, Keeps n R S → Fine (Sound y M) E S k) : Fine (Sound y M) E R (awaits q q' v n k) := by
  have ge : ∀ i, n ≤ n + i := Nat.le_add_right n
  refine fine_quest hq ⟨rfl, fun _ _ => rfl⟩ (ge 4) fun S hS => ?_
  refine fine_set (fine_take (hS.set (Nat.le_refl n)) fun S hS => fine_payload hS (ge 1) fun S hS =>
    fine_present hS (ge 2) fun S hS => fine_set (fine_set ?_))
  have hS := (hS.set (w := (KExpr.answer (n + 2) (n + 1)).val S) (ge 3))
  refine fine_cond (E' := Keeps n R) ?_ fun T hT => hk T hT
  split
  · exact fine_done (hS.set (ge 4))
  refine fine_quest hq' (hS.set (ge 4)) (ge 5) fun S hS => ?_
  refine fine_loop (I := Keeps n R) hS (fun S hS _ => ?_) fun S hS _ => fine_done hS
  refine fine_take hS fun S hS => fine_present hS (ge 7) fun S hS => fine_set ?_
  refine fine_cond (E' := Keeps n R) ?_ fun T hT => fine_done hT
  split
  · exact fine_done (hS.set (ge 4))
  · exact fine_payload (hS.set (ge 4)) (ge 3) fun S hS => fine_done hS

end Gabbro.Core.Lang.M0a.OnS
