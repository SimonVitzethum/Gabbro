module

public import Core.Lang.M0a.Proofs.A.Said
public import Core.Lang.M0a.Proofs.B.Text
public import Core.Lang.M0a.Proofs.Run.Steady

/-
  The channels and questions of a run of an accepted program: every message goes to a declared one, and each question is
  asked once.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

/-- The questions asked in the exchanges. -/
def asksOf (tr : List Exchange) : List Nat := tr.filterMap fun e => match e with
  | .ask q => some q
  | _ => none

/-- The channels and questions of the messages in the exchanges. -/
def sentTo (tr : List Exchange) : List Nat := tr.filterMap fun e => match e with
  | .send c _ => some c
  | _ => none

theorem asksOf_append (t tr : List Exchange) : asksOf (t ++ tr) = asksOf t ++ asksOf tr := List.filterMap_append
theorem sentTo_append (t tr : List Exchange) : sentTo (t ++ tr) = sentTo t ++ sentTo tr := List.filterMap_append

theorem asksOf_missed (q : Nat) : ∀ n, asksOf (missed q n) = []
  | 0 => rfl
  | n + 1 => asksOf_missed q n

theorem sentTo_missed (q : Nat) : ∀ n, sentTo (missed q n) = []
  | 0 => rfl
  | n + 1 => sentTo_missed q n

variable {num : Name → Nat} {s : Vals} {b : Body} {tr : List Exchange} {o : Outcome}

/-- A run asks its questions in the order of the block, each at its place once. -/
theorem asks_of_run (h : Run num s b tr o) : ∀ {i : Bool}, b.placesOk i = true →
    (asksOf tr).Sublist (b.asked.map num) := by
  have left : ∀ {a c : Body} {l : List Nat}, l.Sublist (a.asked.map num) →
      l.Sublist ((a.asked ++ c.asked).map num) := fun h => by
    rw [List.map_append]
    exact h.trans (List.sublist_append_left _ _)
  have right : ∀ {a c : Body} {l : List Nat}, l.Sublist (c.asked.map num) →
      l.Sublist ((a.asked ++ c.asked).map num) := fun h => by
    rw [List.map_append]
    exact h.trans (List.sublist_append_right _ _)
  have both : ∀ {as : List Name} {c : Body} {t t' : List Exchange}, (asksOf t).Sublist (as.map num) →
      (asksOf t').Sublist (c.asked.map num) → (asksOf (t ++ t')).Sublist ((as ++ c.asked).map num) := fun h h' => by
    rw [List.map_append, asksOf_append]
    exact h.append h'
  induction h with
  | cut | wrong | done | ret | askSent => exact fun _ => List.nil_sublist _
  | looking => exact fun _ => by rw [asksOf_missed]; exact List.nil_sublist _
  | letNum _ _ ih | letLoad _ _ _ _ ih | assert _ _ ih | send _ _ ih | setNum _ _ _ ih | setLoad _ _ _ _ _ ih
  | store _ _ _ _ _ ih | free _ _ ih => exact fun hp => ih hp
  | @granted _ _ _ _ h k _ _ _ _ _ ih => exact fun hp => right (a := h) (ih (Bool.and_eq_true_iff.mp hp).2)
  | @refused _ _ _ _ h k _ _ _ _ _ _ ih | @refusedOn _ _ _ _ _ h k _ _ _ _ ih =>
    exact fun hp => left (c := k) (ih (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hp).1).2)
  | ask _ _ ih => exact fun hp => (ih (Bool.and_eq_true_iff.mp hp).2).cons₂ _
  | @answered _ _ _ _ _ q j w h k tr _ _ _ _ _ ih =>
    intro i hp
    rw [asksOf_append, asksOf_missed]
    exact right (a := h) (ih (Bool.and_eq_true_iff.mp hp).2)
  | @late _ _ _ _ _ _ h k _ _ _ _ _ ih | @lateOn _ _ _ _ _ _ _ h k _ _ _ ih =>
    intro i hp
    rw [asksOf_append, asksOf_missed]
    exact left (c := k) (ih (Bool.and_eq_true_iff.mp hp).1)
  | @ite _ _ _ b t k _ _ _ _ _ _ ih1 ih2 =>
    intro i hp
    have hp := Bool.and_eq_true_iff.mp hp
    refine both ?_ (ih2 hp.2)
    cases b with
    | true => exact ih1 hp.1
    | false => exact (ih1 (i := i) rfl).trans (List.nil_sublist _)
  | @iteStop _ _ b t k _ _ _ _ _ ih =>
    intro i hp
    refine left (a := t) (c := k) ?_
    cases b with
    | true => exact ih (Bool.and_eq_true_iff.mp hp).1
    | false => exact (ih (i := i) rfl).trans (List.nil_sublist _)
  | @alt _ _ _ b t e k _ _ _ _ _ _ ih1 ih2 =>
    intro i hp
    have hp := Bool.and_eq_true_iff.mp hp
    have hp1 := Bool.and_eq_true_iff.mp hp.1
    refine both ?_ (ih2 hp.2)
    cases b with
    | true => exact left (ih1 hp1.1)
    | false => exact right (ih1 hp1.2)
  | @altStop _ _ b t e k _ _ _ _ _ ih =>
    intro i hp
    have hp1 := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hp).1
    show (asksOf _).Sublist (((t.asked ++ e.asked) ++ k.asked).map num)
    rw [List.map_append]
    refine List.Sublist.trans ?_ (List.sublist_append_left _ _)
    cases b with
    | true => exact left (ih hp1.1)
    | false => exact right (ih hp1.2)
  | @loopEnd _ _ _ _ b _ _ _ _ _ _ ih => exact fun hp => right (a := b) (ih (Bool.and_eq_true_iff.mp hp).2)
  | @loopPass _ _ _ _ _ b _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 =>
    intro i hp
    have hb := (Bool.and_eq_true_iff.mp hp).1
    have h1 := ih1 hb
    rw [placesOk_asked hb] at h1
    rw [asksOf_append, List.sublist_nil.mp h1]
    exact ih2 hp
  | @loopStop _ _ _ _ _ k _ _ _ _ _ _ _ _ ih | @loopWrong _ _ _ _ _ _ k _ _ _ _ _ _ _ ih =>
    exact fun hp => left (c := k) (ih (Bool.and_eq_true_iff.mp hp).1)

/-- A run sends to the channels and questions of the block only. -/
theorem sent_of_run (h : Run num s b tr o) : ∀ c ∈ sentTo tr, c ∈ b.exchanges.map num := by
  have left : ∀ {a c : List Name} {l : List Exchange}, (∀ x ∈ sentTo l, x ∈ a.map num) →
      ∀ x ∈ sentTo l, x ∈ (a ++ c).map num := fun h x hx => by
    rw [List.map_append]
    exact List.mem_append_left _ (h x hx)
  have right : ∀ {a c : List Name} {l : List Exchange}, (∀ x ∈ sentTo l, x ∈ c.map num) →
      ∀ x ∈ sentTo l, x ∈ (a ++ c).map num := fun h x hx => by
    rw [List.map_append]
    exact List.mem_append_right _ (h x hx)
  have both : ∀ {a : List Name} {t t' : List Exchange}, (∀ x ∈ sentTo t, x ∈ a.map num) →
      (∀ x ∈ sentTo t', x ∈ a.map num) → ∀ x ∈ sentTo (t ++ t'), x ∈ a.map num := fun h h' x hx => by
    rw [sentTo_append] at hx
    exact (List.mem_append.mp hx).elim (h x) (h' x)
  have looks : ∀ {a : List Name} (q n : Nat), ∀ x ∈ sentTo (missed q n), x ∈ a.map num := fun q n x hx => by
    rw [sentTo_missed] at hx
    cases hx
  have done : ∀ {b : Bool} {t : Body} {l : List Exchange},
      (∀ x ∈ sentTo l, x ∈ (if b then t else Body.done).exchanges.map num) → ∀ x ∈ sentTo l, x ∈ t.exchanges.map num :=
    fun {b t l} h x hx => by
      cases b with
      | true => exact h x hx
      | false => cases h x hx
  have part : ∀ {b : Bool} {t e : Body} {l : List Exchange},
      (∀ x ∈ sentTo l, x ∈ (if b then t else e).exchanges.map num) →
      ∀ x ∈ sentTo l, x ∈ (t.exchanges ++ e.exchanges).map num :=
    fun {b t e l} h => by
      cases b with
      | true => exact left h
      | false => exact right h
  induction h with
  | cut | wrong | done | ret => exact fun _ h => by cases h
  | looking => exact looks _ _
  | letNum _ _ ih | letLoad _ _ _ _ ih | assert _ _ ih | setNum _ _ _ ih | setLoad _ _ _ _ _ ih
  | store _ _ _ _ _ ih | free _ _ ih => exact ih
  | send _ _ ih | ask _ _ ih =>
    exact fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ List.mem_cons_self) fun h =>
      List.mem_cons_of_mem _ (ih x h)
  | askSent => exact fun x hx => List.mem_singleton.mp hx ▸ List.mem_cons_self
  | granted _ _ ih => exact right ih
  | refused _ _ _ ih | refusedOn _ _ ih => exact left ih
  | answered _ _ _ _ ih => exact both (looks _ _) (right ih)
  | late _ _ _ ih | lateOn _ _ ih => exact both (looks _ _) (left ih)
  | ite _ _ _ ih1 ih2 => exact both (left (done ih1)) (right ih2)
  | iteStop _ _ _ ih => exact left (done ih)
  | alt _ _ _ ih1 ih2 => exact both (left (part ih1)) (right ih2)
  | altStop _ _ _ ih => exact left (part ih)
  | loopEnd _ _ _ ih => exact right ih
  | loopPass _ _ _ _ _ _ _ _ ih1 ih2 => exact both (left ih1) ih2
  | loopStop _ _ _ _ _ ih | loopWrong _ _ _ _ _ ih => exact left ih

end Gabbro.Core.Lang.M0a
