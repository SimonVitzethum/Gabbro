module

public import Core.Lang.M0a.Proofs.Run.Once

/-
  What a run does at each place of a block at most once: a question is asked, a context is started.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

variable {num : Numbers} {s : Vals} {b : Body} {tr : List Exchange} {o : Outcome}

theorem asksOf_append (t tr : List Exchange) : asksOf (t ++ tr) = asksOf t ++ asksOf tr := List.filterMap_append

theorem asksOf_missed (q : Nat) : ∀ n, asksOf (missed q n) = []
  | 0 => rfl
  | n + 1 => asksOf_missed q n

/-- What happens at each place at most once: a question is asked, a context runs. -/
def Exchange.once : Exchange → Bool
  | .ask _ | .start _ true => true
  | _ => false

/-- The exchanges of that kind. -/
def onceOf (tr : List Exchange) : List Exchange := tr.filter Exchange.once

theorem onceOf_append (t tr : List Exchange) : onceOf (t ++ tr) = onceOf t ++ onceOf tr := List.filter_append ..

theorem onceOf_missed (q : Nat) : ∀ n, onceOf (missed q n) = []
  | 0 => rfl
  | n + 1 => onceOf_missed q n

theorem onceOf_ends {t : List Exchange} (h : ∀ x ∈ t, x.OfEnd) : onceOf t = [] :=
  ends_ind (P := fun t => onceOf t = []) rfl (fun x t hx ih => by cases x <;> first | exact ih | exact hx.elim) h

theorem onceOf_began (c : Nat) (ok : Bool) : onceOf (num.began c ok) = if ok then [.start c true] else [] := by
  have hands : ∀ ls : List Nat, onceOf (ls.map (Exchange.hand · c)) = [] := fun ls => by
    induction ls with
    | nil => rfl
    | cons l ls ih => exact ih
  unfold Numbers.began
  split
  · cases ok <;> rfl
  · cases ok with
    | false => rfl
    | true =>
      show Exchange.start c true :: onceOf (_ ++ _) = _
      rw [onceOf_append, if_pos rfl, hands]
      rfl

/-- What a statement of a thin form does itself of that kind. -/
def Form.once (num : Numbers) : Form → List Name → List Exchange
  | .start, [j, _] => [.start (num j) true]
  | _, _ => []

/-- The places of a block for them, in its order. -/
def Body.once (num : Numbers) : Body → List Exchange
  | .done | .ret => []
  | .letNum _ _ _ _ k | .setNum _ _ k | .letLoad _ _ _ _ k | .setLoad _ _ _ k | .store _ _ _ k | .free _ k
  | .assert _ k | .send _ _ k => k.once num
  | .ask _ q _ k => .ask (num q) :: k.once num
  | .alloc _ _ _ h k | .poll _ _ _ _ h k | .ite _ h k | .loop _ _ _ h k => h.once num ++ k.once num
  | .alt _ t e k => t.once num ++ e.once num ++ k.once num
  | .more f _ xs _ b e k =>
    f.once num xs ++ b.once num ++ e.once num ++ k.once num

/-- In a loop there is no such place. -/
theorem placesOk_once : ∀ {b : Body}, b.placesOk true = true → b.once num = []
  | .done, _ | .ret, _ => rfl
  | .letNum _ _ _ _ k, h | .setNum _ _ k, h | .letLoad _ _ _ _ k, h | .setLoad _ _ _ k, h | .store _ _ _ k, h
  | .free _ k, h | .assert _ k, h | .send _ _ k, h => placesOk_once (b := k) h
  | .ask .., h => by cases h
  | .alloc .., h => by cases h
  | .poll _ _ _ _ a k, h | .ite _ a k, h | .loop _ _ _ a k, h => by
    have h := Bool.and_eq_true_iff.mp h
    rw [Body.once, placesOk_once (b := a) h.1, placesOk_once (b := k) h.2]
    rfl
  | .alt _ t e k, h => by
    have h := Bool.and_eq_true_iff.mp h
    have h' := Bool.and_eq_true_iff.mp h.1
    rw [Body.once, placesOk_once (b := t) h'.1, placesOk_once (b := e) h'.2, placesOk_once (b := k) h.2]
    rfl
  | .more f _ xs _ b e k, h => by
    have h := Bool.and_eq_true_iff.mp h
    have h' := Bool.and_eq_true_iff.mp h.1
    have h2 := Bool.and_eq_true_iff.mp h'.1
    rw [Body.once, placesOk_once (b := b) h2.2, placesOk_once (b := e) h'.2, placesOk_once (b := k) h.2]
    cases f <;> first | rfl | cases h2.1

/-- A run goes to these places in the order of the block, to each once. -/
theorem once_of_run (h : Run num s b tr o) : ∀ {i : Bool}, b.placesOk i = true →
    (onceOf tr).Sublist (b.once num) := by
  have left : ∀ {a c l : List Exchange}, l.Sublist a → l.Sublist (a ++ c) := fun h =>
    h.trans (List.sublist_append_left _ _)
  have right : ∀ {a c l : List Exchange}, l.Sublist c → l.Sublist (a ++ c) := fun h =>
    h.trans (List.sublist_append_right _ _)
  have both : ∀ {a c : List Exchange} {t t' : List Exchange}, (onceOf t).Sublist a → (onceOf t').Sublist c →
      (onceOf (t ++ t')).Sublist (a ++ c) := fun h h' => by
    rw [onceOf_append]
    exact h.append h'
  induction h with
  | cut | wrong | done | askSent | startHeld | lockWrong => exact fun _ => List.nil_sublist _
  | ret => exact fun _ => by rw [onceOf_ends (closing_end (List.prefix_refl _))]; exact List.nil_sublist _
  | retCut _ _ hp => exact fun _ => by rw [onceOf_ends (closing_end hp)]; exact List.nil_sublist _
  | looking => exact fun _ => by rw [onceOf_missed]; exact List.nil_sublist _
  | letNum _ _ ih | letLoad _ _ _ _ ih | assert _ _ ih | send _ _ ih | setNum _ _ _ ih | setLoad _ _ _ _ _ ih
  | store _ _ _ _ _ ih | free _ _ ih => exact fun hp => ih hp
  | granted _ _ ih => exact fun hp => right (ih (Bool.and_eq_true_iff.mp hp).2)
  | refused _ _ _ ih | refusedOn _ _ ih =>
    exact fun hp => left (ih (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hp).1).2)
  | ask _ _ ih => exact fun hp => (ih (Bool.and_eq_true_iff.mp hp).2).cons₂ _
  | answered _ _ _ _ ih =>
    intro i hp
    rw [onceOf_append, onceOf_missed]
    exact right (ih (Bool.and_eq_true_iff.mp hp).2)
  | late _ _ _ ih | lateOn _ _ ih =>
    intro i hp
    rw [onceOf_append, onceOf_missed]
    exact left (ih (Bool.and_eq_true_iff.mp hp).1)
  | @ite _ _ _ b t k _ _ _ _ _ _ ih1 ih2 =>
    intro i hp
    have hp := Bool.and_eq_true_iff.mp hp
    refine both ?_ (ih2 hp.2)
    cases b with
    | true => exact ih1 hp.1
    | false => exact (ih1 (i := i) rfl).trans (List.nil_sublist _)
  | @iteStop _ _ b t k _ _ _ _ _ ih =>
    intro i hp
    refine left ?_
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
    refine left (a := t.once num ++ e.once num) ?_
    cases b with
    | true => exact left (ih hp1.1)
    | false => exact right (ih hp1.2)
  | loopEnd _ _ _ ih => exact fun hp => right (ih (Bool.and_eq_true_iff.mp hp).2)
  | loopPass _ _ _ _ _ _ _ _ ih1 ih2 =>
    intro i hp
    have hb := (Bool.and_eq_true_iff.mp hp).1
    have h1 := ih1 hb
    rw [placesOk_once hb] at h1
    rw [onceOf_append, List.sublist_nil.mp h1]
    exact ih2 hp
  | loopStop _ _ _ _ _ ih | loopWrong _ _ _ _ _ ih => exact fun hp => left (ih (Bool.and_eq_true_iff.mp hp).1)
  | started _ ih =>
    intro i hp
    rw [onceOf_append, onceOf_began]
    exact (right (ih (Bool.and_eq_true_iff.mp hp).2)).cons₂ _
  | @startCut _ _ j _ _ _ _ _ ok _ h =>
    intro i hp
    refine left (left (left ((h.sublist.filter _).trans ?_)))
    show (onceOf _).Sublist _
    rw [onceOf_began]
    cases ok with
    | true => exact .refl _
    | false => exact List.nil_sublist _
  | startRefused _ _ ih | startRefusedOn _ ih =>
    intro i hp
    rw [onceOf_append, onceOf_began]
    exact left (right (ih (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hp).1).2))
  | @locked _ _ _ _ x _ _ _ _ _ _ v _ _ tr' _ _ _ _ _ ih1 ih2 =>
    intro i hp
    obtain ⟨hp, hk⟩ := Bool.and_eq_true_iff.mp hp
    exact both (t' := .unlock (num x) (some v) :: tr')
      (left (ih1 (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hp).1).2)) (ih2 hk)
  | lockedStop _ _ _ ih | lockedCut _ _ ih =>
    exact fun hp => left (left (ih (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hp).1).1).2))
  | waited _ _ ih => exact fun hp => right (ih (Bool.and_eq_true_iff.mp hp).2)

theorem asksOf_once : ∀ tr : List Exchange, asksOf (onceOf tr) = asksOf tr
  | [] => rfl
  | e :: tr => by
    have h := asksOf_once tr
    rcases e with _ | _ | _ | _ | ⟨_, _ | _⟩ | _ | _ | _ <;> first | exact h | exact congrArg (_ :: ·) h

theorem Form.once_asks (f : Form) (xs : List Name) : asksOf (f.once num xs) = [] := by
  cases f <;> rcases xs with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rfl

theorem once_asked : ∀ b : Body, asksOf (b.once num) = b.asked.map num
  | .done | .ret => rfl
  | .letNum _ _ _ _ k | .setNum _ _ k | .letLoad _ _ _ _ k | .setLoad _ _ _ k | .store _ _ _ k | .free _ k
  | .assert _ k | .send _ _ k => once_asked k
  | .ask _ q _ k => congrArg (num q :: ·) (once_asked k)
  | .alloc _ _ _ a k | .poll _ _ _ _ a k | .ite _ a k | .loop _ _ _ a k => by
    rw [Body.once, Body.asked, asksOf_append, List.map_append, once_asked a, once_asked k]
  | .alt _ t e k => by
    rw [Body.once, Body.asked, asksOf_append, asksOf_append, List.map_append, List.map_append, once_asked t,
      once_asked e, once_asked k]
  | .more f _ xs _ b e k => by
    rw [Body.once, Body.asked, asksOf_append, asksOf_append, asksOf_append, List.map_append, List.map_append,
      once_asked b, once_asked e, once_asked k, f.once_asks]
    rfl

/-- A run asks its questions in the order of the block, each at its place once. -/
theorem asks_of_run (h : Run num s b tr o) {i : Bool} (hp : b.placesOk i = true) :
    (asksOf tr).Sublist (b.asked.map num) := by
  rw [← asksOf_once, ← once_asked]
  exact (once_of_run h hp).filterMap _

end Gabbro.Core.Lang.M0a
