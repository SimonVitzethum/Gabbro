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

/-- What a statement of a thin form does itself of that kind. -/
def Form.once (num : Name → Nat) : Form → List Name → List Exchange
  | .start, [j, _] => [.start (num j) true]
  | _, _ => []

/-- The places of a block for them, in its order. -/
def Body.once (num : Name → Nat) : Body → List Exchange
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
  | cut | wrong | done | ret | askSent => exact fun _ => List.nil_sublist _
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
    exact (right (ih (Bool.and_eq_true_iff.mp hp).2)).cons₂ _
  | startRefused _ _ ih | startRefusedOn _ ih =>
    exact fun hp => left (right (ih (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hp).1).2))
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
  | started _ ih | waited _ _ ih => exact right ih
  | startRefused _ _ ih | startRefusedOn _ ih => exact left (right ih)

end Gabbro.Core.Lang.M0a
