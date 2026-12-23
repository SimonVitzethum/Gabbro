module

public import Core.Lang.M0a.Proofs.A.Asks

/-
  A run of the source looks only for answers to questions it asked before.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

variable {num : Name → Nat} {s s' : Vals} {A B : List Nat} {t tr : List Exchange} {q : Nat} {b : Body}

/-- Every look is for the answer to a question asked before it, or to one in `A`. -/
def Voiced : List Nat → List Exchange → Prop
  | _, [] => True
  | A, .look q _ :: tr => q ∈ A ∧ Voiced A tr
  | A, .ask q :: tr => Voiced (q :: A) tr
  | A, _ :: tr => Voiced A tr

theorem Voiced.mono : ∀ {A B : List Nat} {t : List Exchange}, Voiced A t → A ⊆ B → Voiced B t
  | _, _, [], _, _ => trivial
  | _, _, .look _ _ :: t, h, hs => ⟨hs h.1, Voiced.mono (t := t) h.2 hs⟩
  | _, _, .ask _ :: t, h, hs => Voiced.mono (t := t) h (List.cons_subset_cons _ hs)
  | _, _, .send .. :: t, h, hs | _, _, .room .. :: t, h, hs
  | _, _, .start .. :: t, h, hs | _, _, .wait _ :: t, h, hs
  | _, _, .mark _ :: t, h, hs | _, _, .require _ :: t, h, hs => Voiced.mono (t := t) h hs

theorem voiced_join : ∀ {A : List Nat} {t : List Exchange}, Voiced A t → Voiced (asksOf t ++ A) tr → Voiced A (t ++ tr)
  | _, [], _, h => h
  | _, .look _ _ :: t, h, h' => ⟨h.1, voiced_join (t := t) h.2 h'⟩
  | _, .ask _ :: t, h, h' => voiced_join (t := t) h (h'.mono fun _ hx => (List.mem_cons.mp hx).elim
      (fun hx => List.mem_append_right _ (hx ▸ List.mem_cons_self)) fun hx => (List.mem_append.mp hx).elim
        (List.mem_append_left _) fun hx => List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  | _, .send .. :: t, h, h' | _, .room .. :: t, h, h' | _, .start .. :: t, h, h'
  | _, .wait _ :: t, h, h' | _, .mark _ :: t, h, h' | _, .require _ :: t, h, h' => voiced_join (t := t) h h'

/-- The question of a last look was asked. -/
theorem voiced_last {w : Option Nat} : ∀ {A : List Nat} {t : List Exchange}, Voiced A (t ++ [.look q w]) →
    q ∈ asksOf t ∨ q ∈ A
  | _, [], h => .inr h.1
  | _, .look _ _ :: t, h => voiced_last (t := t) h.2
  | _, .ask _ :: t, h => (voiced_last (t := t) h).elim (fun h => .inl (List.mem_cons_of_mem _ h)) fun h =>
      (List.mem_cons.mp h).elim (fun h => .inl (h ▸ List.mem_cons_self)) .inr
  | _, .send .. :: t, h | _, .room .. :: t, h
  | _, .start .. :: t, h | _, .wait _ :: t, h
  | _, .mark _ :: t, h | _, .require _ :: t, h => voiced_last (t := t) h

theorem voiced_missed (h : q ∈ A) : ∀ n, Voiced A (missed q n)
  | 0 => trivial
  | n + 1 => ⟨h, voiced_missed h n⟩

/-- A run looks for the questions it waited for before or asked. -/
theorem run_voiced {o : Outcome} (h : Run num s b tr o) : ∀ {A : List Nat}, (∀ q ∈ s.waits, q ∈ A) →
    Voiced A tr ∧ ∀ s', o = .fin s' → ∀ q ∈ s'.waits, q ∈ asksOf tr ++ A := by
  have stops : ∀ {o : Outcome} {P : Vals → Prop}, o.stops → ∀ s', o = .fin s' → P s' := fun ho s' he => by
    rw [he] at ho
    exact ho.elim
  have seq : ∀ {n : Nat} {s' : Vals} {t tr : List Exchange} {o : Outcome} {A : List Nat}, Voiced A t →
      (∀ q ∈ s'.waits, q ∈ asksOf t ++ A) → (∀ {A : List Nat}, (∀ q ∈ (s'.leave n).waits, q ∈ A) →
        Voiced A tr ∧ ∀ u, o = .fin u → ∀ q ∈ u.waits, q ∈ asksOf tr ++ A) →
      Voiced A (t ++ tr) ∧ ∀ u, o = .fin u → ∀ q ∈ u.waits, q ∈ asksOf (t ++ tr) ++ A := by
    intro n s' t tr o A h1 h2 ih
    obtain ⟨h3, h4⟩ := ih fun q hq => h2 q ((waits_leave n s').subset hq)
    refine ⟨voiced_join h1 h3, fun u he q hq => ?_⟩
    rw [asksOf_append]
    rcases List.mem_append.mp (h4 u he q hq) with h | h
    · exact List.mem_append_left _ (List.mem_append_right _ h)
    · exact (List.mem_append.mp h).elim (fun h => List.mem_append_left _ (List.mem_append_left _ h))
        (List.mem_append_right _)
  have looks : ∀ {q n : Nat} {tr : List Exchange} {A : List Nat}, q ∈ A → Voiced A tr → Voiced A (missed q n ++ tr) :=
    fun {q n tr A} hq h => voiced_join (voiced_missed hq n) (by rw [asksOf_missed]; exact h)
  induction h with
  | cut | wrong | ret | askSent => exact fun _ => ⟨trivial, nofun⟩
  | done => exact fun h => ⟨trivial, fun s' he q hq => by cases he; exact h q hq⟩
  | letNum _ _ ih | letLoad _ _ _ _ ih | assert _ _ ih | send _ _ ih | granted _ _ ih | loopEnd _ _ _ ih | started _ ih
        => exact ih
  | setNum _ _ _ ih | setLoad _ _ _ _ _ ih | store _ _ _ _ _ ih | free _ _ ih
  | waited _ _ ih =>
    exact fun h => ih fun q hq => h q ((waits_put _).subset hq)
  | refused _ _ ho ih | startRefused _ ho ih | iteStop _ _ ho ih | altStop _ _ ho ih => exact fun h => ⟨(ih h).1,
        stops ho⟩
  | refusedOn _ _ ih | startRefusedOn _ ih | loopWrong _ _ _ _ _ ih => exact fun h => ⟨(ih h).1, nofun⟩
  | loopStop _ _ _ _ ho ih => exact fun h => ⟨(ih h).1, stops ho⟩
  | @ask _ _ q _ _ _ _ _ _ _ ih =>
    intro A h
    obtain ⟨h1, h2⟩ := ih (A := num q :: A) fun r hr => (List.mem_cons.mp hr).elim (fun h => h ▸ List.mem_cons_self)
      fun hr => List.mem_cons_of_mem _ (h r hr)
    refine ⟨h1, fun s' he r hr => ?_⟩
    rcases List.mem_append.mp (h2 s' he r hr) with h | h
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)
    · exact (List.mem_cons.mp h).elim (fun h => h ▸ List.mem_cons_self) fun h =>
        List.mem_cons_of_mem _ (List.mem_append_right _ h)
  | answered hq _ _ _ ih =>
    intro A h
    have hw := h _ (quest_waits hq)
    obtain ⟨h1, h2⟩ := ih fun q hq => h q ((waits_put _).subset hq)
    refine ⟨looks hw ⟨hw, h1⟩, fun s' he r hr => ?_⟩
    rw [asksOf_append, asksOf_missed]
    exact h2 s' he r hr
  | late hq _ ho ih =>
    exact fun h => ⟨looks (h _ (quest_waits hq)) (ih fun q hq => h q ((waits_put _).subset hq)).1, stops ho⟩
  | lateOn hq _ ih =>
    exact fun h => ⟨looks (h _ (quest_waits hq)) (ih fun q hq => h q ((waits_put _).subset hq)).1, nofun⟩
  | looking hq _ => exact fun h => ⟨voiced_missed (h _ (quest_waits hq)) _, nofun⟩
  | ite _ _ _ ih1 ih2 | alt _ _ _ ih1 ih2 | loopPass _ _ _ _ _ _ _ _ ih1 ih2 =>
    exact fun h => seq (ih1 h).1 ((ih1 h).2 _ rfl) ih2

/-- Where a run of a program looks for an answer, it has asked the question. -/
theorem Prog.asked_before {p : Prog} {o : Outcome} {w : Option Nat} (h : p.Runs num (t ++ [.look q w]) o) :
    q ∈ asksOf t := by
  have quiet : ∀ {l : List Exchange}, (∀ x ∈ l, x.OfOrder) → Voiced [] l ∧ asksOf l = [] := by
    intro l h
    induction l with
    | nil => exact ⟨trivial, rfl⟩
    | cons x l ih =>
      have h1 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
      have := h x List.mem_cons_self
      cases x <;> first | exact h1 | exact this.elim
  have ho := openingFrom_order p.point p.statics 1
  rcases h with ⟨_, h⟩ | ⟨tr', he, h⟩
  · exact (ho _ (h.subset (List.mem_append_right _ (.head _)))).elim
  · refine (voiced_last (A := []) (w := w) ?_).elim id nofun
    rw [he]
    refine voiced_join (quiet ho).1 ?_
    rw [Prog.opening, (quiet ho).2]
    exact (run_voiced h nofun).1

end Gabbro.Core.Lang.M0a
