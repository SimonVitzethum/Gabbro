module

public import Core.Lang.M0a.Proofs.Image.Several.Crew.Land
public import Core.Lang.M0a.Proofs.Image.Several.Supply

/-
  All threads of a run together (`Crew`): each that runs is at a place of the text, and each that another one started
  and has not waited for yet runs with what it is to leave, or has ended and left it (`Linked`). A step of one thread
  keeps this for the others.
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

/-- Thread `j` is as the one that started it knows: it runs and is to leave what `K` says, or it ended and left it. -/
def Linked (D : Nat → Deal) (B : Book) (s : SState) (j : Nat) (K : Kid) : Prop :=
  ∃ u, s.threads j = some u ∧ u.entry = K.entry ∧ (u.done = false ∧ (D j).due = K.brings ∨
    (∃ i, B.done j = some i) ∧ K.brings (fun b => B.own b = some j) (mask (fun b => B.own b = some j) s.mem))

/-- What the running threads have agreed, `D`, fits the books and the state, and one thread alone waits for each. -/
structure Bound (D : Nat → Deal) (B : Book) (s : SState) : Prop where
  kids : ∀ k t, s.threads k = some t → t.done = false → ∀ j K, (D k).kids j = some K → Linked D B s j K
  once : ∀ k k' t t' j, s.threads k = some t → t.done = false → s.threads k' = some t' → t'.done = false →
    (D k).kids j ≠ none → (D k').kids j ≠ none → k = k'

/-- Every thread that runs is at a place of the text, with what it has agreed. -/
structure Crew (tr : STrace) (img : SImage) (os : Os) (W : Sites) (P : Nat → Sight → Prop) (D : Nat → Deal) (n : Nat)
    (B : Book) (s : SState) : Prop where
  few : Few s
  each : ∀ k t, s.threads k = some t → t.done = false → ∃ σ, Sees tr img W n B s k t σ ∧ P k σ ∧ σ.deal = D k
  bound : Bound D B s
  land : ∀ e, tr[n]? = some (s, e) → Land tr img os W n B s

/-- The event ends no thread. -/
def NoEnd (os : Os) (e : SEv) : Prop := ∀ j nn args r ps, e = .call j nn args r ps → os.exits nn = false

variable {tr : STrace} {img : SImage} {os : Os} {hw : SHw} {W : Sites} {B B' : Book} {D D' : Nat → Deal} {K : Kid}
  {i j k n : Nat} {s s' : SState} {t t' : Thread} {e : SEv} {P P₀ : Nat → Sight → Prop} {σ : Sight}
  {x : Nat → Option Nat}

/-- A thread that ended does nothing. -/
theorem World.quiet (hw' : World tr img W n B s) (ho : Ordered tr img W n B) (hn : tr[n]? = some (s, e))
    (hs : SStep img.code os hw s e s') (hc : Calm e) (hd : B.done k = some i) : Else e k := fun h => by
  obtain ⟨⟨u, h1, h2⟩, h3⟩ := hw'.over hd
  have run : ∀ {t}, s.threads k = some t → t.done = false → False := fun h4 h5 => by
    cases h1.symm.trans h4
    cases h2.symm.trans h5
  have hs2 := hs
  cases hs with
  | exec h4 h5 => cases h; exact run h4 h5
  | call h4 h5 => cases h; exact run h4 h5
  | wait h4 h5 => cases h; exact run h4 h5
  | flush h4 h5 => cases h; exact run h4 h5
  | intr h4 h5 => cases h; exact run h4 h5
  | miss h4 h5 => cases h; exact run h4 h5
  | glitch _ _ h4 h5 => cases h; exact run h4 h5
  | drain =>
    cases h
    obtain ⟨a, a1, a2, a3, a4⟩ := hw'.held
    obtain ⟨m, b1, _⟩ := (a4 k).arrives hn hs2 a1 a2 a3
    exact h3 (ho.pend k m (b1 ▸ List.mem_cons_self)).2.2.1
  | _ => first | exact hc.elim | cases h

/-- That a thread ended stays in the books. -/
theorem Act.ended (h : Act tr img os W n B s e s' B') (hcr : e ≠ .crash) (he : Else e k) (hd : B.done k = some i) :
    B'.done k = some i := by
  cases h with
  | finish h1 =>
    subst h1
    exact (if_neg fun h2 => he (congrArg some h2.symm)).trans hd
  | crash h1 => exact absurd h1 hcr
  | _ => exact hd

/-- What is agreed with a thread stays while no step waits for it, if it leaves at its end what it is to leave. -/
theorem Linked.goes (h : Linked D B s j K) (ha : Act tr img os W n B s e s' B') (hw' : World tr img W n B s)
    (ho : Ordered tr img W n B) (hn : tr[n]? = some (s, e)) (hs : SStep img.code os hw s e s') (hc : Calm e)
    (hcr : e ≠ .crash) (hD : (D' j).due = (D j).due)
    (hj : ∀ i, B.done j = some i → ∀ b, B'.own b = some j ↔ B.own b = some j)
    (hx : ∀ nn args r ps, e = .call j nn args r ps → os.exits nn = true → (∃ i, B'.done j = some i) ∧
      (D j).due (fun b => B'.own b = some j) (mask (fun b => B'.own b = some j) s'.mem)) :
    Linked D' B' s' j K := by
  obtain ⟨u, h1, h2, h3⟩ := h
  obtain ⟨u', h4, h5, h6⟩ := calm_thread hs hc h1
  refine ⟨u', h4, h5.trans h2, ?_⟩
  rcases h3 with ⟨h3, h7⟩ | ⟨⟨i, h3⟩, h7⟩
  · rcases h6 with h6 | ⟨_, _, _, _, h6, h8, _⟩
    · exact .inl ⟨h6.trans h3, hD.trans h7⟩
    · exact .inr (h7 ▸ hx _ _ _ _ h6 h8)
  · have he := hw'.quiet ho hn hs hc h3
    refine .inr ⟨⟨i, ha.ended hcr he h3⟩, ?_⟩
    rw [show (fun b => B'.own b = some j) = fun b => B.own b = some j from funext fun b => propext (hj i h3 b),
      mask_congr fun b hb => ha.keeps ho hw' hs hcr he hb]
    exact h7

/-- A thread that runs after a calm step ran before, if it was there. -/
theorem ran_before (hs : SStep img.code os hw s e s') (hc : Calm e) (h : s.threads k ≠ none)
    (h1 : s'.threads k = some t') (h2 : t'.done = false) : ∃ t, s.threads k = some t ∧ t.done = false := by
  obtain ⟨t, h3⟩ := Option.ne_none_iff_exists'.mp h
  obtain ⟨u, h4, _, h5⟩ := calm_thread hs hc h3
  cases h1.symm.trans h4
  exact ⟨t, h3, h5.elim (fun h6 => h6.symm.trans h2) fun ⟨_, _, _, _, _, _, h6⟩ => h6⟩

/-- A step that starts no thread, ends none and waits for none keeps what is agreed. -/
theorem Bound.same (h : Bound D B s) (ha : Act tr img os W n B s e s' B') (hw' : World tr img W n B s)
    (ho : Ordered tr img W n B) (hn : tr[n]? = some (s, e)) (hs : SStep img.code os hw s e s') (hc : Calm e)
    (hcr : e ≠ .crash) (hj : NoJoin tr img n) (hq : NoEnd os e)
    (h0 : ∀ j, s.threads j = none → s'.threads j = none) : Bound D B' s' := by
  have old : ∀ {k t'}, s'.threads k = some t' → t'.done = false → ∃ t, s.threads k = some t ∧ t.done = false :=
    fun h1 h2 => ran_before hs hc (fun h3 => by cases (h0 _ h3).symm.trans h1) h1 h2
  refine ⟨fun k t h1 h2 j K h3 => ?_, fun k k' t t' j h1 h2 h3 h4 => ?_⟩
  · obtain ⟨t, h4, h5⟩ := old h1 h2
    refine (h.kids k t h4 h5 j K h3).goes ha hw' ho hn hs hc hcr rfl
      (fun i h6 => ha.owns ho hw' hn hcr (.inr ⟨⟨i, h6⟩, hj⟩) (hw'.quiet ho hn hs hc h6)) fun _ _ _ _ h6 h7 => ?_
    cases (hq _ _ _ _ _ h6).symm.trans h7
  · obtain ⟨_, h5, h6⟩ := old h1 h2
    obtain ⟨_, h7, h8⟩ := old h3 h4
    exact h.once k k' _ _ j h5 h6 h7 h8

/-- What holds of the bytes of no range goes on. -/
theorem Crew.lands (hI : Crew tr img os W P D n B s) (ha : Act tr img os W n B s e s' B') (hw' : World tr img W n B s)
    (ho : Ordered tr img W n B) (hun : ∀ n args, os.unmaps n args = img.io.unmaps n args)
    (hn : tr[n]? = some (s, e)) (hs : SStep img.code os hw s e s') (hcr : e ≠ .crash) {e' : SEv}
    (hn1 : tr[n + 1]? = some (s', e')) : Land tr img os W (n + 1) B' s' := by
  refine (hI.land e hn).goes ha hw' ho hun hn (fun h1 h2 => ?_) hs hcr
  subst h1
  obtain ⟨t, _, _, h3, h4, h5, _⟩ := step_call hs
  subst h3 h4 h5
  obtain ⟨t', h6, h7⟩ := call_drained (os := os) (hw := hw) (s := s) (t := t) (by rw [h2]; rfl)
  exact quits_of hn1 (thread_call hn) h6 ((bufOf_some h6).trans h7)

/-- The step of one thread, seen by the others: they stay at their places `P₀`, which are places `P`. -/
theorem Crew.on (hI : Crew tr img os W P₀ D n B s)
    (hP : ∀ j τ, j ≠ k → s.threads j ≠ none → P₀ j τ → P j τ) (ha : Act tr img os W n B s e s' B') (hw' : World tr img
        W n B s)
    (ho : Ordered tr img W n B) (hn : tr[n]? = some (s, e)) (hs : SStep img.code os hw s e s')
    (hc : Calm e) (hcr : e ≠ .crash) (h1 : ∀ j, j ≠ k → Else e j)
    (hD : ∀ j, j ≠ k → s.threads j ≠ none → D' j = D j)
    (h2 : ∀ j u, s.threads j = none → s'.threads j = some u →
      ∃ σ, Sees tr img W (n + 1) B' s' j u σ ∧ P j σ ∧ σ.deal = D' j)
    (h3 : ∀ t', s'.threads k = some t' → t'.done = false →
      ∃ σ, Sees tr img W (n + 1) B' s' k t' σ ∧ P k σ ∧ σ.deal = D' k)
    (h4 : Bound D' B' s') (hun : ∀ n args, os.unmaps n args = img.io.unmaps n args) :
    Crew tr img os W P D' (n + 1) B' s' := by
  refine ⟨hI.few.goes hs hc, fun j t' h5 h6 => ?_, h4, fun _ => hI.lands ha hw' ho hun hn hs hcr⟩
  by_cases hj : j = k
  · subst hj
    exact h3 t' h5 h6
  · cases h7 : s.threads j with
    | none => exact h2 j t' h7 h5
    | some t =>
      cases (other_thread hs hc (h1 j hj) h7).symm.trans h5
      obtain ⟨σ, h8, h9, h10⟩ := hI.each j _ h7 h6
      have h11 : s.threads j ≠ none := by rw [h7]; exact nofun
      exact ⟨σ, h8.stays ha ho hw' hn hs hcr (live_of hw' h7 h6) (h1 j hj), hP j σ hj h11 h9, h10.trans (hD j hj
          h11).symm⟩

end Gabbro.Core.S.Ledger
