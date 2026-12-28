module

public import Core.Trusted.Proofs.Runs.Flow.Same.Veil.SecureA
public import Core.Trusted.Proofs.Runs.Flow.Same.Veil.Related
public import Core.Trusted.Proofs.Runs.Flow.SameChoice

/-
  Two steps from states an observer cannot tell apart, chosen alike as far as the observer sees, lead to states it
  cannot tell apart (`CStepOrWait.beside_of_pick`).
-/

@[expose] public section

namespace Gabbro.Core.Ref

variable {code : Code} {hw : Hw} {decl : Decl} {Γ : Nat → Bound} {ℓ : Nat} {u u' v v' : CSys} {e e' : Option CEv}

/-- The handles an outside write names reach cells an observer may read. -/
def ShownWrite (ℓ : Nat) (p : Choice) : Prop :=
  ∀ c via ev a d, p.1 = some (.env (.access c via ev a d)) → Flows (cellLabel p.2.ref via) ℓ

theorem State.Beside.cellLabel {s s' : State} (h : s.Beside ℓ s') (via : Cap) : cellLabel s' via = cellLabel s via := by
  rw [h.same]
  rfl

theorem ChoiceBeside.shownWrite {p p' : Choice} (h : ChoiceBeside decl Γ ℓ p p') (hp : ShownWrite ℓ p) :
    ShownWrite ℓ p' := by
  intro c via ev a d h1
  obtain ⟨⟨-, h2⟩ | ⟨e, e', h2, h3, h4, -⟩, h5⟩ := h
  · cases h2.symm.trans h1
  · cases h3.symm.trans h1
    rw [h5.ref.cellLabel]
    cases e with
    | env r =>
      have h6 := CEv.env.inj h4
      cases r <;> cases h6
      exact hp _ _ _ _ _ h2
    | _ => cases h4

/-- All a pick shows of two steps is the same, but for what a crash leaves. -/
def AlikePick (ℓ : Nat) (p p' : Choice) : Prop :=
  actOf p.1 = actOf p'.1 ∧ allocBase p.1 = allocBase p'.1 ∧ glitchOf p.1 = glitchOf p'.1 ∧ pickOf ℓ p = pickOf ℓ p' ∧
    allocOutcome p.1 = allocOutcome p'.1 ∧ allocContent p.1 = allocContent p'.1 ∧ toldOf p.1 = toldOf p'.1

theorem AlikePick.match_ {p p' q : Choice} (h : AlikePick ℓ p p') (hr : restartOf p = restartOf p')
    (hp : PickMatch ℓ p q) : PickMatch ℓ p' q := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := h
  unfold PickMatch SameLeft at *
  rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← hr]
  exact hp

/-- What a pick shows does not tell two steps apart that show an observer the same. -/
theorem ChoiceBeside.pick {p p' : Choice} (h : ChoiceBeside decl Γ ℓ p p')
    (hn : ∀ c m ch rel a, p.1 ≠ some (.env (.send c m ch rel a))) : AlikePick ℓ p p' := by
  obtain ⟨h1, h5⟩ := h
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := p'
  dsimp only at h1 h5
  have same : p1 = q1 → AlikePick ℓ (p1, p2) (q1, q2) := by
    rintro rfl
    refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
    unfold pickOf
    dsimp only
    split <;> first | rfl | rw [h5.ref.cellLabel]
  rcases h1 with ⟨rfl, rfl⟩ | ⟨e, e', rfl, rfl, h4, -⟩
  · exact same rfl
  cases e with
  | act c r v d cell w rd =>
    cases e' with
    | act c' r' v' d' cell' w' rd' =>
      injection h4 with h6 h7 h8 h9 h10 h11 h12
      subst h6; subst h8; subst h9; subst h10; subst h11; subst h12
      cases r with
      | none =>
        cases Option.map_eq_none_iff.mp h7
        exact same rfl
      | some r =>
        obtain ⟨q, rfl, h13⟩ := Option.map_eq_some_iff.mp h7
        rcases Step.of_hide h13 with rfl | ⟨_, _, _, _, _, _, rfl, rfl, -⟩ | ⟨_, _, _, rfl, rfl, -⟩
        · exact same rfl
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | _ => cases h4
  | env r =>
    cases e' with
    | env q =>
      rcases Step.of_hide (CEv.env.inj h4) with rfl | ⟨_, _, _, _, _, _, rfl, rfl, -⟩ |
          ⟨c, m, m', rfl, rfl, h6⟩
      · exact same rfl
      · exact (hn _ _ _ _ _ rfl).elim
      · obtain ⟨h7, h8, h9⟩ := Msg.of_hide h6
        refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
        obtain ⟨q, lb, py⟩ := m
        obtain ⟨q', lb', py'⟩ := m'
        dsimp only at h7 h8 h9
        subst h7; subst h8
        unfold pickOf
        dsimp only
        by_cases hf : Flows lb' ℓ
        · rw [h9 hf]
        · rw [if_neg hf, if_neg hf]
    | _ => cases h4
  | _ => cases e' <;> first | (cases h4; exact same rfl) | cases h4

theorem pickOf_none {p : Choice} (h : pickOf ℓ p = none) : p.1 = none := by
  obtain ⟨e, v⟩ := p
  unfold pickOf at h
  dsimp only at h ⊢
  split at h <;> first | exact h | cases h | (split at h <;> cases h)

/-- What shows as a crash is one. -/
theorem pickOf_crash {p : Choice} {r : Step} (hr : r = .crash ∨ r = .crashWarm) (h : pickOf ℓ p = some (.env r)) :
    p.1 = some (.env r) := by
  obtain ⟨e, v⟩ := p
  unfold pickOf at h
  dsimp only at h ⊢
  split at h
  · cases h
  · cases h
  · split at h
    · exact h
    · cases h
      rcases hr with h | h <;> cases h
  · split at h
    · exact h
    · cases h
      rcases hr with h | h <;> cases h
  · exact h

/-- What shows as an answer is one, the same but for a payload above the observer. -/
theorem pickOf_recv {p : Choice} {c : Ctx} {m : Msg} {v : CSys}
    (h : pickOf ℓ p = pickOf ℓ (some (.env (.recv c m)), v)) :
    ∃ m', p.1 = some (.env (.recv c m')) ∧ m'.hide ℓ = m.hide ℓ := by
  obtain ⟨e, w⟩ := p
  have h1 : pickOf ℓ (some (.env (.recv c m)), v) = some (.env (.recv c (m.hide ℓ))) := by
    unfold pickOf Msg.hide
    dsimp only
    split <;> rfl
  rw [h1] at h
  unfold pickOf at h
  dsimp only at h ⊢
  have idem : (m.hide ℓ).hide ℓ = m.hide ℓ := (Beside.Choice.zero ℓ).hide m
  split at h
  · cases h
  · cases h
  · split at h
    · exact ⟨_, h, idem⟩
    · rename_i m' hf
      injection h with h
      injection h with h
      injection h with h2 h3
      subst h2
      refine ⟨m', rfl, ?_⟩
      rw [← h3]
      unfold Msg.hide
      rw [if_neg hf]
  · split at h
    · exact ⟨_, h, idem⟩
    · cases h
  · exact ⟨_, h, idem⟩

/-- Two crashes that leave the same registers lead to states beside each other. -/
theorem CStep.beside_crash (hc : code.Levelled decl Γ) (h : u.Beside decl Γ ℓ u') {r : Step}
    (hr : r = .crash ∨ r = .crashWarm) (hx : CStep code decl hw u (some (.env r)) v)
    (hx' : CStep code decl hw u' (some (.env r)) v') (hl : v.ctl = v'.ctl) :
    ChoiceBeside decl Γ ℓ (some (.env r), v) (some (.env r), v') := by
  cases hx with
  | env h1 h2 =>
    cases hx' with
    | env h3 h4 =>
      cases hl
      have hn : ∀ c m, r ≠ .recv c m := fun c m h => by rcases hr with h5 | h5 <;> cases h5.symm.trans h
      have hu : r.Uncited := by rcases hr with rfl | rfl <;> exact trivial
      refine ⟨.inr ⟨_, _, rfl, rfl, rfl, fun q hq => by cases List.mem_singleton.mp hq; exact hu⟩,
        h.ref.apply_same r hn, fun c => ?_, h.uarch, h.timeline, h.told.apply (fun c m h => (hn c m h).elim)
            fun s h => ?_⟩
      · rcases h2.1 hr c with h5 | h5
        · exact hc.entry h5.1
        · exact hc.entry (c := c) (congrArg Ctl.pc h5)
      · rcases hr with h5 | h5 <;> cases h5.symm.trans h

theorem restartOf_none {e : Option CEv} {v : CSys} (h1 : e ≠ some (.env .crash)) (h2 : e ≠ some (.env .crashWarm)) :
    restartOf (e, v) = none := by
  unfold restartOf
  dsimp only
  split
  · exact (h1 rfl).elim
  · exact (h2 rfl).elim
  · rfl

/-- Two answers that look alike to an observer lead to states beside each other. -/
theorem CStep.beside_recv (hc : code.Levelled decl Γ) (hh : hw.Even) (hS : hw.Still) (h : u.Beside decl Γ ℓ u')
    {c : Ctx} {m m' : Msg} (hm : m'.hide ℓ = m.hide ℓ) (hx : CStep code decl hw u (some (.env (.recv c m))) v)
    (hx' : CStep code decl hw u' (some (.env (.recv c m'))) v') :
    ChoiceBeside decl Γ ℓ (some (.env (.recv c m)), v) (some (.env (.recv c m')), v') := by
  have hq : m'.payload < 2 ^ 64 := by
    cases hx' with
    | env h1 _ => exact h1.2.2.1
  have hf : Beside.Choice ℓ fun n => if n = m then m' else n := by
    refine ⟨fun n => ?_, fun n hn => ?_⟩
    · show (if n = m then m' else n).hide ℓ = _
      split
      · subst_vars; exact hm
      · rfl
    · show (if n = m then m' else n).payload < _
      split
      · exact hq
      · exact hn
  obtain ⟨e2, v2, h1, h2, h3⟩ := hx.beside hc hh hS hf h
  have h4 := h2.2 c m rfl
  dsimp only at h4
  rw [if_pos rfl] at h4
  subst h4
  have h5 : v2 = v' := by
    cases h1 with
    | env _ h6 =>
      cases hx' with
      | env _ h7 =>
        rw [h6.2 ⟨nofun, nofun⟩, h7.2 ⟨nofun, nofun⟩]
  subst h5
  exact ⟨.inr ⟨_, _, rfl, rfl, h2.1, hx.uncited hc hS⟩, h3⟩

/-- **Two steps chosen alike.** From states an observer cannot tell apart, two steps that look the same to it as far as
    they are chosen lead to states it cannot tell apart. -/
theorem CStepOrWait.beside_of_pick (hc : code.Levelled decl Γ) (hh : hw.Even) (hS : hw.Still)
    (h : u.Beside decl Γ ℓ u') (hx : CStepOrWait code decl hw u e v) (hx' : CStepOrWait code decl hw u' e' v')
    (hp : PickMatch ℓ (e, v) (e', v')) (ht : ∀ x y, toldOf e = some x → toldOf e' = some y → x = y)
    (hw₁ : ShownWrite ℓ (e, v)) (hw₂ : ShownWrite ℓ (e', v')) : ChoiceBeside decl Γ ℓ (e, v) (e', v') := by
  rcases hx with hx | ⟨rfl, rfl⟩
  swap
  · have h1 : e' = none := pickOf_none (hp.2.2.2.1 rfl rfl).symm
    subst h1
    rcases hx' with hx' | ⟨-, rfl⟩
    · cases hx'
    · exact ⟨.inl ⟨rfl, rfl⟩, h⟩
  cases e with
  | none => cases hx
  | some e =>
  by_cases hcr : ∃ r, (r = .crash ∨ r = .crashWarm) ∧ e = .env r
  · obtain ⟨r, hr, rfl⟩ := hcr
    have h1 : e' = some (.env r) := by
      refine pickOf_crash (p := (e', v')) (ℓ := ℓ) hr ((hp.2.2.2.1 rfl rfl).symm.trans ?_)
      rcases hr with rfl | rfl <;> rfl
    subst h1
    refine (hx.beside_crash hc h hr (hx'.resolve_right fun h => nomatch h.1) ?_)
    have h3 := hp.2.2.2.2.2.1
    rcases hr with rfl | rfl <;> exact Option.some.inj h3
  by_cases hrc : ∃ c m, e' = some (.env (.recv c m))
  · obtain ⟨c, m, rfl⟩ := hrc
    obtain ⟨m', h1, h2⟩ := pickOf_recv (hp.2.2.2.1 hp.1 hp.2.2.1)
    cases h1
    exact hx.beside_recv hc hh hS h h2.symm (hx'.resolve_right fun h => nomatch h.1)
  obtain ⟨e2, v2, h1, h2, h3⟩ := hx.beside hc hh hS (.same ℓ) h
  have B : ChoiceBeside decl Γ ℓ (some e, v) (some e2, v2) := ⟨.inr ⟨_, _, rfl, rfl, h2.1, hx.uncited hc hS⟩, h3⟩
  have hs : ∀ c m ch rel a, some e ≠ some (.env (.send c m ch rel a)) := by
    intro c m ch rel a h4
    cases h4
    cases hx with
    | env h5 _ => exact h5.elim
  have P := B.pick hs
  have nc : ∀ r, (r = .crash ∨ r = .crashWarm) → some e2 ≠ some (.env r) := by
    intro r hr h4
    cases h4
    refine hcr ⟨r, hr, ?_⟩
    have h5 := h2.1
    cases e with
    | env q =>
      rcases hr with rfl | rfl <;> cases q <;> first | rfl | cases h5
    | _ => cases h5
  have R : restartOf (some e, v) = restartOf (some e2, v2) := by
    rw [restartOf_none (fun h => hcr ⟨_, .inl rfl, Option.some.inj h⟩)
      (fun h => hcr ⟨_, .inr rfl, Option.some.inj h⟩), restartOf_none (nc _ (.inl rfl)) (nc _ (.inr rfl))]
  have Q := P.match_ R hp
  have h4 := CStepOrWait.determined hS.stable (.inl h1) hx' Q (fun x y h5 h6 => ht x y (P.2.2.2.2.2.2.trans h5) h6)
    (fun c m h5 => ?_) (fun c m h5 => (hrc ⟨c, m, h5⟩).elim) (B.shownWrite hw₁) hw₂
  · rw [← h4]
    exact B
  · refine (hrc ?_).elim
    rw [h5] at Q
    obtain ⟨m', h6, -⟩ := pickOf_recv (p := (e', v')) (Q.2.2.2.1 rfl rfl).symm
    exact ⟨c, m', h6⟩

end Gabbro.Core.Ref
