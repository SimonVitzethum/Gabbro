module

public import Core.Trusted.Proofs.AB.Several.Kept.Leaks

/-
  Nothing leaks in an execution with several contexts (`Watch.noLeak`): what a context owes at its end it owes in the
  reading of the run beside, which has freed it before.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.AB

variable {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {x : Execution} {k₀ n : Nat} {R : Root}
  {u : CSys} {run : Run} {ix : List Nat} {L : List Ev} {t0 : Ctx → TCtl} {img ua : Nat → Nat}

section reading

variable (H : Footing code decl hw dom x k₀ n R u run ix L) (hK : RunOk decl hw dom none (R.run ++ run))
  (S : Several code decl hw dom x)
include H hK

/-- Where the reading touches a cell after the root, it made the cell after the root. -/
theorem Footing.madeSince {j : Nat} {e' : Ev} {c : Ctx} {h h' : Handle}
    (he : (mirror dom R run).event (R.run.length + j) = some e') (hn : e'.Needs c h') (hb : h'.base = h.base)
    (hg : h'.gen = h.gen) {p c' m o l pu d shp : Nat} {k : CellKind} {ly : Nat → Option (Nat × Nat)}
    (hp : (mirror dom R run).event p = some (.alloc c' h.base m h.gen o l k pu d ly shp)) : R.run.length ≤ p := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, -, -, h1, -⟩ := H.live hK (Nat.le_add_right _ _) he (H.needs hK he hn).2
  rw [hb, hg] at h1
  rw [h1 p _ _ _ _ _ (.inl ⟨_, _, _, _, hp⟩)]
  exact Nat.le_add_right _ _

include S

/-- What a context owes at its end in the execution, it owes in the reading, and the cell is of the last start. -/
theorem Footing.owes (hT : ∀ s e c h, x.event s = some e → e.Needs c h →
      ∃ m, x.cellsAt s h.base = some (m, h.gen, .live))
    {c : Ctx} {h : Handle} {j i shp shp' : Nat} (hj : ix[j]? = some i)
    (hx : x.event i = some (.endCtx c shp'))
    (he : (mirror dom R run).event (R.run.length + j) = some (.endCtx c shp)) (ho : x.Owes c h i) :
    (mirror dom R run).Owes c h (R.run.length + j) ∧
      ∀ p c' m o l k pu d ly shp, (mirror dom R run).event p = some (.alloc c' h.base m h.gen o l k pu d ly shp) →
        R.run.length ≤ p := by
  have hw' : (mirror dom R run).WellFormed := hK.wf
  have hi := H.track.above i (List.mem_of_getElem? hj)
  have hin := H.track.below i (List.mem_of_getElem? hj)
  -- what gave the handle, in the reading
  have gave : ∀ {s : Nat}, x.Gives c h s → x.Keeps c h s i → k₀ ≤ s ∧ s < i ∧ ∃ a, ix[a]? = some s ∧
      (mirror dom R run).Gives c h (R.run.length + a) ∧
        (mirror dom R run).Keeps c h (R.run.length + a) (R.run.length + j) := by
    intro s h1 h2
    have h3 := H.after hK S hi hx h1 h2
    have h4 := S.wf.hbForward _ _ h2.1
    obtain ⟨a, h5, h6⟩ := H.givesUp hK S h3 (Nat.lt_trans h4 hin) h1
    exact ⟨h3, h4, a, h5, h6, H.keeps hK S h5 hj he
      (h6.reaches hw' rfl he rfl rfl (Nat.add_lt_add_left (H.track.lt h5 hj h4) _)) h2⟩
  cases ho with
  | @made _ _ s _ h1 h2 h3 =>
    rcases h1 with ⟨_, _, _, _, _, _, _, _, h1⟩ | ⟨_, _, _, _, _, _, _, _, _, h1⟩
    swap
    · exact (S.plain _ _ h1).elim
    obtain ⟨-, -, a, -, h4, h5⟩ := gave (.inl ⟨_, _, _, _, _, _, _, _, h1, h2⟩) h3
    have hs := H.after hK S hi hx (.inl ⟨_, _, _, _, _, _, _, _, h1, h2⟩) h3
    obtain ⟨b, _, h6, h7, h8⟩ := H.mirrored hs (Nat.lt_trans (S.wf.hbForward _ _ h3.1) hin) h1 rfl
    cases h8
    have h9 : (mirror dom R run).Gives c h (R.run.length + b) := .inl ⟨_, _, _, _, _, _, _, _, h7, h2⟩
    refine ⟨.made (.inl ⟨_, _, _, _, _, _, _, _, h7⟩) h2 (H.keeps hK S h6 hj he (h9.reaches hw' rfl he rfl rfl
      (Nat.add_lt_add_left (H.track.lt h6 hj (S.wf.hbForward _ _ h3.1)) _)) h3), fun p _ _ _ _ _ _ _ _ _ h10 => ?_⟩
    rw [(agree_temporal hK).2.2.2.2.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ (.inl ⟨_, _, _, _, h10⟩) (.inl ⟨_, _, _, _, h7⟩)]
    exact Nat.le_add_right _ _
  | @give _ _ s _ d h1 h2 h3 =>
    have hg : x.Gives c h s := h1.elim (fun ⟨_, _, h⟩ => .inr (.inr (.inl ⟨_, _, _, h⟩))) fun ⟨_, h⟩ =>
      .inr (.inr (.inr (.inl ⟨_, _, h⟩)))
    obtain ⟨g1, g2, -⟩ := gave hg h3
    obtain ⟨b, e₁, g3, g4, g5, g6⟩ : ∃ b e₁, ix[b]? = some s ∧ (mirror dom R run).event (R.run.length + b) = some e₁ ∧
        ((∃ a shp, e₁ = .grant d c h a shp) ∨ ∃ shp, e₁ = .share d c h shp) ∧ e₁.Needs d h := by
      rcases h1 with ⟨_, _, h1⟩ | ⟨_, h1⟩ <;>
      · obtain ⟨b, _, g3, g4, g5⟩ := H.mirrored g1 (Nat.lt_trans g2 hin) h1 rfl
        cases g5 <;> exact ⟨b, _, g3, g4, by first | exact .inl ⟨_, _, rfl⟩ | exact .inr ⟨_, rfl⟩,
          by first | exact .inr (.inl ⟨_, _, _, rfl⟩) | exact .inr (.inr ⟨_, _, rfl⟩)⟩
    have g7 : (mirror dom R run).Gives c h (R.run.length + b) := by
      rcases g5 with ⟨_, _, rfl⟩ | ⟨_, rfl⟩
      · exact .inr (.inr (.inl ⟨_, _, _, g4⟩))
      · exact .inr (.inr (.inr (.inl ⟨_, _, g4⟩)))
    refine ⟨.give (d := d) (s := R.run.length + b) ?_ (H.running hK S g3 h2) (H.keeps hK S g3 hj he
      (g7.reaches hw' rfl he rfl rfl (Nat.add_lt_add_left (H.track.lt g3 hj g2) _)) h3),
      fun p _ _ _ _ _ _ _ _ _ h10 => H.madeSince hK g4 g6 rfl rfl h10⟩
    rcases g5 with ⟨_, _, rfl⟩ | ⟨_, rfl⟩
    · exact .inl ⟨_, _, g4⟩
    · exact .inr ⟨_, g4⟩
  | protect h1 => exact (S.plain _ _ h1).elim
  | force h1 => exact (S.plain _ _ h1).elim
  | @used _ _ g s _ e z st h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    obtain ⟨g1, -, a, g2, g3, g4⟩ := gave h1 h2
    have g5 := S.wf.hbForward _ _ h4
    have g6 : g ≤ s := h3.elim Nat.le_of_eq fun h => Nat.le_of_lt (S.wf.hbForward _ _ h)
    obtain ⟨c', h', g7, g8⟩ : ∃ c' h', e.Needs c' h' ∧ h'.base = h.base := by
      rcases h7 with h7 | h7 | h7
      · exact h7
      · have := S.plain _ _ h5
        cases e <;> first | exact h7.elim | exact this.elim
      · have := S.plain _ _ h5
        cases e <;> first | exact h7.elim | exact this.elim
    have g9 : h'.gen = h.gen := by
      obtain ⟨_, g9⟩ := hT s e c' h' h5 g7
      rw [g8, h8] at g9
      exact (congrArg (·.2.1) (Option.some.inj g9)).symm
    obtain ⟨b, e', m, p1, p2, p3, p4⟩ := H.touched hK S (Nat.le_trans g1 g6) (Nat.lt_trans g5 hin) h5 g7
    rw [g8, g9] at p4
    have p5 : e'.ctx = c := p3.ctx.symm.trans h6
    have p6 : a = b ∨ Hb (mirror dom R run) (R.run.length + a) (R.run.length + b) := by
      rcases Nat.lt_trichotomy a b with p6 | p6 | p6
      · exact .inr (g3.reaches hw' rfl p2 p5 p3.ofHw (Nat.add_lt_add_left p6 _))
      · exact .inl p6
      · refine absurd (Nat.lt_of_lt_of_le ?_ g6) (Nat.lt_irrefl s)
        rcases g3 with ⟨_, _, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ |
          ⟨_, _, h, -⟩ | ⟨_, _, _, h, -⟩ <;> exact H.strict p1 g2 h id p6
    have p7 := p3.needs g7
    refine ⟨.used g3 g4 (p6.imp_left fun h => by rw [h]) (hw'.hbSame p2 he p5 p3.ofHw rfl
      (Nat.add_lt_add_left (H.track.lt p1 hj g5) _)) p2 p5 (.inl ⟨c', h', p7, g8⟩) p4
      (H.byProgram hK S p1 h9 ?_), ?_⟩ <;>
      exact fun p _ _ _ _ _ _ _ _ _ h10 => H.madeSince hK p2 p7 g8 g9 h10

end reading

variable (W : Watch code decl hw dom t0 img ua x)
include W

theorem Watch.noLeak : NoLeak x := by
  have S := W.several
  have hP := S.plain
  refine ⟨fun i c h shp he ho => ?_, fun i c l r shp he => ⟨fun a h1 h2 => ?_, fun a h1 h2 => ?_⟩,
    fun _ _ _ _ _ he => (hP _ _ he).elim, fun _ _ _ _ _ _ he => (hP _ _ he).elim,
    fun _ _ _ _ _ _ _ he => (hP _ _ he).elim⟩ <;>
  obtain ⟨k, R, u, run, ix, L, H, h3, h4, hK, -⟩ := W.seen he rfl <;>
  obtain ⟨j, _, h5, h6, h7⟩ := H.mirrored h3 (Nat.lt_succ_self i) he rfl <;>
  cases h7 <;>
  have hw' : (mirror dom R run).WellFormed := hK.wf
  · obtain ⟨g1, g2⟩ := H.owes hK S (fun _ _ _ _ => W.touched) h5 he h6 ho
    obtain ⟨g3, g4⟩ := (agree_noLeak (ua := fun _ => 0) hK).1 _ _ _ _ h6 g1
    refine ⟨fun f hf hlt => ?_, fun ⟨hb, _⟩ => ?_⟩
    · by_cases hk : f < k
      · exact H.base.across S.wf f i hk h3 (S.wf.lt_size he)
      obtain ⟨c₁, h₁, d, shp₁, g5, g6, g7⟩ := W.ends.mp hf
      obtain ⟨a, _, g8, g9, g10⟩ := H.mirrored (Nat.le_of_not_lt hk) (Nat.lt_succ_of_lt hlt) g5 rfl
      cases g10
      exact H.order hK S g8 h5 h6 id (g3 _ (H.ends.mpr ⟨_, _, _, _, g9, g6, g7⟩)
        (Nat.add_lt_add_left (H.track.lt g8 h5 hlt) _))
    · obtain ⟨f, g5, g6⟩ := g4 ⟨H.byProgram hK S h5 hb g2, fun ⟨_, _, _, _, _, _, h, _⟩ => by cases h⟩
      obtain ⟨c₁, h₁, d, shp₁, g7, g8, g9⟩ := H.ends.mp g5
      obtain ⟨n, _, _, _, _, _, g10, g11, -⟩ := (H.uses hK g7 ⟨rfl, rfl⟩).2
      obtain ⟨_, _, _, _, g10⟩ := H.created g10
      rw [g8, g9] at g10
      obtain ⟨a, q, rfl, g12⟩ := H.origin (Nat.le_trans (g2 _ _ _ _ _ _ _ _ _ _ g10)
        (Nat.le_of_lt (hw'.hbForward _ _ g11))) g7
      obtain ⟨_, g13, g14⟩ := H.back g12 g7 id
      cases g14
      exact ⟨q, W.ends.mpr ⟨_, _, _, _, g13, g8, g9⟩, H.order hK S g12 h5 h6 id g6⟩
  · by_cases hk : a < k
    · exact .inl (h4 a _ h1 rfl hk)
    have h8 := S.wf.hbForward _ _ h2
    obtain ⟨b, _, g1, g2, g3⟩ := H.mirrored (Nat.le_of_not_lt hk) (Nat.lt_succ_of_lt h8) h1 rfl
    cases g3
    have g4 := Nat.add_lt_add_left (H.track.lt g1 h5 h8) R.run.length
    rcases ((agree_noLeak (ua := fun _ => 0) hK).2.1 _ _ _ _ _ h6).1 _ g2 (hw'.hbSame g2 h6 rfl rfl rfl g4) with
      ⟨q, g5, g6, -⟩ | ⟨t, g5, g6, g7⟩
    · exact (H.lasts (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_lt (hw'.hbForward _ _ g6))) g5).elim
    · obtain ⟨q, τ, rfl, g8⟩ := H.origin (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_lt (hw'.hbForward _ _ g5))) g7
      obtain ⟨_, g9, g10⟩ := H.back g8 g7 id
      cases g10
      exact .inr ⟨τ, H.order hK S g1 g8 g7 id g5, H.order hK S g8 h5 h6 id g6, g9⟩
  · by_cases hk : a < k
    · exact .inl (h4 a _ h1 rfl hk)
    have h8 := S.wf.hbForward _ _ h2
    obtain ⟨b, _, g1, g2, g3⟩ := H.mirrored (Nat.le_of_not_lt hk) (Nat.lt_succ_of_lt h8) h1 rfl
    cases g3
    have g4 := Nat.add_lt_add_left (H.track.lt g1 h5 h8) R.run.length
    rcases ((agree_noLeak (ua := fun _ => 0) hK).2.1 _ _ _ r _ h6).2 _ g2 (hw'.hbSame g2 h6 rfl rfl rfl g4) with
      ⟨q, g5, g6, -⟩ | ⟨t, r', g7, g5, g6⟩
    · exact (H.lasts (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_lt (hw'.hbForward _ _ g6))) g5).elim
    · obtain ⟨q, τ, rfl, g8⟩ := H.origin (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_lt (hw'.hbForward _ _ g5))) g7
      obtain ⟨_, g9, g10⟩ := H.back g8 g7 id
      cases g10
      exact .inr ⟨τ, r', g9, H.order hK S g1 g8 g7 id g5, H.order hK S g8 h5 h6 id g6⟩

end Gabbro.Core.Axiomatic
