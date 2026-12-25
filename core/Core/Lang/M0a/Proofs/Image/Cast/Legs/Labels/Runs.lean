module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Labels.Calls
public import Core.Lang.M0a.Proofs.Image.Taint.Walked
public import Core.Lang.M0a.Proofs.Image.Cast.Text.Crowd

/-
  The labels along a run with several threads (`Crowded.labelled`): thread `0` writes what a start left in its
  registers and flags before it stores, calls or decides, and no other thread ever has a label.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal

variable {τ τ' : S.Taint} {I : Img} {img : S.SImage} {os : S.Os} {hw : S.SHw} {t t' : S.Thread} {s s' : S.SState}
  {k j rip : Nat} {e : S.SEv} {i : S.SInstr}

/-- The instructions of `I` stand in the image, at the same addresses. -/
def Standing (I : Img) (img : S.SImage) : Prop := ∀ l x, I.code l = some x → img.code l = some x.1 ∧ img.ann l = x.2

/-- No label but on the registers and the flags of a thread that writes them next. -/
structure Labelled (I : Img) (τ : S.Taint) (s : S.SState) : Prop extends Stainless τ where
  pcs : ∀ k t, s.threads k = some t → ∀ e ∈ τ.pcs k, e.1 = 0
  wipes : ∀ k t, s.threads k = some t → Wipes I (τ.reg k) (τ.flag k) t.rip

/-- Where another instruction stands, everything is written. -/
theorem Labelled.spotless (h : Labelled I τ s) (H : Standing I img) (ht : s.threads k = some t)
    (hc : img.code t.rip = some i) (h1 : ∀ d v, i = .movRI d v → img.ann t.rip ≠ none) (h2 : ∀ a b, i ≠ .cmp a b) :
    Spotless τ k := by
  refine ⟨h.pcs k t ht, ?_, ?_⟩
  all_goals
    cases h.wipes k t ht with
    | clean h3 h4 => first | exact h3 | exact h4
    | const h3 =>
      obtain ⟨h4, h5⟩ := H _ _ h3
      cases hc.symm.trans h4
      exact absurd h5 (h1 _ _ rfl)
    | cmp h3 =>
      obtain ⟨h4, _⟩ := H _ _ h3
      cases hc.symm.trans h4
      exact absurd rfl (h2 _ _)

/-- Each thread behind a step has no label, or is where it was, with the labels it had. -/
theorem Labelled.goes (h : Labelled I τ s) (M : Stainless τ') (hg : ∀ j t', s'.threads j = some t' → Spotless τ' j ∨
    ∃ t, s.threads j = some t ∧ t'.rip = t.rip ∧ Unstirred τ τ' j) : Labelled I τ' s' := by
  refine ⟨M, fun j t' ht => ?_, fun j t' ht => ?_⟩
  · rcases hg j t' ht with h1 | ⟨t, h1, _, h2⟩
    · exact h1.pcs
    · rw [h2.pcs]
      exact h.pcs j t h1
  · rcases hg j t' ht with h1 | ⟨t, h1, h3, h2⟩
    · exact .clean h1.reg h1.flag
    · rw [h3, h2.flag, show τ'.reg j = τ.reg j from funext h2.reg]
      exact h.wipes j t h1

/-- An instruction. -/
theorem Labelled.exec (h : Labelled I τ s) (H : Standing I img) (hd : ∀ l i, img.code l = some i → dry i = true)
    (hs : S.SStep img.code os hw s (.exec k rip) s') : Labelled I (S.Taint.step0 img τ (s, .exec k rip)) s' := by
  cases hs with
  | @exec _ t t' i m' ht _ _ hc _ hx =>
    have else_ : ∀ {z : S.SState}, z.threads = (fun j => if j = k then some t' else s.threads j) →
        ∀ j u, j ≠ k → z.threads j = some u → ∃ t₁, s.threads j = some t₁ ∧ u.rip = t₁.rip ∧
          Unstirred τ (S.Taint.step0 img τ (s, .exec k t.rip)) j := fun hz j u hj hu => by
      rw [hz] at hu
      exact ⟨u, (if_neg hj).symm.trans hu, rfl, exec_unstirred hj⟩
    have self_ : ∀ {z : S.SState} {u}, z.threads = (fun j => if j = k then some t' else s.threads j) →
        z.threads k = some u → u = t' := fun hz hu => by
      rw [hz] at hu
      exact (Option.some.inj ((if_pos rfl).symm.trans hu)).symm
    have clear : ∀ {z : S.SState}, z.threads = (fun j => if j = k then some t' else s.threads j) → Spotless τ k →
        Labelled I (S.Taint.step0 img τ (s, .exec k t.rip)) z := fun {z} hz hk => by
      obtain ⟨h1, h2⟩ := hk.exec h.toStainless ht hc (hd _ _ hc)
      refine h.goes h1 fun j u hu => ?_
      by_cases hj : j = k
      · exact .inl (hj ▸ h2)
      · exact .inr (else_ hz j u hj hu)
    have hp1 : ∀ e ∈ (if k = k then (τ.pcs k).filter (fun e => e.2.2.1 != some t.rip) else τ.pcs k), e.1 = 0 := by
      rw [if_pos rfl]
      exact fun e he => h.pcs k t ht e (List.mem_of_mem_filter he)
    have hpc : ∀ {τ' : S.Taint}, τ'.pcs k = (if k = k then (τ.pcs k).filter (fun e => e.2.2.1 != some t.rip)
        else τ.pcs k) → τ'.pc k = 0 := fun e => pc_spotless (by rw [e]; exact hp1)
    have go : ∀ {z : S.SState}, z.threads = (fun j => if j = k then some t' else s.threads j) →
        Stainless (S.Taint.step0 img τ (s, .exec k t.rip)) →
        (∀ e ∈ (S.Taint.step0 img τ (s, .exec k t.rip)).pcs k, e.1 = 0) →
        Wipes I ((S.Taint.step0 img τ (s, .exec k t.rip)).reg k) ((S.Taint.step0 img τ (s, .exec k t.rip)).flag k)
          t'.rip → Labelled I (S.Taint.step0 img τ (s, .exec k t.rip)) z := fun {z} hz h1 h2 h3 => by
      refine ⟨h1, fun j u hu => ?_, fun j u hu => ?_⟩
      all_goals
        by_cases hj : j = k
        · subst hj
          cases self_ hz hu
          first | exact h2 | exact h3
        · obtain ⟨t₁, h4, h5, h6⟩ := else_ hz j u hj hu
          first
            | (rw [h6.pcs]; exact h.pcs j t₁ h4)
            | (rw [h5, h6.flag, show (S.Taint.step0 img τ (s, .exec k t.rip)).reg j = τ.reg j from funext h6.reg]
               exact h.wipes j t₁ h4)
    cases hw : h.wipes k t ht with
    | clean h1 h2 => exact clear rfl ⟨h.pcs k t ht, h1, h2⟩
    | @const _ _ _ v d h1 h2 =>
      obtain ⟨h3, ha⟩ := H _ _ h1
      cases hc.symm.trans h3
      cases hx
      refine go rfl ?_ ?_ ?_
      · simp only [S.Taint.step0, ht, hc, ha]
        exact ⟨h.buf, h.mem, h.dur, or_zero h.shape rfl⟩
      · simp only [S.Taint.step0, ht, hc, ha]
        rw [if_pos trivial]
        exact fun e he => h.pcs k t ht e (List.mem_of_mem_filter he)
      · simp only [S.Taint.step0, ht, hc, ha]
        refine cast (congrArg (Wipes I · _ _) (funext fun q => ?_)) h2
        by_cases hq : q = d
        · subst hq
          rw [if_pos rfl, if_pos ⟨trivial, rfl⟩]
          exact (hpc rfl).symm
        · rw [if_neg hq, if_neg fun h => hq h.2]
    | @cmp _ _ _ a b h1 h2 h3 h4 =>
      obtain ⟨h5, ha⟩ := H _ _ h1
      cases hc.symm.trans h5
      cases hx
      refine go rfl ?_ ?_ ?_
      · simp only [S.Taint.step0, ht, hc, ha]
        exact ⟨h.buf, h.mem, h.dur, or_zero h.shape rfl⟩
      · simp only [S.Taint.step0, ht, hc, ha]
        rw [if_pos trivial]
        exact fun e he => h.pcs k t ht e (List.mem_of_mem_filter he)
      · simp only [S.Taint.step0, ht, hc, ha]
        refine cast (congrArg (fun f => Wipes I (τ.reg k) f (t.rip + 1)) ?_) h4
        rw [if_pos trivial]
        exact (or_zero (or_zero h2 h3) (hpc rfl)).symm

end Gabbro.Core.Lang.M0a.OnS
