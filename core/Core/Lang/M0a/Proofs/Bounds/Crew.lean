module

public import Core.Lang.M0a.Proofs.Bounds.Rip
public import Core.Lang.M0a.Proofs.Bounds.Score

/-
  The steps of context 0 in a run of an image of several contexts: every one takes down what is left to its thread
  (`Rationed.next`), so in a run without a crash there are at most as many as are left at the start (`acts_most`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core
open Gabbro.Core.S.Ledger

/-- How many steps of a trace are those of the threads that run context 0. -/
def acts (img : S.SImage) (tr : S.STrace) : Nat := tr.countP fun q => match q.2.thread with
  | some k => ((q.1.threads k).bind fun t => img.decl.ctxOf t.entry) == some 0
  | none => false

variable {Z : Cast} {tr : S.STrace} {img : S.SImage} {os : S.Os} {hw : S.SHw} {W : Sites} {R R' : Rates Tale}
  {Y Y' : Nat → Sight} {D D' : Nat → Deal} {B B' : Book} {s s' : S.SState} {e : S.SEv} {k K N V : Nat}
  {code : Nat → Option (S.SInstr × Option S.SOp)} {T : Nat → Bool} {t : S.Thread}

theorem acts_snoc (tr : S.STrace) (s : S.SState) (e : S.SEv) : acts img (tr ++ [(s, e)]) = acts img tr +
    (match e.thread with
      | some k => ((s.threads k).bind fun t => img.decl.ctxOf t.entry) == some 0
      | none => false).toNat := by
  rw [acts, List.countP_append, List.countP_singleton]
  dsimp only
  generalize (match e.thread with
      | some k => ((s.threads k).bind fun t => img.decl.ctxOf t.entry) == some 0
      | none => false) = b
  cases b <;> rfl

/-- The steps of context 0 so far and what is left to its thread are together at most `V`, and no other thread runs
    it. -/
structure Rationed (N V : Nat) (T : Nat → Bool) (img : S.SImage) (tr : S.STrace) (R : Rates Tale) (s : S.SState) :
    Prop where
  counted : acts img tr ≤ V
  there : ∃ t, s.threads 0 = some t ∧ img.decl.ctxOf t.entry = some 0
  zero : Up s 0 → (R.tale 0).ctx = 0
  others : ∀ k, k ≠ 0 → Up s k → (R.tale k).ctx ≠ 0
  left : ∀ t, s.threads 0 = some t → t.done = false → t.rip < N ∧ ∃ m, Far m (R.tale 0).line ∧
    left T N m (R.tale 0).due t.rip + acts img tr ≤ V

/-- An event of no thread leaves the threads at their instructions. -/
theorem still_rip (hs : S.SStep img.code os hw s e s') (he : S.Ledger.Tame e) (h1 : e.thread = none)
    (h2 : howOf os e = none)
    (h : s.threads k = some t) : ∃ t', s'.threads k = some t' ∧ t'.rip = t.rip ∧ t'.done = t.done := by
  cases hs with
  | @drain j u _ _ h3 =>
    by_cases hj : k = j
    · subst hj
      cases h.symm.trans h3
      exact ⟨_, if_pos rfl, rfl, rfl⟩
    · exact ⟨t, (if_neg hj).trans h, rfl, rfl⟩
  | _ => first
    | exact he.elim
    | exact ⟨t, h, rfl, rfl⟩
    | (cases h1; done)
    | (cases h2; done)

/-- A step with its thread: it takes one instruction of the thread, and no other thread moves. -/
theorem Rationed.next (hc : ∀ a < N, ∃ x, code a = some x ∧ img.code a = some x.1 ∧ img.ann a = x.2)
    (P : Paved code T N) (G : Tagged img os hw W (Z.trail img os W) Tale.ctx)
    (h : Reached tr img os hw W (Z.trail img os W) Tale.ctx R Y D B s)
    (h' : Reached (tr ++ [(s, e)]) img os hw W (Z.trail img os W) Tale.ctx R' Y' D' B' s')
    (C : Carried (Z.trail img os W) img os s e s' R.tale Y Y' R'.tale) (hs : S.SStep img.code os hw s e s')
    (he : S.Ledger.Tame e) (I : Rationed N V T img tr R s) : Rationed N V T img (tr ++ [(s, e)]) R' s' := by
  generalize hγ : R'.tale = γ at C
  have how : ∀ {k}, e.thread = some k → ∃ w, howOf os e = some (k, w) := fun hk => h.how G h' hs he hk
  obtain ⟨t₀, h0, hc0⟩ := I.there
  obtain ⟨u₀, h0', hu, _⟩ := calm_thread hs he.calm h0
  have hc0' : img.decl.ctxOf u₀.entry = some 0 := by rw [hu]; exact hc0
  cases C with
  | idle h1 _ =>
    have h2 : e.thread = none := by
      cases hk : e.thread with
      | none => rfl
      | some k => obtain ⟨w, h3⟩ := how hk; cases h1.symm.trans h3
    have h3 : acts img (tr ++ [(s, e)]) = acts img tr := by rw [acts_snoc, h2]; rfl
    have back : ∀ {k t'}, s'.threads k = some t' → ∃ t, s.threads k = some t ∧ t'.rip = t.rip ∧ t'.done = t.done := by
      intro k t' h4
      cases h5 : s.threads k with
      | none =>
        obtain ⟨_, _, _, _, _, rfl, _⟩ := calm_none hs he.calm h5 (by rw [h4]; exact nofun)
        cases h1
      | some t =>
        obtain ⟨t₁, h6, h7, h8⟩ := still_rip hs he h2 h1 h5
        cases h4.symm.trans h6
        exact ⟨t, rfl, h7, h8⟩
    have up : ∀ {k}, Up s' k → Up s k := fun ⟨t', h4, h5⟩ =>
      let ⟨t, h6, _, h7⟩ := back h4; ⟨t, h6, h7 ▸ h5⟩
    refine ⟨h3 ▸ I.counted, ⟨u₀, h0', hc0'⟩, fun h4 => hγ ▸ I.zero (up h4), fun k hk h4 => hγ ▸ I.others k hk (up h4),
      fun t' h4 h5 => ?_⟩
    obtain ⟨t, h6, h7, h8⟩ := back h4
    rw [h3, h7, hγ]
    exact I.left t h6 (h8 ▸ h5)
  | @step _ k w h1 h2 h3 _ _ h6 h7 =>
    obtain ⟨t, t1, t2⟩ := h2
    have hw' : w ≠ .intr := by
      rintro rfl
      cases hs with
      | intr h8 _ h9 => cases (h.rated.kept.awake _ _ h8).symm.trans h9
      | call _ _ _ _ _ _ _ _ _ _ _ _ =>
        have h8 := congrArg Prod.snd (Option.some.inj h1)
        dsimp only at h8
        split at h8 <;> cases h8
      | _ => cases h1
    have h8 : e.thread = some k ∧ evOf e = some k := by
      cases e <;> first | (cases h1; exact ⟨rfl, rfl⟩) | (cases h1; exact absurd rfl hw') | cases h1
    have hsees := (h.rated.kept.sees _ ⟨⟨_, _, rfl⟩, h'.rated.kept.cold⟩ k t t1 t2).self
    have hctx := h.rated.tags k t t1 t2
    have hacts : acts img (tr ++ [(s, e)]) = acts img tr + if k = 0 then 1 else 0 := by
      rw [acts_snoc, h8.1]
      dsimp only
      rw [t1, Option.bind_some, hctx]
      by_cases hk : k = 0
      · subst hk
        rw [I.zero ⟨t, t1, t2⟩]
        rfl
      · rw [if_neg hk, beq_eq_false_iff_ne.mpr fun h9 => I.others k hk ⟨t, t1, t2⟩ (Option.some.inj h9)]
        rfl
    have self : Up s' k → (R'.tale k).ctx = (R.tale k).ctx := fun h9 => by
      rw [hγ]
      rcases (h6 h9).2 with h10 | ⟨_, _, h10⟩
      · exact G.link h10
      · rw [h10]
    have other : ∀ {j}, j ≠ k → Up s' j → Up s j ∧ R'.tale j = R.tale j ∨ j ≠ 0 ∧ (R'.tale j).ctx ≠ 0 := by
      intro j hj h9
      cases h10 : s.threads j with
      | none =>
        obtain ⟨_, e', _, h11, _, _, h12⟩ := h7 j hj h10 h9
        refine .inr ⟨fun h13 => ?_, ?_⟩
        · subst h13; cases h10.symm.trans h0
        · rw [hγ, h12]; exact h11
      | some u =>
        have h11 := other_thread hs he.calm (alone_else h8.2 j hj) h10
        obtain ⟨u', h12, h13⟩ := h9
        cases h11.symm.trans h12
        exact .inl ⟨⟨u, h10, h13⟩, by rw [hγ]; exact h3 j hj (by rw [h10]; exact nofun)⟩
    have zero : Up s' 0 → (R'.tale 0).ctx = 0 := fun h9 => by
      by_cases hk : 0 = k
      · subst hk; exact (self h9).trans (I.zero ⟨t, t1, t2⟩)
      · rcases other hk h9 with ⟨h10, h11⟩ | ⟨h10, _⟩
        · rw [h11]; exact I.zero h10
        · exact absurd rfl h10
    have others : ∀ j, j ≠ 0 → Up s' j → (R'.tale j).ctx ≠ 0 := fun j hj h9 => by
      by_cases hk : j = k
      · subst hk; rw [self h9]; exact I.others j hj ⟨t, t1, t2⟩
      · rcases other hk h9 with ⟨h10, h11⟩ | ⟨_, h10⟩
        · rw [h11]; exact I.others j hj h10
        · exact h10
    by_cases hk : k = 0
    · subst hk
      rw [if_pos rfl] at hacts
      obtain ⟨g1, m, g2, g3⟩ := I.left t t1 t2
      have g4 : 0 < OnS.left T N m (R.tale 0).due t.rip := by rw [OnS.left]; omega
      refine ⟨by rw [hacts]; omega, ⟨u₀, h0', hc0'⟩, zero, others, fun t' h9 h10 => ?_⟩
      obtain ⟨i, r1, r2⟩ := next_rip hs h1 hw' t1 h9
      obtain ⟨x, c1, c2, c3⟩ := hc _ g1
      obtain rfl : i = x.1 := Option.some.inj (r1.symm.trans c2)
      have hrip : (Y 0).t.rip = t.rip := by rw [hsees]; rfl
      have r3 : x.1 ≠ .jmp t.rip := fun h11 => (h.rated.near 0 ⟨t, t1, t2⟩).no_spin (by rw [hrip, r1, h11])
      have low : t'.rip < N := by
        rcases (P.edge _ _ c1).2 _ r2 with ⟨h11, _⟩ | ⟨_, h11, _⟩
        · rw [h11]; exact g1
        · omega
      refine ⟨low, ?_⟩
      have key : ∃ m', Far m' (R'.tale 0).line ∧ ((R'.tale 0).due.pays m' ≤ (R.tale 0).due.pays m) ∧
          (tolls x = true → (R'.tale 0).due.pays m' < (R.tale 0).due.pays m) := by
        rcases (h6 ⟨t', h9, h10⟩).2 with ⟨v, v1, v2, _⟩ | ⟨⟨⟨v1, v2⟩, _⟩, _, v3⟩
        · obtain ⟨m₁, q1, q2⟩ := g2.hushed v1
          obtain ⟨m₂, q3, q4⟩ := v2.pays (i := x.1) (by rw [hrip]; exact r1) q2
          rw [hrip, c3] at q4
          have q5 := Due.pays_mono q1 (R.tale 0).due
          rw [hγ]
          refine ⟨m₂, q3, ?_, fun h11 => ?_⟩
          · rcases q4 with q4 | ⟨q4, _⟩
            · exact Nat.le_trans (Nat.le_of_lt q4) q5
            · exact Nat.le_trans (Nat.le_of_eq q4) q5
          · rcases q4 with q4 | ⟨_, q4⟩
            · exact Nat.lt_of_lt_of_le q4 q5
            · cases q4.symm.trans h11
        · rw [hγ, v3]
          refine ⟨m, g2, Nat.le_refl _, fun h11 => ?_⟩
          rw [hrip, c3] at v1
          rw [hrip, r1] at v2
          obtain ⟨i, o⟩ := x
          cases v1
          cases i <;> first | exact absurd rfl v2 | cases h11
      obtain ⟨m', q1, q2, q3⟩ := key
      refine ⟨m', q1, ?_⟩
      have := P.less c1 r2 r3 q2 q3
      rw [hacts]
      omega
    · rw [if_neg hk, Nat.add_zero] at hacts
      refine ⟨hacts ▸ I.counted, ⟨u₀, h0', hc0'⟩, zero, others, fun t' h9 h10 => ?_⟩
      have h11 := other_thread hs he.calm (alone_else h8.2 0 fun h => hk h.symm) h0
      cases h11.symm.trans h9
      rw [hacts, hγ, h3 0 (fun h => hk h.symm) (by rw [h0]; exact nofun)]
      exact I.left t₀ h0 h10

/-- **Every run of an image of several contexts has few steps of context 0 before a crash**, whatever the outside
    does. -/
theorem within_run (H : S.Ledger.Going img os hw W (Z.trail img os W) Tale.ctx (Z.start 0)) (hN : 0 < N)
    (hc : ∀ a < N, ∃ x, code a = some x ∧ img.code a = some x.1 ∧ img.ann a = x.2) (P : Paved code T N)
    (hK : (Z.tree 0).Costs fun _ => K) (hR : (Z.regs 0).Nums) (hr : S.SRun img os hw (S.SState.start os) tr s)
    (hout : S.OutsideKeeps tr img hw hw.confined) (hq : ∀ q ∈ tr, q.2 ≠ .crash) :
    ∃ R Y D B, Reached tr img os hw W (Z.trail img os W) Tale.ctx R Y D B s ∧
      Rationed N ((K + K) * (N + 1) + N) T img tr R s := by
  have hcold := run_cold H.home.firm hr
  have key : ∀ (rest pre : S.STrace) (u : S.SState), tr = pre ++ rest → S.SRun img os hw u rest s →
      (∃ R Y D B, Reached pre img os hw W (Z.trail img os W) Tale.ctx R Y D B u ∧
        Rationed N ((K + K) * (N + 1) + N) T img pre R u) → ∃ R Y D B,
          Reached tr img os hw W (Z.trail img os W) Tale.ctx R Y D B s ∧
            Rationed N ((K + K) * (N + 1) + N) T img tr R s := by
    intro rest
    induction rest with
    | nil =>
      intro pre u h1 h2 h3
      cases h2
      rw [List.append_nil] at h1
      exact h1 ▸ h3
    | cons q rest ih =>
      intro pre u h1 h2 ⟨R, Y, D, B, h3, h0⟩
      cases h2 with
      | @cons _ v _ e _ h4 h5 =>
        refine ih (pre ++ [(u, e)]) v (h1.trans (List.append_assoc pre [(u, e)] rest).symm) h5 ?_
        rcases h3.tame H (h1 ▸ hout) (h1 ▸ hcold) h4 with h6 | rfl
        · obtain ⟨R', Y', D', B', h7, _, h8, _⟩ := h3.next H h4 h6
          exact ⟨R', Y', D', B', h7, h0.next hc P H.tagged h3 h7 h8 h4 h6⟩
        · exact absurd rfl (hq _ (h1 ▸ List.mem_append_right _ (.head _)))
  refine key tr [] _ rfl hr ?_
  obtain ⟨R, Y, D, B, r, fl, h1, h2, h3⟩ := H.begun
  have entry : ∀ {k t}, (S.SState.start os).threads k = some t → k = 0 ∧ t = S.Thread.start r fl := h3.only _ _
  refine ⟨R, Y, D, B, h1, Nat.zero_le _, ⟨_, h3.there, H.entry⟩, fun _ => by rw [h2]; rfl,
    fun k hk ⟨t, h4, _⟩ => absurd (entry h4).1 hk, fun t h4 _ => ?_⟩
  obtain ⟨_, rfl⟩ := entry h4
  refine ⟨hN, K, by rw [h2]; exact far_whole hK hR, ?_⟩
  rw [h2]
  refine P.start ?_
  show (Due.first _).pays K ≤ _
  rw [Due.first]
  split <;> exact Nat.le_refl _

/-- Tame steps leave each thread its entry. -/
theorem same_entry {j : Nat} {u : S.SState} (hr : S.SRun img os hw s tr s') (he : ∀ q ∈ tr, S.Ledger.Tame q.2) :
    ∀ {t}, s.threads k = some t → tr[j]? = some (u, e) → ∃ t', u.threads k = some t' ∧ t'.entry = t.entry := by
  induction hr generalizing j with
  | nil => exact fun _ h => nomatch h
  | cons h1 _ ih =>
    intro t h2 h3
    cases j with
    | zero => cases h3; exact ⟨t, h2, rfl⟩
    | succ j =>
      obtain ⟨t₁, h4, h5, _⟩ := calm_thread h1 (he _ (.head _)).calm h2
      obtain ⟨t', h6, h7⟩ := ih (fun q hq => he q (List.mem_cons_of_mem _ hq)) h4 h3
      exact ⟨t', h6, h7.trans h5⟩

end Gabbro.Core.Lang.M0a.OnS
