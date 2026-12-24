module

public import Core.Trusted.Proofs.Code.FairRuns
public import Core.Trusted.Goal.Statement

/-
  The progress leg over fair runs is at least as strong as progress as a possibility: if every started
  context that has not ended advances again on every fair infinite run from the start (unless the outside
  crashes the machine), then from every reachable state such a context can act again or comes to wait for the outside. The fair run is the
  path to the state followed by a fair run from it on which the outside never acts (`fairRun_exists`), and
  the waits on the way are dropped.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- A finite run as indexed states and labels. -/
theorem reaches_indexed {code : Code} {decl : Decl} {hw : Hw} {u s : CSys}
    {es : List (Option CEv)} (h : ReachesBy (CStep code decl hw) u es s) :
    ∃ (k : Nat) (p : Nat → CSys) (l : Nat → Option CEv), p 0 = u ∧ p k = s ∧
      (∀ j, j < k → CStep code decl hw (p j) (l j) (p (j + 1))) ∧ ∀ j, j < k → l j ∈ es := by
  induction h with
  | refl s => exact ⟨0, fun _ => s, fun _ => none, rfl, rfl, fun j hj => absurd hj (Nat.not_lt_zero j),
      fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | @cons s0 t u e es hst _ ih =>
    obtain ⟨k, p, l, hp0, hpk, hstep, hmem⟩ := ih
    refine ⟨k + 1, fun j => if j = 0 then s0 else p (j - 1), fun j => if j = 0 then e else l (j - 1),
      rfl, ?_, ?_, ?_⟩
    · show (if k + 1 = 0 then s0 else p (k + 1 - 1)) = u
      rw [if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel]
      exact hpk
    · intro j hj
      cases j with
      | zero =>
        show CStep code decl hw (if 0 = 0 then s0 else p (0 - 1)) (if 0 = 0 then e else l (0 - 1))
          (if 0 + 1 = 0 then s0 else p (0 + 1 - 1))
        rw [if_pos rfl, if_pos rfl, if_neg (Nat.succ_ne_zero 0), Nat.add_sub_cancel, hp0]
        exact hst
      | succ j =>
        show CStep code decl hw (if j + 1 = 0 then s0 else p (j + 1 - 1)) (if j + 1 = 0 then e else l (j + 1 - 1))
          (if j + 1 + 1 = 0 then s0 else p (j + 1 + 1 - 1))
        rw [if_neg (Nat.succ_ne_zero j), if_neg (Nat.succ_ne_zero j), if_neg (Nat.succ_ne_zero (j + 1)),
          Nat.add_sub_cancel, Nat.add_sub_cancel]
        exact hstep j (by omega)
    · intro j hj
      cases j with
      | zero => exact List.mem_cons_self
      | succ j => exact List.mem_cons_of_mem _ (hmem j (by omega))

/-- A finite run takes one more step at its end. -/
theorem fairProgress_reachesBy_snoc {Sys Ev : Type} {step : Sys → Option Ev → Sys → Prop} {s t u : Sys}
    {es : List (Option Ev)} {e : Option Ev} (h : ReachesBy step s es t) (hs : step t e u) :
    ReachesBy step s (es ++ [e]) u := by
  induction h with
  | refl _ => exact ReachesBy.cons e hs (ReachesBy.refl _)
  | cons e' h1 _ ih => exact ReachesBy.cons e' h1 (ih hs)

/-- Waits can be dropped: steps or waits from `a` to `a + j` form a finite run of A that takes every label
    that is not a wait. -/
theorem waits_reachesBy {code : Code} {decl : Decl} {hw : Hw} {st : Nat → CSys} {lb : Nat → Option CEv} :
    ∀ j a, (∀ i, a ≤ i → i < a + j → CStepOrWait code decl hw (st i) (lb i) (st (i + 1))) →
      ∃ es, ReachesBy (CStep code decl hw) (st a) es (st (a + j)) := by
  intro j
  induction j with
  | zero => intro a _; exact ⟨[], ReachesBy.refl _⟩
  | succ j ih =>
    intro a h
    obtain ⟨es, hr⟩ := ih (a + 1) (fun i h1 h2 => h i (by omega) (by omega))
    have he : a + 1 + j = a + (j + 1) := by omega
    rw [he] at hr
    rcases h a (Nat.le_refl a) (by omega) with hs | ⟨_, hst⟩
    · exact ⟨lb a :: es, ReachesBy.cons (lb a) hs hr⟩
    · rw [hst] at hr
      exact ⟨es, hr⟩

/-- Progress on every fair run from `u₀` gives progress as a possibility from every reachable state: the
    context can act again, or a reachable state has it waiting for the outside or forced out. The fair run from the state
    never lets the outside act, and it neither faults nor crashes, so the leg's premises hold there; it stays `within`
    the fault envelope when the way to the state does. -/
theorem progress_possible {code : Code} {decl : Decl} {hw : Hw} {u₀ s : CSys} {dev : Ctx → Bool}
    {within : List (Option CEv) → Prop} {es₀ : List (Option CEv)}
    (hwithin : ∀ ls, (∀ x ∈ ls, x ∈ es₀ ∨ ∀ l v, x ≠ some (.env (.fault l v))) → within ls)
    (hprog : ∀ state label, IsInfRun code decl hw u₀ state label → (∀ n, within ((List.range n).map label)) →
      FairRun code decl hw state label →
      (∃ N, ∀ m, N ≤ m → (∀ l v, label m ≠ some (.env (.fault l v))) ∧
        (∀ c pc r v cap, label m ≠ some (.glitch c pc r v cap)) ∧
        (∀ c pc r v cap npc, label m ≠ some (.glitchPc c pc r v cap npc)) ∧
        label m ≠ some (.env .crash) ∧ label m ≠ some (.env .crashWarm)) →
      ∀ n c, (state n).ref.started c = true → decl.outside c = false → dev c = false → (state n).ref.ended c = false →
        ∃ m, n ≤ m ∧ (AdvancesAt code dev decl.outside state label m c ∨
          (state m).ref.ended c = true ∨ ∃ t, n ≤ t ∧ t ≤ m ∧ (label t = some (.env .crash) ∨ label t = some (.env .crashWarm))))
    (hreach : ReachesBy (CStep code decl hw) u₀ es₀ s)
    (hkept : hw.lineDelivered = true → ∀ c shp, decl.delivers c = true →
      some (.env (.preempt (busSide c) c shp)) ∉ es₀) (c : Ctx) (hst : s.ref.started c = true)
    (ho : decl.outside c = false) (hd : dev c = false) (hen : s.ref.ended c = false) :
    ∃ es t, ReachesBy (CStep code decl hw) s es t ∧
      ((∃ r v d cell w rd, some (CEv.act c r v d cell w rd) ∈ es) ∨ Waiting code dev t c ∨ t.ref.ended c = true) := by
  obtain ⟨k, p, l, hp0, hpk, hstep, hmem⟩ := reaches_indexed hreach
  obtain ⟨st, lb, ⟨hst0, hrun⟩, hfair, hkind⟩ := fairRun_exists code decl hw s
  let state : Nat → CSys := fun n => if n < k then p n else st (n - k)
  let label : Nat → Option CEv := fun n => if n < k then l n else lb (n - k)
  have hstate_ge : ∀ n, k ≤ n → state n = st (n - k) := fun n hn => if_neg (Nat.not_lt.mpr hn)
  have hlabel_ge : ∀ n, k ≤ n → label n = lb (n - k) := fun n hn => if_neg (Nat.not_lt.mpr hn)
  have hinf : IsInfRun code decl hw u₀ state label := by
    refine ⟨?_, fun n => ?_⟩
    · by_cases hk : 0 < k
      · exact (if_pos hk).trans hp0
      · have hk0 : k = 0 := by omega
        rw [hstate_ge 0 (by omega), Nat.zero_sub, hst0, ← hpk, hk0, hp0]
    · by_cases h1 : n + 1 < k
      · have e1 : state n = p n := if_pos (by omega)
        have e2 : label n = l n := if_pos (by omega)
        have e3 : state (n + 1) = p (n + 1) := if_pos h1
        rw [e1, e2, e3]
        exact Or.inl (hstep n (by omega))
      · by_cases h2 : n < k
        · have hn : n + 1 = k := by omega
          have e1 : state n = p n := if_pos h2
          have e2 : label n = l n := if_pos h2
          rw [e1, e2, hstate_ge (n + 1) (by omega), hn, Nat.sub_self, hst0, ← hpk, ← hn]
          exact Or.inl (hstep n (by omega))
        · rw [hstate_ge n (by omega), hlabel_ge n (by omega), hstate_ge (n + 1) (by omega),
            show n + 1 - k = n - k + 1 by omega]
          exact hrun (n - k)
  have hfair' : FairRun code decl hw state label := by
    refine ⟨fun hd n b shp hb h => ?_, fun c' hto hinf' N => ?_, fun l n hcoh hpend => ?_⟩
    · by_cases hn : n < k
      · have e : label n = l n := if_pos hn
        rw [e] at h
        exact hkept hd b shp hb (h ▸ hmem n hn)
      · rw [hlabel_ge n (by omega)] at h
        exact hfair.1 hd _ b shp hb h
    ·
      have hst' : ∀ N, ∃ m, N ≤ m ∧ Enabled code decl hw (st m) c' := by
        intro N
        obtain ⟨m, hm, he⟩ := hinf' (N + k)
        refine ⟨m - k, by omega, ?_⟩
        rw [hstate_ge m (by omega)] at he
        exact he
      obtain ⟨m, hm, ha⟩ := hfair.2.1 c' hto hst' N
      refine ⟨m + k, by omega, ?_⟩
      obtain ⟨r, v, d, cell, w, rd, hl⟩ := ha
      refine ⟨r, v, d, cell, w, rd, ?_⟩
      rw [hlabel_ge (m + k) (by omega), Nat.add_sub_cancel]
      exact hl
    · obtain ⟨m, hm, hl⟩ := hfair.2.2 l n hcoh (fun t ht => by
        have h1 := hpend (t + k) (by omega)
        rw [hstate_ge (t + k) (by omega), Nat.add_sub_cancel] at h1
        exact h1)
      refine ⟨m + k, by omega, ?_⟩
      rw [hlabel_ge (m + k) (by omega), hstate_ge (m + k) (by omega), Nat.add_sub_cancel]
      exact hl
  have hsk : state k = s := by rw [hstate_ge k (Nat.le_refl k), Nat.sub_self]; exact hst0
  have hfin : ∃ N, ∀ m, N ≤ m → (∀ l v, label m ≠ some (.env (.fault l v))) ∧
      (∀ c pc r v cap, label m ≠ some (.glitch c pc r v cap)) ∧
      (∀ c pc r v cap npc, label m ≠ some (.glitchPc c pc r v cap npc)) ∧
      label m ≠ some (.env .crash) ∧ label m ≠ some (.env .crashWarm) := by
    refine ⟨k, fun m hm => ?_⟩
    rw [hlabel_ge m hm]
    rcases hkind (m - k) with hn | ⟨_, _, _, _, _, _, _, hn⟩ | ⟨_, hn⟩ <;> rw [hn] <;>
      exact ⟨fun _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h),
        fun _ _ _ _ _ _ h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩
  have hin : ∀ n, within ((List.range n).map label) := by
    refine fun n => hwithin _ fun x hx => ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
    by_cases hj : j < k
    · rw [show label j = l j from if_pos hj]
      exact Or.inl (hmem j hj)
    · refine Or.inr ?_
      rw [hlabel_ge j (Nat.le_of_not_lt hj)]
      rcases hkind (j - k) with hn | ⟨_, _, _, _, _, _, _, hn⟩ | ⟨_, hn⟩ <;> rw [hn] <;> exact fun _ _ h => (by cases h)
  obtain ⟨m, hkm, hadv⟩ := hprog state label hinf hin hfair' hfin k c (by rw [hsk]; exact hst) ho hd
    (by rw [hsk]; exact hen)
  obtain ⟨es0, hr0⟩ := waits_reachesBy (m - k) 0 (fun i _ _ => hrun i)
  rw [Nat.zero_add, hst0] at hr0
  rcases hadv with (⟨st', v, d, cell, w, _rd, hl, _⟩ | hwait) | hend | ⟨t, ht1, -, htcr⟩
  · rw [hlabel_ge m hkm] at hl
    have hlast : CStep code decl hw (st (m - k)) (lb (m - k)) (st (m - k + 1)) := by
      rcases hrun (m - k) with hs | ⟨hn, _⟩
      · exact hs
      · rw [hl] at hn
        cases hn
    refine ⟨es0 ++ [lb (m - k)], _, fairProgress_reachesBy_snoc hr0 hlast, Or.inl ⟨some st', v, d, cell, w, _rd, ?_⟩⟩
    rw [hl]
    exact List.mem_append.2 (Or.inr (List.mem_singleton.2 rfl))
  · rw [hstate_ge m hkm] at hwait
    exact ⟨es0, _, hr0, Or.inr (Or.inl hwait)⟩
  · rw [hstate_ge m hkm] at hend
    exact ⟨es0, _, hr0, Or.inr (Or.inr hend)⟩
  · rw [hlabel_ge t ht1] at htcr
    rcases hkind (t - k) with hn | ⟨_, _, _, _, _, _, _, hn⟩ | ⟨_, hn⟩ <;> rw [hn] at htcr <;>
      (rcases htcr with htcr | htcr <;> cases htcr)

end Gabbro.Core.Ref

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref

/-- The legs of the goal imply progress as a possibility: from every state of an accepted program reached within its fault envelope, a started
    context of the program (no device) that has not ended can act again, comes to wait for the outside, or is
    forced out. Where row 54 promises delivered lines, no interrupt controller was taken over on the way. -/
theorem goal_progress_possible {M : CodeModel} (hg : GabbroLegs M) {p : String} {h : Hw}
    (hacc : M.accepts p) (hrows : M.rowsHold p h)
    (hcpu : h.cpuFaults = false) {s : CSys} {es₀ : List (Option CEv)}
    (hreach : ReachesBy (M.step p h) (M.init p) es₀ s) (henv : WithinEnvelope (M.decl p) es₀)
    (hkept : h.lineDelivered = true → ∀ c shp, (M.decl p).delivers c = true →
      some (.env (.preempt (busSide c) c shp)) ∉ es₀)
    (c : Ctx) (hst : s.ref.started c = true) (ho : (M.decl p).outside c = false)
    (hd : deviceCtx p c = false) (hen : s.ref.ended c = false) :
    ∃ es t, ReachesBy (M.step p h) s es t ∧ ((∃ r v d cell w rd, some (CEv.act c r v d cell w rd) ∈ es) ∨
      Waiting (M.code p) (deviceCtx p) t c ∨ t.ref.ended c = true) :=
  have hprog := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  progress_possible (dev := deviceCtx p) (within := WithinEnvelope (M.decl p)) (es₀ := es₀)
    (fun ls hls k pt hk => by
      obtain ⟨ws, h1, h2⟩ := henv k pt hk
      refine ⟨ws, h1, fun l v hl => ?_⟩
      rcases hls _ hl with h3 | h3
      · exact h2 l v h3
      · exact absurd rfl (h3 l v))
    (fun state label hi hin hf hfin => hprog p h hacc hrows hcpu state label hi hf hin hfin) hreach hkept c
      hst ho hd hen

end Gabbro.Core.Goal
