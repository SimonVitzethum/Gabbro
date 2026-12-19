module

public import Core.Trusted.Proofs.K3.S.ContinuesS

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  The system part of `S.SGoal` for `M0` (assignment A8): every accepted program is `p0`, which
  declares no session, so with a nonempty wiring `DualLink` and `CallersBelow` are false and the
  system legs are vacuous; with no wiring every program runs alone and continuation on S extends
  each system run by its own output call.
-/

/-- The empty text declares no lines. -/
theorem declLines_empty : declLines "" = [] := rfl

/-- The empty text declares no session. -/
theorem session_empty (ch : Nat) : (M0.sdeclOf "").session ch = none := by
  show (Decl.ofText "").session ch = none
  simp only [Decl.ofText, declLines_empty, List.foldl_nil]

/-- Membership of the default-indexed program of a list. -/
theorem getD_mem_of_lt {ps : List String} {k : Nat} (hk : k < ps.length) :
    ps.getD k "" ∈ ps := by
  cases hget : ps[k]? with
  | none =>
      rw [List.getElem?_eq_none_iff] at hget
      omega
  | some x =>
      have hgetD : ps.getD k "" = x := by
        simp only [List.getD, hget, Option.getD_some]
      rw [hgetD]
      exact List.mem_iff_getElem?.2 ⟨k, hget⟩

/-- After the list's end the default-indexed program is the empty text. -/
theorem getD_empty_of_le {ps : List String} {k : Nat} (hk : ps.length ≤ k) :
    ps.getD k "" = "" := by
  cases hget : ps[k]? with
  | none =>
      simp only [List.getD, hget, Option.getD_none]
  | some x =>
      obtain ⟨hklt, -⟩ := List.getElem?_eq_some_iff.1 hget
      omega

/-- Every program of a system of accepted programs declares no session. -/
theorem session_none_getD {ps : List String} (hacc : ∀ p ∈ ps, M0.accepts p = true)
    (k ch : Nat) : (M0.sdeclOf (ps.getD k "")).session ch = none := by
  by_cases hk : k < ps.length
  · have hmem : ps.getD k "" ∈ ps := getD_mem_of_lt hk
    have hp0 : ps.getD k "" = p0 := (m0_accepts_iff _).1 (hacc _ hmem)
    rw [hp0]
    exact p0_sdeclOf.2.2.2.2.2.2.2.2.2.2.2.2.1 ch
  · rw [getD_empty_of_le (Nat.le_of_not_lt hk)]
    exact session_empty ch

/-- A nonempty list has a member. -/
theorem exists_mem_of_ne_nil {α : Type} {l : List α} (h : l ≠ []) : ∃ x, x ∈ l := by
  cases l with
  | nil => exact absurd rfl h
  | cons x xs => exact ⟨x, List.mem_cons_self⟩

/-- The unconditional system part of `S.SGoal` for `M0` and `p0`. -/
theorem k3_sgoal_system :
    ∀ (ps : List String) (oss : Nat → S.Os) (hws : Nat → S.SHw) (w : List S.SLink),
      (∀ p ∈ ps, (fun p => M0.accepts p = true) p) →
      (∀ k, k < ps.length → M0.hwOkS (ps.getD k "") (hws k) ∧
        S.OsOk (M0.scontract (ps.getD k "")) (oss k)) →
      S.SystemKept
        (fun k => M0.srules.image (ps.getD k "") (M0.sdeclOf (ps.getD k ""))
          (M0.scontract (ps.getD k "")).io) oss hws ps.length w := by
  intro ps oss hws w hacc hwok
  have hacc' : ∀ p ∈ ps, M0.accepts p = true := hacc
  by_cases hw0 : w = []
  · subst hw0
    refine ⟨?_, ?_⟩
    · intro _ trs dlv hsys
      obtain ⟨hruns, hge, -, -⟩ := hsys
      refine ⟨fun l hl => absurd hl (List.not_mem_nil), ?_⟩
      · intro hnocrash
        refine ⟨?_, ?_⟩
        · intro _ k t th s hk hrun_k hth _ _
          have hmem : ps.getD k "" ∈ ps := getD_mem_of_lt hk
          have hp0 : ps.getD k "" = p0 := (m0_accepts_iff _).1 (hacc' _ hmem)
          obtain ⟨hhw_k, hos_k⟩ := hwok k hk
          rw [hp0] at hhw_k hos_k
          change S.SRun (M0.srules.image (ps.getD k "") (M0.sdeclOf (ps.getD k "")) (M0.scontract
              (ps.getD k "")).io) (oss k) (hws k) (S.SState.start (oss k)) (trs k) s at hrun_k
          rw [hp0] at hrun_k
          have hruns_k : S.Runs (M0.srules.image (ps.getD k "") (M0.sdeclOf (ps.getD k ""))
              (M0.scontract (ps.getD k "")).io) (oss k) (hws k) (trs k) := hruns k hk
          rw [hp0] at hruns_k
          obtain ⟨⟨s1, hrun_k2⟩, hkeep_k⟩ := hruns_k
          have hrun_k' : S.SRun (M0.simage p0) (oss k) (hws k) (S.SState.start (oss k))
              (trs k) s := hrun_k
          have ht0 : t = 0 := by
            by_cases h0 : t = 0
            · exact h0
            · rw [(s_trace_class hos_k hhw_k hrun_k').1.1 t h0] at hth
              cases hth
          subst ht0
          have hcont := k3_s_continues hos_k hhw_k (trs k) s 0 th hrun_k'
            ⟨⟨s1, hrun_k2⟩, hkeep_k⟩ hth (by
              obtain ⟨-, hinv0, -, -⟩ := (s_trace_class hos_k hhw_k hrun_k').1
              exact (hinv0 th hth).2.1)
            (by obtain ⟨-, -, -, -, hinvstop⟩ := (s_trace_class hos_k hhw_k hrun_k').1
                rw [hinvstop]; exact List.not_mem_nil)
          rcases hcont with hwaits | ⟨tr', s', m, hrun', hruns', hnoev, hwin, hle, hlt, hadv⟩
          · exact absurd hwaits
              (not_waitsOutside_p0 (s_trace_class hos_k hhw_k hrun_k').1 hth)
          · refine Or.inr ⟨fun k' => if k' = k then trs k ++ tr' else trs k', dlv, ?_, ?_, ?_, ?_,
              ?_, ?_, ?_⟩
            · refine ⟨?_, ?_, ?_, ?_⟩
              · intro k' hk'
                have hp0' : ps.getD k' "" = p0 :=
                  (m0_accepts_iff _).1 (hacc' _ (getD_mem_of_lt hk'))
                have himg : M0.simage (ps.getD k' "") = M0.simage p0 := by rw [hp0']
                change S.Runs (M0.simage (ps.getD k' "")) (oss k') (hws k')
                  ((fun j => if j = k then trs k ++ tr' else trs j) k')
                rw [himg]
                by_cases hkk : k' = k
                · subst hkk
                  simp only [eq_self_iff_true, ↓reduceIte]
                  exact hruns'
                · simp only [hkk, ↓reduceIte]
                  have hruns_k' : S.Runs (M0.simage (ps.getD k' "")) (oss k') (hws k')
                      (trs k') := hruns k' hk'
                  rw [himg] at hruns_k'
                  exact hruns_k'
              · intro k' hge'
                have hkk : k' ≠ k := fun h => by subst h; omega
                simp only [hkk, ↓reduceIte]
                exact hge k' hge'
              · intro l hl
                exact (List.not_mem_nil hl).elim
              · refine ⟨fun _ i => i, fun _ i j _ hij _ => hij, fun l hl => ?_⟩
                exact (List.not_mem_nil hl).elim
            · intro k' hk'
              by_cases hkk : k' = k
              · subst hkk
                simp only [eq_self_iff_true, ↓reduceIte]
                exact ⟨tr', rfl⟩
              · simp only [hkk, ↓reduceIte]
                exact ⟨[], List.append_nil _⟩
            · intro k' i j hij
              exact hij
            · intro k' i s _ hi
              by_cases hkk : k' = k
              · have hkk2 : k = k' := hkk.symm
                subst hkk2
                simp only [eq_self_iff_true, ↓reduceIte] at hi
                by_cases hlt : i < (trs k).length
                · rw [List.getElem?_append_left hlt] at hi
                  exact hnocrash k i s hi
                · have h : (trs k ++ tr')[i]? = tr'[i - (trs k).length]? :=
                    List.getElem?_append_right (Nat.le_of_not_lt hlt)
                  rw [h] at hi
                  have hmem : (s, S.SEv.crash) ∈ tr' :=
                    List.mem_iff_getElem?.2 ⟨i - (trs k).length, hi⟩
                  exact (hnoev _ hmem).1 rfl
              · simp only [hkk, ↓reduceIte] at hi
                exact hnocrash k' i s hi
            · intro k' i s a v hk' hlen hi
              by_cases hkk : k' = k
              · have hkk2 : k = k' := hkk.symm
                subst hkk2
                simp only [eq_self_iff_true, ↓reduceIte] at hi
                have h : (trs k ++ tr')[i]? = tr'[i - (trs k).length]? :=
                  List.getElem?_append_right hlen
                rw [h] at hi
                have hmem : (s, S.SEv.fault a v) ∈ tr' :=
                  List.mem_iff_getElem?.2 ⟨i - (trs k).length, hi⟩
                exact (hnoev _ hmem).2.1 a v rfl
              · simp only [hkk, ↓reduceIte] at hi
                rw [List.getElem?_eq_none_iff.mpr hlen] at hi
                cases hi
            · intro k' i s q r v hk' hlen hi
              by_cases hkk : k' = k
              · have hkk2 : k = k' := hkk.symm
                subst hkk2
                simp only [eq_self_iff_true, ↓reduceIte] at hi
                have h : (trs k ++ tr')[i]? = tr'[i - (trs k).length]? :=
                  List.getElem?_append_right hlen
                rw [h] at hi
                have hmem : (s, S.SEv.glitch q r v) ∈ tr' :=
                  List.mem_iff_getElem?.2 ⟨i - (trs k).length, hi⟩
                exact (hnoev _ hmem).2.2 q r v rfl
              · simp only [hkk, ↓reduceIte] at hi
                rw [List.getElem?_eq_none_iff.mpr hlen] at hi
                cases hi
            · refine ⟨m, hle, ?_⟩
              have himg : (fun k => M0.srules.image (ps.getD k "") (M0.sdeclOf (ps.getD k ""))
                  (M0.scontract (ps.getD k "")).io) k = M0.simage p0 := by
                simp only [hp0, CodeModel.simage]
              have htr : (fun j => if j = k then trs k ++ tr' else trs j) k = trs k ++ tr' := by
                simp only [eq_self_iff_true, ↓reduceIte]
              rw [himg, htr]
              rcases hadv with ⟨n, args, r, ps', hlb, hout⟩ | ⟨t0, o, -, -, hann, -, -⟩
              · change ((trs k ++ tr')[m]?).elim SEv.crash Prod.snd =
                  SEv.call 0 n args r ps' at hlb
                have hget : ∃ s0, (trs k ++ tr')[m]? = some (s0, SEv.call 0 n args r ps') := by
                  cases hget2 : (trs k ++ tr')[m]? with
                  | none =>
                      rw [hget2] at hlb
                      simp only [Option.elim_none] at hlb
                      cases hlb
                  | some p =>
                      obtain ⟨s0, e0⟩ := p
                      rw [hget2] at hlb
                      simp only [Option.elim_some] at hlb
                      exact ⟨s0, by rw [hlb]⟩
                obtain ⟨s0, hget⟩ := hget
                exact Or.inl ⟨s0, n, args, r, ps', hget, hout⟩
              · rw [p0_simage_ann_none t0.rip] at hann
                cases hann
        · intro _ g hg_ne hg
          obtain ⟨p0', hp0mem, hp0notpend⟩ := hg.2
          obtain ⟨-, hp0w⟩ := hg.1 p0' hp0mem
          rcases hp0w with hpend | ⟨p', -, hwaits⟩
          · exact absurd hpend hp0notpend
          · obtain ⟨th, q, -, -, -, -, lk, hlk, -⟩ := hwaits
            exact (List.not_mem_nil hlk).elim
    · intro _ trs dlvs _ _
      rintro ⟨t0, g, hg_ne, -, -, hg⟩
      obtain ⟨p0', hp0mem⟩ := exists_mem_of_ne_nil hg_ne
      obtain ⟨-, hdisj⟩ := hg p0' hp0mem
      rcases hdisj with ⟨p', -, -, hwaits⟩ | ⟨p', -, -, lk, hlk, -⟩
      · obtain ⟨t1, -, hwaits1⟩ := hwaits t0 (Nat.le_refl t0)
        obtain ⟨th, q, -, -, -, -, lk, hlk, -⟩ := hwaits1
        exact (List.not_mem_nil hlk).elim
      · exact (List.not_mem_nil hlk).elim
  · obtain ⟨l, hl⟩ := exists_mem_of_ne_nil hw0
    refine ⟨fun hdual => ?_, fun hcb => ?_⟩
    · obtain ⟨q, q', side, ts, h1, -⟩ := hdual l hl
      change (M0.sdeclOf (ps.getD l.a "")).session l.ch₁ = some (q, side, ts) at h1
      rw [session_none_getD hacc' l.a l.ch₁] at h1
      cases h1
    · obtain ⟨-, q, q', ts, h1, -⟩ := hcb l hl
      change (M0.sdeclOf (ps.getD l.a "")).session l.ch₁ = some (q, false, ts) at h1
      rw [session_none_getD hacc' l.a l.ch₁] at h1
      cases h1


/-- A stop call returns at once while its target has not stood still: the generic host answers
    call `8` immediately, the caller continues, and the signalled thread is on the stopping list,
    not yet ended — the pending-stop shape every host of the contract may have. -/
theorem prematureStop_refutable :
    ∃ (os : S.Os) (hw : S.SHw) (s s' : S.SState) (k j : Nat),
      S.SStep (fun _ => some .syscall) os hw s (.call k 8 [1, 0, 0, 0, 0, 0] 0 []) s' ∧
        (s'.threads j).map S.Thread.done ≠ some true ∧ (j, k) ∈ s'.stopping := by
  let t0 : S.Thread := S.Thread.start
    (fun q => if q = .rax then 8 else if q = .rdi then 1 else 0)
    ⟨false, false, false, false, false, false, false⟩
  let t1 : S.Thread := S.Thread.start S.genericOs.startRegs S.genericOs.startFlags
  let s : S.SState := ⟨fun i => if i = 0 then some t0 else if i = 1 then some t1 else none,
    fun _ => 0, fun _ => 0, [], 0, (0, 0), [], [], [], [], []⟩
  refine ⟨S.genericOs, S.shwZero, s, S.callState S.genericOs S.shwZero s 0 t0 0 [], 0, 1, ?_, ?_, ?_⟩
  · refine S.SStep.call (t := t0) (k := 0) (r := 0) (ps := []) (by rfl) rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have hstop : S.genericOs.stops (t0.reg .rax) t0.args = some 1 := rfl
      rw [hstop]
      intro h
      exact Nat.one_ne_zero (Option.some.inj h)
    · intro h
      cases h
    · intro n hn
      cases hn
    · intro h
      cases h
    · exact Nat.le_of_ble_eq_true rfl
    · intro p hp
      cases hp
    · refine ⟨rfl, ?_⟩
      have hrax : t0.reg GReg.rax = 8 := rfl
      simp only [S.genericOs, hrax, show ¬ ((8 : Nat) = 0) by decide,
        show ¬ ((8 : Nat) = 1) by decide, show ¬ ((8 : Nat) = 2) by decide,
        show ¬ ((8 : Nat) = 3) by decide, show ¬ ((8 : Nat) = 5) by decide, ↓reduceIte]
    · exact List.not_mem_nil
  · have hdone : ((S.callState S.genericOs S.shwZero s 0 t0 0 []).threads 1).map S.Thread.done =
        some false := rfl
    rw [hdone]
    intro h
    cases h
  · have hst : (S.callState S.genericOs S.shwZero s 0 t0 0 []).stopping = [(1, 0)] := rfl
    rw [hst]
    exact List.mem_cons_self

end Gabbro.Core.Goal
