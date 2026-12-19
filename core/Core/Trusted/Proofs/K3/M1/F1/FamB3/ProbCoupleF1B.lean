module

public import Core.Trusted.Proofs.K3.M1.F1.FamB3.ProbSecureF1B

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB3

open Gabbro.Core.Ref
open Gabbro.Core.Goal.M1.FamB
open Gabbro.Core.Axiomatic

/-- Zeroing is idempotent. -/
theorem zeroEv_zeroEv (ℓ : Nat) (e : Ev) : zeroEv ℓ (zeroEv ℓ e) = zeroEv ℓ e := by
  cases e with
  | recv c m =>
      by_cases hf : Flows m.label ℓ
      · rw [zeroEv_recv_of_flows hf, zeroEv_recv_of_flows hf]
      · rw [zeroEv_recv_of_not_flows hf,
          zeroEv_recv_of_not_flows (m := { m with payload := 0 }) hf]
  | _ => rfl

/-- The step of the coupling: on coupled reached chains, two valid adversaries that add
    the same events at level `ℓ` add executions whose zeroed partners are observationally
    equivalent, and the extended chains stay coupled. -/
theorem pick_couple_f1 {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false)
    (hlabel : ∀ q, labelOfText p q = qlab q) {h : Hw} {fresh : Bool} (hcpu : h.cpuFaults = false)
    (hdom0init : ∀ c, M.initDom p c = 0)
    (hrandom : ∀ q, (M.decl p).random q = []) {ℓ : Nat} {A A' : AdversaryB}
    (hvalid : A.ValidF fresh (M.execsB p h) (M.decl p) (M.initDom p))
    (hvalid' : A'.ValidF fresh (M.execsB p h) (M.decl p) (M.initDom p))
    (hsame : A.SameLowF fresh (M.decl p) (M.initDom p) ℓ (M.lowObsB p h ℓ) A')
    {hs hs' : List Execution} (hr : ReachedBF fresh (M.decl p) (M.initDom p) A hs)
    (hr' : ReachedBF fresh (M.decl p) (M.initDom p) A' hs')
    (hchain : ChainEqvZ (M.initDom p) ℓ hs hs') :
    ExecEqv (zeroMap ℓ (A hs)) (zeroMap ℓ (A' hs')) ∧
      ChainEqvZ (M.initDom p) ℓ (hs ++ [A hs]) (hs' ++ [A' hs']) := by
  obtain ⟨hExt, hsizeA, hpickE⟩ := valid_pick_execsB_f1 hrandom hvalid hr
  obtain ⟨hExt', hsizeA', hpickE'⟩ := valid_pick_execsB_f1 hrandom hvalid' hr'
  have hlen := hchain.1
  have hobs := lowObsB_eq_of_chainEqvZ_f1 hInstr hentry hout hlabel hcpu hrandom
    hvalid hvalid' hr hr' hchain
  have hpm := hsame hs hs' hr hr' hobs
  have hlastz := hchain.lastExec
  have hsizeLast : (lastExec (M.initDom p) hs).size = (lastExec (M.initDom p) hs').size :=
    hlastz.1
  set N := (lastExec (M.initDom p) hs).size with hN
  have hevBelowZ : ∀ i, i < N → (zeroMap ℓ (A hs)).event i = (zeroMap ℓ (A' hs')).event i := by
    intro i hi
    show ((A hs).event i).map (zeroEv ℓ) = ((A' hs').event i).map (zeroEv ℓ)
    rw [hExt.2.2.1 i hi, hExt'.2.2.1 i (by omega)]
    exact hlastz.2.1 i
  have hzE : M.execsB p h (zeroMap ℓ (A hs)) :=
    execsB_recvMap (zeroEv_recvOnly ℓ) hInstr hentry hout hlabel hcpu hpickE
  have hzE' : M.execsB p h (zeroMap ℓ (A' hs')) :=
    execsB_recvMap (zeroEv_recvOnly ℓ) hInstr hentry hout hlabel hcpu hpickE'
  obtain ⟨evs, hevOf, hth, hwf, hho, hdom0, hdur, hpair⟩ :=
    thread_of_execsB_f1 (hout 0) hzE
  obtain ⟨evs', hevOf', hth', hwf', hho', hdom0', hdur', hpair'⟩ :=
    thread_of_execsB_f1 (hout 0) hzE'
  have hDom : ∀ i d, (zeroMap ℓ (A hs)).DomainAt 0 i d → d = 0 :=
    domainAt_zero_of_execsB hInstr hentry hout hlabel hcpu hdom0init hzE
  have hDom' : ∀ i d, (zeroMap ℓ (A' hs')).DomainAt 0 i d → d = 0 :=
    domainAt_zero_of_execsB hInstr hentry hout hlabel hcpu hdom0init hzE'
  obtain ⟨th, th2, eh, eh', hth1, hth2, ht1, ht2, hrel, hmin1, hmin2, hpres1, hpres2,
      hsub1, hsub2⟩ :=
    thread_couple hInstr hentry hcpu hDom hDom' hth hth' (bInvD_init hentry h 0)
      (bInvD_init hentry h 0) (Or.inl rfl) hpair hpair'
      (by
        intro q hq hi
        obtain ⟨i, e⟩ := q
        exact hevOf'.1 i e ((hevBelowZ i hi).symm.trans (hevOf.2.1 (i, e) hq).1)
          (hevOf.2.1 (i, e) hq).2)
      (by
        intro q hq hi
        obtain ⟨i, e⟩ := q
        exact hevOf.1 i e ((hevBelowZ i hi).trans (hevOf'.2.1 (i, e) hq).1)
          (hevOf'.2.1 (i, e) hq).2)
  obtain ⟨e, he⟩ := exists_event_some_of_lt_size hpickE.1.1 (show N < (A hs).size by omega)
  obtain ⟨e', he'⟩ := exists_event_some_of_lt_size hpickE'.1.1
    (show N < (A' hs').size by omega)
  have hformE : f1BEventForm head lbl ch qlab e :=
    f1_b_class hInstr hentry hout hlabel hcpu hpickE N e he
  have hformE' : f1BEventForm head lbl ch qlab e' :=
    f1_b_class hInstr hentry hout hlabel hcpu hpickE' N e' he'
  have he0 : (zeroMap ℓ (A hs)).event N = some (zeroEv ℓ e) := by
    show ((A hs).event N).map (zeroEv ℓ) = _
    rw [he, Option.map_some]
  have he0' : (zeroMap ℓ (A' hs')).event N = some (zeroEv ℓ e') := by
    show ((A' hs').event N).map (zeroEv ℓ) = _
    rw [he', Option.map_some]
  have hform0 : f1BEventForm head lbl ch qlab (zeroEv ℓ e) :=
    f1BEventForm_recvMap (zeroEv_recvOnly ℓ)
      (f1_b_class hInstr hentry hout hlabel hcpu hpickE) he0
  have hform0' : f1BEventForm head lbl ch qlab (zeroEv ℓ e') :=
    f1BEventForm_recvMap (zeroEv_recvOnly ℓ)
      (f1_b_class hInstr hentry hout hlabel hcpu hpickE') he0'
  have hmem : (N, zeroEv ℓ e) ∈ eh ∨ (zeroEv ℓ e).ofHw = true :=
    mem_coupled_of_f1form hevOf hpres1 he0 hform0
  have hmem' : (N, zeroEv ℓ e') ∈ eh' ∨ (zeroEv ℓ e').ofHw = true :=
    mem_coupled_of_f1form hevOf' hpres2 he0' hform0'
  have ha : newEvent (M.initDom p) hs (A hs) = some e := by
    have h1 : (A hs).size - 1 = N := by omega
    simp only [newEvent, show (lastExec (M.initDom p) hs).size < (A hs).size by omega,
      ↓reduceIte, h1]
    exact he
  have hb : newEvent (M.initDom p) hs' (A' hs') = some e' := by
    have h1 : (A' hs').size - 1 = N := by omega
    simp only [newEvent, show (lastExec (M.initDom p) hs').size < (A' hs').size by omega,
      ↓reduceIte, h1]
    exact he'
  have hprog : progCtx (M.decl p) e = progCtx (M.decl p) e' := by
    have h1 := hpm.1
    rw [ha, hb] at h1
    simp only [Option.bind_some] at h1
    exact h1
  have hprog0 : progCtx (M.decl p) (zeroEv ℓ e) = progCtx (M.decl p) (zeroEv ℓ e') := by
    rw [progCtx_zeroEv, progCtx_zeroEv]
    exact hprog
  have hpick0 : progCtx (M.decl p) (zeroEv ℓ e) = none →
      pickB (M.decl p) ℓ (zeroMap ℓ (A hs)) (zeroEv ℓ e) =
        pickB (M.decl p) ℓ (zeroMap ℓ (A' hs')) (zeroEv ℓ e') := by
    intro hnone0
    rw [progCtx_zeroEv] at hnone0
    have ha1 : (newEvent (M.initDom p) hs (A hs)).bind (progCtx (M.decl p)) = none := by
      rw [ha]
      exact hnone0
    have ha2 : (newEvent (M.initDom p) hs (A hs)).bind glitchOfB = none := by
      rw [ha]
      exact glitchOfB_none_of_f1form hformE
    have h5 := hpm.2.2.2.2.1 ha1 ha2
    rw [ha, hb] at h5
    simp only [Option.map_some] at h5
    have hpm_pick : pickB (M.decl p) ℓ (A hs) e = pickB (M.decl p) ℓ (A' hs') e' :=
      Option.some.inj h5
    rw [pickB_zeroMap_of_f1form hformE he, pickB_zeroMap_of_f1form hformE' he']
    exact hpm_pick
  have hdet := head_det_f1 hInstr hentry (hout 0) hcpu hDom hDom' hevBelowZ hth1 hth2 ht1 ht2
    hrel (pairwise_of_sublist hsub1 hpair) (pairwise_of_sublist hsub2 hpair') hmin1 hmin2
    he0 he0' hform0 hform0' hmem hmem' hprog0 hpick0
  rw [zeroEv_zeroEv, zeroEv_zeroEv] at hdet
  have hee : zeroEv ℓ e = zeroEv ℓ e' := hdet
  have hevents : ∀ i, (zeroMap ℓ (A hs)).event i = (zeroMap ℓ (A' hs')).event i := by
    intro i
    by_cases hlt : i < N
    · exact hevBelowZ i hlt
    · by_cases heq : i = N
      · subst heq
        rw [he0, he0', hee]
      · have hbig : (zeroMap ℓ (A hs)).size ≤ i := by
          show (A hs).size ≤ i
          omega
        have hbig' : (zeroMap ℓ (A' hs')).size ≤ i := by
          show (A' hs').size ≤ i
          omega
        rw [event_none_of_le_size hwf hbig, event_none_of_le_size hwf' hbig']
  have heqvZ : ExecEqv (zeroMap ℓ (A hs)) (zeroMap ℓ (A' hs')) := by
    refine ⟨by show (A hs).size = (A' hs').size; omega, hevents,
      by rw [hdom0, hdom0'], by rw [hdur, hdur'], ?_, ?_⟩
    · intro i j hi hj
      exact execsB_po_agree_f1 hzE hzE' hevents hi hj
        (by show (A hs).size = (A' hs').size; omega)
    · intro i j
      rw [hho, hho', funext hevents]
  have hchain' : ChainEqvZ (M.initDom p) ℓ (hs ++ [A hs]) (hs' ++ [A' hs']) := by
    refine ⟨by simp only [List.length_append, List.length_singleton, hlen], ?_⟩
    intro j
    by_cases hj : j ≤ hs.length
    · have hj' : j ≤ hs'.length := by omega
      rw [List.take_append_of_le_length hj, List.take_append_of_le_length hj']
      exact hchain.2 j
    · have hj1 : (hs ++ [A hs]).length ≤ j := by
        simp only [List.length_append, List.length_singleton]
        omega
      have hj1' : (hs' ++ [A' hs']).length ≤ j := by
        simp only [List.length_append, List.length_singleton]
        omega
      rw [List.take_of_length_le hj1, List.take_of_length_le hj1']
      simp only [lastExec, List.getLast?_append, List.getLast?_singleton, Option.some_or,
        Option.getD_some]
      exact heqvZ
  exact ⟨heqvZ, hchain'⟩


end Gabbro.Core.Goal.M1.FamB3
