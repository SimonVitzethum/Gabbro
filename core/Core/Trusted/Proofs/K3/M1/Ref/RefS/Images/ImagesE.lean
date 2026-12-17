module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Images.ImagesC
public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Tag

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  `sImageList` refuter (NV:235, index `7`): the fair infinite jump loop of
  `Progresses` never advances, waits, spins on the outside, crashes or ends.
-/

/-- NV:235 index `7` (`Progresses`): the constant fair run that jumps in place
forever satisfies the fairness premise but none of its conclusions. -/
theorem ref235_7 {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    (hacc : M.accepts (rText [.switch 20007 20007]) = false)
    (hforms : M.srules.forms (rText [.switch 20007 20007]) = [rText [.switch 20007 20007]])
    (hT : M.srules.template (rText [.switch 20007 20007]) =
      [(S.SInstr.jmp 0, none)]) :
    ∃ os hw, ¬ M.accepts (rText [.switch 20007 20007]) ∧ WellFormedText (rText [.switch 20007 20007]) ∧
      M.hwOkS (rText [.switch 20007 20007]) hw ∧ S.OsOk (M.scontract (rText [.switch 20007 20007])) os ∧
      ¬ (sImageList (M.simage (rText [.switch 20007 20007])) os hw).getD 7 True := by
  obtain ⟨hw, hhw, hcrashes, hfaults, -, hcpu, hsamp, -, hspec, -, -, -, -, -⟩ :=
    exists_hwOkS_rText (crashes := false) (faults := false) (rowsOfS_rText_switch hE)
      (fun i hi => by
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl))
      (fun c hc => by
        obtain ⟨i, hi, hm, -⟩ := hc
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> omega)
      (image_code_lt hforms hT) (by simp only [List.length_cons, List.length_nil]; omega)
      (fun _ => rfl)
  have hcode0 : (M.simage (rText [.switch 20007 20007])).code 0 = some (.jmp 0) := by
    rw [(image_code_of hforms hT 0).1]
    simp only [List.getElem?_cons_zero, Option.map_some]
  have hann0 : (M.simage (rText [.switch 20007 20007])).ann 0 = none := by
    rw [(image_code_of hforms hT 0).2]
    simp only [List.getElem?_cons_zero, Option.bind_some]
  set t0 : S.Thread := S.Thread.start S.genericOs.startRegs S.genericOs.startFlags with ht0def
  have ht0 : (S.SState.start S.genericOs).threads 0 = some t0 := rfl
  have ht0rip : t0.rip = 0 := rfl
  have hdone0 : t0.done = false := thread_start_facts.2.1
  have hPstart : ∀ j, (S.SState.start S.genericOs).threads j =
      if j = 0 then some t0 else none := by
    intro j
    show (if j = 0 then some t0 else none) = if j = 0 then some t0 else none
    by_cases hj : j = 0
    · subst hj
      rfl
    · simp only [if_neg hj]
  have hstep : S.SStep (M.simage (rText [.switch 20007 20007])).code S.genericOs hw
      (S.SState.start S.genericOs) (.exec 0 0) (S.SState.start S.genericOs) := by
    have h := step_jmp (os := S.genericOs) (hw := hw) ht0 thread_start_facts.2.1
      thread_start_facts.2.2.1 hcode0 (fun n hn => by
        have hb : ({ t0 with rip := 0 } : S.Thread).buf = [] := rfl
        rw [hb]
        simp only [List.length_nil]
        omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
    have hseq : execSucc (S.SState.start S.genericOs) 0 { t0 with rip := 0 }
        (S.SState.start S.genericOs).mem = S.SState.start S.genericOs := by
      simp only [execSucc, S.SState.start]
      congr 1
      funext j
      by_cases hj : j = 0
      · subst hj
        simp only [↓reduceIte, ht0def]
        rfl
      · simp only [hj, ↓reduceIte]
    rw [ht0rip, hseq] at h
    exact h
  set st : Nat → S.SState := fun _ => S.SState.start S.genericOs with hstdef
  set lb : Nat → S.SEv := fun _ => S.SEv.exec 0 0 with hlbdef
  have hInf : S.InfRun (M.simage (rText [.switch 20007 20007])) S.genericOs hw st lb := by
    refine ⟨rfl, fun n => hstep, fun n => ?_⟩
    apply outsideKeeps_none
    intro p hp
    simp only [S.prefixOf, List.mem_map, List.mem_range] at hp
    obtain ⟨m, -, rfl⟩ := hp
    exact ⟨fun party a v hv => S.SEv.noConfusion hv,
      fun party a hv => S.SEv.noConfusion hv⟩
  have hk0_of : ∀ {k t}, (S.SState.start S.genericOs).threads k = some t → k = 0 := by
    intro k t hk
    by_cases hk0 : k = 0
    · exact hk0
    · have hPk := hPstart k
      simp only [if_neg hk0] at hPk
      rw [hPk] at hk
      cases hk
  have henabled : ∀ {k}, S.Enabled (M.simage (rText [.switch 20007 20007])) S.genericOs hw
      (S.SState.start S.genericOs) k → k = 0 := by
    intro k he
    obtain ⟨e, s', hstepk, heth⟩ := he
    cases hstepk with
    | exec hk _ _ _ _ _ _ _ _ _ =>
        have hkk := hk0_of hk
        rw [← Option.some.inj heth]
        exact hkk
    | drain hk _ =>
        change (none : Option Nat) = some k at heth
        cases heth
    | call hk _ _ _ _ _ _ _ _ _ _ =>
        have hkk := hk0_of hk
        rw [← Option.some.inj heth]
        exact hkk
    | flush hk _ _ _ _ _ =>
        have hkk := hk0_of hk
        rw [← Option.some.inj heth]
        exact hkk
    | evict =>
        change (none : Option Nat) = some k at heth
        cases heth
    | crash _ =>
        change (none : Option Nat) = some k at heth
        cases heth
    | fault _ _ =>
        change (none : Option Nat) = some k at heth
        cases heth
    | glitch _ _ hk _ _ _ =>
        change (none : Option Nat) = some k at heth
        cases heth
    | spec hk _ _ _ _ =>
        change (none : Option Nat) = some k at heth
        cases heth
    | outside _ =>
        change (none : Option Nat) = some k at heth
        cases heth
    | outsideRead =>
        change (none : Option Nat) = some k at heth
        cases heth
    | sampled _ _ _ _ =>
        change (none : Option Nat) = some k at heth
        cases heth
    | trap hk _ _ _ _ _ =>
        have hkk := hk0_of hk
        rw [← Option.some.inj heth]
        exact hkk
    | flushDone _ =>
        change (none : Option Nat) = some k at heth
        cases heth
    | wait hk _ _ _ _ _ =>
        have hkk := hk0_of hk
        rw [← Option.some.inj heth]
        exact hkk
    | splitTrap hk _ _ _ _ _ _ _ =>
        have hkk := hk0_of hk
        rw [← Option.some.inj heth]
        exact hkk
    | outsideOffer _ _ _ _ =>
        change (none : Option Nat) = some k at heth
        cases heth
    | udTrap hk _ _ _ _ =>
        have hkk := hk0_of hk
        rw [← Option.some.inj heth]
        exact hkk
    | stopNow hk _ _ _ =>
        have hkk := hk0_of hk
        rw [← Option.some.inj heth]
        exact hkk
  have hFair : S.Fair (M.simage (rText [.switch 20007 20007])) S.genericOs hw st lb := by
    refine ⟨?_, ?_, ?_⟩
    · intro k hk n
      have hk0 : k = 0 := by
        obtain ⟨m, -, hm⟩ := hk 0
        exact henabled hm
      subst hk0
      exact ⟨n, Nat.le_refl n, Or.inl rfl⟩
    · intro n k t ht hbuf
      have hk0 : k = 0 := hk0_of ht
      subst hk0
      have ht' : (S.SState.start S.genericOs).threads 0 = some t := ht
      rw [ht0] at ht'
      obtain rfl : t = t0 := (Option.some.inj ht').symm
      have hbuf0 : t0.buf = [] := rfl
      exact absurd hbuf0 hbuf
    · intro n k a hf
      have hfl : (S.SState.start S.genericOs).flushing = [] := rfl
      rw [hfl] at hf
      cases hf
  have htail : ∃ N, ∀ m, N ≤ m → (∀ a v, lb m ≠ S.SEv.fault a v) ∧
      (∀ k r v, lb m ≠ S.SEv.glitch k r v) ∧ lb m ≠ S.SEv.crash :=
    ⟨0, fun m _ => ⟨fun a v h => S.SEv.noConfusion h, fun k r v h => S.SEv.noConfusion h,
      fun h => S.SEv.noConfusion h⟩⟩
  refine ⟨S.genericOs, hw, by rw [hacc]; exact Bool.false_ne_true, (wellFormed_rText_switch (n := 20007) (by omega)),
    hhw, osOk_switch, ?_⟩
  intro hget
  change S.Progresses (M.simage (rText [.switch 20007 20007])) S.genericOs hw at hget
  obtain ⟨m, -, hconcl⟩ := hget st lb hInf hFair htail 0 0 t0 ht0 hdone0
  rcases hconcl with hadv | hwait | hspin | hcrash | ⟨t', ht', hdone'⟩
  · rcases hadv with ⟨n, args, r, ps, hlb, -⟩ | ⟨t, o, -, ht, hann, -, -⟩
    · exact S.SEv.noConfusion hlb
    · have ht0eq : t = t0 := by
        have ht' : (S.SState.start S.genericOs).threads 0 = some t := ht
        rw [ht0] at ht'
        exact (Option.some.inj ht').symm
      subst ht0eq
      rw [ht0rip, hann0] at hann
      cases hann
  · obtain ⟨t, ht, -, hcode, -⟩ := hwait
    have ht' : (S.SState.start S.genericOs).threads 0 = some t := ht
    rw [ht0] at ht'
    obtain rfl : t = t0 := (Option.some.inj ht').symm
    rw [ht0rip, hcode0] at hcode
    cases hcode
  · obtain ⟨-, -, tr', s', i, j, hrun', -, -, -, hm1, hm2, hm3, -, -, hadvi⟩ := hspin
    have hprelen : (S.prefixOf st lb m).length = m := by
      simp only [S.prefixOf, List.length_map, List.length_range]
    have hmi : m ≤ i := by omega
    have hlt : i - m < tr'.length := by omega
    have hne : tr'[i - m]? ≠ none := by
      intro hn
      rw [List.getElem?_eq_none_iff] at hn
      omega
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists.mp hne
    obtain ⟨st_i, e_i⟩ := x
    have htrm : tr'[i - m]? = some (st_i, e_i) := hx.symm
    obtain ⟨hPinv, hnotcall⟩ := jmp_inv hcode0 hcrashes hfaults hcpu hsamp hspec hrun'
      hPstart rfl (i - m) st_i e_i htrm
    have hx2 : ((S.prefixOf st lb m) ++ tr')[i]? = some (st_i, e_i) := by
      rw [List.getElem?_append_right (by rw [hprelen]; exact hmi), hprelen, htrm]
    rcases hadvi with ⟨n, args, r, ps, hlb, -⟩ | ⟨t, o, -, ht, hann, -, -⟩
    · have hlb' : (fun j' => (((S.prefixOf st lb m) ++ tr')[j']?).elim S.SEv.crash
          Prod.snd) i = e_i := by
        show (((S.prefixOf st lb m) ++ tr')[i]?).elim S.SEv.crash Prod.snd = e_i
        rw [hx2]
        rfl
      rw [hlb'] at hlb
      exact hnotcall n args r ps hlb
    · have hstFun : (fun j' => (((S.prefixOf st lb m) ++ tr')[j']?).elim s' Prod.fst) i =
          st_i := by
        show (((S.prefixOf st lb m) ++ tr')[i]?).elim s' Prod.fst = st_i
        rw [hx2]
        rfl
      rw [hstFun] at ht
      have ht0eq : t = t0 := by
        have h0 := hPinv 0
        simp only [↓reduceIte] at h0
        have ht0eq' : (S.Thread.start S.genericOs.startRegs S.genericOs.startFlags) = t := by
          rw [h0] at ht
          exact Option.some.inj ht
        exact ht0eq'.symm
      subst ht0eq
      rw [ht0rip, hann0] at hann
      cases hann
  · exact S.SEv.noConfusion hcrash
  · have ht'' : (S.SState.start S.genericOs).threads 0 = some t' := ht'
    rw [ht0] at ht''
    obtain rfl : t' = t0 := (Option.some.inj ht'').symm
    rw [hdone0] at hdone'
    cases hdone'

end Gabbro.Core.Goal.M1.RefS
