module

public import Core.Trusted.Proofs.AB.Inv.VisRun
public import Core.Trusted.Proofs.AB.Runtime.Cover

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}
variable {R evs : List Ev} {dom : Ctx → Nat}

theorem persists_to_in (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?) (hfresh : FreshGen (Execution.ofList R dom dR))
    (hcov : CovInv evs) {u : Nat} {l : Loc} (hu : u < evs.length) (h : (Execution.ofList R dom dR).Persists u l) :
    persistsIn evs l evs[u]? = true := by
  have hx : (Execution.ofList R dom dR).event u = evs[u]? := hpre u hu
  rcases h with ⟨c, hh, he, hc⟩ | he
  · rw [hx] at he
    rw [he]
    exact covers_to_in hpre hfresh (hcov u c hh (Or.inr he)) hc
  · rw [hx] at he
    rw [he]
    exact decide_eq_true rfl

theorem faults_of_in (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?) {u : Nat} {l : Loc} (hu : u < evs.length)
    (h : faultsIn l evs[u]? = true) : ∃ v, (Execution.ofList R dom dR).Faults u l v := by
  have hx : (Execution.ofList R dom dR).event u = evs[u]? := hpre u hu
  cases he : evs[u]? with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h hx
    cases e with
    | fault l' v =>
      change decide (l' = l) = true at h
      rw [decide_eq_true_eq] at h
      subst h
      exact ⟨v, hx⟩
    | _ => cases h

theorem faults_to_in (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?) {u : Nat} {l v : Loc} (hu : u < evs.length)
    (h : (Execution.ofList R dom dR).Faults u l v) : faultsIn l evs[u]? = true := by
  have hx : (Execution.ofList R dom dR).event u = evs[u]? := hpre u hu
  have hf : evs[u]? = some (.fault l v) := by rw [← hx]; exact h
  rw [hf]
  exact decide_eq_true rfl

/-- An event that creates no cell creates no durable cell again. -/
theorem keepsIn_none_of {evs : List Ev} {u : Nat} (h : allocExtent evs[u]? = none) : keepsIn dR evs u = false := by
  rcases dR with _ | ⟨b, n⟩
  · rfl
  · show (allocAt b evs[u]? && decide (allocExtent evs[u]? = some n) &&
        keyFlowsInto (lastKeyAt evs b u) (allocKey evs[u]?)) = false
    rw [h, decide_eq_false (fun (h : (none : Option Nat) = some n) => Option.some_ne_none n h.symm), Bool.and_false,
      Bool.false_and]


theorem updates_to_upd (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?) (hfresh : FreshGen (Execution.ofList R dom dR))
    (hcov : CovInv evs) {u : Nat} {l : Loc} (hu : u < evs.length) (h : (Execution.ofList R dom dR).Updates u l) :
    effIn dR evs l u = true := by
  have hx : (Execution.ofList R dom dR).event u = evs[u]? := hpre u hu
  unfold effIn
  rcases h with hup | hz | hfault
  · rcases hup with ⟨hh, e, a, d, he, hw, hl⟩ |
      ⟨l', w, hh, e, he, hl', hw2ev, hw, hl, hlt, hlatest, hnodrain, hnocrash⟩ | ⟨l', v, he, hl'⟩
    · rw [hx] at he
      rw [Bool.and_eq_true]
      refine ⟨?_, by rw [Bool.not_eq_true']; exact keepsIn_none_of (by rw [he]; rfl)⟩
      rw [Bool.or_eq_true]
      left
      rw [he]
      show (e.kind.writes && decide (e.loc = l)) = true
      simp only [hw, decide_eq_true hl, Bool.and_true]
    · rw [hx] at he
      rw [Bool.and_eq_true]
      refine ⟨?_, by rw [Bool.not_eq_true']; exact keepsIn_none_of (by rw [he]; rfl)⟩
      rw [Bool.or_eq_true]
      right
      unfold drainedAt
      rw [he]
      show (decide (l' = l) && (List.range u).any (fun w => match evs[w]? with
        | some (.devWrite _ e) => e.kind.writes && decide (e.loc = l) &&
            ((List.range u).all fun w' => match evs[w']? with
              | some (.devWrite _ ee') => !(decide (w < w') && ee'.kind.writes && decide (ee'.loc = l))
              | _ => true) &&
            ((List.range u).all fun k => !(decide (w < k) && consumesAt evs l k))
        | _ => false)) = true
      rw [hl', decide_eq_true rfl, Bool.true_and]
      apply List.any_eq_true.mpr
      refine ⟨w, List.mem_range.mpr hlt, ?_⟩
      have hw3 : evs[w]? = (Execution.ofList R dom dR).event w := (hpre w (hlt.trans hu)).symm
      rw [hw3, hw2ev]
      simp only [Bool.and_eq_true]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · exact hw
      · exact decide_eq_true hl
      · apply List.all_eq_true.mpr
        intro w' hw'
        rw [List.mem_range] at hw'
        cases hev' : evs[w']? with
        | none => rfl
        | some x =>
          cases x with
          | devWrite hh' ee' =>
            dsimp only
            by_cases hlt2 : w < w'
            · rw [decide_eq_true hlt2]
              by_cases hw'w : ee'.kind.writes = true
              · have hlne : ee'.loc ≠ l :=
                  hlatest w' hh' ee' hlt2 hw' ((hpre w' (hw'.trans hu)).trans hev') hw'w
                rw [hw'w, decide_eq_false hlne]
                rfl
              · cases hkw : ee'.kind.writes with
                | false => rfl
                | true => exact absurd hkw hw'w
            · simp only [decide_eq_false hlt2, Bool.false_and, Bool.not_false]
          | _ => rfl
      · apply List.all_eq_true.mpr
        intro k hk
        rw [List.mem_range] at hk
        by_cases hkw : w < k
        · simp only [decide_eq_true hkw, Bool.true_and]
          unfold consumesAt
          cases hev' : evs[k]? with
          | none => rfl
          | some x =>
            cases x with
            | drainDev l'' =>
              dsimp only
              by_cases hl'' : l'' = l
              · have heq2 : (Execution.ofList R dom dR).event k = some (Ev.drainDev l'') :=
                  (hpre k (hk.trans hu)).trans hev'
                subst hl''
                exact absurd heq2 (hnodrain k hkw hk)
              · simp only [decide_eq_false hl'', Bool.not_false]
            | crash =>
              have heq2 : (Execution.ofList R dom dR).event k = some Ev.crash :=
                (hpre k (hk.trans hu)).trans hev'
              exact absurd heq2 (hnocrash k hkw hk)
            | _ => rfl
        · simp only [decide_eq_false hkw, Bool.false_and, Bool.not_false]
    · rw [hx] at he
      rw [Bool.and_eq_true]
      refine ⟨?_, by rw [Bool.not_eq_true']; exact keepsIn_none_of (by rw [he]; rfl)⟩
      rw [Bool.or_eq_true]
      left
      rw [he]
      show (false || decide (l' = l)) = true
      rw [decide_eq_true hl', Bool.false_or]
  · have hz' := zeroes_to_in hpre hfresh hcov hu hz
    rw [Bool.and_eq_true]
    refine ⟨?_, by rw [Bool.not_eq_true']; exact zeroes_not_keeps hpre hu hz⟩
    rw [Bool.or_eq_true]
    left
    cases he : evs[u]? with
    | none => rw [he] at hz'; cases hz'
    | some e =>
      rw [he] at hz'
      cases e with
      | access => cases hz'
      | devWrite _ _ => simp only [zeroesIn] at hz'; cases hz'
      | drainDev _ => simp only [zeroesIn] at hz'; cases hz'
      | flushDev _ _ _ => simp only [zeroesIn] at hz'; cases hz'
      | undWrite _ _ => simp only [zeroesIn] at hz'; cases hz'
      | _ => simp only [updatesIn, setsIn, hz', Bool.true_or]
  · cases hfault with
    | intro v hf =>
      have hf' : evs[u]? = some (.fault l v) := by rw [← hx]; exact hf
      rw [Bool.and_eq_true]
      refine ⟨?_, by rw [Bool.not_eq_true']; exact keepsIn_none_of (by rw [hf']; rfl)⟩
      rw [Bool.or_eq_true]
      left
      rw [hf']
      show setsIn evs l (some (Ev.fault l v)) = true
      simp only [setsIn, faultsIn, undWritesIn, zeroesIn, decide_true, Bool.true_or, Bool.or_true]

/-- An update of B is one the reading counts. -/
theorem updates_to_in (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?) (hfresh : FreshGen (Execution.ofList R dom dR))
    (hcov : CovInv evs) {u : Nat} {l : Loc} (hu : u < evs.length) (h : (Execution.ofList R dom dR).Updates u l) :
    effIn dR evs l u = true := by
  exact updates_to_upd hpre hfresh hcov hu h

/-- An update the reading counts is one of B. -/
theorem updates_of_in (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?) {u : Nat} {l : Loc} (hu : u < evs.length)
    (h : effIn dR evs l u = true) : (Execution.ofList R dom dR).Updates u l := by
  unfold effIn at h
  rw [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  have hx : (Execution.ofList R dom dR).event u = evs[u]? := hpre u hu
  rcases h.1 with hup | hdrain
  · cases he : evs[u]? with
    | none => rw [he] at hup; cases hup
    | some e =>
      rw [he] at hup hx
      cases e with
      | access hh ev a d =>
        change (ev.kind.writes && decide (ev.loc = l)) = true at hup
        rw [Bool.and_eq_true, decide_eq_true_eq] at hup
        exact Or.inl (Or.inl ⟨hh, ev, a, d, hx, hup.1, hup.2⟩)
      | fault l' v =>
        change setsIn evs l (some (Ev.fault l' v)) = true at hup
        simp only [setsIn, faultsIn, undWritesIn, zeroesIn, Bool.false_or, Bool.or_false] at hup
        rw [decide_eq_true_eq] at hup
        subst hup
        exact Or.inr (Or.inr ⟨v, hx⟩)
      | undWrite l' v =>
        change (false || decide (l' = l)) = true at hup
        rw [Bool.false_or, decide_eq_true_eq] at hup
        subst hup
        exact Or.inl (Or.inr (Or.inr ⟨l', v, hx, rfl⟩))
      | _ =>
        simp only [updatesIn, setsIn, faultsIn, undWritesIn, Bool.or_false] at hup
        exact Or.inr (Or.inl (zeroes_of_in hpre hu (by rw [he]; exact hup) h.2))
  · cases he : evs[u]? with
    | none =>
      unfold drainedAt at hdrain
      rw [he] at hdrain
      cases hdrain
    | some e =>
      unfold drainedAt at hdrain
      rw [he] at hdrain
      cases e with
      | drainDev l' =>
        change (decide (l' = l) && (List.range u).any (fun w => match evs[w]? with
          | some (.devWrite _ ee) => ee.kind.writes && decide (ee.loc = l) &&
              ((List.range u).all fun w' => match evs[w']? with
                | some (.devWrite _ ee') => !(decide (w < w') && ee'.kind.writes && decide (ee'.loc = l))
                | _ => true) &&
              ((List.range u).all fun k => !(decide (w < k) && consumesAt evs l k))
          | _ => false)) = true at hdrain
        rw [Bool.and_eq_true, decide_eq_true_eq] at hdrain
        obtain ⟨w, hwmem, hpred⟩ := List.any_eq_true.mp hdrain.2
        have hlt : w < u := List.mem_range.mp hwmem
        cases hw2 : evs[w]? with
        | none => rw [hw2] at hpred; cases hpred
        | some e2 =>
          rw [hw2] at hpred
          cases e2 with
          | devWrite hh ee =>
            change (ee.kind.writes && decide (ee.loc = l) &&
              ((List.range u).all fun w' => match evs[w']? with
                | some (.devWrite _ ee') => !(decide (w < w') && ee'.kind.writes && decide (ee'.loc = l))
                | _ => true) &&
              ((List.range u).all fun k => !(decide (w < k) && consumesAt evs l k))) = true at hpred
            simp only [Bool.and_eq_true] at hpred
            obtain ⟨⟨⟨hwrites, hlocl⟩, hall1⟩, hall2⟩ := hpred
            rw [decide_eq_true_eq] at hlocl
            exact Or.inl (Or.inr (Or.inl ⟨l', w, hh, ee, by rw [hx, he], hdrain.1,
              (hpre w (hlt.trans hu)).trans hw2, hwrites, hlocl, hlt,
              fun w' hh' ee' hlt2 hlt3 hev' hw'w hlocEq => by
                have h1 := List.all_eq_true.mp hall1 w' (List.mem_range.mpr hlt3)
                have hev2 : evs[w']? = some (Ev.devWrite hh' ee') :=
                  ((hpre w' (hlt3.trans hu)).symm.trans hev')
                have h1' : !(decide (w < w') && ee'.kind.writes && decide (ee'.loc = l)) = true := by
                  rw [hev2] at h1
                  exact h1
                rw [decide_eq_true hlt2, hw'w, decide_eq_true hlocEq] at h1'
                exact absurd h1' (by decide),
              fun k hk1 hk2 hkEv => by
                have h2 := List.all_eq_true.mp hall2 k (List.mem_range.mpr hk2)
                unfold consumesAt at h2
                have hkEv2 : (Execution.ofList R dom dR).event k = some (Ev.drainDev l) := hkEv
                have hev2 : evs[k]? = some (Ev.drainDev l) :=
                  ((hpre k (hk2.trans hu)).symm.trans hkEv2)
                have h2' : !(decide (w < k) && decide (l = l)) = true := by
                  rw [hev2] at h2
                  exact h2
                rw [decide_eq_true hk1, decide_eq_true rfl] at h2'
                exact absurd h2' (by decide),
              fun k hk1 hk2 hkEv => by
                have h2 := List.all_eq_true.mp hall2 k (List.mem_range.mpr hk2)
                unfold consumesAt at h2
                have hev2 : evs[k]? = some Ev.crash :=
                  ((hpre k (hk2.trans hu)).symm.trans hkEv)
                have h2' : !(decide (w < k) && true) = true := by
                  rw [hev2] at h2
                  exact h2
                rw [decide_eq_true hk1] at h2'
                exact absurd h2' (by decide)⟩))
          | _ => cases hpred
      | _ => cases hdrain

/-- An event of context `c` happens before a later event `c` follows: one of its own or a crash. -/
theorem hb_to_mine {c : Ctx} {j n : Nat} {e e' : Ev} (hjn : j < n) (hj : R[j]? = some e)
    (hc : e.ctx = c ∧ e.ofHw = false) (hn : R[n]? = some e') (hm : Mine c e') : Hb (Execution.ofList R dom dR) j n := by
  rcases mine_iff.mp hm with h | h
  · exact Hb.po ⟨hjn, _, _, hj, hn, hc.1.trans h.1.symm, hc.2, h.2⟩
  · subst h
    exact hb_to_crash hjn (by rw [hj]; rfl) hn

/-- An event that is neither of context `c` nor a crash is not one `c` follows. -/
theorem not_mine {c : Ctx} {e : Ev} (hc : e.ctx ≠ c) (hcr : isCrashEv e = false) : ¬ Mine c e := by
  rintro (⟨h, _⟩ | h)
  · exact hc h
  · rw [hcr] at h
    cases h

/-- An event of the hardware other than a crash is one no context follows. -/
theorem not_mine_hw {c : Ctx} {e : Ev} (hh : e.ofHw = true) (hcr : isCrashEv e = false) : ¬ Mine c e := by
  rintro (⟨_, h⟩ | h)
  · rw [hh] at h
    cases h
  · rw [hcr] at h
    cases h

end Gabbro.Core.AB
