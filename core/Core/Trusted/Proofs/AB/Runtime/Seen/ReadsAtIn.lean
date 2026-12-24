module

public import Core.Trusted.Proofs.AB.Runtime.Seen.ShownIn

/-
  What B lets an event read of a word at a point of a reading: the update some bytes of the word show has the value the
  events give it (`readValue_in`), no later one that touches them certainly holds (`shown_unsure`), and so the word of A
  is one B's coherence allows there (`readsAt_vis`).
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- The update some bytes of a word show after `pre` has, on B, the value the events give it, and zero when they show
    none. -/
theorem readValue_in {dur : Option (Nat × Nat)} {p : Bytes} {evs pre : List Ev} {domB : Ctx → Nat} {τ : Nat}
    (hpre : ∀ k, k < τ → pre[k]? = evs[k]?) (hlen : pre.length = τ)
    (huw : ∀ (l v i : Nat), pre[i]? ≠ some (Ev.undWrite l v)) (addr : Loc) :
    ReadValue (Execution.ofList evs domB dR (ua0 := ua)) addr (visibleUpdate dur pre addr p)
      (valueIn addr pre (visibleUpdate dur pre addr p)) := by
  cases hv : visibleUpdate dur pre addr p with
  | none =>
    have hs0 : (Execution.ofList evs domB dR (ua0 := ua)).seedVal addr = 0 := by
      cases dR with
      | none => rfl
      | some bn =>
        obtain ⟨b, n⟩ := bn
        show (if b ≤ addr ∧ addr < b + n then (0 : Nat) else 0) = 0
        split <;> rfl
    show 0 = (Execution.ofList evs domB dR (ua0 := ua)).seedVal addr
    rw [hs0]
  | some i =>
    have hshown := shownUpdate_in (ua := ua) (domB := domB) (dR := dR) hpre hlen huw hv
    rcases hshown.2 with ⟨h, e, a, d, he, _, _, hval⟩ | ⟨hz, h0⟩ |
      ⟨l', w, hh, ee, he1, hl'eq, he2, hw2, hl2, hval, hlt, hlast, hnodrain, hnocrash, hnoreset, hnodrainTo⟩ |
      ⟨hh, ee, vv, ww, he1, hloc1, he2, hw2t, hl2, hval, hlt, hpend⟩ |
      ⟨c, base, size, gen, owner, label, kind, purpose, dur, ly, shp, content, hev, hb1, hb2, hval⟩ |
      ⟨l, hres, h0⟩ | hf
    · exact Or.inl ⟨h, e, a, d, he, hval⟩
    · exact Or.inr (Or.inl ⟨hz, h0⟩)
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
      exact ⟨l', w, hh, ee, he1, hval, he2, hw2, hl2.trans hl'eq.symm,
        hlt, fun w' h' e' hw' hwi hev' hw'w => by
          rcases hlast w' h' e' hw' hwi hev' hw'w with hh | ⟨k, hk1, hk2, hkEv⟩
          · exact Or.inl (fun hloc => hh (hloc.trans hl'eq))
          · refine Or.inr ⟨k, hk1, hk2, ?_⟩
            rcases hkEv with hd | hc | ⟨d, hd⟩ | ⟨v', hd, hdId⟩
            · exact Or.inl (by rw [hl'eq]; exact hd)
            · exact Or.inr (Or.inl hc)
            · exact Or.inr (Or.inr (Or.inl ⟨d, hd⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨v', hd, by
              rw [hl'eq]
              unfold identAlive at hdId ⊢
              rw [identState_congr (f := (Execution.ofList evs domB dR (ua0 := ua)).event)
                (g := fun j_1 => evs[j_1]?) (fun j hj => rfl)]
              exact hdId⟩)),
        fun k hk1 hk2 hkEv => hnodrain k hk1 hk2 (by
          rw [← hl'eq]; exact hkEv),
        ⟨fun k hk1 hk2 hkEv => hnocrash k hk1 hk2 hkEv, fun k hk1 hk2 d hkEv => hnoreset k hk1 hk2 d hkEv, by
            have haliveEv : identAlive (fun j_1 => evs[j_1]?) addr hh ee w i = true := by
              have key : ∀ u, w < u → u ≤ i →
                  identAlive (fun j_1 => evs[j_1]?) addr hh ee w u = true := by
                intro u
                induction u with
                | zero => intro hu _; exact absurd hu (Nat.not_lt_zero w)
                | succ u ih =>
                  intro hu hu2
                  by_cases huw : u = w
                  · subst huw
                    exact identAlive_posting he2
                  · have hwu : w < u := by omega
                    have ih' := ih hwu (by omega)
                    have hult : u < i := by omega
                    have hc1 := hnodrain u hwu hult
                    have hc2 := hnocrash u hwu hult
                    have hc3 := hnoreset u hwu hult
                    have hc4 := hnodrainTo u hwu hult
                    unfold identAlive at ih' ⊢
                    rw [identState_succ]
                    cases hev' : evs[u]? with
                    | none =>
                      simp only [identStep, hev']
                      exact ih'
                    | some x =>
                      cases x with
                      | devWrite h' e' =>
                        by_cases hid : (decide (h' = hh) && e'.same ee) = true
                        · simp only [identStep, hev', hid, eq_self_iff_true, ite_true,
                            decide_eq_false (show ¬u = w by omega), Bool.or_false]
                          exact ih'
                        · have hnf : (decide (h' = hh) && e'.same ee) = false := by
                            rw [← Bool.not_eq_true]; exact hid
                          simp only [identStep, hev', hnf, Bool.false_eq_true, ite_false]
                          exact ih'
                      | drainDevTo h' e' v' =>
                        rcases hc4 h' e' v' with h1 | h1 | h1
                        · exact absurd hev' h1
                        · have hnf : (decide (h' = hh) && e'.same ee) = false := by
                            rw [← Bool.not_eq_true]
                            intro htrue
                            rw [Bool.and_eq_true] at htrue
                            apply h1
                            refine ⟨?_, Event.same_eq htrue.2⟩
                            by_contra hc
                            rw [decide_eq_false hc] at htrue
                            cases htrue.1
                          simp only [identStep, hev', hnf, Bool.false_eq_true, ite_false]
                          exact ih'
                        · unfold identAlive at h1
                          rw [identState_succ] at h1
                          exact h1
                      | drainDev l'' =>
                        by_cases hl'' : l'' = addr
                        · subst hl''
                          exact absurd hev' hc1
                        · simp only [identStep, hev', hl'', if_false]
                          exact ih'
                      | crash => exact absurd hev' hc2
                      | resetDev d' => exact absurd hev' (hc3 d')
                      | _ =>
                        simp only [identStep, hev']
                        exact ih'
              exact key i hlt (Nat.le_refl i)
            unfold identAlive at haliveEv ⊢
            rw [hl'eq, identState_congr (f := (Execution.ofList evs domB dR (ua0 := ua)).event)
              (g := fun j_1 => evs[j_1]?) (fun j hj => rfl)]
            exact haliveEv⟩⟩
    · have haliveEv : identAlive (fun j_1 => evs[j_1]?) ee.loc hh ee ww i = true := by
        have key : ∀ u, ww < u → u ≤ i →
            identAlive (fun j_1 => evs[j_1]?) ee.loc hh ee ww u = true := by
          intro u
          induction u with
          | zero => intro hu _; exact absurd hu (Nat.not_lt_zero ww)
          | succ u ih =>
            intro hu hu2
            by_cases huw : u = ww
            · subst huw
              exact identAlive_posting he2
            · have hwu : ww < u := by omega
              have ih' := ih hwu (by omega)
              have hult : u < i := by omega
              obtain ⟨hc1, hc2, hc3, hc4⟩ := hpend u hwu hult
              unfold identAlive at ih' ⊢
              rw [identState_succ]
              cases hev' : evs[u]? with
              | none =>
                simp only [identStep, hev']
                exact ih'
              | some x =>
                cases x with
                | devWrite h' e' =>
                  by_cases hid : (decide (h' = hh) && e'.same ee) = true
                  · simp only [identStep, hev', hid, eq_self_iff_true, ite_true,
                      decide_eq_false (show ¬u = ww by omega), Bool.or_false]
                    exact ih'
                  · have hnf : (decide (h' = hh) && e'.same ee) = false := by
                      rw [← Bool.not_eq_true]; exact hid
                    simp only [identStep, hev', hnf, Bool.false_eq_true, ite_false]
                    exact ih'
                | drainDevTo h' e' v' =>
                  rcases hc4 h' e' v' hev' with h1 | h1
                  · have hnf : (decide (h' = hh) && e'.same ee) = false := by
                      rw [← Bool.not_eq_true]
                      intro htrue
                      rw [Bool.and_eq_true] at htrue
                      apply h1
                      refine ⟨?_, Event.same_eq htrue.2⟩
                      by_contra hc
                      rw [decide_eq_false hc] at htrue
                      cases htrue.1
                    simp only [identStep, hev', hnf, Bool.false_eq_true, ite_false]
                    exact ih'
                  · unfold identAlive at h1
                    rw [identState_succ] at h1
                    exact h1
                | drainDev l'' =>
                  by_cases hl'' : l'' = ee.loc
                  · subst hl''
                    rw [hl2] at hev'
                    exact absurd hev' hc1
                  · simp only [identStep, hev', hl'', if_false]
                    exact ih'
                | crash => exact absurd hev' hc2
                | resetDev d' => exact absurd hev' (hc3 d')
                | _ =>
                  simp only [identStep, hev']
                  exact ih'
        exact key i hlt (Nat.le_refl i)
      have haliveEv' : identAlive (Execution.ofList evs domB dR (ua0 := ua)).event ee.loc hh ee ww i = true := by
        unfold identAlive at haliveEv ⊢
        rw [identState_congr (f := (Execution.ofList evs domB dR (ua0 := ua)).event)
          (g := fun j_1 => evs[j_1]?) (fun j hj => rfl)]
        exact haliveEv
      have hfun : ∀ k, ww < k → k < i →
        (Execution.ofList evs domB dR (ua0 := ua)).event k ≠ some (.drainDev ee.loc) ∧
          (Execution.ofList evs domB dR (ua0 := ua)).event k ≠ some .crash ∧
          ∀ d, (Execution.ofList evs domB dR (ua0 := ua)).event k ≠ some (.resetDev d) := by
        intro k hk1 hk2
        obtain ⟨h1, h2, h3, -⟩ := hpend k hk1 hk2
        exact ⟨fun h => h1 (by rw [hl2] at h; exact h), h2, h3⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hh, ee, vv, ww, he1, hval, he2, hw2t, rfl, hlt,
        hfun, haliveEv'⟩))))))
    · refine Or.inr (Or.inr (Or.inl ?_))
      exact ⟨c, base, size, gen, owner, label, kind, purpose, dur, ly, shp,
        content, hev, hb1, hb2, hval⟩
    · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
      exact ⟨l, hres, h0⟩
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨addr, hf⟩

/-- No update of the word that touches the bytes lies after the one they show and certainly holds. -/
theorem shown_unsure {evs pre : List Ev} {domB : Ctx → Nat} {τ : Nat} {p : Bytes}
    (hpre : ∀ k, k < τ → pre[k]? = evs[k]?) (hlen : pre.length = τ)
    (hb : ∀ i j, Hb (Execution.ofList evs domB dR (ua0 := ua)) i j → i < j)
    (hfresh : FreshGen (Execution.ofList evs domB dR (ua0 := ua))) (hcov : CovInv pre)
    (hhere : (evs[τ]?).isSome = true) {addr : Loc} {u : Nat}
    (hu : (Execution.ofList evs domB dR (ua0 := ua)).Updates u addr)
    (hm : (Execution.ofList evs domB dR (ua0 := ua)).Meets u p)
    (hlt : ∀ w, visibleUpdate dR pre addr p = some w → w < u)
    (huτ : Hb (Execution.ofList evs domB dR (ua0 := ua)) u τ) :
    ¬ (Execution.ofList evs domB dR (ua0 := ua)).SurelySurvives u addr τ := by
  subst hlen
  intro hsure
  have hpre' : ∀ i, i < pre.length → evs[i]? = pre[i]? := fun i hi => (hpre i hi).symm
  have hul : u < pre.length := hb u _ huτ
  have hsv := survivesIn_of_surely hpre' hb hfresh hcov hul hhere hsure
  have hup := updates_to_in hpre' hfresh hcov hul hu
  have h1 : (effIn dR pre addr u && survivesIn pre addr u && meetsIn p pre[u]?) = false := by
    cases hv : visibleUpdate dR pre addr p with
    | none => exact lastWhere_none hv u hul
    | some w => exact (lastWhere_some hv).2.2 u (hlt w hv) hul
  rw [hup, hsv, hm.inEvents (hpre' u hul)] at h1
  cases h1

/-- The value of a word A shows at `τ` is the value B's coherence allows there, read from the update the reading
    names: the latest update of the word that survives, or zero when none does. -/
theorem readsAt_vis {s : State} {evs pre : List Ev} {domB : Ctx → Nat} {τ : Nat} (hdur : s.durRegion = dR)
    (hvis : VisInv s pre) (hpre : ∀ k, k < τ → pre[k]? = evs[k]?) (hlen : pre.length = τ)
    (huw : ∀ (l v i : Nat), pre[i]? ≠ some (Ev.undWrite l v))
    (hb : ∀ i j, Hb (Execution.ofList evs domB dR (ua0 := ua)) i j → i < j)
    (hfresh : FreshGen (Execution.ofList evs domB dR (ua0 := ua))) (hcov : CovInv pre)
    (hhere : (evs[τ]?).isSome = true)
    (hok : ∀ (u : Nat) h e a d, evs[u]? = some (Ev.access h e a d) → e.part.Ok) (addr : Loc) :
    ReadsAt (Execution.ofList evs domB dR (ua0 := ua)) τ addr (visibleUpdate s.durRegion pre addr) (s.word addr) := by
  have hval := readValue_in (dR := dR) (ua := ua) (domB := domB) (dur := s.durRegion) (p := {}) hpre hlen huw addr
  rw [← hvis.word addr] at hval
  have hm : ∀ u, (Execution.ofList evs domB dR (ua0 := ua)).Meets u {} := fun u h e a d he =>
    (hok u h e a d he).meets_whole
  rw [hdur] at hval ⊢
  cases hv : visibleUpdate dR pre addr with
  | none =>
    rw [hv] at hval
    exact ⟨hval, fun u hu huτ =>
      shown_unsure hpre hlen hb hfresh hcov hhere hu (hm u) (fun w hw => nomatch hv.symm.trans hw) huτ⟩
  | some w =>
    rw [hv] at hval
    obtain ⟨hwl, hP, _⟩ := lastWhere_some hv
    rw [Bool.and_eq_true, Bool.and_eq_true] at hP
    have hpre' : ∀ i, i < pre.length → evs[i]? = pre[i]? := fun i hi => (hpre i (hlen ▸ hi)).symm
    have hkw : keepsIn dR pre w = false := by
      have h1 := hP.1.1
      unfold effIn at h1
      rw [Bool.and_eq_true, Bool.not_eq_true'] at h1
      exact h1.2
    refine ⟨updates_of_in hpre' hwl hP.1.1, hval, hlen ▸ hwl, fun h => ?_,
      survives_of_in hpre' hb hlen.symm hP.1.2 hkw, fun u hu hwu huτ =>
        shown_unsure hpre hlen hb hfresh hcov hhere hu (hm u)
          (fun w' hw' => Option.some.inj (hv.symm.trans hw') ▸ hb w u hwu) huτ⟩
    have := hb _ _ h
    omega

end Gabbro.Core.AB
