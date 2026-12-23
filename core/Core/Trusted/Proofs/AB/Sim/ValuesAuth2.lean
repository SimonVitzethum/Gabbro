module

public import Core.Trusted.Proofs.AB.Sim.Silent
public import Core.Trusted.Proofs.AB.Runtime.Seen
public import Core.Trusted.Proofs.AB.Inv.ValuesAuthBase

/- The value facts at a point of an A run (`readsAt_of`, `newestReceived_some_of`), split out of
   `AB.Sim.ValuesAuth` so that file stays below the size guard; the facts before them stand there. -/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}


/-- The value of a word A shows at `τ` is the value B's coherence allows there, read from the update the reading
    names: the latest update of the word that survives, or zero when none does. -/
theorem readsAt_of {s : State} {c : Ctx} {evs pre : List Ev} {domB : Ctx → Nat} {τ : Nat}
    (E : EmitCtx s c evs pre domB dR ua τ) (addr : Loc) :
    ReadsAt (Execution.ofList evs domB dR (ua0 := ua)) τ addr (visibleUpdate s.durRegion pre addr) (s.word addr) := by
  have hpre' : ∀ i, i < pre.length → evs[i]? = pre[i]? := fun i hi => (E.hpre i (E.hlen ▸ hi)).symm
  have hjR : (evs[pre.length]?).isSome = true := by rw [E.hlen]; exact E.here
  cases hv : visibleUpdate s.durRegion pre addr with
  | none =>
    have hword := E.vis.word addr
    rw [hv] at hword
    have hs0 : (Execution.ofList evs domB dR (ua0 := ua)).seedVal addr = 0 := by
      cases dR with
      | none => rfl
      | some bn =>
        obtain ⟨b, n⟩ := bn
        show (if b ≤ addr ∧ addr < b + n then (0 : Nat) else 0) = 0
        split <;> rfl
    refine ⟨?_, fun u hu huτ hsure => ?_⟩
    · show s.word addr = (Execution.ofList evs domB dR (ua0 := ua)).seedVal addr
      rw [hs0]
      exact hword
    rw [E.durEq, visibleUpdate_eq] at hv
    have hnone := lastWhere_none hv
    have hul : u < pre.length := by rw [E.hlen]; exact E.hb u τ huτ
    rw [← E.hlen] at hsure
    have hsv := survivesIn_of_surely hpre' E.hb E.fresh E.cov hul hjR hsure
    have hup := updates_to_in hpre' E.fresh E.cov hul hu
    have := hnone u hul
    rw [hup, hsv] at this
    cases this
  | some w =>
    obtain ⟨hwτ, hcase⟩ := shownUpdate_vis (domB := domB) (dR := dR) E.vis E.hpre E.hlen E.noUnd hv
    have hv' := hv
    rw [E.durEq, visibleUpdate_eq] at hv'
    obtain ⟨hwl, hP, hmax⟩ := lastWhere_some hv'
    rw [Bool.and_eq_true] at hP
    have hkw : keepsIn dR pre w = false := by
      have h1 := hP.1
      unfold effIn at h1
      rw [Bool.and_eq_true, Bool.not_eq_true'] at h1
      exact h1.2
    have hval : (Execution.ofList evs domB dR (ua0 := ua)).UpdateValue w addr (s.word addr) := by
      rcases hcase with ⟨h, e, a, d, he, _, _, hval⟩ | ⟨hz, h0⟩ |
        ⟨l', wp, hh, ee, he1, hl'eq, he2, hw2, hl2, hval, hlt, hlast, hnodrain, hnocrash, hnoreset, hnodrainTo⟩ |
      ⟨hh, ee, vv, ww, he1, hloc1, he2, hw2t, hl2, hval, hlt, hpend⟩ |
        ⟨c, base, size, gen, owner, label, kind, purpose, dur, ly, shp, content, hev, hb1, hb2, hval⟩ |
        ⟨l, hres, h0⟩ | hf
      · exact Or.inl ⟨h, e, a, d, he, hval⟩
      · exact Or.inr (Or.inl ⟨hz, h0⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l', wp, hh, ee, he1, hval, he2, hw2, hl2.trans hl'eq.symm,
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
            have haliveEv : identAlive (fun j_1 => evs[j_1]?) addr hh ee wp w = true := by
              have key : ∀ u, wp < u → u ≤ w →
                  identAlive (fun j_1 => evs[j_1]?) addr hh ee wp u = true := by
                intro u
                induction u with
                | zero => intro hu _; exact absurd hu (Nat.not_lt_zero wp)
                | succ u ih =>
                  intro hu hu2
                  by_cases huw : u = wp
                  · subst huw
                    exact identAlive_posting he2
                  · have hwu : wp < u := by omega
                    have ih' := ih hwu (by omega)
                    have hult : u < w := by omega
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
                            decide_eq_false (show ¬u = wp by omega), Bool.or_false]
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
              exact key w hlt (Nat.le_refl w)
            unfold identAlive at haliveEv ⊢
            rw [hl'eq, identState_congr (f := (Execution.ofList evs domB dR (ua0 := ua)).event)
              (g := fun j_1 => evs[j_1]?) (fun j hj => rfl)]
            exact haliveEv⟩⟩)))))
      · have haliveEv : identAlive (fun j_1 => evs[j_1]?) ee.loc hh ee ww w = true := by
          have key : ∀ u, ww < u → u ≤ w →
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
                have hult : u < w := by omega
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
          exact key w hlt (Nat.le_refl w)
        have haliveEv' : identAlive (Execution.ofList evs domB dR (ua0 := ua)).event ee.loc hh ee ww w = true := by
          unfold identAlive at haliveEv ⊢
          rw [identState_congr (f := (Execution.ofList evs domB dR (ua0 := ua)).event)
            (g := fun j_1 => evs[j_1]?) (fun j hj => rfl)]
          exact haliveEv
        have hfun : ∀ k, ww < k → k < w →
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
    refine ⟨updates_of_in hpre' hwl hP.1, hval, (by rw [← E.hlen]; exact hwl), fun hb => ?_,
      survives_of_in hpre' E.hb E.hlen.symm hP.2 hkw, fun u hu hwu huτ hsure => ?_⟩
    · have := E.hb _ _ hb
      omega
    · have hwu' := E.hb w u hwu
      have hul : u < pre.length := by rw [E.hlen]; exact E.hb u τ huτ
      rw [← E.hlen] at hsure
      have hsv := survivesIn_of_surely hpre' E.hb E.fresh E.cov hul hjR hsure
      have hup := updates_to_in hpre' E.fresh E.cov hul hu
      have := hmax u hwu' hul
      rw [hup, hsv] at this
      cases this

/-- An effect keeping TOCTOU freedom cites a real newest answer when it names a question: a missing
    answer would be cited as the phantom (payload `2 ^ 64`), which is not the newest received answer. -/
theorem newestReceived_some_of {s : State} {c : Ctx} {l : Ctl} {q : Reg} {a : Msg}
    (h : authMsg s c l (some q) = some a) (ht : NewestAnswer s c a) :
    ∃ m, newestReceived s c (l.reg q) = some m := by
  cases hn : newestReceived s c (l.reg q) with
  | some m => exact ⟨m, rfl⟩
  | none =>
    exfalso
    have h2 : authMsg s c l (some q) = some ⟨l.reg q, 0, 2 ^ 64⟩ := by
      simp only [authMsg, hn, Option.getD]
    rw [h2] at h
    obtain rfl : a = ⟨l.reg q, 0, 2 ^ 64⟩ := Option.some.inj h.symm
    unfold NewestAnswer at ht
    rw [show ((s.received.filter fun p => decide (p.1 = c ∧ p.2.qid = (⟨l.reg q, 0, 2 ^ 64⟩ : Msg).qid)).getLast?).map Prod.snd =
        ((s.received.filter fun p => decide (p.1 = c ∧ p.2.qid = l.reg q)).getLast?).map Prod.snd from rfl,
      show ((s.received.filter fun p => decide (p.1 = c ∧ p.2.qid = l.reg q)).getLast?).map Prod.snd = none from hn] at ht
    cases ht

end Gabbro.Core.AB
