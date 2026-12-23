module

public import Core.Trusted.Proofs.AB.Sim.Silent
public import Core.Trusted.Proofs.AB.Runtime.Seen
public import Core.Trusted.Proofs.AB.Inv.ValuesAuthBase

/-
  The facts at a point of an A run that the simulation of an event-producing step uses (`EmitCtx`), and the
  two value facts B demands: the value A reads is the value of the update the reading names, or zero
  (`ReadValue`), and a word A reads
  besides an access shows the update the reading names, the latest surviving one, or zero, as B's coherence
  demands (`ReadsAt`).
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}


/-- The value A holds in a word is the value of the update the events `pre` name, or zero when they name none. -/
theorem readValue_vis {s : State} {evs pre : List Ev} {domB : Ctx → Nat} {τ : Nat} (hvis : VisInv s pre)
    (hpre : ∀ k, k < τ → pre[k]? = evs[k]?) (hlen : pre.length = τ)
    (huw : ∀ (l v i : Nat), pre[i]? ≠ some (Ev.undWrite l v)) (addr : Loc) :
    ReadValue (Execution.ofList evs domB dR (ua0 := ua)) addr (visibleUpdate s.durRegion pre addr) (s.word addr) := by
  cases hv : visibleUpdate s.durRegion pre addr with
  | none =>
    have hword := hvis.word addr
    rw [hv] at hword
    have hs0 : (Execution.ofList evs domB dR (ua0 := ua)).seedVal addr = 0 := by
      cases dR with
      | none => rfl
      | some bn =>
        obtain ⟨b, n⟩ := bn
        show (if b ≤ addr ∧ addr < b + n then (0 : Nat) else 0) = 0
        split <;> rfl
    show s.word addr = (Execution.ofList evs domB dR (ua0 := ua)).seedVal addr
    rw [hs0]
    exact hword
  | some i =>
    have hshown := shownUpdate_vis (ua := ua) (domB := domB) (dR := dR) hvis hpre hlen huw hv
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

/-- The update a word shows is an update among the events read so far, and A's word holds its value. -/
theorem shown_update {s : State} {c : Ctx} {evs pre : List Ev} {domB : Ctx → Nat} {τ : Nat}
    (E : EmitCtx s c evs pre domB dR ua τ) {addr : Loc} {i : Nat} (hv : visibleUpdate s.durRegion pre addr = some i) :
    i < τ ∧ ((∃ h e a d, evs[i]? = some (.access h e a d) ∧ e.kind.writes = true ∧ e.loc = addr ∧
        e.value = s.word addr) ∨
      (((∃ c base size gen owner label kind purpose dur ly shp,
          evs[i]? = some (.alloc c base size gen owner label kind purpose dur ly shp)) ∨
        (∃ c h, evs[i]? = some (.erase c h))) ∧ s.word addr = 0) ∨
      (∃ l' w h e, evs[i]? = some (.drainDev l') ∧ l' = addr ∧ evs[w]? = some (.devWrite h e) ∧
        e.kind.writes = true ∧ e.loc = addr ∧ e.value = s.word addr ∧ w < i ∧
        (∀ w' h' e', w < w' → w' < i → evs[w']? = some (.devWrite h' e') →
          e'.kind.writes = true → e'.loc ≠ addr ∨
            ∃ k, w' < k ∧ k < i ∧ (evs[k]? = some (.drainDev addr) ∨ evs[k]? = some .crash ∨
              (∃ d, evs[k]? = some (.resetDev d)) ∨
              (∃ v, evs[k]? = some (.drainDevTo h' e' v) ∧ identAlive (fun j => evs[j]?) addr h' e' w' (k + 1) = false)))) ∨
      (∃ h e v w, evs[i]? = some (.drainDevTo h e v) ∧ e.loc = addr ∧ evs[w]? = some (.devWrite h e) ∧
        e.kind.writes = true ∧ e.loc = addr ∧ v = s.word addr ∧ w < i) ∨
      (∃ c base size gen owner label kind purpose dur ly shp content,
          evs[i]? = some (.allocFresh c base size gen owner label kind purpose dur ly shp content) ∧
            base ≤ addr ∧ addr < base + size ∧ content addr = s.word addr) ∨
      (∃ l, (Execution.ofList evs domB dR (ua0 := ua)).ResetsAt i l ∧ s.word addr = 0) ∨
      evs[i]? = some (.fault addr (s.word addr))) := by
  obtain ⟨hlt, hdisj⟩ := shownUpdate_vis (domB := domB) (dR := dR) E.vis E.hpre E.hlen E.noUnd hv
  refine ⟨hlt, ?_⟩
  rcases hdisj with h | h | ⟨l', w, hh, ee, he1, hl'eq, he2, hw2, hl2, hval, hlt2, hlast, -, -, -, -⟩ |
    ⟨hh, ee, vv, ww, he1, hloc1, he2, hw2t, hl2, hval, hlt, -⟩ |
    ⟨c, base, size, gen, owner, label, kind, purpose, dur, ly, shp, content, hev, hb1, hb2, hval⟩ |
    ⟨l, hres, h0⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨l', w, hh, ee, he1, hl'eq, he2, hw2, hl2, hval, hlt2, hlast⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hh, ee, vv, ww, he1, hloc1, he2, hw2t, hl2, hval, hlt⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, base, size, gen, owner, label, kind, purpose, dur, ly, shp,
      content, hev, hb1, hb2, hval⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, hres, h0⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

/-- The value A reads is the value of the update the reading names, or zero when it names none. -/
theorem readValue_of {s : State} {c : Ctx} {evs pre : List Ev} {domB : Ctx → Nat} {τ : Nat}
    (E : EmitCtx s c evs pre domB dR ua τ) (addr : Loc) :
    ReadValue (Execution.ofList evs domB dR (ua0 := ua)) addr (visibleUpdate s.durRegion pre addr) (s.word addr) :=
  readValue_vis E.vis E.hpre E.hlen E.noUnd addr

end Gabbro.Core.AB
