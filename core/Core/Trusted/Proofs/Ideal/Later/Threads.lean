module

public import Core.Trusted.Proofs.Ideal.Later.Steps
public import Core.Trusted.Proofs.Ideal.Settles
public import Core.Trusted.Proofs.AB.Run.Read.BypassReadA

/-
  A context of an execution of B follows the code in every execution that goes on after it with ticks and touches, and
  there it can pay what it owes: with its tick and its touch at any later indices.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

namespace Later

variable {x y : Execution} (L : Later x y)
include L

theorem transient {code : Code} {hw : Hw} {c : Ctx} {i : Nat} (hi : i < x.size) {dn : List (Ctx × Nat)}
    {fw : List (Nat × Nat)} {n w w' ds : Nat} {t : TCtl} {sc : List TChoice}
    (h : TransientB x code hw c i dn fw n t w w' ds sc) : TransientB y code hw c i dn fw n t w w' ds sc := by
  have hi' := Nat.le_of_lt hi
  induction h with
  | done => exact .done
  | silent lab h1 h2 h3 h4 _ ih =>
      simp only [← L.view, ← L.touchOf] at ih ⊢
      exact .silent lab h1 h2 h3 (L.silent (L.at_ i hi) h4) ih
  | emit lab h1 h2 h3 h4 h5 h6 h7 h8 _ ih =>
      simp only [← L.view, ← L.touchOf] at h6 ih ⊢
      exact .emit lab h1 h2 h3 h4 h5 (L.emits hi h6) h7 (by rw [L.durRegion, L.upTo hi']; exact h8) ih
  | clock lab h1 h2 h3 h4 _ ih =>
      simp only [← L.view, ← L.touchOf] at ih ⊢
      refine .clock lab h1 h2 h3 ?_ ih
      obtain ⟨dm, h5, h6, h7⟩ := h4
      refine ⟨dm, (L.domainAt (L.at_ i hi)).mpr h5, by rw [L.timelineBefore hi']; exact h6, fun h => ?_⟩
      obtain ⟨f, h8, h9⟩ := h7 h
      refine ⟨f, fun k e p hk he hp => ?_, by rw [L.elapsedWith hi' dm fun _ _ => rfl]; exact h9⟩
      have hk' := Nat.lt_trans hk hi
      exact (L.domainAt (L.at_ k hk')).mpr (h8 k e p hk (by rw [← L.event k hk']; exact he) hp)
  | stale idx h1 h2 h3 h4 _ ih =>
      simp only [← L.view, ← L.touchOf] at ih ⊢
      refine .stale idx h1 h2 (by rw [L.bypassAt hi']; exact h3) ?_ ih
      have h5 := Nat.le_trans (Nat.le_of_lt (AB.bypassAt_lt x i _ (List.mem_of_getElem? h3))) hi'
      rw [L.durRegion, L.upTo h5, L.readValue]
      exact h4
  | redirect pc' h1 _ ih => exact .redirect pc' h1 ih
  | forward idx h1 h2 h3 _ ih =>
      simp only [← L.view, ← L.touchOf] at ih ⊢
      exact .forward idx h1 h2 h3 ih
  | pass h1 h2 _ ih =>
      simp only [← L.view, ← L.touchOf] at ih ⊢
      exact .pass h1 h2 ih
  | alloc base h1 _ ih =>
      simp only [← L.view, ← L.touchOf] at ih ⊢
      exact .alloc base h1 ih
  | allocS base h1 _ ih =>
      simp only [← L.view, ← L.touchOf] at ih ⊢
      exact .allocS base h1 ih
  | squash h1 => exact .squash fun h => h1 ((L.fits hi).mp h)
  | current a h1 h2 h3 _ ih =>
      simp only [← L.view, ← L.touchOf] at ih ⊢
      exact .current a h1 h2 (by rw [L.durRegion, L.upTo hi', L.readValue]; exact h3) ih
  | allocP base h1 _ ih =>
      simp only [← L.view, ← L.touchOf] at ih ⊢
      exact .allocP base h1 ih
  | @regSample _ _ _ _ _ _ _ _ _ _ _ _ _ v lb _ c' rr h1 h2 h3 _ ih =>
      simp only [← L.view, ← L.touchOf] at ih ⊢
      refine .regSample c' rr h1 h2 ?_ ih
      obtain ⟨t0, t', evs, h4, h5, h0, h6, h7, h8⟩ := h3
      obtain ⟨t0, t', evs, h4, h5, h0, h6, h8⟩ :=
        L.sampled hi (P := fun t' => v = t'.reg rr ∧ lb = t'.lab rr) ⟨t0, t', evs, h4, h5, h0, ⟨h6, h7⟩, h8⟩
      exact ⟨t0, t', evs, h4, h5, h0, h6.1, h6.2, h8⟩
  | @divStale _ _ _ t _ _ _ o r a b v lb _ c' rr h1 h2 h3 h4 _ ih =>
      simp only [← L.view, ← L.touchOf] at ih ⊢
      refine .divStale c' rr h1 h2 h3 ?_ ih
      rcases h4 with ⟨k, t0, t', evs, h4, h5, h6, h0, h7, h8, h9⟩ | h4
      · obtain ⟨t0, t', evs, h5, h6, h0, h7, h9⟩ :=
          L.sampled hi (P := fun t' => v = t'.reg rr ∧ lb = joinLabel (t'.lab rr) (joinLabel (joinLabel (t.lab a)
            (t.lab b)) t.ctlLab)) ⟨t0, t', evs, h5, h6, h0, ⟨h7, h8⟩, h9⟩
        exact Or.inl ⟨k, t0, t', evs, h4, h5, h6, h0, h7.1, h7.2, h9⟩
      · exact Or.inr h4

theorem ended {hw : Hw} {c : Ctx} {dm n : Nat} {t : TCtl} {evs : List (Nat × Ev)} (h : Ended x hw c dm n t evs)
    (hi : n ≤ x.size) (hn : ∀ p ∈ evs, p.1 < x.size) : Ended y hw c dm n t evs := by
  refine ⟨fun p hp => ?_, h.2⟩
  rw [L.uarchAt hi, L.uarchAt (Nat.le_of_lt (hn p hp)), L.view, L.touchOf]
  exact h.1 p hp

end Later

/-- In every execution that goes on after `x` with ticks and touches the context follows the code as in `x`; and there
    it has ended, or it can pay what it owes at any indices and go on. -/
def Pays (x : Execution) (code : Code) (hw : Hw) (c : Ctx) (t : TCtl) (evs : List (Nat × Ev)) : Prop :=
  (∀ {y : Execution}, Later x y → Thread y code hw c t evs) ∧ (StoppedIn c evs ∨ ∃ o t', t'.owed = none ∧
    ∀ {y : Execution}, Later x y → ∀ i j rest, Thread y code hw c t' rest →
      Thread y code hw c t (evs ++ (dues y hw c i j o ++ rest)))

variable {x : Execution} {code : Code} {hw : Hw} {c : Ctx}

theorem Pays.before {t t1 : TCtl} {evs : List (Nat × Ev)} (pre : List (Nat × Ev))
    (h : ∀ {y : Execution}, Later x y → ∀ rest, Thread y code hw c t1 rest → Thread y code hw c t (pre ++ rest))
    (h1 : Pays x code hw c t1 evs) : Pays x code hw c t (pre ++ evs) := by
  refine ⟨fun L => h L _ (h1.1 L), ?_⟩
  rcases h1.2 with h2 | ⟨o, t', ho, h2⟩
  · exact Or.inl (h2.append pre)
  · exact Or.inr ⟨o, t', ho, fun L i j rest h3 => by rw [List.append_assoc]; exact h L _ (h2 L i j rest h3)⟩

theorem Ended.quiet {dm n : Nat} {t : TCtl} {evs : List (Nat × Ev)} (h : Ended x hw c dm n t evs) :
    ∀ p ∈ evs, p.2 ≠ .crash ∧ p.2 ≠ .crashWarm ∧ ∀ d, p.2 ≠ .resetDev d := by
  intro p hp
  rcases h.1 p hp with ⟨m, h1⟩ | h1 | h1 <;> rw [h1] <;>
    exact ⟨fun h2 => (by cases h2), fun h2 => (by cases h2), fun d h2 => (by cases h2)⟩

theorem Thread.pays {t : TCtl} {evs : List (Nat × Ev)} (h : Thread x code hw c t evs)
    (hn : ∀ p ∈ evs, p.1 < x.size) : Pays x code hw c t evs := by
  have dom : ∀ {y : Execution}, Later x y → ∀ {i d}, i < x.size → x.DomainAt c i d → y.DomainAt c i d :=
    fun L _ _ hi h => (L.domainAt (L.at_ _ hi)).mpr h
  have cut : ∀ {i k : Nat} {e e' : Ev} {a b : List (Nat × Ev)}, (∀ p ∈ (i, e) :: (a ++ (k, e') :: b), p.1 < x.size) →
      i < x.size ∧ (∀ p ∈ a, p.1 < x.size) ∧ ∀ p ∈ b, p.1 < x.size := fun h =>
    ⟨h _ List.mem_cons_self, fun p hp => h p (List.mem_cons_of_mem _ (List.mem_append_left _ hp)),
      fun p hp => h p (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hp)))⟩
  have join : ∀ (e e' : Nat × Ev) (a b : List (Nat × Ev)), e :: (a ++ e' :: b) = (e :: (a ++ [e'])) ++ b := by
    intro e e' a b
    rw [List.cons_append, List.append_assoc]
    rfl
  induction h with
  | done t => exact ⟨fun _ => .done t, Or.inr ⟨t.owed, { t with owed := none }, rfl, fun _ i j rest h =>
      Thread.pay i j h⟩⟩
  | silent dm w h1 h2 h3 h4 h5 hl h6 ih =>
      rename_i t0 t1 ins evs0
      cases evs0 with
      | nil => exact ⟨fun _ => .done _, Or.inr ⟨none, t0, h1, fun _ i j rest h => h⟩⟩
      | cons e es =>
          have he : e.1 < x.size := hn _ List.mem_cons_self
          have step : ∀ {y : Execution}, Later x y → ∀ rest, Thread y code hw c
              { t1 with owed := some ⟨ins, t0.view x e.1 ins, t0.touchOf x e.1 t1 ins, hw.timingCell dm, w, false⟩ }
                (e :: rest) →
              Thread y code hw c t0 (e :: rest) := fun L rest h => by
            rw [← L.view, ← L.touchOf] at h
            exact .silent dm w h1 h2 (L.silent (L.at_ _ he) h3) (dom L he h4)
              ((L.uarchAt (Nat.le_of_lt he) _).trans h5) (L.lateAt _) h
          obtain ⟨ih1, ih2⟩ := ih hn
          refine ⟨fun L => step L es (ih1 L), ?_⟩
          rcases ih2 with ih | ⟨o, t', ho, ih⟩
          · exact Or.inl ih
          · exact Or.inr ⟨o, t', ho, fun L i j rest h => step L _ (ih L i j rest h)⟩
  | emit dm w h1 h2 h3 h4 h5 _ ih =>
      have hi := hn _ List.mem_cons_self
      exact (ih fun p hp => hn p (List.mem_cons_of_mem _ hp)).before [_] fun L _ h => by
        simp only [← L.view, ← L.touchOf] at h3 h
        exact .emit dm w h1 h2 (L.emits hi h3) (dom L hi h4) ((L.uarchAt (Nat.le_of_lt hi) _).trans h5) h
  | tick h1 h2 _ ih =>
      exact (ih fun p hp => hn p (List.mem_cons_of_mem _ hp)).before [_] fun _ _ h => .tick h1 h2 h
  | touch h1 h2 _ ih =>
      have hi := hn _ List.mem_cons_self
      exact (ih fun p hp => hn p (List.mem_cons_of_mem _ hp)).before [_] fun L _ h => by
        rw [← L.uarchAt (Nat.le_of_lt hi)]; exact .touch h1 h2 h
  | spec dm h1 h2 h3 h4 h5 _ ih =>
      have hi := hn _ List.mem_cons_self
      exact (ih fun p hp => hn p (List.mem_cons_of_mem _ hp)).before [_] fun L _ h => .spec dm h1 (dom L hi h2) h3 h4
        (by rw [L.uarchAt (Nat.le_of_lt hi)]
            exact h5.imp (L.transient hi) fun h => ⟨h.1, L.transient hi h.2⟩) h
  | stop dm h1 h2 h3 h4 =>
      have hi := hn _ List.mem_cons_self
      exact ⟨fun L => .stop dm h1 h2 (dom L hi h3) (L.ended h4 (Nat.le_of_lt hi) fun p hp => hn p (List.mem_cons_of_mem _ hp)),
        Or.inl ⟨[], _, _, _, rfl, h4.quiet⟩⟩
  | stopCrash dm h1 h2 h3 h4 h5 _ ih =>
      obtain ⟨hi, ha, hb⟩ := cut hn
      rw [join]
      exact (ih hb).before _ fun L _ h => by
        rw [← join]; exact .stopCrash dm h1 h2 (dom L hi h3) (L.ended h4 (Nat.le_of_lt hi) ha) (L.restartsAt h5) h
  | answer _ ih => exact (ih fun p hp => hn p (List.mem_cons_of_mem _ hp)).before [_] fun _ _ h => .answer h
  | crash h1 _ ih => exact (ih fun p hp => hn p (List.mem_cons_of_mem _ hp)).before [_] fun L _ h => .crash (L.restartsAt h1) h
  | glitch h1 h2 _ ih =>
      exact (ih fun p hp => hn p (List.mem_cons_of_mem _ hp)).before [_] fun _ _ h => .glitch h1 h2 h
  | undSet h1 h2 _ ih =>
      exact (ih fun p hp => hn p (List.mem_cons_of_mem _ hp)).before [_] fun _ _ h => .undSet h1 h2 h
  | stopResetDev dm h1 h2 h3 h4 _ ih =>
      obtain ⟨hi, ha, hb⟩ := cut hn
      rw [join]
      exact (ih hb).before _ fun L _ h => by
        rw [← join]; exact .stopResetDev dm h1 h2 (dom L hi h3) (L.ended h4 (Nat.le_of_lt hi) ha) h
  | resetDev _ ih => exact (ih fun p hp => hn p (List.mem_cons_of_mem _ hp)).before [_] fun _ _ h => .resetDev h
  | crashWarm h1 _ ih =>
      exact (ih fun p hp => hn p (List.mem_cons_of_mem _ hp)).before [_] fun L _ h => .crashWarm (L.restartsAt h1) h
  | stopCrashWarm dm h1 h2 h3 h4 h5 _ ih =>
      obtain ⟨hi, ha, hb⟩ := cut hn
      rw [join]
      exact (ih hb).before _ fun L _ h => by
        rw [← join]; exact .stopCrashWarm dm h1 h2 (dom L hi h3) (L.ended h4 (Nat.le_of_lt hi) ha)
          (L.restartsAt h5) h
  | glitchPc h1 h2 h3 _ ih =>
      exact (ih fun p hp => hn p (List.mem_cons_of_mem _ hp)).before [_] fun _ _ h => .glitchPc h1 h2 h3 h

end Gabbro.Core.Axiomatic
