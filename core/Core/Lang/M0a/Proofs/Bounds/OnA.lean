module

public import Core.Lang.M0a.Proofs.Bounds.Expect
public import Core.Lang.M0a.Proofs.Goal.Secret
public import Core.Lang.M0a.Proofs.Live.OnA
public import Core.Trusted.Proofs.Runs.Flow.Leftover
public import Core.Lang.M0a.Proofs.Live.Crew.Counted
public import Core.Lang.M0a.Proofs.Bounds.Free
public import Core.Trusted.Proofs.Satisfied.Raise.Text
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Nat.Cast.Order.Ring

/-
  The entry of a program whose lines take no lock executes at most as many instructions on A as its lines cost, and ends
  by itself: the bounds its text declares over A.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

variable {code : Code} {decl : Decl} {hw : Hw} {u v u₀ : CSys} {N : Nat} {fresh : Bool}
  {A : Adversary} {c : Ctx}

/-- The step ends the context `c` by itself. -/
def EndOf (c : Ctx) (e : Option CEv) : Prop := ∃ sh v d cell w rd, e = some (.act c (some (.endCtx c sh)) v d cell w rd)

/-- What the hardware and the outside do leaves the contexts of the program in order. -/
theorem outside_ended {conf : Ctx → Bool} {fl cr : Bool} {s : State} {r : Step} {c : Ctx}
    (h : OutsideStep decl hw conf fl cr s r) (hq : hw.noSignals = true) (hd : decl.device c = false)
    (hc : r ≠ .crash ∧ r ≠ .crashWarm) : (r.apply s).ended c = s.ended c := by
  cases r with
  | crash => exact absurd rfl hc.1
  | crashWarm => exact absurd rfl hc.2
  | preempt a b sh =>
    have hb : c ≠ b := by
      rintro rfl
      rcases h.2.2.2 with h | h
      · rw [hq] at h
        cases h.2.1
      · rw [hd] at h
        cases h.1
    exact ite_eq_right hb
  | _ => first | rfl | exact h.elim

/-- A context ends only by its own last step, unless the hardware crashes. -/
theorem step_ended (H : Calm decl hw) (hf : ∀ a i, code.instr a = some i → TeamForm i)
    {e : Option CEv} (hs : CStep code decl hw u e v) (hc : e ≠ some (.env .crash) ∧ e ≠ some (.env .crashWarm)) :
    v.ref.ended c = u.ref.ended c ∨ EndOf c e := by
  have no {p : Prop} {b : Bool} (h1 : b = true) (h2 : b = false) : p := by rw [h1] at h2; cases h2
  cases hs with
  | act _ _ _ _ hi hx =>
    rcases exec_ended hx (hf _ _ hi) c with h | ⟨rfl, sh, rfl⟩
    · exact .inl h
    · exact .inr ⟨_, _, _, _, _, _, rfl⟩
  | env ho =>
    exact .inl (outside_ended ho H.signals (H.device c)
      ⟨fun h => hc.1 (by rw [h]), fun h => hc.2 (by rw [h])⟩)
  | restore h => exact no H.restore h
  | _ => exact .inl rfl

/-- Only its own steps move a context, unless the hardware crashes. -/
theorem step_still (H : Calm decl hw) {e : Option CEv} (hs : CStep code decl hw u e v)
    (hc : e ≠ some (.env .crash) ∧ e ≠ some (.env .crashWarm))
    (ha : ¬ ∃ r w d cell x rd, e = some (.act c r w d cell x rd)) : v.ctl c = u.ctl c := by
  have no {p : Prop} {b : Bool} (h1 : b = true) (h2 : b = false) : p := by rw [h1] at h2; cases h2
  cases hs with
  | @act _ i _ l =>
    exact upd_other _ _ fun h => ha (by rw [h]; exact ⟨_, _, _, _, _, _, rfl⟩)
  | @env r _ ho hk =>
    rw [hk.2 ⟨fun h => hc.1 (by rw [h]), fun h => hc.2 (by rw [h])⟩]
    cases r with
    | crash => exact absurd rfl hc.1
    | crashWarm => exact absurd rfl hc.2
    | resetDev => exact no H.reset ho.1
    | _ => rfl
  | glitch _ h | glitchPc _ h => exact h.elim (no · H.cpuFaults) (no H.stable)
  | undSet _ h => exact no H.undeclared h
  | restore h => exact no H.restore h
  | _ => rfl

/-- Induction along what an adversary reaches where nothing is drawn. -/
theorem reached_rec (H : Calm decl hw) (hA : A.ValidF fresh code decl hw u₀) {P : List Choice → Prop} (h0 : P [])
    (hs : ∀ h x, P h → CStepOrWait code decl hw (lastState u₀ h) x.1 x.2 → P (h ++ [x])) {h : List Choice}
    (hr : ReachedF fresh decl u₀ A h) : P h := by
  induction hr with
  | nil => exact h0
  | @step h d hd hr ih =>
    have hn : rndF fresh decl (A h).1 = none := undrawnA H.random fresh _
    have h1 := hA.undrawn hr hn
    cases hw₀ : rndF fresh decl (A h).1 with
    | some ws => rw [hn] at hw₀; cases hw₀
    | none => exact hs h _ ih h1

theorem lastState_snoc (h : List Choice) (x : Choice) : lastState u₀ (h ++ [x]) = x.2 := by
  simp only [lastState, List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.map_some,
    Option.getD_some]

theorem actsCount_snoc (h : List Choice) (x : Choice) :
    actsCount c (h ++ [x]) = actsCount c h + actsCount c [x] := by
  rw [actsCount, List.filter_append, List.length_append]
  rfl

/-- A context that has ended has done so by itself. -/
theorem ended_by (H : Calm decl hw) (hf : ∀ a i, code.instr a = some i → TeamForm i)
    (hA : A.ValidF fresh code decl hw u₀) (h0 : u₀.ref.ended c = false) {h : List Choice}
    (hr : ReachedF fresh decl u₀ A h) : (∀ x ∈ h, x.byHardware = false) →
      (lastState u₀ h).ref.ended c = true → ∃ x ∈ h, EndOf c x.1 := by
  refine reached_rec H hA (P := fun h => (∀ x ∈ h, x.byHardware = false) →
    (lastState u₀ h).ref.ended c = true → ∃ x ∈ h, EndOf c x.1) (fun _ he => ?_) (fun h x ih hs hq he => ?_) hr
  · rw [show lastState u₀ [] = u₀ from rfl, h0] at he
    cases he
  · have ih := ih fun y hy => hq y (List.mem_append_left _ hy)
    have hx := hq x (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    have up : (∃ y ∈ h, EndOf c y.1) → ∃ y ∈ h ++ [x], EndOf c y.1 :=
      fun ⟨y, hy, h⟩ => ⟨y, List.mem_append_left _ hy, h⟩
    obtain ⟨e, v⟩ := x
    rw [lastState_snoc] at he
    generalize lastState u₀ h = u at ih hs
    rcases hs with hs | ⟨_, hv⟩
    · have hc : e ≠ some (.env .crash) ∧ e ≠ some (.env .crashWarm) :=
        ⟨fun h => (by subst h; cases hx), fun h => (by subst h; cases hx)⟩
      exact (step_ended H hf hs hc).elim (fun h => up (ih (h.symm.trans he)))
        fun h => ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), h⟩
    · subst hv
      exact up (ih he)

/-- What an adversary reaches is a run with as many instructions of each context. -/
theorem reached_run (H : Calm decl hw) (hA : A.ValidF fresh code decl hw u₀) {h : List Choice}
    (hr : ReachedF fresh decl u₀ A h) : (∀ x ∈ h, x.byHardware = false) → ∃ es : List (Option CEv),
      ReachesBy (CStep code decl hw) u₀ es (lastState u₀ h) ∧ (∀ e ∈ es, ¬ Crash e) ∧
        actsCount c h = actsOfBy c es := by
  refine reached_rec H hA (P := fun h => (∀ x ∈ h, x.byHardware = false) → ∃ es : List (Option CEv),
    ReachesBy (CStep code decl hw) u₀ es (lastState u₀ h) ∧ (∀ e ∈ es, ¬ Crash e) ∧ actsCount c h = actsOfBy c es)
    (fun _ => ⟨[], .refl _, (fun _ h => nomatch h), rfl⟩) (fun h x ih hs hq => ?_) hr
  classical
  obtain ⟨es, h1, h2, h3⟩ := ih fun y hy => hq y (List.mem_append_left _ hy)
  have hx := hq x (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  obtain ⟨e, v⟩ := x
  rw [lastState_snoc, actsCount_snoc, h3]
  rcases hs with hs | ⟨he, hv⟩
  · refine ⟨es ++ [e], h1.append (.cons _ hs (.refl _)), fun e' he hc => ?_, ?_⟩
    · rcases List.mem_append.mp he with he | he
      · exact h2 _ he hc
      · obtain rfl := List.mem_singleton.mp he
        rcases hc with rfl | rfl <;> cases hx
    · rw [actsOfBy, actsOfBy, List.countP_append]
      congr 1
      rw [List.countP_singleton, actsCount]
      by_cases ha : ActOf e c
      · rw [if_pos (decide_eq_true ha)]
        obtain ⟨_, _, _, _, _, _, rfl⟩ := ha
        simp only [List.filter, decide_true, List.length_cons, List.length_nil]
      · rw [if_neg fun h => ha (decide_eq_true_iff.mp h), List.filter_cons_of_neg]
        · rfl
        · intro hd
          dsimp only at hd
          split at hd
          · obtain rfl := decide_eq_true_iff.mp hd
            exact ha ⟨_, _, _, _, _, _, rfl⟩
          · cases hd
  · dsimp only at he hv
    subst he hv
    exact ⟨es, h1, h2, Nat.add_zero _⟩

theorem beforeHw_own {h : List Choice} : ∀ x ∈ beforeHw h, x.byHardware = false := fun x hx => by
  have h1 : (!x.byHardware) = true := by
    have h2 := List.all_takeWhile (p := fun x : Choice => !x.byHardware) (l := h)
    exact List.all_eq_true.mp h2 x hx
  cases hb : x.byHardware with
  | false => rfl
  | true => rw [hb] at h1; cases h1

/-- No context of the program forces another one out. -/
theorem none_forced (H : Calm decl hw) (hf : ∀ a i, code.instr a = some i → TeamForm i)
    (hA : A.ValidF fresh code decl hw u₀) {h : List Choice} (hr : ReachedF fresh decl u₀ A h) :
    ¬ ∃ x ∈ h, ∃ c₀ v d cell w rd shp, x.1 = some (.act c₀ (some (.preempt c₀ c shp)) v d cell w rd) := by
  refine reached_rec H hA (P := fun h => ¬ ∃ x ∈ h, ∃ c₀ v d cell w rd shp,
    x.1 = some (.act c₀ (some (.preempt c₀ c shp)) v d cell w rd)) (fun ⟨_, h, _⟩ => nomatch h)
    (fun h x ih hs ⟨y, hy, c₀, v, d, cell, w, rd, shp, he⟩ => ?_) hr
  rcases List.mem_append.mp hy with hy | hy
  · exact ih ⟨y, hy, c₀, v, d, cell, w, rd, shp, he⟩
  · obtain rfl := List.mem_singleton.mp hy
    obtain ⟨e, w'⟩ := y
    dsimp only at he hs
    subst he
    rcases hs with hs | ⟨hs, _⟩
    · cases hs with
      | act _ _ _ _ hi hx =>
        have := hf _ _ hi
        cases hx
        exact this
    · cases hs

/-- The context goes on from every state of a run, as long as it has not ended. -/
def GoesOn (fresh : Bool) (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) (A : Adversary) (c : Ctx) : Prop :=
  ∀ h, ReachedF fresh decl u₀ A h → (lastState u₀ h).ref.ended c = false →
    ProgressEnabled code decl hw (lastState u₀ h) c

/-- Context `0` goes on where a rig is alive. -/
theorem Rig.main_goesOn {G : Rig} {ρ : Nat → Reg} {b : Reg} {regs : List Nat} (hG : G.Ok code decl hw ρ b regs)
    (H : Calm decl hw) {see : Ctx → List Nat} (h0 : G.Alive code decl hw see u₀) (hA : A.ValidF fresh code decl hw u₀) :
    GoesOn fresh code decl hw u₀ A 0 := by
  intro h hr he
  obtain ⟨_, ha⟩ : ∃ see, G.Alive code decl hw see (lastState u₀ h) :=
    reached_rec (P := fun h => ∃ see, G.Alive code decl hw see (lastState u₀ h)) H hA ⟨_, h0⟩ (fun h x ih hs => by
        obtain ⟨_, ih⟩ := ih
        rw [lastState_snoc]
        rcases hs with hs | ⟨_, hs⟩
        · exact ih.next hG hs
        · rw [hs]
          exact ⟨_, ih⟩) hr
  obtain ⟨es, w, sh, v, d, cell, x, rd, t, h3, h4, h5⟩ := ha.goesOn hG ha.tidy.main he
  refine ⟨es, w, .endCtx 0 sh, v, d, cell, x, rd, t, h3, fun e hm => ?_, h5, rfl, trivial⟩
  obtain ⟨_, _, _, _, _, _, _, rfl⟩ := h4 e hm
  exact ⟨fun h => (nomatch h), fun h => (nomatch h), fun _ _ h => (nomatch h), fun _ _ _ _ _ h => (nomatch h),
    fun _ _ _ _ _ _ h => (nomatch h)⟩

/-- Context `0` of a program goes on. -/
theorem Starts.goesOn {p : Prog} (hp : p.Ok) (hw' : Selected p.text hw) (hs : Starts p hw u₀)
    (hA : A.ValidF fresh (elaborateText p.text) (Decl.ofText p.text) hw u₀) :
    GoesOn fresh (elaborateText p.text) (Decl.ofText p.text) hw u₀ A 0 :=
  Rig.main_goesOn (hp.rig hw') (hp.calm hw') (hs.rig hp hw') hA

/-- **The steps of the entry of a program without a lock**: at most as many as its lines cost. -/
theorem Starts.counts {p : Prog} (hp : p.Ok) (hl : p.locks = []) {K : Nat} (hK : p.code.Costs fun _ => K)
    (hw' : Selected p.text hw) (hs : Starts p hw u₀)
    (hA : A.ValidF fresh (elaborateText p.text) (Decl.ofText p.text) hw u₀) {h : List Choice}
    (hr : ReachedF fresh (Decl.ofText p.text) u₀ A h) (hq : ∀ x ∈ h, x.byHardware = false) : actsCount 0 h ≤ K := by
  obtain ⟨es, h1, h2, h3⟩ := reached_run (c := 0) (hp.calm hw') hA hr hq
  rw [h3]
  have ha := hs.rig hp hw'
  obtain ⟨w, tr, hc, _⟩ := ha.seg
  have hg : ∀ tr, ¬ p.rig.AtGate tr 0 := fun _ h => h.1 p.giftsTo_zero
  have hK' : (p.rig.tree 0).Costs fun _ => K := show (p.codeOf 0).Costs _ from p.codeOf_zero.symm ▸ hK
  obtain ⟨n, h4, h5⟩ := (hp.rig hw').halts p.zero_context hK' (x := (u₀, tr)) ⟨_, hc⟩ ⟨ha.tidy.main, hg _⟩
  exact Nat.le_trans ((hp.rig hw').counts (hp.lockfree hl) hg h1 ⟨_, hc⟩ ha.tidy.main h5 h2) h4

/-- After more steps than it can take the context has ended by itself. -/
theorem ends_within (H : Calm decl hw) (hf : ∀ a i, code.instr a = some i → TeamForm i)
    (hb : ∀ h, ReachedF fresh decl u₀ A h → (∀ x ∈ h, x.byHardware = false) → actsCount c h ≤ N)
    (hA : A.ValidF fresh code decl hw u₀) (h0 : u₀.ref.ended c = false) (hg : GoesOn fresh code decl hw u₀ A c)
    {h : List Choice} (hr : ReachedF fresh decl u₀ A h) :
    ¬ StepsWithoutEnd code decl hw u₀ c (N + 1) (beforeHw h) := by
  have hr' : ReachedF fresh decl u₀ A (beforeHw h) := reached_takeWhile hr _
  rintro ⟨_, h4 | h4 | h4, h5⟩
  · exact Nat.not_succ_le_self _ (Nat.le_trans h4 (hb _ hr' beforeHw_own))
  · exact none_forced H hf hA hr' h4
  · cases he : (lastState u₀ (beforeHw h)).ref.ended c with
    | false => exact h4 (hg _ hr' he)
    | true =>
      obtain ⟨x, hx, _, _, _, _, _, _, h6⟩ := ended_by H hf hA h0 hr' beforeHw_own he
      exact h5 x hx _ _ _ _ _ _ h6

/-- **The bounds of a context that takes at most `N` steps**: it ends, and `N` steps are expected of it at most. -/
theorem bounds_within (H : Calm decl hw) (hf : ∀ a i, code.instr a = some i → TeamForm i)
    (hb : ∀ h, ReachedF fresh decl u₀ A h → (∀ x ∈ h, x.byHardware = false) → actsCount c h ≤ N)
    (hA : A.ValidF fresh code decl hw u₀) (h0 : u₀.ref.ended c = false) (hg : GoesOn fresh code decl hw u₀ A c) :
    (∀ k, probOfF fresh decl u₀ A (fun h => StepsWithoutEnd code decl hw u₀ c (N + 1) (beforeHw h)) k = 0) ∧
    ∀ k, expOfF fresh decl u₀ A (fun h => (actsCount c (beforeHw h) : ℚ)) k [] ≤ N := by
  constructor
  · intro k
    obtain ⟨h, h1, h2⟩ := expects_reached (fun _ _ => undrawnA H.random fresh _) (A := A)
      (fill := fun h ch d => withDrawF fresh decl (lastState u₀ h) ch d) _ k .nil
    exact h2.trans (ite_eq_right (ends_within H hf hb hA h0 hg h1))
  · intro k
    obtain ⟨h, h1, h2⟩ := expects_reached (fun _ _ => undrawnA H.random fresh _) (A := A)
      (fill := fun h ch d => withDrawF fresh decl (lastState u₀ h) ch d)
      (fun h => (actsCount c (beforeHw h) : ℚ)) k .nil
    exact le_trans (le_of_eq h2) (Nat.cast_le.mpr (hb _ (reached_takeWhile h1 _) beforeHw_own))

end Gabbro.Core.Lang.M0a
