module
public import Core.Trusted.Proofs.K3.M1.F1.FamA.SecureA
public import Core.Trusted.Proofs.K3.M1.F1.FamA.EffectsA
@[expose] public section
namespace Gabbro.Core.Goal.M1.FamA
open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
/-!
  Probabilistic noninterference over machine A for the F1 family (assignment K3-W1a):
  two valid adversaries that pick alike at level `ℓ` on a common history pick
  alike up to secret receipt payloads, their successor states are paired, and nothing
  draws, so the expectations over the low observations agree at every depth.
-/
/-- No choice draws at F1: no question is random. -/
theorem f1_randomDraw_none {decl : Decl} (hrandom : ∀ q, decl.random q = [])
    (ch : Choice) : randomDraw decl ch.1 = none := by
  obtain ⟨eopt, st⟩ := ch
  cases eopt with
  | none => rfl
  | some e =>
      cases e with
      | act c r v d cell w => rfl
      | env r =>
          cases r <;> first
            | rfl
            | simp only [randomDraw, hrandom, ↓reduceIte]
      | spec c pc n cell w sc ds => rfl
      | noise cell w => rfl
      | glitch c pc r v cap => rfl
/-- The step taken when a draw is filled is the adversary's pick, since nothing draws. -/
theorem f1_withDraw {decl : Decl} (hrandom : ∀ q, decl.random q = [])
    (u : CSys) (ch : Choice) (d : Nat) :
    withDraw decl u ch d = ch := by
  simp only [withDraw, f1_randomDraw_none hrandom ch, Option.map_none]
theorem f1_reached_inv {M : CodeModel} {p : String} {K Ls Ch : Nat}
    (hF : F1Facts (M.code p) (M.decl p) K Ls Ch)
    (hdom : ∀ c, domainsOfText p c = 0) (hdur : durableOfText p = none)
    (hrandom : ∀ q, (M.decl p).random q = [])
    {h : Hw} (hc : h.cpuFaults = false) {A : Adversary}
    (hvalid : A.Valid (M.code p) (M.decl p) h (M.init p)) :
    ∀ {hist : List Choice}, Reached (M.decl p) (M.init p) A hist →
      F1Inv (M.decl p) K (lastState (M.init p) hist) := by
  intro hist hreach
  induction hreach with
  | nil => exact f1Inv_init hF.entry hdom hdur
  | step d hd hreach ih =>
    rename_i hist0
    have hd0 : Drawable ((randomDraw (M.decl p) (A hist0).1).map fun r => r.2.2) d := by
      rw [f1_randomDraw_none hrandom]
      intro ws hws
      cases hws
    have hstep := hvalid hist0 d hreach hd0
    rw [f1_withDraw hrandom] at hstep
    have hlast : lastState (M.init p) (hist0 ++ [A hist0]) = (A hist0).2 := by
      simp only [lastState, List.getLast?_append, List.getLast?_singleton, Option.some_or,
        Option.map_some, Option.getD_some]
    simp only [f1_randomDraw_none hrandom, Option.map_none]
    rw [hlast]
    rcases hstep with hstep | ⟨-, hstate⟩
    · exact (cstep_f1_class hF.cases hF.entry hF.outside hc ih hstep).1
    · rw [hstate]
      exact ih
/-- Every step of F1 shows in its pick at every level. -/
theorem f1_pickOf_ne_none {code : Code} {decl : Decl} {K Ls Ch : Nat}
    (hF : F1Facts code decl K Ls Ch) {h : Hw} (hc : h.cpuFaults = false)
    {u : CSys} (hu : F1Inv decl K u) {e : Option CEv} {v : CSys}
    (hs : CStep code decl h u e v) (ℓ : Nat) :
    pickOf ℓ (e, v) ≠ none := by
  obtain ⟨-, hev, -⟩ := cstep_f1_class hF.cases hF.entry hF.outside hc hu hs
  rcases hev with (⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨m, rfl, -, -⟩ | rfl |
    ⟨l, rfl⟩ | ⟨l, v, rfl, -, -⟩ | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩) <;>
    intro hcontra <;>
    simp only [pickOf] at hcontra <;>
    (try split at hcontra) <;>
    cases hcontra
/-- A transient run of F1 is determined by its script, from either of two states: the only
    instructions it can meet are the send and the jump. -/
theorem f1_transient_det {code : Code} {decl : Decl} {K Ls Ch : Nat}
    (hF : F1Facts code decl K Ls Ch) {h : Hw} {s s' : State} {c : Ctx}
    {tl done : List (Ctx × Nat)} {fw : List (Loc × Nat)} :
    ∀ {n : Nat} {l : Ctl} {w w' ds : Nat} {sc : List TChoice},
      Transient code h s c tl done fw n l w w' ds sc →
      ∀ {n2 w2' ds2 : Nat},
        Transient code h s' c tl done fw n2 l w w2' ds2 sc →
        n = n2 ∧ w' = w2' ∧ ds = ds2 := by
  intro n l w w' ds sc h1
  induction h1 with
  | stop =>
      intro n2 w2' ds2 h2
      cases h2
      exact ⟨rfl, rfl, rfl⟩
  | step hinstr htrans hpass hnotclock hexec htail ih =>
      intro n2 w2' ds2 h2
      cases h2 with
      | step hinstr2 _ _ _ hexec2 htail2 =>
          obtain (⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩) := hF.cases _ _ hinstr
          · obtain (⟨hpc2, rfl⟩ | ⟨hpc2, rfl⟩) := hF.cases _ _ hinstr2
            · cases hexec <;> cases hexec2
              obtain ⟨hn, hw, hd⟩ := ih htail2
              exact ⟨by rw [hn], hw, by rw [hd]⟩
            · omega
          · obtain (⟨hpc2, rfl⟩ | ⟨hpc2, rfl⟩) := hF.cases _ _ hinstr2
            · omega
            · cases hexec <;> cases hexec2
              obtain ⟨hn, hw, hd⟩ := ih htail2
              exact ⟨by rw [hn], hw, by rw [hd]⟩
      | clock hinstr2 _ _ _ _ =>
          exact (hnotclock _ (Option.some.inj (hinstr.symm.trans hinstr2))).elim
      | squash hnotfits =>
          exact (hnotfits ⟨_, hinstr, htrans, hpass⟩).elim
  | clock hinstr _ _ _ _ =>
      obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr <;> cases hc
  | stale idx hinstr _ _ _ _ =>
      obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr <;> cases hc
  | redirect pc' hcond htail ih =>
      intro n2 w2' ds2 h2
      cases h2 with
      | redirect _ _ htail2 => exact ih htail2
      | squash hnotfits2 => exact (hnotfits2 hcond).elim
  | forward idx hinstr _ _ _ _ =>
      obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr <;> cases hc
  | pass hinstr hpass _ _ =>
      obtain (⟨-, rfl⟩ | ⟨-, rfl⟩) := hF.cases _ _ hinstr <;>
        simp only [Instr.passable, Bool.false_eq_true] at hpass
  | alloc base hinstr _ _ =>
      obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr <;> cases hc
  | allocS base hinstr _ _ =>
      obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr <;> cases hc
  | allocP base hinstr _ _ =>
      obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr <;> cases hc
  | squash hnotfits =>
      intro n2 w2' ds2 h2
      cases h2 with
      | squash => exact ⟨rfl, rfl, rfl⟩
      | step hinstr2 htrans2 hpass2 _ _ _ => exact (hnotfits ⟨_, hinstr2, htrans2, hpass2⟩).elim
      | clock hinstr2 _ _ _ _ =>
          obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr2 <;> cases hc
      | stale idx2 hinstr2 _ _ _ =>
          obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr2 <;> cases hc
      | redirect pc2 hcond2 _ => exact (hnotfits hcond2).elim
      | forward idx2 hinstr2 _ _ _ =>
          obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr2 <;> cases hc
      | pass hinstr2 hpass2 _ => exact (hnotfits ⟨_, hinstr2, hpass2⟩).elim
      | alloc base2 hinstr2 _ =>
          obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr2 <;> cases hc
      | allocS base2 hinstr2 _ =>
          obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr2 <;> cases hc
      | allocP base2 hinstr2 _ =>
          obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr2 <;> cases hc
      | current a2 hinstr2 _ _ =>
          obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr2 <;> cases hc
  | current a hinstr _ _ _ =>
      obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr <;> cases hc
/-- Membership in the offset segment indices. -/
theorem f1_mem_idxFrom (c : Ctx) :
    ∀ (seg bias : Nat) (pre l : List Ev) {i : Nat}, bias = pre.length → bias ≤ i →
      (i ∈ f1IdxFrom c seg bias l ↔
        ∃ e, (pre ++ l)[i]? = some e ∧ f1CandEv c e = true ∧
          f1CrashesBefore (pre ++ l) i = f1CrashesBefore pre bias + seg) := by
  intro seg bias pre l
  induction l generalizing seg bias pre with
  | nil =>
    intro i hbias hi
    constructor
    · intro h
      cases h
    · rintro ⟨e, he, -, -⟩
      rw [List.append_nil] at he
      have hle : pre.length ≤ i := by omega
      rw [List.getElem?_eq_none_iff.mpr hle] at he
      cases he
  | cons e l ih =>
    intro i hbias hi
    have hcrash' : f1CrashesBefore (pre ++ [e]) (bias + 1) =
        f1CrashesBefore pre bias + (if f1IsCrash e then 1 else 0) := by
      have h1 := f1CrashesBefore_append pre [e] 1
      rw [← hbias] at h1
      have h2 := f1CrashesBefore_cons e [] 0
      simp only [Nat.zero_add, List.length_singleton] at h2
      rw [h1, h2]
      simp only [f1CrashesBefore, List.range_zero, List.filter_nil, List.length_nil,
        Nat.add_zero]
    have happ0 : f1CrashesBefore (pre ++ e :: l) bias = f1CrashesBefore pre bias := by
      have h1 := f1CrashesBefore_append pre (e :: l) 0
      rw [← hbias] at h1
      simp only [f1CrashesBefore, List.range_zero, List.filter_nil, List.length_nil,
        Nat.add_zero] at h1
      exact h1
    cases hcrash : f1IsCrash e with
    | true =>
      have he : e = .crash := f1IsCrash_eq.mp hcrash
      subst he
      cases seg with
      | zero =>
        simp only [f1IdxFrom, hcrash, ↓reduceIte, List.not_mem_nil, false_iff]
        rintro ⟨e', hev, hcand, hcount⟩
        by_cases hib : i = bias
        · subst hib
          have hev' : e' = .crash := by
            have h1 : (pre ++ Ev.crash :: l)[i]? = some .crash := by
              simp only [hbias, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                List.getElem?_cons_zero]
            rw [h1] at hev
            exact Option.some.inj hev.symm
          subst hev'
          have hof : (Ev.crash).ofHw = false := by
            have h1 : f1CandEv c Ev.crash = true := hcand
            simp only [f1CandEv, decide_eq_true_eq] at h1
            exact h1.2.1
          simp only [Ev.ofHw] at hof
          cases hof
        · have hlt : bias < i := by omega
          obtain ⟨j, hj⟩ : ∃ j, i = bias + (j + 1) := ⟨i - bias - 1, by omega⟩
          subst hj
          have hcount2 : f1CrashesBefore (pre ++ Ev.crash :: l) (bias + (j + 1)) =
              f1CrashesBefore pre bias + f1CrashesBefore (Ev.crash :: l) (j + 1) := by
            have h1 := f1CrashesBefore_append pre (Ev.crash :: l) (j + 1)
            rwa [← hbias] at h1
          have hpos : 0 < f1CrashesBefore (Ev.crash :: l) (j + 1) := by
            have h2 := f1CrashesBefore_cons Ev.crash l j
            rw [h2]
            simp only [f1IsCrash, ↓reduceIte, ite_true]
            omega
          rw [hcount2] at hcount
          omega
      | succ m =>
        simp only [f1IdxFrom, hcrash, ↓reduceIte]
        have hstep : ∀ {i : Nat}, bias + 1 ≤ i →
            (i ∈ f1IdxFrom c m (bias + 1) l ↔
              ∃ e, (pre ++ [Ev.crash] ++ l)[i]? = some e ∧ f1CandEv c e = true ∧
                f1CrashesBefore (pre ++ [Ev.crash] ++ l) i =
                  f1CrashesBefore (pre ++ [Ev.crash]) (bias + 1) + m) :=
          ih (seg := m) (bias := bias + 1) (pre := pre ++ [Ev.crash])
            (by simp only [List.length_append, List.length_singleton, ← hbias])
        rw [List.append_assoc] at hstep
        have hk' : f1CrashesBefore (pre ++ [Ev.crash]) (bias + 1) =
            f1CrashesBefore pre bias + 1 := by
          rw [hcrash']
          simp only [hcrash, ↓reduceIte, ite_true]
        constructor
        · intro hmem
          obtain ⟨e', hev, hcand, hcount⟩ :=
            (hstep (f1_idxFrom_ge c m (bias + 1) l hmem)).mp hmem
          refine ⟨e', hev, hcand, ?_⟩
          simp only [List.singleton_append] at hcount
          rw [hk'] at hcount
          omega
        · rintro ⟨e', hev, hcand, hcount⟩
          have hge : bias + 1 ≤ i := by
            by_contra hle
            have hib : i = bias := by omega
            subst hib
            rw [happ0] at hcount
            omega
          refine (hstep hge).mpr ⟨e', hev, hcand, ?_⟩
          simp only [List.singleton_append]
          rw [hk']
          omega
    | false =>
      cases seg with
      | zero =>
        cases hcand : f1CandEv c e with
        | true =>
          simp only [f1IdxFrom, hcrash, hcand, ↓reduceIte, Bool.false_eq_true, ite_false]
          have hstep := ih (seg := 0) (bias := bias + 1) (pre := pre ++ [e]) (i := i)
            (by simp only [List.length_append, List.length_singleton, ← hbias])
          rw [List.append_assoc] at hstep
          have hk' : f1CrashesBefore (pre ++ [e]) (bias + 1) =
              f1CrashesBefore pre bias := by
            rw [hcrash']
            simp only [hcrash, ↓reduceIte, Bool.false_eq_true, ite_false, Nat.add_zero]
          constructor
          · intro hmem
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | hmem
            · refine ⟨e, ?_, hcand, ?_⟩
              · simp only [hbias, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                  List.getElem?_cons_zero]
              · rw [happ0, Nat.add_zero]
            · obtain ⟨e', hev, hcand', hcount⟩ :=
                (hstep (f1_idxFrom_ge c 0 (bias + 1) l hmem)).mp hmem
              refine ⟨e', hev, hcand', ?_⟩
              simp only [List.singleton_append] at hcount
              rw [hk'] at hcount
              omega
          · rintro ⟨e', hev, hcand', hcount⟩
            by_cases hib : i = bias
            · subst hib
              have hev' : e' = e := by
                have h1 : (pre ++ e :: l)[i]? = some e := by
                  simp only [hbias, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                    List.getElem?_cons_zero]
                rw [h1] at hev
                exact Option.some.inj hev.symm
              subst hev'
              exact List.mem_cons_self
            · have hlt : bias + 1 ≤ i := by omega
              refine List.mem_append_right _ ((hstep hlt).mpr ⟨e', hev, hcand', ?_⟩)
              rw [List.singleton_append, hk']
              exact hcount
        | false =>
          simp only [f1IdxFrom, hcrash, hcand, ↓reduceIte, Bool.false_eq_true, ite_false,
            List.nil_append]
          have hstep := ih (seg := 0) (bias := bias + 1) (pre := pre ++ [e]) (i := i)
            (by simp only [List.length_append, List.length_singleton, ← hbias])
          rw [List.append_assoc] at hstep
          have hk' : f1CrashesBefore (pre ++ [e]) (bias + 1) =
              f1CrashesBefore pre bias := by
            rw [hcrash']
            simp only [hcrash, ↓reduceIte, Bool.false_eq_true, ite_false, Nat.add_zero]
          constructor
          · intro hmem
            obtain ⟨e', hev, hcand', hcount⟩ :=
              (hstep (f1_idxFrom_ge c 0 (bias + 1) l hmem)).mp hmem
            refine ⟨e', hev, hcand', ?_⟩
            simp only [List.singleton_append] at hcount
            rw [hk'] at hcount
            omega
          · rintro ⟨e', hev, hcand', hcount⟩
            have hlt : bias + 1 ≤ i := by
              by_contra hle
              have hib : i = bias := by omega
              subst hib
              have hev' : e' = e := by
                have h1 : (pre ++ e :: l)[i]? = some e := by
                  simp only [hbias, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                    List.getElem?_cons_zero]
                rw [h1] at hev
                exact Option.some.inj hev.symm
              subst hev'
              rw [hcand] at hcand'
              cases hcand'
            refine (hstep hlt).mpr ⟨e', hev, hcand', ?_⟩
            rw [List.singleton_append, hk']
            exact hcount
      | succ m =>
        simp only [f1IdxFrom, hcrash, ↓reduceIte, Bool.false_eq_true, ite_false,
          show ¬ (m + 1 = 0) by omega, List.nil_append]
        have hstep := ih (seg := m + 1) (bias := bias + 1) (pre := pre ++ [e]) (i := i)
          (by simp only [List.length_append, List.length_singleton, ← hbias])
        rw [List.append_assoc] at hstep
        have hk' : f1CrashesBefore (pre ++ [e]) (bias + 1) =
            f1CrashesBefore pre bias := by
          rw [hcrash']
          simp only [hcrash, ↓reduceIte, Bool.false_eq_true, ite_false, Nat.add_zero]
        constructor
        · intro hmem
          obtain ⟨e', hev, hcand, hcount⟩ :=
            (hstep (f1_idxFrom_ge c (m + 1) (bias + 1) l hmem)).mp hmem
          refine ⟨e', hev, hcand, ?_⟩
          simp only [List.singleton_append] at hcount
          rw [hk'] at hcount
          omega
        · rintro ⟨e', hev, hcand, hcount⟩
          have hge : bias + 1 ≤ i := by
            by_contra hle
            have hib : i = bias := by omega
            subst hib
            rw [happ0] at hcount
            omega
          refine (hstep hge).mpr ⟨e', hev, hcand, ?_⟩
          rw [List.singleton_append, hk']
          omega
/-- The course of a segment of a list execution. -/
theorem f1_courseIn_iff {evs : List Ev} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    {outside : Ctx → Bool} {c n : Nat} {es : List Ev}
    (hout : ∀ c, outside c = false)
    (hnoend : ∀ e ∈ evs, ∀ c, e ≠ .endCtx c) :
    (Execution.ofList evs dom dur).CourseIn outside c n es ↔ es = f1SegCourse c n evs := by
  classical
  have hmemiff : ∀ i, i ∈ f1IdxList evs c n ↔
      (Execution.ofList evs dom dur).InCourse outside c n i := by
    intro i
    show i ∈ f1IdxFrom c n 0 evs ↔ _
    have hstep := f1_mem_idxFrom c n 0 [] evs rfl (Nat.zero_le i)
    simp only [List.nil_append, f1CrashesBefore, List.range_zero, List.filter_nil,
      List.length_nil, Nat.zero_add] at hstep
    rw [hstep]
    constructor
    · rintro ⟨e, hev, hcand, hcount⟩
      have hcand' : e.ctx = c ∧ e.ofHw = false ∧ e.timing = false := by
        have h1 : f1CandEv c e = true := hcand
        simp only [f1CandEv, decide_eq_true_eq] at h1
        exact h1
      have hne : evs[i]? ≠ none := by
        rw [hev]
        intro hcontra
        cases hcontra
      refine ⟨⟨e, hev, Or.inl hcand'.1, hcand'.2.1, hcand'.2.2, ?_⟩, ?_⟩
      · rw [f1_startOf_ofList hne]
        exact hcount
      · intro j _ _ hje
        have hmem : Ev.endCtx c ∈ evs := List.mem_of_getElem? hje
        exact hnoend _ hmem c rfl
    · intro hinc
      obtain ⟨⟨e, hev, hctx, hof, htim, hstart⟩, -⟩ := hinc
      have hctxc : e.ctx = c := by
        rcases hctx with h1 | h1
        · exact h1
        · rw [hout] at h1
          cases h1.1
      have hev2 : evs[i]? = some e := hev
      have hne : evs[i]? ≠ none := by
        rw [hev2]
        intro hcontra
        cases hcontra
      refine ⟨e, hev2, ?_, ?_⟩
      · simp only [f1CandEv, decide_eq_true_eq]
        exact ⟨hctxc, hof, htim⟩
      · have h1 : f1CrashesBefore evs i = n := by
          rw [← f1_startOf_ofList hne]
          exact hstart
        exact h1
  have hsortedIdx : (f1IdxList evs c n).SortedLT := (f1_idxFrom_sorted c n 0 evs).sortedLT
  rw [f1SegCourse_eq_idxMap]
  constructor
  · rintro ⟨is, hpw, hmem, hmap⟩
    have his : is = f1IdxList evs c n :=
      List.SortedLT.eq_of_mem_iff hpw.sortedLT hsortedIdx
        (fun i => (hmem i).trans (hmemiff i).symm)
    have hval : is.map (fun i => ((evs[i]?).map Ev.untimed).getD .crash) = es := by
      have hmap' : is.map (fun i => (evs[i]?).map Ev.untimed) = es.map some := hmap
      have h2 : is.map (fun i => ((evs[i]?).map Ev.untimed).getD .crash) =
          (is.map (fun i => (evs[i]?).map Ev.untimed)).map (fun o => o.getD .crash) := by
        rw [List.map_map]
        rfl
      rw [h2, hmap']
      simp only [List.map_map, Function.comp_def, Option.getD_some, List.map_id']
    rw [← his, hval]
  · intro hes
    subst hes
    refine ⟨f1IdxList evs c n, hsortedIdx.pairwise, fun i => hmemiff i, ?_⟩
    rw [List.map_map]
    apply List.map_congr_left
    intro i hi
    obtain ⟨⟨e, hev, -, -, -, -⟩, -⟩ := (hmemiff i).mp hi
    have hev2 : evs[i]? = some e := hev
    show (evs[i]?).map Ev.untimed =
      some (((evs[i]?).map Ev.untimed).getD .crash)
    simp only [hev2, Option.map_some, Option.getD_some]
/-- Filtering a list by a predicate that holds everywhere leaves it unchanged. -/
theorem f1_filter_eq_self {α : Type} {p : α → Bool} {l : List α}
    (h : ∀ x ∈ l, p x = true) : l.filter p = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha : p a = true := h a List.mem_cons_self
    simp only [List.filter_cons, ha, ↓reduceIte]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
/-- The events the environment is charged with, of one read event (the match of
    `Execution.envUpTo` at `none`). -/
def f1EnvEv (outside : Ctx → Bool) (e : Ev) : Option Ev :=
  match e with
  | .crash => some e.untimed
  | .noise .. => some e.untimed
  | .writeBack _ => some e.untimed
  | .glitch c _ r v hh => some (.glitch c 0 r v hh)
  | .access _ ev _ _ =>
    if outside ev.ctx = true ∧ ev.kind.writes = true then some e.untimed else none
  | .grant c _ _ _ => if outside c = true then some e.untimed else none
  | .share c _ _ => if outside c = true then some e.untimed else none
  | .alloc c .. => if outside c = true then some e.untimed else none
  | _ => none
/-- A fault event is no environment choice. -/
theorem f1EnvEv_fault (outside : Ctx → Bool) (l vv : Nat) :
    f1EnvEv outside (.fault l vv) = none :=
  rfl
/-- The environment choices of a list execution are the filter-map of its events. -/
theorem f1_envUpTo_ofList {evs : List Ev} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    {outside : Ctx → Bool} :
    (Execution.ofList evs dom dur).envUpTo outside none = evs.filterMap (f1EnvEv outside) := by
  have hfil : (List.range evs.length).filter (fun _ => true) = List.range evs.length :=
    f1_filter_eq_self (fun _ _ => rfl)
  show ((List.range evs.length).filter (fun _ => true)).filterMap
    (fun i => (evs[i]?).bind (f1EnvEv outside)) = _
  rw [hfil]
  exact (filterMap_range_bind evs (f1EnvEv outside)).symm

/-- An event that is no fault-free event is a memory fault. -/
theorem f1NotFaultEv_false {e : Ev} (h : f1NotFaultEv e = false) :
    ∃ l vv, e = .fault l vv := by
  cases e with
  | fault l vv => exact ⟨l, vv, rfl⟩
  | _ => simp only [f1NotFaultEv, Bool.true_eq_false] at h

/-- A fault event does not survive into any thread. -/
theorem f1_threadSurvEv_fault (c l vv : Nat) :
    threadSurvEv c (.fault l vv) = none := by
  simp only [threadSurvEv, Ev.ctx, Ev.ofHw, Bool.true_eq_false, and_false, false_and,
    ↓reduceIte, ite_false]

/-- Deleting fault events does not change any thread. -/
theorem f1_threadSurv_filter_fault (c : Ctx) (evs : List Ev) :
    threadSurvEvs (evs.filter f1NotFaultEv) c = threadSurvEvs evs c := by
  simp only [threadSurvEvs]
  apply f1_filterMap_filter
  intro e he
  obtain ⟨l, vv, rfl⟩ := f1NotFaultEv_false he
  exact f1_threadSurvEv_fault c l vv


end Gabbro.Core.Goal.M1.FamA
