module

public import Core.Trusted.Proofs.K3.Goal.Ac.Out.OutClassC
public import Core.Trusted.Proofs.K3.M1.Inout.AllStepsA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Ac

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The combined per-step predicate of `p_out` over machine A: memory safety, no
  downward flow, cryptographic hygiene, faithfulness, typing, stores within label,
  reads-from, outside clearance, confinement (except the outside preemption, which
  row `22` bars at `p_out`: without the row it breaks confinement, see `OutRefuteA`),
  shares confined, leak freedom and
  crash scoping. Proved at the head step of every classified event from the free
  invariant (the program cell at address `15`, the live cell an outside access
  names with its recorded layout slot, the allocation extents the forms carry),
  and trivially at ticks, touches and the remaining outside steps.
-/

/-- The combined per-step predicate for `p_out`. -/
def OutStepPred (hw : Hw) (s : State) (r : Step) : Prop :=
  memorySafeAt s r ∧ noDownFlowAt s r ∧ cryptoHygienicAt s r ∧ faithfulAt s r ∧
  (match r with
   | .access _ via ev _ _ => ∃ cell, s.cells via.loc = some cell ∧ via.loc ≤ ev.loc ∧
       cell.layout (ev.loc - via.loc) = some (ev.ty, ev.width) ∧
       (ev.kind.writes = true → cell.exec = false) ∧
       0 < ev.width ∧ ev.loc - via.loc + ev.width ≤ cell.size
   | .devWrite _ via ev => ∃ cell, s.cells via.loc = some cell ∧ via.loc ≤ ev.loc ∧
       cell.layout (ev.loc - via.loc) = some (ev.ty, ev.width) ∧
       (ev.kind.writes = true → cell.exec = false) ∧
       0 < ev.width ∧ ev.loc - via.loc + ev.width ≤ cell.size
   | .free _ via _ _ => via.write = true
   | .erase _ via => via.write = true
   | _ => True) ∧
  (match r with
   | .access _ via ev _ _ => ev.kind.writes = true →
       Flows ev.label (cellLabel s via)
   | .devWrite _ via ev => ev.kind.writes = true →
       Flows ev.label (cellLabel s via)
   | _ => True) ∧
  (match r with
   | .access _ _ ev _ _ => ∀ i, ev.rf = some i → ∃ w, s.events[i]? = some w ∧
       w.kind.writes = true ∧ w.loc = ev.loc ∧ (ev.kind = .read → ev.value = w.value)
   | _ => True) ∧
  outsideClearAt (Decl.ofText p_out) hw s r ∧
  (confinementAt s r ∨ r = .preempt 1 0) ∧
  (match r with
   | .share c _ cap _ => Usable s c cap
   | _ => True) ∧
  leakFreeAt s r ∧
  ((Decl.ofText p_out).outside r.ctx = false → ∀ cap, r.capUsed = some cap →
      cap.loc ∈ s.sinceStart ∧ ∃ cell, s.cells cap.loc = some cell ∧
        cell.gen = cap.gen) ∧
  ∀ c base size label kind purpose d ly ex shp b n, r =
      .alloc c base size label kind purpose d ly ex shp →
    durableOfText p_out = some (b, n) → base < b + n → b < base + size →
      base = b ∧ size = n

/-- A word on the pages of a page-aligned, page-multiple extent at a page-aligned
    base lies inside the extent. -/
theorem onPages_in_cell {hw : Hw} (hpw : hw.pageWords ≠ 0) {base size l : Nat}
    (halign : base % hw.pageWords = 0) (hmod : size % hw.pageWords = 0)
    (hpages : OnPages hw base size l) : base ≤ l ∧ l < base + size := by
  obtain ⟨hlo, hhi⟩ := hpages
  obtain ⟨a, ha⟩ : ∃ a, base = hw.pageWords * a :=
    ⟨base / hw.pageWords, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero halign)).symm⟩
  obtain ⟨b, hb⟩ : ∃ b, size = hw.pageWords * b :=
    ⟨size / hw.pageWords, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)).symm⟩
  have hdiv : base / hw.pageWords * hw.pageWords = base :=
    Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero halign)
  have hquot : (base + size + hw.pageWords - 1) / hw.pageWords = a + b := by
    rw [ha, hb]
    refine Nat.div_eq_of_lt_le ?_ ?_
    · rw [Nat.add_mul, Nat.mul_comm b hw.pageWords, Nat.mul_comm a hw.pageWords]
      omega
    · rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm b hw.pageWords,
        Nat.mul_comm a hw.pageWords]
      omega
  refine ⟨?_, ?_⟩
  · rw [hdiv] at hlo
    exact hlo
  · rw [hquot] at hhi
    have hmul : (a + b) * hw.pageWords = base + size := by
      rw [ha, hb, Nat.add_mul, Nat.mul_comm b hw.pageWords, Nat.mul_comm a hw.pageWords]
    omega

/-- Every slot of a raw layout has width `1`, hence positive. -/
theorem rawLayout_width_pos {sz off ty w : Nat}
    (h : rawLayout sz off = some (ty, w)) : 0 < w := by
  by_cases hoff : off < sz
  · simp only [rawLayout, hoff, ↓reduceIte] at h
    have h1w : w = 1 := congrArg Prod.snd (Option.some.inj h).symm
    omega
  · simp only [rawLayout, hoff, ↓reduceIte] at h
    cases h

/-- At every event of a `p_out` step the combined predicate holds of its emitted
    steps (confinement at the outside preemption excepted, in the predicate). -/
theorem outStepPred_event {hw : Hw} (hpw : hw.pageWords ≠ 0)
    (hconf1 : hw.confined 1 = true) (hdma : hw.dmaCoherent = true)
    (hflush : hw.iommuFlushOnRevoke = true) (hf : hw.faults = false)
    (hc : hw.cpuFaults = false)
    {u : CSys} {e : Option CEv} {v : CSys} (hu : InvOutFree hw u)
    (hstep : CStep (elaborateText p_out) (Decl.ofText p_out) hw u e v) :
    InvOutFree hw v ∧ AllSteps u.ref (CEv.emit e) (OutStepPred hw) := by
  obtain ⟨hinv, hev, -⟩ := out_class_free hpw hconf1 hdma hflush hf hc hu hstep
  refine ⟨hinv, ?_⟩
  obtain ⟨-, -, -, hdurf, -, -, -, -, -, hcellfact, -, -, hheldFact, -, -, -, -, -, -, -, -,
    -, -, -, -⟩ := hu.1
  have htrue2 : ∀ {s : State} {cell w d : Nat} {rd : Bool},
      OutStepPred hw s (.tick 0 d rd) ∧ OutStepPred hw (Step.apply s (.tick 0 d rd))
        (.touch 0 cell w) := by
    intro s cell w d rd
    exact ⟨⟨True.intro, True.intro, True.intro, True.intro,
      True.intro, True.intro, True.intro, True.intro, Or.inl True.intro, True.intro,
      True.intro, fun _ cap hcap => (by cases hcap),
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ hd => (by rw [pOut_text.2.2.2.2] at hd; cases hd)⟩,
      ⟨True.intro, True.intro, True.intro,
      True.intro, True.intro, True.intro, True.intro, True.intro, Or.inl True.intro,
      True.intro, True.intro, fun _ cap hcap => (by cases hcap),
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ hd => (by rw [pOut_text.2.2.2.2] at hd; cases hd)⟩⟩
  rcases hev with (⟨d, cell, w, vv, rd, rfl⟩ | ⟨b, d, cell, w, vv, rd, rfl, -, hover,
      hfreed, halign, hbound⟩ | ⟨d, cell, w, vv, rd, rfl, -⟩ |
    ⟨b, g, d, cell, w, vv, rd, rfl, -, hcap1, hprog, hheld0⟩ |
    ⟨b, g, shp, d, cell, w, vv, rd, rfl, -, hshp, hlive, hcap1, hheld0⟩ |
    ⟨b, g, shp, d, cell, w, vv, rd, rfl, -, hshp, hlive, hcap1, hheld0⟩ |
    ⟨b, g, d, cell, w, vv, rd, rfl, -, hlive, hcap1, hheld0⟩ |
    ⟨q, d, cell, w, vv, rd, rfl, -, -⟩ |
    ⟨cap, ev, rfl, hevctx, hlab, -, -, hrf2, -⟩ | ⟨m, rfl, hl, hp⟩ | ⟨loc, gen, rfl⟩ |
    ⟨rfl, -⟩ | ⟨base, size, pup, rfl, hsizepos, hbasealign, hsizealign, hbound, hover,
      hfreed⟩ | ⟨dd, cap, rfl, hddne, hwr, husable⟩ |
    ⟨dd, cap, rfl, hddne, hwr, husable⟩ |
    rfl | ⟨l, rfl⟩ | ⟨pc, nn, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩)
  · have hemit : CEv.emit (some (.act 0 none vv d cell w rd)) =
        [.tick 0 d rd, .touch 0 cell w] := rfl
    rw [hemit]
    exact Gabbro.Core.Goal.M1.Inout.allSteps_cons (htrue2 (cell := cell) (w := w) (d := d) (rd := rd)).1
      (Gabbro.Core.Goal.M1.Inout.allSteps_cons (htrue2 (cell := cell) (w := w) (d := d) (rd := rd)).2
        Gabbro.Core.Goal.M1.Inout.allSteps_nil)
  · have hemit : CEv.emit (some (.act 0 (some (.alloc 0 b hw.pageWords 0 .data 0 d
        (rawLayout hw.pageWords) false 0)) vv d cell w rd)) =
        [.alloc 0 b hw.pageWords 0 .data 0 d (rawLayout hw.pageWords) false 0,
          .tick 0 d rd, .touch 0 cell w] := rfl
    rw [hemit]
    refine Gabbro.Core.Goal.M1.Inout.allSteps_cons ⟨⟨hover, hfreed, fun h => (by cases h),
      Nat.pos_of_ne_zero hpw, hbound, fun off ty w2 hoff hw2 => by
        simp only [rawLayout, hoff, ↓reduceIte] at hw2
        have h1w : w2 = 1 := congrArg Prod.snd (Option.some.inj hw2).symm
        exact ⟨by omega, by omega⟩,
      fun b2 n2 hd => (by rw [hdurf] at hd; cases hd)⟩, True.intro, True.intro,
      True.intro, True.intro, True.intro, True.intro, True.intro, Or.inl True.intro,
      True.intro, True.intro, fun _ cap hcap => (by cases hcap),
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ hd => (by rw [pOut_text.2.2.2.2] at hd; cases hd)⟩ ?_
    exact Gabbro.Core.Goal.M1.Inout.allSteps_cons (htrue2 (cell := cell) (w := w) (d := d) (rd := rd)).1
      (Gabbro.Core.Goal.M1.Inout.allSteps_cons (htrue2 (cell := cell) (w := w) (d := d) (rd := rd)).2
        Gabbro.Core.Goal.M1.Inout.allSteps_nil)
  · have hemit : CEv.emit (some (.act 0 (some (.allocFail 0 hw.pageWords 0 .data 0 d
        (rawLayout hw.pageWords) false)) vv d cell w rd)) =
        [.allocFail 0 hw.pageWords 0 .data 0 d (rawLayout hw.pageWords) false,
          .tick 0 d rd, .touch 0 cell w] := rfl
    rw [hemit]
    exact Gabbro.Core.Goal.M1.Inout.allSteps_cons ⟨True.intro, True.intro, True.intro,
      True.intro, True.intro, True.intro, True.intro, True.intro, Or.inl True.intro,
      True.intro, True.intro, fun _ cap hcap => (by cases hcap),
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ hd => (by rw [pOut_text.2.2.2.2] at hd; cases hd)⟩
      (Gabbro.Core.Goal.M1.Inout.allSteps_cons (htrue2 (cell := cell) (w := w) (d := d) (rd := rd)).1
        (Gabbro.Core.Goal.M1.Inout.allSteps_cons (htrue2 (cell := cell) (w := w) (d := d) (rd := rd)).2
          Gabbro.Core.Goal.M1.Inout.allSteps_nil))
  · have hemit : CEv.emit (some (.act 0 (some (.access 0 ⟨b, g, true⟩
        ⟨0, .write, b, .sc, 7, none, 1, 0, 0⟩ none d)) vv d cell w rd)) =
        [.access 0 ⟨b, g, true⟩ ⟨0, .write, b, .sc, 7, none, 1, 0, 0⟩ none d,
          .tick 0 d rd, .touch 0 cell w] := rfl
    rw [hemit]
    obtain ⟨cellp, hcells, hstate, hgen, hsize, hkind, hlab2, hlay, hexec2, hpurp,
      hown, halign2, hbnd⟩ := hprog
    have husable : Usable u.ref 0 ⟨b, g, true⟩ :=
      ⟨hheld0, cellp, hcells, hstate, hgen.symm⟩
    have hb64 : b < 2 ^ 64 :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero hpw)) hbnd
    have hlayout0 : cellp.layout (b - b) = some (0, 1) := by
      rw [hlay]
      simp only [rawLayout, Nat.sub_self, Nat.pos_of_ne_zero hpw, ↓reduceIte]
    have hwidthle : b - b + 1 ≤ cellp.size := by
      simp only [hsize, Nat.sub_self, zero_add]
      exact Nat.one_le_iff_ne_zero.mpr hpw
    have hlt : b < b + cellp.size := by
      rw [hsize]
      exact Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero hpw)
    have hflow : Flows (0 : Nat) (cellLabel u.ref ⟨b, g, true⟩) := by
      rw [cellLabel_progCell ⟨cellp, hcells, hstate, hgen, hsize, hkind, hlab2, hlay,
        hexec2, hpurp, hown, halign2, hbnd⟩]
      rfl
    have hsince : b ∈ u.ref.sinceStart := by
      apply hu.1.2.2.2.2.2.2.2.2.2.2.2.1 b cellp hcells
      rw [hstate]
      intro hh
      cases hh
    have hcap12 : ∀ cap : Cap, (Step.access 0 ⟨b, g, true⟩
        ⟨0, .write, b, .sc, 7, none, 1, 0, 0⟩ none d).capUsed = some cap →
        cap.loc ∈ u.ref.sinceStart ∧ ∃ cell, u.ref.cells cap.loc = some cell ∧
          cell.gen = cap.gen := by
      intro cap hcap
      simp only [Step.capUsed] at hcap
      cases hcap
      exact ⟨hsince, cellp, hcells, hgen⟩
    refine Gabbro.Core.Goal.M1.Inout.allSteps_cons ⟨⟨husable, hb64, cellp, hcells,
      Nat.le_refl b, hlt, fun _ => rfl, hlayout0, fun _ => hexec2, hwidthle⟩,
      fun _ => hflow,
      fun cell2 hc2 hkk => (by rw [(hcellfact b cell2 hc2).2.2.2.2.1] at hkk; cases hkk),
      ⟨rfl, fun i hi => (by cases hi), fun _ hk => (by cases hk)⟩,
      ⟨cellp, hcells, Nat.le_refl b, hlayout0, fun _ => hexec2, Nat.one_pos, hwidthle⟩,
      fun _ => hflow, fun i hi => (by cases hi), True.intro, Or.inl True.intro,
      True.intro, True.intro,
      fun _ cap hcap => hcap12 cap hcap,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ hd => (by rw [pOut_text.2.2.2.2] at hd; cases hd)⟩ ?_
    exact Gabbro.Core.Goal.M1.Inout.allSteps_cons (htrue2 (cell := cell) (w := w) (d := d) (rd := rd)).1
      (Gabbro.Core.Goal.M1.Inout.allSteps_cons (htrue2 (cell := cell) (w := w) (d := d) (rd := rd)).2
        Gabbro.Core.Goal.M1.Inout.allSteps_nil)
  · subst hshp
    have hemit : CEv.emit (some (.act 0 (some (.grant 0 1 ⟨b, g, true⟩ none 0))
        vv d cell w rd)) =
        [.grant 0 1 ⟨b, g, true⟩ none 0, .tick 0 d rd, .touch 0 cell w] := rfl
    rw [hemit]
    obtain ⟨cellp, hcells, hgen, hstate⟩ := hlive
    have husable : Usable u.ref 0 ⟨b, g, true⟩ :=
      ⟨hheld0, cellp, hcells, hstate, hgen.symm⟩
    have hsince : b ∈ u.ref.sinceStart := by
      apply hu.1.2.2.2.2.2.2.2.2.2.2.2.1 b cellp hcells
      rw [hstate]
      intro hh
      cases hh
    have hcap12 : ∀ cap : Cap, (Step.grant 0 1 ⟨b, g, true⟩ none 0).capUsed =
        some cap → cap.loc ∈ u.ref.sinceStart ∧ ∃ cell, u.ref.cells cap.loc =
          some cell ∧ cell.gen = cap.gen := by
      intro cap hcap
      simp only [Step.capUsed] at hcap
      cases hcap
      exact ⟨hsince, cellp, hcells, hgen⟩
    refine Gabbro.Core.Goal.M1.Inout.allSteps_cons ⟨husable, True.intro, True.intro,
      True.intro, True.intro, True.intro, True.intro, ⟨fun _ => ⟨⟨cellp, hcells⟩, ?_,
        fun cell2 hc2 hkk => (by rw [(hcellfact b cell2 hc2).2.2.2.2.1] at hkk; cases hkk),
        fun cell2 hc2 => ⟨(hcellfact b cell2 hc2).2.2.1,
          (hcellfact b cell2 hc2).2.2.2.1⟩⟩,
        fun _ hd => (by rw [pOut_decl.1] at hd; cases hd)⟩, Or.inl husable,
        True.intro,
      True.intro,
      fun _ cap hcap => hcap12 cap hcap,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ hd => (by rw [pOut_text.2.2.2.2] at hd; cases hd)⟩ ?_
    · show Flows ((u.ref.cells b).elim 0 Cell.label) ((Decl.ofText p_out).clearance 1)
      rw [hcells]
      show Flows cellp.label ((Decl.ofText p_out).clearance 1)
      rw [(hcellfact b cellp hcells).2.2.2.2.2.2.1, pOut_decl.2.2]
      rfl
    exact Gabbro.Core.Goal.M1.Inout.allSteps_cons (htrue2 (cell := cell) (w := w) (d := d) (rd := rd)).1
      (Gabbro.Core.Goal.M1.Inout.allSteps_cons (htrue2 (cell := cell) (w := w) (d := d) (rd := rd)).2
        Gabbro.Core.Goal.M1.Inout.allSteps_nil)
  · subst hshp
    have hemit : CEv.emit (some (.act 0 (some (.share 0 1 ⟨b, g, true⟩ 0))
        vv d cell w rd)) =
        [.share 0 1 ⟨b, g, true⟩ 0, .tick 0 d rd, .touch 0 cell w] := rfl
    rw [hemit]
    obtain ⟨cellp, hcells, hgen, hstate⟩ := hlive
    have husable : Usable u.ref 0 ⟨b, g, true⟩ :=
      ⟨hheld0, cellp, hcells, hstate, hgen.symm⟩
    have hsince : b ∈ u.ref.sinceStart := by
      apply hu.1.2.2.2.2.2.2.2.2.2.2.2.1 b cellp hcells
      rw [hstate]
      intro hh
      cases hh
    have hcap12 : ∀ cap : Cap, (Step.share 0 1 ⟨b, g, true⟩ 0).capUsed =
        some cap → cap.loc ∈ u.ref.sinceStart ∧ ∃ cell, u.ref.cells cap.loc =
          some cell ∧ cell.gen = cap.gen := by
      intro cap hcap
      simp only [Step.capUsed] at hcap
      cases hcap
      exact ⟨hsince, cellp, hcells, hgen⟩
    refine Gabbro.Core.Goal.M1.Inout.allSteps_cons ⟨husable, True.intro, True.intro,
      True.intro, True.intro, True.intro, True.intro, ⟨fun _ => ⟨⟨cellp, hcells⟩, ?_,
        fun cell2 hc2 hkk => (by rw [(hcellfact b cell2 hc2).2.2.2.2.1] at hkk; cases hkk),
        fun cell2 hc2 => ⟨(hcellfact b cell2 hc2).2.2.1,
          (hcellfact b cell2 hc2).2.2.2.1⟩⟩,
        fun _ hd => (by rw [pOut_decl.1] at hd; cases hd)⟩, Or.inl husable, husable,
      True.intro,
      fun _ cap hcap => hcap12 cap hcap,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ hd => (by rw [pOut_text.2.2.2.2] at hd; cases hd)⟩ ?_
    · show Flows ((u.ref.cells b).elim 0 Cell.label) ((Decl.ofText p_out).clearance 1)
      rw [hcells]
      show Flows cellp.label ((Decl.ofText p_out).clearance 1)
      rw [(hcellfact b cellp hcells).2.2.2.2.2.2.1, pOut_decl.2.2]
      rfl
    exact Gabbro.Core.Goal.M1.Inout.allSteps_cons (htrue2 (cell := cell) (w := w) (d := d) (rd := rd)).1
      (Gabbro.Core.Goal.M1.Inout.allSteps_cons (htrue2 (cell := cell) (w := w) (d := d) (rd := rd)).2
        Gabbro.Core.Goal.M1.Inout.allSteps_nil)
  · have hemit : CEv.emit (some (.act 0 (some (.revoke 0 ⟨b, g, true⟩)) vv d cell w rd)) =
        [.revoke 0 ⟨b, g, true⟩, .tick 0 d rd, .touch 0 cell w] := rfl
    rw [hemit]
    obtain ⟨cellp, hcells, hgen, hstate⟩ := hlive
    have husable : Usable u.ref 0 ⟨b, g, true⟩ :=
      ⟨hheld0, cellp, hcells, hstate, hgen.symm⟩
    have hsince : b ∈ u.ref.sinceStart := by
      apply hu.1.2.2.2.2.2.2.2.2.2.2.2.1 b cellp hcells
      rw [hstate]
      intro hh
      cases hh
    have hcap12 : ∀ cap : Cap, (Step.revoke 0 ⟨b, g, true⟩).capUsed =
        some cap → cap.loc ∈ u.ref.sinceStart ∧ ∃ cell, u.ref.cells cap.loc =
          some cell ∧ cell.gen = cap.gen := by
      intro cap hcap
      simp only [Step.capUsed] at hcap
      cases hcap
      exact ⟨hsince, cellp, hcells, hgen⟩
    exact Gabbro.Core.Goal.M1.Inout.allSteps_cons ⟨husable, True.intro, True.intro,
      True.intro, True.intro, True.intro, True.intro, True.intro, Or.inl True.intro,
      True.intro, True.intro,
      fun _ cap hcap => hcap12 cap hcap,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ hd => (by rw [pOut_text.2.2.2.2] at hd; cases hd)⟩
      (Gabbro.Core.Goal.M1.Inout.allSteps_cons (htrue2 (cell := cell) (w := w) (d := d) (rd := rd)).1
        (Gabbro.Core.Goal.M1.Inout.allSteps_cons (htrue2 (cell := cell) (w := w) (d := d) (rd := rd)).2
          Gabbro.Core.Goal.M1.Inout.allSteps_nil))
  · have hemit : CEv.emit (some (.act 0 (some (.send 0 ⟨q, 0, q⟩ 0 false none))
        vv d cell w rd)) =
        [.send 0 ⟨q, 0, q⟩ 0 false none, .tick 0 d rd, .touch 0 cell w] := rfl
    rw [hemit]
    exact Gabbro.Core.Goal.M1.Inout.allSteps_cons ⟨True.intro, (by
      show (0 : Nat) &&& 0 = 0; rfl), True.intro,
      True.intro, True.intro, True.intro, True.intro, True.intro, Or.inl True.intro,
      True.intro, True.intro, fun _ cap hcap => (by cases hcap),
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ hd => (by rw [pOut_text.2.2.2.2] at hd; cases hd)⟩
      (Gabbro.Core.Goal.M1.Inout.allSteps_cons (htrue2 (cell := cell) (w := w) (d := d) (rd := rd)).1
        (Gabbro.Core.Goal.M1.Inout.allSteps_cons (htrue2 (cell := cell) (w := w) (d := d) (rd := rd)).2
          Gabbro.Core.Goal.M1.Inout.allSteps_nil))
  · have hemit : CEv.emit (some (.env (.access 1 cap ev none 0))) =
        [.access 1 cap ev none 0] := rfl
    rw [hemit]
    cases hstep with
    | env hout =>
      simp only [OutsideStep] at hout
      obtain ⟨houtc, -, hconfpath, hevctx2, -, -, hrf, hlab2, -, -, -, hreadval⟩ := hout
      obtain ⟨hheld1, hwriteimp, hpath⟩ := hconfpath hconf1
      rcases hpath with ⟨hnotrev, cellU, hcellU, hgenU, hpg, hrec⟩ |
        ⟨hflushfalse, sz, hcache, hpgU, hlayoutU⟩
      · obtain ⟨hsizeU, hbndU, halignU, hmodU, hkindU, hexecU, hlabU, hlayU, hownU⟩ :=
          hcellfact cap.loc cellU hcellU
        obtain ⟨hwr, cell', hcell', hgen', hstate'⟩ := hheldFact 1 cap hheld1
        have hcc : cell' = cellU := Option.some.inj (hcell'.symm.trans hcellU)
        have hstateU : cellU.state = .live := by
          rcases hstate' with hstt | ⟨hstt, hmemr⟩
          · rw [hcc] at hstt
            exact hstt
          · exact (hnotrev hmemr).elim
        have husable1 : Usable u.ref 1 cap := ⟨hheld1, cellU, hcellU, hstateU, hgenU⟩
        obtain ⟨hlo, hhi⟩ := onPages_in_cell hpw halignU hmodU hpg
        have hofflt : ev.loc - cap.loc < cellU.size :=
          (Nat.sub_lt_iff_lt_add hlo).mpr (by rw [Nat.add_comm]; exact hhi)
        have hlayoutcap : cellU.layout (ev.loc - cap.loc) = some (ev.ty, ev.width) := by
          rcases hrec hlo hhi with hnone | hsome
          · rw [hlayU] at hnone
            simp only [rawLayout, hofflt, ↓reduceIte] at hnone
            cases hnone
          · exact hsome
        have hty : (ev.ty, ev.width) = (0, 1) := by
          have h1 := hlayoutcap
          rw [hlayU] at h1
          simp only [rawLayout, hofflt, ↓reduceIte] at h1
          exact (Option.some.inj h1).symm
        have hwidth1 : ev.width = 1 := congrArg Prod.snd hty
        have hcl : cellLabel u.ref cap = 0 := by
          unfold cellLabel
          rw [hcellU]
          dsimp only
          rw [if_pos ⟨hgenU.symm, (by rw [hstateU]; intro hh; cases hh)⟩]
          exact hlabU
        refine Gabbro.Core.Goal.M1.Inout.allSteps_cons ⟨⟨husable1,
          Nat.lt_of_lt_of_le hhi hbndU, cellU, hcellU, hlo, hhi, fun _ => hwr,
          hlayoutcap, fun _ => hexecU, by rw [hwidth1]; exact Nat.succ_le_of_lt hofflt⟩,
          fun _ => (by rw [hlab2, hcl]; rfl),
          fun cell2 hc2 hkk => (by rw [(hcellfact cap.loc cell2 hc2).2.2.2.2.1] at hkk; cases hkk),
          ⟨hevctx2, fun i hi => (by rw [hrf] at hi; cases hi),
            fun _ hk => hreadval hk⟩,
          ⟨cellU, hcellU, hlo, hlayoutcap, fun _ => hexecU, by rw [hwidth1]; exact Nat.one_pos,
          by rw [hwidth1]; exact Nat.succ_le_of_lt hofflt⟩,
          fun _ => (by rw [hlab2, hcl]; rfl),
          fun i hi => (by rw [hrf] at hi; cases hi), True.intro, Or.inl True.intro,
          True.intro, True.intro,
          fun hout1 cap2 hcap2 => (by simp only [Step.ctx] at hout1; rw [pOut_decl.1] at hout1; cases hout1),
          fun _ _ _ _ _ _ _ _ _ _ _ _ _ hd => (by rw [pOut_text.2.2.2.2] at hd; cases hd)⟩
          Gabbro.Core.Goal.M1.Inout.allSteps_nil
      · rcases hflushfalse with hfalse | hnotrev
        · rw [hflush] at hfalse
          cases hfalse
        · obtain ⟨hwr, cell', hcell', hgen', hstate'⟩ := hheldFact 1 cap hheld1
          have hstateL : cell'.state = .live := by
            rcases hstate' with hstt | ⟨hstt, hmemr⟩
            · exact hstt
            · exact (hnotrev hmemr).elim
          obtain ⟨hsizeU, hbndU, halignU, hmodU, hkindU, hexecU, hlabU, hlayU, hownU⟩ :=
            hcellfact cap.loc cell' hcell'
          have husable1 : Usable u.ref 1 cap := ⟨hheld1, cell', hcell', hstateL, hgen'⟩
          obtain ⟨hszmod, -, -, hszle⟩ := hu.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 1 cap.loc cap.gen sz hcache
          obtain ⟨hlo, hhi⟩ := onPages_in_cell hpw halignU hszmod hpgU
          have hle : sz ≤ cell'.size := hszle cell' hcell' hgen'.symm
          have hofflt : ev.loc - cap.loc < cell'.size :=
            (Nat.sub_lt_iff_lt_add hlo).mpr (by omega)
          have hlayoutcap : cell'.layout (ev.loc - cap.loc) = some (ev.ty, ev.width) := by
            rcases hlayoutU cell' hcell' hgen'.symm hlo hhi with hnone | hsome
            · rw [hlayU] at hnone
              simp only [rawLayout, hofflt, ↓reduceIte] at hnone
              cases hnone
            · exact hsome
          have hty : (ev.ty, ev.width) = (0, 1) := by
            have h1 := hlayoutcap
            rw [hlayU] at h1
            simp only [rawLayout, hofflt, ↓reduceIte] at h1
            exact (Option.some.inj h1).symm
          have hwidth1 : ev.width = 1 := congrArg Prod.snd hty
          have hcl : cellLabel u.ref cap = 0 := by
            unfold cellLabel
            rw [hcell']
            dsimp only
            rw [if_pos ⟨hgen'.symm, (by rw [hstateL]; intro hh; cases hh)⟩]
            exact hlabU
          have hhi' : ev.loc < cap.loc + cell'.size := hhi.trans_le (Nat.add_le_add_left hle cap.loc)
          refine Gabbro.Core.Goal.M1.Inout.allSteps_cons ⟨⟨husable1,
            Nat.lt_of_lt_of_le hhi' hbndU, cell', hcell', hlo, hhi', fun _ => hwr,
            hlayoutcap, fun _ => hexecU, by rw [hwidth1]; exact Nat.succ_le_of_lt hofflt⟩,
            fun _ => (by rw [hlab2, hcl]; rfl),
            fun cell2 hc2 hkk => (by rw [(hcellfact cap.loc cell2 hc2).2.2.2.2.1] at hkk; cases hkk),
            ⟨hevctx2, fun i hi => (by rw [hrf] at hi; cases hi),
              fun _ hk => hreadval hk⟩,
            ⟨cell', hcell', hlo, hlayoutcap, fun _ => hexecU, by rw [hwidth1]; exact Nat.one_pos,
            by rw [hwidth1]; exact Nat.succ_le_of_lt hofflt⟩,
            fun _ => (by rw [hlab2, hcl]; rfl),
            fun i hi => (by rw [hrf] at hi; cases hi), True.intro, Or.inl True.intro,
            True.intro, True.intro,
            fun hout1 cap2 hcap2 => (by simp only [Step.ctx] at hout1; rw [pOut_decl.1] at hout1; cases hout1),
            fun _ _ _ _ _ _ _ _ _ _ _ _ _ hd => (by rw [pOut_text.2.2.2.2] at hd; cases hd)⟩
            Gabbro.Core.Goal.M1.Inout.allSteps_nil
  · have hemit : CEv.emit (some (.env (.recv 0 m))) = [.recv 0 m] := rfl
    rw [hemit]
    exact Gabbro.Core.Goal.M1.Inout.allSteps_cons ⟨True.intro, True.intro, True.intro,
      True.intro, True.intro, True.intro, True.intro, True.intro, Or.inl True.intro,
      True.intro, True.intro, fun _ cap hcap => (by cases hcap),
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ hd => (by rw [pOut_text.2.2.2.2] at hd; cases hd)⟩
      Gabbro.Core.Goal.M1.Inout.allSteps_nil
  · have hemit : CEv.emit (some (.env (.flushDev 1 loc gen))) =
        [.flushDev 1 loc gen] := rfl
    rw [hemit]
    exact Gabbro.Core.Goal.M1.Inout.allSteps_cons ⟨True.intro, True.intro, True.intro,
      True.intro, True.intro, True.intro, True.intro, True.intro, Or.inl True.intro,
      True.intro, True.intro,
      fun hout1 cap hcap => (by simp only [Step.ctx] at hout1; rw [pOut_decl.1] at hout1; cases hout1),
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ hd => (by rw [pOut_text.2.2.2.2] at hd; cases hd)⟩
      Gabbro.Core.Goal.M1.Inout.allSteps_nil
  · have hemit : CEv.emit (some (.env (.preempt 1 0))) = [.preempt 1 0] := rfl
    rw [hemit]
    obtain ⟨-, -, -, -, hlocksf, -, hticketf, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
      hu.1
    exact Gabbro.Core.Goal.M1.Inout.allSteps_cons ⟨True.intro, True.intro, True.intro,
      True.intro, True.intro, True.intro, True.intro, out_decl_device_false 0,
      Or.inr rfl, True.intro,
      ⟨fun l r => (by rw [hlocksf l]; intro hh; cases hh), fun l => hticketf 0 l⟩,
      fun hout1 cap hcap => (by simp only [Step.ctx] at hout1; rw [pOut_decl.1] at hout1; cases hout1),
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ hd => (by rw [pOut_text.2.2.2.2] at hd; cases hd)⟩
      Gabbro.Core.Goal.M1.Inout.allSteps_nil
  · have hemit : CEv.emit (some (.env (.alloc 1 base size 0 .data pup 0
        (rawLayout size) false 0))) =
        [.alloc 1 base size 0 .data pup 0 (rawLayout size) false 0] := rfl
    rw [hemit]
    exact Gabbro.Core.Goal.M1.Inout.allSteps_cons ⟨⟨hover, hfreed, fun h => (by cases h),
      hsizepos, hbound, fun off ty w2 hoff hw2 => by
        simp only [rawLayout, hoff, ↓reduceIte] at hw2
        have h1w : w2 = 1 := congrArg Prod.snd (Option.some.inj hw2).symm
        exact ⟨by omega, by omega⟩,
      fun b2 n2 hd => (by rw [hdurf] at hd; cases hd)⟩, True.intro, True.intro,
      True.intro, True.intro, True.intro, True.intro, True.intro, Or.inl True.intro,
      True.intro, True.intro,
      fun hout1 cap hcap => (by simp only [Step.ctx] at hout1; rw [pOut_decl.1] at hout1; cases hout1),
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ hd => (by rw [pOut_text.2.2.2.2] at hd; cases hd)⟩
      Gabbro.Core.Goal.M1.Inout.allSteps_nil
  · have hemit : CEv.emit (some (.env (.grant 1 dd cap none 0))) =
        [.grant 1 dd cap none 0] := rfl
    rw [hemit]
    exact Gabbro.Core.Goal.M1.Inout.allSteps_cons ⟨husable, True.intro, True.intro,
      True.intro, True.intro, True.intro, True.intro,
      ⟨fun hd => (by
        have hdd : (Decl.ofText p_out).outside dd = false :=
          pOut_decl.2.1 dd hddne
        rw [hdd] at hd; cases hd), fun h1 => (by rw [pOut_decl.1] at h1; cases h1)⟩,
      Or.inl husable, True.intro, True.intro,
      fun hout1 cap2 hcap2 => (by simp only [Step.ctx] at hout1; rw [pOut_decl.1] at hout1; cases hout1),
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ hd => (by rw [pOut_text.2.2.2.2] at hd; cases hd)⟩
      Gabbro.Core.Goal.M1.Inout.allSteps_nil
  · have hemit : CEv.emit (some (.env (.share 1 dd cap 0))) =
        [.share 1 dd cap 0] := rfl
    rw [hemit]
    exact Gabbro.Core.Goal.M1.Inout.allSteps_cons ⟨husable, True.intro, True.intro,
      True.intro, True.intro, True.intro, True.intro,
      ⟨fun hd => (by
        have hdd : (Decl.ofText p_out).outside dd = false :=
          pOut_decl.2.1 dd hddne
        rw [hdd] at hd; cases hd), fun h1 => (by rw [pOut_decl.1] at h1; cases h1)⟩,
      Or.inl husable, husable, True.intro,
      fun hout1 cap2 hcap2 => (by simp only [Step.ctx] at hout1; rw [pOut_decl.1] at hout1; cases hout1),
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ hd => (by rw [pOut_text.2.2.2.2] at hd; cases hd)⟩
      Gabbro.Core.Goal.M1.Inout.allSteps_nil
  · have hemit : CEv.emit (some (.env .crash)) = [.crash] := rfl
    rw [hemit]
    exact Gabbro.Core.Goal.M1.Inout.allSteps_cons ⟨True.intro, True.intro, True.intro,
      True.intro, True.intro, True.intro, True.intro, True.intro, Or.inl True.intro,
      True.intro, True.intro, fun _ cap hcap => (by cases hcap),
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ hd => (by rw [pOut_text.2.2.2.2] at hd; cases hd)⟩
      Gabbro.Core.Goal.M1.Inout.allSteps_nil
  · have hemit : CEv.emit (some (.env (.writeBack l))) = [.writeBack l] := rfl
    rw [hemit]
    exact Gabbro.Core.Goal.M1.Inout.allSteps_cons ⟨True.intro, True.intro, True.intro,
      True.intro, True.intro, True.intro, True.intro, True.intro, Or.inl True.intro,
      True.intro, True.intro, fun _ cap hcap => (by cases hcap),
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ hd => (by rw [pOut_text.2.2.2.2] at hd; cases hd)⟩
      Gabbro.Core.Goal.M1.Inout.allSteps_nil
  · have hemit : CEv.emit (some (.spec 0 pc nn cell w sc ds)) =
        [.spec 0 pc nn cell w sc ds] := rfl
    rw [hemit]
    exact Gabbro.Core.Goal.M1.Inout.allSteps_cons ⟨True.intro, True.intro, True.intro,
      True.intro, True.intro, True.intro, True.intro, True.intro, Or.inl True.intro,
      True.intro, True.intro, fun _ cap hcap => (by cases hcap),
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ hd => (by rw [pOut_text.2.2.2.2] at hd; cases hd)⟩
      Gabbro.Core.Goal.M1.Inout.allSteps_nil
  · have hemit : CEv.emit (some (.noise cell w)) = [.noise cell w] := rfl
    rw [hemit]
    exact Gabbro.Core.Goal.M1.Inout.allSteps_cons ⟨True.intro, True.intro, True.intro,
      True.intro, True.intro, True.intro, True.intro, True.intro, Or.inl True.intro,
      True.intro, True.intro, fun _ cap hcap => (by cases hcap),
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ hd => (by rw [pOut_text.2.2.2.2] at hd; cases hd)⟩
      Gabbro.Core.Goal.M1.Inout.allSteps_nil

end Gabbro.Core.Goal.M1.Ac
