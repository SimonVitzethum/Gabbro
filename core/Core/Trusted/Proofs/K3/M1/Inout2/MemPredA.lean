module

public import Core.Trusted.Proofs.K3.M1.Inout2.MemAllStepsA
public import Core.Trusted.Proofs.Code.Faithful

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The combined per-step predicate of `p_mem` over machine A (assignment K3-W2b):
  memory safety, downward flow, cryptographic hygiene, faithfulness, typing, stores
  within label and reads-from, proved at the head step of every classified event
  from the invariant (the allocation's zero extent against the freed cells, the
  store and load through the held 512-word handle at offset `0` with value `7`, the
  load naming the write it reads), and trivially at the tick, touch and outside
  steps. The extractions below are the seven run predicates.
-/

/-- The combined per-step predicate for `p_mem`. -/
def MemStepPred (s : State) (r : Step) : Prop :=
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
   | .free _ via _ shp => via.write = true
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
   | _ => True)

/-- At every event of a `p_mem` step the combined predicate holds of its emitted
    steps. -/
theorem memStepPred_event {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} {e : Option CEv} {v : CSys} (hu : MemInv base u)
    (hstep : CStep (M.code txt) (M.decl txt) h u e v) :
    MemInv base v ∧ AllSteps u.ref (CEv.emit e) MemStepPred := by
  have hu0 := hu
  obtain ⟨hinv, hev, -⟩ := cstep_mem_class F hf hc hu hstep
  refine ⟨hinv, ?_⟩
  obtain ⟨href, -, -, -, -, -, -, -, -, -, -, hfreed, hcellInv⟩ := hu0
  have hcellProp := href.2.2.2.2.2.1
  have hdur := href.2.2.2.2.1
  rcases hev with ⟨d, cell, w, rfl, -⟩ | ⟨b, d, shp, cell, w, rfl, hpc, hb⟩ |
    ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ |
    ⟨b, g, d, cell, w, rfl, hpc, hcap⟩ | ⟨b, g, d, cell, w, rfl, hpc, hcap⟩ |
    ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pcs, ns, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ |
    ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨l, rfl⟩
  · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
        [.tick 0 d false, .touch 0 cell w] := rfl
    rw [hemit]
    exact allSteps_cons ⟨True.intro, True.intro, True.intro, True.intro, True.intro,
      True.intro, True.intro⟩ (allSteps_cons ⟨True.intro, True.intro, True.intro,
      True.intro, True.intro, True.intro, True.intro⟩ allSteps_nil)
  · have hemit : CEv.emit (some (.act 0 (some (.alloc 0 b 512 0 .data 0 d
        (fun _ => some (0, 1)) false shp)) false d cell w false)) =
        [.alloc 0 b 512 0 .data 0 d (fun _ => some (0, 1)) false shp, .tick 0 d false,
          .touch 0 cell w] := rfl
    rw [hemit]
    refine allSteps_cons ⟨?_, True.intro, True.intro, True.intro, True.intro,
      True.intro, True.intro⟩ (allSteps_cons ⟨True.intro, True.intro, True.intro,
      True.intro, True.intro, True.intro, True.intro⟩ (allSteps_cons ⟨True.intro,
      True.intro, True.intro, True.intro, True.intro, True.intro, True.intro⟩
      allSteps_nil))
    refine ⟨?_, ?_, ?_, by omega, hb, ?_, ?_⟩
    · intro b2 cell2 hc2 hne
      exact absurd (hfreed (Or.inr hpc) b2 cell2 hc2) hne
    · intro cell2 hc2
      exact hfreed (Or.inr hpc) b cell2 hc2
    · intro hexec
      cases hexec
    · intro off ty w2 hoff hly
      have hw3 : (0, 1) = (ty, w2) := Option.some.inj hly
      have h1w : 1 = w2 := congrArg Prod.snd hw3
      omega
    · intro b2 n2 hd
      rw [hdur] at hd
      cases hd
  · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
        [.tick 0 d false, .touch 0 cell w] := rfl
    rw [hemit]
    exact allSteps_cons ⟨True.intro, True.intro, True.intro, True.intro, True.intro,
      True.intro, True.intro⟩ (allSteps_cons ⟨True.intro, True.intro, True.intro,
      True.intro, True.intro, True.intro, True.intro⟩ allSteps_nil)
  · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
        [.tick 0 d false, .touch 0 cell w] := rfl
    rw [hemit]
    exact allSteps_cons ⟨True.intro, True.intro, True.intro, True.intro, True.intro,
      True.intro, True.intro⟩ (allSteps_cons ⟨True.intro, True.intro, True.intro,
      True.intro, True.intro, True.intro, True.intro⟩ allSteps_nil)
  · have hemit : CEv.emit (some (.act 0 (some (.access 0 ⟨b, g, true⟩
        ⟨0, .write, b, .sc, 7, none, 1, 0, 0⟩ none d)) true d cell w false)) =
        [.access 0 ⟨b, g, true⟩ ⟨0, .write, b, .sc, 7, none, 1, 0, 0⟩ none d,
          .tick 0 d false, .touch 0 cell w] := rfl
    rw [hemit]
    have hsucc1 : ∃ b g, (u.ctl 0).cap 1 = ⟨b, g, true⟩ ∧
        (∃ cell, u.ref.cells b = some cell ∧ cell.state = .live ∧ cell.gen = g ∧
          cell.size = 512) ∧
        (⟨b, g, true⟩ : Cap) ∈ u.ref.held 0 ∧ b + 512 ≤ 2 ^ 64 ∧
        (base + 7 ≤ (u.ctl 0).pc → u.ref.word b = 7) := by
      rcases hcellInv.2 (by omega) with hs | hf
      · obtain ⟨b', g', hcap1', hcellb', hheld', hb512', -, -, -, hword7', -⟩ := hs
        exact ⟨b', g', hcap1', hcellb', hheld', hb512', hword7'⟩
      · exfalso
        rw [hcap] at hf
        cases hf.1
    obtain ⟨b2, g2, hcap2, ⟨cellb, hcellsb, hstateb, hgenb, hsizeb⟩, hheld, hb512,
      hword7⟩ := hsucc1
    have hbb : b = b2 := (congrArg Cap.loc (hcap2.symm.trans hcap)).symm
    have hgg : g = g2 := (congrArg Cap.gen (hcap2.symm.trans hcap)).symm
    subst hbb
    subst hgg
    obtain ⟨hsize6, -, hlabel6, hkind6, -, hlayout6, hexec6, -, -⟩ :=
      hcellProp b cellb hcellsb
    have husable : Usable u.ref 0 ⟨b, g, true⟩ :=
      ⟨hheld, cellb, hcellsb, hstateb, hgenb.symm⟩
    have hloc : b < 2 ^ 64 :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (show (0 : Nat) < 512 by omega)) hb512
    have hlayout : cellb.layout (b - b) = some (0, 1) := by rw [hlayout6]
    have hflow : (0 : Nat) &&& ((u.ref.cells b).elim 0 Cell.label) = 0 := by
      rw [hcellsb]
      show (0 : Nat) &&& cellb.label = 0
      rw [hlabel6]
      rfl
    refine allSteps_cons ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ (allSteps_cons ⟨True.intro,
      True.intro, True.intro, True.intro, True.intro, True.intro, True.intro⟩
      (allSteps_cons ⟨True.intro, True.intro, True.intro, True.intro, True.intro,
      True.intro, True.intro⟩ allSteps_nil))
    · refine ⟨husable, hloc, cellb, hcellsb, Nat.le_refl b, ?_, fun _ => rfl, hlayout,
        fun _ => hexec6, ?_⟩
      · show b < b + cellb.size
        rw [hsizeb]
        exact Nat.lt_add_of_pos_right (show (0 : Nat) < 512 by omega)
      · show b - b + 1 ≤ cellb.size
        rw [hsizeb]
        simp only [Nat.sub_self]
        exact Nat.succ_le_of_lt (show (0 : Nat) < 512 by omega)
    · intro _
      have hcellLabel : cellLabel u.ref ⟨b, g, true⟩ = (u.ref.cells b).elim 0 Cell.label := by
        unfold cellLabel
        rw [hcellsb]
        dsimp only
        rw [if_pos ⟨hgenb, by rw [hstateb]; decide⟩]
        rfl
      rw [hcellLabel]
      exact hflow
    · intro cell2 hc2 hkind
      rw [(hcellProp b cell2 hc2).2.2.2.1] at hkind
      cases hkind
    · refine ⟨rfl, ?_, ?_⟩
      · intro i hi
        cases hi
      · intro _ hk
        cases hk
    · exact ⟨cellb, hcellsb, Nat.le_refl b, hlayout, fun _ => hexec6, by show (0 : Nat) < 1; omega, by show b - b + 1 ≤ cellb.size; simp only [hsizeb, Nat.sub_self]; exact Nat.succ_le_succ (Nat.zero_le 511)⟩
    · intro _
      have hcellLabel2 : cellLabel u.ref ⟨b, g, true⟩ = (u.ref.cells b).elim 0 Cell.label := by
        unfold cellLabel
        rw [hcellsb]
        dsimp only
        rw [if_pos ⟨hgenb, by rw [hstateb]; decide⟩]
        rfl
      rw [hcellLabel2]
      exact hflow
    · intro i hi
      cases hi
  · have hemit : CEv.emit (some (.act 0 (some (.access 0 ⟨b, g, true⟩
        ⟨0, .read, b, .sc, 7, readsFrom u.ref b, 1, 0, 0⟩ none d)) true d cell w false)) =
        [.access 0 ⟨b, g, true⟩ ⟨0, .read, b, .sc, 7, readsFrom u.ref b, 1, 0, 0⟩ none d,
          .tick 0 d false, .touch 0 cell w] := rfl
    rw [hemit]
    have hsucc1 : ∃ b g, (u.ctl 0).cap 1 = ⟨b, g, true⟩ ∧
        (∃ cell, u.ref.cells b = some cell ∧ cell.state = .live ∧ cell.gen = g ∧
          cell.size = 512) ∧
        (⟨b, g, true⟩ : Cap) ∈ u.ref.held 0 ∧ b + 512 ≤ 2 ^ 64 ∧
        (base + 7 ≤ (u.ctl 0).pc → u.ref.word b = 7) := by
      rcases hcellInv.2 (by omega) with hs | hf
      · obtain ⟨b', g', hcap1', hcellb', hheld', hb512', -, -, -, hword7', -⟩ := hs
        exact ⟨b', g', hcap1', hcellb', hheld', hb512', hword7'⟩
      · exfalso
        rw [hcap] at hf
        cases hf.1
    obtain ⟨b2, g2, hcap2, ⟨cellb, hcellsb, hstateb, hgenb, hsizeb⟩, hheld, hb512,
      hword7⟩ := hsucc1
    have hbb : b = b2 := (congrArg Cap.loc (hcap2.symm.trans hcap)).symm
    have hgg : g = g2 := (congrArg Cap.gen (hcap2.symm.trans hcap)).symm
    subst hbb
    subst hgg
    obtain ⟨hsize6, -, hlabel6, hkind6, -, hlayout6, hexec6, -, -⟩ :=
      hcellProp b cellb hcellsb
    have husable : Usable u.ref 0 ⟨b, g, true⟩ :=
      ⟨hheld, cellb, hcellsb, hstateb, hgenb.symm⟩
    have hloc : b < 2 ^ 64 :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (show (0 : Nat) < 512 by omega)) hb512
    have hlayout : cellb.layout (b - b) = some (0, 1) := by rw [hlayout6]
    refine allSteps_cons ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ (allSteps_cons ⟨True.intro,
      True.intro, True.intro, True.intro, True.intro, True.intro, True.intro⟩
      (allSteps_cons ⟨True.intro, True.intro, True.intro, True.intro, True.intro,
      True.intro, True.intro⟩ allSteps_nil))
    · refine ⟨husable, hloc, cellb, hcellsb, Nat.le_refl b, ?_, fun _ => rfl, hlayout,
        fun _ => hexec6, ?_⟩
      · show b < b + cellb.size
        rw [hsizeb]
        exact Nat.lt_add_of_pos_right (show (0 : Nat) < 512 by omega)
      · show b - b + 1 ≤ cellb.size
        rw [hsizeb]
        simp only [Nat.sub_self]
        exact Nat.succ_le_of_lt (show (0 : Nat) < 512 by omega)
    · intro hk
      cases hk
    · intro cell2 hc2 hkind
      rw [(hcellProp b cell2 hc2).2.2.2.1] at hkind
      cases hkind
    · exact faithfulAt_read (s := u.ref) (c := 0) (cap := ⟨b, g, true⟩) (kind := .read)
        (l := b) (order := .sc) (v := 7) (width := 1) (ty := 0) (lb := 0) (a := none)
        (d := d) (fun _ => (hword7 (by omega)).symm)
    · exact ⟨cellb, hcellsb, Nat.le_refl b, hlayout, fun _ => hexec6, by show (0 : Nat) < 1; omega, by show b - b + 1 ≤ cellb.size; simp only [hsizeb, Nat.sub_self]; exact Nat.succ_le_succ (Nat.zero_le 511)⟩
    · intro hk
      cases hk
    · intro i hi
      obtain ⟨w2, hw2, hwr2, hloc2, hval2⟩ := readsFrom_spec hi
      exact ⟨w2, hw2, hwr2, hloc2,
        fun _ => (hword7 (by omega)).symm.trans hval2.symm⟩
  · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
        [.tick 0 d false, .touch 0 cell w] := rfl
    rw [hemit]
    exact allSteps_cons ⟨True.intro, True.intro, True.intro, True.intro, True.intro,
      True.intro, True.intro⟩ (allSteps_cons ⟨True.intro, True.intro, True.intro,
      True.intro, True.intro, True.intro, True.intro⟩ allSteps_nil)
  · have hemit : CEv.emit (some (.act 0 (some (.send 0 ⟨512, 0, 512⟩ 0 false none))
        true d cell w false)) =
        [.send 0 ⟨512, 0, 512⟩ 0 false none, .tick 0 d false, .touch 0 cell w] := rfl
    rw [hemit]
    refine allSteps_cons ⟨True.intro, ?_, True.intro, True.intro, True.intro,
      True.intro, True.intro⟩ (allSteps_cons ⟨True.intro, True.intro, True.intro,
      True.intro, True.intro, True.intro, True.intro⟩ (allSteps_cons ⟨True.intro,
      True.intro, True.intro, True.intro, True.intro, True.intro, True.intro⟩
      allSteps_nil))
    show (0 : Nat) &&& 0 = 0
    rfl
  · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
        [.tick 0 d false, .touch 0 cell w] := rfl
    rw [hemit]
    exact allSteps_cons ⟨True.intro, True.intro, True.intro, True.intro, True.intro,
      True.intro, True.intro⟩ (allSteps_cons ⟨True.intro, True.intro, True.intro,
      True.intro, True.intro, True.intro, True.intro⟩ allSteps_nil)
  · have hemit : CEv.emit (some (.env (.recv 0 m))) = [.recv 0 m] := rfl
    rw [hemit]
    exact allSteps_cons ⟨True.intro, True.intro, True.intro, True.intro, True.intro,
      True.intro, True.intro⟩ allSteps_nil
  · have hemit : CEv.emit (some (.env .crash)) = [.crash] := rfl
    rw [hemit]
    exact allSteps_cons ⟨True.intro, True.intro, True.intro, True.intro, True.intro,
      True.intro, True.intro⟩ allSteps_nil
  · have hemit : CEv.emit (some (.env (.writeBack l))) = [.writeBack l] := rfl
    rw [hemit]
    exact allSteps_cons ⟨True.intro, True.intro, True.intro, True.intro, True.intro,
      True.intro, True.intro⟩ allSteps_nil
  · have hemit : CEv.emit (some (.spec 0 pcs ns cell w sc ds)) =
        [.spec 0 pcs ns cell w sc ds] := rfl
    rw [hemit]
    exact allSteps_cons ⟨True.intro, True.intro, True.intro, True.intro, True.intro,
      True.intro, True.intro⟩ allSteps_nil
  · have hemit : CEv.emit (some (.noise cell w)) = [.noise cell w] := rfl
    rw [hemit]
    exact allSteps_cons ⟨True.intro, True.intro, True.intro, True.intro, True.intro,
      True.intro, True.intro⟩ allSteps_nil
  · have hemit : CEv.emit (some (.act 0 (some (.allocFail 0 512 0 .data 0 d
        (fun _ => some (0, 1)) false)) false d cell w false)) =
        [.allocFail 0 512 0 .data 0 d (fun _ => some (0, 1)) false, .tick 0 d false,
          .touch 0 cell w] := rfl
    rw [hemit]
    exact allSteps_cons ⟨True.intro, True.intro, True.intro, True.intro, True.intro,
      True.intro, True.intro⟩ (allSteps_cons ⟨True.intro, True.intro, True.intro,
      True.intro, True.intro, True.intro, True.intro⟩ (allSteps_cons ⟨True.intro,
      True.intro, True.intro, True.intro, True.intro, True.intro, True.intro⟩
      allSteps_nil))
  · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
        [.tick 0 d false, .touch 0 cell w] := rfl
    rw [hemit]
    exact allSteps_cons ⟨True.intro, True.intro, True.intro, True.intro, True.intro,
      True.intro, True.intro⟩ (allSteps_cons ⟨True.intro, True.intro, True.intro,
      True.intro, True.intro, True.intro, True.intro⟩ allSteps_nil)
  · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
        [.tick 0 d false, .touch 0 cell w] := rfl
    rw [hemit]
    exact allSteps_cons ⟨True.intro, True.intro, True.intro, True.intro, True.intro,
      True.intro, True.intro⟩ (allSteps_cons ⟨True.intro, True.intro, True.intro,
      True.intro, True.intro, True.intro, True.intro⟩ allSteps_nil)

  · exfalso
    cases hstep with
    | env hout =>
      simp only [OutsideStep] at hout
      obtain ⟨c, via, ev, hm, -⟩ := hout.2
      have hpend : u.ref.devPending = [] := href.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      rw [hpend] at hm
      cases hm

/-- The combined predicate on the emitted run of a `p_mem` run from its start. -/

theorem memStepPred_allSteps {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (M.step txt h) (M.init txt) es u) :
    AllSteps (M.start txt) (emitted CEv.emit es) MemStepPred :=
  (allSteps_reaches_mem F hf hc (memStepPred_event F hf hc) (memInv_init F) hr).2

/-- Memory safety of a `p_mem` run. -/
theorem memorySafe_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (M.step txt h) (M.init txt) es u) :
    MemorySafe (M.start txt) (emitted CEv.emit es) :=
  fun k st hk => (memStepPred_allSteps F hf hc hr k st hk).1

/-- No downward flow in a `p_mem` run. -/
theorem noDownFlow_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (M.step txt h) (M.init txt) es u) :
    NoDownFlow (M.start txt) (emitted CEv.emit es) :=
  fun k st hk => (memStepPred_allSteps F hf hc hr k st hk).2.1

/-- Cryptographic hygiene at each step of a `p_mem` run. -/
theorem cryptoHygienicAt_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (M.step txt h) (M.init txt) es u) :
    AllSteps (M.start txt) (emitted CEv.emit es) cryptoHygienicAt :=
  fun k st hk => (memStepPred_allSteps F hf hc hr k st hk).2.2.1

/-- Faithfulness of a `p_mem` run. -/
theorem faithful_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (M.step txt h) (M.init txt) es u) :
    Faithful (M.start txt) (emitted CEv.emit es) :=
  fun k st hk => (memStepPred_allSteps F hf hc hr k st hk).2.2.2.1

/-- Typing of a `p_mem` run. -/
theorem typed_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (M.step txt h) (M.init txt) es u) :
    TypedRun (M.start txt) (emitted CEv.emit es) :=
  fun k st hk => (memStepPred_allSteps F hf hc hr k st hk).2.2.2.2.1

/-- Stores of a `p_mem` run stay within the label of their cell. -/
theorem storesWithinLabel_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (M.step txt h) (M.init txt) es u) :
    StoresWithinLabelRun (M.start txt) (emitted CEv.emit es) :=
  fun k st hk => (memStepPred_allSteps F hf hc hr k st hk).2.2.2.2.2.1

/-- Reads of a `p_mem` run are from real writes. -/
theorem readsFromReal_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (M.step txt h) (M.init txt) es u) :
    ReadsFromRealRun (M.start txt) (emitted CEv.emit es) :=
  fun k st hk => (memStepPred_allSteps F hf hc hr k st hk).2.2.2.2.2.2

end Gabbro.Core.Goal.M1.Inout
