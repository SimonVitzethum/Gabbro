module

public import Core.Trusted.Proofs.K3.M1.F1.FamB2.DetCourseEqB
public import Core.Trusted.Proofs.K3.M1.F1.FamB.LegsB

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB2

open Gabbro.Core.Ref
open Gabbro.Core.Goal.M1.FamB
open Gabbro.Core.Axiomatic

/-!
  Determinism over machine B for a family program (assignment K3-W1d, part 1): an
  input-agreement premise aligns the blanked courses, and the patterned courses are then
  prefix-related (`prefix_of_patternFrom`); both courses are empty when a run is complete,
  because a complete family run would need an ending or a preemption, and neither occurs.
-/

/-- Determinism over B for a family program. -/
theorem deterministicRunsB_f1 {M : CodeModel} {p : String} {head lbl ch : Nat}
    {qlab : Nat → Nat}
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false)
    (hlabel : ∀ q, labelOfText p q = qlab q) {h : Hw} (hcpu : h.cpuFaults = false) :
    DeterministicRuns (M.execsB p h) (M.decl p).outside := by
  intro x y hx hy n hpre
  obtain ⟨θ0, hθ0inj, hagree0⟩ := hpre
  obtain ⟨evx, hevx, hthx, hpatx, hncx, hrenx, hcoursex, hviewx, hvbackx, hnoendx,
    hnoprex⟩ := f1_course_eq hInstr hentry hout hlabel hcpu hx
  obtain ⟨evy, hevy, hthy, hpaty, hncy, hreny, hcoursey, hviewy, hvbacky, hnoendy,
    hnoprey⟩ := f1_course_eq hInstr hentry hout hlabel hcpu hy
  have hpre0 := hagree0 0 _ _ (hvbackx n) (hvbacky n)
  rw [map_blanksMap_renamed] at hpre0
  have hnil : ∀ {z : Execution} {evz : List (Nat × Ev)}, z.EventsOf 0 evz →
      Thread z (M.code p) h 0 (TCtl.init (M.code p) 0) evz →
      z.Complete (M.decl p).outside →
      (∀ i c shp, z.event i ≠ some (.endCtx c shp)) →
      (∀ i c₀ c hs shp, z.event i ≠ some (.preempt c₀ c hs shp)) →
      courseSeg evz n = [] := by
    intro z evz hevz hthz hcompz hnoendz hnoprez
    cases hcs : courseSeg evz n with
    | nil => rfl
    | cons e rest =>
      have he : e ∈ courseSeg evz n := by
        rw [hcs]
        exact List.mem_cons_self
      have hex : ∃ q ∈ segPairs evz n, courseEv q.2 = some e := by
        simpa only [courseSeg, List.mem_filterMap] using he
      obtain ⟨q, hqseg, hce⟩ := hex
      obtain ⟨i, e0⟩ := q
      have hevev : (i, e0) ∈ evz := (mem_segPairs.mp hqseg).1
      have hev : z.event i = some e0 := (hevz.2.1 (i, e0) hevev).1
      have hall := thread_f1_class hInstr hentry hcpu hthz (f1BInv_init hentry 0) (i, e0) hevev
      have hne : e0 ≠ .crash :=
        fun hcon => (mem_segPairs.mp hqseg).2.1 (congrArg Ev.ctorIdx hcon)
      have hacted : ∀ {e1 : Ev}, z.event i = some e1 → e1.ctx = 0 → e1.ofHw = false →
          ∃ j shp, z.event j = some (.endCtx 0 shp) ∨ ∃ c0 hs shp, z.event j = some (.preempt c0 0 hs shp) :=
        fun hi2 hctx hof => hcompz 0 (hout 0) ⟨i, _, hi2, hctx, hof⟩
      rcases hall with rfl | ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl⟩ | rfl |
        ⟨pc, n0, cell, w, sc, ds, rfl, -⟩
      · obtain ⟨j, shp, hj⟩ := hacted hev rfl rfl
        rcases hj with hj | ⟨c0, hs, shp2, hj⟩
        · exact (hnoendz j 0 shp hj).elim
        · exact (hnoprez j c0 0 hs shp2 hj).elim
      · obtain ⟨j, shp, hj⟩ := hacted hev rfl rfl
        rcases hj with hj | ⟨c0, hs, shp2, hj⟩
        · exact (hnoendz j 0 shp hj).elim
        · exact (hnoprez j c0 0 hs shp2 hj).elim
      · rw [courseEv_touch] at hce
        cases hce
      · obtain ⟨j, shp, hj⟩ := hacted hev rfl rfl
        rcases hj with hj | ⟨c0, hs, shp2, hj⟩
        · exact (hnoendz j 0 shp hj).elim
        · exact (hnoprez j c0 0 hs shp2 hj).elim
      · exact (hne rfl).elim
      · rw [courseEv_spec] at hce
        cases hce
  refine ⟨id, ⟨fun _ _ h => h, ?_⟩, ?_⟩
  · intro c vs vs' hvx hvy
    rw [hviewx c n vs hvx, hviewy c n vs' hvy]
    by_cases hc0 : c = 0
    · subst hc0
      simp only [↓reduceIte]
      rw [map_blanksMap_renamed]
      exact hpre0
    · rw [if_neg hc0, if_neg hc0]
      simp only [List.map_nil]
      exact Or.inl List.nil_prefix
  · intro c es es' hcx hcy
    have hmx : (courseSeg evx n).map (Ev.renamed id) = courseSeg evx n := by
      have hcong : (courseSeg evx n).map (Ev.renamed id) = (courseSeg evx n).map id :=
        List.map_congr_left (fun e he => hrenx n e he)
      rw [hcong, List.map_id]
    have hmy : (courseSeg evy n).map (Ev.renamed id) = courseSeg evy n := by
      have hcong : (courseSeg evy n).map (Ev.renamed id) = (courseSeg evy n).map id :=
        List.map_congr_left (fun e he => hreny n e he)
      rw [hcong, List.map_id]
    refine ⟨?_, ?_⟩
    · rw [hcoursex c n es hcx, hcoursey c n es' hcy]
      by_cases hc0 : c = 0
      · subst hc0
        simp only [↓reduceIte]
        rw [hmx]
        exact prefix_of_patternFrom (hpatx n) (hpaty n) (hncx n) (hncy n) hpre0
      · rw [if_neg hc0, if_neg hc0]
        exact Or.inl List.nil_prefix
    · intro hcompx hcompy _ _
      rw [hcoursex c n es hcx, hcoursey c n es' hcy]
      by_cases hc0 : c = 0
      · subst hc0
        simp only [↓reduceIte]
        rw [hmx, hnil hevx hthx hcompx hnoendx hnoprex, hnil hevy hthy hcompy hnoendy
          hnoprey]
      · rw [if_neg hc0, if_neg hc0]
        rfl

/-- The determinism leg over B (LegsGoal:58-59, B part) at `p_det`. -/
theorem k3m1_pDet_deterministicB {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (_hrows : M.rowsHold p_det h)
    (_hdet : (M.decl p_det).deterministic = true) (hc : h.cpuFaults = false) :
    DeterministicRuns (M.execsB p_det h) (M.decl p_det).outside := by
  obtain ⟨ho, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hlab⟩ := pDet_declF1
  refine deterministicRunsB_f1 (head := 4) (lbl := 0) (ch := 0) (qlab := fun _ => 0)
    (fun pc i hi => pDet_instr_cases hE hi) (pDet_entry hE) ho (fun q => hlab q) hc

/-- The determinism leg over A (LegsGoal:58-59, A part) at `p_det`: determinism over B
    restricts to A runs by the A-to-B bridge. -/
theorem k3m1_pDet_deterministicA {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (hrows : M.rowsHold p_det h)
    (hdet : (M.decl p_det).deterministic = true) (hc : h.cpuFaults = false) :
    DeterministicRuns (M.execsA p_det h) (M.decl p_det).outside := by
  intro x y hx hy n hpre
  exact k3m1_pDet_deterministicB hE hrows hdet hc x y
    (k3m1_pDet_execsAB hE hrows hx) (k3m1_pDet_execsAB hE hrows hy) n hpre

end Gabbro.Core.Goal.M1.FamB2
