module

public import Core.Trusted.Proofs.Ideal.Own.WholeA
public import Core.Trusted.Goal.Statement

/-
  The refinement of machine A follows from the guarantees (`refinesA_accepted`): the leg of the goal is no demand of
  its own. The premises are legs of the goal, and rows 7, 27 and 30, which every accepted text selects.
-/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref Gabbro.Core.IdealRun

theorem path_reaches {code : Code} {decl : Decl} {hw : Hw} {u v : CSys} {tr : List (CSys × Option (CEv × Bool))}
    (hp : Path (implOf code decl hw) u tr v) : ∃ w, ReachesBy (CStep code decl hw) u (eventsOf tr) w := by
  refine path_ind (M := implOf code decl hw) (P := fun u tr => ∃ w, ReachesBy (CStep code decl hw) u (eventsOf tr) w)
    (fun s => ⟨s, .refl s⟩) ?_ hp
  intro (s : CSys) l (u : CSys) tr h1 ⟨w, ih⟩
  obtain ⟨e, hs, rfl⟩ := h1
  refine ⟨w, ?_⟩
  have h2 : (e.map fun x => (x, readsOthers code s x)).map Prod.fst = e := by cases e <;> rfl
  change ReachesBy _ s ((e.map fun x => (x, readsOthers code s x)).map Prod.fst :: eventsOf tr) w
  rw [h2]
  exact .cons e hs ih

/-- **The refinement from the guarantees, on A.** Where every run within the envelope is memory-safe and its cells do
    not overlap, every such run has whole units. -/
theorem refinesA_of_safe {M : CodeModel} {p : String} {h : Hw} (h27 : h.noRestore = true)
    (h30 : h.noPartialReset = true) {u : CSys} (hs : u.ref.held = fun _ => []) (hd : u.ref.devPending = [])
    (hg : ∀ {es v}, ReachesBy (M.step p h) u es v → WithinEnvelope (M.decl p) es →
      MemorySafe u.ref (emitted CEv.emit es) ∧ DisjointRun u.ref (emitted CEv.emit es)) : M.RefinesA p h u := by
  intro tr t hp henv
  obtain ⟨w, hr⟩ := path_reaches (code := M.code p) (decl := M.decl p) (hw := h) hp
  obtain ⟨h1, h2⟩ := hg hr henv
  exact whole_of_safe h27 h30 hp (Holders.start hs hd) h1 h2

theorem rows_whole {M : CodeModel} {p : String} {h : Hw} (h7 : 7 ∈ M.rowsOf p) (h27 : 27 ∈ M.rowsOf p)
    (h30 : 30 ∈ M.rowsOf p) (hh : M.rowsHold p h) :
    h.cpuFaults = false ∧ h.noRestore = true ∧ h.noPartialReset = true :=
  ⟨hh.1 7 h7, hh.1 27 h27, hh.1 30 h30⟩

/-- The leg of the goal that machine A refines the ideal run, from the canonical start and from every free one, out of
    the legs that give the guarantees and the rows every accepted text selects. -/
theorem refinesA_accepted {M : CodeModel} (h7 : ∀ p, M.accepts p → 7 ∈ M.rowsOf p)
    (h27 : ∀ p, M.accepts p → 27 ∈ M.rowsOf p) (h30 : ∀ p, M.accepts p → 30 ∈ M.rowsOf p)
    (hg : ∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false → ∀ {es u}, ReachesBy (M.step p h) (M.init p) es u →
      WithinEnvelope (M.decl p) es → M.AGuarantees p h es)
    (hf : ∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false →
      ∀ (s : State) (ctl : Ctx → Ctl) (ua : Nat → Nat), AdmissibleStart s → s.dom = M.initDom p →
        s.durRegion = durableOfText p → AdmissibleCtl (M.code p) ctl → ∀ {es u},
          ReachesBy (M.step p h) ⟨s, ctl, ua, []⟩ es u → WithinEnvelope (M.decl p) es →
          M.AGuaranteesFrom p h s es) :
    ∀ p h, M.accepts p → M.rowsHold p h → M.RefinesA p h (M.init p) ∧
      ∀ (s : State) (ctl : Ctx → Ctl) (ua : Nat → Nat), AdmissibleStart s → s.dom = M.initDom p →
        s.durRegion = durableOfText p → AdmissibleCtl (M.code p) ctl → M.RefinesA p h ⟨s, ctl, ua, []⟩ := by
  intro p h ha hh
  obtain ⟨hc, hr, hn⟩ := rows_whole (h7 p ha) (h27 p ha) (h30 p ha) hh
  refine ⟨refinesA_of_safe hr hn rfl rfl fun h1 h2 => ?_, fun s ctl ua hs hd hdur hctl =>
    refinesA_of_safe hr hn hs.2.2.1 (by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
        -, -, -, -, h1, -⟩ := hs
      exact h1) fun h1 h2 => ?_⟩
  · have h3 := hg p h ha hh hc h1 h2
    exact ⟨h3.1.memorySafe, h3.2.1.disjoint⟩
  · have h3 := hf p h ha hh hc s ctl ua hs hd hdur hctl h1 h2
    exact ⟨h3.1.memorySafe, h3.2.1.disjoint⟩

end Gabbro.Core.Goal
