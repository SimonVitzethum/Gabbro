module

public import Core.Lang.M0a.Proofs.Goal.Static
public import Core.Lang.M0a.Proofs.Port.OnA
public import Core.Lang.M0a.Proofs.Port.OnB
public import Core.Trusted.Goal.Statement

/-
  Portability (`goal_portable`): on two hardware choices that hold the rows of a text and agree on confinement, faults,
  crashes and page size, every context of the text does the same, on machine A and on machine B.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Axiomatic Gabbro.Core.Goal

variable (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t)
    (he : ∀ t, M.elaborate t = elaborateText t ∧ M.pool t = none)
include ha

include he in
/-- Hardware that holds the rows of a text of the stage keeps still. -/
theorem model_stillHw {p : String} {h : Hw} (hp : M.accepts p) (hh : M.rowsHold p h) : Port.StillHw h where
  cpu := hh.1 7 (goal_row7 M ha p hp)
  mca := hh.1 9 (goal_row M ha (mem_named (by omega)) p hp)
  dma := hh.1 13 (goal_row M ha (mem_named (by omega)) p hp)
  image := hh.1 18 (goal_row18 M ha p hp)
  flush := hh.1 21 (goal_row M ha (mem_named (by omega)) p hp)
  signals := hh.1 22 (goal_row M ha (mem_named (by omega)) p hp)
  undeclared := hh.1 24 (goal_row24 M ha p hp)
  quiet := hh.1 56 (goal_row M ha (mem_named (by omega)) p hp)
  resident := hh.1 25 (goal_row25 M ha p hp)
  physical := hh.1 26 (goal_row26 M ha p hp)
  restore := hh.1 27 (goal_row27 M ha p hp)
  stable := hh.1 29 (goal_row29 M ha p hp)
  reset := hh.1 30 (goal_row30 M ha p hp)
  zeroes := hh.1 31 (goal_row31 M ha p hp)
  pool := hh.2.2.2.2.2.2.trans (he p).2

theorem model_noFaults {p : String} {h : Hw} (hp : M.accepts p) (hh : M.rowsHold p h) : h.faults = false :=
  hh.1 3 (goal_row M ha (mem_named (by omega)) p hp)

include he

/-- Portability on machine A. -/
theorem portableA {p : String} {h h' : Hw} (hp : M.accepts p) (W : Port.SameWorld h h') :
    ∀ x, M.execsA p h x → ∃ y, M.execsA p h' y ∧ SameThreads Ev.untimed x y := by
  rintro _ ⟨es, u, h1, rfl⟩
  obtain ⟨_, _, _, _, _, hc⟩ := model_headed M ha hp
  obtain ⟨es', u', h2, h3⟩ := Port.port_run W (fun _ _ h => (model_ordered M ha hp).form M he h) hc.random h1
    (Port.ButClock.refl _) rfl (evs := []) (evs' := []) fun _ => rfl
  exact ⟨_, ⟨es', u', h2, rfl⟩, Port.sameThreads_ofList h3⟩

/-- Portability on machine B. -/
theorem portableB {p : String} {h h' : Hw} (hp : M.accepts p) (hh : M.rowsHold p h) (W : Port.SameWorld h h') :
    ∀ x, M.execsB p h x → ∃ y, M.execsB p h' y ∧ SameThreads Ev.untimed x y := by
  rintro x ⟨X, k1, k2, -, k3, -, k4, -, k5, k6⟩
  obtain ⟨_, _, _, _, _, hc⟩ := model_headed M ha hp
  obtain ⟨y, f, g, P, Y⟩ := Port.port_execution W (model_noFaults M ha hp hh)
      (fun _ _ h => (model_ordered M ha hp).form M he h)
    hc.device (k1.trans hc.durable) X
  refine ⟨y, ⟨Y, P.dury.trans hc.durable.symm, fun i c m he => k2 _ c m (P.recv_of he),
    fun _ i c m _ hr => (hr (hc.random _)).elim, fun i a e au d he ho => ?_, fun i l v he => (P.simple' _ _ he).elim,
    fun i c b s gn o l kd pu d ly shp he => ?_, fun i c b s gn o l kd pu d ly shp ct he => (P.simple' _ _ he).elim,
    fun i c d a au shp he => ?_, fun i c d a shp he => ?_⟩, Port.sameThreads_ported P⟩
  · obtain ⟨e₀, d₀, h1, -, rfl⟩ := P.read he
    exact k3 _ _ e₀ _ _ h1 ho
  · obtain ⟨d', h1⟩ := P.alloc_of he
    exact k4 _ _ _ _ _ _ _ _ _ _ _ _ h1
  · obtain ⟨_, h1, h2⟩ := P.of he
    cases h2
    exact k5 _ _ _ _ _ _ h1
  · obtain ⟨_, h1, h2⟩ := P.of he
    cases h2
    exact k6 _ _ _ _ _ h1

/-- Portability, as in the goal. -/
theorem goal_portable :
    ∀ p h h', M.accepts p → M.rowsHold p h → M.rowsHold p h' → h.confined = h'.confined → h.hash = h'.hash → h.mac =
      h'.mac → h.keyOf = h'.keyOf →
      h.faults = h'.faults → h.cpuFaults = h'.cpuFaults → h.crashes = h'.crashes → h.pageWords = h'.pageWords →
        Code.ClockFree (M.code p) →
      (∀ x, M.execsA p h x → ∃ y, M.execsA p h' y ∧ SameThreads Ev.untimed x y) ∧
      ((h'.mca = true → h.mca = true) → ∀ x, M.execsB p h x → ∃ y, M.execsB p h' y ∧ SameThreads Ev.untimed x y) := by
  intro p h h' hp hh hh' h1 _ _ _ h2 _ h3 h4 _
  have W : Port.SameWorld h h' := ⟨model_stillHw M ha he hp hh, model_stillHw M ha he hp hh',
    h1, h2, h3, h4⟩
  exact ⟨portableA M ha he hp W, fun _ => portableB M ha he hp hh W⟩

end Gabbro.Core.Lang.M0a
