module

public import Core.Trusted.Proofs.K3.M1.Inout2.MemContinuesA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Progress over machine A for `p_mem` (assignment K3-W2b): on a fair infinite
  run, context `0` synchronises (sends) within nine of its own acts after the
  last fault, glitch and crash; between its acts only receives, transient runs
  and noise occur and none of them changes its address, and its acts advance the
  address one body line on (the jump back to the send), so at most nine further
  acts reach a send from any address.
-/

/-- An acting step from an invariant state of `p_mem` is the instruction at its
    address, with its visibility. -/
theorem act_form_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : MemInv base u) {e : Option CEv} {v : CSys}
    (hs : CStep (M.code txt) (M.decl txt) h u e v)
    {c : Ctx} {r : Option Step} {vv : Bool} {d cell w : Nat} {rd : Bool}
    (he : e = some (.act c r vv d cell w rd)) :
    c = 0 ∧ (((u.ctl 0).pc = base ∧ r = none ∧ vv = false) ∨
      ((u.ctl 0).pc = base + 1 ∧
        ((∃ b dd shp, r = some (.alloc 0 b 512 0 .data 0 dd (fun _ => some (0, 1))
            false shp)) ∨
          (∃ dd, r = some (.allocFail 0 512 0 .data 0 dd (fun _ => some (0, 1)) false))) ∧
        vv = false) ∨
      ((u.ctl 0).pc = base + 2 ∧ r = none ∧ vv = false) ∨
      ((u.ctl 0).pc = base + 3 ∧ r = none ∧ vv = false) ∨
      ((u.ctl 0).pc = base + 4 ∧ r = none ∧ vv = false) ∨
      ((u.ctl 0).pc = base + 5 ∧ r = none ∧ vv = false) ∨
      ((u.ctl 0).pc = base + 6 ∧
        (∃ b g dd, r = some (.access 0 ⟨b, g, true⟩ ⟨0, .write, b, .sc, 7, none, 1, 0, 0⟩
          none dd)) ∧ vv = true) ∨
      ((u.ctl 0).pc = base + 7 ∧
        (∃ b g dd rf, r = some (.access 0 ⟨b, g, true⟩
          ⟨0, .read, b, .sc, 7, rf, 1, 0, 0⟩ none dd)) ∧ vv = true) ∨
      ((u.ctl 0).pc = base + 8 ∧ r = none ∧ vv = false) ∨
      ((u.ctl 0).pc = base + 9 ∧ r = some (.send 0 ⟨512, 0, 512⟩ 0 false none) ∧
        vv = true) ∨
      ((u.ctl 0).pc = base + 10 ∧ r = none ∧ vv = false)) := by
  obtain ⟨-, hev, -⟩ := cstep_mem_class F hf hc hu hs
  rw [he] at hev
  rcases hev with hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase |
    hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase
  · obtain ⟨d', cell', w', h1, hpc⟩ := hcase
    simp only [Option.some.injEq, CEv.act.injEq] at h1
    obtain ⟨hc0, hr, hvv, -, -, -, -⟩ := h1
    exact ⟨hc0, Or.inl ⟨hpc, hr, hvv⟩⟩
  · obtain ⟨b, d', shp, cell', w', h1, hpc, -⟩ := hcase
    simp only [Option.some.injEq, CEv.act.injEq] at h1
    obtain ⟨hc0, hr, hvv, -, -, -, -⟩ := h1
    exact ⟨hc0, Or.inr (Or.inl ⟨hpc, Or.inl ⟨b, d', shp, hr⟩, hvv⟩)⟩
  · obtain ⟨d', cell', w', h1, hpc⟩ := hcase
    simp only [Option.some.injEq, CEv.act.injEq] at h1
    obtain ⟨hc0, hr, hvv, -, -, -, -⟩ := h1
    exact ⟨hc0, Or.inr (Or.inr (Or.inl ⟨hpc, hr, hvv⟩))⟩
  · obtain ⟨d', cell', w', h1, hpc⟩ := hcase
    simp only [Option.some.injEq, CEv.act.injEq] at h1
    obtain ⟨hc0, hr, hvv, -, -, -, -⟩ := h1
    exact ⟨hc0, Or.inr (Or.inr (Or.inr (Or.inl ⟨hpc, hr, hvv⟩)))⟩
  · obtain ⟨b, g, d', cell', w', h1, hpc, -⟩ := hcase
    simp only [Option.some.injEq, CEv.act.injEq] at h1
    obtain ⟨hc0, hr, hvv, -, -, -, -⟩ := h1
    exact ⟨hc0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hpc, ⟨b, g, d', hr⟩, hvv⟩))))))⟩
  · obtain ⟨b, g, d', cell', w', h1, hpc, -⟩ := hcase
    simp only [Option.some.injEq, CEv.act.injEq] at h1
    obtain ⟨hc0, hr, hvv, -, -, -, -⟩ := h1
    exact ⟨hc0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hpc, ⟨b, g, d', readsFrom u.ref b, hr⟩, hvv⟩)))))))⟩
  · obtain ⟨d', cell', w', h1, hpc⟩ := hcase
    simp only [Option.some.injEq, CEv.act.injEq] at h1
    obtain ⟨hc0, hr, hvv, -, -, -, -⟩ := h1
    exact ⟨hc0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hpc, hr, hvv⟩))))))))⟩
  · obtain ⟨d', cell', w', h1, hpc⟩ := hcase
    simp only [Option.some.injEq, CEv.act.injEq] at h1
    obtain ⟨hc0, hr, hvv, -, -, -, -⟩ := h1
    exact ⟨hc0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hpc, hr, hvv⟩)))))))))⟩
  · obtain ⟨d', cell', w', h1, hpc⟩ := hcase
    simp only [Option.some.injEq, CEv.act.injEq] at h1
    obtain ⟨hc0, hr, hvv, -, -, -, -⟩ := h1
    refine ⟨hc0, ?_⟩
    repeat (apply Or.inr)
    exact ⟨hpc, hr, hvv⟩
  · obtain ⟨m, h1, -, -⟩ := hcase
    simp only [Option.some.injEq, reduceCtorEq] at h1
  · simp only [Option.some.injEq, reduceCtorEq] at hcase
  · obtain ⟨l, h1⟩ := hcase
    simp only [Option.some.injEq, reduceCtorEq] at h1
  · obtain ⟨pc, n, cell', w', sc, ds, h1, -⟩ := hcase
    simp only [Option.some.injEq, reduceCtorEq] at h1
  · obtain ⟨cell', w', h1⟩ := hcase
    simp only [Option.some.injEq, reduceCtorEq] at h1
  · obtain ⟨d', cell', w', h1, hpc⟩ := hcase
    simp only [Option.some.injEq, CEv.act.injEq] at h1
    obtain ⟨hc0, hr, hvv, -, -, -, -⟩ := h1
    exact ⟨hc0, Or.inr (Or.inl ⟨hpc, Or.inr ⟨d', hr⟩, hvv⟩)⟩
  · obtain ⟨d', cell', w', h1, hpc⟩ := hcase
    simp only [Option.some.injEq, CEv.act.injEq] at h1
    obtain ⟨hc0, hr, hvv, -, -, -, -⟩ := h1
    exact ⟨hc0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpc, hr, hvv⟩))))⟩
  · obtain ⟨d', cell', w', h1, hpc⟩ := hcase
    simp only [Option.some.injEq, CEv.act.injEq] at h1
    obtain ⟨hc0, hr, hvv, -, -, -, -⟩ := h1
    exact ⟨hc0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpc, hr, hvv⟩)))))⟩
  · obtain ⟨_, h1⟩ := hcase
    simp only [Option.some.injEq, reduceCtorEq] at h1

/-- The address after an acting step of context `0` in `p_mem`. -/
theorem act_pc_next_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : MemInv base u) {e : Option CEv} {v : CSys}
    (hs : CStep (M.code txt) (M.decl txt) h u e v)
    {r : Option Step} {vv : Bool} {d cell w : Nat} {rd : Bool}
    (he : e = some (.act 0 r vv d cell w rd)) :
    ((u.ctl 0).pc = base → (v.ctl 0).pc = base + 1) ∧
    ((u.ctl 0).pc = base + 1 → (v.ctl 0).pc = base + 2) ∧
    ((u.ctl 0).pc = base + 2 → (v.ctl 0).pc = base + 4 ∨ (v.ctl 0).pc = base + 3) ∧
    ((u.ctl 0).pc = base + 3 → (v.ctl 0).pc = base + 9) ∧
    ((u.ctl 0).pc = base + 4 → (v.ctl 0).pc = base + 5) ∧
    ((u.ctl 0).pc = base + 5 → (v.ctl 0).pc = base + 6) ∧
    ((u.ctl 0).pc = base + 6 → (v.ctl 0).pc = base + 7) ∧
    ((u.ctl 0).pc = base + 7 → (v.ctl 0).pc = base + 8) ∧
    ((u.ctl 0).pc = base + 8 → (v.ctl 0).pc = base + 9) ∧
    ((u.ctl 0).pc = base + 9 → (v.ctl 0).pc = base + 10) ∧
    ((u.ctl 0).pc = base + 10 → (v.ctl 0).pc = base + 9) := by
  have haj := RefAB.ctl_atJoin_fields_gen (M.code txt) (l := u.ctl 0)
  cases hs with
  | act hfin hout hstarted hended hinstr hexec =>
    have hc0 := mem_ctx_eq_zero hu hstarted
    subst hc0
    obtain (⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ |
      ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩) :=
      F.instrCases _ _ hinstr
    · cases hexec
      refine ⟨fun _ => ?_,
        fun hbad => by omega, fun hbad => by omega, fun hbad => by omega, fun hbad => by omega, fun hbad => by omega,
        fun hbad => by omega, fun hbad => by omega, fun hbad => by omega, fun hbad => by omega, fun hbad => by omega⟩
      show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 1
      rw [haj.1, hpc]
    · cases hexec
      · refine ⟨fun hbad => by omega,
          fun _ => ?_, fun hbad => by omega, fun hbad => by omega, fun hbad => by omega, fun hbad => by omega,
          fun hbad => by omega, fun hbad => by omega, fun hbad => by omega, fun hbad => by omega,
          fun hbad => by omega⟩
        show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 2
        rw [haj.1, hpc]
      · refine ⟨fun hbad => by omega,
          fun _ => ?_, fun hbad => by omega, fun hbad => by omega, fun hbad => by omega, fun hbad => by omega,
          fun hbad => by omega, fun hbad => by omega, fun hbad => by omega, fun hbad => by omega,
          fun hbad => by omega⟩
        show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 2
        rw [haj.1, hpc]
    · cases hexec
      · refine ⟨fun hbad => by omega,
          fun hbad => by omega, fun _ => Or.inl rfl, fun hbad => by omega, fun hbad => by omega,
          fun hbad => by omega, fun hbad => by omega, fun hbad => by omega, fun hbad => by omega,
          fun hbad => by omega, fun hbad => by omega⟩
      · refine ⟨fun hbad => by omega,
          fun hbad => by omega,
          fun _ => Or.inr (by show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 3; rw [haj.1, hpc]),
          fun hbad => by omega, fun hbad => by omega, fun hbad => by omega, fun hbad => by omega,
          fun hbad => by omega, fun hbad => by omega, fun hbad => by omega, fun hbad => by omega⟩
    · cases hexec
      refine ⟨fun hbad => by omega,
        fun hbad => by omega, fun hbad => by omega, fun _ => rfl, fun hbad => by omega, fun hbad => by omega,
        fun hbad => by omega, fun hbad => by omega, fun hbad => by omega, fun hbad => by omega, fun hbad => by omega⟩
    · cases hexec
      refine ⟨fun hbad => by omega,
        fun hbad => by omega, fun hbad => by omega, fun hbad => by omega, fun _ => ?_, fun hbad => by omega,
        fun hbad => by omega, fun hbad => by omega, fun hbad => by omega, fun hbad => by omega, fun hbad => by omega⟩
      show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 5
      rw [haj.1, hpc]
    · cases hexec
      refine ⟨fun hbad => by omega,
        fun hbad => by omega, fun hbad => by omega, fun hbad => by omega, fun hbad => by omega, fun _ => ?_,
        fun hbad => by omega, fun hbad => by omega, fun hbad => by omega, fun hbad => by omega, fun hbad => by omega⟩
      show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 6
      rw [haj.1, hpc]
    · cases hexec
      refine ⟨fun hbad => by omega,
        fun hbad => by omega, fun hbad => by omega, fun hbad => by omega, fun hbad => by omega, fun hbad => by omega,
        fun _ => ?_, fun hbad => by omega, fun hbad => by omega, fun hbad => by omega, fun hbad => by omega⟩
      show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 7
      rw [haj.1, hpc]
    · cases hexec
      refine ⟨fun hbad => by omega,
        fun hbad => by omega, fun hbad => by omega, fun hbad => by omega, fun hbad => by omega, fun hbad => by omega,
        fun hbad => by omega, fun _ => ?_, fun hbad => by omega, fun hbad => by omega, fun hbad => by omega⟩
      show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 8
      rw [haj.1, hpc]
    · cases hexec
      refine ⟨fun hbad => by omega,
        fun hbad => by omega, fun hbad => by omega, fun hbad => by omega, fun hbad => by omega, fun hbad => by omega,
        fun hbad => by omega, fun hbad => by omega, fun _ => ?_, fun hbad => by omega, fun hbad => by omega⟩
      show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 9
      rw [haj.1, hpc]
    · cases hexec
      refine ⟨fun hbad => by omega,
        fun hbad => by omega, fun hbad => by omega, fun hbad => by omega, fun hbad => by omega, fun hbad => by omega,
        fun hbad => by omega, fun hbad => by omega, fun hbad => by omega, fun _ => ?_, fun hbad => by omega⟩
      show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 10
      rw [haj.1, hpc]
    · cases hexec
      refine ⟨fun hbad => by omega,
        fun hbad => by omega, fun hbad => by omega, fun hbad => by omega, fun hbad => by omega, fun hbad => by omega,
        fun hbad => by omega, fun hbad => by omega, fun hbad => by omega, fun hbad => by omega, fun _ => rfl⟩
  | env houtStep =>
    simp only [Option.some.injEq, reduceCtorEq] at he
  | spec hfin hout hstarted hended hpcEq hwin htrans =>
    simp only [Option.some.injEq, reduceCtorEq] at he
  | noise htouches =>
    simp only [Option.some.injEq, reduceCtorEq] at he
  | glitch hfin hcpu hout hstarted hended =>
    rw [hc] at hcpu
    cases hcpu

/-- A step that is not an act of context `0` and not a crash does not move its
    address. -/
theorem pc_preserved_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : MemInv base u) {e : Option CEv} {v : CSys}
    (hs : CStep (M.code txt) (M.decl txt) h u e v)
    (hnoact : ∀ r vv d cell w rd, e ≠ some (.act 0 r vv d cell w rd))
    (hnocrash : e ≠ some (.env .crash)) :
    (v.ctl 0).pc = (u.ctl 0).pc := by
  cases hs with
  | act hfin hout hstarted hended hinstr hexec =>
    have hc0 := mem_ctx_eq_zero hu hstarted
    subst hc0
    exact absurd rfl (hnoact _ _ _ _ _ _)
  | env houtStep =>
    rcases outsideStep_mem_class F hf hu.1 houtStep with
      (⟨c, m, rfl, hc0, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩)
    · subst hc0
      rfl
    · exact absurd rfl hnocrash
    · rfl
    · rfl
  | spec hfin hout hstarted hended hpcEq hwin htrans => rfl
  | noise htouches => rfl
  | glitch hfin hcpu hout hstarted hended =>
    rw [hc] at hcpu
    cases hcpu

/-- Context `0` is enabled in every invariant state of `p_mem`. -/
theorem enabled_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : MemInv base u) : Enabled (M.code txt) (M.decl txt) h u 0 := by
  obtain (hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc) := hu.2.1
  · obtain ⟨d, cell, w, v, hstep, -, -⟩ := const0_step_mem F hf hc hu hpc
    exact ⟨none, false, d, cell, w, false, v, hstep⟩
  · obtain ⟨d, cell, w, v, hstep, -, -, -⟩ := alloc_step_mem F hf hc hu hpc
    exact ⟨_, _, d, cell, w, false, v, hstep⟩
  · rcases branch_step_mem F hf hc hu hpc with ⟨d, cell, w, v, hstep, -, -⟩ |
      ⟨d, cell, w, v, hstep, -, -⟩ <;>
      exact ⟨none, false, d, cell, w, false, v, hstep⟩
  · obtain ⟨d, cell, w, v, hstep, -, -⟩ := jumpFail_step_mem F hf hc hu hpc
    exact ⟨none, false, d, cell, w, false, v, hstep⟩
  · obtain ⟨d, cell, w, v, hstep, -, -⟩ := const2_step_mem F hf hc hu hpc
    exact ⟨none, false, d, cell, w, false, v, hstep⟩
  · obtain ⟨d, cell, w, v, hstep, -, -⟩ := const4_step_mem F hf hc hu hpc
    exact ⟨none, false, d, cell, w, false, v, hstep⟩
  · obtain ⟨hh, ea, au, dd, cell, w, v, hstep, -, -⟩ := store_step_mem F hf hc hu hpc
    exact ⟨_, _, dd, cell, w, false, v, hstep⟩
  · obtain ⟨hh, ea, au, dd, cell, w, v, hstep, -, -⟩ := load_step_mem F hf hc hu hpc
    exact ⟨_, _, dd, cell, w, false, v, hstep⟩
  · obtain ⟨d, cell, w, v, hstep, -, -⟩ := arith_step_mem F hf hc hu hpc
    exact ⟨none, false, d, cell, w, false, v, hstep⟩
  · obtain ⟨d, cell, w, v, hstep, -, -⟩ := send_step_mem F hf hc hu hpc
    exact ⟨_, true, d, cell, w, false, v, hstep⟩
  · obtain ⟨d, cell, w, v, hstep, -, -⟩ := jump_step_mem F hf hc hu hpc
    exact ⟨none, false, d, cell, w, false, v, hstep⟩

/-- The next act of a fair infinite run of `p_mem`, at the address the run stood
    at. -/
theorem next_act_pc_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {state : Nat → CSys} {label : Nat → Option CEv}
    (hinf : IsInfRun (M.code txt) (M.decl txt) h (M.init txt) state label)
    (hfair : FairRun (M.code txt) (M.decl txt) h state label)
    (hinv_all : ∀ m, MemInv base (state m))
    (henabled : ∀ n0, ∃ m, n0 ≤ m ∧ Enabled (M.code txt) (M.decl txt) h (state m) 0)
    {N : Nat} (hcrash : ∀ k, N ≤ k → label k ≠ some (.env .crash)) :
    ∀ (a : Nat), N ≤ a → ∃ m, a ≤ m ∧ ActsAt label m 0 ∧
      ((state m).ctl 0).pc = ((state a).ctl 0).pc := by
  intro a haN
  have hex : ∃ m, a ≤ m ∧ ActsAt label m 0 := hfair.1 0 henabled a
  classical
  set m := Nat.find hex with hmdef
  have hm : a ≤ m ∧ ActsAt label m 0 := Nat.find_spec hex
  refine ⟨m, hm.1, hm.2, ?_⟩
  have hle : a ≤ m := hm.1
  have hpres : ∀ b, a ≤ b → b ≤ m → ((state b).ctl 0).pc = ((state a).ctl 0).pc := by
    intro b hab hbm
    induction b, hab using Nat.le_induction with
    | base => rfl
    | succ b hab ih =>
      have hsteppc : ((state (b + 1)).ctl 0).pc = ((state b).ctl 0).pc := by
        rcases hinf.2 b with hstep | ⟨-, hwait⟩
        · have hnoact : ∀ r vv d cell w rd,
              label b ≠ some (.act 0 r vv d cell w rd) := by
            intro r vv d cell w rd heq
            have hlt : b < Nat.find hex := by
              rw [← hmdef]
              omega
            exact Nat.find_min hex hlt ⟨by omega, ⟨r, vv, d, cell, w, rd, heq⟩⟩
          exact pc_preserved_mem F hf hc (hinv_all b) hstep hnoact
            (hcrash b (by omega))
        · rw [hwait]
      rw [hsteppc]
      exact ih (by omega)
  exact hpres m hle (Nat.le_refl m)

/-- A send act of context `0` occurs on a fair infinite run of `p_mem` after
    any index past the last crash, by induction on the distance of the address
    from the tail. -/
theorem send_act_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {state : Nat → CSys} {label : Nat → Option CEv} {N : Nat}
    (hinf : IsInfRun (M.code txt) (M.decl txt) h (M.init txt) state label)
    (hfair : FairRun (M.code txt) (M.decl txt) h state label)
    (hinv_all : ∀ m, MemInv base (state m))
    (henabled : ∀ n0, ∃ m, n0 ≤ m ∧ Enabled (M.code txt) (M.decl txt) h (state m) 0)
    (hcrash : ∀ k, N ≤ k → label k ≠ some (.env .crash)) :
    ∀ a, N ≤ a → ∃ m d cell w rd, a ≤ m ∧
      label m = some (.act 0 (some (.send 0 ⟨512, 0, 512⟩ 0 false none)) true d cell w rd) := by
  have key : ∀ k a, N ≤ a → base + 10 - ((state a).ctl 0).pc = k →
      ∃ m d cell w rd, a ≤ m ∧
        label m = some (.act 0 (some (.send 0 ⟨512, 0, 512⟩ 0 false none)) true d cell w rd) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro a ha hk
      obtain ⟨m1, ham1, hact1, hpc1⟩ :=
        next_act_pc_mem F hf hc hinf hfair hinv_all henabled hcrash a ha
      obtain ⟨r1, vv1, d1, cell1, w1, rd1, hlab1⟩ := hact1
      have hstep1 : CStep (M.code txt) (M.decl txt) h (state m1)
          (some (.act 0 r1 vv1 d1 cell1 w1 rd1)) (state (m1 + 1)) := by
        rcases hinf.2 m1 with hstep | ⟨hwait, -⟩
        · rwa [hlab1] at hstep
        · rw [hwait] at hlab1
          cases hlab1
      have hpcnext1 := act_pc_next_mem F hf hc (hinv_all m1) hstep1 rfl
      obtain ⟨-, hform1⟩ := act_form_mem F hf hc (hinv_all m1) hstep1 rfl
      rw [hpc1] at hform1
      rcases hform1 with ⟨hpcA, hr1, hvv1⟩ | ⟨hpcA, hr1, hvv1⟩ | ⟨hpcA, hr1, hvv1⟩ |
        ⟨hpcA, hr1, hvv1⟩ | ⟨hpcA, hr1, hvv1⟩ | ⟨hpcA, hr1, hvv1⟩ | ⟨hpcA, hr1, hvv1⟩ |
        ⟨hpcA, hr1, hvv1⟩ | ⟨hpcA, hr1, hvv1⟩ | ⟨hpcA, hr1, hvv1⟩ | ⟨hpcA, hr1, hvv1⟩
      · obtain ⟨m, d, cell, w, rd, ham, hlab⟩ := ih (base + 10 - ((state (m1 + 1)).ctl 0).pc)
          (by have h1 : ((state m1).ctl 0).pc = base := by rw [hpc1]; exact hpcA
              have h2 := hpcnext1.1 h1; omega) (m1 + 1) (by omega) rfl
        exact ⟨m, d, cell, w, rd, by omega, hlab⟩
      · obtain ⟨m, d, cell, w, rd, ham, hlab⟩ := ih (base + 10 - ((state (m1 + 1)).ctl 0).pc)
          (by have h1 : ((state m1).ctl 0).pc = base + 1 := by rw [hpc1]; exact hpcA
              have h2 := hpcnext1.2.1 h1; omega) (m1 + 1) (by omega) rfl
        exact ⟨m, d, cell, w, rd, by omega, hlab⟩
      · have h1 : ((state m1).ctl 0).pc = base + 2 := by rw [hpc1]; exact hpcA
        rcases hpcnext1.2.2.1 h1 with h2 | h2
        · obtain ⟨m, d, cell, w, rd, ham, hlab⟩ := ih (base + 10 - ((state (m1 + 1)).ctl 0).pc)
            (by omega) (m1 + 1) (by omega) rfl
          exact ⟨m, d, cell, w, rd, by omega, hlab⟩
        · obtain ⟨m, d, cell, w, rd, ham, hlab⟩ := ih (base + 10 - ((state (m1 + 1)).ctl 0).pc)
            (by omega) (m1 + 1) (by omega) rfl
          exact ⟨m, d, cell, w, rd, by omega, hlab⟩
      · obtain ⟨m, d, cell, w, rd, ham, hlab⟩ := ih (base + 10 - ((state (m1 + 1)).ctl 0).pc)
          (by have h1 : ((state m1).ctl 0).pc = base + 3 := by rw [hpc1]; exact hpcA
              have h2 := hpcnext1.2.2.2.1 h1; omega) (m1 + 1) (by omega) rfl
        exact ⟨m, d, cell, w, rd, by omega, hlab⟩
      · obtain ⟨m, d, cell, w, rd, ham, hlab⟩ := ih (base + 10 - ((state (m1 + 1)).ctl 0).pc)
          (by have h1 : ((state m1).ctl 0).pc = base + 4 := by rw [hpc1]; exact hpcA
              have h2 := hpcnext1.2.2.2.2.1 h1; omega) (m1 + 1) (by omega) rfl
        exact ⟨m, d, cell, w, rd, by omega, hlab⟩
      · obtain ⟨m, d, cell, w, rd, ham, hlab⟩ := ih (base + 10 - ((state (m1 + 1)).ctl 0).pc)
          (by have h1 : ((state m1).ctl 0).pc = base + 5 := by rw [hpc1]; exact hpcA
              have h2 := hpcnext1.2.2.2.2.2.1 h1; omega) (m1 + 1) (by omega) rfl
        exact ⟨m, d, cell, w, rd, by omega, hlab⟩
      · obtain ⟨m, d, cell, w, rd, ham, hlab⟩ := ih (base + 10 - ((state (m1 + 1)).ctl 0).pc)
          (by have h1 : ((state m1).ctl 0).pc = base + 6 := by rw [hpc1]; exact hpcA
              have h2 := hpcnext1.2.2.2.2.2.2.1 h1; omega) (m1 + 1) (by omega) rfl
        exact ⟨m, d, cell, w, rd, by omega, hlab⟩
      · obtain ⟨m, d, cell, w, rd, ham, hlab⟩ := ih (base + 10 - ((state (m1 + 1)).ctl 0).pc)
          (by have h1 : ((state m1).ctl 0).pc = base + 7 := by rw [hpc1]; exact hpcA
              have h2 := hpcnext1.2.2.2.2.2.2.2.1 h1; omega) (m1 + 1) (by omega) rfl
        exact ⟨m, d, cell, w, rd, by omega, hlab⟩
      · obtain ⟨m, d, cell, w, rd, ham, hlab⟩ := ih (base + 10 - ((state (m1 + 1)).ctl 0).pc)
          (by have h1 : ((state m1).ctl 0).pc = base + 8 := by rw [hpc1]; exact hpcA
              have h2 := hpcnext1.2.2.2.2.2.2.2.2.1 h1; omega) (m1 + 1) (by omega) rfl
        exact ⟨m, d, cell, w, rd, by omega, hlab⟩
      · subst hr1
        subst hvv1
        exact ⟨m1, d1, cell1, w1, rd1, ham1, hlab1⟩
      · obtain ⟨m2, ham2, hact2, hpc2⟩ :=
          next_act_pc_mem F hf hc hinf hfair hinv_all henabled hcrash (m1 + 1) (by omega)
        obtain ⟨r2, vv2, d2, cell2, w2, rd2, hlab2⟩ := hact2
        have hstep2 : CStep (M.code txt) (M.decl txt) h (state m2)
            (some (.act 0 r2 vv2 d2 cell2 w2 rd2)) (state (m2 + 1)) := by
          rcases hinf.2 m2 with hstep | ⟨hwait, -⟩
          · rwa [hlab2] at hstep
          · rw [hwait] at hlab2
            cases hlab2
        obtain ⟨-, hform2⟩ := act_form_mem F hf hc (hinv_all m2) hstep2 rfl
        have hpcA1 : ((state m1).ctl 0).pc = base + 10 := by rw [hpc1]; exact hpcA
        have hpcB : ((state m2).ctl 0).pc = base + 9 := by
          rw [hpc2]
          exact hpcnext1.2.2.2.2.2.2.2.2.2.2 hpcA1
        rw [hpcB] at hform2
        rcases hform2 with ⟨hbad, -, -⟩ | ⟨hbad, -, -⟩ | ⟨hbad, -, -⟩ |
          ⟨hbad, -, -⟩ | ⟨hbad, -, -⟩ | ⟨hbad, -, -⟩ | ⟨hbad, -, -⟩ |
          ⟨hbad, -, -⟩ | ⟨hbad, -, -⟩ | ⟨-, hr2, hvv2⟩ | ⟨hbad, -, -⟩
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · subst hr2; subst hvv2; exact ⟨m2, d2, cell2, w2, rd2, by omega, hlab2⟩
        · omega
  intro a ha
  exact key _ a ha rfl

/-- Progress over A for `p_mem`: on a fair infinite run, context `0` advances
    within nine acts after the last fault, glitch and crash. -/
theorem k3m1_memFam_progresses {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hrows : M.rowsHold txt h)
    (hcpu : h.cpuFaults = false) :
    ∀ state label, IsInfRun (M.code txt) (M.decl txt) h (M.init txt) state label →
      FairRun (M.code txt) (M.decl txt) h state label →
      M.Progresses txt state label := by
  obtain ⟨hf, -⟩ := F.rowsFF h hrows
  intro state label hinf hfair htail n c hstarted _ _ _
  obtain ⟨N, hN⟩ := htail
  have hinv_all : ∀ m, MemInv base (state m) := by
    intro m
    induction m with
    | zero =>
      rw [hinf.1]
      exact memInv_init F
    | succ m ih =>
      rcases hinf.2 m with hstep | ⟨-, hwait⟩
      · exact (cstep_mem_class F hf hcpu ih hstep).1
      · rw [hwait]
        exact ih
  have hc0 : c = 0 := mem_ctx_eq_zero (hinv_all n) hstarted
  subst hc0
  have henabled : ∀ n0, ∃ m, n0 ≤ m ∧ Enabled (M.code txt) (M.decl txt) h (state m) 0 :=
    fun n0 => ⟨n0, Nat.le_refl n0, enabled_mem F hf hcpu (hinv_all n0)⟩
  have hcrash : ∀ k, N ≤ k → label k ≠ some (.env .crash) :=
    fun k hk => (hN k hk).2.2
  set a := max n N with hadef
  have hna : n ≤ a := Nat.le_max_left n N
  have hNa : N ≤ a := Nat.le_max_right n N
  obtain ⟨m, d, cell, w, rd, ham, hlab⟩ :=
    send_act_mem F hf hcpu hinf hfair hinv_all henabled hcrash a hNa
  exact ⟨m, by omega, Or.inl (Or.inl ⟨.send 0 ⟨512, 0, 512⟩ 0 false none, true, d,
    cell, w, rd, hlab, rfl, True.intro⟩)⟩

/-- Progress over A at `p_mem`, for a model elaborating by `elaborateText`. -/
theorem k3m1_mem_progresses {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_mem h → h.cpuFaults = false →
    ∀ state label, IsInfRun (M.code p_mem) (M.decl p_mem) h (M.init p_mem)
        state label →
      FairRun (M.code p_mem) (M.decl p_mem) h state label →
      M.Progresses p_mem state label :=
  fun h hrows hcpu => k3m1_memFam_progresses (memFacts_p_mem hE) hrows hcpu

end Gabbro.Core.Goal.M1.Inout
