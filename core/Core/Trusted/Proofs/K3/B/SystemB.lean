module

public import Core.Trusted.Proofs.K3.B.EffectsB

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  System keeping over machine B for `M0` (assignment K3-B5): dual sessions over programs `M0`
  accepts force the empty wiring, since every accepted program is `p0`, whose every session
  declaration is `none`; under the empty wiring no delivery over a link occurs, and no context
  of `p0` waits on a linked message, since following its code it comes only to the send and the
  jump, never to a take.
-/

/-- No context of `p0` waits on a linked message in an execution of `p0`: following the code it
    comes only to the send or the jump, never to a take. -/
theorem no_waitsOnB_p0 {x : Execution} {h : Hw} (hrows : M0.rowsHold p0 h) {k k' c : Ctx} :
    ¬ WaitsOnB [] (M0.code p0) h k k' x c := by
  intro hwaits
  obtain ⟨evs, u, m, q, -, -, -, hvis, -, hins, -, -⟩ := hwaits
  have hcpu : h.cpuFaults = false := (p0_rowsHold_faultfree hrows).2
  have hu : BInv u := visits_bInv hcpu hvis (bInv_init c)
  obtain (hpc | hpc | hpc) := bInv_pc hu
  · obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩) := p0_code_instr_cases u.pc (.take m q) hins <;>
      cases rins
  · obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩) := p0_code_instr_cases u.pc (.take m q) hins <;>
      cases rins
  · obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩) := p0_code_instr_cases u.pc (.take m q) hins <;>
      cases rins

/-- System keeping over B for `M0`: dual sessions over accepted programs force the empty
    wiring, and under it every clause of `SystemKeptB` is vacuous. -/
theorem k3_systemKeptB : ∀ (ps : List String) (hs : Nat → Hw) w,
    (∀ p ∈ ps, M0.accepts p) →
    (∀ k, k < ps.length → M0.rowsHold (ps.getD k "") (hs k)) →
    DualSessions (fun k => M0.decl (ps.getD k "")) ps.length w →
    SystemKeptB (fun k => M0.execsB (ps.getD k "") (hs k)) (fun k => M0.code (ps.getD k ""))
      (fun k => M0.decl (ps.getD k "")) hs ps.length w := by
  intro ps hs w hacc hrows hdual
  have hw0 : w = [] := by
    by_contra hne
    obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil w hne
    obtain ⟨halt, -, -, -, -, ts, hsession, -⟩ := hdual.1 l hl
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hsess, _⟩ := p0_decl
    have hmem : ps.getD l.a "" ∈ ps := by
      rw [List.getD_eq_getElem (l := ps) (d := "") halt]
      exact List.getElem_mem halt
    have hpa : ps.getD l.a "" = p0 := (m0_accepts_iff _).mp (hacc _ hmem)
    change (M0.decl (ps.getD l.a "")).session l.ch₁ = some (l.q₁, false, ts) at hsession
    rw [hpa] at hsession
    have hnone : (M0.decl p0).session l.ch₁ = none := hsess l.ch₁
    rw [hnone] at hsession
    cases hsession
  have hmem : ∀ k, k < ps.length → ps.getD k "" = p0 := by
    intro k hk
    apply (m0_accepts_iff _).mp
    apply hacc
    rw [List.getD_eq_getElem (l := ps) (d := "") hk]
    exact List.getElem_mem hk
  have hfalse : ∀ (k k' c : Ctx) (x : Execution), k < ps.length →
      ¬ WaitsOnB [] ((fun k => M0.code (ps.getD k "")) k) (hs k) k k' x c := by
    intro k k' c x hk hwaits
    have hwaits' : WaitsOnB [] (M0.code (ps.getD k "")) (hs k) k k' x c := hwaits
    rw [hmem k hk] at hwaits'
    have hwaits := hwaits'
    have hrowsk : M0.rowsHold p0 (hs k) := by
      have hrw := hrows k hk
      rw [hmem k hk] at hrw
      exact hrw
    exact no_waitsOnB_p0 hrowsk hwaits
  rw [hw0]
  refine ⟨?_, ?_, ?_⟩
  · intro xs dlv _
    refine ⟨fun l hl => (List.not_mem_nil hl).elim, ?_⟩
    intro _ g hg hgw
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil g hg
    obtain ⟨hplt, hpw⟩ := hgw p hp
    obtain ⟨p', -, hwaits⟩ := hpw
    exact (hfalse p.1 p'.1 p.2 (xs p.1) hplt hwaits).elim
  · intro xs dlv _ k i j c m ch r a x _ _ hwiresome
    simp only [wireOf, Wiring.out, List.filterMap_nil, List.nil_append, List.find?_nil] at hwiresome
    cases hwiresome
  · intro _ xs dlvs _ _ _ hcontra
    obtain ⟨t₀, g, hg, -, hgwaits⟩ := hcontra
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil g hg
    obtain ⟨hplt, hdisj⟩ := hgwaits p hp
    rcases hdisj with ⟨p', -, -, hwaits⟩ | ⟨p', -, hwaits0, -⟩
    · obtain ⟨t', -, hwaits⟩ := hwaits t₀ (Nat.le_refl t₀)
      exact (hfalse p.1 p'.1 p.2 (xs t' p.1) hplt hwaits).elim
    · obtain ⟨t', -, hwaits⟩ := hwaits0 t₀ (Nat.le_refl t₀)
      exact (hfalse p.1 p' p.2 (xs t' p.1) hplt hwaits).elim

end Gabbro.Core.Goal
