module

public import Core.Trusted.Proofs.K3.B.RunsB
public import Core.Trusted.Proofs.K3.A.EffectsA

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Effects over machine B for `p0` (assignment K3-B5): following the code of `p0` in an execution
  of B from a context's entry keeps the control invariant `BInv` (`visits_bInv`, by induction on
  `Visits` as `thread_p0_class` for `Thread`), so a context comes to an instruction only at `4`
  (the send) or at `3`/`5` (the write and the jump); the send alone emits an event with an
  effect, and it is the
  effect `Effect.send` its one site names.
-/

/-- Following the code of `p0` from an invariant control keeps the invariant, under hardware
    whose registers do not fault: by induction on `Visits`, the send is the only emitting
    instruction and the jump the only silent one. -/
theorem visits_bInv {x : Execution} {hw : Hw} (hc : hw.cpuFaults = false) {c : Ctx} :
    ∀ {t : TCtl} {evs : List (Nat × Ev)} {u : TCtl} {rest : List (Nat × Ev)},
      Visits x (M0.code p0) hw c t evs u rest → BInv t → BInv u := by
  intro t evs u rest hvis
  induction hvis with
  | @here t evs _ =>
    intro ht
    exact ht
  | @silent t t' u ins evs rest dm w hown hins hs hdm _ ih =>
    intro ht
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
    rcases howed with ⟨-, -⟩ | ⟨p0, h0, -, -, -⟩ | ⟨p0, h0, -, -, -⟩ | ⟨p0, h0, -, -, -⟩ |
      ⟨p0, h0, -, -, -⟩ | ⟨p0, h0, -, -, -⟩ | ⟨p0, h0, -, -, -⟩
    · obtain (⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩) := p0_code_instr_cases t.pc ins hins
      · rw [rins] at hs
        cases hs with
        | const r v =>
          have hpc1 : t.pc + 1 = 4 := by rw [hpc]
          refine ih ⟨fun r => ?_, fun r => ?_, fun r => ?_, hcap, hcapLab, hmsg, hmsgLab, hctl,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rins, rfl, hpc1⟩)))))⟩
          · by_cases hr : r = 0
            · subst hr
              show (if (0 : Reg) = 0 then 0 % 2 ^ 64 else t.reg 0) = 0
              simp only [↓reduceIte, Nat.zero_mod]
            · show (if r = 0 then 0 % 2 ^ 64 else t.reg r) = 0
              rw [if_neg hr]
              exact hreg r
          · by_cases hr : r = 0
            · subst hr
              show (if (0 : Reg) = 0 then t.ctlLab else t.lab 0) = 0
              simp only [↓reduceIte, TCtl.ctlLab, hctl, List.foldl_nil]
            · show (if r = 0 then t.ctlLab else t.lab r) = 0
              rw [if_neg hr]
              exact hlab r
          · by_cases hr : r = 0
            · subst hr
              show (if (0 : Reg) = 0 then false else t.rel 0) = false
              simp only [↓reduceIte]
            · show (if r = 0 then false else t.rel r) = false
              rw [if_neg hr]
              exact hrel r
      · rw [rins] at hs
        cases hs
      · rw [rins] at hs
        cases hs with
        | jump k =>
          exact ih ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
            Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rins, rfl, rfl⟩)))⟩
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
  | @emit t t' u ins i e evs rest dm w hown hins hem hdm _ ih =>
    intro ht
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
    rcases howed with ⟨-, -⟩ | ⟨p0, h0, -, -, -⟩ | ⟨p0, h0, -, -, -⟩ | ⟨p0, h0, -, -, -⟩ |
      ⟨p0, h0, -, -, -⟩ | ⟨p0, h0, -, -, -⟩ | ⟨p0, h0, -, -, -⟩
    · obtain (⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩) := p0_code_instr_cases t.pc ins hins
      · rw [rins] at hem
        cases hem
      · rw [rins] at hem
        have hpc1 : t.pc + 1 = 5 := by rw [hpc]
        cases hem with
        | send q0 p0 lb ch rel auth ai hA =>
          exact ih ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
            Or.inr (Or.inl ⟨_, rfl, rins, rfl, hpc1⟩)⟩
      · rw [rins] at hem
        cases hem
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
  | @tick t u p i evs rest hown htk hu _ ih =>
    intro ht
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
    rcases howed with ⟨h0, -⟩ | ⟨p0, h0, hins, -, hpc⟩ | ⟨p0, h0, -, htk0, -⟩ |
      ⟨p0, h0, hins, -, hpc⟩ | ⟨p0, h0, -, htk0, -⟩ | ⟨p0, h0, hins, -, hpc⟩ |
      ⟨p0, h0, -, htk0, -⟩
    · rw [h0] at hown
      cases hown
    · have hpp : p0 = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      exact ih ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
        Or.inr (Or.inr (Or.inl ⟨_, rfl, hins, rfl, hpc⟩))⟩
    · have hpp : p0 = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : p0 = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      exact ih ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hins, rfl, hpc⟩))))⟩
    · have hpp : p0 = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : p0 = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      exact ih ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl, hins, rfl, hpc⟩)))))⟩
    · have hpp : p0 = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
  | @touch t u p i evs rest hown htk _ ih =>
    intro ht
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
    rcases howed with ⟨h0, -⟩ | ⟨p0, h0, -, htk0, -⟩ | ⟨p0, h0, -, -, hpc⟩ |
      ⟨p0, h0, -, htk0, -⟩ | ⟨p0, h0, -, -, hpc⟩ | ⟨p0, h0, -, htk0, -⟩ |
      ⟨p0, h0, -, -, hpc⟩
    · rw [h0] at hown
      cases hown
    · have hpp : p0 = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · exact ih ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
        Or.inl ⟨rfl, Or.inr (Or.inr hpc)⟩⟩
    · have hpp : p0 = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · exact ih ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
        Or.inl ⟨rfl, Or.inl hpc⟩⟩
    · have hpp : p0 = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · exact ih ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
        Or.inl ⟨rfl, Or.inr (Or.inl hpc)⟩⟩
  | @spec t u i pc n w ds sc evs rest dm hown hdom hpcEq hn htr _ ih =>
    intro ht
    exact ih ht
  | @answer t u i m evs rest _ ih =>
    intro ht
    exact ih ht
  | @crash t u i evs rest _ ih =>
    intro _
    exact ih (bInv_init c)
  | @glitch t u i r v h evs rest hg hown _ ih =>
    intro _
    rw [hc] at hg
    cases hg
  | @stopCrash t u i k evs rest rest' dm hown hins hdom htail _ ih =>
    intro _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩) := p0_code_instr_cases t.pc .stop hins <;> cases heq

/-- Effects over B for `p0`: every site is mapped to an address and to one only, and wherever a
    context of the program comes to an instruction in an execution of `p0`, the only event with
    an effect any instruction emits is the send's, at the one site that names it; the jump is
    silent and has no site. -/
theorem k3_effectsB : ∀ p h, M0.accepts p → M0.rowsHold p h → h.faults = false →
    h.cpuFaults = false → EffectsFaithfulB (M0.execsB p h) (M0.code p) h (M0.decl p).outside
      (sitesOf p) (M0.siteOf p) (deviceCtx p) := by
  intro p h haccept _ _ hcpu
  have hp : p = p0 := (m0_accepts_iff p).mp haccept
  subst hp
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    rw [p0_sitesOf] at hs
    simp only [List.length_cons, List.length_nil] at hs
    have hs0 : s = 0 := by omega
    subst hs0
    exact ⟨4, by rw [p0_siteOf]; simp only [↓reduceIte]⟩
  · intro pc pc' s h1 h2
    have hpc : pc = 4 := by
      by_contra hne
      rw [p0_siteOf] at h1
      simp only [hne, ↓reduceIte] at h1
      cases h1
    have hpc' : pc' = 4 := by
      by_contra hne
      rw [p0_siteOf] at h2
      simp only [hne, ↓reduceIte] at h2
      cases h2
    rw [hpc, hpc']
  · intro x _ c evs u rest ins _ _ _ _ hvis howed hins
    have hu : BInv u := visits_bInv hcpu hvis (bInv_init c)
    obtain (hpc | hpc | hpc) := bInv_pc hu
    · obtain (⟨-, rins⟩ | ⟨hpc', rins⟩ | ⟨hpc'', rins⟩) := p0_code_instr_cases u.pc ins hins
      · constructor
        · intro w i e t' ef hem hef
          rw [rins] at hem
          cases hem
        · intro s es hsite _
          rw [p0_siteOf, hpc] at hsite
          simp only [show ¬ ((3 : Nat) = 4) by omega, ↓reduceIte] at hsite
          cases hsite
      · omega
      · omega
    · obtain (⟨hpc0, rins⟩ | ⟨hpc', rins⟩ | ⟨hpc2, rins⟩) := p0_code_instr_cases u.pc ins hins
      · omega
      · constructor
        · intro w i e t' ef hem hef
          rw [rins] at hem
          cases hem with
          | send q0 p0 lb ch rel auth ai hA =>
            simp only [Ev.effect, Option.some.injEq] at hef
            subst hef
            refine ⟨0, [Effect.send], ?_, ?_, List.mem_singleton.mpr rfl⟩
            · rw [p0_siteOf, hpc]
              simp only [↓reduceIte]
            · rw [p0_sitesOf]
              rfl
        · intro s es hsite hsites
          have hs0 : s = 0 := by
            cases s with
            | zero => rfl
            | succ s' =>
              rw [p0_sitesOf] at hsites
              simp only [List.getElem?_cons_succ, List.getElem?_nil] at hsites
              cases hsites
          subst hs0
          have hes : es = [Effect.send] := by
            rw [p0_sitesOf] at hsites
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hsites
            exact hsites.symm
          subst hes
          refine ⟨?_, ?_, ?_⟩
          · rw [rins]
            intro hcontra
            cases hcontra
          · intro t' hs'
            rw [rins] at hs'
            cases hs'
          · intro w i e t' hem
            rw [rins] at hem
            cases hem with
            | send q0 p0 lb ch rel auth ai hA =>
              refine ⟨Effect.send, ?_, List.mem_singleton.mpr rfl⟩
              simp only [Ev.effect]
      · omega
    · obtain (⟨hpc0, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc', rins⟩) := p0_code_instr_cases u.pc ins hins
      · omega
      · omega
      · constructor
        · intro w i e t' ef hem _
          rw [rins] at hem
          cases hem
        · intro s es hsite _
          rw [p0_siteOf, hpc] at hsite
          simp only [show ¬ ((5 : Nat) = 4) by omega, ↓reduceIte] at hsite
          cases hsite

end Gabbro.Core.Goal
