module

public import Core.Trusted.Proofs.K3.RefinesASteps

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun

/-!
  Unit segments of machine A at `p0` and suspension: a step inside a unit of a context is a send
  or a jump of context `0` or a transient run of context `0`; a unit segment at `p0` starting at
  program counter `0` with at most one visible step is the send alone or the send with its jump;
  and a suspended context `0` is never released by labels that are neither forcing nor ending
  (the sending and noise labels), so an ideal run that ends at a `Done` state for context `0`
  cannot leave it suspended.
-/

/-- The predicate of the steps of a unit of context `c` in the ideal construction at `p0`. -/
def unitPred (h : Hw) (c : Nat) : CSys → Option (impl M0 p0 h).Label → Prop :=
  fun s l => (impl M0 p0 h).actor s l = some c ∧ (impl M0 p0 h).error l = false ∨
    (impl M0 p0 h).actor s l = none ∧ ((impl M0 p0 h).error l = true ∨
      (impl M0 p0 h).probe l = some c ∨ (impl M0 p0 h).peek l = true ∨
      (impl M0 p0 h).mid s l = some c)

/-- A step inside a unit from an invariant state is a send or a jump of context `0` (or a
    transient run of context `0`), and the context of the unit is `0`. -/
theorem seg_step_form {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {c : Nat} {s u : CSys} (hu : P0Inv s) {l : Option (impl M0 p0 h).Label}
    (hstep : (impl M0 p0 h).step s l u) (hp : unitPred h c s l) :
    P0Inv u ∧ ((l = some sendLabel ∧ c = 0) ∨ (l = some jumpLabel ∧ c = 0) ∨
      (∃ pc n sc ds, l = some (.spec 0 pc n 0 0 sc ds, false)) ∧ c = 0) := by
  obtain ⟨hinv, hform, -, -, -, -, -⟩ := implStep_p0_class hf hc hu hstep
  simp only [unitPred] at hp
  refine ⟨hinv, ?_⟩
  rcases hform with rfl | rfl | ⟨m, rfl⟩ | rfl | ⟨x, rfl⟩ | ⟨pc, n, sc, ds, rfl⟩ |
    ⟨cell, w, rfl⟩
  · refine Or.inl ⟨rfl, ?_⟩
    have hact := impl_actor_send (h := h) (u := s)
    rcases hp with ⟨h1, -⟩ | ⟨h1, -⟩
    · cases hact.symm.trans h1
      rfl
    · cases hact.symm.trans h1
  · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
    have hact := impl_actor_jump (h := h) (u := s)
    rcases hp with ⟨h1, -⟩ | ⟨h1, -⟩
    · cases hact.symm.trans h1
      rfl
    · cases hact.symm.trans h1
  · have hact := impl_actor_recv (h := h) (u := s) (m := m)
    have herr := impl_error_recv (h := h) (m := m)
    have hprobe := impl_probe_recv (h := h) (m := m)
    rcases hp with ⟨h1, -⟩ | ⟨h1, h2⟩
    · cases hact.symm.trans h1
    · rcases h2 with h2 | h2 | h2 | h2
      · cases herr.symm.trans h2
      · cases hprobe.symm.trans h2
      · have hpeek : (impl M0 p0 h).peek (some (.env (.recv 0 m), false)) = false := rfl
        cases hpeek.symm.trans h2
      · have hmid : (impl M0 p0 h).mid s (some (.env (.recv 0 m), false)) = none := rfl
        cases hmid.symm.trans h2
  · have hact := impl_actor_crash (h := h) (u := s)
    have herr := impl_error_crash (h := h)
    have hprobe := impl_probe_crash (h := h)
    rcases hp with ⟨h1, -⟩ | ⟨h1, h2⟩
    · cases hact.symm.trans h1
    · rcases h2 with h2 | h2 | h2 | h2
      · cases herr.symm.trans h2
      · cases hprobe.symm.trans h2
      · have hpeek : (impl M0 p0 h).peek (some (.env .crash, false)) = false := rfl
        cases hpeek.symm.trans h2
      · have hmid : (impl M0 p0 h).mid s (some (.env .crash, false)) = none := rfl
        cases hmid.symm.trans h2
  · have hact := impl_actor_writeBack (h := h) (u := s) (x := x)
    have herr := impl_error_writeBack (h := h) (x := x)
    have hprobe := impl_probe_writeBack (h := h) (x := x)
    rcases hp with ⟨h1, -⟩ | ⟨h1, h2⟩
    · cases hact.symm.trans h1
    · rcases h2 with h2 | h2 | h2 | h2
      · cases herr.symm.trans h2
      · cases hprobe.symm.trans h2
      · have hpeek : (impl M0 p0 h).peek (some (.env (.writeBack x), false)) = false := rfl
        cases hpeek.symm.trans h2
      · have hmid : (impl M0 p0 h).mid s (some (.env (.writeBack x), false)) = none := rfl
        cases hmid.symm.trans h2
  · refine Or.inr (Or.inr ⟨⟨pc, n, sc, ds, rfl⟩, ?_⟩)
    have hact := impl_actor_spec (h := h) (u := s) (pc := pc) (n := n) (sc := sc) (ds := ds)
    have herr := impl_error_spec (h := h) (pc := pc) (n := n) (sc := sc) (ds := ds)
    have hprobe := impl_probe_spec (h := h) (pc := pc) (n := n) (sc := sc) (ds := ds)
    rcases hp with ⟨h1, -⟩ | ⟨h1, h2⟩
    · cases hact.symm.trans h1
    · rcases h2 with h2 | h2 | h2 | h2
      · cases herr.symm.trans h2
      · cases hprobe.symm.trans h2
        rfl
      · have hpeek : (impl M0 p0 h).peek (some (.spec 0 pc n 0 0 sc ds, false)) = false := rfl
        cases hpeek.symm.trans h2
      · have hmid : (impl M0 p0 h).mid s (some (.spec 0 pc n 0 0 sc ds, false)) = none := rfl
        cases hmid.symm.trans h2
  · have hact := impl_actor_noise (h := h) (u := s) (cell := cell) (w := w)
    have herr := impl_error_noise (h := h) (cell := cell) (w := w)
    have hprobe := impl_probe_noise (h := h) (cell := cell) (w := w)
    rcases hp with ⟨h1, -⟩ | ⟨h1, h2⟩
    · cases hact.symm.trans h1
    · rcases h2 with h2 | h2 | h2 | h2
      · cases herr.symm.trans h2
      · cases hprobe.symm.trans h2
      · have hpeek : (impl M0 p0 h).peek (some (noiseLabel cell w)) = false := rfl
        cases hpeek.symm.trans h2
      · have hmid : (impl M0 p0 h).mid s (some (noiseLabel cell w)) = none := rfl
        cases hmid.symm.trans h2

/-- The context of a nonempty unit segment at `p0` is `0`. -/
theorem seg_c0_aux {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) :
    ∀ (ls : List (Option (impl M0 p0 h).Label)) {c : Nat} {s t : CSys},
    Path (impl M0 p0 h) (unitPred h c) s ls t → ls ≠ [] → P0Inv s → c = 0 := by
  intro ls
  induction ls with
  | nil =>
    intro c s t _ hne _
    exact absurd rfl hne
  | cons l ls ih =>
    intro c s t hp _ hu
    rcases Path.inv hp with ⟨h1, -⟩ | ⟨l', u, ms, hls, hstep, hp1, -⟩
    · cases h1
    · injection hls with hl1 _
      subst hl1
      obtain ⟨-, hform⟩ := seg_step_form hf hc hu hstep hp1
      rcases hform with ⟨-, hc0⟩ | ⟨-, hc0⟩ | ⟨-, hc0⟩ <;> exact hc0

/-- The context of a nonempty unit segment at `p0` is `0`. -/
theorem seg_c0 {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {c : Nat} {s t : CSys} {ls : List (Option (impl M0 p0 h).Label)}
    (hp : Path (impl M0 p0 h) (unitPred h c) s ls t) (hne : ls ≠ []) (hu : P0Inv s) :
    c = 0 :=
  seg_c0_aux hf hc ls hp hne hu

/-- The steps of a unit segment of context `0` at `p0` whose shown labels are among the sending
    and the chosen noise label are sends and jumps, and the segment keeps the invariant. -/
theorem seg_steps_aux {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) :
    ∀ (ls : List (Option (impl M0 p0 h).Label)) {s t : CSys},
    Path (impl M0 p0 h) (unitPred h 0) s ls t → P0Inv s →
    (∀ l ∈ ls.filter (impl M0 p0 h).shown,
      l = some sendLabel ∨ l = some (noiseLabel 0 1)) →
    (∀ l ∈ ls, l = some sendLabel ∨ l = some jumpLabel) ∧ P0Inv t := by
  intro ls
  induction ls with
  | nil =>
    intro s t hp hu _
    rcases Path.inv hp with ⟨-, rfl⟩ | ⟨l', u, ms, hls, -, -, -⟩
    · refine ⟨?_, hu⟩
      intro l hl
      cases hl
    · cases hls
  | cons l ls ih =>
    intro s t hp hu hmem
    rcases Path.inv hp with ⟨h1, -⟩ | ⟨l', u, ms, hls, hstep, hp1, hrest⟩
    · cases h1
    · injection hls with hl1 hls2
      subst hl1
      subst hls2
      obtain ⟨hinv, hform⟩ := seg_step_form hf hc hu hstep hp1
      have hmem' : ∀ l' ∈ ls.filter (impl M0 p0 h).shown,
          l' = some sendLabel ∨ l' = some (noiseLabel 0 1) := by
        intro l' hl'
        apply hmem
        have hl2 := List.mem_filter.mp hl'
        exact List.mem_filter.mpr ⟨List.mem_cons_of_mem _ hl2.1, hl2.2⟩
      obtain ⟨hsteps, hinv2⟩ := ih hrest hinv hmem'
      refine ⟨fun l' hl' => ?_, hinv2⟩
      simp only [List.mem_cons] at hl'
      rcases hform with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨⟨pc, n, sc, ds, hspec⟩, -⟩
      · rcases hl' with rfl | hl'
        · exact Or.inl rfl
        · exact hsteps l' hl'
      · rcases hl' with rfl | hl'
        · exact Or.inr rfl
        · exact hsteps l' hl'
      · subst hspec
        have hshown : (impl M0 p0 h).shown (some (.spec 0 pc n 0 0 sc ds, false)) = true :=
          impl_shown_spec
        have hmem1 := hmem _ (List.mem_filter.mpr ⟨List.mem_cons_self, hshown⟩)
        rcases hmem1 with hm1 | hm1
        · simp only [sendLabel] at hm1
          injection hm1 with hm1a
          have hm1b := congrArg Prod.fst hm1a
          cases hm1b
        · simp only [noiseLabel] at hm1
          injection hm1 with hm1a
          have hm1b := congrArg Prod.fst hm1a
          cases hm1b

/-- The steps of a unit segment of context `0` at `p0`. -/
theorem seg_steps {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {s t : CSys} {ls : List (Option (impl M0 p0 h).Label)}
    (hp : Path (impl M0 p0 h) (unitPred h 0) s ls t) (hu : P0Inv s)
    (hmem : ∀ l ∈ ls.filter (impl M0 p0 h).shown,
      l = some sendLabel ∨ l = some (noiseLabel 0 1)) :
    (∀ l ∈ ls, l = some sendLabel ∨ l = some jumpLabel) ∧ P0Inv t :=
  seg_steps_aux hf hc ls hp hu hmem

/-- A unit segment of context `0` at `p0` from program counter `0` with at most one visible
    step is the send alone (ending at `1`) or the send with its jump (ending at `0`). -/
theorem seg_cases {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {s t : CSys} {ls : List (Option (impl M0 p0 h).Label)}
    (hp : Path (impl M0 p0 h) (unitPred h 0) s ls t) (hu : P0Inv s)
    (hpc : (s.ctl 0).pc = 0) (hne : ls ≠ [])
    (hvc : (ls.filter (impl M0 p0 h).visible).length ≤ 1)
    (hmem : ∀ l ∈ ls.filter (impl M0 p0 h).shown,
      l = some sendLabel ∨ l = some (noiseLabel 0 1)) :
    (ls = [some sendLabel] ∧ (t.ctl 0).pc = 1 ∧ P0Inv t) ∨
    (ls = [some sendLabel, some jumpLabel] ∧ (t.ctl 0).pc = 0 ∧ P0Inv t) := by
  obtain ⟨hsteps, hinv2⟩ := seg_steps hf hc hp hu hmem
  have hmemls : ∀ l ∈ ls, l = some sendLabel ∨ l = some jumpLabel := hsteps
  rcases Path.inv hp with ⟨h1, -⟩ | ⟨l1, u1, ms1, rfl, hstep1, -, hrest1⟩
  · exact absurd h1 hne
  · have hl1 := hmemls _ List.mem_cons_self
    obtain ⟨-, -, hsendPc1, hjumpPc1, -, -, -⟩ := implStep_p0_class hf hc hu hstep1
    have hl1s : l1 = some sendLabel := by
      rcases hl1 with h | h
      · exact h
      · have hpc1 := (hjumpPc1 h).1
        rw [hpc] at hpc1
        cases hpc1
    subst hl1s
    have hpcu1 : (u1.ctl 0).pc = 1 := (hsendPc1 rfl).2
    have hu1 : P0Inv u1 := (implStep_p0_class hf hc hu hstep1).1
    rcases Path.inv hrest1 with ⟨rfl, rfl⟩ | ⟨l2, u2, ms2, rfl, hstep2, -, hrest2⟩
    · exact Or.inl ⟨rfl, hpcu1, hinv2⟩
    · have hl2 := hmemls _ (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨-, -, hsendPc2, hjumpPc2, -, -, -⟩ := implStep_p0_class hf hc hu1 hstep2
      have hl2j : l2 = some jumpLabel := by
        rcases hl2 with h | h
        · have hpc0 := (hsendPc2 h).1
          rw [hpcu1] at hpc0
          cases hpc0
        · exact h
      subst hl2j
      have hpcu2 : (u2.ctl 0).pc = 0 := (hjumpPc2 rfl).2
      have hu2 : P0Inv u2 := (implStep_p0_class hf hc hu1 hstep2).1
      rcases Path.inv hrest2 with ⟨rfl, rfl⟩ | ⟨l3, u3, ms3, rfl, hstep3, -, -⟩
      · exact Or.inr ⟨rfl, hpcu2, hinv2⟩
      · have hl3 := hmemls _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        obtain ⟨-, -, hsendPc3, hjumpPc3, -, -, -⟩ := implStep_p0_class hf hc hu2 hstep3
        have hl3s : l3 = some sendLabel := by
          rcases hl3 with h | h
          · exact h
          · have hpc1 := (hjumpPc3 h).1
            rw [hpcu2] at hpc1
            cases hpc1
        subst hl3s
        have hvc2 : ((some sendLabel :: some jumpLabel :: some sendLabel :: ms3).filter
            (impl M0 p0 h).visible).length ≤ 1 := hvc
        have hlen : ((some sendLabel :: some jumpLabel :: some sendLabel :: ms3).filter
            (impl M0 p0 h).visible) =
            ([some sendLabel, some sendLabel] : List (Option (impl M0 p0 h).Label)) ++
              ms3.filter (impl M0 p0 h).visible := rfl
        rw [hlen] at hvc2
        simp only [List.length_append, List.length_cons, List.length_nil] at hvc2
        exact absurd hvc2 (by omega)

/-- Sending and noise labels release no context. -/
theorem releases_false {h : Hw} {o : List (Option (impl M0 p0 h).Label)}
    (hmem : ∀ l ∈ o, l = some sendLabel ∨ l = some (noiseLabel 0 1)) (d : Nat) :
    Releases (impl M0 p0 h) d o = false := by
  have hbeq : ∀ d : Nat, ((none : Option Nat) == some d) = false := fun d => rfl
  apply List.any_eq_false.mpr
  intro l hl
  rcases hmem l hl with rfl | rfl
  · have e1 : ((impl M0 p0 h).forces (some sendLabel : Option (impl M0 p0 h).Label) == some d ||
        (impl M0 p0 h).endsAll (some sendLabel : Option (impl M0 p0 h).Label)) = false := by
      rw [impl_forces_send, impl_endsAll_send, hbeq]
      rfl
    intro hcon
    cases e1.symm.trans hcon
  · have e1 : ((impl M0 p0 h).forces (some (noiseLabel 0 1) : Option (impl M0 p0 h).Label) ==
        some d ||
        (impl M0 p0 h).endsAll (some (noiseLabel 0 1) : Option (impl M0 p0 h).Label)) =
        false := by
      rw [impl_forces_noise, impl_endsAll_noise, hbeq]
      rfl
    intro hcon
    cases e1.symm.trans hcon

/-- A suspended context `0` whose segment labels are only sends and the chosen noise is never
    released: an ideal run with `0` suspended cannot end in a state that is `Done` for `0`. -/
theorem susp_zero_aux {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {E : Nat → Prop} :
    ∀ {susp : List Nat} {s : CSys}
    {obs : List (Option (impl M0 p0 h).Label)} {t' : CSys},
    IRun (impl M0 p0 h) E susp s obs t' →
    0 ∈ susp → P0Inv s →
    (∀ l ∈ obs, l = some sendLabel ∨ l = some (noiseLabel 0 1)) →
    (E 0 → ¬ Done (impl M0 p0 h) 0 t') → Done (impl M0 p0 h) 0 t' → False
  | _, _, _, _, .nil _ hn => fun hsusp _ _ hE0 hdone => (hE0 (hn 0 hsusp)) hdone
  | susp, s, _, t', .cons hs hk rest => by
      intro hsusp hu hmem hE0 hdone
      rename_i k u o os
      have hrel : ∀ d, Releases (impl M0 p0 h) d o = false :=
        fun d => releases_false (fun l hl => hmem l (List.mem_append_left os hl)) d
      have hfilter : susp.filter (fun d => !Releases (impl M0 p0 h) d o) = susp := by
        apply List.filter_eq_self.mpr
        intro d _
        rw [hrel d]
        rfl
      have h0mem : 0 ∈ susp.filter (fun d => !Releases (impl M0 p0 h) d o) := by
        rw [hfilter]
        exact hsusp
      obtain ⟨ls, hpath, -⟩ := IStep.sound hs
      have hu2 : P0Inv u := (path_p0_class hf hc hpath hu).1
      exact susp_zero_aux hf hc rest h0mem hu2
        (fun l hl => hmem l (List.mem_append_right o hl)) hE0 hdone
  | susp, s, _, t', .part hunits hne hcnot rest => by
      intro hsusp hu hmem hE0 hdone
      rename_i c u ls os
      obtain ⟨n, hup, -⟩ := hunits
      have hrel : ∀ d, Releases (impl M0 p0 h) d (ls.filter (impl M0 p0 h).shown) = false :=
        fun d => releases_false (fun l hl => hmem l (List.mem_append_left os hl)) d
      have hfilter : susp.filter
          (fun d => !Releases (impl M0 p0 h) d (ls.filter (impl M0 p0 h).shown)) = susp := by
        apply List.filter_eq_self.mpr
        intro d _
        rw [hrel d]
        rfl
      have h0mem : 0 ∈ c :: susp.filter
          (fun d => !Releases (impl M0 p0 h) d (ls.filter (impl M0 p0 h).shown)) := by
        apply List.mem_cons_of_mem
        rw [hfilter]
        exact hsusp
      have hu2 : P0Inv u :=
        (path_p0_class hf hc (Path.mono (fun _ _ _ => True.intro) hup.path) hu).1
      exact susp_zero_aux hf hc rest h0mem hu2
        (fun l hl => hmem l (List.mem_append_right (ls.filter (impl M0 p0 h).shown) hl))
        hE0 hdone

/-- A suspended context `0` whose segment labels are only sends and the chosen noise is never
    released: an ideal run with `0` suspended cannot end in a state that is `Done` for `0`. -/
theorem susp_zero_false {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {susp : List Nat} {s : CSys} {obs : List (Option (impl M0 p0 h).Label)} {t' : CSys}
    (hrun : IRun (impl M0 p0 h) (fun c => ¬ Done (impl M0 p0 h) c t') susp s obs t')
    (hsusp : 0 ∈ susp) (hu : P0Inv s)
    (hmem : ∀ l ∈ obs, l = some sendLabel ∨ l = some (noiseLabel 0 1))
    (hdone : Done (impl M0 p0 h) 0 t') : False :=
  susp_zero_aux hf hc hrun hsusp hu hmem (fun hh => hh) hdone

end Gabbro.Core.Goal
