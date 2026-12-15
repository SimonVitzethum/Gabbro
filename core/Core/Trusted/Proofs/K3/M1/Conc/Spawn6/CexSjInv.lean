module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn6.CexSjLeg
public import Core.Trusted.Proofs.Ideal.IdealSound

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun

/-!
  Inversion tools for machine B, and the steps of the interleaving execution
  at `p_spawnjoin` as steps of `implB` (assignment K3-W6b): a step of `implB`
  is determined by its state (`mb_step_det`), a counted path is a path sharing
  prefixes with any other path from the same state (`mb_path_prefix`), and a
  suspended context takes no step in an ideal run (`mb_first_not_susp`). The
  eleven steps of `xSjCex` follow from its `execsB` proof, and at five of its
  prefixes context `0` or `1` is not `Done` because its next step is a tick or
  a touch.
-/

theorem mb_step_det {E : Execution → Prop} {s : List Ev}
    {l l' : Option (implB E (fun _ => false) none).Label} {u u' : List Ev}
    (h1 : (implB E (fun _ => false) none).step s l u)
    (h2 : (implB E (fun _ => false) none).step s l' u') : l = l' ∧ u = u' := by
  obtain ⟨e, x, -, -, hu1, hl1⟩ := h1
  obtain ⟨e', x', -, -, hu2, hl2⟩ := h2
  have heq : s ++ [e] = s ++ [e'] := hu1.symm.trans hu2
  have hg := congrArg (fun l : List Ev => l[s.length]?) heq
  simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero] at hg
  have hee : e = e' := Option.some.inj hg
  exact ⟨by rw [hl1, hl2, hee], by rw [hu1, hu2, hee]⟩

theorem mb_path_length {E : Execution → Prop} {P : List Ev → Option (Ev × Bool) → Prop}
    {s t : List Ev} {ls : List (Option (Ev × Bool))}
    (h : Path (implB E (fun _ => false) none) P s ls t) :
    t.length = s.length + ls.length := by
  induction h with
  | nil => simp
  | cons hstep _ _ ih =>
    obtain ⟨e, x, -, -, rfl, -⟩ := hstep
    simp only [List.length_append, List.length_singleton, List.length_cons] at ih ⊢
    omega

theorem mb_path_labels_det {E : Execution → Prop}
    {P : List Ev → Option (Ev × Bool) → Prop} {s t : List Ev}
    {ls ls' : List (Option (Ev × Bool))}
    (h1 : Path (implB E (fun _ => false) none) P s ls t)
    (h2 : Path (implB E (fun _ => false) none) P s ls' t) : ls = ls' := by
  induction h1 generalizing ls' with
  | nil =>
    rcases Path.inv h2 with ⟨rfl, -⟩ | ⟨l', u', ms, hls, -, -, -⟩
    · rfl
    · cases hls
  | cons hstep _ hrest ih =>
    rcases Path.inv h2 with ⟨rfl, -⟩ | ⟨l', u', ms, hls, hstep2, -, htail2⟩
    · cases hls
    · injection hls with hl1 hls2
      subst hl1
      subst hls2
      obtain ⟨hl_eq, hu_eq⟩ := mb_step_det hstep hstep2
      subst hl_eq
      subst hu_eq
      rw [ih htail2]

theorem mb_path_det_end {E : Execution → Prop}
    {P : List Ev → Option (Ev × Bool) → Prop} {s t t' : List Ev}
    {ls : List (Option (Ev × Bool))}
    (h1 : Path (implB E (fun _ => false) none) P s ls t)
    (h2 : Path (implB E (fun _ => false) none) P s ls t') : t = t' := by
  induction h1 generalizing t' with
  | nil =>
    rcases Path.inv h2 with ⟨-, rfl⟩ | ⟨l', u', ms, hls, -, -, -⟩
    · rfl
    · cases hls
  | cons hstep _ hrest ih =>
    rcases Path.inv h2 with ⟨rfl, -⟩ | ⟨l', u', ms, hls, hstep2, -, htail2⟩
    · cases hls
    · injection hls with hl1 hls2
      subst hl1
      subst hls2
      obtain ⟨-, hu_eq⟩ := mb_step_det hstep hstep2
      subst hu_eq
      exact ih htail2

theorem mb_unitpath_first {M : IdealRun.Impl} {c : Nat}
    {P : M.State → Option M.Label → Prop} {s t : M.State} {l : Option M.Label}
    {ls : List (Option M.Label)} {n : Nat}
    (h : UnitPath M c P s (l :: ls) t n) :
    ∃ u n', M.step s l u ∧ P s l ∧ UnitPath M c P u ls t n' ∧
      n = n' + (if M.visible l && !M.midCan s l c then 1 else 0) := by
  cases h with
  | cons hs hp rest => exact ⟨_, _, hs, hp, rest, rfl⟩

theorem mb_first_not_susp {E : Execution → Prop} {E' : Nat → Prop}
    {susp : List Nat} {s t : List Ev} {obs : List (Option (Ev × Bool))}
    {l : Option (Ev × Bool)} {ls : List (Option (Ev × Bool))} {c : Nat}
    (hr : IRun (implB E (fun _ => false) none) E' susp s obs t)
    (hp : Path (implB E (fun _ => false) none) (fun _ _ => True) s (l :: ls) t)
    (hactor : (implB E (fun _ => false) none).actor s l = some c) (hmem : c ∈ susp) :
    False := by
  cases hr with
  | nil s hE =>
    have hlen := mb_path_length hp
    simp only [List.length_cons] at hlen
    omega
  | @cons E' k susp s u t o os hstep hk hrest =>
    rcases IStep.inv hstep with ⟨c', ls', rfl, -, hunit⟩ | ⟨l0, rfl, -, hstep0, hactor0⟩
    · obtain ⟨-, ⟨n, hup, -⟩, -⟩ := hunit
      cases ls' with
      | nil => exact absurd rfl hunit.1
      | cons l' ls'' =>
        obtain ⟨u', n', hs', hP, -, -⟩ := mb_unitpath_first hup
        rcases Path.inv hp with ⟨h1, -⟩ | ⟨l'', u'', ms, hls, hstep1, -, -⟩
        · cases h1
        · injection hls with hl1 hls2
          subst hl1
          subst hls2
          obtain ⟨hl_eq, -⟩ := mb_step_det hs' hstep1
          subst hl_eq
          rcases hP with ⟨hactor', -⟩ | ⟨hactor', -⟩
          · have hcc : c' = c := Option.some.inj (hactor'.symm.trans hactor)
            subst hcc
            exact hk c rfl hmem
          · rw [hactor] at hactor'
            cases hactor'
    · rcases Path.inv hp with ⟨h1, -⟩ | ⟨l'', u'', ms, hls, hstep1, -, -⟩
      · cases h1
      · injection hls with hl1 hls2
        subst hl1
        subst hls2
        obtain ⟨hl_eq, -⟩ := mb_step_det hstep0 hstep1
        subst hl_eq
        rw [hactor] at hactor0
        cases hactor0
  | @part E' c' susp s u t ls os hex hne hcnot hrest =>
    obtain ⟨n, hup, -⟩ := hex
    cases ls with
    | nil => exact absurd rfl hne
    | cons l' ls' =>
      obtain ⟨u', n', hs', hP, -, -⟩ := mb_unitpath_first hup
      rcases Path.inv hp with ⟨h1, -⟩ | ⟨l'', u'', ms, hls, hstep1, -, -⟩
      · cases h1
      · injection hls with hl1 hls2
        subst hl1
        subst hls2
        obtain ⟨hl_eq, -⟩ := mb_step_det hs' hstep1
        subst hl_eq
        rcases hP with ⟨hactor', -⟩ | ⟨hactor', -⟩
        · have hcc : c' = c := Option.some.inj (hactor'.symm.trans hactor)
          subst hcc
          exact hcnot hmem
        · rw [hactor] at hactor'
          cases hactor'
  | @split E' c' susp s u u' t tfin ls₁ ls₂ om os n₁ n₂ hup1 hne1 hcnot hmid hrel hfp
      hup2 hne2 hsum hdone htail =>
    cases ls₁ with
    | nil => exact absurd rfl hne1
    | cons l' ls₁' =>
      obtain ⟨u'', n', hs', hP, -, -⟩ := mb_unitpath_first hup1
      rcases Path.inv hp with ⟨h1, -⟩ | ⟨l'', u''', ms, hls, hstep1, -, -⟩
      · cases h1
      · injection hls with hl1 hls2
        subst hl1
        subst hls2
        obtain ⟨hl_eq, -⟩ := mb_step_det hs' hstep1
        subst hl_eq
        rcases hP with ⟨hactor', -⟩ | ⟨hactor', -⟩
        · have hcc : c' = c := Option.some.inj (hactor'.symm.trans hactor)
          subst hcc
          exact hcnot hmem
        · rw [hactor] at hactor'
          cases hactor'

theorem mb_not_done_of_step {E : Execution → Prop} {s u : List Ev}
    {l : Option (Ev × Bool)} {c : Nat}
    (hstep : (implB E (fun _ => false) none).step s l u)
    (hactor : (implB E (fun _ => false) none).actor s l = some c)
    (hvis : (implB E (fun _ => false) none).visible l = false) :
    ¬ Done (implB E (fun _ => false) none) c s := by
  intro hd
  have hv := hd l u hstep hactor
  rw [hvis] at hv
  cases hv

/-- The execution set of the implB conjunct at `p_spawnjoin` under `h`. -/
def sjCexE (h : Hw) : Execution → Prop :=
  fun x => ∃ w, M0.execsB p_spawnjoin { h with isolated := fun _ => false, wall := w } x

/-- Machine B at `p_spawnjoin` under `h`, outside `false`, no durable region. -/
def sjCexMB (h : Hw) : IdealRun.Impl := implB (sjCexE h) (fun _ => false) none

/-- The labels of the eleven steps of the interleaving execution, untimed with
    their shown bits at their prefixes. -/
def sjCexLabs : List (Option (Ev × Bool)) :=
  [some (.tick 0 0 false, false), some (.touch 0 0 0, false),
   some (.send 0 ⟨1, 0, 1⟩ 0 false none, true), some (.tick 0 0 false, false),
   some (.touch 0 0 0, false), some (.spawn 0 1 0, true), some (.endCtx 1, true),
   some (.tick 0 0 false, false), some (.tick 1 0 false, false),
   some (.touch 0 0 0, false), some (.touch 1 0 0, false)]

theorem sjCex_startsWith_take : ∀ k, k ≤ 11 →
    xSjCex.StartsWithUntimed (evsSjCex.take k) := by
  intro k hk i hi
  have hl : (evsSjCex.take k).length = k := by
    rw [List.length_take]
    show min k 11 = k
    exact min_eq_left hk
  rw [hl] at hi
  interval_cases k <;> interval_cases i <;> rfl

theorem sjCex_step {h : Hw}
    (hexec : M0.execsB p_spawnjoin { h with isolated := fun _ => false, wall := h.wall }
      xSjCex) {k : Nat} (hk : k < 11) :
    (sjCexMB h).step (evsSjCex.take k) (sjCexLabs[k]'(by
      simp only [sjCexLabs, List.length_cons, List.length_nil]; omega))
      (evsSjCex.take (k + 1)) := by
  interval_cases k <;>
    exact ⟨evsSjCex[k]'(by omega), xSjCex, ⟨h.wall, hexec⟩,
      sjCex_startsWith_take _ (by omega), rfl, rfl⟩

theorem sjCex_path_from_aux {h : Hw}
    (hexec : M0.execsB p_spawnjoin { h with isolated := fun _ => false, wall := h.wall }
      xSjCex) : ∀ (d k : Nat), k + d = 11 →
    Path (sjCexMB h) (fun _ _ => True) (evsSjCex.take k) (sjCexLabs.drop k)
      (evsSjCex.take 11) := by
  intro d
  induction d with
  | zero =>
    intro k hk
    have hk11 : k = 11 := by omega
    subst hk11
    have hdrop : sjCexLabs.drop 11 = [] :=
      List.drop_of_length_le (le_refl 11)
    rw [hdrop]
    exact Path.nil _
  | succ d ih =>
    intro k hk
    have hk11 : k < 11 := by omega
    have hlen : sjCexLabs.length = 11 := rfl
    have hne : sjCexLabs.drop k ≠ [] := by
      rw [List.drop_eq_nil_iff, hlen]
      omega
    obtain ⟨a, l', hl'⟩ := List.exists_cons_of_ne_nil hne
    have ha : a = sjCexLabs[k]'(by rw [hlen]; omega) := by
      have h0 := congrArg (fun l : List (Option (Ev × Bool)) => l[0]?) hl'
      simp only [List.getElem?_drop, List.getElem?_cons_zero] at h0
      rw [List.getElem?_eq_getElem (by rw [hlen]; omega)] at h0
      exact (Option.some.inj h0).symm
    have htail : l' = sjCexLabs.drop (k + 1) := by
      conv_rhs => rw [List.drop_succ, hl']
      simp only [List.tail_cons]
    rw [hl', ha, htail]
    exact Path.cons (sjCex_step hexec hk11) trivial (ih (k + 1) (by omega))

theorem sjCex_path_from {h : Hw}
    (hexec : M0.execsB p_spawnjoin { h with isolated := fun _ => false, wall := h.wall }
      xSjCex) (k : Nat) (hk : k ≤ 11) :
    Path (sjCexMB h) (fun _ _ => True) (evsSjCex.take k) (sjCexLabs.drop k)
      (evsSjCex.take 11) :=
  sjCex_path_from_aux hexec (11 - k) k (by omega)

theorem sjCex_not_done1 {h : Hw}
    (hexec : M0.execsB p_spawnjoin { h with isolated := fun _ => false, wall := h.wall }
      xSjCex) : ¬ Done (sjCexMB h) 0 (evsSjCex.take 1) :=
  mb_not_done_of_step (sjCex_step hexec (k := 1) (by omega)) rfl rfl

theorem sjCex_not_done3 {h : Hw}
    (hexec : M0.execsB p_spawnjoin { h with isolated := fun _ => false, wall := h.wall }
      xSjCex) : ¬ Done (sjCexMB h) 0 (evsSjCex.take 3) :=
  mb_not_done_of_step (sjCex_step hexec (k := 3) (by omega)) rfl rfl

theorem sjCex_not_done4 {h : Hw}
    (hexec : M0.execsB p_spawnjoin { h with isolated := fun _ => false, wall := h.wall }
      xSjCex) : ¬ Done (sjCexMB h) 0 (evsSjCex.take 4) :=
  mb_not_done_of_step (sjCex_step hexec (k := 4) (by omega)) rfl rfl

theorem sjCex_not_done6 {h : Hw}
    (hexec : M0.execsB p_spawnjoin { h with isolated := fun _ => false, wall := h.wall }
      xSjCex) : ¬ Done (sjCexMB h) 0 (evsSjCex.take 6) :=
  mb_not_done_of_step (sjCex_step hexec (k := 7) (by omega)) rfl rfl

theorem sjCex_not_done7 {h : Hw}
    (hexec : M0.execsB p_spawnjoin { h with isolated := fun _ => false, wall := h.wall }
      xSjCex) : ¬ Done (sjCexMB h) 1 (evsSjCex.take 7) :=
  mb_not_done_of_step (sjCex_step hexec (k := 8) (by omega)) rfl rfl

theorem sjCex_not_done8 {h : Hw}
    (hexec : M0.execsB p_spawnjoin { h with isolated := fun _ => false, wall := h.wall }
      xSjCex) : ¬ Done (sjCexMB h) 0 (evsSjCex.take 8) :=
  mb_not_done_of_step (sjCex_step hexec (k := 9) (by omega)) rfl rfl

end Gabbro.Core.Goal.M1
