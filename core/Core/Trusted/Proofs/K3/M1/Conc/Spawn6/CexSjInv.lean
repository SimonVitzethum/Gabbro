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
  at `p_spawnjoin` as steps of `implB` (assignment K3-W6b): a path of `implB`
  appends its events to its start list, so its labels are read off its end
  list (`mb_path_label_at`, `mb_path_labels_det`); a suspended context takes
  no step in an ideal run (`mb_first_not_susp`). The eleven steps of
  `xSjCex` follow from its `execsB` proof, and at six of its prefixes context
  `0` or `1` is not `Done` because its next step is a tick or a touch.
-/

theorem mb_step_det {E : Execution → Prop} {s u : List Ev}
    {l l' : Option (implB E (fun _ => false) none).Label}
    (h1 : (implB E (fun _ => false) none).step s l u)
    (h2 : (implB E (fun _ => false) none).step s l' u) : l = l' := by
  obtain ⟨e, x, -, -, hu1, hl1⟩ := h1
  obtain ⟨e', x', -, -, hu2, hl2⟩ := h2
  have heq : s ++ [e] = s ++ [e'] := hu1.symm.trans hu2
  have hg := congrArg (fun l : List Ev => l[s.length]?) heq
  simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero] at hg
  have hee : e = e' := Option.some.inj hg
  rw [hl1, hl2, hee]

theorem mb_path_append_form {E : Execution → Prop}
    {P : List Ev → Option (Ev × Bool) → Prop} :
    ∀ {s ls t}, Path (implB E (fun _ => false) none) P s ls t →
      ∃ evs, t = s ++ evs ∧ evs.length = ls.length
  | _, _, _, .nil _ => ⟨[], rfl, rfl⟩
  | _, _, _, .cons hs _ rest => by
      obtain ⟨e, x, -, -, rfl, -⟩ := hs
      obtain ⟨evs, rfl, hlen⟩ := mb_path_append_form rest
      exact ⟨e :: evs, by simp [List.append_assoc], by simp [hlen]⟩

theorem mb_path_length {E : Execution → Prop}
    {P : List Ev → Option (Ev × Bool) → Prop} :
    ∀ {s ls t}, Path (implB E (fun _ => false) none) P s ls t →
      t.length = s.length + ls.length
  | _, _, _, .nil _ => rfl
  | _, _, _, .cons hs _ rest => by
      obtain ⟨e, x, -, -, rfl, -⟩ := hs
      have ih := mb_path_length rest
      simp only [List.length_append, List.length_singleton, List.length_cons] at ih ⊢
      omega

theorem mb_path_label_at {E : Execution → Prop}
    {P : List Ev → Option (Ev × Bool) → Prop} :
    ∀ {s ls t}, Path (implB E (fun _ => false) none) P s ls t → ∀ {i}, i < ls.length →
      ls[i]? = some (((t[s.length + i]?).getD .crash).untimed,
        ((t[s.length + i]?).getD .crash).shown (fun _ => false) none
          (t.take (s.length + i)))
  | _, _, _, .nil _, hi => by simp at hi
  | _, _, _, .cons hs _ rest ih => by
      obtain ⟨e, x, -, -, hu, hl⟩ := hs
      subst hu
      intro i hi
      cases i with
      | zero =>
        obtain ⟨evs, ht, -⟩ := mb_path_append_form rest
        subst ht
        have hget : ((s ++ [e]) ++ evs)[s.length + 0]? = some e := by
          rw [Nat.add_zero]
          simp only [List.getElem?_append_left (by simp), List.getElem?_append_right
            (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
        have htake : ((s ++ [e]) ++ evs).take (s.length + 0) = s := by
          rw [Nat.add_zero, List.append_assoc, List.take_left']
        simp only [List.getElem?_cons_zero, Nat.add_zero, hget, htake, hl,
          Option.getD_some]
      | succ i =>
        have hi' : i < ls.length := by
          simp only [List.length_cons] at hi
          omega
        have hidx : s.length + (i + 1) = (s ++ [e]).length + i := by
          simp only [List.length_append, List.length_singleton]
          omega
        rw [hidx]
        simp only [List.getElem?_cons_succ]
        exact ih hi'

theorem mb_path_labels_det {E : Execution → Prop}
    {P : List Ev → Option (Ev × Bool) → Prop} {s t : List Ev}
    {ls ls' : List (Option (Ev × Bool))}
    (h1 : Path (implB E (fun _ => false) none) P s ls t)
    (h2 : Path (implB E (fun _ => false) none) P s ls' t) : ls = ls' := by
  have hlen : ls.length = ls'.length := by
    have ha := mb_path_length h1
    have hb := mb_path_length h2
    omega
  apply List.ext_getElem?
  intro i
  by_cases hi : i < ls.length
  · rw [mb_path_label_at h1 hi, mb_path_label_at h2 (by omega)]
  · have h1' : ls[i]? = none := List.getElem?_eq_none_iff.mpr (by omega)
    have h2' : ls'[i]? = none := List.getElem?_eq_none_iff.mpr (by omega)
    rw [h1', h2']

theorem mb_path_end_prefix {E : Execution → Prop}
    {P : List Ev → Option (Ev × Bool) → Prop} {s ls u rest t : List Ev}
    {lsl lsr : List (Option (Ev × Bool))}
    (h1 : Path (implB E (fun _ => false) none) P s lsl u)
    (h2 : Path (implB E (fun _ => false) none) P u lsr t) :
    u = t.take (s.length + lsl.length) := by
  obtain ⟨evs1, hu, hlen1⟩ := mb_path_append_form h1
  obtain ⟨evs2, ht, -⟩ := mb_path_append_form h2
  subst hu
  subst ht
  rw [List.append_assoc, ← hlen1]
  simp only [List.take_append_of_le_length (show s.length ≤ s.length + evs1.length by omega),
    List.take_of_length_le (show s.length ≤ s.length + evs1.length by omega),
    Nat.add_sub_cancel_left, List.take_left']

theorem mb_unitpath_first {M : IdealRun.Impl} {c : Nat}
    {P : M.State → Option M.Label → Prop} {s t : M.State} {l : Option M.Label}
    {ls : List (Option M.Label)} {n : Nat}
    (h : UnitPath M c P s (l :: ls) t n) :
    ∃ u n', M.step s l u ∧ P s l ∧ UnitPath M c P u ls t n' ∧
      n = n' + (if M.visible l && !M.midCan s l c then 1 else 0) := by
  cases h with
  | cons hs hp rest => exact ⟨_, _, hs, hp, rest, rfl⟩

theorem mb_first_not_susp {E : Execution → Prop} {E' : Nat → Prop} :
    ∀ {susp : List Nat} {s t : List Ev} {obs : List (Option (Ev × Bool))}
      {l : Option (Ev × Bool)} {ls : List (Option (Ev × Bool))} {c : Nat},
      IRun (implB E (fun _ => false) none) E' susp s obs t →
      Path (implB E (fun _ => false) none) (fun _ _ => True) s (l :: ls) t →
      (implB E (fun _ => false) none).actor s l = some c → c ∈ susp → False
  | _, _, _, _, _, _, _, .nil _ _, hp, _, _ => by
      have hlen := mb_path_length hp
      simp only [List.length_cons] at hlen
      omega
  | _, _, _, _, _, _, _, .cons hs hk rest, hp, hactor, hmem => by
      rcases IStep.inv hs with ⟨c', ls', rfl, -, hunit⟩ | ⟨l0, rfl, -, hstep0, hactor0⟩
      · obtain ⟨-, ⟨n, hup, -⟩, -⟩ := hunit
        obtain ⟨ts, htail, -⟩ := IRun.sound rest
        have hpath : Path (implB E (fun _ => false) none) (fun _ _ => True) _ (ls' ++ ts) _ :=
          Path.append (Path.mono (fun _ _ => trivial) hup.path) htail
        have hlabels := mb_path_labels_det hp hpath
        cases ls' with
        | nil => exact absurd rfl hunit.1
        | cons l'' ls'' =>
          injection hlabels with hl1 _
          subst hl1
          obtain ⟨u', n', hs', hP, -, -⟩ := mb_unitpath_first hup
          rcases hP with ⟨hactor', -⟩ | ⟨hactor', -⟩
          · have hcc : c' = c := Option.some.inj (hactor'.symm.trans hactor)
            subst hcc
            exact hk c rfl hmem
          · rw [hactor] at hactor'
            cases hactor'
      · obtain ⟨ts, htail, -⟩ := IRun.sound rest
        have hpath : Path (implB E (fun _ => false) none) (fun _ _ => True) _
            ([l0] ++ ts) _ :=
          Path.append (Path.cons hstep0 trivial (Path.nil _)) htail
        have hlabels := mb_path_labels_det hp hpath
        injection hlabels with hl1 _
        subst hl1
        rw [hactor] at hactor0
        cases hactor0
  | _, _, _, _, _, _, _, .part hex hne hcnot rest, hp, hactor, hmem => by
      obtain ⟨n, hup, -⟩ := hex
      obtain ⟨ts, htail, -⟩ := IRun.sound rest
      have hpath : Path (implB E (fun _ => false) none) (fun _ _ => True) _ (_ ++ ts) _ :=
        Path.append (Path.mono (fun _ _ => trivial) hup.path) htail
      have hlabels := mb_path_labels_det hp hpath
      obtain ⟨l', ls', hls⟩ := List.exists_cons_of_ne_nil hne
      subst hls
      injection hlabels with hl1 _
      subst hl1
      obtain ⟨u', n', hs', hP, -, -⟩ := mb_unitpath_first hup
      rcases hP with ⟨hactor', -⟩ | ⟨hactor', -⟩
      · have hcc := Option.some.inj (hactor'.symm.trans hactor)
        subst hcc
        exact hcnot hmem
      · rw [hactor] at hactor'
        cases hactor'
  | _, _, _, _, _, _, _, .split hup1 hne1 hcnot hmid hrel hfp hup2 hne2 hsum hdone htail,
      hp, hactor, hmem => by
      obtain ⟨ms, hq, -⟩ := IRun.sound hmid
      obtain ⟨ts, ht, -⟩ := IRun.sound htail
      have hpath := Path.append (Path.append (Path.append
        (Path.mono (fun _ _ => trivial) hup1.path) hq)
        (Path.mono (fun _ _ => trivial) hup2.path)) ht
      have hlabels := mb_path_labels_det hp hpath
      obtain ⟨l', ls₁', hls1⟩ := List.exists_cons_of_ne_nil hne1
      subst hls1
      injection hlabels with hl1 _
      subst hl1
      obtain ⟨u'', n', hs', hP, -, -⟩ := mb_unitpath_first hup1
      rcases hP with ⟨hactor', -⟩ | ⟨hactor', -⟩
      · have hcc := Option.some.inj (hactor'.symm.trans hactor)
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

theorem sjCex_take_snoc {α : Type} (l : List α) (k : Nat) (hk : k < l.length) :
    l.take k ++ [l[k]'hk] = l.take (k + 1) := by
  revert hk
  induction k generalizing l with
  | zero =>
    intro hk
    cases l with
    | nil => simp at hk
    | cons a l' => rfl
  | succ n ih =>
    intro hk
    cases l with
    | nil => simp at hk
    | cons a l' =>
      have hk' : n < l'.length := by simpa using hk
      show (a :: l'.take n) ++ [l'[n]'hk'] = a :: l'.take (n + 1)
      rw [List.cons_append, ih l' hk']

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
  refine ⟨evsSjCex[k]'(by
    simp only [evsSjCex, List.length_cons, List.length_nil]; omega), xSjCex,
    ⟨h.wall, hexec⟩, ?_, ?_, ?_⟩
  · rw [sjCex_take_snoc]
    exact sjCex_startsWith_take _ (by omega)
  · exact (sjCex_take_snoc evsSjCex k hk).symm
  · interval_cases k <;> rfl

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
      have hlen2 : (sjCexLabs.drop k).length = 11 - k := by
        rw [List.length_drop, hlen]
      intro hnil
      rw [hnil] at hlen2
      simp only [List.length_nil] at hlen2
      omega
    obtain ⟨a, l', hl'⟩ := List.exists_cons_of_ne_nil hne
    have ha : a = sjCexLabs[k]'(by rw [hlen]; omega) := by
      have h0 := congrArg (fun l : List (Option (Ev × Bool)) => l[0]?) hl'
      simp only [List.getElem?_drop, List.getElem?_cons_zero, Nat.add_zero] at h0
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
