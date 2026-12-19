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
  list (`mb_path_label_at`, `mb_path_labels_det`), proved by induction on the
  label list. The steps of `xSjCex` follow from its `execsB` proof, and at
  three prefixes context `0` is not `Done` because its very next step is a
  tick or a touch.
-/

theorem mb_path_append_form {code : Code} {E : Execution → Prop}
    {P : List Ev → Option (Ev × Bool) → Prop} :
    ∀ {s : List Ev} {ls : List (Option (Ev × Bool))} {t : List Ev},
      Path (implB code E (fun _ => false) none) P s ls t →
      ∃ evs : List Ev, t = s ++ evs ∧ evs.length = ls.length := by
  intro s ls t
  induction ls generalizing s t with
  | nil =>
    intro h
    rcases Path.inv h with ⟨-, rfl⟩ | ⟨l', u', ms, hls, -, -, -⟩
    · exact ⟨[], by rw [List.append_nil], rfl⟩
    · cases hls
  | cons l ls ih =>
    intro h
    rcases Path.inv h with ⟨hls0, -⟩ | ⟨l', u', ms, hls, hstep, -, htail⟩
    · cases hls0
    · injection hls with hl1 hls2
      subst hl1
      subst hls2
      obtain ⟨e, x, -, -, hu, -⟩ := hstep
      obtain ⟨evs, ht, hlen⟩ := ih htail
      exact ⟨e :: evs, by
        rw [ht, hu, List.append_assoc]
        simp only [List.cons_append, List.nil_append], by
        simp only [List.length_cons, hlen]⟩

theorem mb_path_length {code : Code} {E : Execution → Prop}
    {P : List Ev → Option (Ev × Bool) → Prop} :
    ∀ {s : List Ev} {ls : List (Option (Ev × Bool))} {t : List Ev},
      Path (implB code E (fun _ => false) none) P s ls t →
      t.length = s.length + ls.length := by
  intro s ls t
  induction ls generalizing s t with
  | nil =>
    intro h
    rcases Path.inv h with ⟨-, rfl⟩ | ⟨l', u', ms, hls, -, -, -⟩
    · simp only [List.length_nil, Nat.add_zero]
    · cases hls
  | cons l ls ih =>
    intro h
    rcases Path.inv h with ⟨hls0, -⟩ | ⟨l', u', ms, hls, hstep, -, htail⟩
    · cases hls0
    · injection hls with hl1 hls2
      subst hl1
      subst hls2
      obtain ⟨e, x, -, -, hu, -⟩ := hstep
      have hih := ih htail
      have hulen : u'.length = s.length + 1 := by
        rw [hu]
        simp only [List.length_append, List.length_singleton]
      simp only [List.length_cons]
      omega

theorem mb_path_label_at {code : Code} {E : Execution → Prop}
    {P : List Ev → Option (Ev × Bool) → Prop} :
    ∀ {s : List Ev} {ls : List (Option (Ev × Bool))} {t : List Ev},
      Path (implB code E (fun _ => false) none) P s ls t → ∀ {i}, i < ls.length →
      ls[i]? = some (some (((t[s.length + i]?).getD .crash).untimed,
        ((t[s.length + i]?).getD .crash).shown (fun _ => false) none
          (t.take (s.length + i)))) := by
  intro s ls t
  induction ls generalizing s t with
  | nil =>
    intro _ i hi
    simp only [List.length_nil] at hi
    exact ((by omega : ¬ i < 0) hi).elim
  | cons l ls ih =>
    intro h i hi
    rcases Path.inv h with ⟨hls0, -⟩ | ⟨l', u', ms, hls, hstep, -, htail⟩
    · cases hls0
    · injection hls with hl1 hls2
      subst hl1
      subst hls2
      obtain ⟨e, x, -, -, hu, hl⟩ := hstep
      cases i with
      | zero =>
        obtain ⟨evs, ht, -⟩ := mb_path_append_form htail
        have hlt : s.length < (s ++ [e]).length := by
          simp only [List.length_append, List.length_singleton]
          omega
        have hget : t[s.length + 0]? = some e := by
          rw [ht, hu, Nat.add_zero, List.getElem?_append_left hlt,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
        have htake : t.take (s.length + 0) = s := by
          rw [ht, hu, Nat.add_zero, List.append_assoc, List.take_left' rfl]
        rw [List.getElem?_cons_zero, hget, htake, hl, Option.getD_some]
      | succ i =>
        have hi' : i < ls.length := by
          simp only [List.length_cons] at hi
          omega
        have hulen : u'.length = s.length + 1 := by
          rw [hu]
          simp only [List.length_append, List.length_singleton]
        have hidx : s.length + (i + 1) = u'.length + i := by omega
        rw [hidx]
        simp only [List.getElem?_cons_succ]
        exact ih htail hi'

theorem mb_path_labels_det {code : Code} {E : Execution → Prop}
    {P : List Ev → Option (Ev × Bool) → Prop} {s t : List Ev}
    {ls ls' : List (Option (Ev × Bool))}
    (h1 : Path (implB code E (fun _ => false) none) P s ls t)
    (h2 : Path (implB code E (fun _ => false) none) P s ls' t) : ls = ls' := by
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

theorem mb_path_end_prefix {code : Code} {E : Execution → Prop}
    {P : List Ev → Option (Ev × Bool) → Prop} {s u t : List Ev}
    {lsl lsr : List (Option (Ev × Bool))}
    (h1 : Path (implB code E (fun _ => false) none) P s lsl u)
    (h2 : Path (implB code E (fun _ => false) none) P u lsr t) :
    u = t.take (s.length + lsl.length) := by
  obtain ⟨evs1, hu, hlen1⟩ := mb_path_append_form h1
  obtain ⟨evs2, ht, -⟩ := mb_path_append_form h2
  rw [ht, hu, List.append_assoc, ← hlen1]
  rw [List.take_append, List.take_of_length_le (show s.length ≤ s.length + evs1.length by omega),
    Nat.add_sub_cancel_left, List.take_left' rfl]

theorem mb_unitpath_first {M : IdealRun.Impl} {c : Nat}
    {P : M.State → Option M.Label → Prop} {s t : M.State} {l : Option M.Label}
    {ls : List (Option M.Label)} {n : Nat}
    (h : UnitPath M c P s (l :: ls) t n) :
    ∃ u n', M.step s l u ∧ P s l ∧ UnitPath M c P u ls t n' ∧
      n = n' + (if M.visible l && !M.midCan s l c then 1 else 0) := by
  cases h with
  | cons hs hp rest => exact ⟨_, _, hs, hp, rest, rfl⟩

theorem mb_not_done_of_step {code : Code} {E : Execution → Prop} {s u : List Ev}
    {l : Option (Ev × Bool)} {c : Nat}
    (hstep : (implB code E (fun _ => false) none).step s l u)
    (hactor : (implB code E (fun _ => false) none).actor s l = some c)
    (hvis : (implB code E (fun _ => false) none).visible l = false) :
    ¬ Done (implB code E (fun _ => false) none) c s := by
  intro hd
  have hv := hd l u hstep hactor
  rw [hvis] at hv
  cases hv

/-- The execution set of the implB conjunct at `p_spawnjoin` under `h`. -/
abbrev sjCexE (h : Hw) : Execution → Prop :=
  fun x => ∃ w, M0.execsB p_spawnjoin { h with isolated := fun _ => false, wall := w } x

/-- Machine B at `p_spawnjoin` under `h`, outside `false`, no durable region. -/
noncomputable abbrev sjCexMB (h : Hw) : IdealRun.Impl := implB (M0.code p_spawnjoin) (sjCexE h) (fun _ => false) none

/-- The labels of the eleven steps of the interleaving execution, untimed with
    their shown bits at their prefixes. -/
def sjCexLabs : List (Option (Ev × Bool)) :=
  [some (.tick 0 0 false, false), some (.touch 0 0 0, false),
   some (.send 0 ⟨1, 0, 1⟩ 0 false none, true), some (.tick 0 0 false, false),
   some (.touch 0 0 0, false), some (.spawn 0 1 0, true), some (.endCtx 1 shp, true),
   some (.tick 0 0 false, false), some (.tick 1 0 false, false),
   some (.touch 0 0 0, false), some (.touch 1 0 0, false)]

theorem sjCex_take_snoc {α : Type} (l : List α) (k : Nat) (hk : k < l.length) :
    l.take k ++ [l[k]'hk] = l.take (k + 1) := by
  revert hk
  induction k generalizing l with
  | zero =>
    intro hk
    cases l with
    | nil =>
      simp only [List.length_nil] at hk
      exact ((by omega : ¬ (0 : Nat) < 0) hk).elim
    | cons a l' => rfl
  | succ n ih =>
    intro hk
    cases l with
    | nil =>
      simp only [List.length_nil] at hk
      exact ((by omega : ¬ n + 1 < 0) hk).elim
    | cons a l' =>
      have hk' : n < l'.length := by
        simp only [List.length_cons] at hk
        omega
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
  · exact (sjCex_take_snoc evsSjCex k hk).symm ▸ sjCex_startsWith_take (k + 1) (by omega)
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
      have h1 : sjCexLabs.drop (k + 1) = (sjCexLabs.drop k).drop 1 := by
        rw [show k + 1 = 1 + k by omega, List.drop_drop]
        congr 1
        omega
      rw [h1, hl']
      simp only [List.drop_succ_cons, List.drop_zero]
    have hdrop_eq : sjCexLabs.drop k =
        sjCexLabs[k]'(by rw [hlen]; omega) :: sjCexLabs.drop (k + 1) := by
      rw [hl', ha, htail]
    exact (congrArg (fun L : List (Option (Ev × Bool)) =>
      Path (sjCexMB h) (fun _ _ => True) (evsSjCex.take k) L (evsSjCex.take 11))
      hdrop_eq).mpr (Path.cons (sjCex_step hexec hk11) trivial (ih (k + 1) (by omega)))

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

end Gabbro.Core.Goal.M1
