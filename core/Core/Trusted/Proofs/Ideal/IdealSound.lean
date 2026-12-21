module

public import Core.Trusted.Ideal
public import Core.Trusted.Axiomatic.Behaviour
import Mathlib.Data.List.Sort

/-
  The ideal run adds no behaviour: every ideal run is a run of the implementation that shows the same visible
  labels.
-/

@[expose] public section

namespace Gabbro.Core.IdealRun

open Gabbro.Core.Axiomatic

/-- A path for a stronger step condition is a path for a weaker one. -/
theorem Path.mono {M : Impl} {P Q : M.State → Option M.Label → Prop} (hPQ : ∀ s l, P s l → Q s l) :
    ∀ {s ls t}, Path M P s ls t → Path M Q s ls t
  | _, _, _, .nil s => .nil s
  | _, _, _, .cons hs hp rest => .cons hs (hPQ _ _ hp) (Path.mono hPQ rest)

/-- Two paths in a row are one path. -/
theorem Path.append {M : Impl} {P : M.State → Option M.Label → Prop} :
    ∀ {s u t ls ms}, Path M P s ls u → Path M P u ms t → Path M P s (ls ++ ms) t
  | _, _, _, _, _, .nil _, h => h
  | _, _, _, _, _, .cons hs hp rest, h => .cons hs hp (Path.append rest h)

/-- Inversion of a path. -/
theorem Path.inv {M : Impl} {P : M.State → Option M.Label → Prop} {s ls t} (h : Path M P s ls t) :
    (ls = [] ∧ s = t) ∨ ∃ l u ms, ls = l :: ms ∧ M.step s l u ∧ P s l ∧ Path M P u ms t := by
  cases h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons hs hp rest => exact Or.inr ⟨_, _, _, rfl, hs, hp, rest⟩

/-- A counted path is a path for the same step condition. -/
theorem UnitPath.path {M : Impl} {c : Nat} {P : M.State → Option M.Label → Prop} :
    ∀ {s ls t n}, UnitPath M c P s ls t n → Path M P s ls t
  | _, _, _, _, .nil s => .nil s
  | _, _, _, _, .cons hs hp rest => .cons hs hp rest.path

/-- Without mid steps the count along a path is the number of its visible labels (the old condition). -/
theorem UnitPath.count_eq_filter_length {M : Impl} {c : Nat}
    {P : M.State → Option M.Label → Prop} (hmid : ∀ a l c, M.midCan a l c = false)
    {s : M.State} {ls : List (Option M.Label)} {t : M.State} {n : Nat}
    (h : UnitPath M c P s ls t n) : n = (ls.filter M.visible).length := by
  induction h with
  | nil => rfl
  | cons hs hp rest ih =>
      rename_i s' u' t' l' ls' n'
      have hb : ∀ a x, M.midCan a x c = false := fun a x => hmid a x c
      cases hv : M.visible l' <;>
        simp only [hv, hb, Bool.not_false, Bool.and_true, Bool.false_and, Bool.false_eq_true,
          List.filter_cons, ↓reduceIte, List.length_cons, ih, Nat.add_zero]

/-- Inversion of an ideal step. -/
theorem IStep.inv {M : Impl} {k s o t} (h : IStep M k s o t) :
    (∃ (c : Nat) (ls : List (Option M.Label)), k = some c ∧ o = ls.filter M.shown ∧ IsUnit M c s ls t) ∨
    (∃ l, k = none ∧ o = [l].filter M.shown ∧ M.step s l t ∧ M.actor s l = none) := by
  cases h with
  | unit hu => exact Or.inl ⟨_, _, rfl, rfl, hu⟩
  | env hs ha => exact Or.inr ⟨_, rfl, rfl, hs, ha⟩

/-- Inversion of an ideal run. -/
theorem IRun.inv {M : Impl} {E susp s obs t} (h : IRun M E susp s obs t) :
    ((∀ c ∈ susp, E c) ∧ obs = [] ∧ s = t) ∨
    (∃ (k : Option Nat) (u : M.State) (o os : List (Option M.Label)), obs = o ++ os ∧ IStep M k s o u ∧
      (∀ c, k = some c → c ∉ susp) ∧ IRun M E (susp.filter fun d => !Releases M d o) u os t) ∨
    (∃ (c : Nat) (ls : List (Option M.Label)) (u : M.State) (os : List (Option M.Label)),
      obs = ls.filter M.shown ++ os ∧ c ∉ susp ∧
      IRun M E (c :: susp.filter fun d => !Releases M d (ls.filter M.shown)) u os t) ∨
    ∃ (c : Nat) (ls₁ ls₂ : List (Option M.Label)) (u u' v : M.State)
        (om os : List (Option M.Label)) (n₁ n₂ : Nat),
      obs = ls₁.filter M.shown ++ om ++ ls₂.filter M.shown ++ os ∧ c ∉ susp ∧
      UnitPath M c (fun s l => M.actor s l = some c ∧ M.error l = false ∨
        M.actor s l = none ∧ (M.error l = true ∨ M.probe l = some c ∨ M.peek l = true ∨
          M.midCan s l c = true)) s ls₁ u n₁ ∧ ls₁ ≠ [] ∧ n₁ + n₂ ≤ 1 ∧
      IRun M (fun _ => True) (c :: susp.filter fun d => !Releases M d (ls₁.filter M.shown)) u om u' ∧
      Releases M c om = false ∧
      (∀ l ∈ ls₁ ++ ls₂, M.visible l = false → ∀ x ∈ om, ∀ a, M.touches l a = true → M.touches x a = false) ∧
      UnitPath M c (fun s l => M.actor s l = some c ∧ M.error l = false ∨
        M.actor s l = none ∧ (M.error l = true ∨ M.probe l = some c ∨ M.peek l = true ∨
          M.midCan s l c = true)) u' ls₂ v n₂ ∧ ls₂ ≠ [] ∧ Done M c v ∧
      IRun M E (susp.filter fun d => !Releases M d (ls₁.filter M.shown ++ om ++ ls₂.filter M.shown)) v os t := by
  cases h with
  | nil _ hn => exact Or.inl ⟨hn, rfl, rfl⟩
  | cons hs hk rest => exact Or.inr (Or.inl ⟨_, _, _, _, rfl, hs, hk, rest⟩)
  | part _ _ hc rest => exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl, hc, rest⟩))
  | split h1 hn1 hc hmid hrel hfp h2 hn2 hsum hdone htail =>
      exact Or.inr (Or.inr (Or.inr ⟨_, _, _, _, _, _, _, _, _, _, rfl, hc, h1, hn1, hsum, hmid, hrel, hfp, h2, hn2,
        hdone, htail⟩))

/-- Every ideal step is a stretch of the implementation with the same shown labels. -/
theorem IStep.sound {M : Impl} {k s o t} (h : IStep M k s o t) :
    ∃ ls, Path M (fun _ _ => True) s ls t ∧ ls.filter M.shown = o := by
  cases h with
  | unit hu =>
      obtain ⟨_, ⟨n, hp, _⟩, _⟩ := hu
      exact ⟨_, Path.mono (fun _ _ _ => trivial) hp.path, rfl⟩
  | env hs _ => exact ⟨_, .cons hs trivial (.nil _), rfl⟩

/-- Every ideal run is a run of the implementation with the same shown labels. -/
theorem IRun.sound {M : Impl} {E : Nat → Prop} : ∀ {susp s obs t}, IRun M E susp s obs t →
    ∃ ls, Path M (fun _ _ => True) s ls t ∧ ls.filter M.shown = obs
  | _, _, _, _, .nil s _ => ⟨[], .nil s, rfl⟩
  | _, _, _, _, .cons hs _ rest => by
      obtain ⟨ls, hp, ho⟩ := hs.sound
      obtain ⟨ms, hq, hos⟩ := IRun.sound rest
      refine ⟨ls ++ ms, Path.append hp hq, ?_⟩
      rw [List.filter_append, ho, hos]
  | _, _, _, _, .part hp _ _ rest => by
      obtain ⟨n, hu, _⟩ := hp
      obtain ⟨ms, hq, hos⟩ := IRun.sound rest
      refine ⟨_ ++ ms, Path.append (Path.mono (fun _ _ _ => trivial) hu.path) hq, ?_⟩
      rw [List.filter_append, hos]
  | _, _, _, _, .split hup1 hne1 hnot1 hmid hrel1 _ hup2 hne2 hsum hdone htail => by
      obtain ⟨ms, hq, hom⟩ := IRun.sound hmid
      obtain ⟨ts, ht, hos⟩ := IRun.sound htail
      refine ⟨_, Path.append (Path.append (Path.append
        (Path.mono (fun _ _ _ => True.intro) hup1.path) hq)
        (Path.mono (fun _ _ _ => True.intro) hup2.path)) ht, ?_⟩
      rw [List.filter_append, List.filter_append, List.filter_append, hom, hos]

/-- Every label of a path is the label of a step. -/
theorem Path.step_of_mem {M : Impl} {P : M.State → Option M.Label → Prop} :
    ∀ {s ls t l}, Path M P s ls t → l ∈ ls → ∃ a b, M.step a l b
  | _, _, _, _, .nil _, hm => absurd hm List.not_mem_nil
  | _, _, _, _, .cons hs _ rest, hm => by
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨_, _, hs⟩
      · exact Path.step_of_mem rest hm

/-- Where no step forces a context out or ends every context and the run may leave none suspended, no ideal
    run suspends one: every ideal run from no suspended context takes whole units. -/
theorem IRun.susp_nil {M : Impl} {E : Nat → Prop} (hE : ∀ c, ¬ E c)
    (hr : ∀ a l b, M.step a l b → M.forces l = none ∧ M.endsAll l = false) :
    ∀ {susp s obs t}, IRun M E susp s obs t → susp = []
  | _, _, _, _, .nil _ hn => List.eq_nil_iff_forall_not_mem.mpr fun c hc => hE c (hn c hc)
  | susp, _, _, _, .cons (o := o) hs _ rest => by
      have ih := IRun.susp_nil hE hr rest
      have hkeep : susp.filter (fun d => !Releases M d o) = susp := by
        apply List.filter_eq_self.mpr
        intro d _
        have hno : Releases M d o = false := by
          apply List.any_eq_false.mpr
          intro l hl
          obtain ⟨ls, hp, ho⟩ := hs.sound
          rw [← ho] at hl
          obtain ⟨a, b, hst⟩ := Path.step_of_mem hp (List.mem_filter.mp hl).1
          obtain ⟨hf, he⟩ := hr a l b hst
          intro h
          rw [hf, he] at h
          cases h
        rw [hno]
        rfl
      rw [hkeep] at ih
      exact ih
  | _, _, _, _, .part _ _ _ rest => by
      have ih := IRun.susp_nil hE hr rest
      exact absurd ih (List.cons_ne_nil _ _)
  | susp, _, _, _, .split (ls₁ := ls₁) (ls₂ := ls₂) (om := om) hup1 hne1 hnot1 hmid hrel1 _ hup2 hne2
      hsum hdone htail => by
      have ih := IRun.susp_nil hE hr htail
      have hrel : ∀ (xs : List (Option M.Label)) (d : Nat),
          (∀ l ∈ xs, ∃ a b, M.step a l b) → Releases M d xs = false := by
        intro xs d hxs
        apply List.any_eq_false.mpr
        intro l hl
        obtain ⟨a, b, hst⟩ := hxs l hl
        obtain ⟨hf, he⟩ := hr a l b hst
        intro h
        rw [hf, he] at h
        cases h
      have h1 : ∀ d, Releases M d (ls₁.filter M.shown) = false := fun d =>
        hrel _ d fun l hl => Path.step_of_mem hup1.path (List.mem_filter.mp hl).1
      have hm : ∀ d, Releases M d om = false := by
        intro d
        obtain ⟨ms, hq, hom⟩ := IRun.sound hmid
        apply hrel
        intro l hl
        rw [← hom] at hl
        exact Path.step_of_mem hq (List.mem_filter.mp hl).1
      have h2 : ∀ d, Releases M d (ls₂.filter M.shown) = false := fun d =>
        hrel _ d fun l hl => Path.step_of_mem hup2.path (List.mem_filter.mp hl).1
      have happ : ∀ (xs ys : List (Option M.Label)) (d : Nat),
          Releases M d (xs ++ ys) = (Releases M d xs || Releases M d ys) :=
        fun xs ys d => List.any_append ..
      have hkeep : susp.filter (fun d => !Releases M d
          (ls₁.filter M.shown ++ om ++ ls₂.filter M.shown)) = susp := by
        apply List.filter_eq_self.mpr
        intro d _
        have hall : Releases M d (ls₁.filter M.shown ++ om ++ ls₂.filter M.shown) = false := by
          rw [happ, happ, h1 d, hm d, h2 d]
          rfl
        rw [hall]
        rfl
      rw [hkeep] at ih
      exact ih

/-- Moving invisible error steps keeps the visible steps. -/
theorem Hoist.visible {M : Impl} {a b : List (Option M.Label)} (h : Hoist M a b) :
    a.filter M.visible = b.filter M.visible := by
  induction h with
  | refl => rfl
  | swap _ hv _ _ _ _ => simp only [List.filter_append, List.filter_cons, hv, Bool.false_eq_true, ↓reduceIte]
  | late _ hv _ _ _ _ => simp only [List.filter_append, List.filter_cons, hv, Bool.false_eq_true, ↓reduceIte]
  | probe _ hv _ _ _ _ _ _ => simp only [List.filter_append, List.filter_cons, hv, Bool.false_eq_true, ↓reduceIte]
  | probe' _ hv _ _ _ _ _ _ => simp only [List.filter_append, List.filter_cons, hv, Bool.false_eq_true, ↓reduceIte]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Labels of the hoist machine: a probe of context 0, a visible step of context 1, a fault at word 7. -/
inductive HoistLabel where
  | probeL
  | other
  | faultL

/-- A machine whose probe's read state no step of context 1 changes, and whose fault no step touches. -/
abbrev hoistMachine : Impl where
  State := Nat
  Label := HoistLabel
  step _ _ _ := True
  actor _ l := match l with | some .other => some 1 | _ => none
  visible l := match l with | some .other => true | _ => false
  error l := match l with | some .faultL => true | _ => false
  probe l := match l with | some .probeL => some 0 | _ => none
  faultLoc l := match l with | some .faultL => some 7 | _ => none
  touches _ _ := false
  probeTouches e x := match e, x with | some .probeL, some .other => false | _, _ => true

/-- The hoist machine is lawful: its equivalence is equality and it never forces or ends. -/
theorem hoistMachine_lawful : hoistMachine.Lawful := by
  refine ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c h hd l u hs ha; cases h; exact hd l u hs ha
  · intro a b l h u hs; cases h; exact ⟨l, u, rfl, hs, rfl, rfl⟩
  · intro l c h; cases h
  · intro l h; cases h
  · intro s l c h; cases h

/-- Satisfiable: the lawful bundle holds, witnessed by the hoist machine. -/
theorem lawful_erfuellbar : ∃ M : Impl, M.Lawful := ⟨hoistMachine, hoistMachine_lawful⟩

/-- The probe-hoist premises (no error, peek or read-state-changing step crossed) hold jointly. -/
theorem probeHoist_erfuellbar : ∃ (M : Impl) (e x : Option M.Label) (c : Nat),
    M.probe e = some c ∧ M.visible e = false ∧ M.error x = false ∧ M.peek x = false ∧
    M.probeTouches e x = false ∧ (∀ s, M.actor s x ≠ some c) ∧ M.forces x ≠ some c ∧
    M.endsAll x = false ∧ Hoist M [e, x] [x, e] := by
  have hactor : ∀ s, hoistMachine.actor s (some HoistLabel.other) ≠ some 0 := fun s h => by
    change (some 1 : Option Nat) = some 0 at h; cases h
  have hforces : hoistMachine.forces (some HoistLabel.other) ≠ some 0 := fun h => by
    change (none : Option Nat) = some 0 at h; cases h
  exact ⟨hoistMachine, some .probeL, some .other, 0, rfl, rfl, rfl, rfl, rfl, hactor, hforces, rfl,
    Hoist.probe (a := []) (b := []) rfl rfl rfl rfl rfl hactor hforces rfl⟩

/-- The fault-hoist premises (the crossed step does not touch the faulted word) hold jointly. -/
theorem faultHoist_erfuellbar : ∃ (M : Impl) (e x : Option M.Label),
    M.error e = true ∧ M.visible e = false ∧ M.endsAll x = false ∧
    (∀ c, M.strikes e = some c → (∀ s, M.actor s x ≠ some c) ∧ M.forces x ≠ some c) ∧
    (∀ a, M.faultLoc e = some a → M.touches x a = false) ∧ Hoist M [e, x] [x, e] := by
  have hstrikes : ∀ c, hoistMachine.strikes (some HoistLabel.faultL) = some c →
      (∀ s, hoistMachine.actor s (some HoistLabel.other) ≠ some c) ∧
      hoistMachine.forces (some HoistLabel.other) ≠ some c := fun c h => by
    change (none : Option Nat) = some c at h; cases h
  have hprobe : ∀ c, hoistMachine.strikes (some HoistLabel.faultL) = some c →
      hoistMachine.probe (some HoistLabel.other) ≠ some c := fun c h => by
    change (none : Option Nat) = some c at h; cases h
  exact ⟨hoistMachine, some .faultL, some .other, rfl, rfl, rfl, hstrikes, fun a _ => rfl,
    Hoist.swap (a := []) (b := []) rfl rfl rfl hstrikes (fun a _ => rfl) hprobe⟩

/-- A course is determined by its execution, context and start: two index lists with the same members
in increasing order are equal, and the untimed events then agree. -/
theorem courseIn_unique {x : Execution} {outside : Gabbro.Core.Ref.Ctx → Bool}
    {c : Gabbro.Core.Ref.Ctx} {n : Nat} {es es' : List Ev}
    (h₁ : x.CourseIn outside c n es) (h₂ : x.CourseIn outside c n es') : es = es' := by
  obtain ⟨is, hp1, hm1, hmap1⟩ := h₁
  obtain ⟨js, hp2, hm2, hmap2⟩ := h₂
  have hij : is = js := hp1.eq_of_mem_iff hp2 (fun a => (hm1 a).trans (hm2 a).symm)
  apply Function.Injective.list_map (fun a b h => Option.some.inj h)
  rw [← hmap1, hij, hmap2]

/-- An execution without a crash is all in start `0`. -/
theorem startOf_eq_zero {x : Execution}
    (hcr : ∀ k, x.event k ≠ some .crash ∧ x.event k ≠ some .crashWarm) (i : Nat) :
    x.startOf i = 0 := by
  classical
  have hf : (List.range x.size).filter (fun k => decide ((x.event k = some .crash ∨ x.event k = some .crashWarm) ∧ Hb x k i)) =
      [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro k hk
    simp only [List.mem_filter, List.mem_range] at hk
    have hk2 : (x.event k = some .crash ∨ x.event k = some .crashWarm) ∧ Hb x k i := by
      simpa only [decide_eq_true_eq] using hk.2
    exact Or.elim hk2.1 (fun h1 => (hcr k).1 h1) (fun h1 => (hcr k).2 h1)
  simp only [Execution.startOf, hf, List.length_nil]


end Gabbro.Core.IdealRun
