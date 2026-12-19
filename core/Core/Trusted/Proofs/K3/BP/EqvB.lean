module

public import Core.Trusted.Proofs.K3.BP.HeadB

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Observational equivalence of executions at `p0` (assignment K3-B4): two executions with the
  same size, events, starting domains and durable region, agreeing program order below their
  size and hand-overs everywhere, are indistinguishable by every observation of machine B.
  Adversaries may pick executions differing only in program order outside the event range;
  such differences are invisible here.
-/

/-- Observational equivalence of executions: same size, events, domains and durable region,
    program order agreeing below the size, hand-overs agreeing everywhere. -/
def ExecEqv (x x' : Execution) : Prop :=
  x.size = x'.size ∧ (∀ i, x.event i = x'.event i) ∧ x.domain0 = x'.domain0 ∧
  x.durRegion = x'.durRegion ∧
  (∀ i j, i < x.size → j < x.size → (x.po i j ↔ x'.po i j)) ∧
  ∀ i j, x.handoff i j ↔ x'.handoff i j

/-- Observational equivalence is symmetric. -/
theorem ExecEqv.symm {x x' : Execution} (h : ExecEqv x x') : ExecEqv x' x := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1.symm, (fun i => (h2 i).symm), h3.symm, h4.symm, ?_, ?_⟩
  · intro i j hi hj
    exact (h5 i j (by rw [h1]; exact hi) (by rw [h1]; exact hj)).symm
  · intro i j
    exact (h6 i j).symm

/-- Happens-before respects an index bound given bounds on program order and hand-overs. -/
theorem hb_lt_of_bounds {x : Execution} (hpo : ∀ a b, x.po a b → a < b)
    (hhand : ∀ a b, x.handoff a b → a < b) {a b : Nat} : Hb x a b → a < b := by
  intro h
  induction h with
  | po h => exact hpo _ _ h
  | sw h =>
      simp only [Gabbro.Core.Axiomatic.Sw] at h
      rcases h with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlt⟩ | h |
        ⟨-, -, -, -, hlt, -⟩ | ⟨-, -, -, -, hlt⟩ | ⟨hlt, -⟩ |
        ⟨-, -, -, -, -, -, -, -, -, -, hlt, -⟩ | ⟨-, -, -, -, -, -, -, -, hlt, -⟩ |
        ⟨-, -, -, -, -, -, -, -, -, -, -, hlt, -, -, -⟩ | ⟨-, -, -, -, -, -, -, -, -, -, hlt, -, -, -⟩ |
        ⟨hd1, ed1, ld1, hpdr, hj1⟩
      · exact hlt
      · exact hhand _ _ h
      · exact hlt
      · exact hlt
      · exact hlt
      · exact hlt
      · exact hlt
      · exact hlt
      · exact hlt
      · exact hpdr.2.2.2.1
  | trans _ _ ih1 ih2 => omega

/-- Happens-before below the size is the same for observationally equivalent executions. -/
theorem hb_agree {x x' : Execution} (heqv : ExecEqv x x')
    (hpo : ∀ a b, x.po a b → a < b) (hpo' : ∀ a b, x'.po a b → a < b)
    (hhand : ∀ a b, x.handoff a b → a < b) (hhand' : ∀ a b, x'.handoff a b → a < b)
    {a b : Nat} (ha : a < x.size) (hb : b < x.size) : Hb x a b ↔ Hb x' a b := by
  obtain ⟨hsize, hev, -, -, hpoeq, hhandEq⟩ := heqv
  have key : ∀ {a b : Nat}, Hb x a b → a < x.size → b < x.size → Hb x' a b := by
    intro a b h
    induction h with
    | po h =>
        intro ha hb
        exact Hb.po ((hpoeq _ _ ha hb).mp h)
    | sw h =>
        intro _ _
        simp only [Gabbro.Core.Axiomatic.Sw, Gabbro.Core.Axiomatic.newestDevWriteAt, hev, hhandEq] at h
        exact Hb.sw h
    | trans h1 h2 ih1 ih2 =>
        intro ha hb
        have hac := hb_lt_of_bounds hpo hhand h1
        have hcb := hb_lt_of_bounds hpo hhand h2
        have hc1 := lt_trans hcb hb
        exact Hb.trans (ih1 ha hc1) (ih2 hc1 hb)
  constructor
  · intro h
    exact key h ha hb
  · intro h
    have key' : ∀ {a b : Nat}, Hb x' a b → a < x'.size → b < x'.size → Hb x a b := by
      intro a b h
      induction h with
      | po h =>
          intro ha hb
          exact Hb.po ((hpoeq _ _ (by rw [hsize]; exact ha) (by rw [hsize]; exact hb)).mpr h)
      | sw h =>
          intro _ _
          simp only [Gabbro.Core.Axiomatic.Sw, Gabbro.Core.Axiomatic.newestDevWriteAt, ← hev, ← hhandEq] at h
          exact Hb.sw h
      | trans h1 h2 ih1 ih2 =>
          intro ha hb
          have hac := hb_lt_of_bounds hpo' hhand' h1
          have hcb := hb_lt_of_bounds hpo' hhand' h2
          have hc1 := lt_trans hcb hb
          exact Hb.trans (ih1 ha hc1) (ih2 hc1 hb)
    exact key' h (by rw [← hsize]; exact ha) (by rw [← hsize]; exact hb)

/-- A crash lies between two indices below the size in one execution exactly when it does in
    an observationally equivalent one. -/
theorem crashBetween_agree {x x' : Execution} (heqv : ExecEqv x x')
    (hpo : ∀ a b, x.po a b → a < b) (hpo' : ∀ a b, x'.po a b → a < b)
    (hhand : ∀ a b, x.handoff a b → a < b) (hhand' : ∀ a b, x'.handoff a b → a < b)
    {a b : Nat} (ha : a < x.size) (hb : b < x.size) :
    x.CrashBetween a b ↔ x'.CrashBetween a b := by
  have hsize := heqv.1
  have hev := heqv.2.1
  constructor
  · rintro ⟨k, hk, h1, h2⟩
    have hk1 : k < x.size := by
      have hkk := hb_lt_of_bounds hpo hhand h2
      omega
    exact ⟨k, by rw [← hev k]; exact hk,
      (hb_agree heqv
        hpo hpo' hhand hhand' ha hk1).mp h1,
      (hb_agree heqv
        hpo hpo' hhand hhand' hk1 hb).mp h2⟩
  · rintro ⟨k, hk, h1, h2⟩
    have hb' : b < x'.size := by rw [← hsize]; exact hb
    have hk1 : k < x'.size := by
      have hkk := hb_lt_of_bounds hpo' hhand' h2
      omega
    exact ⟨k, by rw [hev k]; exact hk,
      (hb_agree heqv
        hpo hpo' hhand hhand' ha (by rw [hsize]; exact hk1)).mpr h1,
      (hb_agree heqv
        hpo hpo' hhand hhand' (by rw [hsize]; exact hk1) hb).mpr h2⟩

/-- Transfer of the domain at an index along observational equivalence. -/
theorem domainAt_of_eqv {x x' : Execution} (heqv : ExecEqv x x')
    (hpo : ∀ a b, x.po a b → a < b) (hpo' : ∀ a b, x'.po a b → a < b)
    (hhand : ∀ a b, x.handoff a b → a < b) (hhand' : ∀ a b, x'.handoff a b → a < b)
    {c i d : Nat} (hi : i < x.size) : x.DomainAt c i d → x'.DomainAt c i d := by
  have hsize := heqv.1
  have hev := heqv.2.1
  have hdom0 := heqv.2.2.1
  have hpoeq := heqv.2.2.2.2.1
  have hi' : i < x'.size := by rw [← hsize]; exact hi
  intro h
  rcases h with ⟨s, hs1, hs2, hs3, hs4⟩ | ⟨hsw, hstart⟩
  · have hslt : s < x.size := by
      have hsi := hpo s i hs1
      omega
    refine Or.inl ⟨s, (hpoeq s i hslt hi).mp hs1, by rw [← hev s]; exact hs2, ?_, ?_⟩
    · intro hcb
      exact hs3 ((crashBetween_agree heqv hpo hpo' hhand hhand' hslt hi).mpr hcb)
    · intro t d' ht1 ht2 ht3
      have hti : t < i := hpo' t i ht2
      have htlt : t < x.size := by omega
      exact hs4 t d' ((hpoeq s t hslt htlt).mpr ht1) ((hpoeq t i htlt hi).mpr ht2)
        (by rw [hev t]; exact ht3)
  · refine Or.inr ⟨?_, ?_⟩
    · intro s d' hsPo hsEv
      have hslt : s < x.size := lt_trans (hpo' s i hsPo) hi
      have hsx : x.event s = some (.switchDomain c d') := (hev s).trans hsEv
      have hcb := hsw s d' ((hpoeq s i hslt hi).mpr hsPo) hsx
      exact (crashBetween_agree heqv hpo hpo' hhand hhand' hslt hi).mp hcb
    · rcases hstart with ⟨s, c0, hsEv, hsHb, hsMax⟩ | ⟨hspawn, hdom⟩
      · have hslt : s < x.size := by
          have hsi := hb_lt_of_bounds hpo hhand hsHb
          omega
        refine Or.inl ⟨s, c0, by rw [← hev s]; exact hsEv, ?_, ?_⟩
        · exact (hb_agree heqv hpo hpo' hhand hhand' hslt hi).mp hsHb
        · intro t c1 d' ht1 ht2
          exact fun hcon' => hsMax t c1 d' (by rw [hev t]; exact ht1)
            ((hb_agree heqv hpo hpo' hhand hhand' hslt
              (by have hti := hb_lt_of_bounds hpo' hhand' hcon'; omega)).mpr ht2)
            ((hb_agree heqv hpo hpo' hhand hhand'
              (by have hti := hb_lt_of_bounds hpo' hhand' hcon'; omega) hi).mpr hcon')
      · refine Or.inr ⟨?_, ?_⟩
        · intro s c0 d' hsEv hsHb
          have hslt : s < x.size := by
            have hsi := hb_lt_of_bounds hpo' hhand' hsHb
            omega
          exact hspawn s c0 d' ((hev s).trans hsEv)
            ((hb_agree heqv hpo hpo' hhand hhand' hslt hi).mpr hsHb)
        · rw [← hdom0]
          exact hdom

/-- The domain at an index below the size agrees under observational equivalence. -/
theorem domainAt_agree {x x' : Execution} (heqv : ExecEqv x x')
    (hpo : ∀ a b, x.po a b → a < b) (hpo' : ∀ a b, x'.po a b → a < b)
    (hhand : ∀ a b, x.handoff a b → a < b) (hhand' : ∀ a b, x'.handoff a b → a < b)
    {c i d : Nat} (hi : i < x.size) : x.DomainAt c i d ↔ x'.DomainAt c i d :=
  ⟨domainAt_of_eqv heqv hpo hpo' hhand hhand' hi,
    domainAt_of_eqv heqv.symm hpo' hpo hhand' hhand (by rw [← heqv.1]; exact hi)⟩

/-- Two functions agreeing on a list agree in `filterMap` over it. -/
theorem filterMap_congr_mem {α β : Type} {f g : α → Option β} (l : List α)
    (h : ∀ x ∈ l, f x = g x) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      rw [List.filterMap_cons, List.filterMap_cons, h a (List.mem_cons.mpr (Or.inl rfl)),
        ih (fun x hx => h x (List.mem_cons.mpr (Or.inr hx)))]

/-- The timeline before an index agrees under observational equivalence. -/
theorem timelineBefore_agree {x x' : Execution} (hev : ∀ i, x.event i = x'.event i)
    (j : Nat) : x.timelineBefore j = x'.timelineBefore j := by
  simp only [Execution.timelineBefore]
  apply filterMap_congr_mem
  intro k _
  rw [hev k]

/-- The wall time of an index agrees under observational equivalence. -/
theorem wallAt_agree {x x' : Execution} (heqv : ExecEqv x x')
    (wall : List (Ctx × Nat) → Nat) (i : Nat) :
    x.wallAt wall i = x'.wallAt wall i := by
  obtain ⟨hsize, hev, -, -, -, -⟩ := heqv
  simp only [Execution.wallAt, hev, hsize, timelineBefore_agree hev]

/-- The shared timing-cell changes agree under observational equivalence. -/
theorem sharedSeen_agree {x x' : Execution} (heqv : ExecEqv x x')
    (shared : Nat → Bool) (wall : List (Ctx × Nat) → Nat) :
    x.sharedSeen shared wall = x'.sharedSeen shared wall := by
  obtain ⟨hsize, hev, -, -, -, -⟩ := heqv
  have hu : ∀ j, j ≤ x.size → ∀ cell, x.uarchAt j cell = x'.uarchAt j cell :=
    uarchAt_eq_of_event_eq (fun i hi => hev i)
  simp only [Execution.sharedSeen, hsize]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi2 : i < x.size := by
    have := List.mem_range.mp hi
    omega
  simp only [timelineBefore_agree hev]
  congr 1
  funext cell
  show (if shared cell then some (x.uarchAt (i + 1) cell) else none) =
    (if shared cell then some (x'.uarchAt (i + 1) cell) else none)
  rw [hu (i + 1) (by omega) cell]

/-- Enabledness agrees under observational equivalence. -/
theorem enabledB_agree {x x' : Execution} (heqv : ExecEqv x x')
    {E : Execution → Prop} {c : Ctx} : EnabledB E x c ↔ EnabledB E x' c := by
  obtain ⟨hsize, hev, hdom0, -, hpoeq, hhandEq⟩ := heqv
  constructor <;> rintro ⟨y, e, hEy, hExt, hsz, hev1, hctx, hacts⟩
  · refine ⟨y, e, hEy, ⟨by omega, by rw [← hdom0]; exact hExt.2.1, ?_, ?_⟩, by omega, ?_,
      hctx, hacts⟩
    · intro i hi
      rw [← hev i]
      exact hExt.2.2.1 i (by rw [hsize]; exact hi)
    · intro i j hi hj
      exact ⟨⟨fun h => (hpoeq i j (by rw [hsize]; exact hi) (by rw [hsize]; exact hj)).mp
        ((hExt.2.2.2 i j (by rw [hsize]; exact hi) (by rw [hsize]; exact hj)).1.mp h),
        fun h => (hExt.2.2.2 i j (by rw [hsize]; exact hi) (by rw [hsize]; exact hj)).1.mpr
        ((hpoeq i j (by rw [hsize]; exact hi) (by rw [hsize]; exact hj)).mpr h)⟩,
        ⟨fun h => (hhandEq i j).mp
        ((hExt.2.2.2 i j (by rw [hsize]; exact hi) (by rw [hsize]; exact hj)).2.mp h),
        fun h => (hExt.2.2.2 i j (by rw [hsize]; exact hi) (by rw [hsize]; exact hj)).2.mpr
        ((hhandEq i j).mpr h)⟩⟩
    · rw [← hsize]
      exact hev1
  · refine ⟨y, e, hEy, ⟨by omega, by rw [hdom0]; exact hExt.2.1, ?_, ?_⟩, by omega, ?_,
      hctx, hacts⟩
    · intro i hi
      rw [hev i]
      exact hExt.2.2.1 i (by rw [← hsize]; exact hi)
    · intro i j hi hj
      exact ⟨⟨fun h => (hpoeq i j hi hj).mpr
        ((hExt.2.2.2 i j (by rw [← hsize]; exact hi) (by rw [← hsize]; exact hj)).1.mp h),
        fun h => (hExt.2.2.2 i j (by rw [← hsize]; exact hi)
        (by rw [← hsize]; exact hj)).1.mpr ((hpoeq i j hi hj).mp h)⟩,
        ⟨fun h => (hhandEq i j).mpr
        ((hExt.2.2.2 i j (by rw [← hsize]; exact hi) (by rw [← hsize]; exact hj)).2.mp h),
        fun h => (hExt.2.2.2 i j (by rw [← hsize]; exact hi)
        (by rw [← hsize]; exact hj)).2.mpr ((hhandEq i j).mp h)⟩⟩
    · rw [hsize]
      exact hev1

/-- Two functions agreeing on a list agree in `flatMap` over it. -/
theorem flatMap_congr_mem {α β : Type} {f g : α → List β} (l : List α)
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      rw [List.flatMap_cons, List.flatMap_cons, h a (List.mem_cons.mpr (Or.inl rfl)),
        ih (fun x hx => h x (List.mem_cons.mpr (Or.inr hx)))]

/-- The classified events of `p0`, with answer payloads unrestricted. -/
def P0EventForm (e : Ev) : Prop :=
  e = .send 0 ⟨0, 0, 0⟩ 0 false none ∨ (∃ d _rd, e = .tick 0 d _rd) ∨
  (∃ cell w, e = .touch 0 cell w) ∨ (∃ m, e = .recv 0 m ∧ m.label = 0) ∨ e = .crash ∨
  (∃ pc n cell w sc ds, e = .spec 0 pc n cell w sc ds ∧ (pc = 4 ∨ pc = 5)) ∨
  (∃ cell w, e = .noise cell w) ∨ (∃ l, e = .writeBack l) ∨ ∃ l, e = .drainDev l

/-- The timed observations of an execution of `p0` agree under observational equivalence. -/
theorem lowOutputs_agree_p0 {x x' : Execution} (heqv : ExecEqv x x')
    (hform : ∀ i e, x.event i = some e → P0EventForm e)
    {hw : Hw} {outside conf : Ctx → Bool} {clearance : Ctx → Nat}
    {release : Ctx → Nat → Bool} {level : Nat → Nat} {isolated : Nat → Bool} {ℓ : Nat} :
    x.lowOutputs hw outside conf clearance release level isolated ℓ =
      x'.lowOutputs hw outside conf clearance release level isolated ℓ := by
  have hsize := heqv.1
  have hev := heqv.2.1
  simp only [Execution.lowOutputs, hsize]
  apply flatMap_congr_mem
  intro i hi
  rw [hev i]
  cases hxi : x'.event i with
  | none =>
      simp only [Execution.obsOf, Execution.viewOf, hev, hxi, ↓reduceCtorEq, Option.toList_none, List.map_nil, List.nil_append]
  | some e =>
      have hfe : P0EventForm e := hform i e (by rw [hev i]; exact hxi)
      rcases hfe with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -⟩ | rfl |
        ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
      · simp only [Execution.obsOf, Execution.viewOf, hev, hxi, ↓reduceCtorEq, Option.toList_none, List.map_nil, List.nil_append,
          wallAt_agree heqv]
      all_goals simp only [Execution.obsOf, Execution.viewOf, hev, hxi, ↓reduceCtorEq, Option.toList_none, List.map_nil, List.nil_append]

/-- The timed inputs of an execution of `p0` agree under observational equivalence. -/
theorem lowInputs_agree_p0 {x x' : Execution} (heqv : ExecEqv x x')
    (hform : ∀ i e, x.event i = some e → P0EventForm e)
    {outside : Ctx → Bool} {wall : List (Ctx × Nat) → Nat} {isolated : Nat → Bool}
    {ℓ : Nat} :
    x.lowInputs outside clearance wall isolated ℓ = x'.lowInputs outside clearance wall isolated ℓ := by
  have hsize := heqv.1
  have hev := heqv.2.1
  simp only [Execution.lowInputs, hsize]
  apply filterMap_congr_mem
  intro i hi
  rw [hev i]
  cases hxi : x'.event i with
  | none => simp only [Execution.inputOf, hev, hxi, ↓reduceCtorEq, Option.map_none, Option.map_some]
  | some e =>
      have hfe : P0EventForm e := hform i e (by rw [hev i]; exact hxi)
      rcases hfe with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, hl⟩ | rfl |
        ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
      · simp only [Execution.inputOf, hev, hxi, ↓reduceCtorEq, Option.map_none, Option.map_some]
      · simp only [Execution.inputOf, hev, hxi, ↓reduceCtorEq, Option.map_none, Option.map_some]
      · simp only [Execution.inputOf, hev, hxi, ↓reduceCtorEq, Option.map_none, Option.map_some]
      · simp only [Execution.inputOf, hl, Flows, Nat.zero_and, ↓reduceIte, Option.map_none, Option.map_some,
          wallAt_agree heqv]
      · simp only [Execution.inputOf, wallAt_agree heqv, Option.map_none, Option.map_some]
      all_goals simp only [Execution.inputOf, hev, hxi, ↓reduceCtorEq, Option.map_none, Option.map_some]

end Gabbro.Core.Goal
