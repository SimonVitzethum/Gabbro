module

public import Core.Trusted.Proofs.Ideal.Own.WholeB
public import Core.Trusted.Goal.Statement

/-
  The refinement of machine B follows from the guarantees (`refinesB_accepted`): the legs of the goal, from the
  canonical start and from every free one, are no demand of their own. The premises are legs of the goal, and rows 7,
  24 and 30, which every accepted text selects.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.IdealRun

variable {E : Execution → Prop} {out : Ctx → Bool} {dur : Option (Nat × Nat)}

theorem path_ind_to {M : Impl} {P : M.State → List (M.State × Option M.Label) → M.State → Prop} (h0 : ∀ s, P s [] s)
    (h1 : ∀ s l u tr t, M.step s l u → P u tr t → P s ((s, l) :: tr) t) {s t : M.State}
    {tr : List (M.State × Option M.Label)} (hp : Path M s tr t) : P s tr t := by
  induction hp with
  | nil s => exact h0 s
  | cons h2 _ ih => exact h1 _ _ _ _ _ h2 ih

/-- What a run of B from `u` to `v` is: it adds the rest of `v` event by event, all from one execution. -/
structure Adds (E : Execution → Prop) (out : Ctx → Bool) (dur : Option (Nat × Nat)) (u : List Ev)
    (tr : List (List Ev × Option (Ev × Bool))) (v : List Ev) : Prop where
  longer : ∃ w, v = u ++ w
  length : v.length = u.length + tr.length
  from_ : tr = [] ∨ ∃ x, E x ∧ x.StartsWithUntimed v
  at_ : ∀ k z, tr[k]? = some z → ∃ e, v[u.length + k]? = some e ∧
    z = (v.take (u.length + k), some (e, e.shown out dur (v.take (u.length + k))))

theorem path_adds {u v : List Ev} {tr : List (List Ev × Option (Ev × Bool))} (hp : Path (implB E out dur) u tr v) :
    Adds E out dur u tr v := by
  refine path_ind_to (M := implB E out dur) (P := fun u tr v => Adds E out dur u tr v) (fun s => ?_) ?_ hp
  · exact ⟨⟨[], (List.append_nil s).symm⟩, rfl, Or.inl rfl, fun k z h => by cases h⟩
  · intro (s : List Ev) l (u : List Ev) tr (t : List Ev) h ih
    obtain ⟨e, x, hx, hs, rfl, rfl⟩ := h
    obtain ⟨⟨w, rfl⟩, h2, h3, h4⟩ := ih
    have hn : (s ++ [e]).length = s.length + 1 := List.length_append
    refine ⟨⟨[e] ++ w, List.append_assoc _ _ _⟩, ?_, Or.inr ?_, fun k z hk => ?_⟩
    · exact (h2.trans (congrArg (· + tr.length) hn)).trans (Nat.add_right_comm _ _ _)
    · rcases h3 with rfl | h3
      · have h5 : w = [] := by
          rw [List.length_append] at h2
          exact List.length_eq_zero_iff.mp (Nat.add_left_cancel h2)
        rw [h5, List.append_nil]
        exact ⟨x, hx, hs⟩
      · exact h3
    · cases k with
      | zero =>
          cases hk
          have h5 : (s ++ [e] ++ w).take s.length = s := by rw [List.append_assoc, List.take_left]
          refine ⟨e, ?_, ?_⟩
          · rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; rfl
          · change (s, some (e, e.shown out dur s)) = ((s ++ [e] ++ w).take s.length,
              some (e, e.shown out dur ((s ++ [e] ++ w).take s.length)))
            rw [h5]
      | succ k =>
          have h5 := h4 k z hk
          rw [hn, Nat.add_assoc, Nat.add_comm 1 k] at h5
          exact h5

/-- Who else than `c` acts in an event that touches a word is not filed under `c`. -/
theorem others {evs : List Ev} {e : Ev} {b : Bool} {c t : Nat} (hc : out c = false)
    (ha : (implB E out dur).actor (some (e, b)) ≠ some c) (hr : ∀ d, e ≠ .resetDev d)
    (ht : e.touchesAt evs t = true) : e.ofHw = false → e.ctx ≠ c := by
  intro hh h1
  have h2 : (if e.ofEnv out then none else some e.ctx) ≠ some c := ha
  have h3 : e.ofEnv out = (e.ofHw || out e.ctx) := by
    cases e <;> first | rfl | (cases ht; done) | exact (hr _ rfl).elim
  rw [h3, hh, h1, hc] at h2
  exact h2 rfl

/-- An event of `c` that shows, or an end of `c`, is one as the refinement reads it. -/
theorem loud_shows {evs : List Ev} {e : Ev} {c : Ctx} (hc : out c = false) (h : e.loud c = true) :
    (implB E out dur).actor (some (e, e.shown out dur evs)) = some c ∧
      (implB E out dur).visible (some (e, e.shown out dur evs)) = true ∨
    (implB E out dur).ends (some (e, e.shown out dur evs)) c = true := by
  have act : ∀ {d : Ctx}, (d == c) = true → (if (false || out d) then none else some d) = some c := by
    intro d h1
    rw [beq_iff_eq.mp h1, hc]; rfl
  cases e with
  | preempt d c' hs sh => exact Or.inr h
  | crash => exact Or.inr rfl
  | crashWarm => exact Or.inr rfl
  | alloc | allocFresh | free | quarantine | revoke | grant | share => exact Or.inl ⟨act h, Bool.or_true _⟩
  | _ => cases h

theorem own_inside {e : Ev} (h : e.ofEnv out = false) : out e.ctx = false := by
  cases e <;> first | (cases h; done) | exact h

theorem own_hidden {evs : List Ev} {e : Ev} (h : e.ofEnv out = false)
    (h1 : (implB E out dur).visible (some (e, e.shown out dur evs)) = false) : visibleAfter dur evs e = false := by
  have h2 : ∀ {b : Bool}, (e.ofEnv out || b) = false → b = false := fun h3 => (Bool.or_eq_false_iff.mp h3).2
  cases e <;> first | (cases h; done) | (cases h1; done) | exact h2 h1

/-- **Whole units from the guarantees, on B.** -/
theorem whole_of_ruled (hE : ∀ x, E x → Ruled out x) : RefinesIdeal (implB E out dur) [] := by
  intro (tr : List (List Ev × Option (Ev × Bool))) (v : List Ev) hp c i j t (y : List Ev × Option (Ev × Bool))
    (z : List Ev × Option (Ev × Bool)) hi hj h1 h2 h3 _ h4 h5
  obtain ⟨-, hlen, hx, hat⟩ := path_adds hp
  obtain ⟨x, hx, hst⟩ := hx.resolve_left fun h => by rw [h] at hi; cases hi
  have hA := hst.agree
  have R := hE x hx
  have hlen : v.length = tr.length := hlen.trans (Nat.zero_add _)
  have at0 : ∀ {k z}, tr[k]? = some z → ∃ e e', v[k]? = some e ∧ x.event k = some e' ∧ e'.untimed = e.untimed ∧
      (v.take k).length = k ∧ z = (v.take k, some (e, e.shown out dur (v.take k))) := by
    intro k z hz
    obtain ⟨e, h6, h7⟩ := hat k z hz
    have h8 : ([] : List Ev).length + k = k := Nat.zero_add k
    rw [h8] at h6 h7
    obtain ⟨e', h9, h10⟩ := hA k e h6
    obtain ⟨h11, -⟩ := List.getElem?_eq_some_iff.mp h6
    exact ⟨e, e', h6, h9, h10, List.length_take_of_le (Nat.le_of_lt h11), h7⟩
  obtain ⟨e, e', -, he, hu, hl, rfl⟩ := at0 hi
  obtain ⟨f, f', -, hf, hu', -, rfl⟩ := at0 hj
  have h1' : (if e.ofEnv out then none else some e.ctx) = some c := h1
  split at h1'
  · cases h1'
  rename_i henv
  have hctx : e.ctx = c := Option.some.inj h1'
  have henv := Bool.eq_false_iff.mpr henv
  have hc : out c = false := by
    rw [← hctx]; exact own_inside henv
  have h2' : visibleAfter dur (v.take i) e = false := by
    exact own_hidden henv h2
  have h6 : Ev.touchesAt (v.take i) e' t = true := by
    rw [← Ev.untimed_touchesAt, hu, Ev.untimed_touchesAt]; exact h4
  have h7 : Ev.touchesAt (v.take j) f' t = true := by
    rw [← Ev.untimed_touchesAt, hu', Ev.untimed_touchesAt]; exact h5
  have hctx' : e'.ctx = c := by rw [← Ev.untimed_ctx, hu, Ev.untimed_ctx]; exact hctx
  obtain ⟨a, b, s, g, S, h8, h9⟩ := hidden_sole R (hA.take i) (by rw [hl]; exact he)
    (by rw [hu]; exact Ev.untimed_hidden h2') h6
  rw [hl, hctx'] at S
  have ho : f'.ofHw = false → f'.ctx ≠ c := by
    rw [← Ev.untimed_ofHw, ← Ev.untimed_ctx, hu', Ev.untimed_ofHw, Ev.untimed_ctx]
    refine others hc h3 (fun d h10 => ?_) h5
    rw [h10] at hu'
    cases f' <;> first | (cases hu'; exact R.noReset _ _ hf) | cases hu'
  obtain ⟨p, h10, ep, h11, h12⟩ := R.kept.between S h8 h9 (touch_user R (hA.take j) hf hc ho h7)
  have hp : p < tr.length := by
    have h13 := (List.getElem?_eq_some_iff.mp hi).1
    have h14 := (List.getElem?_eq_some_iff.mp hj).1
    rcases h10 with h10 | h10
    · exact Nat.lt_trans h10.2 h14
    · exact Nat.lt_trans h10.2 h13
  obtain ⟨q, q', -, hq, hu'', -, h13⟩ := at0 (List.getElem?_eq_getElem hp)
  cases h11.symm.trans hq
  refine ⟨p, _, List.getElem?_eq_getElem hp, h10, ?_⟩
  rw [h13]
  refine loud_shows hc ?_
  rw [← Ev.untimed_loud, ← hu'', Ev.untimed_loud]
  exact h12

/-- Every execution of a code with the memory guarantees, on hardware without undeclared accesses and partial resets,
    is one the refinement needs. -/
theorem ExecutionOfFrom.ruled {code : Code} {hw : Hw} {out device : Ctx → Bool} {clearance dom0 : Ctx → Nat}
    {t0 : Ctx → TCtl} {img ua0 : Nat → Nat} {x : Execution}
    (h : ExecutionOfFrom code hw out device clearance dom0 t0 img ua0 x) (h24 : hw.noUndeclaredAccess = true)
    (hn : ∀ i l v, x.event i ≠ some (.undWrite l v))
    (h30 : hw.noPartialReset = true) (ht : Temporal x) (hd : Disjoint x) (hs : Spatial x) (hc : Confined x)
    (hsh : SharesConfined x) : Ruled out x := by
  obtain ⟨-, -, hwf, -, -, -, hur, -, -, -, -, -, -, -, -, -, -, -, hcw, -, -, -, -, hrd, -, -, -, hth, -⟩ := h
  have no24 : ∀ {q : Prop}, hw.noUndeclaredAccess = false ∧ q → False := fun h => by rw [h24] at h; cases h.1
  have no30 : hw.noPartialReset = false → False := fun h => by rw [h30] at h; cases h
  have ev : ∀ {i e}, x.event i = some e → e.ofHw = false → out e.ctx = false → e.emittable x i := by
    intro i e he hh ho
    obtain ⟨evs, h1, h2, -⟩ := hth e.ctx
    exact (h2 ho).1.emitsOnly _ (h1.1 i e he (Or.inl ⟨rfl, hh⟩))
  refine ⟨⟨hwf, ht, hd, hc, hsh, fun i d c hs shp he => ?_⟩, hs, fun w h e he => ?_,
    fun i l v he => no24 (hur _ _ _ he),
    hn, fun i d he => no30 (hrd _ _ he), fun i he => no30 (hcw _ he).2⟩
  · cases ho : out d with
    | false => exact ev he rfl ho
    | true =>
        obtain ⟨evs, h1, -, h2⟩ := hth d
        rcases h2 ho _ (h1.1 i _ he (Or.inl ⟨rfl, rfl⟩)) with ⟨m, h3⟩ | ⟨h, e, h3, -⟩ | ⟨h, e, h3, -⟩ | h3 | h3 |
          ⟨_, _, _, _, _, _, _, _, h3, -⟩ | ⟨_, _, _, _, _, _, _, _, _, h3, -⟩ | ⟨_, _, _, h3, -⟩ | ⟨_, _, _, h3, -⟩ |
          ⟨c', hs', sh', h3, -, -, h4, -⟩ | ⟨_, _, h3⟩ | ⟨_, h3⟩ <;> cases h3
        exact h4
  · cases ho : out e.ctx with
    | false => exact (ev he rfl ho).elim
    | true => rfl

end Gabbro.Core.Axiomatic

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref Gabbro.Core.IdealRun Gabbro.Core.Axiomatic

/-- The legs of the goal that machine B refines the ideal run, from the canonical start and from every free one, out of
    the legs that give the guarantees and the rows every accepted text selects. -/
theorem refinesB_accepted {M : CodeModel} (h7 : ∀ p, M.accepts p → 7 ∈ M.rowsOf p)
    (h24 : ∀ p, M.accepts p → 24 ∈ M.rowsOf p) (h30 : ∀ p, M.accepts p → 30 ∈ M.rowsOf p)
    (hg : ∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false → ∀ x, M.execsB p h x →
      WithinEnvelopeB (M.decl p) x → M.BGuarantees p h x)
    (hf : ∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false →
      ∀ t0 (img ua0 : Nat → Nat), AdmissibleTCtl (M.code p) t0 → ∀ x, M.execsBFrom p h t0 img ua0 x →
        WithinEnvelopeB (M.decl p) x → M.BGuaranteesOf p ((M.decl p).recoverFrom img) h x) :
    ∀ p h, M.accepts p → M.rowsHold p h →
      RefinesIdeal (implB (InEnvelopeB (M.decl p) (M.execsB p h)) (M.decl p).outside (durableOfText p)) [] ∧
      ∀ (t0 : Ctx → TCtl) (img ua0 : Nat → Nat), AdmissibleTCtl (M.code p) t0 →
        RefinesIdeal (implB (InEnvelopeB (M.decl p) (M.execsBFrom p h t0 img ua0)) (M.decl p).outside
          (durableOfText p)) [] := by
  intro p h ha hh
  have hc : h.cpuFaults = false := hh.1 7 (h7 p ha)
  have hu : h.noUndeclaredAccess = true := hh.1 24 (h24 p ha)
  have hr : h.noPartialReset = true := hh.1 30 (h30 p ha)
  refine ⟨whole_of_ruled fun x hx => ?_, fun t0 img ua0 ht => whole_of_ruled fun x hx => ?_⟩
  · obtain ⟨h1, -, -, -, -, h2, -, -, h3, -⟩ := hg p h ha hh hc x hx.1 hx.2
    exact hx.1.1.ruled hu (fun i l v => h3.2.2.2.2.2.2.1 i l v) hr h1.temporal h1.disjoint h1.spatial h1.confined h2
  · obtain ⟨h1, -, -, -, -, h2, -, -, h3, -⟩ := hf p h ha hh hc t0 img ua0 ht x hx.1 hx.2
    exact hx.1.1.ruled hu (fun i l v => h3.2.2.2.2.2.2.1 i l v) hr h1.temporal h1.disjoint h1.spatial h1.confined h2

end Gabbro.Core.Goal
