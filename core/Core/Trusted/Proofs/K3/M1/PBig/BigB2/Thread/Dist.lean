module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.Thread6

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The base-distinctness invariant for the handles of `p_big` over machine B and
  the quiet intervals between consecutive thread events: a handle is live at an
  index when its creation is the recorded cell there and not freed; a register
  is active at an address when `GenB` speaks about it there (a use range, or a
  status branch just after its allocation with the status register nonzero).
  Two distinct active live registers hold handles at distinct bases. This is
  not implied by `GenB` alone: at the free instruction for register `1` at
  `pBigBase + 16` the successor address `pBigBase + 17` still uses register `2`,
  and a control whose registers `1` and `2` hold the same live handle satisfies
  `GenB` there, yet after the free the handle of register `2` is recorded freed
  and its `CellLabel` at the next index is top. Between two consecutive events
  of the thread of context `0` every classified event is hardware noise or a
  cache write-back, so no recorded cell changes on such an interval.
-/

/-- A handle is live at index `i`: its creation is the recorded cell at its base
    there, in a state other than freed. -/
def LiveB (x : Execution) (i : Nat) (h : Handle) : Prop :=
  ∃ a sz own l kd pu st, x.Created a h.base sz h.gen own l kd pu ∧
    x.cellsAt i h.base = some (sz, h.gen, st) ∧ st ≠ CellState.freed

/-- A register is active at an address when the generation fact `GenB` speaks
    about it there. -/
def ActB (pc K : Nat) (t : TCtl) : Prop :=
  GenCapRange pc K ∨ ∃ st, LinkPair pc K st ∧ t.reg st ≠ 0

/-- Two distinct active live registers hold handles at distinct bases. -/
def BasesDistB (x : Execution) (i : Nat) (t : TCtl) : Prop :=
  ∀ K J, K ≠ J → ActB t.pc K t → ActB t.pc J t →
    LiveB x i (t.cap K) → LiveB x i (t.cap J) → (t.cap K).base ≠ (t.cap J).base

/-- An event ends the cell of handle `h`: a free, a quarantine or a revoke of
    that handle. -/
def EndsCapForm (e : Ev) (h : Handle) : Prop :=
  (∃ c d shp, e = .free c h d shp) ∨ (∃ c shp, e = .quarantine c h shp) ∨
    (∃ c shp, e = .revoke c h shp)

/-- The thread-history clause at index `i`: every event before `i` that ends a
    cell ends a cell created before that event and recorded not freed at that
    event. This is carried through the thread classification: it is the form
    in which the classification of the earlier thread events (their generation
    facts at their indices) is available at a later allocation, replacing any
    appeal to temporal safety of the whole execution. -/
def CapHistEnds (x : Execution) (i : Nat) : Prop :=
  ∀ f e h, f < i → x.event f = some e → EndsCapForm e h →
    (∃ a sz own l kd pu, x.Created a h.base sz h.gen own l kd pu ∧ a < f) ∧
      (∃ sz st, x.cellsAt f h.base = some (sz, h.gen, st) ∧
        st ≠ CellState.freed)

/-- The cap-history invariant at index `i`: every handle other than the empty
    handle that the control holds was created before `i`, and the history
    clause `CapHistEnds` holds at `i`. -/
def CapHistB (x : Execution) (i : Nat) (t : TCtl) : Prop :=
  (∀ K, t.cap K ≠ noHandle →
    ∃ a sz own l kd pu, x.Created a (t.cap K).base sz (t.cap K).gen own l kd pu ∧
      a < i) ∧ CapHistEnds x i

/-- The starting control has distinct active live bases: at the entry address
    no register is active. -/
theorem basesDistB_init {M : CodeModel} (F : PBigFacts M) {x : Execution} (i : Nat)
    (c : Ctx) : BasesDistB x i (TCtl.init (M.code p_big) c) := by
  intro K J _ hK _ _ _
  unfold ActB at hK
  rw [tcInit_pc, pBig_entry F.elaborateEq c] at hK
  rcases hK with h | ⟨st, hl, -⟩
  · unfold GenCapRange GenCapRangeB at h
    omega
  · unfold LinkPair LinkPairB at hl
    omega

/-- On an interval with no event ending, quarantining, revoking, crashing or
    allocating at a base, the recorded cell at that base does not change. -/
theorem cellsAt_eq_of_quiet {x : Execution} :
    ∀ (j i base : Nat), i ≤ j →
      (∀ f e, x.event f = some e → i ≤ f → f < j →
        (∀ c h d shp, e = .free c h d shp → h.base ≠ base) ∧
        (∀ c h shp, e = .quarantine c h shp → h.base ≠ base) ∧
        (∀ c h shp, e = .revoke c h shp → h.base ≠ base) ∧ e ≠ .crash ∧
        (∀ c sz gn ow lb kd pu du ly shp, e = .alloc c base sz gn ow lb kd pu du ly shp →
          False)) →
      x.cellsAt j base = x.cellsAt i base := by
  intro j
  induction j with
  | zero =>
    intro i base hij _
    have hi0 : i = 0 := by omega
    subst hi0
    rfl
  | succ j ih =>
    intro i base hij hq
    by_cases hij' : i ≤ j
    · have hstep : x.cellsAt (j + 1) base = x.cellsAt j base := by
        cases hev : x.event j with
        | none =>
          simp only [Execution.cellsAt, Execution.cellsStep, hev]
        | some e0 =>
          have hq0 := hq j e0 hev hij' (Nat.lt_succ_self j)
          cases e0 with
          | alloc c b2 sz2 gn2 ow2 lb2 kd2 pu2 du2 ly2 shp2 =>
            by_cases hb : base = b2
            · subst hb
              exact absurd rfl (hq0.2.2.2.2 c sz2 gn2 ow2 lb2 kd2 pu2 du2 ly2 shp2)
            · simp only [Execution.cellsAt, Execution.cellsStep, hev, hb, ↓reduceIte]
          | free c hh d shp =>
            have hb' : ¬ (base = hh.base) := fun hh2 => hq0.1 c hh d shp rfl hh2.symm
            simp only [Execution.cellsAt, Execution.cellsStep, hev, hb', ↓reduceIte]
          | quarantine c hh =>
            have hb' : ¬ (base = hh.base) := fun hh2 => hq0.2.1 c hh rfl hh2.symm
            simp only [Execution.cellsAt, Execution.cellsStep, hev, hb', ↓reduceIte]
          | revoke c hh =>
            have hb' : ¬ (base = hh.base) := fun hh2 => hq0.2.2.1 c hh rfl hh2.symm
            simp only [Execution.cellsAt, Execution.cellsStep, hev, hb', ↓reduceIte]
          | crash => exact absurd rfl hq0.2.2.2.1
          | _ =>
            simp only [Execution.cellsAt, Execution.cellsStep, hev]
      rw [hstep]
      exact ih i base hij'
        (fun f e hf hf1 hf2 => hq f e hf hf1 (lt_trans hf2 (Nat.lt_succ_self j)))
    · have hjeq : i = j + 1 := by omega
      subst hjeq
      rfl

/-- Between two consecutive events of the thread in `evs` no classified event
    ends, quarantines or revokes a cell at a given base, crashes, or allocates
    at that base. -/
theorem noEndsAll_between {x : Execution} {pw : Nat} {evs : List (Nat × Ev)} {i j : Nat}
    (hev2 : ∀ f e, x.event f = some e →
      ((e.ctx = 0 ∧ e.ofHw = false) ∨ e = .crash) → i < f → (f, e) ∈ evs)
    (hmin : ∀ p ∈ evs, j ≤ p.1)
    (hbform : ∀ f e, f < j → x.event f = some e → BEventFormBig pw e) :
    ∀ (base : Nat) (f : Nat) (e : Ev), x.event f = some e → i < f → f < j →
      (∀ c h d shp, e = .free c h d shp → h.base ≠ base) ∧
      (∀ c h shp, e = .quarantine c h shp → h.base ≠ base) ∧
      (∀ c h shp, e = .revoke c h shp → h.base ≠ base) ∧ e ≠ .crash ∧
      (∀ c sz gn ow lb kd pu du ly shp, e = .alloc c base sz gn ow lb kd pu du ly shp →
        False) := by
  intro base f e hf hif hfj
  have hnotmem : (f, e) ∉ evs := fun hmem => by
    have hle := hmin (f, e) hmem
    simp only at hle
    omega
  have hcond : ¬ ((e.ctx = 0 ∧ e.ofHw = false) ∨ e = .crash) :=
    fun hc => hnotmem (hev2 f e hf hc hif)
  have hform := hbform f e hfj hf
  rcases hform with ⟨_, _, _, _, _, _, _, hh, _, _, _⟩ | ⟨_, _, _, _, _, hh, _, _⟩ | ⟨_, _, _, _, hh, _⟩
    | ⟨_, hh⟩ | ⟨_, _, _, _, hh, _⟩ | ⟨_, _, _, _, _, _, hh, _⟩ | ⟨_, _, _, _, _, hh, _⟩
    | ⟨_, _, _, hh, _⟩ | ⟨_, hh⟩ | ⟨_, hh⟩ | ⟨_, hh⟩ | ⟨_, hh⟩ | ⟨_, hh⟩
    | ⟨_, _, _, _, _, hh⟩ | ⟨_, _, hh⟩ | ⟨_, _, hh⟩ | ⟨_, _, _, _, _, hh⟩ | hh | hh | hh | hh
    | hh | hh | hh | ⟨_, hh, _⟩ | hh | ⟨_, hh, _⟩ | ⟨_, hh⟩ | ⟨_, _, hh⟩ | ⟨_, _, hh⟩
    | ⟨_, hh, _, _⟩ | hh | ⟨_, _, _, _, _, _, hh, _, _⟩ | hh | ⟨_, hh, _⟩ | ⟨_, _, hh⟩ | ⟨_, hh⟩ | ⟨_, hh⟩
    <;> first
      | (cases hh; exact (hcond (Or.inl ⟨rfl, rfl⟩)).elim)
      | exact (hcond (Or.inr hh)).elim
      | (cases hh
         refine ⟨?_, ?_, ?_, ?_, ?_⟩
         · intro c h d shp hcon; cases hcon
         · intro c h hcon; cases hcon
         · intro c h hcon; cases hcon
         · intro hcon; cases hcon
         · intro c sz gn ow lb kd pu du ly shp hcon; cases hcon)

/-- The distinctness of active live bases transfers over a quiet interval (the
    control is unchanged). -/
theorem basesDistB_transfer {x : Execution} {i j : Nat} {t : TCtl} (hij : i ≤ j)
    (hq : ∀ (base f : Nat) (e : Ev), x.event f = some e → i ≤ f → f < j →
      (∀ c h d shp, e = .free c h d shp → h.base ≠ base) ∧
      (∀ c h shp, e = .quarantine c h shp → h.base ≠ base) ∧
      (∀ c h shp, e = .revoke c h shp → h.base ≠ base) ∧ e ≠ .crash ∧
      (∀ c sz gn ow lb kd pu du ly shp, e = .alloc c base sz gn ow lb kd pu du ly shp →
        False))
    (h : BasesDistB x i t) : BasesDistB x j t := by
  intro K J hKJ hK hJ hlK hlJ
  apply h K J hKJ hK hJ
  · obtain ⟨a, sz, own, l, kd, pu, st, hcr, hcell, hne⟩ := hlK
    refine ⟨a, sz, own, l, kd, pu, st, hcr, ?_, hne⟩
    rw [cellsAt_eq_of_quiet j i (t.cap K).base hij (fun f e hf hf1 hf2 => hq _ f e hf hf1 hf2)] at hcell
    exact hcell
  · obtain ⟨a, sz, own, l, kd, pu, st, hcr, hcell, hne⟩ := hlJ
    refine ⟨a, sz, own, l, kd, pu, st, hcr, ?_, hne⟩
    rw [cellsAt_eq_of_quiet j i (t.cap J).base hij (fun f e hf hf1 hf2 => hq _ f e hf hf1 hf2)] at hcell
    exact hcell

/-- The cap history transfers over an interval with no ending event: the
    handles are unchanged, so their creations stay before the later index,
    and the history clause only gains indices in the interval, on which no
    event ends a cell. -/
theorem capHistB_transfer {x : Execution} {i j : Nat} {t t' : TCtl} (hij : i ≤ j)
    (hcap : CapHistB x i t) (hcaps : ∀ K, t'.cap K = t.cap K)
    (hnoEnds : ∀ f e, x.event f = some e → i ≤ f → f < j →
      ∀ h, ¬ EndsCapForm e h) :
    CapHistB x j t' := by
  refine ⟨fun K hK => ?_, fun f e h hf hev hends => ?_⟩
  · rw [hcaps K] at hK
    obtain ⟨a, sz, own, l, kd, pu, hcr, hai⟩ := hcap.1 K hK
    exact ⟨a, sz, own, l, kd, pu, by rw [hcaps K]; exact hcr, by omega⟩
  · by_cases hfi : f < i
    · exact hcap.2 f e h hfi hev hends
    · exact (hnoEnds f e hev (by omega) hf h hends).elim

/-- The starting control has the cap history at any index whose history
    clause holds: it holds no handle. -/
theorem capHistB_init {M : CodeModel} {x : Execution} (i : Nat) (c : Ctx)
    (hhist : ∀ f e h, f < i → x.event f = some e → EndsCapForm e h →
      (∃ a sz own l kd pu, x.Created a h.base sz h.gen own l kd pu ∧ a < f) ∧
        (∃ sz st, x.cellsAt f h.base = some (sz, h.gen, st) ∧
          st ≠ CellState.freed)) :
    CapHistB x i (TCtl.init (M.code p_big) c) :=
  ⟨fun K hK => absurd rfl hK, hhist⟩

/-- Two allocations at the same base with the same generation are one event:
    the runtime's freshness of generations. -/
theorem alloc_eq_of_sameGen {x : Execution}
    (hfresh : ∀ a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂, a ≠ b →
      x.event a = some (.alloc c₁ base s₁ g o₁ l₁ k₁ p₁ d₁ y₁ q₁) →
      x.event b = some (.alloc c₂ base s₂ g o₂ l₂ k₂ p₂ d₂ y₂ q₂) →
      False)
    {a b base sz1 sz2 gen ow1 ow2 l1 l2 pu1 pu2 du1 du2 : Nat} {kd1 kd2 : CellKind}
    {c1 c2 shp1 shp2 : Nat} {ly1 ly2 : Nat → Option (Nat × Nat)}
    (ha : x.event a = some (.alloc c1 base sz1 gen ow1 l1 kd1 pu1 du1 ly1 shp1))
    (hb : x.event b = some (.alloc c2 base sz2 gen ow2 l2 kd2 pu2 du2 ly2 shp2)) :
    a = b := by
  by_contra hne
  exact hfresh a b c1 c2 base sz1 sz2 gen ow1 ow2 l1 l2 kd1 kd2 pu1 pu2 du1 du2 ly1 ly2
    shp1 shp2 hne ha hb

/-- The next index of a pairwise increasing event list bounds every index in
    it from below. -/
theorem nextIndex_le_of_mem {x : Execution} {evs : List (Nat × Ev)}
    (hincr : evs.Pairwise (fun p q => p.1 < q.1)) :
    ∀ p ∈ evs, nextIndex x evs ≤ p.1 := by
  cases evs with
  | nil =>
    intro p hp
    cases hp
  | cons q rest =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · obtain ⟨a, b⟩ := p
      exact Nat.le_refl a
    · exact Nat.le_of_lt ((List.pairwise_cons.mp hincr).1 p hp)

/-- A membership in a cons list at a larger first index lies in the tail. -/
theorem mem_tail_of_index_gt {i j : Nat} {e e0 : Ev} {evs : List (Nat × Ev)}
    (h : (j, e0) ∈ (i, e) :: evs) (hji : i < j) : (j, e0) ∈ evs := by
  rcases List.mem_cons.mp h with hEq | hmem
  · have hj : j = i := by
      have := congrArg Prod.fst hEq
      simp only at this
      exact this
    omega
  · exact hmem

end Gabbro.Core.Goal.M1.BigB
