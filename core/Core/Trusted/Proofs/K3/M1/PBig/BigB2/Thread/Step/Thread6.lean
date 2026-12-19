module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.Step.Thread5c
public import Core.Trusted.Axiomatic.Memory

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Generation facts across an index interval for `p_big` over machine B: a cell
  recorded alive at index `i` stays recorded alive at a later index `j` when
  no event in between frees or quarantines it at its base, crashes, or
  allocates at its base; a handle used at a success-path address is alive at
  the current index, by its generation fact at the previous index. The
  interval between two consecutive thread events has no ending event of the
  thread's cell: classified events of other contexts are hardware events or
  crashes, and thread events of this context are exactly the thread's events.
-/

/-- A cell recorded alive at `i` stays recorded alive at `j` when no event in
    `[i, j)` frees it at its base, crashes, or allocates at its base. -/
theorem cellsAt_alive_of_alive {x : Execution} :
    ∀ (j i base size gen : Nat) (st : CellState), i ≤ j →
      x.cellsAt i base = some (size, gen, st) → st ≠ CellState.freed →
      (∀ f e, x.event f = some e → i ≤ f → f < j →
        (∀ c h d shp, e = .free c h d shp → h.base ≠ base) ∧ e ≠ .crash ∧
        (∀ c sz gn ow lb kd pu du ly shp, e = .alloc c base sz gn ow lb kd pu du ly shp →
          False)) →
      ∃ st', x.cellsAt j base = some (size, gen, st') ∧ st' ≠ CellState.freed := by
  intro j
  induction j with
  | zero =>
    intro i base size gen st hij hi hst _
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [Execution.cellsAt] at hi
    cases hi
  | succ j ih =>
    intro i base size gen st hij hi hst hends
    by_cases hij' : i ≤ j
    · obtain ⟨st', hst', hst'ne⟩ := ih i base size gen st hij' hi hst
        (fun f e hf hf1 hf2 => hends f e hf hf1 (lt_trans hf2 (Nat.lt_succ_self j)))
      cases hev : x.event j with
      | none =>
        refine ⟨st', ?_, hst'ne⟩
        simp only [Execution.cellsAt, Execution.cellsStep, hev]
        exact hst'
      | some e0 =>
        have hstep0 := hends j e0 hev hij' (Nat.lt_succ_self j)
        cases e0 with
        | alloc c b2 sz2 gn2 ow2 lb2 kd2 pu2 du2 ly2 shp2 =>
          by_cases hb : base = b2
          · subst hb
            exact absurd rfl (hstep0.2.2 c sz2 gn2 ow2 lb2 kd2 pu2 du2 ly2 shp2)
          · refine ⟨st', ?_, hst'ne⟩
            simp only [Execution.cellsAt, Execution.cellsStep, hev, hb, ↓reduceIte]
            exact hst'
        | free c hh d shp =>
          have hne := hstep0.1 c hh d shp rfl
          have hb' : ¬ (base = hh.base) := fun hh2 => hne hh2.symm
          refine ⟨st', ?_, hst'ne⟩
          simp only [Execution.cellsAt, Execution.cellsStep, hev, hb', ↓reduceIte]
          exact hst'
        | quarantine c hh =>
          by_cases hb : base = hh.base
          · subst hb
            refine ⟨CellState.quarantined, ?_, fun hh => by cases hh⟩
            simp only [Execution.cellsAt, Execution.cellsStep, hev, ↓reduceIte, hst', Option.map_some]
          · refine ⟨st', ?_, hst'ne⟩
            simp only [Execution.cellsAt, Execution.cellsStep, hev, hb, ↓reduceIte]
            exact hst'
        | revoke c hh =>
          by_cases hb : base = hh.base
          · subst hb
            refine ⟨CellState.quarantined, ?_, fun hh => by cases hh⟩
            simp only [Execution.cellsAt, Execution.cellsStep, hev, ↓reduceIte, hst', Option.map_some]
          · refine ⟨st', ?_, hst'ne⟩
            simp only [Execution.cellsAt, Execution.cellsStep, hev, hb, ↓reduceIte]
            exact hst'
        | crash => exact absurd rfl hstep0.2.1
        | _ =>
          refine ⟨st', ?_, hst'ne⟩
          simp only [Execution.cellsAt, Execution.cellsStep, hev]
          exact hst'
    · have hjeq : i = j + 1 := by omega
      subst hjeq
      exact ⟨st, hi, hst⟩

/-- A cell allocated at `a` is recorded alive at the next index. -/
theorem cellsAt_alloc_succ {x : Execution} {a base size gen : Nat}
    {c owner lb kind purpose dur ly shp : Nat} {kind' : CellKind} {ly' : Nat → Option (Nat × Nat)}
    (hev : x.event a = some (.alloc c base size gen owner lb kind' purpose dur ly' shp)) :
    x.cellsAt (a + 1) base = some (size, gen, CellState.live) := by
  show Execution.cellsStep (x.event a) (x.cellsAt a) base = some (size, gen, CellState.live)
  simp only [Execution.cellsStep, hev, ↓reduceIte]

/-- Between two consecutive events of the thread in `evs` no classified event
    ends a cell at a given base, crashes, or allocates at that base. -/
theorem noEnds_between {x : Execution} {pw : Nat} {evs : List (Nat × Ev)} {i j base : Nat}
    (hev2 : ∀ f e, x.event f = some e →
      ((e.ctx = 0 ∧ e.ofHw = false) ∨ e = .crash) → (f, e) ∈ evs)
    (hmin : ∀ p ∈ evs, j ≤ p.1)
    (hbform : ∀ f e, f < j → x.event f = some e → BEventFormBig pw e) :
    ∀ f e, x.event f = some e → i < f → f < j →
      (∀ c h d shp, e = .free c h d shp → h.base ≠ base) ∧ e ≠ .crash ∧
      (∀ c sz gn ow lb kd pu du ly shp, e = .alloc c base sz gn ow lb kd pu du ly shp →
        False) := by
  intro f e hf hif hfj
  have hnotmem : (f, e) ∉ evs := fun hmem => by
    have hle := hmin (f, e) hmem
    simp only at hle
    omega
  have hcond : ¬ ((e.ctx = 0 ∧ e.ofHw = false) ∨ e = .crash) :=
    fun hc => hnotmem (hev2 f e hf hc)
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
         refine ⟨?_, ?_, ?_⟩
         · intro c h d shp hcon; cases hcon
         · intro hcon; cases hcon
         · intro c sz gn ow lb kd pu du ly shp hcon; cases hcon)

/-- A handle used at a success-path address or just after a successful
    allocation is recorded alive at the current index. -/
theorem genB_alive {x : Execution} {i pc : Nat} {t : TCtl} (hgenB : GenB x i pc t) {K : Nat}
    (hK : GenCapRange pc K ∨ ∃ st, LinkPair pc K st ∧ t.reg st ≠ 0) :
    ∃ a sz own l kd pu st, x.Created a (t.cap K).base sz (t.cap K).gen own l kd pu ∧
      x.cellsAt i (t.cap K).base = some (sz, (t.cap K).gen, st) ∧
      st ≠ CellState.freed := by
  by_cases hex : ∃ a sz own l kd pu st, x.Created a (t.cap K).base sz (t.cap K).gen own l kd pu ∧
      x.cellsAt i (t.cap K).base = some (sz, (t.cap K).gen, st) ∧
      st ≠ CellState.freed
  · exact hex
  · exfalso
    have htop : x.CellLabel i (t.cap K) (1 <<< 64) :=
      Or.inr ⟨fun a sz own l kd pu st hpair =>
        hex ⟨a, sz, own, l, kd, pu, st, hpair.2.1, hpair.2.2.1, hpair.2.2.2⟩, rfl⟩
    have h00 := hgenB K hK (1 <<< 64) htop
    omega

/-- A recorded cell was allocated at some earlier index. -/
theorem cellsAt_some_created {x : Execution} :
    ∀ (i base sz gen : Nat) (st : CellState),
      x.cellsAt i base = some (sz, gen, st) →
      ∃ a own l kd pu, x.Created a base sz gen own l kd pu ∧ a < i := by
  intro i
  induction i with
  | zero =>
    intro base sz gen st h
    simp only [Execution.cellsAt] at h
    cases h
  | succ i ih =>
    intro base sz gen st h
    simp only [Execution.cellsAt] at h
    cases hev : x.event i with
    | none =>
      simp only [Execution.cellsAt, Execution.cellsStep, hev] at h
      obtain ⟨a, own, l, kd, pu, ha⟩ := ih base sz gen st h
      exact ⟨a, own, l, kd, pu, ha.1, by omega⟩
    | some e0 =>
      cases e0 with
      | alloc c b2 sz2 gn2 ow2 lb2 kd2 pu2 du2 ly2 shp2 =>
        by_cases hb : base = b2
        · subst hb
          simp only [Execution.cellsAt, Execution.cellsStep, hev, ↓reduceIte] at h
          injection h with h1
          simp only [Prod.mk.injEq] at h1
          obtain ⟨h1, h2, -⟩ := h1
          subst h1
          subst h2
          exact ⟨i, ow2, lb2, kd2, pu2, ⟨c, du2, ly2, shp2, hev⟩, by omega⟩
        · simp only [Execution.cellsAt, Execution.cellsStep, hev, hb, ↓reduceIte] at h
          obtain ⟨a, own, l, kd, pu, ha⟩ := ih base sz gen st h
          exact ⟨a, own, l, kd, pu, ha.1, by omega⟩
      | free c hh d shp =>
        by_cases hb : base = hh.base
        · subst hb
          simp only [Execution.cellsAt, Execution.cellsStep, hev, ↓reduceIte] at h
          cases hci : x.cellsAt i hh.base with
          | none => simp only [hci, Option.map_none] at h; cases h
          | some c0 =>
            obtain ⟨sz0, gn0, st0⟩ := c0
            simp only [hci, Option.map_some] at h
            injection h with h1
            simp only [Prod.mk.injEq] at h1
            obtain ⟨h1, h2, -⟩ := h1
            subst h1
            subst h2
            obtain ⟨a, own, l, kd, pu, ha⟩ := ih hh.base sz0 gn0 st0 hci
            exact ⟨a, own, l, kd, pu, ha.1, by omega⟩
        · simp only [Execution.cellsAt, Execution.cellsStep, hev, hb, ↓reduceIte] at h
          obtain ⟨a, own, l, kd, pu, ha⟩ := ih base sz gen st h
          exact ⟨a, own, l, kd, pu, ha.1, by omega⟩
      | quarantine c hh =>
        by_cases hb : base = hh.base
        · subst hb
          simp only [Execution.cellsAt, Execution.cellsStep, hev, ↓reduceIte] at h
          cases hci : x.cellsAt i hh.base with
          | none => simp only [hci, Option.map_none] at h; cases h
          | some c0 =>
            obtain ⟨sz0, gn0, st0⟩ := c0
            simp only [hci, Option.map_some] at h
            injection h with h1
            simp only [Prod.mk.injEq] at h1
            obtain ⟨h1, h2, -⟩ := h1
            subst h1
            subst h2
            obtain ⟨a, own, l, kd, pu, ha⟩ := ih hh.base sz0 gn0 st0 hci
            exact ⟨a, own, l, kd, pu, ha.1, by omega⟩
        · simp only [Execution.cellsAt, Execution.cellsStep, hev, hb, ↓reduceIte] at h
          obtain ⟨a, own, l, kd, pu, ha⟩ := ih base sz gen st h
          exact ⟨a, own, l, kd, pu, ha.1, by omega⟩
      | revoke c hh =>
        by_cases hb : base = hh.base
        · subst hb
          simp only [Execution.cellsAt, Execution.cellsStep, hev, ↓reduceIte] at h
          cases hci : x.cellsAt i hh.base with
          | none => simp only [hci, Option.map_none] at h; cases h
          | some c0 =>
            obtain ⟨sz0, gn0, st0⟩ := c0
            simp only [hci, Option.map_some] at h
            injection h with h1
            simp only [Prod.mk.injEq] at h1
            obtain ⟨h1, h2, -⟩ := h1
            subst h1
            subst h2
            obtain ⟨a, own, l, kd, pu, ha⟩ := ih hh.base sz0 gn0 st0 hci
            exact ⟨a, own, l, kd, pu, ha.1, by omega⟩
        · simp only [Execution.cellsAt, Execution.cellsStep, hev, hb, ↓reduceIte] at h
          obtain ⟨a, own, l, kd, pu, ha⟩ := ih base sz gen st h
          exact ⟨a, own, l, kd, pu, ha.1, by omega⟩
      | crash =>
        simp only [Execution.cellsAt, Execution.cellsStep, hev] at h
        cases hci : x.cellsAt i base with
        | none => simp only [hci, Option.map_none] at h; cases h
        | some c0 =>
          obtain ⟨sz0, gn0, st0⟩ := c0
          simp only [hci, Option.map_some] at h
          injection h with h1
          simp only [Prod.mk.injEq] at h1
          obtain ⟨h1, h2, -⟩ := h1
          subst h1
          subst h2
          obtain ⟨a, own, l, kd, pu, ha⟩ := ih base sz0 gn0 st0 hci
          exact ⟨a, own, l, kd, pu, ha.1, by omega⟩
      | _ =>
        simp only [Execution.cellsAt, Execution.cellsStep, hev] at h
        obtain ⟨a, own, l, kd, pu, ha⟩ := ih base sz gen st h
        exact ⟨a, own, l, kd, pu, ha.1, by omega⟩

/-- The generation facts transfer over an index interval on which the control
    (registers, handles and address) does not change and no cell ends. -/
theorem genB_transfer {x : Execution} {i j pc : Nat} {t t' : TCtl}
    (hall0 : ∀ a base size gen owner l kind purpose,
      x.Created a base size gen owner l kind purpose → l = 0)
    (hij : i ≤ j) (hgenB : GenB x i pc t)
    (hcap : ∀ K, t'.cap K = t.cap K) (hpc' : t'.pc = pc) (hreg : ∀ r, t'.reg r = t.reg r)
    (hends : ∀ (base : Nat) (f : Nat) (e : Ev), x.event f = some e → i ≤ f → f < j →
      (∀ c h d shp, e = .free c h d shp → h.base ≠ base) ∧ e ≠ .crash ∧
      (∀ c sz gn ow lb kd pu du ly shp, e = .alloc c base sz gn ow lb kd pu du ly shp →
        False)) :
    GenB x j t'.pc t' := by
  intro K hK lb hl
  rw [hpc'] at hK
  rcases hl with ⟨a2, sz2, ow2, kd2, pu2, st2, hai2, hcr2, hcell2, hne2⟩ | ⟨hnocr, htop⟩
  · exact hall0 a2 _ sz2 _ ow2 lb kd2 pu2 hcr2
  · exfalso
    have hK2 : GenCapRange pc K ∨ ∃ st, LinkPair pc K st ∧ t.reg st ≠ 0 := by
      rcases hK with h | ⟨st, hl2, hr⟩
      · exact Or.inl h
      · exact Or.inr ⟨st, hl2, by rw [← hreg st]; exact hr⟩
    obtain ⟨a3, sz3, own3, l3, kd3, pu3, st3, hcr3, hcell3, hst3ne⟩ := genB_alive hgenB hK2
    obtain ⟨a4, own4, l4, kd4, pu4, hcr4, ha4i⟩ :=
      cellsAt_some_created i (t.cap K).base sz3 (t.cap K).gen st3 hcell3
    obtain ⟨st4, hcell4, hst4ne⟩ := cellsAt_alive_of_alive j i (t.cap K).base sz3
      (t.cap K).gen st3 hij hcell3 hst3ne
      (fun f e hf hf1 hf2 => hends (t.cap K).base f e hf hf1 hf2)
    refine hnocr a4 sz3 own4 l4 kd4 pu4 st4 ⟨by omega, ?_, ?_, hst4ne⟩
    · rw [hcap K]; exact hcr4
    · rw [hcap K]; exact hcell4


/-- A recorded cell stays recorded (in some state) at later indices. -/
theorem cellsAt_some_of_some {x : Execution} :
    ∀ (j i base sz gen : Nat) (st : CellState), i ≤ j →
      x.cellsAt i base = some (sz, gen, st) →
      ∃ sz' gen' st', x.cellsAt j base = some (sz', gen', st') := by
  intro j
  induction j with
  | zero =>
    intro i base sz gen st hij hi
    have hi0 : i = 0 := by omega
    subst hi0
    exact ⟨sz, gen, st, hi⟩
  | succ j ih =>
    intro i base sz gen st hij hi
    by_cases hij' : i ≤ j
    · obtain ⟨sz', gen', st', hj⟩ := ih i base sz gen st hij' hi
      cases hev : x.event j with
      | none =>
        exact ⟨sz', gen', st', by
          simp only [Execution.cellsAt, Execution.cellsStep, hev]; exact hj⟩
      | some e0 =>
        cases e0 with
        | alloc c b2 sz2 gn2 ow2 lb2 kd2 pu2 du2 ly2 shp2 =>
          by_cases hb : base = b2
          · subst hb
            exact ⟨sz2, gn2, CellState.live, by
              simp only [Execution.cellsAt, Execution.cellsStep, hev, ↓reduceIte]⟩
          · exact ⟨sz', gen', st', by
              simp only [Execution.cellsAt, Execution.cellsStep, hev, hb, ↓reduceIte]; exact hj⟩
        | free c hh d shp =>
          by_cases hb : base = hh.base
          · subst hb
            exact ⟨sz', gen', CellState.freed, by
              simp only [Execution.cellsAt, Execution.cellsStep, hev, ↓reduceIte, hj, Option.map_some]⟩
          · exact ⟨sz', gen', st', by
              simp only [Execution.cellsAt, Execution.cellsStep, hev, hb, ↓reduceIte]; exact hj⟩
        | quarantine c hh =>
          by_cases hb : base = hh.base
          · subst hb
            exact ⟨sz', gen', CellState.quarantined, by
              simp only [Execution.cellsAt, Execution.cellsStep, hev, ↓reduceIte, hj, Option.map_some]⟩
          · exact ⟨sz', gen', st', by
              simp only [Execution.cellsAt, Execution.cellsStep, hev, hb, ↓reduceIte]; exact hj⟩
        | revoke c hh =>
          by_cases hb : base = hh.base
          · subst hb
            exact ⟨sz', gen', CellState.quarantined, by
              simp only [Execution.cellsAt, Execution.cellsStep, hev, ↓reduceIte, hj, Option.map_some]⟩
          · exact ⟨sz', gen', st', by
              simp only [Execution.cellsAt, Execution.cellsStep, hev, hb, ↓reduceIte]; exact hj⟩
        | crash =>
          exact ⟨sz', gen', CellState.freed, by
            simp only [Execution.cellsAt, Execution.cellsStep, hev, hj, Option.map_some]⟩
        | _ =>
          exact ⟨sz', gen', st', by
            simp only [Execution.cellsAt, Execution.cellsStep, hev]; exact hj⟩
    · have hjeq : i = j + 1 := by omega
      subst hjeq
      exact ⟨sz, gen, st, hi⟩

/-- Along thread allocations at a base, recorded generations do not decrease. -/
theorem cellsAt_gen_mono {x : Execution}
    (hgenalloc : ∀ (f base sz gn : Nat) (c own lb kd pu du ly shp),
      x.event f = some (.alloc c base sz gn own lb kd pu du ly shp) →
      gn = (x.cellsAt f base).elim 0 (fun c => c.2.1 + 1)) :
    ∀ (j i base sz gen sz' gen' : Nat) (st st' : CellState), i ≤ j →
      x.cellsAt i base = some (sz, gen, st) → x.cellsAt j base = some (sz', gen', st') →
      gen ≤ gen' := by
  intro j
  induction j with
  | zero =>
    intro i base sz gen sz' gen' st st' hij hi hj
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [Execution.cellsAt] at hi
    cases hi
  | succ j ih =>
    intro i base sz gen sz' gen' st st' hij hi hj
    by_cases hij' : i ≤ j
    · cases hev : x.event j with
      | none =>
        simp only [Execution.cellsAt, Execution.cellsStep, hev] at hj
        exact ih i base sz gen sz' gen' st st' hij' hi hj
      | some e0 =>
        have hstep : Execution.cellsStep (x.event j) (x.cellsAt j) base =
            some (sz', gen', st') := hj
        cases e0 with
        | alloc c b2 sz2 gn2 ow2 lb2 kd2 pu2 du2 ly2 shp2 =>
          by_cases hb : base = b2
          · subst hb
            have hgn := hgenalloc j base sz2 gn2 c ow2 lb2 kd2 pu2 du2 ly2 shp2 hev
            simp only [Execution.cellsAt, Execution.cellsStep, hev, ↓reduceIte] at hj
            injection hj with h1
            simp only [Prod.mk.injEq] at h1
            obtain ⟨-, h2, -⟩ := h1
            subst h2
            have hle : gen ≤ (x.cellsAt j base).elim 0 (fun c => c.2.1 + 1) := by
              cases hcj : x.cellsAt j base with
              | none =>
                obtain ⟨sz', gen'', st', hcj'⟩ :=
                  cellsAt_some_of_some j i base sz gen st hij' hi
                rw [hcj] at hcj'
                cases hcj'
              | some c0 =>
                obtain ⟨sz0, gn0, st0⟩ := c0
                have hle1 := ih i base sz gen sz0 gn0 st st0 hij' hi hcj
                have hgn2 : gn2 = gn0 + 1 := by
                  rw [hcj] at hgn
                  exact hgn
                show gen ≤ gn0 + 1
                omega
            omega
          · simp only [Execution.cellsAt, Execution.cellsStep, hev, hb, ↓reduceIte] at hj
            exact ih i base sz gen sz' gen' st st' hij' hi hj
        | free c hh d shp =>
          by_cases hb : base = hh.base
          · subst hb
            simp only [Execution.cellsAt, Execution.cellsStep, hev, ↓reduceIte] at hj
            cases hci : x.cellsAt j hh.base with
            | none => simp only [hci, Option.map_none] at hj; cases hj
            | some c0 =>
              obtain ⟨sz0, gn0, st0⟩ := c0
              simp only [hci, Option.map_some] at hj
              injection hj with h1
              simp only [Prod.mk.injEq] at h1
              obtain ⟨-, h2, -⟩ := h1
              subst h2
              exact ih i hh.base sz gen sz0 gn0 st st0 hij' hi hci
          · simp only [Execution.cellsAt, Execution.cellsStep, hev, hb, ↓reduceIte] at hj
            exact ih i base sz gen sz' gen' st st' hij' hi hj
        | quarantine c hh =>
          by_cases hb : base = hh.base
          · subst hb
            simp only [Execution.cellsAt, Execution.cellsStep, hev, ↓reduceIte] at hj
            cases hci : x.cellsAt j hh.base with
            | none => simp only [hci, Option.map_none] at hj; cases hj
            | some c0 =>
              obtain ⟨sz0, gn0, st0⟩ := c0
              simp only [hci, Option.map_some] at hj
              injection hj with h1
              simp only [Prod.mk.injEq] at h1
              obtain ⟨-, h2, -⟩ := h1
              subst h2
              exact ih i hh.base sz gen sz0 gn0 st st0 hij' hi hci
          · simp only [Execution.cellsAt, Execution.cellsStep, hev, hb, ↓reduceIte] at hj
            exact ih i base sz gen sz' gen' st st' hij' hi hj
        | revoke c hh =>
          by_cases hb : base = hh.base
          · subst hb
            simp only [Execution.cellsAt, Execution.cellsStep, hev, ↓reduceIte] at hj
            cases hci : x.cellsAt j hh.base with
            | none => simp only [hci, Option.map_none] at hj; cases hj
            | some c0 =>
              obtain ⟨sz0, gn0, st0⟩ := c0
              simp only [hci, Option.map_some] at hj
              injection hj with h1
              simp only [Prod.mk.injEq] at h1
              obtain ⟨-, h2, -⟩ := h1
              subst h2
              exact ih i hh.base sz gen sz0 gn0 st st0 hij' hi hci
          · simp only [Execution.cellsAt, Execution.cellsStep, hev, hb, ↓reduceIte] at hj
            exact ih i base sz gen sz' gen' st st' hij' hi hj
        | crash =>
          simp only [Execution.cellsAt, Execution.cellsStep, hev] at hj
          cases hci : x.cellsAt j base with
          | none => simp only [hci, Option.map_none] at hj; cases hj
          | some c0 =>
            obtain ⟨sz0, gn0, st0⟩ := c0
            simp only [hci, Option.map_some] at hj
            injection hj with h1
            simp only [Prod.mk.injEq] at h1
            obtain ⟨-, h2, -⟩ := h1
            subst h2
            exact ih i base sz gen sz0 gn0 st st0 hij' hi hci
        | _ =>
          simp only [Execution.cellsAt, Execution.cellsStep, hev] at hj
          exact ih i base sz gen sz' gen' st st' hij' hi hj
    · have hjeq : i = j + 1 := by omega
      subst hjeq
      injection hi.symm.trans hj with h1
      simp only [Prod.mk.injEq] at h1
      obtain ⟨-, h2, -⟩ := h1
      omega

end Gabbro.Core.Goal.M1.BigB
