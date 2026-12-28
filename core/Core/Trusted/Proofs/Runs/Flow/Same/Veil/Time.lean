module

public import Core.Trusted.Proofs.Runs.Flow.Same.Veil.Runs
public import Core.Trusted.Proofs.Runs.Flow.Leftover

/-
  The time of an instruction and the trace it leaves in the hardware are the same from two controls an observer cannot
  tell apart, on hardware where no operand moves a duration (row 5) and where a register counts only where it is read
  (rows 12 and 15).
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- What a text with a secret asks of the hardware: rows 5, 12 and 15, and a host that learns nothing of a payload from
    the time of a call. -/
structure Hw.Even (hw : Hw) : Prop where
  steady : (catalogue 5).holds hw
  buffers : (catalogue 12).holds hw
  reads : (catalogue 15).holds hw
  blind : hw.blindHost = true

theorem Hw.even_erfuellbar (hw : Hw) : ∃ h : Hw, h.hash = hw.hash ∧ h.timingCell = hw.timingCell ∧ h.Even :=
  ⟨{ hw with
      dur := fun _ _ _ => 1, touch := fun w _ _ => w, storeBypass := false, bufferSampling := false,
      divStaleSafe := true, specFollowsCode := true, rsbSafe := true, bhiSafe := true, blindHost := true },
    rfl, rfl, ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩,
    ⟨⟨rfl, rfl, rfl⟩, rfl⟩, ⟨⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ => rfl⟩, rfl⟩

variable {hw : Hw} {s s' : State} {l l' m m' : Ctl} {i : Instr} {decl : Decl} {L N : Bound} {ℓ : Nat}

theorem Ctl.Beside.sameBut (h : l.Beside ℓ L m) :
    l.SameBut (fun r => Above ℓ (L.num r)) (fun _ => False) { m with msg := l.msg } :=
  ⟨by rw [h.same], rfl, fun r hr => (h.reg r hr).symm, fun k _ => by rw [h.same]⟩

theorem Ctl.Beside.reaches (h : l.Beside ℓ L m) (hs : s.Beside ℓ s') (hr : ∀ r ∈ i.flow.2.1, ¬ Above ℓ (L.num r)) :
    touchAddr l i = touchAddr m i ∧ cellBases s l i = cellBases s' m i := by
  have h1 := h.sameBut.reaches s hr fun _ _ h => h
  have hs := hs.same
  generalize s'.received = R at hs
  generalize s'.prompted = P at hs
  generalize s'.regOf = O at hs
  subst hs
  cases i <;> exact h1

/-- Whether an instruction may read a secret: an arithmetic one whose time does not follow its operands, or a send. -/
def Instr.MayRead : Instr → Prop
  | .arith o _ _ _ => o ≠ .div ∧ o ≠ .mod
  | .send .. => True
  | _ => False

theorem Bound.Opens.pub (ho : L.Opens decl i) (hi : ¬ i.MayRead) : ∀ r ∈ i.flow.2.1, L.Pub r := by
  cases i with
  | arith o r a b =>
    rcases ho with h | ⟨h1, h2⟩
    · exact (hi h).elim
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact h1
      · cases List.mem_singleton.mp hq
        exact h2
  | send => exact (hi trivial).elim
  | store => exact ho.1
  | grant k dst auth =>
    obtain ⟨h1, rfl⟩ := ho
    intro q hq
    cases List.mem_singleton.mp hq
    exact h1
  | crypto k n p algo =>
    cases ho
    exact fun q hq => nomatch hq
  | _ => exact ho

theorem Bound.Opens.dur (hh : hw.Even) (h : l.Beside ℓ L m) (hs : s.Beside ℓ s') (ho : L.Opens decl i) (w : Nat) :
    hw.dur i w (ctlView s l i) = hw.dur i w (ctlView s' m i) := by
  have hpc : l.pc = m.pc := by rw [h.same]
  by_cases hi : i.MayRead
  · cases i with
    | arith o r a b =>
      refine hh.steady.1 _ w _ _ (fun o' r' a' b' h1 => ?_) nofun nofun nofun nofun nofun nofun hpc rfl rfl
      cases h1
      exact hi
    | send q p lb ch rel auth =>
      obtain ⟨h1, h2, rfl⟩ := ho
      refine (hh.steady.1 (.send q p lb ch rel none) w (ctlView s l (.send q p lb ch rel none)) { ctlView s l (.send q
          p lb ch rel none) with
        reg := fun r => if r = p then m.reg p else l.reg r } nofun nofun nofun nofun nofun
        (fun q' p' lb' ch' rel' au' h1 => ?_) nofun rfl rfl rfl).trans
        ((Hw.ReadsOnly.of_rows hh.reads).dur (.send q p lb ch rel none) w _ (ctlView s' m (.send q p lb ch rel none))
            hpc rfl rfl fun r hr => ?_)
      · cases h1
        exact ⟨hh.blind, fun r hr => (if_neg hr).symm⟩
      · show (if r = p then m.reg p else l.reg r) = m.reg r
        by_cases h3 : r = p
        · rw [if_pos h3, h3]
        · rw [if_neg h3]
          rcases List.mem_cons.mp hr with rfl | hr
          · exact (h.pub h1).symm
          · exact (h3 (List.mem_singleton.mp hr)).elim
    | _ => exact hi.elim
  · have h1 := ho.pub hi
    obtain ⟨h2, h3⟩ := h.reaches (i := i) hs fun r hr => (h1 r hr).not_above
    exact (Hw.ReadsOnly.of_rows hh.reads).dur i w _ _ hpc h2 h3 fun r hr => (h.pub (h1 r hr)).symm

/-- What an instruction leaves in the hardware is the same. -/
theorem Bound.Opens.touch (hh : hw.Even) (h : l.Beside ℓ L m) (hs : s.Beside ℓ s') (ho : L.Opens decl i)
    (h' : l'.Beside ℓ (L.after decl i) m') (w : Nat) :
    hw.touch w i (touchOf s l l' i) = hw.touch w i (touchOf s' m m' i) := by
  have hpc : l.pc = m.pc := by rw [h.same]
  have hpc' : l'.pc = m'.pc := by rw [h'.same]
  have hR := Hw.ReadsOnly.of_rows hh.reads
  have hB := hh.steady.2 hh.reads.1.1
  by_cases hi : i.MayRead
  · cases i with
    | arith o r a b =>
      refine hB _ w _ _ (fun o' r' a' b' h1 => ?_) nofun nofun nofun nofun nofun nofun hpc hpc' rfl rfl
      cases h1
      exact hi
    | send q p lb ch rel auth =>
      obtain ⟨h1, h2, rfl⟩ := ho
      refine (hB (.send q p lb ch rel none) w (touchOf s l l' (.send q p lb ch rel none)) { touchOf s l l' (.send q p
          lb ch rel none) with
        before := fun r => if r = p then m.reg p else l.reg r } nofun nofun nofun nofun nofun
        (fun q' p' lb' ch' rel' au' h1 => ?_) nofun rfl rfl rfl rfl).trans
        (hR.touch (.send q p lb ch rel none) w _ (touchOf s' m m' (.send q p lb ch rel none)) hpc hpc' rfl rfl rfl
            (fun r hr => ?_) nofun)
      · cases h1
        exact ⟨hh.blind, fun r hr => (if_neg hr).symm⟩
      · show (if r = p then m.reg p else l.reg r) = m.reg r
        by_cases h3 : r = p
        · rw [if_pos h3, h3]
        · rw [if_neg h3]
          rcases List.mem_cons.mp hr with rfl | hr
          · exact (h.pub h1).symm
          · exact (h3 (List.mem_singleton.mp hr)).elim
    | _ => exact hi.elim
  · have h1 := ho.pub hi
    obtain ⟨h2, h3⟩ := h.reaches (i := i) hs fun r hr => (h1 r hr).not_above
    have hb : ∀ r ∈ i.flow.2.1, l.reg r = m.reg r := fun r hr => (h.pub (h1 r hr)).symm
    have plain : L.after decl i = L.wrote i.flow.1 → takenPayload l' i = takenPayload m' i →
        hw.touch w i (touchOf s l l' i) = hw.touch w i (touchOf s' m m' i) := fun h4 h5 =>
      hR.touch i w _ _ hpc hpc' h2 h3 h5 hb fun r hr => by
        refine (h'.reg r ?_).symm
        rw [h4]
        show ¬ Above ℓ (if r ∈ i.flow.1 then some 0 else L.num r)
        rw [if_pos hr]
        exact fun h => h (flows_zero ℓ)
    cases i with
    | arith o r a b =>
      refine hR.touch _ w _ _ hpc hpc' h2 h3 rfl hb fun q hq => ?_
      cases List.mem_singleton.mp hq
      refine (h'.reg r ?_).symm
      show ¬ Above ℓ (upd L.num r (joinBound (L.num a) (L.num b)) r)
      rw [show L.num a = some 0 from h1 a List.mem_cons_self,
        show L.num b = some 0 from h1 b (List.mem_cons_of_mem _ List.mem_cons_self), show ∀ x, upd L.num r x r = x from
        fun _ => if_pos rfl]
      exact fun h => h (flows_zero ℓ)
    | const r n =>
      refine hR.touch _ w _ _ hpc hpc' h2 h3 rfl hb fun q hq => ?_
      cases List.mem_singleton.mp hq
      refine (h'.reg r ?_).symm
      show ¬ Above ℓ (upd L.num r (some 0) r)
      rw [show ∀ x, upd L.num r x r = x from fun _ => if_pos rfl]
      exact fun h => h (flows_zero ℓ)
    | send => exact (hi trivial).elim
    | take k q => exact hB _ w _ _ nofun nofun nofun nofun nofun nofun (fun k' q' h4 => by
        cases h4
        exact ⟨hh.blind, hb q List.mem_cons_self⟩) hpc hpc' h2 h3
    | msgPayload r k => exact hB _ w _ _ nofun nofun nofun nofun nofun nofun nofun hpc hpc' h2 h3
    | stop => exact hR.touch _ w _ _ hpc hpc' h2 h3 rfl hb nofun
    | switchDomain d => exact hR.touch _ w _ _ hpc hpc' h2 h3 rfl hb nofun
    | _ => exact plain rfl rfl

end Gabbro.Core.Ref
