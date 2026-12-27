module

public import Core.Trusted.Proofs.Ideal.Own.Alone
public import Core.Trusted.Proofs.Ideal.Move.Rearranged
public import Core.Trusted.Proofs.AB.Read.Facts
public import Core.Trusted.Proofs.Code.Time

/-
  Whole units follow from the guarantees on machine A (`whole_of_safe`): in a run that is memory-safe and whose cells do
  not overlap, on a host that restores no snapshot (row 27) and hardware that resets no device alone (row 30), every
  unit is whole. A hidden step of a context touches only cells that context alone holds; it stays alone with them,
  forwards and backwards, until its next visible step or its end; and no safe step of somebody else reaches a cell it
  alone holds.
-/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref Gabbro.Core.IdealRun

variable {code : Code} {decl : Decl} {hw : Hw}

/-- A step an instruction makes without anybody seeing it is one a unit may hide. -/
theorem exec_hides {hw' : Hw} {u : CSys} {s : State} {c : Ctx} {l l' : Ctl} {n d cell w : Nat} {tl : List (Ctx × Nat)}
    {i : Instr} {r : Option Step} {v rd : Bool} (h : Exec hw' s c l n tl i r l') (hv : visibleTo s r = false)
    (hr : readsOthers code u (.act c r v d cell w rd) = false) : Hides r := by
  cases h <;> first | exact True.intro | (cases hv; done) | (cases hr; done)

theorem act_hidden {d : Ctx} {r : Option Step} {v b rd : Bool} {n cell w : Nat}
    (h : (implOf code decl hw).visible (some (.act d r v n cell w rd, b)) = false) : v = false ∧ b = false := by
  cases r with
  | none => exact Bool.or_eq_false_iff.mp h
  | some r => cases r <;> first | exact Bool.or_eq_false_iff.mp h | (cases h; done)

theorem path_ind {M : Impl} {P : M.State → List (M.State × Option M.Label) → Prop} (h0 : ∀ s, P s [])
    (h1 : ∀ s l u tr, M.step s l u → P u tr → P s ((s, l) :: tr)) {s t : M.State}
    {tr : List (M.State × Option M.Label)} (hp : Path M s tr t) : P s tr := by
  induction hp with
  | nil s => exact h0 s
  | cons h2 _ ih => exact h1 _ _ _ _ h2 ih

/-- An event changes cells, handles and passed cells as its step does. -/
def SameHolds (s t : State) : Prop :=
  t.cells = s.cells ∧ t.held = s.held ∧ t.sharedCells = s.sharedCells ∧ t.devPending = s.devPending

theorem SameHolds.apart {s t : State} (h : SameHolds s t) (h1 : Spread s) : Spread t := by
  unfold Spread; rw [h.1]; exact h1
theorem SameHolds.holders {out : Ctx → Bool} {s t : State} (h : SameHolds s t) (h1 : Holders out s) : Holders out t :=
  ⟨by rw [h.1, h.2.1]; exact h1.known, by rw [h.1, h.2.1, h.2.2.1]; exact h1.shared, by rw [h.2.2.2]; exact h1.posters⟩
theorem SameHolds.alone {s t : State} (h : SameHolds s t) {c : Ctx} {cap : Cap} {cell : Cell}
    (h1 : Alone s c cap cell) : Alone t c cap cell :=
  ⟨by rw [h.2.1]; exact h1.held, by rw [h.1]; exact h1.at_, h1.live, h1.gen, by rw [h.2.1]; exact h1.only⟩
theorem SameHolds.own {s t : State} (h : SameHolds s t) {c : Ctx} {cap : Cap} {cell : Cell} (h1 : Own t c cap cell) :
    Own s c cap cell :=
  ⟨by rw [← h.2.1]; exact h1.held, by rw [← h.1]; exact h1.at_, h1.live, h1.gen, by rw [← h.2.2.1]; exact h1.unshared⟩

theorem step_head {u v : CSys} {l : Option (CEv × Bool)} (hs : (implOf code decl hw).step u l v) :
    SameHolds (applyOpt u.ref (headOf l)) v.ref := by
  obtain ⟨e, hs, rfl⟩ := hs
  cases hs <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- The state after an event is the one after the steps it hands to the run. -/
theorem step_emit {u v : CSys} {l : Option (CEv × Bool)} (hs : (implOf code decl hw).step u l v) :
    v.ref = u.ref.after (CEv.emit (l.map Prod.fst)) ∧
      ∀ r, headOf l = some r → ∃ rest, CEv.emit (l.map Prod.fst) = r :: rest := by
  obtain ⟨e, hs, rfl⟩ := hs
  cases hs with
  | @act c i r l h1 h2 h3 h4 h5 h6 =>
      cases r with
      | none => exact ⟨rfl, fun r h => by cases h⟩
      | some r => exact ⟨rfl, fun r' h => by cases h; exact ⟨_, rfl⟩⟩
  | env => exact ⟨rfl, fun r' h => by cases h; exact ⟨_, rfl⟩⟩
  | restore => exact ⟨rfl, fun r' h => by cases h; exact ⟨_, rfl⟩⟩
  | _ => exact ⟨rfl, fun r' h => by cases h⟩

/-- What holds of a safe run at every event: who holds what, and that its step is safe. -/
structure Sound (decl : Decl) (x : CSys × Option (CEv × Bool)) : Prop where
  holders : Holders decl.outside x.1.ref
  apart : Spread x.1.ref
  safe : ∀ r, headOf x.2 = some r → memorySafeAt x.1.ref r

/-- The events of a run without what the refinement adds to them. -/
def eventsOf (tr : List (CSys × Option (CEv × Bool))) : List (Option CEv) := tr.map fun x => x.2.map Prod.fst

theorem env_poster {r : Step} {s : State} (h : OutsideStep decl hw hw.confined hw.faults hw.crashes s r) :
    (∀ c via ev, r = .devWrite c via ev → decl.outside c = true) ∧ ∀ snap, r ≠ .restore snap :=
  ⟨fun c via ev h1 => by subst h1; exact h.1, fun snap h1 => by subst h1; exact h.elim⟩

theorem step_holders (hrow : hw.noRestore = true) {u v : CSys} {l : Option (CEv × Bool)}
    (hs : (implOf code decl hw).step u l v) (h : Sound decl (u, l)) : Holders decl.outside v.ref := by
  refine (step_head hs).holders ?_
  cases hr : headOf l with
  | none => exact h.holders
  | some r =>
      have hsafe := h.safe r hr
      obtain ⟨e, hs, rfl⟩ := hs
      cases hs with
      | act h1 h2 h3 h4 h5 h6 =>
          cases hr
          exact h.holders.next hsafe (fun c via ev h7 => by subst h7; cases h6) (exec_ne_restore h6)
      | env h1 =>
          cases hr
          exact h.holders.next hsafe (env_poster h1).1 (env_poster h1).2
      | restore h1 => rw [show hw.noRestore = false from h1] at hrow; cases hrow
      | _ => cases hr

/-- A safe run is sound at every event. -/
theorem path_sound (hrow : hw.noRestore = true) {u v : CSys} {tr : List (CSys × Option (CEv × Bool))}
    (hp : Path (implOf code decl hw) u tr v) (hh : Holders decl.outside u.ref)
    (hm : MemorySafe u.ref (emitted CEv.emit (eventsOf tr)))
    (hd : DisjointRun u.ref (emitted CEv.emit (eventsOf tr))) : ∀ x ∈ tr, Sound decl x := by
  refine path_ind (M := implOf code decl hw) (P := fun u tr => Holders decl.outside (CSys.ref u) →
    MemorySafe (CSys.ref u) (emitted CEv.emit (eventsOf tr)) → DisjointRun (CSys.ref u) (emitted CEv.emit
      (eventsOf tr)) → ∀ x ∈ tr, Sound decl x) (fun _ _ _ _ x hx => absurd hx List.not_mem_nil) ?_ hp hh hm hd
  · intro (s : CSys) l (u : CSys) tr h1 ih hh hm hd
    · obtain ⟨h2, h3⟩ := step_emit h1
      have hm : MemorySafe s.ref (CEv.emit (l.map Prod.fst) ++ emitted CEv.emit (eventsOf tr)) := hm
      have hd : DisjointRun s.ref (CEv.emit (l.map Prod.fst) ++ emitted CEv.emit (eventsOf tr)) := hd
      have hx : Sound decl (s, l) := by
        refine ⟨hh, ⟨fun b cell hc => (hd.1 0 (Nat.zero_le _) b cell hc).1, hd.2 0 (Nat.zero_le _)⟩, fun r hr => ?_⟩
        obtain ⟨rest, h4⟩ := h3 r hr
        exact hm 0 r (by rw [h4]; rfl)
      have hafter : ∀ n, s.ref.after ((CEv.emit (l.map Prod.fst) ++ emitted CEv.emit (eventsOf tr)).take
          ((CEv.emit (l.map Prod.fst)).length + n)) = u.ref.after ((emitted CEv.emit (eventsOf tr)).take n) := by
        intro n
        rw [List.take_length_add_append, h2]
        exact List.foldl_append
      intro x hx'
      rcases List.mem_cons.mp hx' with rfl | hx'
      · exact hx
      · refine ih (step_holders hrow h1 hx) (fun k st hk => ?_) ⟨fun n hn => ?_, fun n hn => ?_⟩ x hx'
        · have h5 := hm ((CEv.emit (l.map Prod.fst)).length + k) st
            (by rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact hk)
          rw [hafter] at h5; exact h5
        · have h5 := hd.1 ((CEv.emit (l.map Prod.fst)).length + n)
            (by rw [List.length_append]; exact Nat.add_le_add_left hn _)
          rw [hafter] at h5; exact h5
        · have h5 := hd.2 ((CEv.emit (l.map Prod.fst)).length + n)
            (by rw [List.length_append]; exact Nat.add_le_add_left hn _)
          rw [hafter] at h5; exact h5

/-- An event that is no visible step of `c` and no end of `c` keeps the handles of `c`. -/
theorem step_keeps (hrow : hw.noPartialReset = true) {u v : CSys} {l : Option (CEv × Bool)} {c : Ctx}
    (hs : (implOf code decl hw).step u l v) (hc : decl.outside c = false)
    (h1 : ¬ ((implOf code decl hw).actor l = some c ∧ (implOf code decl hw).visible l = true))
    (h2 : (implOf code decl hw).ends l c = false) : ∀ r, headOf l = some r → Keeps c r := by
  intro r hr
  obtain ⟨e, hs, rfl⟩ := hs
  cases hs with
  | @act d i r' k g1 g2 g3 g4 g5 g6 =>
      cases hr
      by_cases hd : d = c
      · subst hd
        have hv := act_hidden (Bool.eq_false_iff.mpr fun h => h1 ⟨rfl, h⟩)
        have hh := exec_hides g6 hv.1 hv.2
        cases r <;> first | exact True.intro | exact hh.elim
      · cases g6 <;> first | exact True.intro | exact hd | exact ⟨hd, beq_eq_false_iff_ne.mp h2⟩
  | @env r' ctl' g1 g2 =>
      cases hr
      have hne : ∀ d, decl.outside d = true → d ≠ c := fun d h3 h4 => by rw [h4, hc] at h3; cases h3
      cases r <;> first
        | exact True.intro
        | exact g1.elim
        | exact hne _ g1.1
        | exact ⟨hne _ g1.1, beq_eq_false_iff_ne.mp h2⟩
        | (cases h2; done)
        | (rw [show hw.noPartialReset = false from g1.1] at hrow; cases hrow)
  | restore => cases h2
  | _ => cases hr

/-- A step of somebody else than `c` is one of another context or of the outside. -/
theorem step_others (hrow : hw.noPartialReset = true) {u v : CSys} {l : Option (CEv × Bool)} {c : Ctx} {a : Nat}
    (hs : (implOf code decl hw).step u l v) (hc : decl.outside c = false) (h1 : (implOf code decl hw).actor l ≠ some c)
    (h2 : (implOf code decl hw).touches u l a = true) :
    ∃ r, headOf l = some r ∧ Step.touchesAt u.ref r a = true ∧ (memorySafeAt u.ref r → Others c r) := by
  obtain ⟨e, hs, rfl⟩ := hs
  cases hs with
  | @act d i r k g1 g2 g3 g4 g5 g6 =>
      have hd : d ≠ c := fun h => h1 (congrArg some h)
      cases r with
      | none => cases h2
      | some r => exact ⟨r, rfl, h2, fun _ => by cases g6 <;> exact hd⟩
  | @env r ctl' g1 g2 =>
      have hne : ∀ d, decl.outside d = true → d ≠ c := fun d h3 h4 => by rw [h4, hc] at h3; cases h3
      refine ⟨r, rfl, h2, fun hm => ?_⟩
      cases r <;> first
        | exact True.intro
        | exact g1.elim
        | exact hm.elim
        | exact hne _ g1.1
        | (cases h2; done)
        | (rw [show hw.noPartialReset = false from g1.1] at hrow; cases hrow)
  | _ => cases h2

/-- What a hidden step of `c` touches lies in cells `c` holds and never passed on. -/
theorem step_own {u v : CSys} {l : Option (CEv × Bool)} {c : Ctx} {a : Nat} (hs : (implOf code decl hw).step u l v)
    (h : Sound decl (u, l)) (h1 : (implOf code decl hw).actor l = some c) (h2 : (implOf code decl hw).visible l = false)
    (h3 : (implOf code decl hw).touches u l a = true) :
    decl.outside c = false ∧ ∃ cap cell, Own u.ref c cap cell ∧ Word cap cell a := by
  obtain ⟨e, hs, rfl⟩ := hs
  cases hs with
  | @act d i r k g1 g2 g3 g4 g5 g6 =>
      cases h1
      cases r with
      | none => cases h3
      | some r =>
          have hv := act_hidden h2
          have h4 := hidden_own h.apart (exec_hides g6 hv.1 hv.2) hv.1
            (fun _ _ hx => by cases hx; exact hv.2) (fun x hx => by cases hx; exact h.safe _ rfl) h3
          rw [show (stepOf (some r)).ctx = c from (exec_ctx g6).1] at h4
          exact ⟨g2, h4⟩
  | _ => cases h1

/-- What holds at the event `i` of a run and passes every event from `i` on before `j` holds at `j`. -/
theorem path_carry {M : Impl} {P : M.State → Prop} {s t : M.State} {tr : List (M.State × Option M.Label)}
    (hp : Path M s tr t) {i j : Nat} {x y : M.State × Option M.Label} (hi : tr[i]? = some x) (hj : tr[j]? = some y)
    (hij : i ≤ j) (h : ∀ k z v, i ≤ k → k < j → tr[k]? = some z → M.step z.1 z.2 v → P z.1 → P v) (h0 : P x.1) :
    P y.1 := by
  induction hp generalizing i j x with
  | nil => cases hi
  | @cons s u t l tr h1 h2 ih =>
      cases j with
      | zero =>
          obtain rfl : i = 0 := Nat.le_zero.mp hij
          cases hi; cases hj; exact h0
      | succ j =>
          cases i with
          | succ i =>
              exact ih hi hj (Nat.le_of_succ_le_succ hij) (fun k z v g1 g2 g3 =>
                h (k + 1) z v (Nat.succ_le_succ g1) (Nat.succ_lt_succ g2) g3) h0
          | zero =>
              cases hi
              have hu : P u := h 0 (s, l) u (Nat.le_refl _) (Nat.succ_pos _) rfl h1 h0
              cases h2 with
              | nil => cases hj
              | @cons _ u' _ l' tr' h3 h4 =>
                  exact ih (x := (u, l')) (i := 0) rfl hj (Nat.zero_le _)
                    (fun k z v _ g2 g3 => h (k + 1) z v (Nat.zero_le _) (Nat.succ_lt_succ g2) g3) hu

/-- What holds at the event `j` of a run and was there before every event from `i` on before `j` holds at `i`. -/
theorem path_back {M : Impl} {P : M.State → Prop} {s t : M.State} {tr : List (M.State × Option M.Label)}
    (hp : Path M s tr t) {i j : Nat} {x y : M.State × Option M.Label} (hi : tr[i]? = some x) (hj : tr[j]? = some y)
    (hij : i ≤ j) (h : ∀ k z v, i ≤ k → k < j → tr[k]? = some z → M.step z.1 z.2 v → P v → P z.1) (h0 : P y.1) :
    P x.1 :=
  Classical.byContradiction fun h1 => path_carry (P := fun s => ¬ P s) hp hi hj hij
    (fun k z v g1 g2 g3 g4 g5 g6 => g5 (h k z v g1 g2 g3 g4 g6)) h1 h0

/-- A hidden step ends nobody, and neither does a safe step that touches a word. -/
theorem hidden_stays {l : Option (CEv × Bool)} {c : Ctx} (h1 : (implOf code decl hw).actor l = some c)
    (h2 : (implOf code decl hw).visible l = false) : (implOf code decl hw).ends l c = false := by
  rcases l with _ | ⟨e, b⟩
  · rfl
  · cases e with
    | act d r v n cell w rd =>
        cases r with
        | none => rfl
        | some r => cases r <;> first | rfl | (cases h2; done)
    | _ => cases h1

theorem touch_stays (hrow : hw.noPartialReset = true) {u v : CSys} {l : Option (CEv × Bool)} {c : Ctx} {a : Nat}
    (hs : (implOf code decl hw).step u l v) (h : (implOf code decl hw).touches u l a = true) :
    (implOf code decl hw).ends l c = false := by
  obtain ⟨e, hs, rfl⟩ := hs
  cases hs with
  | @act d i r k g1 g2 g3 g4 g5 g6 =>
      cases r with
      | none => rfl
      | some r => cases r <;> first | rfl | (cases h; done)
  | @env r ctl' g1 g2 =>
      cases r <;> first
        | rfl
        | (cases h; done)
        | (rw [show hw.noPartialReset = false from g1.1] at hrow; cases hrow)
  | restore => cases h
  | _ => rfl

/-- **Whole units from the guarantees, on A.** A run that is memory-safe and whose cells do not overlap has whole units,
    where the host restores no snapshot (row 27) and no device is reset alone (row 30). -/
theorem whole_of_safe (h27 : hw.noRestore = true) (h30 : hw.noPartialReset = true) {u v : CSys}
    {tr : List (CSys × Option (CEv × Bool))} (hp : Path (implOf code decl hw) u tr v) (hh : Holders decl.outside u.ref)
    (hm : MemorySafe u.ref (emitted CEv.emit (eventsOf tr))) (hd : DisjointRun u.ref (emitted CEv.emit (eventsOf tr))) :
    WholeUnits (implOf code decl hw) tr := by
  intro c i j a x y hi hj h1 h2 h3 _ h4 h5
  by_contra hno
  have hsound : ∀ {k z}, tr[k]? = some z → Sound decl z := fun hz =>
    path_sound h27 hp hh hm hd _ (List.mem_of_getElem? hz)
  obtain ⟨v1, hx⟩ := path_step hp x (List.mem_of_getElem? hi)
  obtain ⟨v2, hy⟩ := path_step hp y (List.mem_of_getElem? hj)
  obtain ⟨hc, cap, cell, ho, ha⟩ := step_own hx (hsound hi) h1 h2 h4
  obtain ⟨r, hr, ht, hot⟩ := step_others h30 hy hc h3 h5
  have hkeep : ∀ k z v, (i < k ∧ k < j ∨ j < k ∧ k < i ∨ k = i ∨ k = j) → tr[k]? = some z →
      (implOf code decl hw).step z.1 z.2 v → ∀ r, headOf z.2 = some r → Keeps c r := by
    intro k z v hk hz hs
    refine step_keeps h30 hs hc (fun h6 => ?_) (Bool.eq_false_iff.mpr fun h6 => ?_)
    · rcases hk with hk | hk | rfl | rfl
      · exact hno ⟨k, z, hz, Or.inl hk, Or.inl h6⟩
      · exact hno ⟨k, z, hz, Or.inr hk, Or.inl h6⟩
      · cases hi.symm.trans hz; rw [h2] at h6; cases h6.2
      · cases hj.symm.trans hz; exact h3 h6.1
    · rcases hk with hk | hk | rfl | rfl
      · exact hno ⟨k, z, hz, Or.inl hk, Or.inr h6⟩
      · exact hno ⟨k, z, hz, Or.inr hk, Or.inr h6⟩
      · cases hi.symm.trans hz; rw [hidden_stays h1 h2] at h6; cases h6
      · cases hj.symm.trans hz; rw [touch_stays h30 hy h5] at h6; cases h6
  have halone : Alone y.1.ref c cap cell := by
    rcases Nat.lt_trichotomy i j with hlt | rfl | hlt
    · refine path_carry (P := fun s : CSys => Alone s.ref c cap cell) hp hi hj (Nat.le_of_lt hlt)
        (fun k z v g1 g2 g3 g4 g5 => (step_head g4).alone ?_) (ho.alone (hsound hi).holders)
      have hk := hkeep k z v ((Nat.lt_or_eq_of_le g1).elim (fun g => Or.inl ⟨g, g2⟩)
        fun g => Or.inr (Or.inr (Or.inl g.symm))) g3 g4
      cases hr : headOf z.2 with
      | none => exact g5
      | some r => exact g5.next ((hsound g3).safe r hr) (hk r hr)
    · rw [hi] at hj; cases hj; exact absurd h1 h3
    · refine Own.alone (path_back (P := fun s : CSys => Own s.ref c cap cell) hp hj hi (Nat.le_of_lt hlt)
        (fun k z v g1 g2 g3 g4 g5 => ?_) ho) (hsound hj).holders
      have g6 := (step_head g4).own g5
      have hk := hkeep k z v ((Nat.lt_or_eq_of_le g1).elim (fun g => Or.inr (Or.inl ⟨g, g2⟩))
        fun g => Or.inr (Or.inr (Or.inr g.symm))) g3 g4
      cases hr : headOf z.2 with
      | none => rw [hr] at g6; exact g6
      | some r => rw [hr] at g6; exact Own.back (hsound g3).holders (hk r hr) g6
  have hs := (hsound hj).safe r hr
  exact Bool.false_ne_true ((halone.untouched (hsound hj).holders (hsound hj).apart hc hs (hot hs) ha).symm.trans ht)

end Gabbro.Core.Goal
