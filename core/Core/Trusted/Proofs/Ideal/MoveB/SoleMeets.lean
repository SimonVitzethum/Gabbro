module

public import Core.Trusted.Proofs.Ideal.MoveB.Meets
public import Core.Trusted.Proofs.Ideal.Own.RefinesB
public import Core.Trusted.Proofs.Ideal.Whole

/-
  An execution with the guarantees read by the place of its events (`placesB`): its units are whole also where an event
  meets the record of a cell besides its words (`whole_places`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.IdealRun

variable {x : Execution} {out : Ctx → Bool} {dur : Option (Nat × Nat)}

/-- What the refinement of B reads of the event at `i`: the event, and whether it is shown there. -/
def Execution.labelAt (x : Execution) (out : Ctx → Bool) (dur : Option (Nat × Nat)) (i : Nat) : Option (Ev × Bool) :=
  (x.event i).map fun e => (e, e.shown out dur (x.upTo i))

/-- An execution as the refinement of B reads it (`implB`), its steps named by their places. An event of the environment
    that stands where the control of a context stands (an answer, a transient run, a fault of a register) belongs to the
    unit it stands in. -/
noncomputable def placesB (x : Execution) (out : Ctx → Bool) (dur : Option (Nat × Nat)) : Impl :=
  let M := implB (fun _ => True) out dur
  { State := Unit
    Label := Nat
    step := fun _ _ _ => True
    actor := fun l => l.elim none fun i => M.actor (x.labelAt out dur i)
    visible := fun l => l.elim false fun i => M.visible (x.labelAt out dur i)
    ends := fun l c => l.elim false fun i => M.ends (x.labelAt out dur i) c
    touches := fun _ l a => l.elim false fun i => @decide (∃ e, x.event i = some e ∧ e.Meets x a)
      (Classical.propDecidable _)
    completes := fun l => l.elim none fun i => match x.event i with
      | some (.recv c _) | some (.spec c ..) | some (.glitch c ..) | some (.glitchPc c ..) | some (.undSet c ..) =>
          some c
      | _ => none }

/-- The events of an execution in their order. -/
def Execution.places (x : Execution) : List (Unit × Option Nat) := (List.range x.size).map fun i => ((), some i)

theorem Execution.places_at {k : Nat} {z : Unit × Option Nat} (h : x.places[k]? = some z) :
    k < x.size ∧ z = ((), some k) := by
  unfold Execution.places at h
  rw [List.getElem?_map] at h
  obtain ⟨i, h1, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨h2, h3⟩ := List.getElem?_eq_some_iff.mp h1
  rw [List.length_range] at h2
  rw [List.getElem_range] at h3
  exact ⟨h2, by rw [h3]⟩

theorem Execution.places_get {k : Nat} (h : k < x.size) : x.places[k]? = some ((), some k) := by
  unfold Execution.places
  rw [List.getElem?_map, List.getElem?_range h]; rfl

theorem Execution.WellFormed.upTo_get (hx : x.WellFormed) {i k : Nat} (hi : i ≤ x.size) :
    (x.upTo i)[k]? = if k < i then x.event k else none := by
  unfold Execution.upTo
  induction i with
  | zero => rfl
  | succ i ih =>
      have hs : (x.event i).isSome = true := (hx.domain i).mpr hi
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hs
      have hl : ((List.range i).filterMap x.event).length = i := by
        rw [List.length_filterMap_eq_countP, List.countP_eq_length.mpr, List.length_range]
        intro a ha
        exact (hx.domain a).mpr (Nat.lt_of_lt_of_le (List.mem_range.mp ha) (Nat.le_of_succ_le hi))
      rw [List.range_succ, List.filterMap_append, List.filterMap_cons_some he, List.filterMap_nil]
      rcases Nat.lt_trichotomy k i with h | rfl | h
      · rw [List.getElem?_append_left (by rw [hl]; exact h), ih (Nat.le_of_succ_le hi), if_pos h,
          if_pos (Nat.lt_succ_of_lt h)]
      · rw [List.getElem?_append_right (Nat.le_of_eq hl), hl, Nat.sub_self, if_pos (Nat.lt_succ_self k), he]; rfl
      · rw [List.getElem?_append_right (by rw [hl]; exact Nat.le_of_lt h), hl, if_neg (by omega)]
        exact List.getElem?_eq_none (by show 1 ≤ k - i; omega)

theorem Execution.WellFormed.upTo_agree (hx : x.WellFormed) {i : Nat} (hi : i ≤ x.size) :
    Agree x (x.upTo i) ∧ (x.upTo i).length = i := by
  constructor
  · intro k e h
    rw [hx.upTo_get hi] at h
    split at h
    · exact ⟨e, h, rfl⟩
    · cases h
  · refine Nat.le_antisymm ?_ (Nat.le_of_not_lt fun h => ?_)
    · refine Nat.le_of_not_lt fun h => ?_
      have h1 := List.getElem?_eq_getElem h
      rw [hx.upTo_get hi, if_neg (Nat.lt_irrefl i)] at h1
      cases h1
    · have h1 : (x.upTo i)[(x.upTo i).length]? = none := List.getElem?_eq_none (Nat.le_refl _)
      rw [hx.upTo_get hi, if_pos h] at h1
      have h2 := (hx.domain _).mpr (Nat.lt_of_lt_of_le h hi)
      rw [h1] at h2; cases h2

theorem Execution.Covers.made {h : Handle} {t : Nat} (hc : x.Covers h t) :
    ∃ d b s, x.Makes d b h.base s h.gen ∧ h.base ≤ t ∧ t < h.base + s := by
  obtain ⟨n, s, o, l, k, p, h1, h2⟩ := hc
  obtain ⟨d, h3⟩ := h1.makes
  exact ⟨d, n, s, h3, h2⟩

/-- A hidden event of a context meets words of a cell that context alone holds. -/
theorem hidden_meets (R : Ruled out x) {evs : List Ev} {e : Ev} {t : Nat} (hA : Agree x evs)
    (he : x.event evs.length = some e) (hv : visibleAfter dur evs e = false) (ht : e.Meets x t) :
    ∃ a b s g, Sole x e.ctx evs.length a b s g ∧ b ≤ t ∧ t < b + s := by
  have K := R.kept
  have hv' := Ev.untimed_hidden hv
  cases e with
  | access h ev au d =>
      have hu := K.uses (c := ev.ctx) (h := h) he ⟨rfl, rfl⟩
      rcases ht with ht | ht
      · exact hidden_sole R hA he hv' (beq_iff_eq.mpr ht)
      · rw [← ht]
        exact K.alone he rfl hu (hA.kept (or_false (or_false hv').1).2) (K.extent hu.2)
  | erase c h =>
      exact K.alone he rfl ((K.temporal.1 _ _ c h he ⟨rfl, rfl⟩).resolve_right fun h1 =>
          h1.elim (fun h1 => by obtain ⟨-, ⟨_, _, _, _, h1, -⟩, -⟩ := h1; cases he.symm.trans h1)
            fun h1 => hA.unrevoked K.wf (or_false hv').2 h1.2) (hA.kept (or_false hv').1)
        (Execution.Covers.made ht)
  | ctEq c a b du fa fb told =>
      refine hidden_sole R hA he hv' (Bool.or_eq_true_iff.mpr (ht.imp beq_iff_eq.mpr beq_iff_eq.mpr))
  | crypto c key nonce p au du nf =>
      cases nonce with
      | none => cases ht
      | some n => exact hidden_sole R hA he hv' (Bool.or_eq_true_iff.mpr (Or.inr (beq_iff_eq.mpr ht)))
  | _ => first | (cases ht; done) | cases hv

/-- Whoever else meets a word creates, uses or gives back a cell over it. -/
theorem meets_user (R : Ruled out x) {e : Ev} {c j t : Nat} (he : x.event j = some e) (hc : out c = false)
    (ho : e.ofHw = false → e.ctx ≠ c) (hf : ∀ l v, e ≠ .fault l v) (ht : e.Meets x t) : User x c j t := by
  have K := R.kept
  have hA : Agree x [] := fun i e h => by cases h
  have calm : e.ofHw = false → ¬ x.Crash j := fun h2 h3 => by
    rcases h3 with h3 | h3 <;> (cases he.symm.trans h3; cases h2)
  have use : ∀ {h : Handle}, e.Uses e.ctx h → (∀ d h' du sh, e ≠ .free d h' du sh) → (∀ d h', e ≠ .erase d h') →
      e.ofHw = false → h.base = t → User x c j t := fun hu hf hr hh h1 => by
    have h2 := K.uses he hu hf hr
    rw [← h1]
    exact K.user (ho hh) he (calm hh) h2 (K.extent h2.2)
  cases e with
  | alloc d b s g o l k p du y sh =>
      have h1 : 0 < s := (K.disjoint.1 _ _ _ _ _ _ _ _ (Or.inl ⟨d, du, y, sh, he⟩)).1
      have h2 : b ≤ t ∧ t < b + s := ht.elim (fun h => by omega) id
      exact .makes (ho rfl) (Or.inl ⟨o, l, k, p, du, y, sh, he⟩) h2.1 h2.2
  | allocFresh d b s g o l k p du y sh n =>
      have h1 : 0 < s := (K.disjoint.1 _ _ _ _ _ _ _ _ (Or.inr ⟨d, du, y, sh, n, he⟩)).1
      have h2 : b ≤ t ∧ t < b + s := ht.elim (fun h => by omega) id
      exact .makes (ho rfl) (Or.inr ⟨o, l, k, p, du, y, sh, n, he⟩) h2.1 h2.2
  | free d h du sh =>
      have ht : h.base = t := ht
      rcases K.temporal.1 j _ d h he ⟨rfl, rfl⟩ with h1 | h1 | h1
      · rw [← ht]; exact K.user (ho rfl) he (calm rfl) h1 (K.extent h1.2)
      · obtain ⟨-, -, -, r, c', h', shp, h2, h3, h4, -⟩ := id h1
        have h5 := K.uses (c := c') (h := h') h2 ⟨rfl, rfl⟩
        obtain ⟨d', b, s, h6, h7, h8⟩ := K.extent h5.2
        rw [h3, h4] at h6
        rw [h3] at h7 h8
        rw [← ht]
        exact .reclaims (.inl h1) ⟨d', h6⟩ h7 h8
      · cases h1.1
  | quarantine d h sh => exact use (h := h) ⟨rfl, rfl⟩ nofun nofun rfl ht
  | revoke d h sh => exact use (h := h) ⟨rfl, rfl⟩ nofun nofun rfl ht
  | erase d h =>
      rcases K.temporal.1 j _ d h he ⟨rfl, rfl⟩ with h1 | h1
      · exact K.user (ho rfl) he (calm rfl) h1 (Execution.Covers.made ht)
      · obtain ⟨d', b, s, h2, h3, h4⟩ := Execution.Covers.made ht
        exact .reclaims (h1.imp id fun h1 => ⟨⟨d, he⟩, h1.2⟩) ⟨d', h2⟩ h3 h4
  | access h ev au d =>
      rcases ht with ht | ht
      · exact touch_user R hA he hc ho (beq_iff_eq.mpr ht)
      · exact use (h := h) ⟨rfl, rfl⟩ nofun nofun rfl ht
  | drainDevTo h ev v => exact touch_user R hA he hc ho (beq_iff_eq.mpr ht)
  | drainDev l => exact touch_user R hA he hc ho (beq_iff_eq.mpr ht)
  | ctEq d a b du fa fb told =>
      exact touch_user R hA he hc ho (Bool.or_eq_true_iff.mpr (ht.imp beq_iff_eq.mpr beq_iff_eq.mpr))
  | crypto d key nonce p au du nf =>
      cases nonce with
      | none => cases ht
      | some n =>
          refine touch_user R hA he hc ho ?_
          show (coversIn [] key t || n.1 == t) = true
          exact Bool.or_eq_true_iff.mpr (Or.inr (beq_iff_eq.mpr ht))
  | undWrite l v => exact (R.noWrite _ _ _ he).elim
  | resetDev d => exact (R.noReset _ _ he).elim
  | fault l v => exact (hf _ _ rfl).elim
  | _ => cases ht

theorem placesB_tame : Tame (placesB x out dur) where
  ends l c h := by
    cases l with
    | none => cases h
    | some i =>
        change (implB (fun _ => True) out dur).ends (x.labelAt out dur i) c = true at h
        change (implB (fun _ => True) out dur).actor (x.labelAt out dur i) = none ∨ (implB (fun _ => True) out
            dur).visible _ = true
        cases hl : x.labelAt out dur i with
        | none => exact Or.inl rfl
        | some p =>
            obtain ⟨e, b⟩ := p
            rw [hl] at h
            cases e <;> first | (cases h; done) | exact Or.inl rfl | exact Or.inr rfl
  completes l c h := by
    cases l with
    | none => cases h
    | some i =>
        change (match x.event i with
          | some (.recv c _) | some (.spec c ..) | some (.glitch c ..) | some (.glitchPc c ..)
            | some (.undSet c ..) => some c
          | _ => none) = some c at h
        change (implB (fun _ => True) out dur).actor (x.labelAt out dur i) = none
        unfold Execution.labelAt
        cases he : x.event i with
        | none => rfl
        | some e =>
            rw [he] at h
            cases e <;> first | (cases h; done) | rfl

/-- **Whole units by the places of the events**, on B, in an execution without a memory fault. -/
theorem whole_places (R : Ruled out x) (hf : ∀ i l v, x.event i ≠ some (.fault l v)) :
    WholeUnits (placesB x out dur) x.places := by
  intro c i j t (y : Unit × Option Nat) (z : Unit × Option Nat) hi hj h1 h2 h3 _ h4 h5
  obtain ⟨hin, rfl⟩ := Execution.places_at hi
  obtain ⟨hjn, rfl⟩ := Execution.places_at hj
  have hwf := R.kept.wf
  obtain ⟨e, he, hm⟩ := (@decide_eq_true_iff _ (_)).mp h4
  obtain ⟨e', he', hm'⟩ := (@decide_eq_true_iff _ (_)).mp h5
  have lab : ∀ {k e}, x.event k = some e → x.labelAt out dur k = some (e, e.shown out dur (x.upTo k)) := fun h => by
    unfold Execution.labelAt; rw [h]; rfl
  change (implB (fun _ => True) out dur).actor (x.labelAt out dur i) = some c at h1
  change (implB (fun _ => True) out dur).visible (x.labelAt out dur i) = false at h2
  change (implB (fun _ => True) out dur).actor (x.labelAt out dur j) ≠ some c at h3
  rw [lab he] at h1 h2
  rw [lab he'] at h3
  have h1' : (if e.ofEnv out then none else some e.ctx) = some c := h1
  split at h1'
  · cases h1'
  rename_i henv
  have hctx : e.ctx = c := Option.some.inj h1'
  have henv := Bool.eq_false_iff.mpr henv
  have hc : out c = false := by rw [← hctx]; exact own_inside henv
  obtain ⟨hA, hl⟩ := hwf.upTo_agree (Nat.le_of_lt hin)
  obtain ⟨a, b, s, g, S, h8, h9⟩ := hidden_meets R hA (by rw [hl]; exact he) (own_hidden henv h2) hm
  rw [hl, hctx] at S
  have ho : e'.ofHw = false → e'.ctx ≠ c := by
    intro hh h6
    have h7 : (if e'.ofEnv out then none else some e'.ctx) ≠ some c := h3
    have h10 : e'.ofEnv out = (e'.ofHw || out e'.ctx) := by
      cases e' <;> first | rfl | (cases hm'; done) | exact (R.noReset _ _ he').elim
    rw [h10, hh, h6, hc] at h7
    exact h7 rfl
  obtain ⟨p, h10, ep, h11, h12⟩ := R.kept.between S h8 h9
    (meets_user R he' hc ho (fun l v h => hf _ l v (he'.trans (congrArg some h))) hm')
  have hp : p < x.size := by omega
  refine ⟨p, _, Execution.places_get hp, h10, ?_⟩
  change ((implB (fun _ => True) out dur).actor (x.labelAt out dur p) = some c ∧
    (implB (fun _ => True) out dur).visible (x.labelAt out dur p) = true) ∨
    (implB (fun _ => True) out dur).ends (x.labelAt out dur p) c = true
  rw [lab h11]
  exact loud_shows hc h12

end Gabbro.Core.Axiomatic
