module

public import Core.Trusted.Proofs.AB.Inv.VisRun
public import Core.Trusted.Proofs.AB.Inv.LastCreation

/-
  What the reading says about updates, persists and crashes among the events read so far is what B says about
  them in the whole reading, as long as the earlier events are those of the whole reading: an allocation or
  erasure zeroes a word in both or in neither, and so for persists, since an erasure or persist names a cell
  with one allocation; every event comes before a later crash and after an earlier one.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- Whether an event of B is a crash. -/
def isCrashEv : Ev → Bool
  | .crash => true
  | .crashWarm => true
  | _ => false

theorem isCrashEv_iff {e : Ev} : isCrashEv e = true ↔ e = .crash ∨ e = .crashWarm := by
  constructor
  · intro h
    cases e with
    | crash => exact Or.inl rfl
    | crashWarm => exact Or.inr rfl
    | _ => cases h
  · intro h
    rcases h with rfl | rfl <;> rfl

/-- The event belongs to the events context `c` follows: one of its own, or a crash. -/
def Mine (c : Ctx) (e : Ev) : Prop := (e.ctx = c ∧ e.ofHw = false) ∨ isCrashEv e = true

theorem mine_iff {c : Ctx} {e : Ev} : Mine c e ↔ (e.ctx = c ∧ e.ofHw = false) ∨ e = .crash ∨ e = .crashWarm := by
  unfold Mine
  rw [isCrashEv_iff]

instance (c : Ctx) (e : Ev) : Decidable (Mine c e) := by
  unfold Mine
  exact inferInstance

/-- The size of a cell among the events comes from an allocation among them. -/
theorem cellSizeIn_alloc {h : Handle} {sz : Nat} :
    ∀ (evs : List Ev), cellSizeIn evs h = some sz →
      ∃ (n : Nat) (c : Ctx) (o lb : Nat) (k : CellKind) (p du shp : Nat) (ly : (Nat → Option (Nat × Nat))),
        evs[n]? = some (Ev.alloc c h.base sz h.gen o lb k p du ly shp) ∨
          ∃ content, evs[n]? = some (Ev.allocFresh c h.base sz h.gen o lb k p du ly shp content) := by
  intro evs
  induction evs with
  | nil => intro h; cases h
  | cons x xs ih =>
    intro hs
    unfold cellSizeIn at hs
    rw [List.findSome?_cons] at hs
    cases hx : allocSize h x with
    | some b =>
      rw [hx] at hs
      cases hs
      cases x with
      | alloc c b' s g o lb k p du ly shp =>
        have hx' : (if b' = h.base ∧ g = h.gen then some s else none) = some sz := hx
        by_cases hbg : b' = h.base ∧ g = h.gen
        · rw [if_pos hbg] at hx'
          cases hx'
          obtain ⟨rfl, rfl⟩ := hbg
          exact ⟨0, c, o, lb, k, p, du, shp, ly, Or.inl rfl⟩
        · rw [if_neg hbg] at hx'
          cases hx'
      | allocFresh c b' s g o lb k p du ly shp content =>
        have hx' : (if b' = h.base ∧ g = h.gen then some s else none) = some sz := hx
        by_cases hbg : b' = h.base ∧ g = h.gen
        · rw [if_pos hbg] at hx'
          cases hx'
          obtain ⟨rfl, rfl⟩ := hbg
          exact ⟨0, c, o, lb, k, p, du, shp, ly, Or.inr ⟨content, rfl⟩⟩
        · rw [if_neg hbg] at hx'
          cases hx'
      | _ => cases hx
    | none =>
      rw [hx] at hs
      obtain ⟨n, c', o', lb', k', p', du', shp', ly', hn⟩ := ih hs
      exact ⟨n + 1, c', o', lb', k', p', du', shp', ly', hn⟩

variable {R evs : List Ev} {dom : Ctx → Nat}

theorem covers_of_in (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?) {h : Handle} {l : Loc}
    (hc : coversIn evs h l = true) : (Execution.ofList R dom dR).Covers h l := by
  unfold coversIn at hc
  cases hs : cellSizeIn evs h with
  | none => rw [hs] at hc; cases hc
  | some sz =>
    rw [hs] at hc
    change (decide (h.base ≤ l) && decide (l < h.base + sz)) = true at hc
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
    obtain ⟨n, c, o, lb, k, p, du, shp, ly, hn⟩ := cellSizeIn_alloc evs hs
    rcases hn with hn | ⟨cv, hn⟩
    · have hnl : n < evs.length := (List.getElem?_eq_some_iff.mp hn).1
      exact ⟨n, sz, o, lb, k, p, Or.inl ⟨c, du, ly, shp, by show R[n]? = _; rw [hpre n hnl, hn]⟩, hc.1, hc.2⟩
    · have hnl : n < evs.length := (List.getElem?_eq_some_iff.mp hn).1
      exact ⟨n, sz, o, lb, k, p, Or.inr ⟨c, du, ly, shp, cv, by show R[n]? = _; rw [hpre n hnl, hn]⟩, hc.1, hc.2⟩

/-- The reading's creation of the durable cell again is B's. -/
theorem keepsAt_iff (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?) {u : Nat} (hu : u < evs.length) :
    (Execution.ofList R dom dR).KeepsAt u ↔ keepsIn dR evs u = true := by
  have hx : ∀ i, i ≤ u → (Execution.ofList R dom dR).event i = evs[i]? := fun i hi => hpre i (by omega)
  constructor
  · rintro ⟨c, b, n, gen, owner, label, kind, purpose, d, ly, shp, hd, hu', a, c', s', g', o', l', k', p', d', y', q',
      hau, ha, hfl, hown, hkind, hno⟩
    have hd' : dR = some (b, n) := hd
    subst hd'
    rw [hx u (Nat.le_refl _)] at hu'
    rw [hx a (by omega)] at ha
    rcases ha with ha | ⟨cv, ha⟩ <;> rcases hu' with hu' | ⟨cv2, hu'⟩ <;> (
      have hlast : lastKeyAt evs b u = some (l', o', k') := by
        show (lastWhere u fun a => allocAt b evs[a]?).bind (fun a => allocKey evs[a]?) = _
        have hw : lastWhere u (fun a => allocAt b evs[a]?) = some a := by
          refine lastWhere_of hau (by rw [ha]; exact decide_eq_true rfl) fun v h1 h2 => ?_
          cases hv : evs[v]? with
          | none => rfl
          | some e =>
            cases e with
            | alloc c'' base s'' g'' o'' l'' k'' p'' d'' y'' shp =>
              show decide (base = b) = false
              apply decide_eq_false
              rintro rfl
              exact (hno v c'' s'' g'' o'' l'' k'' p'' d'' y'' shp h1 h2).1 (by rw [hx v (by omega)]; exact hv)
            | allocFresh c'' base s'' g'' o'' l'' k'' p'' d'' y'' shp content'' =>
              show decide (base = b) = false
              apply decide_eq_false
              rintro rfl
              exact (hno v c'' s'' g'' o'' l'' k'' p'' d'' y'' shp h1 h2).2 content'' (by rw [hx v (by omega)]; exact hv)
            | _ => rfl
        rw [hw]
        show allocKey evs[a]? = some (l', o', k')
        rw [ha]
        rfl
      show (allocAt b evs[u]? && decide (allocExtent evs[u]? = some n) &&
        keyFlowsInto (lastKeyAt evs b u) (allocKey evs[u]?)) = true
      rw [hu', hlast]
      show (decide (b = b) && decide (some n = some n) &&
        (decide (Flows l' label) && decide ((o', k') = (owner, kind)) && decide (k' = kind))) = true
      rw [decide_eq_true rfl, decide_eq_true rfl, decide_eq_true hfl, decide_eq_true (by rw [hown, hkind]),
        decide_eq_true hkind]
      rfl
    )
  · intro h
    rcases dR with _ | ⟨b, n⟩
    · cases h
    · change (allocAt b evs[u]? && decide (allocExtent evs[u]? = some n) &&
        keyFlowsInto (lastKeyAt evs b u) (allocKey evs[u]?)) = true at h
      cases hu' : evs[u]? with
      | none => rw [hu'] at h; cases h
      | some e =>
        rw [hu'] at h
        cases e with
        | alloc c base size gen owner label kind purpose d ly shp =>
          change (decide (base = b) && decide (some size = some n) &&
            keyFlowsInto (lastKeyAt evs b u) (some (label, owner, kind))) = true at h
          rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
          obtain ⟨⟨rfl, hsz⟩, hf⟩ := h
          cases hsz
          cases hl : lastWhere u (fun a => allocAt base evs[a]?) with
          | none =>
            have hn : lastKeyAt evs base u = none := by
              show (lastWhere u fun a => allocAt base evs[a]?).bind (fun a => allocKey evs[a]?) = none
              rw [hl]
              rfl
            rw [hn] at hf
            cases hf
          | some a =>
            obtain ⟨hau, hpa, hno⟩ := lastWhere_some hl
            cases ha : evs[a]? with
            | none => rw [ha] at hpa; cases hpa
            | some ea =>
              cases ea with
              | alloc c' b' s' g' o' l' k' p' d' y' shp' =>
                have hb' : b' = base := by
                  rw [ha] at hpa
                  exact decide_eq_true_iff.mp hpa
                subst hb'
                have hlab : lastKeyAt evs b' u = some (l', o', k') := by
                  show (lastWhere u fun a => allocAt b' evs[a]?).bind (fun a => allocKey evs[a]?) = _
                  rw [hl]
                  show allocKey evs[a]? = _
                  rw [ha]
                  rfl
                rw [hlab] at hf
                change (decide (Flows l' label) && decide ((o', k') = (owner, kind)) &&
                  decide (k' = kind)) = true at hf
                rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
                  decide_eq_true_eq, Prod.mk.injEq] at hf
                refine ⟨c, b', _, gen, owner, label, kind, purpose, d, ly, shp, rfl, Or.inl (by rw [hx u (Nat.le_refl _), hu']),
                  a, c', s', g', o', l', k', p', d', y', shp', hau, Or.inl (by rw [hx a (by omega), ha]), hf.1.1, hf.1.2.1, hf.2,
                  fun a' c'' s'' g'' o'' l'' k'' p'' d'' y'' q'' h1 h2 => ⟨fun hev => ?_, fun content hev => ?_⟩⟩
                · rw [hx a' (by omega)] at hev
                  have hfa := hno a' h1 h2
                  rw [hev, show allocAt b' (some (Ev.alloc c'' b' s'' g'' o'' l'' k'' p'' d'' y'' q'')) = true from
                    decide_eq_true rfl] at hfa
                  cases hfa
                · rw [hx a' (by omega)] at hev
                  have hfa := hno a' h1 h2
                  rw [hev, show allocAt b' (some (Ev.allocFresh c'' b' s'' g'' o'' l'' k'' p'' d'' y'' q'' content)) = true from
                    decide_eq_true rfl] at hfa
                  cases hfa
              | allocFresh c' b' s' g' o' l' k' p' d' y' shp' content' =>
                have hb' : b' = base := by
                  rw [ha] at hpa
                  exact decide_eq_true_iff.mp hpa
                subst hb'
                have hlab : lastKeyAt evs b' u = some (l', o', k') := by
                  show (lastWhere u fun a => allocAt b' evs[a]?).bind (fun a => allocKey evs[a]?) = _
                  rw [hl]
                  show allocKey evs[a]? = _
                  rw [ha]
                  rfl
                rw [hlab] at hf
                change (decide (Flows l' label) && decide ((o', k') = (owner, kind)) &&
                  decide (k' = kind)) = true at hf
                rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
                  decide_eq_true_eq, Prod.mk.injEq] at hf
                refine ⟨c, b', _, gen, owner, label, kind, purpose, d, ly, shp, rfl, Or.inl (by rw [hx u (Nat.le_refl _), hu']),
                  a, c', s', g', o', l', k', p', d', y', shp', hau, Or.inr ⟨content', by rw [hx a (by omega), ha]⟩, hf.1.1, hf.1.2.1, hf.2,
                  fun a' c'' s'' g'' o'' l'' k'' p'' d'' y'' q'' h1 h2 => ⟨fun hev => ?_, fun content hev => ?_⟩⟩
                · rw [hx a' (by omega)] at hev
                  have hfa := hno a' h1 h2
                  rw [hev, show allocAt b' (some (Ev.alloc c'' b' s'' g'' o'' l'' k'' p'' d'' y'' q'')) = true from
                    decide_eq_true rfl] at hfa
                  cases hfa
                · rw [hx a' (by omega)] at hev
                  have hfa := hno a' h1 h2
                  rw [hev, show allocAt b' (some (Ev.allocFresh c'' b' s'' g'' o'' l'' k'' p'' d'' y'' q'' content)) = true from
                    decide_eq_true rfl] at hfa
                  cases hfa
              | _ => rw [ha] at hpa; cases hpa
        | allocFresh c base size gen owner label kind purpose d ly shp content =>
          change (decide (base = b) && decide (some size = some n) &&
            keyFlowsInto (lastKeyAt evs b u) (some (label, owner, kind))) = true at h
          rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
          obtain ⟨⟨rfl, hsz⟩, hf⟩ := h
          cases hsz
          cases hl : lastWhere u (fun a => allocAt base evs[a]?) with
          | none =>
            have hn : lastKeyAt evs base u = none := by
              show (lastWhere u fun a => allocAt base evs[a]?).bind (fun a => allocKey evs[a]?) = none
              rw [hl]
              rfl
            rw [hn] at hf
            cases hf
          | some a =>
            obtain ⟨hau, hpa, hno⟩ := lastWhere_some hl
            cases ha : evs[a]? with
            | none => rw [ha] at hpa; cases hpa
            | some ea =>
              cases ea with
              | alloc c' b' s' g' o' l' k' p' d' y' shp' =>
                have hb' : b' = base := by
                  rw [ha] at hpa
                  exact decide_eq_true_iff.mp hpa
                subst hb'
                have hlab : lastKeyAt evs b' u = some (l', o', k') := by
                  show (lastWhere u fun a => allocAt b' evs[a]?).bind (fun a => allocKey evs[a]?) = _
                  rw [hl]
                  show allocKey evs[a]? = _
                  rw [ha]
                  rfl
                rw [hlab] at hf
                change (decide (Flows l' label) && decide ((o', k') = (owner, kind)) &&
                  decide (k' = kind)) = true at hf
                rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
                  decide_eq_true_eq, Prod.mk.injEq] at hf
                refine ⟨c, b', _, gen, owner, label, kind, purpose, d, ly, shp, rfl, Or.inr ⟨content, by rw [hx u (Nat.le_refl _), hu']⟩,
                  a, c', s', g', o', l', k', p', d', y', shp', hau, Or.inl (by rw [hx a (by omega), ha]), hf.1.1, hf.1.2.1, hf.2,
                  fun a' c'' s'' g'' o'' l'' k'' p'' d'' y'' q'' h1 h2 => ⟨fun hev => ?_, fun content hev => ?_⟩⟩
                · rw [hx a' (by omega)] at hev
                  have hfa := hno a' h1 h2
                  rw [hev, show allocAt b' (some (Ev.alloc c'' b' s'' g'' o'' l'' k'' p'' d'' y'' q'')) = true from
                    decide_eq_true rfl] at hfa
                  cases hfa
                · rw [hx a' (by omega)] at hev
                  have hfa := hno a' h1 h2
                  rw [hev, show allocAt b' (some (Ev.allocFresh c'' b' s'' g'' o'' l'' k'' p'' d'' y'' q'' content)) = true from
                    decide_eq_true rfl] at hfa
                  cases hfa
              | allocFresh c' b' s' g' o' l' k' p' d' y' shp' content' =>
                have hb' : b' = base := by
                  rw [ha] at hpa
                  exact decide_eq_true_iff.mp hpa
                subst hb'
                have hlab : lastKeyAt evs b' u = some (l', o', k') := by
                  show (lastWhere u fun a => allocAt b' evs[a]?).bind (fun a => allocKey evs[a]?) = _
                  rw [hl]
                  show allocKey evs[a]? = _
                  rw [ha]
                  rfl
                rw [hlab] at hf
                change (decide (Flows l' label) && decide ((o', k') = (owner, kind)) &&
                  decide (k' = kind)) = true at hf
                rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
                  decide_eq_true_eq, Prod.mk.injEq] at hf
                refine ⟨c, b', _, gen, owner, label, kind, purpose, d, ly, shp, rfl, Or.inr ⟨content, by rw [hx u (Nat.le_refl _), hu']⟩,
                  a, c', s', g', o', l', k', p', d', y', shp', hau, Or.inr ⟨content', by rw [hx a (by omega), ha]⟩, hf.1.1, hf.1.2.1, hf.2,
                  fun a' c'' s'' g'' o'' l'' k'' p'' d'' y'' q'' h1 h2 => ⟨fun hev => ?_, fun content hev => ?_⟩⟩
                · rw [hx a' (by omega)] at hev
                  have hfa := hno a' h1 h2
                  rw [hev, show allocAt b' (some (Ev.alloc c'' b' s'' g'' o'' l'' k'' p'' d'' y'' q'')) = true from
                    decide_eq_true rfl] at hfa
                  cases hfa
                · rw [hx a' (by omega)] at hev
                  have hfa := hno a' h1 h2
                  rw [hev, show allocAt b' (some (Ev.allocFresh c'' b' s'' g'' o'' l'' k'' p'' d'' y'' q'' content)) = true from
                    decide_eq_true rfl] at hfa
                  cases hfa
              | _ => rw [ha] at hpa; cases hpa
        | _ => cases h

end Gabbro.Core.AB
