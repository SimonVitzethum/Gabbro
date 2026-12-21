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

theorem zeroes_of_in (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?) {u : Nat} {l : Loc} (hu : u < evs.length)
    (hform : ∀ c base size gen o lb k p du ly shp content, evs[u]? ≠ some (.allocFresh c base size gen o lb k p du ly shp content))
    (hform2 : ∀ d, evs[u]? ≠ some (.resetDev d))
    (h : zeroesIn evs l u = true) (hk : keepsIn dR evs u = false) :
    (Execution.ofList R dom dR).Zeroes u l := by
  have hx : (Execution.ofList R dom dR).event u = evs[u]? := hpre u hu
  have hnk : ¬ (Execution.ofList R dom dR).KeepsAt u := fun h' => by rw [(keepsAt_iff hpre hu).mp h'] at hk; cases hk
  cases he : evs[u]? with
  | none =>
    unfold zeroesIn at h
    rw [he] at h
    cases h
  | some e =>
    unfold zeroesIn at h
    rw [he] at h hx
    cases e with
    | allocFresh c base size gen o lb k p du ly shp content =>
      exact absurd he (hform c base size gen o lb k p du ly shp content)
    | alloc c base size gen o lb k p du ly shp =>
      change (decide (base ≤ l) && decide (l < base + size)) = true at h
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
      exact Or.inl ⟨c, base, size, gen, o, lb, k, p, du, ly, shp, hx, h.1, h.2, hnk⟩
    | erase c hh => exact Or.inr ⟨c, hh, hx, covers_of_in hpre h⟩
    | resetDev d => exact absurd he (hform2 d)
    | _ => cases h

theorem persists_of_in (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?) {u : Nat} {l : Loc} (hu : u < evs.length)
    (h : persistsIn evs l evs[u]? = true) : (Execution.ofList R dom dR).Persists u l := by
  have hx : (Execution.ofList R dom dR).event u = evs[u]? := hpre u hu
  cases he : evs[u]? with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h hx
    cases e with
    | persist c hh => exact Or.inl ⟨c, hh, hx, covers_of_in hpre h⟩
    | writeBack l' =>
      have hl : l' = l := decide_eq_true_iff.mp h
      subst hl
      exact Or.inr hx
    | _ => cases h

theorem covers_to_in (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?) (hfresh : FreshGen (Execution.ofList R dom dR))
    {h : Handle} {l : Loc} (hs : (cellSizeIn evs h).isSome = true) (hc : (Execution.ofList R dom dR).Covers h l) :
    coversIn evs h l = true := by
  cases hsz : cellSizeIn evs h with
  | none => rw [hsz] at hs; cases hs
  | some sz =>
    obtain ⟨n, c, o, lb, k, p, du, shp, ly, hn⟩ := cellSizeIn_alloc evs hsz
    obtain ⟨m, size, owner, label, kind, purpose, hcr, h1, h2⟩ := hc
    have hsize : size = sz ∨ size = sz := Or.inl (by
      rcases hn with hn | ⟨cv, hn⟩ <;> rcases hcr with ⟨c', dur, ly', q', hm⟩ | ⟨c', dur, ly', q', cv2, hm⟩
      · have hn' : (Execution.ofList R dom dR).event n = some (.alloc c h.base sz h.gen o lb k p du ly shp) := by
          show R[n]? = _
          rw [hpre n (List.getElem?_eq_some_iff.mp hn).1, hn]
        by_cases hmn : m = n
        · subst hmn
          rw [hm] at hn'
          cases hn'
          rfl
        · exact (hfresh m n c' c h.base size sz h.gen owner o label lb kind k purpose p dur du ly' ly q' shp (fun _ => 0) (fun _ => 0) hmn (Or.inl hm) (Or.inl hn')).elim
      · have hn' : (Execution.ofList R dom dR).event n = some (.alloc c h.base sz h.gen o lb k p du ly shp) := by
          show R[n]? = _
          rw [hpre n (List.getElem?_eq_some_iff.mp hn).1, hn]
        by_cases hmn : m = n
        · subst hmn
          rw [hm] at hn'
          cases hn'
        · exact (hfresh m n c' c h.base size sz h.gen owner o label lb kind k purpose p dur du ly' ly q' shp
            cv2 (fun _ => 0) hmn (Or.inr hm) (Or.inl hn')).elim
      · have hn' : (Execution.ofList R dom dR).event n = some (.allocFresh c h.base sz h.gen o lb k p du ly shp cv) := by
          show R[n]? = _
          rw [hpre n (List.getElem?_eq_some_iff.mp hn).1, hn]
        by_cases hmn : m = n
        · subst hmn
          rw [hm] at hn'
          cases hn'
        · exact (hfresh m n c' c h.base size sz h.gen owner o label lb kind k purpose p dur du ly' ly q' shp
            (fun _ => 0) cv hmn (Or.inl hm) (Or.inr hn')).elim
      · have hn' : (Execution.ofList R dom dR).event n = some (.allocFresh c h.base sz h.gen o lb k p du ly shp cv) := by
          show R[n]? = _
          rw [hpre n (List.getElem?_eq_some_iff.mp hn).1, hn]
        by_cases hmn : m = n
        · subst hmn
          rw [hm] at hn'
          exact (Ev.allocFresh.inj (Option.some.inj hn')).2.2.1
        · exact (hfresh m n c' c h.base size sz h.gen owner o label lb kind k purpose p dur du ly' ly q' shp
            cv2 cv hmn (Or.inr hm) (Or.inr hn')).elim)
    have hsize : size = sz := hsize.elim id id
    unfold coversIn
    rw [hsz, ← hsize]
    show (decide (h.base ≤ l) && decide (l < h.base + size)) = true
    rw [decide_eq_true h1, decide_eq_true h2]
    rfl

theorem zeroes_to_in (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?) (hfresh : FreshGen (Execution.ofList R dom dR))
    (hcov : CovInv evs) {u : Nat} {l : Loc} (hu : u < evs.length) (h : (Execution.ofList R dom dR).Zeroes u l) :
    zeroesIn evs l u = true := by
  have hx : (Execution.ofList R dom dR).event u = evs[u]? := hpre u hu
  rcases h with ⟨c, base, size, gen, o, lb, k, p, du, ly, shp, he, h1, h2, _⟩ | ⟨c, hh, he, hc⟩
  · rw [hx] at he
    unfold zeroesIn
    rw [he]
    show (decide (base ≤ l) && decide (l < base + size)) = true
    rw [decide_eq_true h1, decide_eq_true h2]
    rfl
  · rw [hx] at he
    unfold zeroesIn
    rw [he]
    exact covers_to_in hpre hfresh (hcov u c hh (Or.inl he)) hc

/-- A zeroing of B is no creation of the durable cell again in the reading. -/
theorem zeroes_not_keeps (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?) {u : Nat} {l : Loc} (hu : u < evs.length)
    (h : (Execution.ofList R dom dR).Zeroes u l) : keepsIn dR evs u = false := by
  cases hk : keepsIn dR evs u with
  | false => rfl
  | true =>
    exfalso
    have hka := (keepsAt_iff (dom := dom) hpre hu).mpr hk
    rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hn⟩ | ⟨c, hh, he, _⟩
    · exact hn hka
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, he', _⟩ := hka
      rw [he] at he'
      rcases he' with he' | ⟨cv, he'⟩ <;> cases he'

theorem persists_to_in (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?) (hfresh : FreshGen (Execution.ofList R dom dR))
    (hcov : CovInv evs) {u : Nat} {l : Loc} (hu : u < evs.length) (h : (Execution.ofList R dom dR).Persists u l) :
    persistsIn evs l evs[u]? = true := by
  have hx : (Execution.ofList R dom dR).event u = evs[u]? := hpre u hu
  rcases h with ⟨c, hh, he, hc⟩ | he
  · rw [hx] at he
    rw [he]
    exact covers_to_in hpre hfresh (hcov u c hh (Or.inr he)) hc
  · rw [hx] at he
    rw [he]
    exact decide_eq_true rfl

theorem faults_of_in (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?) {u : Nat} {l : Loc} (hu : u < evs.length)
    (h : faultsIn evs l u = true) : ∃ v, (Execution.ofList R dom dR).Faults u l v := by
  have hx : (Execution.ofList R dom dR).event u = evs[u]? := hpre u hu
  cases he : evs[u]? with
  | none => simp only [faultsIn, he, Bool.false_eq_true] at h
  | some e =>
    simp only [faultsIn, he] at h
    rw [he] at hx
    cases e with
    | fault l' v =>
      change decide (l' = l) = true at h
      rw [decide_eq_true_eq] at h
      subst h
      exact ⟨v, hx⟩
    | _ => cases h
theorem faults_to_in (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?) {u : Nat} {l v : Loc} (hu : u < evs.length)
    (h : (Execution.ofList R dom dR).Faults u l v) : faultsIn evs l u = true := by
  have hx : (Execution.ofList R dom dR).event u = evs[u]? := hpre u hu
  have hf : evs[u]? = some (.fault l v) := by rw [← hx]; exact h
  simp only [faultsIn, hf]
  rfl
/-- An event that creates no cell creates no durable cell again. -/
theorem keepsIn_none_of {evs : List Ev} {u : Nat} (h : allocExtent evs[u]? = none) : keepsIn dR evs u = false := by
  rcases dR with _ | ⟨b, n⟩
  · rfl
  · show (allocAt b evs[u]? && decide (allocExtent evs[u]? = some n) &&
        keyFlowsInto (lastKeyAt evs b u) (allocKey evs[u]?)) = false
    rw [h, decide_eq_false (fun (h : (none : Option Nat) = some n) => Option.some_ne_none n h.symm), Bool.and_false,
      Bool.false_and]
theorem updates_to_upd (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?) (hfresh : FreshGen (Execution.ofList R dom dR))
    (hcov : CovInv evs) {u : Nat} {l : Loc} (hu : u < evs.length)
    (h : (Execution.ofList R dom dR).Updates u l) :
    effIn dR evs l u = true := by
  unfold effIn
  have hx : (Execution.ofList R dom dR).event u = evs[u]? := hpre u hu
  rcases h with hup | hz | hfreshAt | hreset | hfault
  · rcases hup with ⟨hh, e, a, d, he, hw, hl⟩ | ⟨l', w, hh, e, he, hl', hw2ev, hw, hl, hlt, hmax2, hnod2, hnoc2⟩ | ⟨l', v, he, hl'⟩
    · rw [hx] at he
      rw [Bool.and_eq_true]
      refine ⟨?_, by rw [Bool.not_eq_true']; exact keepsIn_none_of (by rw [he]; rfl)⟩
      rw [Bool.or_eq_true]
      left
      simp only [updatesIn, he]
      show (e.kind.writes && decide (e.loc = l)) = true
      simp only [hw, decide_eq_true hl, Bool.and_true]
    · rw [Bool.and_eq_true]
      refine ⟨?_, by rw [Bool.not_eq_true']; exact keepsIn_none_of (by rw [← hx, he]; rfl)⟩
      rw [Bool.or_eq_true]
      right
      have hevE : evs[u]? = some (.drainDev l') := by rw [← hx]; exact he
      unfold drainedAt
      rw [hevE]
      show (decide (l' = l) && (List.range u).any (fun w => match evs[w]? with
        | some (.devWrite _ e) => e.kind.writes && decide (e.loc = l) &&
            ((List.range u).all fun w' => match evs[w']? with
              | some (.devWrite _ e') => !(decide (w < w') && e'.kind.writes && decide (e'.loc = l))
              | _ => true) &&
            ((List.range u).all fun k => !(decide (w < k) && consumesAt evs l k))
        | _ => false)) = true
      rw [hl', decide_eq_true rfl, Bool.true_and]
      apply List.any_eq_true.mpr
      refine ⟨w, List.mem_range.mpr hlt, ?_⟩
      have hw3 : evs[w]? = (Execution.ofList R dom dR).event w := (hpre w (hlt.trans hu)).symm
      rw [hw3, hw2ev]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨hw, hl⟩, ?_⟩, ?_⟩
      · apply List.all_eq_true.mpr
        intro w' hw'mem
        have hw2'u : w' < u := List.mem_range.mp hw'mem
        cases hew' : evs[w']? with
        | none => simp only [hew']
        | some e2 =>
          cases e2 with
          | devWrite h' e' =>
            by_cases hwlt : w < w'
            · by_cases hwk' : e'.kind.writes = true
              · by_cases hloc' : e'.loc = l
                · exfalso
                  exact hmax2 w' h' e' hwlt hw2'u ((hpre w' (hw2'u.trans hu)).trans hew') hwk' hloc'
                · simp only [decide_eq_false hloc', Bool.and_false, Bool.not_false]
              · have hwf : e'.kind.writes = false := by
                  cases hwv : e'.kind.writes with
                  | false => rfl
                  | true => exact absurd hwv hwk'
                simp only [hwf, Bool.and_false, Bool.false_and, Bool.not_false]
            · simp only [decide_eq_false hwlt, Bool.false_and, Bool.not_false]
          | _ => rfl
      · apply List.all_eq_true.mpr
        intro k hkmem
        have hku : k < u := List.mem_range.mp hkmem
        cases hek : evs[k]? with
        | none => simp only [consumesAt, hek, Bool.and_false, Bool.not_false]
        | some e2 =>
          cases e2 with
          | drainDev l'' =>
            by_cases hwlt : w < k
            · by_cases hlk : l'' = l
              · exfalso
                exact hnod2 k hwlt hku (by rw [← hlk]; exact (hpre k (hku.trans hu)).trans hek)
              · simp only [consumesAt, hek, decide_eq_false hlk, Bool.and_false, Bool.not_false]
            · simp only [decide_eq_false hwlt, Bool.false_and, Bool.not_false]
          | crash =>
            by_cases hwlt : w < k
            · exfalso
              exact hnoc2.1 k hwlt hku ((hpre k (hku.trans hu)).trans hek)
            · simp only [decide_eq_false hwlt, Bool.false_and, Bool.not_false]
          | resetDev d'' =>
            by_cases hwlt : w < k
            · exfalso
              exact hnoc2.2 k hwlt hku d'' ((hpre k (hku.trans hu)).trans hek)
            · simp only [decide_eq_false hwlt, Bool.false_and, Bool.not_false]
          | _ => simp only [consumesAt, hek, Bool.and_false, Bool.not_false]
    · rw [Bool.and_eq_true]
      refine ⟨?_, by rw [Bool.not_eq_true']; exact keepsIn_none_of (by rw [← hx, he]; rfl)⟩
      rw [Bool.or_eq_true]
      left
      have hevE : evs[u]? = some (.undWrite l' v) := by rw [← hx]; exact he
      simp only [updatesIn, hevE, hl', decide_eq_true trivial]
  · have hz' := zeroes_to_in hpre hfresh hcov hu hz
    rw [Bool.and_eq_true]
    refine ⟨?_, by rw [Bool.not_eq_true']; exact zeroes_not_keeps hpre hu hz⟩
    rw [Bool.or_eq_true]
    left
    cases he : evs[u]? with
    | none => simp only [zeroesIn, he, Bool.false_eq_true] at hz'
    | some e =>
      cases e with
      | access => simp only [zeroesIn, he, Bool.false_eq_true] at hz'
      | devWrite _ _ => simp only [zeroesIn, he, Bool.false_eq_true] at hz'
      | drainDev _ => simp only [zeroesIn, he, Bool.false_eq_true] at hz'
      | flushDev _ _ _ => simp only [zeroesIn, he, Bool.false_eq_true] at hz'
      | undWrite _ _ => simp only [zeroesIn, he, Bool.false_eq_true] at hz'
      | _ => simp only [updatesIn, he, setsIn, hz', Bool.or_true, Bool.true_or]
  · obtain ⟨c, base, size, gen, o, lb, k, p, du, ly, shp, cv, hev, h1, h2, hnk⟩ := hfreshAt
    rw [hx] at hev
    rw [Bool.and_eq_true]
    refine ⟨?_, by
      rw [Bool.not_eq_true']
      cases hc : keepsIn dR evs u with
      | false => rfl
      | true => exact absurd ((keepsAt_iff hpre hu).mpr hc) hnk⟩
    simp only [updatesIn, hev, setsIn, zeroesIn, decide_eq_true h1, decide_eq_true h2, Bool.true_and,
      Bool.true_or]
  · obtain ⟨d, a, c, base, size, gen, o, lb, k, p, hevU, hcd, h1, h2, hcr, hau, hno⟩ := hreset
    rw [Bool.and_eq_true]
    refine ⟨?_, by rw [Bool.not_eq_true']; exact keepsIn_none_of (by rw [← hx]; exact congrArg allocExtent hevU)⟩
    have hevE : evs[u]? = some (.resetDev d) := by rw [← hx]; exact hevU
    rw [Bool.or_eq_true]
    left
    simp only [updatesIn, hevE, setsIn, zeroesIn, faultsIn, undWritesIn, Bool.false_or, Bool.or_false]
    unfold resetZeroes
    apply List.any_eq_true.mpr
    refine ⟨base, List.mem_range.mpr (by omega), ?_⟩
    have hlast : lastCreationAt evs base u = some (d, size) := by
      apply lastCreationAt_stable hau
      · rcases hcr with ⟨du, ly, shp, hea⟩ | ⟨du, ly, shp, cv, hea⟩ <;>
          simp only [lastCreationAt, (hpre a (by omega)).symm.trans hea, hcd, ↓reduceIte]
      · intro i h1 h2 c' sz' g' o' l' k' p' d' y' q'
        refine ⟨fun hev => ?_, fun content hev => ?_⟩
        · exact (hno i c' sz' g' o' l' k' p' d' y' q' h1 h2).1 ((hpre i (by omega)).trans hev)
        · exact (hno i c' sz' g' o' l' k' p' d' y' q' h1 h2).2 content ((hpre i (by omega)).trans hev)
    rw [hlast]
    simp only [Bool.and_eq_true]
    exact ⟨decide_eq_true trivial, decide_eq_true h2⟩
  · cases hfault with
    | intro v hf =>
      have hf' : evs[u]? = some (.fault l v) := by rw [← hx]; exact hf
      rw [Bool.and_eq_true]
      refine ⟨?_, by rw [Bool.not_eq_true']; exact keepsIn_none_of (by rw [hf']; rfl)⟩
      simp only [updatesIn, hf', setsIn, zeroesIn, faultsIn, undWritesIn, Bool.false_or]
      rfl
/-- An update of B is one the reading counts. -/
theorem updates_to_in (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?) (hfresh : FreshGen (Execution.ofList R dom dR))
    (hcov : CovInv evs) {u : Nat} {l : Loc} (hu : u < evs.length)
    (h : (Execution.ofList R dom dR).Updates u l) : effIn dR evs l u = true :=
  updates_to_upd hpre hfresh hcov hu h
/-- An update the reading counts is one of B. -/
theorem updates_of_in (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?) {u : Nat} {l : Loc} (hu : u < evs.length)
    (h : effIn dR evs l u = true) : (Execution.ofList R dom dR).Updates u l := by
  have hx : (Execution.ofList R dom dR).event u = evs[u]? := hpre u hu
  unfold effIn at h
  rw [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h.1 with hup | hdrain
  · cases he : evs[u]? with
    | none => simp only [updatesIn, he, setsIn, zeroesIn, faultsIn, undWritesIn, Bool.false_or, Bool.false_eq_true] at hup
    | some e =>
      simp only [updatesIn, he] at hup
      rw [he] at hx
      cases e with
      | access hh ev a d =>
        change (ev.kind.writes && decide (ev.loc = l)) = true at hup
        rw [Bool.and_eq_true, decide_eq_true_eq] at hup
        exact Or.inl (Or.inl ⟨hh, ev, a, d, hx, hup.1, hup.2⟩)
      | fault l' v =>
        simp only [updatesIn, he, setsIn, zeroesIn, faultsIn, undWritesIn, Bool.false_or, Bool.or_false, decide_eq_true_eq] at hup
        subst hup
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hx⟩)))
      | allocFresh c base size gen o lb k p du ly shp cv =>
        have hup2 := hup
        simp only [updatesIn, he, setsIn, zeroesIn, faultsIn, undWritesIn, Bool.or_false] at hup2
        rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hup2
        exact Or.inr (Or.inr (Or.inl ⟨c, base, size, gen, o, lb, k, p, du, ly, shp, cv, hx, hup2.1, hup2.2,
          fun hk' => by
            have htrue := (keepsAt_iff hpre hu).mp hk'
            rw [htrue] at h
            cases h.2⟩))
      | resetDev d =>
        have hup2 := hup
        simp only [updatesIn, he, setsIn, zeroesIn, faultsIn, undWritesIn, Bool.or_false] at hup2
        obtain ⟨b, hbmem, hb⟩ := List.any_eq_true.mp hup2
        have hb1 : b ≤ l := by
          have := List.mem_range.mp hbmem
          omega
        cases hlast : lastCreationAt evs b u with
        | none =>
          rw [hlast] at hb
          simp only [Bool.false_eq_true] at hb
        | some p =>
          obtain ⟨c', sz'⟩ := p
          have hb' : decide (c' = d) && decide (l < b + sz') = true := by
            rw [hlast] at hb
            exact hb
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hb'
          obtain ⟨a, hau, hcrea, hcreation, hno⟩ := lastCreationAt_spec hlast
          have hevE : evs[u]? = some (.resetDev d) := he
          rcases hcreation with ⟨g', o', l', k', p', d', y', q', hea⟩ | ⟨g', o', l', k', p', d', y', q', cv', hea⟩
          · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨d, a, c', b, sz', g', o', l', k', p',
              hx, hb'.1, hb1, hb'.2,
              Or.inl ⟨d', y', q', (hpre a (by omega)).trans hea⟩, hau,
              fun a' c'' s'' g'' o'' l'' k'' p'' d'' y'' q'' h1 h2 =>
                ⟨fun hev => (hno a' h1 h2 c'' s'' g'' o'' l'' k'' p'' d'' y'' q'').1 ((hpre a' (by omega)).symm.trans hev),
                 fun content hev => (hno a' h1 h2 c'' s'' g'' o'' l'' k'' p'' d'' y'' q'').2 content ((hpre a' (by omega)).symm.trans hev)⟩⟩
          · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨d, a, c', b, sz', g', o', l', k', p',
              hx, hb'.1, hb1, hb'.2,
              Or.inr ⟨d', y', q', cv', (hpre a (by omega)).trans hea⟩, hau,
              fun a' c'' s'' g'' o'' l'' k'' p'' d'' y'' q'' h1 h2 =>
                ⟨fun hev => (hno a' h1 h2 c'' s'' g'' o'' l'' k'' p'' d'' y'' q'').1 ((hpre a' (by omega)).symm.trans hev),
                 fun content hev => (hno a' h1 h2 c'' s'' g'' o'' l'' k'' p'' d'' y'' q'').2 content ((hpre a' (by omega)).symm.trans hev)⟩⟩
      | alloc c base size gen o lb k p du ly shp =>
        simp only [updatesIn, he, setsIn, faultsIn, undWritesIn, Bool.or_false] at hup
        exact Or.inr (Or.inl (zeroes_of_in hpre hu (fun c' base' size' gen' o' lb' k' p' du' ly' shp' content' hcon => by rw [he] at hcon; cases hcon) (fun d' hcon => by rw [he] at hcon; cases hcon) (by exact hup) h.2))
      | erase c hh =>
        simp only [updatesIn, he, setsIn, faultsIn, undWritesIn, Bool.or_false] at hup
        exact Or.inr (Or.inl (zeroes_of_in hpre hu (fun c' base' size' gen' o' lb' k' p' du' ly' shp' content' hcon => by rw [he] at hcon; cases hcon) (fun d' hcon => by rw [he] at hcon; cases hcon) (by exact hup) h.2))
      | undWrite l' v =>
        simp only [updatesIn, he] at hup
        rw [decide_eq_true_eq] at hup
        exact Or.inl (Or.inr (Or.inr ⟨l', v, hx, hup⟩))
      | _ =>
        simp only [updatesIn, he, setsIn, zeroesIn, faultsIn, undWritesIn, Bool.or_false, Bool.false_or, Bool.false_eq_true] at hup
  · cases he : evs[u]? with
    | none =>
      unfold drainedAt at hdrain
      rw [he] at hdrain
      cases hdrain
    | some e =>
      cases e with
      | drainDev l' =>
        unfold drainedAt at hdrain
        rw [he] at hdrain
        change (decide (l' = l) && (List.range u).any (fun w => match evs[w]? with
          | some (.devWrite _ e) => e.kind.writes && decide (e.loc = l) &&
              ((List.range u).all fun w' => match evs[w']? with
                | some (.devWrite _ e') => !(decide (w < w') && e'.kind.writes && decide (e'.loc = l))
                | _ => true) &&
              ((List.range u).all fun k => !(decide (w < k) && consumesAt evs l k))
          | _ => false)) = true at hdrain
        rw [Bool.and_eq_true, decide_eq_true_eq] at hdrain
        obtain ⟨w, hwmem, hpred⟩ := List.any_eq_true.mp hdrain.2
        have hlt : w < u := List.mem_range.mp hwmem
        cases hw2 : evs[w]? with
        | none => rw [hw2] at hpred; cases hpred
        | some e2 =>
          rw [hw2] at hpred
          cases e2 with
          | devWrite hh ee =>
            change (ee.kind.writes && decide (ee.loc = l) &&
              ((List.range u).all fun w' => match evs[w']? with
                | some (.devWrite _ e') => !(decide (w < w') && e'.kind.writes && decide (e'.loc = l))
                | _ => true) &&
              ((List.range u).all fun k => !(decide (w < k) && consumesAt evs l k))) = true at hpred
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
            have hwk := hpred.1.1.1
            have hloc := hpred.1.1.2
            have hmax := hpred.1.2
            have hnoc := hpred.2
            refine Or.inl (Or.inr (Or.inl ⟨l', w, hh, ee, by rw [hx, he], hdrain.1,
              (hpre w (hlt.trans hu)).trans hw2, hwk, hloc, hlt, ?_, ?_, ?_, ?_⟩))
            · intro w' h' e' hw1 hw2' hev hwk' hl'
              have hall := List.all_eq_true.mp hmax w' (List.mem_range.mpr hw2')
              have hevE : evs[w']? = some (.devWrite h' e') := (hpre w' (hw2'.trans hu)).symm.trans hev
              rw [hevE] at hall
              change (!(decide (w < w') && e'.kind.writes && decide (e'.loc = l))) = true at hall
              have ht : (decide (w < w') && e'.kind.writes && decide (e'.loc = l)) = true := by
                simp only [decide_eq_true hw1, hwk', decide_eq_true hl', Bool.and_true]
              rw [ht] at hall
              cases hall
            · intro k hk1 hk2 hkEv
              have hall := List.all_eq_true.mp hnoc k (List.mem_range.mpr hk2)
              have hevE : evs[k]? = some (.drainDev l) := (hpre k (hk2.trans hu)).symm.trans hkEv
              have hcons : consumesAt evs l k = true := by
                unfold consumesAt
                rw [hevE]
                exact decide_eq_true rfl
              rw [hcons, decide_eq_true hk1, Bool.and_true] at hall
              cases hall
            · intro k hk1 hk2 hkEv
              have hall := List.all_eq_true.mp hnoc k (List.mem_range.mpr hk2)
              have hevE : evs[k]? = some .crash := (hpre k (hk2.trans hu)).symm.trans hkEv
              have hcons : consumesAt evs l k = true := by
                unfold consumesAt
                rw [hevE]
              rw [hcons, decide_eq_true hk1, Bool.and_true] at hall
              cases hall
            · intro k hk1 hk2 d hkEv
              have hall := List.all_eq_true.mp hnoc k (List.mem_range.mpr hk2)
              have hevE : evs[k]? = some (.resetDev d) := (hpre k (hk2.trans hu)).symm.trans hkEv
              have hcons : consumesAt evs l k = true := by
                unfold consumesAt
                rw [hevE]
              rw [hcons, decide_eq_true hk1, Bool.and_true] at hall
              cases hall
          | _ => cases hpred
      | _ =>
        unfold drainedAt at hdrain
        rw [he] at hdrain
        cases hdrain
/-- An event of context `c` happens before a later event `c` follows: one of its own or a crash. -/
theorem hb_to_mine {c : Ctx} {j n : Nat} {e e' : Ev} (hjn : j < n) (hj : R[j]? = some e)
    (hc : e.ctx = c ∧ e.ofHw = false) (hn : R[n]? = some e') (hm : Mine c e') : Hb (Execution.ofList R dom dR) j n := by
  rcases mine_iff.mp hm with h | h
  · exact Hb.po ⟨hjn, _, _, hj, hn, hc.1.trans h.1.symm, hc.2, h.2⟩
  · rcases h with rfl | rfl
    · exact hb_to_crash hjn (by rw [hj]; rfl) hn
    · exact hb_to_crashWarm hjn (by rw [hj]; rfl) hn
/-- An event that is neither of context `c` nor a crash is not one `c` follows. -/
theorem not_mine {c : Ctx} {e : Ev} (hc : e.ctx ≠ c) (hcr : isCrashEv e = false) : ¬ Mine c e := by
  rintro (⟨h, _⟩ | h)
  · exact hc h
  · rw [hcr] at h
    cases h
/-- An event of the hardware other than a crash is one no context follows. -/
theorem not_mine_hw {c : Ctx} {e : Ev} (hh : e.ofHw = true) (hcr : isCrashEv e = false) : ¬ Mine c e := by
  rintro (⟨_, h⟩ | h)
  · rw [hh] at h
    cases h
  · rw [hcr] at h
    cases h

end Gabbro.Core.AB
