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

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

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
    (hc : coversIn evs h l = true) : (Execution.ofList R dom dR (ua0 := ua)).Covers h l := by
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

/-- What `allocAt` accepts is a creation at the base. -/
theorem allocAt_cases {o : Option Ev} {b : Nat} (h : allocAt b o = true) :
    ∃ c s g ow l k p d y q, o = some (.alloc c b s g ow l k p d y q) ∨
      ∃ content, o = some (.allocFresh c b s g ow l k p d y q content) := by
  cases o with
  | none => cases h
  | some e =>
    cases e with
    | alloc c b' s g ow l k p d y q =>
      have hb : b' = b := by
        change decide (b' = b) = true at h
        rwa [decide_eq_true_eq] at h
      subst hb
      exact ⟨c, s, g, ow, l, k, p, d, y, q, Or.inl rfl⟩
    | allocFresh c b' s g ow l k p d y q content =>
      have hb : b' = b := by
        change decide (b' = b) = true at h
        rwa [decide_eq_true_eq] at h
      subst hb
      exact ⟨c, s, g, ow, l, k, p, d, y, q, Or.inr ⟨content, rfl⟩⟩
    | _ => cases h

/-- The reading's creation of the durable cell is B's. -/
theorem keepsAt_iff (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?) {u : Nat} (hu : u < evs.length) :
    (Execution.ofList R dom dR (ua0 := ua)).KeepsAt u ↔ keepsIn dR evs u = true := by
  have hx : ∀ i, i ≤ u → (Execution.ofList R dom dR (ua0 := ua)).event i = evs[i]? := fun i hi => hpre i (by omega)
  -- whether the last creation at `b` passes its contents to a cell with the key, on both sides
  have hkey : ∀ b label owner kind, keyFlowsInto (lastKeyAt evs b u) (some (label, owner, kind)) = true ↔
      ∀ a c' s' g' o' l' k' p' d' y' q', a < u →
        ((Execution.ofList R dom dR (ua0 := ua)).event a = some (.alloc c' b s' g' o' l' k' p' d' y' q') ∨
          ∃ content, (Execution.ofList R dom dR (ua0 := ua)).event a = some (.allocFresh c' b s' g' o' l' k' p' d' y' q' content)) →
        (∀ a' c'' s'' g'' o'' l'' k'' p'' d'' y'' q'', a < a' → a' < u →
          (Execution.ofList R dom dR (ua0 := ua)).event a' ≠ some (.alloc c'' b s'' g'' o'' l'' k'' p'' d'' y'' q'') ∧
          ∀ content, (Execution.ofList R dom dR (ua0 := ua)).event a' ≠
            some (.allocFresh c'' b s'' g'' o'' l'' k'' p'' d'' y'' q'' content)) →
        Flows l' label ∧ o' = owner ∧ k' = kind := by
    intro b label owner kind
    have hlk : lastKeyAt evs b u = (lastWhere u fun a => allocAt b evs[a]?).bind fun a => allocKey evs[a]? := rfl
    cases hl : lastWhere u (fun a => allocAt b evs[a]?) with
    | none =>
      rw [hlk, hl]
      refine ⟨fun _ a c' s' g' o' l' k' p' d' y' q' hau ha _ => ?_, fun _ => rfl⟩
      have h0 := lastWhere_none hl a hau
      rw [hx a (by omega)] at ha
      rcases ha with ha | ⟨cv, ha⟩ <;>
      · rw [ha] at h0
        exact absurd (h0.symm.trans (decide_eq_true rfl)) Bool.noConfusion
    | some a =>
      obtain ⟨hau, hat, hno⟩ := lastWhere_some hl
      obtain ⟨c₁, s₁, g₁, o₁, l₁, k₁, p₁, d₁, y₁, q₁, ha₁⟩ := allocAt_cases hat
      have hk : allocKey evs[a]? = some (l₁, o₁, k₁) := by
        rcases ha₁ with ha₁ | ⟨cv, ha₁⟩ <;> rw [ha₁] <;> rfl
      have hiff : keyFlowsInto (lastKeyAt evs b u) (some (label, owner, kind)) = true ↔
          Flows l₁ label ∧ o₁ = owner ∧ k₁ = kind := by
        rw [hlk, hl, Option.bind_some, hk]
        simp only [keyFlowsInto, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq, and_assoc, and_self_left]
        exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩, fun h => ⟨h.1, h.2.1, h.2.2, h.2.2⟩⟩
      rw [hiff]
      constructor
      · intro h a' c' s' g' o' l' k' p' d' y' q' hau' ha' hno'
        have haa : a' = a := by
          rcases Nat.lt_trichotomy a' a with hlt | heq | hgt
          · exfalso
            rcases ha₁ with ha₁ | ⟨cv, ha₁⟩
            · exact (hno' a c₁ s₁ g₁ o₁ l₁ k₁ p₁ d₁ y₁ q₁ hlt hau).1 ((hx a (by omega)).trans ha₁)
            · exact (hno' a c₁ s₁ g₁ o₁ l₁ k₁ p₁ d₁ y₁ q₁ hlt hau).2 cv ((hx a (by omega)).trans ha₁)
          · exact heq
          · exfalso
            have h0 := hno a' hgt hau'
            rw [hx a' (by omega)] at ha'
            rcases ha' with ha' | ⟨cv, ha'⟩ <;>
            · rw [ha'] at h0
              exact absurd (h0.symm.trans (decide_eq_true rfl)) Bool.noConfusion
        subst haa
        rw [hx a' (by omega)] at ha'
        have hk' : allocKey evs[a']? = some (l', o', k') := by
          rcases ha' with ha' | ⟨cv, ha'⟩ <;> rw [ha'] <;> rfl
        have he := Option.some.inj (hk.symm.trans hk')
        cases he
        exact h
      · intro h
        refine h a c₁ s₁ g₁ o₁ l₁ k₁ p₁ d₁ y₁ q₁ hau ?_ fun v c'' s'' g'' o'' l'' k'' p'' d'' y'' q'' h1 h2 => ?_
        · rw [hx a (by omega)]
          exact ha₁
        · have h0 := hno v h1 h2
          rw [hx v (by omega)]
          refine ⟨fun hv => ?_, fun cv hv => ?_⟩ <;>
          · rw [hv] at h0
            exact absurd (h0.symm.trans (decide_eq_true rfl)) Bool.noConfusion
  constructor
  · rintro ⟨c, b, n, gen, owner, label, kind, purpose, d, ly, shp, hd, hu', hprev⟩
    have hd' : dR = some (b, n) := hd
    have h1 := (hkey b label owner kind).mpr hprev
    subst hd'
    rw [hx u (Nat.le_refl _)] at hu'
    show (allocAt b evs[u]? && decide (allocExtent evs[u]? = some n) &&
      keyFlowsInto (lastKeyAt evs b u) (allocKey evs[u]?)) = true
    rcases hu' with hu' | ⟨cv, hu'⟩ <;>
    · rw [hu']
      show (decide (b = b) && decide (some n = some n) &&
        keyFlowsInto (lastKeyAt evs b u) (some (label, owner, kind))) = true
      rw [h1, decide_eq_true rfl, decide_eq_true rfl]
      rfl
  · intro h
    rcases dR with _ | ⟨b, n⟩
    · cases h
    · change (allocAt b evs[u]? && decide (allocExtent evs[u]? = some n) &&
        keyFlowsInto (lastKeyAt evs b u) (allocKey evs[u]?)) = true at h
      rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hat, hsz⟩, hf⟩ := h
      obtain ⟨c, size, gen, owner, label, kind, purpose, d, ly, shp, hu'⟩ := allocAt_cases hat
      have hn : size = n := by
        rcases hu' with hu' | ⟨cv, hu'⟩ <;>
        · rw [hu'] at hsz
          exact Option.some.inj hsz
      have hk : allocKey evs[u]? = some (label, owner, kind) := by
        rcases hu' with hu' | ⟨cv, hu'⟩ <;> rw [hu'] <;> rfl
      subst hn
      rw [hk] at hf
      refine ⟨c, b, size, gen, owner, label, kind, purpose, d, ly, shp, rfl, ?_, (hkey b label owner kind).mp hf⟩
      rw [hx u (Nat.le_refl _)]
      exact hu'

end Gabbro.Core.AB
