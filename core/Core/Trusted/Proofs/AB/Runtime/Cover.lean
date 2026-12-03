module

public import Core.Trusted.Proofs.AB.Inv.VisRun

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

/-- Whether an event of B is a crash. -/
def isCrashEv : Ev → Bool
  | .crash => true
  | _ => false

theorem isCrashEv_iff {e : Ev} : isCrashEv e = true ↔ e = .crash := by
  constructor
  · intro h
    cases e with
    | crash => rfl
    | _ => cases h
  · intro h
    subst h
    rfl

/-- The event belongs to the events context `c` follows: one of its own, or a crash. -/
def Mine (c : Ctx) (e : Ev) : Prop := e.ctx = c ∨ isCrashEv e = true

theorem mine_iff {c : Ctx} {e : Ev} : Mine c e ↔ e.ctx = c ∨ e = .crash := by
  unfold Mine
  rw [isCrashEv_iff]

instance (c : Ctx) (e : Ev) : Decidable (Mine c e) := by
  unfold Mine
  exact inferInstance

/-- The size of a cell among the events comes from an allocation among them. -/
theorem cellSizeIn_alloc {h : Handle} {sz : Nat} :
    ∀ (evs : List Ev), cellSizeIn evs h = some sz →
      ∃ (n : Nat) (c : Ctx) (o lb : Nat) (k : CellKind) (p du : Nat),
        evs[n]? = some (Ev.alloc c h.base sz h.gen o lb k p du) := by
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
      | alloc c b' s g o lb k p du =>
        have hx' : (if b' = h.base ∧ g = h.gen then some s else none) = some sz := hx
        by_cases hbg : b' = h.base ∧ g = h.gen
        · rw [if_pos hbg] at hx'
          cases hx'
          obtain ⟨rfl, rfl⟩ := hbg
          exact ⟨0, c, o, lb, k, p, du, rfl⟩
        · rw [if_neg hbg] at hx'
          cases hx'
      | _ => cases hx
    | none =>
      rw [hx] at hs
      obtain ⟨n, c', o', lb', k', p', du', hn⟩ := ih hs
      exact ⟨n + 1, c', o', lb', k', p', du', hn⟩

variable {R evs : List Ev} {dom : Ctx → Nat}

theorem covers_of_in (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?) {h : Handle} {l : Loc}
    (hc : coversIn evs h l = true) : (Execution.ofList R dom).Covers h l := by
  unfold coversIn at hc
  cases hs : cellSizeIn evs h with
  | none => rw [hs] at hc; cases hc
  | some sz =>
    rw [hs] at hc
    change (decide (h.base ≤ l) && decide (l < h.base + sz)) = true at hc
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
    obtain ⟨n, c, o, lb, k, p, du, hn⟩ := cellSizeIn_alloc evs hs
    have hnl : n < evs.length := (List.getElem?_eq_some_iff.mp hn).1
    exact ⟨n, sz, o, lb, k, p, ⟨c, du, by show R[n]? = _; rw [hpre n hnl, hn]⟩, hc.1, hc.2⟩

theorem zeroes_of_in (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?) {u : Nat} {l : Loc} (hu : u < evs.length)
    (h : zeroesIn evs l evs[u]? = true) : (Execution.ofList R dom).Zeroes u l := by
  have hx : (Execution.ofList R dom).event u = evs[u]? := hpre u hu
  cases he : evs[u]? with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h hx
    cases e with
    | alloc c base size gen o lb k p du =>
      change (decide (base ≤ l) && decide (l < base + size)) = true at h
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
      exact Or.inl ⟨c, base, size, gen, o, lb, k, p, du, hx, h.1, h.2⟩
    | erase c hh => exact Or.inr ⟨c, hh, hx, covers_of_in hpre h⟩
    | _ => cases h

theorem persists_of_in (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?) {u : Nat} {l : Loc} (hu : u < evs.length)
    (h : persistsIn evs l evs[u]? = true) : (Execution.ofList R dom).Persists u l := by
  have hx : (Execution.ofList R dom).event u = evs[u]? := hpre u hu
  cases he : evs[u]? with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h hx
    cases e with
    | persist c hh => exact ⟨c, hh, hx, covers_of_in hpre h⟩
    | _ => cases h

/-- Two allocations of one base and generation in the reading are one event. -/
def FreshGen (x : Execution) : Prop :=
  ∀ a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂, a ≠ b →
    x.event a = some (.alloc c₁ base s₁ g o₁ l₁ k₁ p₁ d₁) → x.event b = some (.alloc c₂ base s₂ g o₂ l₂ k₂ p₂ d₂) → False

theorem covers_to_in (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?) (hfresh : FreshGen (Execution.ofList R dom))
    {h : Handle} {l : Loc} (hs : (cellSizeIn evs h).isSome = true) (hc : (Execution.ofList R dom).Covers h l) :
    coversIn evs h l = true := by
  cases hsz : cellSizeIn evs h with
  | none => rw [hsz] at hs; cases hs
  | some sz =>
    obtain ⟨n, c, o, lb, k, p, du, hn⟩ := cellSizeIn_alloc evs hsz
    have hnl : n < evs.length := (List.getElem?_eq_some_iff.mp hn).1
    obtain ⟨m, size, owner, label, kind, purpose, ⟨c', dur, hm⟩, h1, h2⟩ := hc
    have hn' : (Execution.ofList R dom).event n = some (.alloc c h.base sz h.gen o lb k p du) := by
      show R[n]? = _
      rw [hpre n hnl, hn]
    have hsize : size = sz := by
      by_cases hmn : m = n
      · subst hmn
        rw [hm] at hn'
        cases hn'
        rfl
      · exact (hfresh m n c' c h.base size sz h.gen owner o label lb kind k purpose p dur du hmn hm hn').elim
    unfold coversIn
    rw [hsz, ← hsize]
    show (decide (h.base ≤ l) && decide (l < h.base + size)) = true
    rw [decide_eq_true h1, decide_eq_true h2]
    rfl

theorem zeroes_to_in (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?) (hfresh : FreshGen (Execution.ofList R dom))
    (hcov : CovInv evs) {u : Nat} {l : Loc} (hu : u < evs.length) (h : (Execution.ofList R dom).Zeroes u l) :
    zeroesIn evs l evs[u]? = true := by
  have hx : (Execution.ofList R dom).event u = evs[u]? := hpre u hu
  rcases h with ⟨c, base, size, gen, o, lb, k, p, du, he, h1, h2⟩ | ⟨c, hh, he, hc⟩
  · rw [hx] at he
    rw [he]
    show (decide (base ≤ l) && decide (l < base + size)) = true
    rw [decide_eq_true h1, decide_eq_true h2]
    rfl
  · rw [hx] at he
    rw [he]
    exact covers_to_in hpre hfresh (hcov u c hh (Or.inl he)) hc

theorem persists_to_in (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?) (hfresh : FreshGen (Execution.ofList R dom))
    (hcov : CovInv evs) {u : Nat} {l : Loc} (hu : u < evs.length) (h : (Execution.ofList R dom).Persists u l) :
    persistsIn evs l evs[u]? = true := by
  have hx : (Execution.ofList R dom).event u = evs[u]? := hpre u hu
  obtain ⟨c, hh, he, hc⟩ := h
  rw [hx] at he
  rw [he]
  exact covers_to_in hpre hfresh (hcov u c hh (Or.inr he)) hc

theorem updates_to_in (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?) (hfresh : FreshGen (Execution.ofList R dom))
    (hcov : CovInv evs) {u : Nat} {l : Loc} (hu : u < evs.length) (h : (Execution.ofList R dom).Updates u l) :
    updatesIn evs l evs[u]? = true := by
  have hx : (Execution.ofList R dom).event u = evs[u]? := hpre u hu
  rcases h with ⟨hh, e, a, d, he, hw, hl⟩ | hz
  · rw [hx] at he
    rw [he]
    show (e.kind.writes && decide (e.loc = l)) = true
    rw [hw, decide_eq_true hl]
    rfl
  · have hz' := zeroes_to_in hpre hfresh hcov hu hz
    cases he : evs[u]? with
    | none => rw [he] at hz'; cases hz'
    | some e =>
      rw [he] at hz'
      cases e with
      | access => cases hz'
      | _ => exact hz'

theorem updates_of_in (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?) {u : Nat} {l : Loc} (hu : u < evs.length)
    (h : updatesIn evs l evs[u]? = true) : (Execution.ofList R dom).Updates u l := by
  have hx : (Execution.ofList R dom).event u = evs[u]? := hpre u hu
  cases he : evs[u]? with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h hx
    cases e with
    | access hh ev a d =>
      change (ev.kind.writes && decide (ev.loc = l)) = true at h
      rw [Bool.and_eq_true, decide_eq_true_eq] at h
      exact Or.inl ⟨hh, ev, a, d, hx, h.1, h.2⟩
    | _ =>
      exact Or.inr (zeroes_of_in hpre hu (by rw [he]; exact h))

/-- Every event of the reading happens before a later crash. -/
theorem hb_to_crash {i k : Nat} (hik : i < k) (hi : (R[i]?).isSome = true) (hk : R[k]? = some .crash) :
    Hb (Execution.ofList R dom) i k := by
  cases he : R[i]? with
  | none => rw [he] at hi; cases hi
  | some e => exact Hb.sw (Or.inr (Or.inl ⟨hik, Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨e, he⟩, hk⟩)))⟩))

/-- A crash of the reading happens before every later event. -/
theorem hb_from_crash {k j : Nat} (hkj : k < j) (hk : R[k]? = some .crash) (hj : (R[j]?).isSome = true) :
    Hb (Execution.ofList R dom) k j := by
  cases he : R[j]? with
  | none => rw [he] at hj; cases hj
  | some e => exact Hb.sw (Or.inr (Or.inl ⟨hkj, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hk, e, he⟩))))))⟩))

/-- An event of context `c` happens before a later event `c` follows: one of its own or a crash. -/
theorem hb_to_mine {c : Ctx} {j n : Nat} {e e' : Ev} (hjn : j < n) (hj : R[j]? = some e) (hc : e.ctx = c)
    (hn : R[n]? = some e') (hm : Mine c e') : Hb (Execution.ofList R dom) j n := by
  rcases mine_iff.mp hm with h | h
  · exact Hb.po ⟨hjn, _, _, hj, hn, hc.trans h.symm⟩
  · subst h
    exact hb_to_crash hjn (by rw [hj]; rfl) hn

/-- An event that is neither of context `c` nor a crash is not one `c` follows. -/
theorem not_mine {c : Ctx} {e : Ev} (hc : e.ctx ≠ c) (hcr : isCrashEv e = false) : ¬ Mine c e := by
  rintro (h | h)
  · exact hc h
  · rw [hcr] at h
    cases h

end Gabbro.Core.AB
