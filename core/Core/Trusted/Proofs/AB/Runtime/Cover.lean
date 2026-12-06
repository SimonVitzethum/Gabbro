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
def Mine (c : Ctx) (e : Ev) : Prop := (e.ctx = c ∧ e.ofHw = false) ∨ isCrashEv e = true

theorem mine_iff {c : Ctx} {e : Ev} : Mine c e ↔ (e.ctx = c ∧ e.ofHw = false) ∨ e = .crash := by
  unfold Mine
  rw [isCrashEv_iff]

instance (c : Ctx) (e : Ev) : Decidable (Mine c e) := by
  unfold Mine
  exact inferInstance

/-- The size of a cell among the events comes from an allocation among them. -/
theorem cellSizeIn_alloc {h : Handle} {sz : Nat} :
    ∀ (evs : List Ev), cellSizeIn evs h = some sz →
      ∃ (n : Nat) (c : Ctx) (o lb : Nat) (k : CellKind) (p du : Nat) (ly : (Nat → Option (Nat × Nat))),
        evs[n]? = some (Ev.alloc c h.base sz h.gen o lb k p du ly) := by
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
      | alloc c b' s g o lb k p du ly =>
        have hx' : (if b' = h.base ∧ g = h.gen then some s else none) = some sz := hx
        by_cases hbg : b' = h.base ∧ g = h.gen
        · rw [if_pos hbg] at hx'
          cases hx'
          obtain ⟨rfl, rfl⟩ := hbg
          exact ⟨0, c, o, lb, k, p, du, ly, rfl⟩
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
    obtain ⟨n, c, o, lb, k, p, du, ly, hn⟩ := cellSizeIn_alloc evs hs
    have hnl : n < evs.length := (List.getElem?_eq_some_iff.mp hn).1
    exact ⟨n, sz, o, lb, k, p, ⟨c, du, ly, by show R[n]? = _; rw [hpre n hnl, hn]⟩, hc.1, hc.2⟩

theorem zeroes_of_in (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?) {u : Nat} {l : Loc} (hu : u < evs.length)
    (h : zeroesIn evs l evs[u]? = true) : (Execution.ofList R dom).Zeroes u l := by
  have hx : (Execution.ofList R dom).event u = evs[u]? := hpre u hu
  cases he : evs[u]? with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h hx
    cases e with
    | alloc c base size gen o lb k p du ly =>
      change (decide (base ≤ l) && decide (l < base + size)) = true at h
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
      exact Or.inl ⟨c, base, size, gen, o, lb, k, p, du, ly, hx, h.1, h.2⟩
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
    | persist c hh => exact Or.inl ⟨c, hh, hx, covers_of_in hpre h⟩
    | writeBack l' =>
      have hl : l' = l := decide_eq_true_iff.mp h
      subst hl
      exact Or.inr hx
    | _ => cases h

/-- Two allocations of one base and generation in the reading are one event. -/
def FreshGen (x : Execution) : Prop :=
  ∀ a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂, a ≠ b →
    x.event a = some (.alloc c₁ base s₁ g o₁ l₁ k₁ p₁ d₁ y₁) → x.event b = some (.alloc c₂ base s₂ g o₂ l₂ k₂ p₂ d₂ y₂) →
      False

theorem covers_to_in (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?) (hfresh : FreshGen (Execution.ofList R dom))
    {h : Handle} {l : Loc} (hs : (cellSizeIn evs h).isSome = true) (hc : (Execution.ofList R dom).Covers h l) :
    coversIn evs h l = true := by
  cases hsz : cellSizeIn evs h with
  | none => rw [hsz] at hs; cases hs
  | some sz =>
    obtain ⟨n, c, o, lb, k, p, du, ly, hn⟩ := cellSizeIn_alloc evs hsz
    have hnl : n < evs.length := (List.getElem?_eq_some_iff.mp hn).1
    obtain ⟨m, size, owner, label, kind, purpose, ⟨c', dur, ly', hm⟩, h1, h2⟩ := hc
    have hn' : (Execution.ofList R dom).event n = some (.alloc c h.base sz h.gen o lb k p du ly) := by
      show R[n]? = _
      rw [hpre n hnl, hn]
    have hsize : size = sz := by
      by_cases hmn : m = n
      · subst hmn
        rw [hm] at hn'
        cases hn'
        rfl
      · exact (hfresh m n c' c h.base size sz h.gen owner o label lb kind k purpose p dur du ly' ly hmn hm hn').elim
    unfold coversIn
    rw [hsz, ← hsize]
    show (decide (h.base ≤ l) && decide (l < h.base + size)) = true
    rw [decide_eq_true h1, decide_eq_true h2]
    rfl

theorem zeroes_to_in (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?) (hfresh : FreshGen (Execution.ofList R dom))
    (hcov : CovInv evs) {u : Nat} {l : Loc} (hu : u < evs.length) (h : (Execution.ofList R dom).Zeroes u l) :
    zeroesIn evs l evs[u]? = true := by
  have hx : (Execution.ofList R dom).event u = evs[u]? := hpre u hu
  rcases h with ⟨c, base, size, gen, o, lb, k, p, du, ly, he, h1, h2⟩ | ⟨c, hh, he, hc⟩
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
  rcases h with ⟨c, hh, he, hc⟩ | he
  · rw [hx] at he
    rw [he]
    exact covers_to_in hpre hfresh (hcov u c hh (Or.inr he)) hc
  · rw [hx] at he
    rw [he]
    exact decide_eq_true rfl

theorem faults_of_in (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?) {u : Nat} {l : Loc} (hu : u < evs.length)
    (h : faultsIn l evs[u]? = true) : ∃ v, (Execution.ofList R dom).Faults u l v := by
  have hx : (Execution.ofList R dom).event u = evs[u]? := hpre u hu
  cases he : evs[u]? with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h hx
    cases e with
    | fault l' v =>
      change decide (l' = l) = true at h
      rw [decide_eq_true_eq] at h
      subst h
      exact ⟨v, hx⟩
    | _ => cases h

theorem faults_to_in (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?) {u : Nat} {l v : Loc} (hu : u < evs.length)
    (h : (Execution.ofList R dom).Faults u l v) : faultsIn l evs[u]? = true := by
  have hx : (Execution.ofList R dom).event u = evs[u]? := hpre u hu
  have hf : evs[u]? = some (.fault l v) := by rw [← hx]; exact h
  rw [hf]
  exact decide_eq_true rfl

theorem updates_to_in (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?) (hfresh : FreshGen (Execution.ofList R dom))
    (hcov : CovInv evs) {u : Nat} {l : Loc} (hu : u < evs.length) (h : (Execution.ofList R dom).Updates u l) :
    updatesIn evs l evs[u]? = true := by
  have hx : (Execution.ofList R dom).event u = evs[u]? := hpre u hu
  rcases h with ⟨hh, e, a, d, he, hw, hl⟩ | hz | ⟨v, hf⟩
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
      | _ => simp only [updatesIn, setsIn, hz', Bool.true_or]
  · have hf' : evs[u]? = some (.fault l v) := by rw [← hx]; exact hf
    rw [hf']
    show (zeroesIn evs l (some (Ev.fault l v)) || decide (l = l)) = true
    rw [decide_eq_true rfl, Bool.or_true]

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
    | fault l' v =>
      change (false || decide (l' = l)) = true at h
      rw [Bool.false_or, decide_eq_true_eq] at h
      subst h
      exact Or.inr (Or.inr ⟨v, hx⟩)
    | _ =>
      simp only [updatesIn, setsIn, faultsIn, Bool.or_false] at h
      exact Or.inr (Or.inl (zeroes_of_in hpre hu (by rw [he]; exact h)))

/-- An event of context `c` happens before a later event `c` follows: one of its own or a crash. -/
theorem hb_to_mine {c : Ctx} {j n : Nat} {e e' : Ev} (hjn : j < n) (hj : R[j]? = some e)
    (hc : e.ctx = c ∧ e.ofHw = false) (hn : R[n]? = some e') (hm : Mine c e') : Hb (Execution.ofList R dom) j n := by
  rcases mine_iff.mp hm with h | h
  · exact Hb.po ⟨hjn, _, _, hj, hn, hc.1.trans h.1.symm, hc.2, h.2⟩
  · subst h
    exact hb_to_crash hjn (by rw [hj]; rfl) hn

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
