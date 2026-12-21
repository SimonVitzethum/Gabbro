module

public import Core.Trusted.Axiomatic.Flow
public import Core.Trusted.Axiomatic.Behaviour
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Axiomatic
open Gabbro.Core.Ref

/-- An execution with no wrap step at all satisfies the wrap-read conjuncts of `CryptoHygiene`. -/
theorem CryptoHygiene.wrapClauses_of_noWrap {x : Execution}
    (h : ∀ i c key dest, x.event i ≠ some (.wrap c key dest))
    (h2 : ∀ i, x.event i ≠ some .restore) (h3 : ∀ i, x.event i ≠ some .fork) :
    (∀ i c key dest j h' e a d, x.event i = some (.wrap c key dest) → x.event j = some (.access h' e a d) →
      i < j → e.loc = dest → e.kind ≠ .write →
      ∃ k, x.ConvergesAt k dest ∧ i < k ∧ k < j) ∧
    (∀ i c key dest j c' a b dur fa fb, x.event i = some (.wrap c key dest) →
      x.event j = some (.ctEq c' a b dur fa fb) → i < j →
      ((a.base = dest ∧ b.base ≠ dest) ∨ (b.base = dest ∧ a.base ≠ dest)) →
      ∃ k, x.ConvergesAt k dest ∧ i < k ∧ k < j) ∧
    ((∀ i c key dest j c' hh, x.event i = some (.wrap c key dest) → x.event j = some (.persist c' hh) →
      i < j → hh.base = dest →
      ∃ k, x.ConvergesAt k dest ∧ i < k ∧ k < j) ∧ (∀ i, x.event i = some .restore → False)) ∧
    (∀ i, x.event i = some .fork → False) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i c key dest j _ _ _ _ hi
    exact absurd hi (h i c key dest)
  · intro i c key dest j _ _ _ _ _ _ hi
    exact absurd hi (h i c key dest)
  · refine ⟨?_, ?_⟩
    · intro i c key dest j _ _ hi
      exact absurd hi (h i c key dest)
    · intro i hi
      exact absurd hi (h2 i)
  · intro i hi
    exact absurd hi (h3 i)

/-- The handle of the key cell in the wrap execution below. -/
def wrapKeyH : Handle := ⟨1, 0, true⟩

/-- The handle of the data cell in the wrap execution below. -/
def wrapDestH : Handle := ⟨2, 0, true⟩

/-- Create a key cell and a data cell, persist the key cell, wrap the key into the data cell and erase the
    data cell: the wrap happens with both cells created and live, and no access, cryptographic operation,
    comparison or domain switch follows it, so the wrap read-back conjuncts are vacuous at the persist
    before it. -/
def wrapEvs : List Ev :=
  [.alloc 0 1 1 0 0 0 .key 5 0 (fun _ => none) 0, .alloc 0 2 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0,
    .persist 0 wrapKeyH, .wrap 0 wrapKeyH 2, .erase 0 wrapDestH]

/-- The wrap execution: the list above read as an event graph. -/
def wrapX : Execution := Execution.ofList wrapEvs (fun _ => 0)

theorem wrapX_cases : ∀ i (e : Ev), wrapX.event i = some e →
    (i = 0 ∧ e = .alloc 0 1 1 0 0 0 .key 5 0 (fun _ => none) 0) ∨
    (i = 1 ∧ e = .alloc 0 2 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0) ∨
    (i = 2 ∧ e = .persist 0 wrapKeyH) ∨ (i = 3 ∧ e = .wrap 0 wrapKeyH 2) ∨
    (i = 4 ∧ e = .erase 0 wrapDestH) := by
  intro i e h
  have h' : wrapEvs[i]? = some e := h
  have hlt : i < 5 := (List.getElem?_eq_some_iff.mp h').1
  interval_cases i
  · exact Or.inl ⟨rfl, (Option.some.inj h').symm⟩
  · exact Or.inr (Or.inl ⟨rfl, (Option.some.inj h').symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, (Option.some.inj h').symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, (Option.some.inj h').symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, (Option.some.inj h').symm⟩)))

theorem wrapX_hb13 : Hb wrapX 1 3 := Hb.po ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩

theorem wrapX_noEnds : ∀ f base gen, ¬ wrapX.Ends f base gen := by
  intro f base gen hE
  rcases hE with ⟨_, _, _, _, heq, _⟩ | ⟨_, _, _, heq, _⟩ | ⟨_, _, _, heq, _⟩ <;>
    rcases wrapX_cases f _ heq with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h

theorem wrapX_noLoses : ∀ c h l, ¬ wrapX.Loses c h l := by
  intro c h l hL
  rcases hL with ⟨_, _, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, _, heq, -, -⟩ | ⟨_, heq⟩ | heq | heq | heq | ⟨_, _, _, heq⟩ | ⟨d, _, heq⟩ <;>
    rcases wrapX_cases l _ heq with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h

/-- The strengthened `CryptoHygiene` (wrap read-backs by index, as in A) and `Erasure` (only a covering
    creation that keeps its contents lets the duty stand) are jointly satisfiable on the wrap execution
    above, in which a wrap, an erasure and a persist really occur:     the wrap reads back nothing (its only
    persist is before it and no access or comparison follows it), and with no domain switch and no
    cell ending the erasure duties are vacuous. -/
theorem cryptoErasure_erfuellbar :
    ∃ x : Execution, CryptoHygiene x ∧ ∀ outside : Ctx → Bool, Erasure x outside := by
  refine ⟨wrapX, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i h e a d hi
    rcases wrapX_cases i _ hi with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  · intro i c key nonce purpose algo dd nf hi
    rcases wrapX_cases i _ hi with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  · intro i c key dest hi
    have hnb : ¬ wrapX.CrashBetween 1 3 := by
      rintro ⟨k, hk, -, -⟩
      rcases hk with hk | hk <;>
        rcases wrapX_cases k _ hk with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    have hlive : wrapX.LiveAt 3 2 0 :=
      ⟨1, 1, 0, 0, .data, 0, Or.inl ⟨0, 0, _, _, rfl⟩, wrapX_hb13, hnb,
        fun f hf => (wrapX_noEnds f 2 0 hf).elim⟩
    have hholds : wrapX.Holds 0 wrapDestH 3 :=
      ⟨1, wrapX_hb13, Or.inl ⟨1, 0, 0, .data, 0, 0, _, _, rfl, rfl⟩,
        fun l _ _ hl => wrapX_noLoses 0 wrapDestH l hl⟩
    rcases wrapX_cases i _ hi with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ <;> cases h
    refine ⟨⟨0, 1, 0, 0, 5, Or.inl ⟨0, 0, _, _, rfl⟩, Nat.zero_lt_one⟩,
      ⟨2, 1, 0, 0, 0, .data, 0, 1, Or.inl ⟨0, 0, _, _, rfl⟩, rfl, Nat.zero_lt_one, hlive, rfl,
        ⟨wrapDestH, hholds, rfl, rfl, rfl⟩⟩, True.intro⟩
  · intro i c a b dur fa fb hi
    rcases wrapX_cases i _ hi with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  · intro i c key dest j h e a d _ hj
    rcases wrapX_cases j _ hj with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  · intro i c key dest j c' a b dur fa fb _ hj
    rcases wrapX_cases j _ hj with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  · refine ⟨?_, ?_⟩
    · intro i c key dest j c' hh hi hj hij _
      rcases wrapX_cases i _ hi with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ <;> cases h
      rcases wrapX_cases j _ hj with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
      exfalso
      omega
    · intro i hi
      rcases wrapX_cases i _ hi with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  · intro i hi
    rcases wrapX_cases i _ hi with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  · intro outside
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i _ _ _ hi
      rcases wrapX_cases i _ hi with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    · intro i _ _ _ hi
      rcases wrapX_cases i _ hi with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    · intro i h hend
      rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;>
        rcases wrapX_cases i _ he with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    · intro i h hend
      rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;>
        rcases wrapX_cases i _ he with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h

/-- Code holding a constant and a stop instruction, and no clock instruction. -/
def clockFreeCode : Code :=
  ⟨fun pc => if pc = 0 then some (.const 0 1) else if pc = 1 then some .stop else none, fun _ => 0⟩

/-- The clock-freedom premise of the goal's determinism leg is satisfiable on code that really holds
    instructions: `clockFreeCode` holds a constant at address `0` and a stop at address `1`, reads no
    clock and has only sequentially consistent atomics (it has none). -/
theorem clockFree_erfuellbar : ∃ code : Code, Code.ClockFree code ∧ Code.ScOnly code := by
  refine ⟨clockFreeCode, ?_, ?_⟩
  · intro pc r h
    change (if pc = 0 then some (Instr.const 0 1) else if pc = 1 then some Instr.stop else none) =
      some (Instr.clock r) at h
    by_cases h0 : pc = 0
    · rw [if_pos h0] at h
      cases h
    · rw [if_neg h0] at h
      by_cases h1 : pc = 1
      · rw [if_pos h1] at h
        cases h
      · rw [if_neg h1] at h
        cases h
  · intro pc i h
    change (if pc = 0 then some (Instr.const 0 1) else if pc = 1 then some Instr.stop else none) =
      some i at h
    by_cases h0 : pc = 0
    · rw [if_pos h0] at h
      cases h
      rfl
    · rw [if_neg h0] at h
      by_cases h1 : pc = 1
      · rw [if_pos h1] at h
        cases h
        rfl
      · rw [if_neg h1] at h
        cases h

/-- Two one-event executions: the same domain durations (a single clock read of duration `0`),
    different clock readings. -/
def clockBadX : Execution := Execution.ofList [.clockRead 0 5] (fun _ => 0)

def clockBadY : Execution := Execution.ofList [.clockRead 0 7] (fun _ => 0)

/-- The B clock leg is refutable where no partition row is assumed: the two executions have the
    same domain-`0` durations but different clock readings there. -/
theorem clockBad_refutable :
    ∃ x y : Execution, ¬ Gabbro.Core.Axiomatic.TimeIsolation (fun _ => True)
      (fun z => z = x ∨ z = y) := by
  refine ⟨clockBadX, clockBadY, ?_⟩
  intro h
  have hle := h clockBadX clockBadY (Or.inl rfl) (Or.inr rfl) 0 True.intro rfl
  have hX : clockBadX.clockReads 0 = [5] := rfl
  have hY : clockBadY.clockReads 0 = [7] := rfl
  rw [hX, hY] at hle
  simp only [List.cons.injEq, List.nil_append, and_true] at hle
  exact absurd hle (by decide)

end Gabbro.Core.Axiomatic
