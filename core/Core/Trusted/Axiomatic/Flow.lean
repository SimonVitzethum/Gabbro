module

public import Core.Trusted.Axiomatic.Control

/-
  The information, secret and time guarantees of machine B: no flow down a channel, cryptographic
  hygiene, erasure of secrets, the order of taking a handle back, and budgets. Each is a statement over
  the event graph. The relational guarantees (noninterference, time isolation) compare two runs and
  are stated in `Relational`.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- No data flows down a channel: a send keeps the label of its data within its channel, unless it is a
    declared release. -/
def NoDownFlow (x : Execution) : Prop :=
  ∀ i c m ch r a, x.event i = some (.send c m ch r a) → r = true ∨ m.label ≤ ch

/-- The cell `(base, gen)` holds zero at event `i`: it was erased before `i`, and no write to its extent
    lies between the erasure and `i`. -/
def Execution.ZeroAt (x : Execution) (i base gen size : Nat) : Prop :=
  ∃ e c h, x.event e = some (.erase c h) ∧ h.base = base ∧ h.gen = gen ∧ Hb x e i ∧
    ∀ w l, x.WritesAt w l → base ≤ l → l < base + size → Hb x e w → ¬ Hb x w i

/-- Cryptographic hygiene: no access touches a cell of kind key; a cryptographic operation uses a cell of
    kind key for its own purpose, with an algorithm no outside answer chose, and a nonce cell of kind
    nonce whose value was changed since its last use with the same key; a wrap takes a key cell and
    writes into a live cell; the key leaves only by wrap. -/
def CryptoHygiene (x : Execution) : Prop :=
  (∀ i h e a d, x.event i = some (.access h e a d) →
    ∀ n size owner label purpose, x.Created n h.base size h.gen owner label .key purpose → False) ∧
  (∀ i c key nonce purpose algo d, x.event i = some (.crypto c key nonce purpose algo d) →
    (∃ n size owner label, x.Created n key.base size key.gen owner label .key purpose) ∧ algo = none ∧
    ∀ nl, nonce = some nl →
      (∃ n size owner label p b g, x.Created n b size g owner label .nonce p ∧ b ≤ nl ∧ nl < b + size) ∧
      ∀ j c' key' nonce' purpose' algo' d', j ≠ i →
        x.event j = some (.crypto c' key' nonce' purpose' algo' d') → key'.base = key.base → key'.gen = key.gen →
        nonce' = some nl →
          (∃ w, x.WritesAt w nl ∧ Hb x j w ∧ Hb x w i) ∨ (∃ w, x.WritesAt w nl ∧ Hb x i w ∧ Hb x w j)) ∧
  (∀ i c key dest, x.event i = some (.wrap c key dest) →
    (∃ n size owner label purpose, x.Created n key.base size key.gen owner label .key purpose) ∧
    ∃ b size gen owner label kind purpose n, x.Created n b size gen owner label kind purpose ∧
      b ≤ dest ∧ dest < b + size ∧ x.LiveAt i b gen)

/-- Erasure: when a context switches domain, every secret cell of its domain is zero: erased before the
    switch, and not written since. -/
def Erasure (x : Execution) : Prop :=
  ∀ i c d', x.event i = some (.switchDomain c d') → ∀ d, x.DomainAt c i d →
    ∀ n base size gen label kind purpose, x.Created n base size gen d label kind purpose → 0 < label →
      Hb x n i → (∀ f, x.Ends f base gen → ¬ Hb x f i) → x.ZeroAt i base gen size

/-- Erasure order: a take-back finds a secret cell already erased and not written since. -/
def TakeBackOrder (x : Execution) : Prop :=
  ∀ i c h, x.event i = some (.takeBack c h) →
    ∀ n size owner label kind purpose, x.Created n h.base size h.gen owner label kind purpose → 0 < label →
      x.ZeroAt i h.base h.gen size

/-- Budgets: for every domain with a budget, the durations of any set of distinct events that contexts
    perform while in that domain add up to at most the budget. -/
def BudgetsMet (x : Execution) (budget : Nat → Option Nat) : Prop :=
  ∀ d b, budget d = some b → ∀ is : List Nat, is.Nodup →
    (∀ i, i ∈ is → ∃ e, x.event i = some e ∧ x.DomainAt e.ctx i d) →
    (is.filterMap fun i => (x.event i).map Ev.duration).sum ≤ b

end Gabbro.Core.Axiomatic
