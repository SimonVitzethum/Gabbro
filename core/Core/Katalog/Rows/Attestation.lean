module

@[expose] public section

namespace Gabbro.Core.Katalog

/-- The geometry of the measurement register bank a row exposes: a number of registers of one
    width. What a row does not fix stays open; no vendor-specific register is named. -/
structure MeasurementBank where
  count : Nat
  width : Nat
  deriving DecidableEq, Repr

/-- One `measure` step of the boot chain: the value recorded for a register at that cut. -/
structure MeasurementEntry where
  index : Nat
  value : Nat
  deriving DecidableEq, Repr

/-- The append-only history of measurement steps. The history is the whole register state; no
    second, mutable register copy exists in the model. -/
structure MeasurementLog where
  entries : List MeasurementEntry
  deriving DecidableEq, Repr

/-- The only way to change a measurement log is to append one step. Earlier steps are never
    removed, replaced or reordered. -/
def MeasurementLog.extend (log : MeasurementLog) (entry : MeasurementEntry) : MeasurementLog :=
  ⟨log.entries ++ [entry]⟩

/-- The value a register holds is the value of its last extension. -/
def MeasurementLog.value (log : MeasurementLog) (index : Nat) : Option Nat :=
  log.entries.foldl (fun acc entry => if entry.index = index then some entry.value else acc) none

/-- The indices a log actually extended, in extension order. -/
def MeasurementLog.indices (log : MeasurementLog) : List Nat :=
  log.entries.map MeasurementEntry.index

/-- A register's value is a function of the extension sequence alone: extending with an entry
    sets exactly that entry's register and leaves every other register as it was. -/
theorem extend_monotone (log : MeasurementLog) (entry : MeasurementEntry) (index : Nat) :
    (log.extend entry).value index =
      if entry.index = index then some entry.value else log.value index := by
  simpa only [MeasurementLog.value, MeasurementLog.extend, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

/-- Extension appends one index to the index sequence and keeps all earlier indices. -/
theorem extend_indices (log : MeasurementLog) (entry : MeasurementEntry) :
    (log.extend entry).indices = log.indices ++ [entry.index] := by
  simp only [MeasurementLog.indices, MeasurementLog.extend, List.map_append, List.map_cons,
    List.map_nil]

/-- The quote key class of an attestation row. A hardware-bound key is derived from the root of
    trust of the selected row; it has no export form in the language. -/
inductive QuoteKeyClass where
  | hardwareBound
  deriving DecidableEq, Repr

def QuoteKeyClass.exportable : QuoteKeyClass → Bool
  | .hardwareBound => false

theorem quoteKeyClass_not_exported (key : QuoteKeyClass) : key.exportable = false := by
  cases key
  rfl

/-- The content of a quote: the measured register values and the nonce supplied by the requester.
    The nonce carries no measurement claim. -/
structure Quote where
  keyClass : QuoteKeyClass
  registers : List MeasurementEntry
  nonce : Nat
  deriving DecidableEq, Repr

/-- A named catalogue row: the register bank and the quote key class that an attested platform
    supplies. The program selects this row by name and never writes it. -/
structure AttestationRow where
  bank : MeasurementBank
  keyClass : QuoteKeyClass
  deriving DecidableEq, Repr

/-- A row is well formed when it names a nonempty bank and a non-exportable quote key. What the
    row leaves open (the concrete platform, the register values, the nonce) stays free. -/
def attestationRowWellFormedStatement (row : AttestationRow) : Prop :=
  0 < row.bank.count ∧ 0 < row.bank.width ∧ row.keyClass.exportable = false

instance (row : AttestationRow) : Decidable (attestationRowWellFormedStatement row) :=
  inferInstanceAs (Decidable (0 < row.bank.count ∧ 0 < row.bank.width ∧ row.keyClass.exportable = false))

/-- The named hardware assumption of the row: a quote formed with the row's key covers only
    register steps that were actually extended, and reports those steps unchanged. Registers the
    log never extended cannot enter a quote. -/
def attestationQuoteAuthenticStatement (row : AttestationRow) (log : MeasurementLog)
    (quote : Quote) : Prop :=
  quote.keyClass = row.keyClass ∧ ∀ entry ∈ quote.registers, entry ∈ log.entries

/-- Extension preserves the hardware assumption: a quote over extended steps stays a quote over
    extended steps after another step is appended. -/
theorem attestationQuoteAuthenticStatement_extend (row : AttestationRow) (log : MeasurementLog)
    (quote : Quote) (entry : MeasurementEntry)
    (authentic : attestationQuoteAuthenticStatement row log quote) :
    attestationQuoteAuthenticStatement row (log.extend entry) quote := by
  rcases authentic with ⟨key, measured⟩
  refine ⟨key, ?_⟩
  intro step stepInQuote
  simpa only [MeasurementLog.extend, List.mem_append] using Or.inl (measured step stepInQuote)

/-- The attestation part of a low-level execution state: the append-only measurement log, the
     catalogue row selected for this core and the last quote produced from it. The digest is the
     abstract value the selected row reports for a measured region; the model carries no
     cryptographic implementation and no second register copy. -/
structure AttestationState where
  measurements : MeasurementLog := ⟨[]⟩
  row : Option AttestationRow := none
  quote : Option Quote := none
  deriving DecidableEq, Repr

/-- The row kind is not empty: a concrete well-formed row admits a quote over an extended step. -/
theorem attestationRow_satisfiable :
    ∃ row, attestationRowWellFormedStatement row ∧
      ∃ log quote, attestationQuoteAuthenticStatement row log quote := by
  let step : MeasurementEntry := ⟨0, 1⟩
  let row : AttestationRow := ⟨⟨4, 64⟩, .hardwareBound⟩
  let log : MeasurementLog := ⟨[step]⟩
  let quote : Quote := ⟨.hardwareBound, [step], 7⟩
  refine ⟨row, ?_, log, quote, ?_⟩
  · dsimp only [attestationRowWellFormedStatement, QuoteKeyClass.exportable, row]
    exact ⟨by omega, by omega, rfl⟩
  · dsimp only [attestationQuoteAuthenticStatement, row, quote]
    refine ⟨rfl, ?_⟩
    intro entry entryInQuote
    simpa only [log, List.mem_singleton] using entryInQuote

/-- Well-formedness is not vacuous: a row with no measurement register violates it. -/
theorem attestationRow_nontrivial : ∃ row, ¬ attestationRowWellFormedStatement row := by
  refine ⟨⟨⟨0, 64⟩, .hardwareBound⟩, ?_⟩
  intro wellFormed
  exact Nat.not_lt_zero 0 wellFormed.1

/-- The hardware assumption is not vacuous: a quote over a step the log never extended fails it. -/
theorem attestationQuoteAuthenticStatement_nontrivial (row : AttestationRow) :
    ∃ log quote, ¬ attestationQuoteAuthenticStatement row log quote := by
  refine ⟨⟨[]⟩, ⟨row.keyClass, [⟨0, 1⟩], 0⟩, ?_⟩
  intro authentic
  have measured := authentic.2 ⟨0, 1⟩ (by simp only [List.mem_singleton])
  cases measured

end Gabbro.Core.Katalog
