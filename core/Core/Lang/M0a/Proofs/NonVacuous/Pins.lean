module

public import Core.Lang.M0a.Proofs.NonVacuous.Rows
import Core.Trusted.Goal.LegsS

/-
  Each row the goal forces is refused for its absence: a well-formed text that selects every other row, and has what
  forces the missing one, is refused.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

/-- The rows and what the goal forces, for a text whose header selects them all but the pinned one. -/
local macro "pinned " p:ident : tactic =>
  `(tactic|
    repeat' first
      | exact Pin.has $p rfl
      | exact Pin.hasNot $p rfl
      | exact Pin.timing $p rfl
      | exact Pin.frequency $p rfl
      | exact Pin.os $p rfl
      | exact Pin.outside $p rfl
      | exact ⟨1, Pin.has $p rfl⟩
      | refine ⟨?_, ?_⟩
      | intro _)

/-- An instruction and the end. -/
def pinCode : List Stmt := [.const (.num 1) 0, .stop]

theorem pin_row {i : Nat} (h : pinOk (headBut [.os 1] i) pinCode = true) : Pin (headBut [.os 1] i) pinCode := pin_of h

theorem pin_7 : ∃ p, ¬ stage.accepts p ∧ WellFormedText p ∧ 7 ∉ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRows stage p := by
  have P := pin_row (i := 7) rfl
  refine ⟨_, P.no, P.well, ?_⟩
  pinned P

theorem pin_19 : ∃ p, ¬ stage.accepts p ∧ WellFormedText p ∧ 19 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRows stage p := by
  have P := pin_row (i := 19) rfl
  refine ⟨_, P.no, P.well, ?_⟩
  pinned P

theorem pin_18 : ∃ p, ¬ stage.accepts p ∧ WellFormedText p ∧ 18 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRows stage p := by
  have P := pin_row (i := 18) rfl
  refine ⟨_, P.no, P.well, ?_⟩
  pinned P

theorem pin_24 : ∃ p, ¬ stage.accepts p ∧ WellFormedText p ∧ 24 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧
    19 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRows stage p := by
  have P := pin_row (i := 24) rfl
  refine ⟨_, P.no, P.well, ?_⟩
  pinned P

theorem pin_25 : ∃ p, ¬ stage.accepts p ∧ WellFormedText p ∧ 25 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧
    19 ∈ rowsOfText p ∧ 24 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRows stage p := by
  have P := pin_row (i := 25) rfl
  refine ⟨_, P.no, P.well, ?_⟩
  pinned P

theorem pin_26 : ∃ p, ¬ stage.accepts p ∧ WellFormedText p ∧ 26 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧
    19 ∈ rowsOfText p ∧ 24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRows stage p := by
  have P := pin_row (i := 26) rfl
  refine ⟨_, P.no, P.well, ?_⟩
  pinned P

theorem pin_27 : ∃ p, ¬ stage.accepts p ∧ WellFormedText p ∧ 27 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧
    19 ∈ rowsOfText p ∧ 24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRows stage p := by
  have P := pin_row (i := 27) rfl
  refine ⟨_, P.no, P.well, ?_⟩
  pinned P

theorem pin_31 : ∃ p, ¬ stage.accepts p ∧ WellFormedText p ∧ 31 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧
    19 ∈ rowsOfText p ∧ 24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ ForcedRows stage p := by
  have P := pin_row (i := 31) rfl
  refine ⟨_, P.no, P.well, ?_⟩
  pinned P

theorem pin_17 : ∃ p, ¬ stage.accepts p ∧ WellFormedText p ∧ (∃ q, (stage.decl p).random q ≠ []) ∧
    17 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRowsBut17 stage p := by
  have P := pin_of (ds := headBut [.os 1, .random 1 [1, 1]] 17) (ss := pinCode) rfl
  refine ⟨_, P.no, P.well, ⟨1, fun h => ?_⟩, ?_⟩
  · have h : (declLines (refText _ _)).foldl _ _ = _ := h
    rw [P.lines] at h
    cases h
  · pinned P

theorem pin_20 : ∃ p, ¬ stage.accepts p ∧ WellFormedText p ∧
    (∃ ch q side ts, (stage.decl p).session ch = some (q, side, ts)) ∧
    20 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRowsBut20 stage p := by
  have P := pin_of (ds := headBut [.os 1, .session 1 1 false []] 20) (ss := pinCode) rfl
  refine ⟨_, P.no, P.well, ⟨1, 1, false, [], ?_⟩, ?_⟩
  · show (declLines (refText _ _)).foldl _ _ = _
    rw [P.lines]
    rfl
  · pinned P

theorem pin_3 : ∃ p, ¬ stage.accepts p ∧ WellFormedText p ∧ (stage.decl p).faults = none ∧ 3 ∉ rowsOfText p ∧
    7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRowsBut3 stage p := by
  have P := pin_row (i := 3) rfl
  refine ⟨_, P.no, P.well, ?_, ?_⟩
  · show (declLines (refText _ _)).foldl _ _ = _
    rw [P.lines]
    rfl
  · pinned P

theorem pin_4 : ∃ p, ¬ stage.accepts p ∧ WellFormedText p ∧
    ((∃ c n, (stage.decl p).budget c = some n) ∨ (∃ l n, (stage.decl p).holdLimit l = some n)) ∧
    (∀ m, 32 * m + 4 ∉ rowsOfText p) ∧
    7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRowsBut4 stage p := by
  have P := pin_of (ds := headBut [.os 1, .budget 0 1] 36) (ss := pinCode) rfl
  refine ⟨_, P.no, P.well, .inl ⟨0, 1, ?_⟩, P.unbounded rfl, ?_⟩
  · show (declLines (refText _ _)).foldl _ _ = _
    rw [P.lines]
    rfl
  · pinned P

/-- The header declares an answer above the lowest level, and the text holds a secret. -/
theorem secret_of {ds : List DeclLine} {ss : List Stmt} (P : Pin ds ss) (h : labelIn ds 1 = 1) :
    SecretTrigger stage (refText ds ss) := by
  refine .inl ⟨1, fun h1 => ?_⟩
  rw [(readable_of P.ok).reads.label, h] at h1
  cases h1

theorem pin_12 : ∃ p, ¬ stage.accepts p ∧ WellFormedText p ∧ SecretTrigger stage p ∧
    12 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRowsBut12 stage p := by
  have P := pin_of (ds := headBut [.os 1, .label 1 1] 12) (ss := pinCode) rfl
  refine ⟨_, P.no, P.well, secret_of P rfl, ?_⟩
  pinned P

theorem pin_time : ∀ t : Bool, ∃ p, ¬ stage.accepts p ∧ WellFormedText p ∧ SecretTrigger stage p ∧
    (if t then 5 else 37) ∉ rowsOfText p ∧ (if t then opensTiming p else opensFrequency p) = false ∧
    7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧
      ForcedRowsStating stage p (if t then FrequencyStated p else TimingStated p) := by
  intro t
  cases t with
  | true =>
    have P := pin_of (ds := headBut [.os 1, .label 1 1] 5) (ss := pinCode) rfl
    refine ⟨_, P.no, P.well, secret_of P rfl, ?_⟩
    simp only [↓reduceIte]
    refine ⟨P.hasNot rfl, P.time, ?_⟩
    pinned P
  | false =>
    have P := pin_of (ds := headBut [.os 1, .label 1 1] 37) (ss := pinCode) rfl
    refine ⟨_, P.no, P.well, secret_of P rfl, ?_⟩
    simp only [↓reduceIte, Bool.false_eq_true]
    refine ⟨P.hasNot rfl, P.freq, ?_⟩
    pinned P

theorem pin_blind : ∃ p, ¬ stage.accepts p ∧ WellFormedText p ∧ SecretTrigger stage p ∧
    osOfText p ≠ 1 ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p ∧
    7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRowsButOs stage p := by
  have P := pin_of (ds := headBut [.label 1 1] 0) (ss := pinCode) rfl
  refine ⟨_, P.no, P.well, secret_of P rfl, fun h => ?_, ?_⟩
  · rw [P.os (n := 0) rfl] at h
    cases h
  · pinned P

/-- An instruction behind the header is one of the code. -/
theorem code_at {ds : List DeclLine} {ss : List Stmt} (P : Pin ds ss) (hs : soloOk ds = true) {pc : Nat} {i : Instr}
    (h : refInstr ds.length ss pc = some i) : (stage.code (refText ds ss)).instr pc = some i :=
  ((solo_of P.ok hs).instr pc).trans h

theorem pin_23 : ∃ p, ¬ stage.accepts p ∧ WellFormedText p ∧ CryptoTrigger stage p ∧
    23 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRowsBut23 stage p := by
  have P := pin_of (ds := headBut [.os 1] 23) (ss := [.mac (.num 1) (.num 2) (.num 3) 5, .stop]) rfl
  refine ⟨_, P.no, P.well, .inl ⟨_, _, _, _, _, code_at P rfl (pc := 24) rfl⟩, ?_⟩
  pinned P

theorem pin_28 : ∃ p, ¬ stage.accepts p ∧ WellFormedText p ∧ (∃ pc r, (stage.code p).instr pc = some (.clock r)) ∧
    28 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRowsBut28 stage p := by
  have P := pin_of (ds := headBut [.os 1] 28) (ss := [.clock (.num 1), .stop]) rfl
  refine ⟨_, P.no, P.well, ⟨_, _, code_at P rfl (pc := 24) rfl⟩, ?_⟩
  pinned P

/-- A witness at an address below the bound lies on the near side of it. -/
theorem near_side {A : Text → Nat → Prop} {n c : Nat} (hc : c < n) (h : ∃ p, A p c) :
    ∃ p c, decide (n ≤ c) = false ∧ A p c :=
  h.elim fun p hp => ⟨p, c, decide_eq_false (Nat.not_le_of_lt hc), hp⟩

/-- A witness at an address from the bound on lies on the far side of it. -/
theorem far_side {A : Text → Nat → Prop} {n c : Nat} (hc : n ≤ c) (h : ∃ p, A p c) :
    ∃ p c, decide (n ≤ c) = true ∧ A p c :=
  h.elim fun p hp => ⟨p, c, decide_eq_true hc, hp⟩

/-- The bus side of a device is an outside party like a declared one, and needs its row as well. -/
theorem pin_outside : ∀ bus, ∃ p c, decide (2 ^ 64 ≤ c) = bus ∧ ¬ stage.accepts p ∧ WellFormedText p ∧
    (stage.decl p).outside c = true ∧
    (32 * (c % 2 ^ 64)) ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRowsButOutside stage p ∧
    (∀ c', (stage.decl p).outside c' = true → c' ≠ c → 32 * (c' % 2 ^ 64) ∈ rowsOfText p) := by
  intro bus
  cases bus with
  | false =>
    have P := pin_of (ds := headBut [.os 1, .outside 1 0] 0) (ss := pinCode) rfl
    refine near_side (c := 1) (Nat.one_lt_two_pow (Nat.succ_ne_zero 63)) ⟨_, P.no, P.well, ?_, P.hasNot rfl, P.has rfl,
      P.has rfl, P.has rfl, P.has rfl, P.has rfl, P.has rfl, P.has rfl, P.has rfl, P.has rfl, ?_, fun c' h1 h2 => ?_⟩
    · show (declLines (refText _ _)).any _ = _
      rw [P.lines]
      rfl
    · pinned P
    · rcases P.party h1 with ⟨k, hd⟩ | ⟨dv, c'', ps, hd, -⟩
      · rcases hd with _ | ⟨_, _ | ⟨_, hd⟩⟩
        · exact absurd rfl h2
        · obtain ⟨_, _, hd⟩ := List.mem_map.mp hd
          cases hd
      · rcases hd with _ | ⟨_, _ | ⟨_, hd⟩⟩
        obtain ⟨_, _, hd⟩ := List.mem_map.mp hd
        cases hd
  | true =>
    have P := pin_of (ds := headBut [.os 1, .device .timer 1 []] 0) (ss := pinCode) rfl
    refine far_side (c := busSide 1) (Nat.le_add_left _ _) ⟨_, P.no, P.well, ?_, P.hasNot rfl,
      P.has rfl, P.has rfl, P.has rfl, P.has rfl, P.has rfl,
      P.has rfl, P.has rfl, P.has rfl, P.has rfl, ?_, fun c' h1 h2 => ?_⟩
    · show (declLines (refText _ _)).any _ = _
      rw [P.lines]
      rfl
    · pinned P
    · rcases P.party h1 with ⟨k, hd⟩ | ⟨dv, c'', ps, hd, h3⟩
      · rcases hd with _ | ⟨_, _ | ⟨_, hd⟩⟩
        obtain ⟨_, _, hd⟩ := List.mem_map.mp hd
        cases hd
      · rcases hd with _ | ⟨_, _ | ⟨_, hd⟩⟩
        · exact absurd h3.symm h2
        · obtain ⟨_, _, hd⟩ := List.mem_map.mp hd
          cases hd

/-- A durable region the target can map, of one page. -/
def pagePlace : DeclLine := .durable (2 ^ 29) 512

/-- The header declares that page. -/
theorem page_of {ds : List DeclLine} {ss : List Stmt} (P : Pin ds ss) (h : durableIn ds = some (2 ^ 29, 512)) :
    durableOfText (refText ds ss) = some (2 ^ 29, 512) := by
  unfold durableOfText
  rw [P.lines]
  exact h

theorem pin_11 : ∃ p, ¬ stage.accepts p ∧ WellFormedText p ∧ durableOfText p ≠ none ∧ durableMappableS p ∧
    8 ∉ rowsOfText p ∧
    11 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧ 24 ∈ rowsOfText p ∧
    25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧ 29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧
    ForcedRowsBut11 stage p := by
  have P := pin_of (ds := headBut [.os 1, pagePlace] 11) (ss := pinCode) rfl
  refine ⟨_, P.no, P.well, fun h => ?_, fun b n h => ?_, ?_⟩
  · rw [page_of P rfl] at h
    cases h
  · rw [(readable_of P.ok).declsOf] at h
    obtain ⟨d, hd, h⟩ := List.mem_map.mp h
    cases Option.some.inj h
    rcases hd with _ | ⟨_, _ | ⟨_, hd⟩⟩
    · refine ⟨Nat.succ_pos _, ?_, Nat.le_refl _, Nat.le_of_ble_eq_true rfl⟩
      unfold contractOf
      rw [P.os (n := 1) rfl]
      exact ⟨2 ^ 20, rfl⟩
    · obtain ⟨_, _, hd⟩ := List.mem_map.mp hd
      cases hd
  · pinned P

/-- A durable region with row 8, which rules every crash out, is refused. -/
theorem pin_8 : ∃ p, ¬ stage.accepts p ∧ WellFormedText p ∧ durableOfText p ≠ none ∧ 8 ∈ stage.rowsOf p ∧
    11 ∈ stage.rowsOf p := by
  have P := pin_of (ds := headBut [.os 1, pagePlace, .row 8] 0) (ss := pinCode) rfl
  refine ⟨_, P.no, P.well, fun h => ?_, P.has rfl, P.has rfl⟩
  rw [page_of P rfl] at h
  cases h

/-- A durable region the target cannot map is refused. -/
theorem pin_mappable : ∃ p, ¬ stage.accepts p ∧ WellFormedText p ∧ ¬ durableMappableS p := by
  have P := pin_of (ds := [.durable 0 0]) (ss := pinCode) rfl
  refine ⟨_, P.no, P.well, fun h => ?_⟩
  refine Nat.lt_irrefl 0 (h 0 0 ?_).1
  rw [(readable_of P.ok).declsOf]
  exact .head _

/-- A host contract the catalogue does not have is refused. -/
theorem pin_catalogue : ∃ p, ¬ stage.accepts p ∧ WellFormedText p ∧ (S.osCatalogue (osOfText p)).isNone := by
  have P := pin_of (ds := [.os 1000]) (ss := pinCode) rfl
  refine ⟨_, P.no, P.well, ?_⟩
  rw [P.os (n := 1000) rfl]
  rfl

end Gabbro.Core.Lang.M0a
