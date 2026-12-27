module

public import Core.Lang.M0a.Proofs.NonVacuous.Steer.Answers
public import Core.Lang.M0a.Proofs.NonVacuous.Steer.Stores

/-
  One text whose image has an instruction of every kind the steered runs need. It has a party outside, no time, no
  memory, a lock that may not be held, a protocol without a message, a durable word that has to stay zero and no
  channel, so the checker refuses it, and each leg of the list of a run on S that needs no other form fails in a run of
  its image (`driven_runs`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

/-- What the text declares. -/
def steerDecls : List DeclLine :=
  [.outside 1 0, .budget 0 0, .memLimit 0 0, .holdLimit 1 0, .protocol 0 [], .durable 1 1, .recover [.eq 1 0]]

/-- What it does. -/
def steerTree : KCode :=
  .atom (.more (.lock 1 1) rfl) <| .atom (.more (.unlock 1) rfl) <| .atom (.more (.share 5 6) rfl) <|
    .atom (.assert 3) <| .atom (.allocS 3 4 5) <| .atom (.store 3 4 5) .done

theorem steer_named : namedOk steerDecls steerTree = true := rfl

/-- The text, as far as its runs need it. -/
structure Steered (p : String) : Prop where
  well : WellFormedText p
  reads : ∃ n, Reads p steerDecls n
  code : srules.code p = KCode.whole.image steerTree
  alone : entriesOfText p = []

theorem steered : Steered (namedText steerDecls steerTree steer_named) :=
  ⟨named_well _, ⟨_, named_reads _⟩, named_code _, named_entries _⟩

namespace Steered

variable {p : String} (T : Steered p)

include T

theorem lines : declLines p = steerDecls := T.reads.choose_spec.declLines

theorem rows : rowsOfText p = [29, 30] := by
  unfold rowsOfText
  rw [T.lines]
  rfl

theorem driven : Driven p := by
  refine ⟨T.well, loose_ok stage T.rows ?_, ?_⟩
  · rw [show stage.srules.code p = _ from T.code]
    exact Nat.le_of_ble_eq_true rfl
  · show (Decl.ofText p).faults = none
    unfold Decl.ofText
    dsimp only
    rw [T.lines]
    rfl

/-- The instruction at an address, with its mark. -/
theorem at_line {a : Nat} {i : S.SInstr} {o : Option S.SOp} (ha : (KCode.whole.image steerTree)[a]? = some (i, o)) :
    (stage.simage p).code a = some i ∧ (stage.simage p).ann a = o := by
  obtain ⟨h1, h2⟩ := image_of T.code a
  rw [ha] at h1 h2
  exact ⟨h1, h2⟩

theorem mark {a w : Nat} {d : S.GReg} {o : S.SOp} (na : a < 2 ^ 64)
    (ha : (KCode.whole.image steerTree)[a]? = some (.movRI d w, some o))
    (he : (S.SInstr.movRI d w).encodable = true) : AtMark (stage.simage p) a o :=
  ⟨⟨d, w, (T.at_line ha).1, he⟩, (T.at_line ha).2, na⟩

theorem starts : (stage.simage p).decl.ctxOf (0, 0) = some 0 := by
  show srules.ctxOf p (familiesOfText p) (0, 0) = _
  rw [S.Rules.ctxOf, List.map_eq_nil_iff.mp T.alone]
  rfl

theorem no_other : (stage.simage p).decl.ctxOf (1, 0) = none := by
  show srules.ctxOf p (familiesOfText p) (1, 0) = _
  rw [S.Rules.ctxOf, List.map_eq_nil_iff.mp T.alone]
  rfl

theorem domain : (stage.simage p).decl.domain0 0 = 0 := by
  show domainsOfText p 0 = 0
  unfold domainsOfText
  rw [T.lines, headOfText, List.map_eq_nil_iff.mp T.alone]
  rfl

local macro "declared" : tactic =>
  `(tactic| (unfold Decl.ofText; dsimp only; rw [T.lines]; rfl))

theorem budget : (stage.simage p).decl.budget 0 = some 0 := by
  show (Decl.ofText p).budget 0 = _
  declared

theorem memory : (stage.simage p).decl.memLimit 0 = some 0 := by
  show (Decl.ofText p).memLimit 0 = _
  declared

theorem hold : (stage.simage p).decl.holdLimit 1 = some 0 := by
  show (Decl.ofText p).holdLimit 1 = _
  declared

theorem protocol : (stage.simage p).decl.protocol 0 = some [] := by
  show (Decl.ofText p).protocol 0 = _
  declared

theorem channel : (stage.simage p).decl.channel 0 = none := by
  show channelOfText p 0 = _
  unfold channelOfText
  rw [T.lines]
  rfl

omit T in
theorem party_of {c : Nat} (hc : c < 2 ^ 64) (h : (Decl.ofText p).outside c = true) :
    (stage.simage p).decl.outside c = true := by
  show ((Decl.ofText p).outside c && decide (c < 2 ^ 64)) = true
  exact Bool.and_eq_true_iff.mpr ⟨h, decide_eq_true hc⟩

theorem party : (stage.simage p).decl.outside 1 = true := by
  refine party_of (small_word (Nat.le_of_ble_eq_true rfl)) ?_
  declared

theorem durable : durableOfText p = some (1, 1) := by
  unfold durableOfText
  rw [T.lines]
  rfl

theorem kept : (textHost p).persistent 8 = true := by
  show (match durableOfText p with
    | some (b, n) => decide (8 * b ≤ 8 ∧ 8 < 8 * b + 8 * n)
    | none => false) = true
  rw [T.durable]
  rfl

theorem not_kept : ¬ S.InDurable (stage.simage p) 0 := by
  rintro ⟨b, n, h, h1, -⟩
  rw [show (stage.simage p).decl.durable = _ from T.durable] at h
  cases h
  exact absurd h1 (by omega)

theorem recovers : (stage.simage p).decl.recover (S.setByte (fun _ => 0) 8 1) = false := by
  show (Decl.ofText p).recover _ = false
  unfold Decl.ofText
  dsimp only
  rw [T.durable, T.lines]
  rfl

end Steered

/-- The legs of the list of a run on S that need no other form. -/
theorem driven_runs {p : String} (T : Steered p) : ∀ j ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 16, 17, 18, 19, 20, 22,
    23, 25, 26, 27, 28], SRefuted j := by
  have L := T.driven
  have near : ∀ {a}, a ≤ 100 → a < 2 ^ 64 := fun h =>
    Nat.lt_of_lt_of_le (Nat.lt_succ_of_le h) (Nat.le_trans (Nat.le_of_ble_eq_true rfl : 101 ≤ 2 ^ 7)
      (Nat.pow_le_pow_right (Nat.succ_pos 1) (by omega)))
  have get := T.mark (a := 25) (near (by omega)) rfl rfl
  have give := T.mark (a := 31) (near (by omega)) rfl rfl
  have clause := T.mark (a := 33) (near (by omega)) rfl rfl
  have new := T.mark (a := 57) (near (by omega)) rfl rfl
  have call := (T.at_line (a := 43) rfl).1
  have rel : AtLocked (stage.simage p) 28 (.release 1) :=
    ⟨⟨_, _, _, (T.at_line (a := 28) rfl).1, rfl⟩, (T.at_line (a := 28) rfl).2, near (by omega)⟩
  have load : AtLoad (stage.simage p) 34 .rbp := ⟨⟨_, (T.at_line (a := 34) rfl).1⟩, (T.at_line (a := 34) rfl).2,
    near (by omega)⟩
  have store : AtStore (stage.simage p) 68 .rax .rcx := ⟨(T.at_line (a := 68) rfl).1, near (by omega)⟩
  have none : (stage.simage p).code 100 = none := by rw [(image_of T.code 100).1]; rfl
  have n4 := near (a := 43) (by omega)
  have n1 := near (a := 100) (Nat.le_refl _)
  refine List.forall_mem_cons.mpr ⟨steer_memSafe L, List.forall_mem_cons.mpr ⟨steer_disjoint L new,
    List.forall_mem_cons.mpr ⟨steer_raceFree L load T.party, List.forall_mem_cons.mpr ⟨steer_lockDiscipline L rel,
    List.forall_mem_cons.mpr ⟨steer_lockExclusive L get, List.forall_mem_cons.mpr ⟨steer_confined L give,
    List.forall_mem_cons.mpr ⟨steer_noLeak L get none n1, List.forall_mem_cons.mpr ⟨steer_erasure L store none n1
      T.not_kept,
    List.forall_mem_cons.mpr ⟨steer_memoryWithin L new T.starts T.domain T.memory,
    List.forall_mem_cons.mpr ⟨steer_noDownFlow L n4 (fun _ _ h => ?_) (fun _ _ h => ?_),
    List.forall_mem_cons.mpr ⟨steer_clausesKept L clause, List.forall_mem_cons.mpr ⟨steer_cryptoHygiene L,
    List.forall_mem_cons.mpr ⟨steer_budgetsMet L clause nofun T.starts T.domain T.budget,
    List.forall_mem_cons.mpr ⟨steer_holdWithin L get T.starts T.domain T.hold,
    List.forall_mem_cons.mpr ⟨steer_crashConsistent L T.kept T.recovers,
    List.forall_mem_cons.mpr ⟨steer_protocolsKept L n4 call T.protocol,
    List.forall_mem_cons.mpr ⟨steer_reachKept L n4 call T.channel,
    List.forall_mem_cons.mpr ⟨steer_oncePerStart L n4 call,
    List.forall_mem_cons.mpr ⟨steer_ctxKnown L n4 call (near (a := 1) (by omega)) T.no_other,
    List.forall_mem_cons.mpr ⟨steer_storesWithinLabel L new (T.at_line (a := 57) rfl).1 store,
    List.forall_mem_cons.mpr ⟨steer_answersCurrent L n4 call, List.forall_mem_cons.mpr ⟨steer_typed L load,
    List.forall_mem_cons.mpr ⟨steer_sharedMarked L load T.party, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · rw [call] at h
    cases h
  · rw [call] at h
    cases h

end Gabbro.Core.Lang.M0a
