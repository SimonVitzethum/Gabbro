module

public import Core.Ast.Semantik.Elaborierung
public import Core.Beobachtung.SchrankenBeweise.Kosten.Restbudget

@[expose] public section

namespace Gabbro.Core.Beobachtung.Vorziel

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- Static targets of a forward-edge instruction, read from its own parameters.
    A conditional jump contributes both of its outlets. -/
def vorZiele (i : Nat) (b : Befehl) : List Nat :=
  match b with
  | .springe distance => [i + distance]
  | .springeWenn _ _ distance => [i + 1, i + distance]
  | .definiere _ _ _ _ skip _ _ _ => [i + skip]
  | .waehleVariante _ _ _ _ branches => branches.map (fun branch => i + branch.1)
  | _ => []

/-- Every forward target of a command at position `i` lies strictly behind it
    and inside the fragment. -/
def VorZielInnen (code : List Befehl) : Prop :=
  ∀ i b, code[i]? = some b → kostenTaktart b = .vorwaertskante →
    ∀ ziel ∈ vorZiele i b, i + 1 ≤ ziel ∧ ziel ≤ code.length

/-- Shifting the origin shifts every target by the same amount. -/
theorem vorZiele_shift (shift i : Nat) (b : Befehl) :
    vorZiele (shift + i) b = (vorZiele i b).map (fun z => shift + z) := by
  cases b with
  | waehleVariante source name labels cases branches =>
      simp only [vorZiele]
      induction branches with
      | nil => rfl
      | cons p rest ih =>
          simp only [List.map_cons]
          rw [ih]
          congr 1
          omega
  | _ => simp only [vorZiele, List.map_cons, List.map_nil, Nat.add_assoc]

/-- A command the cost discipline does not classify as a forward edge has no
    static forward target. -/
theorem vorZiele_nichtVor (b : Befehl) (hbk : kostenTaktart b ≠ .vorwaertskante) (i : Nat) :
    vorZiele i b = [] := by
  cases b <;> simp only [vorZiele]
  all_goals exact (hbk rfl).elim

theorem VorZielInnen.leer : VorZielInnen [] := by
  intro i b head art ziel member
  simp only [List.getElem?_nil] at head
  cases head

/-- A prefix keeps its targets; a suffix shifts them by the prefix length. -/
theorem VorZielInnen.append {L R : List Befehl} (hL : VorZielInnen L) (hR : VorZielInnen R) :
    VorZielInnen (L ++ R) := by
  intro i b head art ziel member
  by_cases hi : i < L.length
  · have hhead : L[i]? = some b := by simpa only [List.getElem?_append_left hi] using head
    have res := hL i b hhead art ziel member
    exact ⟨res.1, by simp only [List.length_append]; omega⟩
  · have hige : L.length ≤ i := Nat.le_of_not_gt hi
    let iR := i - L.length
    have hhead : R[iR]? = some b := by
      rw [List.getElem?_append_right hige] at head
      exact head
    rw [show i = L.length + iR by omega] at member
    rw [vorZiele_shift] at member
    obtain ⟨zielR, hzR, hzeq⟩ := List.mem_map.mp member
    have res := hR iR b hhead art zielR hzR
    have : ziel = L.length + zielR := by omega
    rw [this]
    constructor
    · omega
    · simp only [List.length_append]
      omega

/-- One command between a prefix and a suffix, with its targets bounded by an
    explicit obligation. -/
theorem VorZielInnen.drei (L : List Befehl) (b : Befehl) (R : List Befehl)
    (hL : VorZielInnen L) (hR : VorZielInnen R)
    (hB : ∀ z ∈ vorZiele L.length b, L.length + 1 ≤ z ∧ z ≤ L.length + 1 + R.length) :
    VorZielInnen (L ++ b :: R) := by
  intro i b' head art ziel member
  by_cases hi : i < L.length
  · have hhead : L[i]? = some b' := by simpa only [List.getElem?_append_left hi] using head
    have res := hL i b' hhead art ziel member
    exact ⟨res.1, by simp only [List.length_append, List.length_cons]; omega⟩
  · have hige : L.length ≤ i := Nat.le_of_not_gt hi
    by_cases hieq : i = L.length
    · subst i
      have hb : b' = b := by
        simp only [List.getElem?_append_right hige, Nat.sub_self,
          List.getElem?_cons_zero] at head
        exact Option.some.inj head.symm
      subst b'
      have res := hB ziel member
      exact ⟨res.1, by simp only [List.length_append, List.length_cons]; omega⟩
    · let iR := i - L.length - 1
      have hsub : i - L.length = iR + 1 := by omega
      have hhead : R[iR]? = some b' := by
        rw [List.getElem?_append_right hige] at head
        rw [hsub] at head
        simpa only [List.getElem?_cons_succ] using head
      rw [show i = (L.length + 1) + iR by omega] at member
      rw [vorZiele_shift] at member
      obtain ⟨zielR, hzR, hzeq⟩ := List.mem_map.mp member
      have res := hR iR b' hhead art zielR hzR
      have : ziel = (L.length + 1) + zielR := by omega
      rw [this]
      constructor
      · omega
      · simp only [List.length_append, List.length_cons]
        omega

/-- Appending a command that is not a forward edge cannot create a new target. -/
theorem VorZielInnen.append_nichtVor {L : List Befehl} {b : Befehl}
    (hL : VorZielInnen L) (hbk : kostenTaktart b ≠ .vorwaertskante) :
    VorZielInnen (L ++ [b]) := by
  have hB : ∀ z ∈ vorZiele L.length b,
      L.length + 1 ≤ z ∧ z ≤ L.length + 1 + ([] : List Befehl).length := by
    intro z hz
    rw [vorZiele_nichtVor b hbk] at hz
    cases hz
  exact VorZielInnen.drei L b [] hL VorZielInnen.leer hB

theorem VorZielInnen.einzel_nichtVor (b : Befehl) (hbk : kostenTaktart b ≠ .vorwaertskante) :
    VorZielInnen [b] := by
  simpa only [List.nil_append] using
    (VorZielInnen.append_nichtVor (L := []) (b := b) VorZielInnen.leer hbk)

theorem VorZielInnen.zwei_nichtVor (b₁ b₂ : Befehl)
    (h₁ : kostenTaktart b₁ ≠ .vorwaertskante) (h₂ : kostenTaktart b₂ ≠ .vorwaertskante) :
    VorZielInnen [b₁, b₂] :=
  VorZielInnen.append (VorZielInnen.einzel_nichtVor b₁ h₁)
    (VorZielInnen.einzel_nichtVor b₂ h₂)

theorem VorZielInnen.drei_nichtVor (b₁ b₂ b₃ : Befehl)
    (h₁ : kostenTaktart b₁ ≠ .vorwaertskante) (h₂ : kostenTaktart b₂ ≠ .vorwaertskante)
    (h₃ : kostenTaktart b₃ ≠ .vorwaertskante) : VorZielInnen [b₁, b₂, b₃] :=
  VorZielInnen.append (VorZielInnen.zwei_nichtVor b₁ b₂ h₁ h₂)
    (VorZielInnen.einzel_nichtVor b₃ h₃)

theorem blockEndeVorZielInnen (count : Nat) : VorZielInnen [.blockEnde count] :=
  VorZielInnen.einzel_nichtVor (.blockEnde count) (by simp only [kostenTaktart]; decide)

theorem setzePasszahlVorZielInnen (source place : Nat) : VorZielInnen [.setzePasszahl source place] :=
  VorZielInnen.einzel_nichtVor (.setzePasszahl source place) (by simp only [kostenTaktart]; decide)

theorem whileTestVorZielInnen (source exit : Nat) (handler : Identifier) :
    VorZielInnen [.whileTest source exit handler] :=
  VorZielInnen.einzel_nichtVor (.whileTest source exit handler) (by simp only [kostenTaktart]; decide)

theorem zurueckSprungVorZielInnen (distance : Nat) : VorZielInnen [.zurueckSprung distance] :=
  VorZielInnen.einzel_nichtVor (.zurueckSprung distance) (by simp only [kostenTaktart]; decide)

theorem forAnfangVorZielInnen (lower upper : Nat) (index : Ty .value) (skip : Nat)
    (shadowed missing : Bool) : VorZielInnen [.forAnfang lower upper index skip shadowed missing] :=
  VorZielInnen.einzel_nichtVor (.forAnfang lower upper index skip shadowed missing)
    (by simp only [kostenTaktart]; decide)

theorem forTestVorZielInnen (exit : Nat) (handler : Option Identifier) :
    VorZielInnen [.forTest exit handler] :=
  VorZielInnen.einzel_nichtVor (.forTest exit handler) (by simp only [kostenTaktart]; decide)

theorem forNaechsterVorZielInnen (back : Nat) (index : Ty .value) :
    VorZielInnen [.forNaechster back index] :=
  VorZielInnen.einzel_nichtVor (.forNaechster back index) (by simp only [kostenTaktart]; decide)

theorem signedLiteral_nichtVor (slot : Nat) (value : Int) :
    kostenTaktart (signedLiteral slot value) ≠ .vorwaertskante := by
  cases value <;> simp only [signedLiteral, kostenTaktart] <;> decide

mutual

theorem exprItemsVorZielInnen (slot : Nat) (tree : ExprItems scope types) :
    VorZielInnen (itemCode slot tree).code :=
  match tree with
  | .empty => VorZielInnen.leer
  | .next head tail => by
      simpa only [itemCode, Fragment.anhaengen] using
        (VorZielInnen.append (exprVorZielInnen slot head)
          (exprItemsVorZielInnen (slot + 1) tail))

theorem labeledItemsVorZielInnen (slot : Nat) (tree : LabeledItems scope labels types) :
    VorZielInnen (labeledCode slot tree).code :=
  match tree with
  | .empty => VorZielInnen.leer
  | .next _ head tail => by
      simpa only [labeledCode, Fragment.anhaengen] using
        (VorZielInnen.append (exprVorZielInnen slot head)
          (labeledItemsVorZielInnen (slot + 1) tail))

theorem casePayloadVorZielInnen (slot : Nat) (tree : CasePayload scope payload) :
    VorZielInnen (caseCode slot tree).code :=
  match tree with
  | .nullary _ => VorZielInnen.leer
  | .value expression => by
      simpa only [caseCode] using (exprVorZielInnen slot expression)

theorem argsCodeVorZielInnen (slot : Nat) (tree : List (TypedExpr scope)) :
    VorZielInnen (argsCode slot tree).code :=
  match tree with
  | [] => VorZielInnen.leer
  | value :: rest => by
      simpa only [argsCode, Fragment.anhaengen] using
        (VorZielInnen.append (exprVorZielInnen slot value.2)
          (argsCodeVorZielInnen (slot + 1) rest))

theorem exprVorZielInnen (slot : Nat) (tree : Expr scope type) :
    VorZielInnen (expr slot tree).code :=
  match tree with
  | .lit value => by
      simpa only [expr, Fragment.einzel] using
        (VorZielInnen.einzel_nichtVor (.literal slot value) (by simp only [kostenTaktart]; decide))
  | .trueLit => by
      simpa only [expr, Fragment.einzel] using
        (VorZielInnen.einzel_nichtVor (.wahrheitswert slot true) (by simp only [kostenTaktart]; decide))
  | .falseLit => by
      simpa only [expr, Fragment.einzel] using
        (VorZielInnen.einzel_nichtVor (.wahrheitswert slot false) (by simp only [kostenTaktart]; decide))
  | .variable ref _ _ => by
      simpa only [expr, Fragment.einzel] using
        (VorZielInnen.einzel_nichtVor (.lesen slot ref.index) (by simp only [kostenTaktart]; decide))
  | .negativeLit value => by
      simpa only [expr, Fragment.einzel] using
        (VorZielInnen.einzel_nichtVor (.negativ slot value) (by simp only [kostenTaktart]; decide))
  | .textLiteral decoded => by
      simpa only [expr, Fragment.einzel] using
        (VorZielInnen.einzel_nichtVor (.textLiteral slot decoded) (by simp only [kostenTaktart]; decide))
  | .binary op left right => by
      simpa only [expr, Fragment.anhaengen, Fragment.einzel, List.append_assoc] using
        (VorZielInnen.append_nichtVor
          (VorZielInnen.append (exprVorZielInnen slot left)
            (exprVorZielInnen (slot + 1) right)) (by simp only [kostenTaktart]; decide))
  | .div left right _ => by
      simpa only [expr, Fragment.anhaengen, Fragment.einzel, List.append_assoc] using
        (VorZielInnen.append_nichtVor
          (VorZielInnen.append (exprVorZielInnen slot left)
            (exprVorZielInnen (slot + 1) right)) (by simp only [kostenTaktart]; decide))
  | .compare op left right => by
      simpa only [expr, Fragment.anhaengen, Fragment.einzel, List.append_assoc] using
        (VorZielInnen.append_nichtVor
          (VorZielInnen.append (exprVorZielInnen slot left)
            (exprVorZielInnen (slot + 1) right)) (by simp only [kostenTaktart]; decide))
  | .neg operand => by
      simpa only [expr, Fragment.anhaengen, Fragment.einzel, List.append_assoc] using
        (VorZielInnen.append_nichtVor (exprVorZielInnen slot operand)
          (by simp only [kostenTaktart]; decide))
  | .not operand => by
      simpa only [expr, Fragment.anhaengen, Fragment.einzel, List.append_assoc] using
        (VorZielInnen.append_nichtVor (exprVorZielInnen slot operand)
          (by simp only [kostenTaktart]; decide))
  | .arrayValue items _ _ => by
      simpa only [expr, Fragment.anhaengen, Fragment.einzel, List.append_assoc] using
        (VorZielInnen.append_nichtVor (exprItemsVorZielInnen slot items)
          (by simp only [kostenTaktart]; decide))
  | .arrayIndex base index _ _ => by
      simpa only [expr, Fragment.anhaengen, Fragment.einzel, List.append_assoc] using
        (VorZielInnen.append_nichtVor
          (VorZielInnen.append (exprVorZielInnen slot base)
            (exprVorZielInnen (slot + 1) index)) (by simp only [kostenTaktart]; decide))
  | .tupleValue first second rest => by
      simpa only [expr, Fragment.anhaengen, Fragment.einzel, List.append_assoc] using
        (VorZielInnen.append_nichtVor
          (VorZielInnen.append (exprVorZielInnen slot first)
            (VorZielInnen.append (exprVorZielInnen (slot + 1) second)
              (exprItemsVorZielInnen (slot + 2) rest))) (by simp only [kostenTaktart]; decide))
  | .tupleField base index => by
      simpa only [expr, Fragment.anhaengen, Fragment.einzel, List.append_assoc] using
        (VorZielInnen.append_nichtVor (exprVorZielInnen slot base)
          (by simp only [kostenTaktart]; decide))
  | .recordValue _ args fields _ => by
      simpa only [expr, Fragment.anhaengen, Fragment.einzel, List.append_assoc] using
        (VorZielInnen.append_nichtVor (labeledItemsVorZielInnen slot args)
          (by simp only [kostenTaktart]; decide))
  | .recordField base _ _ _ => by
      simpa only [expr, Fragment.anhaengen, Fragment.einzel, List.append_assoc] using
        (VorZielInnen.append_nichtVor (exprVorZielInnen slot base)
          (by simp only [kostenTaktart]; decide))
  | .variantValue _ _ _ _ _ _ payload => by
      simpa only [expr, Fragment.anhaengen, Fragment.einzel, List.append_assoc] using
        (VorZielInnen.append_nichtVor (casePayloadVorZielInnen slot payload)
          (by simp only [kostenTaktart]; decide))
  | .textConcat left right => by
      simpa only [expr, Fragment.anhaengen, Fragment.einzel, List.append_assoc] using
        (VorZielInnen.append_nichtVor
          (VorZielInnen.append (exprVorZielInnen slot left)
            (exprVorZielInnen (slot + 1) right)) (by simp only [kostenTaktart]; decide))
  | .textIndex base offset => by
      simpa only [expr, Fragment.anhaengen, Fragment.einzel, List.append_assoc] using
        (VorZielInnen.append_nichtVor
          (VorZielInnen.append (exprVorZielInnen slot base)
            (exprVorZielInnen (slot + 1) offset)) (by simp only [kostenTaktart]; decide))
  | .substring base first last => by
      simpa only [expr, Fragment.anhaengen, Fragment.einzel, List.append_assoc] using
        (VorZielInnen.append_nichtVor
          (VorZielInnen.append
            (VorZielInnen.append (exprVorZielInnen slot base)
              (exprVorZielInnen (slot + 1) first))
            (exprVorZielInnen (slot + 2) last)) (by simp only [kostenTaktart]; decide))
  | .textLength base => by
      simpa only [expr, Fragment.anhaengen, Fragment.einzel, List.append_assoc] using
        (VorZielInnen.append_nichtVor (exprVorZielInnen slot base)
          (by simp only [kostenTaktart]; decide))
  | .optionIsSome ref _ _ => by
      simpa only [expr, Fragment.anhaengen, Fragment.einzel, List.append_assoc] using
        (VorZielInnen.append_nichtVor
          (VorZielInnen.einzel_nichtVor (.lesen slot ref.index)
            (by simp only [kostenTaktart]; decide)) (by simp only [kostenTaktart]; decide))
  | .logic op left right => by
      have hB : ∀ z ∈ vorZiele (expr slot left).code.length
          (.springeWenn slot op.skips ((expr slot right).code.length + 1)),
          (expr slot left).code.length + 1 ≤ z ∧
            z ≤ (expr slot left).code.length + 1 + (expr slot right).code.length := by
        intro z hz
        simp only [vorZiele, List.mem_cons, List.mem_nil_iff, or_false] at hz
        rcases hz with rfl | rfl <;> omega
      have hMid := VorZielInnen.drei (expr slot left).code
        (.springeWenn slot op.skips ((expr slot right).code.length + 1)) (expr slot right).code
        (exprVorZielInnen slot left) (exprVorZielInnen slot right) hB
      simpa only [expr, Fragment.anhaengen, Fragment.einzel, List.append_assoc,
        List.singleton_append] using hMid

theorem optionCodeVorZielInnen (slot : Nat) (tree : OptionInitializer scope count) :
    VorZielInnen (optionCode slot tree).code := by
  cases tree with
  | absent =>
      simpa only [optionCode, optionOperand, optionInstruction, Fragment.anhaengen,
        Fragment.einzel, Fragment.leer, List.nil_append] using
        (VorZielInnen.einzel_nichtVor
          (.baueVariante slot [] indexOptionLabels (indexOptionPayloads count)
            ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩) (by simp only [kostenTaktart]; decide))
  | present value _ =>
      simpa only [optionCode, optionOperand, optionInstruction, Fragment.anhaengen,
        Fragment.einzel, List.append_assoc] using
        (VorZielInnen.append_nichtVor (exprVorZielInnen slot value)
          (by simp only [kostenTaktart]; decide))

theorem accessCodeVorZielInnen (tree : Access before after) :
    VorZielInnen (accessCode tree).code := by
  cases tree with
  | load _ _ _ _ _ _ _ index _ =>
      simpa only [accessCode, Fragment.anhaengen, Fragment.einzel, List.append_assoc] using
        (VorZielInnen.append_nichtVor
          (VorZielInnen.append_nichtVor (exprVorZielInnen 0 index)
            (by simp only [kostenTaktart]; decide)) (by simp only [kostenTaktart]; decide))
  | store _ _ _ index value _ =>
      simpa only [accessCode, Fragment.anhaengen, Fragment.einzel, List.append_assoc] using
        (VorZielInnen.append_nichtVor
          (VorZielInnen.append (exprVorZielInnen 0 index) (exprVorZielInnen 1 value))
          (by simp only [kostenTaktart]; decide))
  | swap _ _ _ _ _ _ _ index value _ =>
      simpa only [accessCode, Fragment.anhaengen, Fragment.einzel, List.append_assoc] using
        (VorZielInnen.append_nichtVor
          (VorZielInnen.append_nichtVor
            (VorZielInnen.append (exprVorZielInnen 0 index) (exprVorZielInnen 1 value))
            (by simp only [kostenTaktart]; decide))
          (by simp only [kostenTaktart]; decide))
  | vergleicheTausche _ _ _ _ _ _ _ index expected neu _ =>
      simpa only [accessCode, Fragment.anhaengen, Fragment.einzel, List.append_assoc] using
        (VorZielInnen.append_nichtVor
          (VorZielInnen.append_nichtVor
            (VorZielInnen.append
              (VorZielInnen.append (exprVorZielInnen 0 index) (exprVorZielInnen 1 expected))
              (exprVorZielInnen 2 neu)) (by simp only [kostenTaktart]; decide))
          (by simp only [kostenTaktart]; decide))
  | holeUndAddiere _ _ _ _ _ _ _ index betrag _ =>
      simpa only [accessCode, Fragment.anhaengen, Fragment.einzel, List.append_assoc] using
        (VorZielInnen.append_nichtVor
          (VorZielInnen.append_nichtVor
            (VorZielInnen.append (exprVorZielInnen 0 index) (exprVorZielInnen 1 betrag))
            (by simp only [kostenTaktart]; decide))
          (by simp only [kostenTaktart]; decide))
  | erwarte _ _ _ _ _ _ _ index _ _ =>
      simpa only [accessCode, Fragment.anhaengen, Fragment.einzel, List.append_assoc] using
        (VorZielInnen.append_nichtVor
          (VorZielInnen.append_nichtVor (exprVorZielInnen 0 index)
            (by simp only [kostenTaktart]; decide)) (by simp only [kostenTaktart]; decide))
  | veroeffentliche _ _ _ index value _ =>
      simpa only [accessCode, Fragment.anhaengen, Fragment.einzel, List.append_assoc] using
        (VorZielInnen.append_nichtVor
          (VorZielInnen.append (exprVorZielInnen 0 index) (exprVorZielInnen 1 value))
          (by simp only [kostenTaktart]; decide))
  | zaun _ =>
      simpa only [accessCode, Fragment.anhaengen, Fragment.einzel, List.append_assoc] using
        (VorZielInnen.einzel_nichtVor _ (by simp only [kostenTaktart]; decide))

theorem narrowFailureVorZielInnen (tree : NarrowFailure result scope) :
    VorZielInnen (narrowFailureCode tree).code := by
  cases tree with
  | void _ =>
      simpa only [narrowFailureCode, Fragment.einzel] using
        (VorZielInnen.einzel_nichtVor .rueckVoid (by simp only [kostenTaktart]; decide))
  | value expected payload _ =>
      simpa only [narrowFailureCode, Fragment.anhaengen, Fragment.einzel,
        List.append_assoc] using
        (VorZielInnen.append_nichtVor (exprVorZielInnen 0 payload)
          (by simp only [kostenTaktart]; decide))

theorem narrowTestVorZielInnen (source : Nat) (lower upper : Int) (F : List Befehl)
    (hF : VorZielInnen F) : VorZielInnen (narrowTest source lower upper F.length ++ F) := by
  let pre : List Befehl := [.lesen 2 source, signedLiteral 1 lower, .vergleichen .le 1]
  let mid : List Befehl := [signedLiteral 1 upper, .vergleichen .lt 1]
  have hmidLen : mid.length = 2 := by simp only [mid, List.length_cons, List.length_nil]
  have hpre : VorZielInnen pre := by
    dsimp only [pre]
    exact VorZielInnen.drei_nichtVor (.lesen 2 source) (signedLiteral 1 lower)
      (.vergleichen .le 1) (by simp only [kostenTaktart]; decide) (signedLiteral_nichtVor 1 lower)
      (by simp only [kostenTaktart]; decide)
  have hmid : VorZielInnen mid := by
    dsimp only [mid]
    exact VorZielInnen.zwei_nichtVor (signedLiteral 1 upper) (.vergleichen .lt 1)
      (signedLiteral_nichtVor 1 upper) (by simp only [kostenTaktart]; decide)
  have hSpF := VorZielInnen.drei ([] : List Befehl) (.springe (F.length + 1)) F
    VorZielInnen.leer hF (by
      intro z hz
      simp only [vorZiele, List.mem_cons, List.mem_nil_iff, or_false] at hz
      subst z
      omega)
  have hBmid : ∀ z ∈ vorZiele mid.length (.springeWenn 1 true 2),
      mid.length + 1 ≤ z ∧ z ≤ mid.length + 1 + ([Befehl.springe (F.length + 1)] ++ F).length := by
    intro z hz
    simp only [vorZiele, List.mem_cons, List.mem_nil_iff, or_false] at hz
    rcases hz with rfl | rfl <;>
      simp only [List.length_append, List.length_cons, List.length_nil] <;> omega
  have hTail := VorZielInnen.drei mid (.springeWenn 1 true 2)
    ([Befehl.springe (F.length + 1)] ++ F) hmid hSpF hBmid
  have hB1 : ∀ z ∈ vorZiele pre.length (.springeWenn 1 false 5),
      pre.length + 1 ≤ z ∧ z ≤ pre.length + 1 +
        (mid ++ [Befehl.springeWenn 1 true 2] ++ [Befehl.springe (F.length + 1)] ++ F).length := by
    intro z hz
    simp only [vorZiele, List.mem_cons, List.mem_nil_iff, or_false] at hz
    rcases hz with rfl | rfl <;>
      simp only [List.length_append, List.length_cons, List.length_nil] <;> omega
  have hAll := VorZielInnen.drei pre (.springeWenn 1 false 5)
    (mid ++ [Befehl.springeWenn 1 true 2] ++ [Befehl.springe (F.length + 1)] ++ F) hpre hTail hB1
  simpa only [narrowTest, pre, mid, List.append_assoc, List.cons_append, List.nil_append,
    List.singleton_append] using hAll

theorem narrowCodeVorZielInnen {lo hi : Int} (source : Local scope (Ty.int lo hi))
    (lower upper : Int) (tree : NarrowFailure result scope) :
    VorZielInnen (narrowCode source lower upper tree).code := by
  let fallback := (narrowFailureCode tree).code
  have hChain : VorZielInnen (narrowTest source.index lower upper fallback.length ++ fallback) :=
    narrowTestVorZielInnen source.index lower upper fallback (narrowFailureVorZielInnen tree)
  have hBound : kostenTaktart (.bindeWert 2 (narrowBinding source lower upper).type false) ≠
      .vorwaertskante := by simp only [kostenTaktart]; decide
  have hAll := VorZielInnen.append_nichtVor hChain hBound
  simpa only [narrowCode, Fragment.anhaengen, Fragment.einzel, Fragment.leer,
    List.append_assoc, fallback] using hAll

termination_by structural tree
end

end Vorziel
