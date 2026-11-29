/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/BoundsErfuellbar.lean
  Subject:   the satisfiability witness for the internal numeric bounds statement:
             an in-bounds local read reachable in a conforming ideal run, with
             facts at every reachable numeric head.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.BoundsWitness
public import Core.Ziel.Korrektheit.NichtAkzeptierteEinheit
import Core.Ziel.Korrektheit.Beweise.BildGueltig
import Init.Omega
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog
open Gabbro.Core.Ziel.Korrektheit

/-- The elaborated witness unit on a platform. -/
def boundsEinheit (P : Plattform) : Einheit := einheitVon P boundsUnit

variable {P : Plattform}

/-- The boot status at the entry context. -/
theorem boundsStatusEntry (s : AussenStart) :
    ((I.startzustand (boundsEinheit P) s).2).status eintritt = .laeuft := rfl

/-- The boot status away from the entry context. -/
theorem boundsStatusOther (s : AussenStart) (c : Kontext) (hne : c ≠ eintritt) :
    ((I.startzustand (boundsEinheit P) s).2).status c = .ruht := by
  show (if c = eintritt then Status.laeuft else Status.ruht) = .ruht
  rw [if_neg hne]

/-- The boot dispatch runs the entry context on its assigned core. -/
theorem boundsDispatch (s : AussenStart) (k : Nat) (assigned : s.assignment 0 = some k) :
    (((I.startzustand (boundsEinheit P) s).2).kerne k).laeuft = some eintritt := by
  show (if some k = s.assignment 0 then some eintritt else none) = some eintritt
  rw [assigned]
  exact if_pos rfl

/-- The witness hardware is conformant. -/
theorem boundsKonformHw (h : Katalog.Umgebung) (s : AussenStart) (zul : (boundsEinheit P).ZulStart h s)
    (k : Nat) (assigned : s.assignment 0 = some k) :
    (txtHw h k).konform (boundsEinheit P).katalog h := by
  unfold HwLauf.konform
  refine ⟨rfl, fun i => ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro core hc
    cases hc
    exact (zul.2.2.2.1 0 k assigned).2
  · intro core hc
    cases hc
  · intro signal mem
    exact (List.not_mem_nil mem).elim
  · intro e hd
    cases hd
  · intro hmed
    rcases hmed with hmed | hcrash
    · cases hmed
    · cases hcrash

/-- The prefix states of the witness run. -/
def sBounds0 (P : Plattform) (s : AussenStart) : Zustand :=
  (I.startzustand (boundsEinheit P) s).2

def sBounds1 (P : Plattform) (s : AussenStart) : Zustand :=
  (Befehl.literal 0 0).nach eintritt (sBounds0 P s)

def sBounds2 (P : Plattform) (s : AussenStart) : Zustand :=
  (Befehl.bindeWert 0 (.int 0 0) true).nach eintritt (sBounds1 P s)

/-- The only numeric instruction of the witness code sits at position two. -/
theorem boundsLesenPc {pc : Nat} (h : boundsCode[pc]? = some (.lesen 0 0)) : pc = 2 := by
  have hlt : pc < 6 := (List.getElem?_eq_some_iff.mp h).1
  rw [boundsUnit_code] at h
  interval_cases hpc : pc <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ] at h <;> cases h <;> rfl

/-- At every reachable head of every ideal run, the static facts describe the operands. -/
theorem boundsFactsAtHeads : NumericFactsAtHeads (fragment Ast.Category.unit boundsUnit) boundsFacts := by
  intro platform run hrun cut c b s head required
  have hget : boundsCode[((run.zeit.zustand cut.val).lokal c).pc]? = some b := by
    simpa only [boundsCode] using kopf_position head
  have hmem : b ∈ boundsCode := by
    simpa only [boundsCode] using kopf_mem head
  rw [boundsUnit_code] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [requiresNumericFacts, numericOperandDecoder, Option.isSome,
      Bool.false_eq_true, reduceCtorEq] at required
  have hpc : ((run.zeit.zustand cut.val).lokal c).pc = 2 := boundsLesenPc hget
  have hlen := boundsLokale platform run hrun cut.val c
  rw [hpc, boundsBinds] at hlen
  refine ⟨[.index (Interval.point 0) (Interval.point (boundsBootCount + 1))],
    [Span.index 0 ((run.zeit.zustand cut.val).lokal c).lokale.length], ?_, ?_, ?_⟩
  · rw [boundsFacts, if_pos hpc]
  · rfl
  · refine List.Forall₂.cons ?_ List.Forall₂.nil
    unfold NumericFact.Describes Span.index Interval.point Interval.Contains
    refine ⟨0, ((run.zeit.zustand cut.val).lokal c).lokale.length, rfl,
      ⟨le_rfl, le_rfl⟩, ?_⟩
    rw [hlen]
    exact ⟨le_rfl, le_rfl⟩

/-- A conforming ideal run of the witness reaches the local read at cut two. -/
theorem boundsRunBeweis :
    ∃ (platform : Plattform) (run : I.Lauf ((fragment Ast.Category.unit boundsUnit).einheit platform))
      (cut : I.Schnitt ((fragment Ast.Category.unit boundsUnit).einheit platform) run) (c : Kontext) (b : Befehl),
      I.Laeufe ((fragment Ast.Category.unit boundsUnit).einheit platform) run ∧
      kopf boundsCode (run.zeit.zustand cut.val) c = some b ∧ requiresNumericFacts b = true := by
  let P : Plattform := .x86_64
  obtain ⟨h, hwF, hardwareH, fairH⟩ :=
    katalog_nichtLeer (boundsEinheit P).katalog (Plattform.katalog_wohlgeformt P)
  have imageH : (boundsEinheit P).bild.gueltig (boundsEinheit P).katalog.plattform.ziel :=
    bildGueltig_einheitVon P boundsUnit
  obtain ⟨s, zul⟩ := zulStart_erfuellbar hardwareH imageH
  obtain ⟨k, assigned⟩ := zul.2.2.1 0 (Nat.zero_lt_succ _)
  obtain ⟨zeit, init⟩ := Zeitlauf.existiert
    (I.Schritt (boundsEinheit P).einrichtung (boundsEinheit P).system (boundsEinheit P).katalog (txtHw h k))
    (I.startzustand (boundsEinheit P) s).2
  have pauseOk : ∀ t z,
      KeinSchritt (I.Schritt (boundsEinheit P).einrichtung (boundsEinheit P).system
        (boundsEinheit P).katalog (txtHw h k)) t z →
      ¬ AbsturzAngeboten (boundsEinheit P).katalog (txtHw h k) t :=
    fun t z _ offer => Bool.false_ne_true offer.2
  let ρ : I.Lauf (boundsEinheit P) :=
    ⟨s, h, txtHw h k, zeit.erlaubePausen pauseOk, fun _ => none⟩
  have hρ : I.Laeufe (boundsEinheit P) ρ :=
    ⟨hardwareH, boundsKonformHw h s zul k assigned, zul, init,
      zeit.erlaubePausen_maximal pauseOk _ (fun _ => rfl), (fun _ _ h => nomatch h), rfl⟩
  have baseL : (ρ.zeit.zustand 0).lokal = (sBounds0 P s).lokal := by
    have e : ρ.zeit.zustand 0 = (I.startzustand (boundsEinheit P) s).2 := init
    rw [e]
    rfl
  have baseS : (ρ.zeit.zustand 0).status = (sBounds0 P s).status := by
    have e : ρ.zeit.zustand 0 = (I.startzustand (boundsEinheit P) s).2 := init
    rw [e]
    rfl
  have baseK : (ρ.zeit.zustand 0).kerne = (sBounds0 P s).kerne := by
    have e : ρ.zeit.zustand 0 = (I.startzustand (boundsEinheit P) s).2 := init
    rw [e]
    rfl
  have baseF : (ρ.zeit.zustand 0).fragen = (sBounds0 P s).fragen := by
    have e : ρ.zeit.zustand 0 = (I.startzustand (boundsEinheit P) s).2 := init
    rw [e]
    rfl
  have baseR : Zustand.regionLive (ρ.zeit.zustand 0) = Zustand.regionLive (sBounds0 P s) := by
    have e : ρ.zeit.zustand 0 = (I.startzustand (boundsEinheit P) s).2 := init
    rw [e]
    rfl
  have hwCrash : ∀ t, (ρ.hw.angebot t).crash = false := fun t => rfl
  have hwCore : ∀ t, (ρ.hw.angebot t).core = some k := fun t => rfl
  have hwInt : ∀ t, (ρ.hw.angebot t).interrupt = fun _ => false := fun t => rfl
  have hwInts : ∀ i, (ρ.hw.angebot i).interrupts = [] := fun i => rfl
  have hwDel : ∀ t, (ρ.hw.angebot t).delivery = fun _ => false := fun t => rfl
  have hwFrei : ∀ t, ρ.belegt t = none := fun t => rfl
  have hStPre : ∀ (sPre : Zustand) (c : Kontext), c ≠ eintritt →
      sPre.status = ((I.startzustand (boundsEinheit P) s).2).status → sPre.status c = .ruht := by
    intro sPre c hne heq
    rw [heq]
    exact boundsStatusOther s c hne
  have readyAt : ∀ (sPre : Zustand) (t : Nat),
      sPre.kerne = ((I.startzustand (boundsEinheit P) s).2).kerne →
      sPre.status = ((I.startzustand (boundsEinheit P) s).2).status →
      KannSchreiten ρ.hw t eintritt sPre := by
    intro sPre t hK hS
    refine ⟨k, hwCore t, ?_, ?_⟩
    · rw [hK]
      exact boundsDispatch s k assigned
    · rw [hS]
      exact boundsStatusEntry s
  have st0 := fragmentForceStep (fragment Ast.Category.unit boundsUnit) P ρ hρ 0 k
    (.literal 0 0) (sBounds0 P s)
    (hwCrash 0) (hwCore 0) (hwInt 0) hwInts (hwDel 0) (hwFrei 0)
    baseL baseS baseK baseF baseR
    (by change kopf boundsCode _ _ = _; rw [boundsUnit_code]; rfl)
    (by simp only [Befehl.klasse]; exact Or.inl rfl) (readyAt _ _ rfl rfl) (fun c hne => hStPre _ c hne rfl) (by rfl)
  have st1 := fragmentForceStep (fragment Ast.Category.unit boundsUnit) P ρ hρ 1 k
    (.bindeWert 0 (.int 0 0) true) (sBounds1 P s)
    (hwCrash 1) (hwCore 1) (hwInt 1) hwInts (hwDel 1) (hwFrei 1)
    st0.2.1 st0.2.2.1 st0.2.2.2.1 st0.2.2.2.2.1 st0.2.2.2.2.2
    (by change kopf boundsCode _ _ = _; rw [boundsUnit_code]; rfl)
    (by simp only [Befehl.klasse]; exact Or.inl rfl) (readyAt _ _ rfl rfl) (fun c hne => hStPre _ c hne rfl) (by rfl)
  have hEqL2 : (ρ.zeit.zustand 2).lokal = (sBounds2 P s).lokal := st1.2.1
  have hEqS2 : (ρ.zeit.zustand 2).status = (sBounds2 P s).status := st1.2.2.1
  have hHead2 : kopf boundsCode (sBounds2 P s) eintritt = some (.lesen 0 0) := by
    rw [boundsUnit_code]
    rfl
  have head2 : kopf boundsCode (ρ.zeit.zustand 2) eintritt = some (.lesen 0 0) := by
    simp only [kopf, hEqS2, hEqL2]
    exact hHead2
  obtain ⟨ev1, hspur1⟩ := st1.1
  exact ⟨P, ρ, ⟨2, Or.inr ⟨1, ev1, rfl, hspur1⟩⟩, eintritt, .lesen 0 0, hρ, head2, rfl⟩

/-- The pinned internal-numeric-bounds satisfiability statement holds. -/
theorem internalNumericBoundsErfuellbar : InternalNumericBoundsErfuellbarAussage := by
  obtain ⟨P, ρ, cut, c, b, hρ, head, required⟩ := boundsRunBeweis
  exact ⟨boundsUnit, boundsFacts, P, ρ, cut, c, b,
    boundsFactsAtHeads, boundsCheck, hρ, head, required⟩

end Gabbro.Core.Ast.InternalState
