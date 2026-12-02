/-
  File:      core/Core/Ast/Aggregate/Carrier/SlotBelege.lean
  Subject:   EXHIBITS FOR SLOTS, FRAMES AND SCOPES (PERFECT-MODEL §8.3 item 10, §8.4).

  The `_erfuellbar` side (the discipline is satisfiable: free, reallocate and reuse a slot
  cell with a memory-safe image) and the `_nichtTrivial` side (the model exhibits the stale
  use too — only the checker excludes it), at `Ref` level over `SlotZellen` traces and at
  machine level over `Speichersicher` runs built with `Laufkonstruktion`.
-/
module

public import Core.Ast.Aggregate.Carrier.SlotObjekte
public import Core.Ast.Aggregate.Carrier.SlotVorgang
public import Mathlib.Tactic.IntervalCases
public import Core.Sicherheit.Laufkonstruktion
public import Core.Sicherheit.Praefix
public import Core.Maschine.Zeitlauf
public import Core.Ast.Semantik.Elaborierung
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Eintritt.Laderumgebung

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Gabbro.Core.Ref
open Gabbro.Core.Sicherheit
open Gabbro.Core.Sicherheit.Laufkonstruktion
open Gabbro.Core.Maschine

/-- Object `100` backs the demo slot. -/
def demoObj : Nat := 100

/-- Handles of generation `0` and `1` for slot `0` of carrier `0`. -/
def demoH0 : SlotHandle := ⟨0, 0, 0⟩
def demoH1 : SlotHandle := ⟨0, 0, 1⟩

def demoCap0 : Cap := { loc := demoObj, gen := 0, write := true }
def demoCap1 : Cap := { loc := demoObj, gen := 1, write := true }

def demoCell0 : Cell :=
  { size := 1, owner := 0, gen := 0, label := 0, kind := .data, purpose := 0, state := .live, layout := SlotWortLayout, exec := false }
def demoCellF : Cell :=
  { size := 1, owner := 0, gen := 0, label := 0, kind := .data, purpose := 0, state := .freed, layout := SlotWortLayout, exec := false }
def demoCell1 : Cell :=
  { size := 1, owner := 0, gen := 1, label := 0, kind := .data, purpose := 0, state := .live, layout := SlotWortLayout, exec := false }

/-- A concrete read event at the demo object. -/
def demoLesen : Event := ⟨0, .read, demoObj, .na, 0, none, 1, 0⟩

def imgA0 : Step := .alloc 0 demoObj 1 0 .data 0 0 SlotWortLayout false
def imgR0 : Step := .access 0 demoCap0 demoLesen none 0
def imgF0 : Step := .free 0 demoCap0 0
def imgA1 : Step := .alloc 0 demoObj 1 0 .data 0 0 SlotWortLayout false
def imgR1 : Step := .access 0 demoCap1 demoLesen none 0

/-- Open demo carrier. -/
def demoStand : SlotStand :=
  ⟨0, ⟨0, 0, true, [], []⟩, fun _ => 0, fun _ => false⟩

/-- Allocate slot `0`, read it, free it. -/
def demoSpurA : List SlotEreignis :=
  [.alloc 0 demoObj 0, .zugriff 0 demoH0 demoObj demoLesen 0, .free 0 demoH0 demoObj 0]

/-- After the invisible counter reset: reallocate slot `0` (fresh generation) and read it. -/
def demoSpurB : List SlotEreignis :=
  [.alloc 0 demoObj 0, .zugriff 0 demoH1 demoObj demoLesen 0]

def stA : SlotStand :=
  { demoStand with arena := ⟨0, 1, true, [], []⟩, gen := Function.update (fun _ => 0) 0 1, lebend := Function.update (Function.update (fun _ => false) 0 true) 0 false }

def stR : SlotStand := stA.beendeReset

def stB : SlotStand :=
  { stR with arena := ⟨0, 1, true, [], []⟩, gen := Function.update (Function.update (fun _ => 0) 0 1) 0 2, lebend := Function.update (fun _ => false) 0 true }

theorem laufA : demoStand.lauf demoSpurA = some (stA, [imgA0, imgR0, imgF0]) := rfl

theorem laufB : stR.lauf demoSpurB = some (stB, [imgA1, imgR1]) := rfl

def s0 : State := State.empty fun _ => 0
def s1 : State := Step.apply s0 imgA0
def s2 : State := Step.apply s1 imgR0
def s3 : State := Step.apply s2 imgF0
def s4 : State := Step.apply s3 imgA1

theorem hc1 : s1.cells demoObj = some demoCell0 := rfl

theorem hm1 : demoCap0 ∈ s1.held 0 := by
  show demoCap0 ∈ demoCap0 :: s0.held 0
  exact List.mem_cons_self

theorem hc2 : s2.cells demoObj = some demoCell0 := rfl

theorem hm2 : demoCap0 ∈ s2.held 0 := by
  show demoCap0 ∈ demoCap0 :: s0.held 0
  exact List.mem_cons_self

theorem hc3 : s3.cells demoObj = some demoCellF := rfl

theorem hm3 : demoCap0 ∈ s3.held 0 := by
  show demoCap0 ∈ demoCap0 :: s0.held 0
  exact List.mem_cons_self

theorem hm4 : demoCap1 ∈ s4.held 0 := by
  show demoCap1 ∈ demoCap1 :: s3.held 0
  exact List.mem_cons_self

theorem hc4 : s4.cells demoObj = some demoCell1 := rfl

theorem eSafe0 : memorySafeAt s0 imgA0 := by
  simp only [imgA0, memorySafeAt]
  refine ⟨?_, ?_⟩
  · intro b cell hcell hne
    have hempty : s0.cells b = none := rfl
    rw [hempty] at hcell
    cases hcell
  · intro off ty w hlay
    have hlay' : (if off = (0 : Nat) then (some (0, 1) : Option (Nat × Nat)) else none) = some (ty, w) := hlay
    split at hlay'
    · next heq =>
      cases hlay'
      subst heq
      omega
    · next _ =>
      cases hlay'

theorem eSafe1 : memorySafeAt s1 imgR0 := by
  have hle' : (demoCap0).loc ≤ demoLesen.loc := Nat.le_refl _
  have hlt' : demoLesen.loc < (demoCap0).loc + demoCell0.size := Nat.lt_succ_self _
  have himp' : demoLesen.kind.writes = true → (demoCap0).write = true := fun _ => rfl
  have hgen' : demoCap0.gen = demoCell0.gen := rfl
  have hlive' : demoCell0.state = CellState.live := rfl
  have hlayMatch : demoCell0.layout (demoLesen.loc - demoCap0.loc) = some (demoLesen.ty, demoLesen.width) := rfl
  have hexecOff : demoLesen.kind.writes = true → demoCell0.exec = false := fun _ => rfl
  exact ⟨⟨hm1, demoCell0, hc1, hlive', hgen'⟩, demoCell0, hc1, hle', hlt', himp', hlayMatch, hexecOff⟩

theorem eSafe2 : memorySafeAt s2 imgF0 := by
  have hgen' : demoCap0.gen = demoCell0.gen := rfl
  have hlive' : demoCell0.state = CellState.live := rfl
  exact ⟨⟨hm2, demoCell0, hc2, hlive', hgen'⟩, rfl⟩

theorem eSafe3 : memorySafeAt s3 imgA1 := by
  simp only [imgA1, memorySafeAt]
  refine ⟨?_, ?_⟩
  · intro b cell hcell hne
    by_cases heq : b = demoObj
    · subst heq
      have hceq : cell = demoCellF := Option.some.inj (hcell.symm.trans hc3)
      subst hceq
      exact (hne rfl).elim
    · have e3 : s3.cells b = (if b = demoObj then (s2.cells demoObj).map (fun cell => { cell with state := CellState.freed }) else s2.cells b) := rfl
      rw [e3, if_neg heq] at hcell
      have e2 : s2.cells b = s1.cells b := rfl
      rw [e2] at hcell
      have e1 : s1.cells b = (if b = demoObj then some demoCell0 else none) := rfl
      rw [e1, if_neg heq] at hcell
      cases hcell
  · intro off ty w hlay
    have hlay' : (if off = (0 : Nat) then (some (0, 1) : Option (Nat × Nat)) else none) = some (ty, w) := hlay
    split at hlay'
    · next heq =>
      cases hlay'
      subst heq
      omega
    · next _ =>
      cases hlay'

theorem eSafe4 : memorySafeAt s4 imgR1 := by
  have hle' : (demoCap1).loc ≤ demoLesen.loc := Nat.le_refl _
  have hlt' : demoLesen.loc < (demoCap1).loc + demoCell1.size := Nat.lt_succ_self _
  have himp' : demoLesen.kind.writes = true → (demoCap1).write = true := fun _ => rfl
  have hgen' : demoCap1.gen = demoCell1.gen := rfl
  have hlive' : demoCell1.state = CellState.live := rfl
  have hlayMatch : demoCell1.layout (demoLesen.loc - demoCap1.loc) = some (demoLesen.ty, demoLesen.width) := rfl
  have hexecOff : demoLesen.kind.writes = true → demoCell1.exec = false := fun _ => rfl
  exact ⟨⟨hm4, demoCell1, hc4, hlive', hgen'⟩, demoCell1, hc4, hle', hlt', himp', hlayMatch, hexecOff⟩

/-- Jointly satisfiable: free slot `0`, reallocate it after the counter reset and reuse the
    cell — every image step is memory-safe. -/
theorem slotFreiNeu_erfuellbar :
    ∃ (s : State) (rs : List Step),
      demoStand.lauf demoSpurA = some (stA, [imgA0, imgR0, imgF0]) ∧
      (stA.beendeReset).lauf demoSpurB = some (stB, [imgA1, imgR1]) ∧
      MemorySafe s [imgA0, imgR0, imgF0, imgA1, imgR1] := by
  refine ⟨s0, [imgA0, imgR0, imgF0, imgA1, imgR1], rfl, rfl, ?_⟩
  intro k st hk
  by_cases hk5 : k < 5
  · interval_cases k
    · have hst : st = imgA0 := by
        simp only [List.getElem?_cons_zero] at hk
        exact (Option.some.inj hk).symm
      subst hst
      have t0 : ([imgA0, imgR0, imgF0, imgA1, imgR1] : List Step).take 0 = [] := rfl
      rw [t0]
      show memorySafeAt s0 imgA0
      exact eSafe0
    · have hst : st = imgR0 := by
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hk
        exact (Option.some.inj hk).symm
      subst hst
      have t1 : ([imgA0, imgR0, imgF0, imgA1, imgR1] : List Step).take 1 = [imgA0] := rfl
      rw [t1]
      show memorySafeAt s1 imgR0
      exact eSafe1
    · have hst : st = imgF0 := by
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hk
        exact (Option.some.inj hk).symm
      subst hst
      have t2 : ([imgA0, imgR0, imgF0, imgA1, imgR1] : List Step).take 2 =
          [imgA0, imgR0] := rfl
      rw [t2]
      show memorySafeAt s2 imgF0
      exact eSafe2
    · have hst : st = imgA1 := by
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hk
        exact (Option.some.inj hk).symm
      subst hst
      have t3 : ([imgA0, imgR0, imgF0, imgA1, imgR1] : List Step).take 3 =
          [imgA0, imgR0, imgF0] := rfl
      rw [t3]
      show memorySafeAt s3 imgA1
      exact eSafe3
    · have hst : st = imgR1 := by
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hk
        exact (Option.some.inj hk).symm
      subst hst
      have t4 : ([imgA0, imgR0, imgF0, imgA1, imgR1] : List Step).take 4 =
          [imgA0, imgR0, imgF0, imgA1] := rfl
      rw [t4]
      show memorySafeAt s4 imgR1
      exact eSafe4
  · have h5 : ([imgA0, imgR0, imgF0, imgA1, imgR1] : List Step).length = 5 := rfl
    have hnone : ([imgA0, imgR0, imgF0, imgA1, imgR1] : List Step)[k]? = none :=
      List.getElem?_eq_none_iff.mpr (by rw [h5]; omega)
    rw [hnone] at hk
    cases hk

/-- The model exhibits the error too: a read through the freed generation `0` violates
    `MemorySafe` — only the checker excludes it. -/
theorem slotVeraltet_nichtTrivial :
    ∃ (init : State) (steps : Run), ¬ MemorySafe init steps := by
  refine ⟨s3, [imgR0], fun h => ?_⟩
  have h0 : memorySafeAt s3 imgR0 := h 0 _ rfl
  simp only [memorySafeAt, Usable] at h0
  obtain ⟨⟨hmem, cell, hcell, hlive, hgen⟩, _c2, _h2, _hle, _hlt, _himp⟩ := h0
  have hfr : s3.cells demoObj = some demoCellF := hc3
  have hceq : cell = demoCellF := Option.some.inj (hcell.symm.trans hfr)
  subst hceq
  exact absurd hlive (by decide)

/-- A concrete machine context for the demo. -/
def demoCtx : Maschine.Kontext := .faden 0

/-- The empty Vorgang state over carrier `0` with capacity `1`. -/
def zV0 : SlotVorgangZustand := SlotVorgangZustand.leer 0 1 true

/-- The object map is the identity: slot `s` owns object `s`. -/
def demoObjOf : Nat → Nat := fun s => s

/-- The empty `Ref` state. -/
def sV0 : State := State.empty fun _ => 0

/-- The identity map is injective. -/
theorem demoObj_disjunkt : ObjekteDisjunkt demoObjOf := fun _ _ h => h

/-- The empty stand matches the empty `Ref` state under the identity map. -/
theorem demoVorgang_entspricht (c : Ctx) : zV0.stand.entspricht sV0 c demoObjOf := by
  refine ⟨fun slot hleb => ?_, fun slot hdead cell hcell => ?_, fun slot => ?_⟩
  · have hfalse : zV0.stand.lebend slot = false := rfl
    rw [hfalse] at hleb
    cases hleb
  · have hnone : sV0.cells (demoObjOf slot) = none := rfl
    rw [hnone] at hcell
    cases hcell
  · rfl

/-- The empty state reserves nothing. -/
theorem demoVorgang_reserviert : SlotBereichReserviert sV0 demoObjOf := by
  intro b cell hcell _ slot _
  have hnone : sV0.cells b = none := rfl
  rw [hnone] at hcell
  cases hcell

/-- `belegen` on the empty map hands out object `0` for slot `0`. -/
theorem demoBelegen :
    zV0.vergabe.belegen (slotSchluessel zV0.stand.traeger zV0.stand.arena.belegt) =
      ({ naechst := 1, objekt := fun k => if k = (0, 0, 0) then some 0 else none }, 0) := rfl

/-- The allocator agrees with the identity map here. -/
theorem demoVorgang_agree :
    ∀ (v' : ObjektVergabe) (o : Nat),
      zV0.vergabe.belegen (slotSchluessel zV0.stand.traeger zV0.stand.arena.belegt) = (v', o) →
      ∀ slot o', v'.objekt (slotSchluessel zV0.stand.traeger slot) = some o' →
        demoObjOf slot = o' := by
  intro v' o hverg slot o' hassign
  rw [demoBelegen] at hverg
  cases hverg
  have hassign' : (if slotSchluessel 0 slot = (0, 0, 0) then (some 0 : Option Nat) else none) = some o' := hassign
  split at hassign'
  · next heq =>
    cases hassign'
    simp only [slotSchluessel] at heq
    cases heq
    rfl
  · next _ =>
    cases hassign'

/-- The `SlotBildSicherAussage` premises hold jointly: the empty stand, the empty trace,
    the empty `Ref` state and the identity map. The object agreement holds vacuously over
    the empty trace. -/
theorem SlotBildSicherAussage.erfuellbar :
    ∃ (st : SlotStand) (spur : List SlotEreignis) (s : State) (c : Ctx) (obj : Nat → Nat),
      SlotInvariante st ∧ st.entspricht s c obj ∧ SlotBereichReserviert s obj ∧
      ObjekteDisjunkt obj ∧ SlotLayoutEingehalten st s obj ∧
      SpurStimmtMitObj st c spur obj ∧ ∃ st' rs, st.lauf spur = some (st', rs) := by
  refine ⟨SlotStand.leer 0 1 true, [], State.empty fun _ => 0, 0, demoObjOf, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · exact slotInvariante_leer 0 1 true
  · exact slotStandLeer_entspricht 0 1 true _ _ _
  · exact slotStandLeer_reserviert _ _
  · exact demoObj_disjunkt
  · exact slotStandLeer_layout 0 1 true _ _
  · exact True.intro
  · exact ⟨_, _, rfl⟩

/-- The `SlotBildSicherVorgangAussage` premises hold jointly: the empty Vorgang state, the
    empty trace, the empty `Ref` state and the identity map. -/
theorem SlotBildSicherVorgangAussage.erfuellbar :
    ∃ (z : SlotVorgangZustand) (spur : List SlotVorgang) (s : State) (rc : Ctx)
      (obj : Nat → Nat),
      SlotVorgangInvariante z ∧ z.stand.entspricht s rc obj ∧ SlotBereichReserviert s obj ∧
      ObjekteDisjunkt obj ∧ ∃ z' ws rs, z.VorgangLauf spur = some (z', ws, rs) := by
  refine ⟨SlotVorgangZustand.leer 0 1 true, [], State.empty fun _ => 0, 0, demoObjOf, ?_, ?_,
    ?_, ?_, ?_⟩
  · exact vorgangLeer_erhaelt 0 1 true
  · exact slotStandLeer_entspricht 0 1 true _ _ _
  · exact slotStandLeer_reserviert _ _
  · exact demoObj_disjunkt
  · exact ⟨_, _, _, rfl⟩

/-- The `SlotObjekteAkzeptiertAussage` premises hold jointly: the loader run of
    `laderUmgebung_nichtErhalten` is an accepted unit with a run. -/
theorem SlotObjekteAkzeptiertAussage.erfuellbar :
    ∃ (Em : Maschine.Einheit Nat Zelle Int Nat Rahmen PUnit PUnit PUnit Befehl)
      (H : Gabbro.Core.Katalog.Umgebung) (ρ : Maschine.Lauf Em),
      Gabbro.Core.Annahme.Akzeptiert Em ∧ Maschine.Laeufe Em H ρ := by
  obtain ⟨tree, ρ, s, h⟩ := Gabbro.Core.Beobachtung.laderUmgebung_nichtErhalten mainName
  exact ⟨_, _, _, h.1, h.2.1⟩

/-- A Vorgang `alloc` step has a memory-safe `Ref` image (positive instance). -/
theorem slotVorgangAlloc_erfuellbar :
    ∃ (z' : SlotVorgangZustand) (ws : List Wirkung) (rs : List Step),
      zV0.schritt (.alloc demoCtx 0) = some (z', ws, rs) ∧
      ∀ r ∈ rs, memorySafeAt sV0 r := by
  have hstep : ∃ (z' : SlotVorgangZustand) (ws : List Wirkung) (rs : List Step),
      zV0.schritt (.alloc demoCtx 0) = some (z', ws, rs) := ⟨_, _, _, rfl⟩
  obtain ⟨z', ws, rs, hsch⟩ := hstep
  refine ⟨z', ws, rs, hsch, fun r hr => ?_⟩
  obtain ⟨r0, hr0eq, hsafe⟩ := vorgangAlloc_bildSicher zV0 demoCtx 0 sV0 demoObjOf
    (vorgangLeer_erhaelt 0 1 true) (demoVorgang_entspricht _) demoVorgang_reserviert
    demoObj_disjunkt demoVorgang_agree _ _ _ hsch
  simp only [hr0eq, List.mem_singleton] at hr
  subst hr
  exact hsafe

end Gabbro.Core.Ast.Semantik
