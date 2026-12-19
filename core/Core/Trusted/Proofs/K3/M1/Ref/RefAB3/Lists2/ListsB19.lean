module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists2.ListsB18
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed.Common
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  Runtime consistency of a classified execution with one lock wait and
  one lock acquisition of one lock, no allocation, access, crash or
  join; then the `HoldWithin` refutation (index `24`) on a new lock
  text, whose holder spends its tick inside a zero hold limit.
-/

/-- Runtime consistency when the only lock wait stands at index `0` and
    the only acquisition at index `3`, both of lock `0` by context `0`
    at rank `rk`, happens-after the wait, and there is no allocation,
    access, crash or join. -/
theorem runtime_of_classified_lock {x : Execution} {rk : Nat} (hx : x.WellFormed)
    (hHb : Hb x 0 3) (hwaitEv : x.event 0 = some (.lockWait 0 0))
    (hnoAlloc : ∀ {k c base size gen owner label purpose du shp : Nat}
      {kind : CellKind} {ly : Nat → Option (Nat × Nat)},
      x.event k = some (.alloc c base size gen owner label kind purpose du ly shp) →
      False)
    (hnoAccess : ∀ {k : Nat} {hh : Handle} {e : Event} {a : Option Nat} {d : Nat},
      x.event k = some (.access hh e a d) → False)
    (hnoCrash : ∀ {k : Nat}, x.event k = some .crash → False)
    (hnoJoin : ∀ {k c c' : Nat}, x.event k = some (.join c c') → False)
    (hwait : ∀ {k c l : Nat}, x.event k = some (.lockWait c l) →
      k = 0 ∧ c = 0 ∧ l = 0)
    (hacq : ∀ {k c l r : Nat}, x.event k = some (.lockAcquire c l r) →
      k = 3 ∧ c = 0 ∧ l = 0 ∧ r = rk) :
    Runtime x := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro a b s g o l kd p hc
      obtain ⟨c, du, ly, _, ha⟩ := hc
      exact (hnoAlloc ha).elim
    · intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 hc1
      obtain ⟨c, du, ly, _, ha⟩ := hc1
      exact (hnoAlloc ha).elim
  · intro a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂ _ ha _
    exact (hnoAlloc ha).elim
  · intro j hh e a d w hj
    exact (hnoAccess hj).elim
  · intro j hh e a d w hj
    exact (hnoAccess hj).elim
  · intro i j c c' l r r' hi hj hij
    obtain ⟨rfl, -, -, -⟩ := hacq hi
    obtain ⟨h3, -, -, -⟩ := hacq hj
    exact absurd h3.symm hij
  · intro j hh e a d hj
    exact (hnoAccess hj).elim
  · intro k i hk
    exact (hnoCrash hk).elim
  · intro i j c c' l hi hj hij
    obtain ⟨rfl, -, -⟩ := hwait hi
    obtain ⟨h0, -, -⟩ := hwait hj
    exact absurd h0.symm hij
  · intro w₁ w₂ a₂ c₁ c₂ l r₂ hw1 hw2 hc _
    obtain ⟨-, rfl, -⟩ := hwait hw1
    obtain ⟨-, h0, -⟩ := hwait hw2
    exact absurd h0.symm hc
  · refine ⟨fun i j => i < j, fun i h => Nat.lt_irrefl i h,
      fun i j k h1 h2 => Nat.lt_trans h1 h2, ?_,
      fun i j _ _ hb => hx.hbForward i j hb, ?_⟩
    · intro i j _ _ hij
      rcases Nat.lt_trichotomy i j with h | h | h
      · exact Or.inl h
      · exact absurd h hij
      · exact Or.inr h
    · intro j hh e a d w v hj
      exact (hnoAccess hj).elim
  · intro j c c' hj
    exact (hnoJoin hj).elim
  · intro a c l r ha
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hacq ha
    refine ⟨0, hwaitEv, hHb, ?_, ?_⟩
    · rintro ⟨k, hk, -, -⟩
      exact hnoCrash hk
    · intro k r' hk _ h2
      obtain ⟨rfl, -, -, -⟩ := hacq hk
      exact absurd (hx.hbForward 3 3 h2) (Nat.lt_irrefl 3)
  · intro w₁ w₂ c l hw1 hw2 hb
    obtain ⟨rfl, -, -⟩ := hwait hw1
    obtain ⟨h0, -, -⟩ := hwait hw2
    subst h0
    exact absurd (hx.hbForward 0 0 hb) (Nat.lt_irrefl 0)

/-- The body of the hold refuter: acquire lock `0` at rank `1`. -/
def rB8S : List Stmt := [.lock 0 1, .stop]

/-- The header of the hold refuter: lock `0` may be held for `0`. -/
def rB8D : List DeclLine := [.holdLimit 0 0]

/-- The hold refuter text. -/
def rB8 : String := printTextOf rB8D rB8S

theorem rB8_ne : rB8D.length + rB8S.length ≠ 0 := by
  simp only [rB8D, rB8S, List.length_cons, List.length_nil]; omega

theorem rB8_declPrintable : ∀ d ∈ rB8D, DeclPrintable d := by
  intro d hd
  simp only [rB8D, List.mem_singleton] at hd
  subst hd
  exact True.intro

theorem rB8_textOk : ∀ s ∈ rB8S, StmtTextOk s := by
  intro s hs
  simp only [rB8S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact stmtTextOk_lock
  · exact stmtTextOk_stop

theorem rB8_decls : DeclsWellFormed rB8 := by
  refine Gabbro.Core.Goal.M1.RefNamed.declsWellFormed_printTextOf
    rB8_declPrintable rB8_textOk rB8_ne
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩) ?_ ?_ ?_
    (fun s hs => declareLine_printStmt (rB8_textOk s hs)) <;>
    ((repeat intro) <;> simp_all only [rB8D, rB8S,
      List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, false_or, exists_false,
      and_true, true_and, and_false, false_and, reduceCtorEq, eq_self_iff_true, or_true,
      true_or,
      DeclLine.holdLimit.injEq] <;>
      first | omega | exact Iff.rfl | (simp only [domain_eq_nat]; omega) |
        exact ⟨lt_of_lt_of_le (by omega) pow64_ge_512,
          lt_of_lt_of_le (by omega) pow64_ge_512⟩ |
        (refine ⟨?_, ?_⟩ <;> (repeat intro) <;>
          first | omega | (subst_vars; simp only [domain_eq_nat, ctx_eq_nat]; omega) |
          (simp only [domain_eq_nat, ctx_eq_nat]; omega)) |
        exact ⟨lt_of_lt_of_le (by omega) pow64_ge_512,
          lt_of_lt_of_le (by omega) pow64_ge_512,
          by have h512 := pow64_ge_512; omega⟩ |
        (have h512 := pow64_ge_512; omega))

theorem rB8_wellFormed : WellFormedText rB8 := by
  refine Gabbro.Core.Goal.M1.RefNamed.wellFormedText_printTextOf
    rB8_declPrintable rB8_textOk rB8_ne rB8_decls (by rfl) ?_ ?_
  · intro t ht
    obtain ⟨s, hs, hst⟩ := ht
    simp only [rB8S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rcases hst with h | ⟨r, h⟩ <;> cases h
    · rcases hst with h | ⟨r, h⟩ <;> cases h
  · intro c l hl
    simp only [rB8D, List.mem_singleton, List.not_mem_nil, or_false] at hl
    exact absurd hl (by simp only [reduceCtorEq, not_false_eq_true])

/-- The lock-wait event of the hold refuter. -/
def lockWaitEvB8 : Ev := .lockWait 0 0

/-- The lock-acquire event of the hold refuter: lock `0` at rank `1`. -/
def lockAcqEvB8 : Ev := .lockAcquire 0 0 1

/-- The events of the hold refuter: wait and acquisition, each with
    tick and touch. -/
def evsLockB8 : List Ev :=
  [lockWaitEvB8, tickEvN, touchEvN, lockAcqEvB8, tickEvN, touchEvN]

/-- The execution of `rB8`. -/
def xLockB8 : Execution := Execution.ofList evsLockB8 (fun _ => 0) none

/-- Every event of the hold list, with its index. -/
theorem evsLockB8_cases {i : Nat} {e : Ev} (h : evsLockB8[i]? = some e) :
    (i = 0 ∧ e = lockWaitEvB8) ∨ (i = 1 ∧ e = tickEvN) ∨ (i = 2 ∧ e = touchEvN) ∨
      (i = 3 ∧ e = lockAcqEvB8) ∨ (i = 4 ∧ e = tickEvN) ∨ (i = 5 ∧ e = touchEvN) := by
  have hi : i < 6 := (List.getElem_of_getElem? h).1
  interval_cases i
  · simp only [evsLockB8, List.getElem?_cons_zero, Option.some.injEq] at h
    exact Or.inl ⟨rfl, h.symm⟩
  · simp only [evsLockB8, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at h
    exact Or.inr (Or.inl ⟨rfl, h.symm⟩)
  · simp only [evsLockB8, List.getElem?_cons_succ, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.some.injEq] at h
    exact Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩))
  · simp only [evsLockB8, List.getElem?_cons_succ, List.getElem?_cons_succ,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩)))
  · simp only [evsLockB8, List.getElem?_cons_succ, List.getElem?_cons_succ,
      List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩))))
  · simp only [evsLockB8, List.getElem?_cons_succ, List.getElem?_cons_succ,
      List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.some.injEq] at h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h.symm⟩))))

/-- NV:230 index `24` (`HoldWithin`): the holder of lock `0` in `rB8`
    spends its tick (duration `1`) inside a hold limit of `0`. -/
theorem k3m1_nv230_j24 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts rB8 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ x, M.execsB p h x ∧ ¬ (M.BList p h x).getD 24 True := by
  obtain ⟨h, hplat, _, _, _, hblind, hpage, _, _, _, _, _, hdurE, htouchE, _, htcellE, _,
      hmcaE, hholds⟩ :=
    Gabbro.Core.Goal.M1.RefAB.refHwExists
  have hdur : ∀ ins w v, h.dur ins w v = 1 := fun ins w v => by rw [hdurE]
  have htouch : ∀ w ins t, h.touch w ins t = 0 := fun w ins t => by rw [htouchE]
  have tcell : ∀ d, h.timingCell d = 0 := fun d => by rw [htcellE]
  have hrow : ∀ i ∈ rowsOfText rB8, (catalogue i).holds h := by
    intro i hi
    have h1 : rowsOfText rB8 = [] := by
      show rowsOfText (printTextOf rB8D rB8S) = []
      rw [rowsOfText_printTextOf rB8_declPrintable rB8_textOk rB8_ne]
      simp only [rB8D, List.filterMap_cons, List.filterMap_nil]
    rw [h1] at hi
    exact absurd hi List.not_mem_nil
  have hos : osOfText rB8 = 0 := by
    show osOfText (printTextOf rB8D rB8S) = 0
    rw [osOfText_printTextOf rB8_declPrintable rB8_textOk rB8_ne]
    rfl
  have hrowsH : M.rowsHold rB8 h :=
    rowsHold_printHeader hE rB8_declPrintable rB8_textOk rB8_ne hplat hblind
      hholds hrow hos
  have hcode : M.code rB8 = elaborateText rB8 :=
    code_eq_elaborate hE (by
      show devicesOfText (printTextOf rB8D rB8S) = []
      rw [devicesOfText_printTextOf rB8_declPrintable rB8_textOk rB8_ne]
      rfl)
  have hpc : (TCtl.init (M.code rB8) 0).pc = 1 := by
    show (M.code rB8).entry 0 = 1
    rw [hcode]
    exact entry_printTextOf_default rB8_declPrintable rB8_textOk rB8_ne 0 (by
      simp only [rB8D, List.filterMap_cons, List.filterMap_nil, List.find?_nil])
  have hinstr : (M.code rB8).instr (TCtl.init (M.code rB8) 0).pc =
      some (.lock 0 1) := by
    rw [hpc, hcode]
    have h0 := elaborateText_printTextOf_instr rB8_textOk rB8_ne (i := 0)
      (s := .lock 0 1) (by simp only [rB8S, List.getElem?_cons_zero])
    simpa only [rB8, elaborateStmt, elaborateOperand,
      show rB8D.length + 0 = 1 from rfl] using h0
  have hno : ∀ {i : Nat} {e : Ev}, evsLockB8[i]? = some e →
      e = lockWaitEvB8 ∨ e = tickEvN ∨ e = touchEvN ∨ e = lockAcqEvB8 := by
    intro i e hi
    have hc := evsLockB8_cases hi
    rcases hc with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  have hnoAlloc : ∀ {i c b s g o l p du shp : Nat} {kd : CellKind}
      {ly : Nat → Option (Nat × Nat)},
      evsLockB8[i]? = some (.alloc c b s g o l kd p du ly shp) → False := by
    intro i c b s g o l p du shp kd ly hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [lockWaitEvB8, lockAcqEvB8, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoAccess : ∀ {i : Nat} {hh : Handle} {e : Event} {a : Option Nat} {d : Nat},
      evsLockB8[i]? = some (.access hh e a d) → False := by
    intro i hh e a d hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [lockWaitEvB8, lockAcqEvB8, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoFault : ∀ {i l v : Nat}, evsLockB8[i]? = some (.fault l v) → False := by
    intro i l v hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [lockWaitEvB8, lockAcqEvB8, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoCrash : ∀ {i : Nat}, evsLockB8[i]? = some .crash → False := by
    intro i hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [lockWaitEvB8, lockAcqEvB8, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoNoise : ∀ {i cell w : Nat}, evsLockB8[i]? = some (.noise cell w) → False := by
    intro i cell w hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [lockWaitEvB8, lockAcqEvB8, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoWriteBack : ∀ {i l : Nat}, evsLockB8[i]? = some (.writeBack l) → False := by
    intro i l hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [lockWaitEvB8, lockAcqEvB8, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoDrain : ∀ {i l : Nat}, evsLockB8[i]? = some (.drainDev l) → False := by
    intro i l hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [lockWaitEvB8, lockAcqEvB8, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoDevWrite : ∀ {i : Nat} {hh : Handle} {e : Event}, evsLockB8[i]? = some (.devWrite hh e) → False := by
    intro i hh e hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [lockWaitEvB8, lockAcqEvB8, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoPreempt : ∀ {i c c' : Nat} {hs : List Handle},
      evsLockB8[i]? = some (.preempt c c' hs) → False := by
    intro i c c' hs hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [lockWaitEvB8, lockAcqEvB8, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoJoin : ∀ {i c c' : Nat}, evsLockB8[i]? = some (.join c c') → False := by
    intro i c c' hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [lockWaitEvB8, lockAcqEvB8, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoRecv : ∀ {i c : Nat} {m : Message},
      evsLockB8[i]? = some (.recv c m) → False := by
    intro i c m hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [lockWaitEvB8, lockAcqEvB8, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoSwitch : ∀ {i c d : Nat}, evsLockB8[i]? ≠ some (Ev.switchDomain c d) := by
    intro i c d hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [lockWaitEvB8, lockAcqEvB8, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoSpawn : ∀ {i c₀ c d : Nat}, evsLockB8[i]? ≠ some (Ev.spawn c₀ c d) := by
    intro i c₀ c d hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [lockWaitEvB8, lockAcqEvB8, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hwait : ∀ {i c l : Nat}, evsLockB8[i]? = some (.lockWait c l) →
      i = 0 ∧ c = 0 ∧ l = 0 := by
    intro i c l hi
    have hc := evsLockB8_cases hi
    rcases hc with ⟨rfl, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
      ⟨-, hcase⟩
    · simp only [lockWaitEvB8, Ev.lockWait.injEq] at hcase
      obtain ⟨rfl, rfl⟩ := hcase
      exact ⟨rfl, rfl, rfl⟩
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
    · simp only [lockAcqEvB8, reduceCtorEq] at hcase
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
  have hacq : ∀ {i c l r : Nat}, evsLockB8[i]? = some (.lockAcquire c l r) →
      i = 3 ∧ c = 0 ∧ l = 0 ∧ r = 1 := by
    intro i c l r hi
    have hc := evsLockB8_cases hi
    rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨rfl, hcase⟩ | ⟨-, hcase⟩ |
      ⟨-, hcase⟩
    · simp only [lockWaitEvB8, reduceCtorEq] at hcase
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
    · simp only [lockAcqEvB8, Ev.lockAcquire.injEq] at hcase
      obtain ⟨rfl, rfl, rfl⟩ := hcase
      exact ⟨rfl, rfl, rfl, rfl⟩
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
  have hctxOf : ∀ e ∈ evsLockB8, e.ctx = 0 ∧ e.ofHw = false := by
    intro e he
    simp only [evsLockB8, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hctx0 : ∀ (i : Nat) (e : Ev), evsLockB8[i]? = some e → e.ctx = 0 :=
    fun i e hi => (hctxOf e (List.mem_of_getElem? hi)).1
  have hdom : ∀ i, xLockB8.DomainAt 0 i 0 :=
    fun i => domainAt_zero_ofList (fun j c d hi => hnoSwitch hi)
      (fun j c₀ c d hi => hnoSpawn hi) i
  have hu1 : xLockB8.uarchAt 1 (h.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hu4 : xLockB8.uarchAt 4 (h.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hHb : Hb xLockB8 0 3 :=
    Hb.po ⟨by omega, lockWaitEvB8, lockAcqEvB8, rfl, rfl, rfl, rfl, rfl⟩
  have hemits0 : Emits xLockB8 h
      (fun ins' => h.dur ins' 0 ((TCtl.init (M.code rB8) 0).view ins')) 0 0
      ((TCtl.init (M.code rB8) 0).atJoin (M.code rB8).joinAt) (.lock 0 1) lockWaitEvB8
      ((TCtl.init (M.code rB8) 0).atJoin (M.code rB8).joinAt) :=
    Emits.lockWait 0 1
  have hemits1 : Emits xLockB8 h
      (fun ins' => h.dur ins' 0 ((TCtl.init (M.code rB8) 0).view ins')) 0 3
      ((TCtl.init (M.code rB8) 0).atJoin (M.code rB8).joinAt) (.lock 0 1) lockAcqEvB8
      (((TCtl.init (M.code rB8) 0).atJoin (M.code rB8).joinAt).next) :=
    Emits.lock 0 1
  have hthread : Thread xLockB8 (M.code rB8) h 0 (TCtl.init (M.code rB8) 0)
      (idxFrom 0 evsLockB8) :=
    thread_emit_tick_touch0 rfl hinstr hemits0 (hdom 0) hu1 (hdur _ _ _) rfl
      (htouch _ _ _) (tcell 0)
      (thread_emit_tick_touch0 rfl hinstr hemits1 (hdom 3) hu4 (hdur _ _ _) rfl
        (htouch _ _ _) (tcell 0) (Thread.done _))
  have hout0 : (M.decl rB8).outside 0 = false := by
    show (Decl.ofText (printTextOf rB8D rB8S)).outside 0 = false
    rw [decl_outside_printTextOf rB8_declPrintable rB8_textOk rB8_ne]
    rfl
  have hdoms : ∀ c, M.initDom rB8 c = 0 := by
    intro c
    show domainsOfText rB8 c = 0
    rw [show rB8 = printTextOf rB8D rB8S from rfl,
      domainsOfText_printTextOf rB8_declPrintable rB8_textOk rB8_ne]
    rfl
  have hdurable : durableOfText rB8 = none := by
    rw [show rB8 = printTextOf rB8D rB8S from rfl,
      durableOfText_printTextOf rB8_declPrintable rB8_textOk rB8_ne]
    rfl
  have hexecs : M.execsB rB8 h xLockB8 :=
    execsB_of_classified_ctx0_out0 hmcaE hdoms hdurable hout0 hctx0
      (eventsOf_idxFrom_zero (fun e he => (hctxOf e he).1) (fun e he => (hctxOf e he).2))
      hthread
      (runtime_of_classified_lock ofList_wellFormed_any hHb rfl
        (fun hi => hnoAlloc hi) (fun hi => hnoAccess hi) (fun hi => hnoCrash hi)
        (fun hi => hnoJoin hi) (fun hi => hwait hi) (fun hi => hacq hi))
      (fun i l v hi => hnoFault hi)
      (fun i hi => hnoCrash hi)
      (fun i cell w hi => hnoNoise hi)
      (fun i l hi => hnoWriteBack hi)
      (fun i l hi => hnoDrain hi)
      (fun i hh e hi => hnoDevWrite hi)
      (fun i c c' hs hi => hnoPreempt hi)
      (fun i c m hi => (hnoRecv hi).elim)
      (fun i hh e a d hi _ => (hnoAccess hi).elim)
      (fun i c base size gen owner label kind purpose du ly shp hi _ =>
        (hnoAlloc hi).elim)
  refine ⟨rB8, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    rB8_wellFormed, hrowsH, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), xLockB8, hexecs, ?_⟩
  intro hg
  have h24 : HoldWithin xLockB8 (M.decl rB8).holdLimit := hg
  have hlim : (M.decl rB8).holdLimit 0 = some 0 := by
    show (Decl.ofText (printTextOf rB8D rB8S)).holdLimit 0 = some 0
    rw [decl_holdLimit_printTextOf rB8_declPrintable rB8_textOk rB8_ne]
    rfl
  have hhold := (h24 3 0 0 1 0 rfl hlim).1
  have hle := hhold [4] (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩) (by
    intro k hk
    simp only [List.mem_singleton] at hk
    subst hk
    refine ⟨⟨tickEvN, 0, rfl, hdom 3, hdom 4⟩, by omega, ?_, ?_⟩
    · rintro ⟨j, hj, -, -⟩
      exact hnoCrash hj
    · intro j hj1 hj2
      omega)
  have hsum : ([4].map fun k => (xLockB8.event k).elim 0 Ev.archDuration).sum = 1 := rfl
  omega

end Gabbro.Core.Goal.M1.RefAB3
