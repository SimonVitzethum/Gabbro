module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists1.ListsB6

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  B-side refuter (NV:230) on the one-instruction text `r4` (a `crypto` through
  the empty handle, index `12`), by its single emitting instruction with tick
  and touch through the classified bridge.
-/

/-- The crypto event of the crypto refuter: the empty handle, no nonce. -/
def cryptoEv4 : Ev := .crypto 0 noHandle none 0 none 1 none

/-- The events of the crypto refuter, with tick and touch. -/
def evsCrypto4 : List Ev := [cryptoEv4, tickEvN, touchEvN]

/-- The execution of the crypto of `r4`. -/
def xCrypto4 : Execution := Execution.ofList evsCrypto4 (fun _ => 0) none

/-- Every event of the crypto list is one of its three events. -/
theorem evsCrypto4_cases {i : Nat} {e : Ev} (h : evsCrypto4[i]? = some e) :
    e = cryptoEv4 ∨ e = tickEvN ∨ e = touchEvN := by
  have hm : e ∈ evsCrypto4 := List.mem_of_getElem? h
  simp only [evsCrypto4, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- No allocation stands in the crypto list. -/
theorem evsCrypto4_no_alloc {i : Nat} {c b s g o l p du : Nat} {k : CellKind}
    {ly : Nat → Option (Nat × Nat)}
    (hi : evsCrypto4[i]? = some (.alloc c b s g o l k p du ly shp)) : False := by
  have hc := evsCrypto4_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [cryptoEv4, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No access stands in the crypto list. -/
theorem evsCrypto4_no_access {i : Nat} {hh : Handle} {e : Event} {a : Option Nat}
    {d : Nat} (hi : evsCrypto4[i]? = some (.access hh e a d)) : False := by
  have hc := evsCrypto4_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [cryptoEv4, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No fault stands in the crypto list. -/
theorem evsCrypto4_no_fault {i l v : Nat} (hi : evsCrypto4[i]? = some (.fault l v)) :
    False := by
  have hc := evsCrypto4_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [cryptoEv4, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No crash stands in the crypto list. -/
theorem evsCrypto4_no_crash {i : Nat} (hi : evsCrypto4[i]? = some .crash) : False := by
  have hc := evsCrypto4_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [cryptoEv4, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No write-back stands in the crypto list. -/
theorem evsCrypto4_no_writeBack {i l : Nat}
    (hi : evsCrypto4[i]? = some (.writeBack l)) : False := by
  have hc := evsCrypto4_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [cryptoEv4, tickEvN, touchEvN, reduceCtorEq] at hcase

theorem evsCrypto4_no_drainDev {i l : Nat}
    (hi : evsCrypto4[i]? = some (.drainDev l)) : False := by
  have hc := evsCrypto4_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [cryptoEv4, tickEvN, touchEvN, reduceCtorEq] at hcase

theorem evsCrypto4_no_devWrite {i : Nat} {hh : Handle} {e : Event}
    (hi : evsCrypto4[i]? = some (.devWrite hh e)) : False := by
  have hc := evsCrypto4_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [cryptoEv4, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No noise stands in the crypto list. -/
theorem evsCrypto4_no_noise {i cell w : Nat}
    (hi : evsCrypto4[i]? = some (.noise cell w)) : False := by
  have hc := evsCrypto4_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [cryptoEv4, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No forced exit stands in the crypto list. -/
theorem evsCrypto4_no_preempt {i c c' : Nat} {hs : List Handle}
    (hi : evsCrypto4[i]? = some (.preempt c c' hs shp)) : False := by
  have hc := evsCrypto4_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [cryptoEv4, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No lock wait stands in the crypto list. -/
theorem evsCrypto4_no_lockWait {i c l : Nat}
    (hi : evsCrypto4[i]? = some (.lockWait c l)) : False := by
  have hc := evsCrypto4_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [cryptoEv4, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No join stands in the crypto list. -/
theorem evsCrypto4_no_join {i c c' : Nat} (hi : evsCrypto4[i]? = some (.join c c')) :
    False := by
  have hc := evsCrypto4_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [cryptoEv4, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No lock acquire stands in the crypto list. -/
theorem evsCrypto4_no_lockAcquire {i c l r : Nat}
    (hi : evsCrypto4[i]? = some (.lockAcquire c l r)) : False := by
  have hc := evsCrypto4_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [cryptoEv4, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No receive stands in the crypto list. -/
theorem evsCrypto4_no_recv {i c : Nat} {m : Message}
    (hi : evsCrypto4[i]? = some (.recv c m)) : False := by
  have hc := evsCrypto4_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [cryptoEv4, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- NV:230 index `12` (`CryptoHygiene`): the crypto of `r4` keys no key cell. -/
theorem k3m1_nv230_j12 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r4 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ x, M.execsB p h x ∧ ¬ (M.BList p h x).getD 12 True := by
  obtain ⟨h, hplat, _, _, _, hblind, hpage, _, _, _, _, _, hdurE, htouchE, _, htcellE, _,
      hmcaE, hholds⟩ :=
    refHwExists
  have hdur : ∀ ins w v, h.dur ins w v = 1 := fun ins w v => by rw [hdurE]
  have htouch : ∀ w ins t, h.touch w ins t = 0 := fun w ins t => by rw [htouchE]
  have tcell : ∀ d, h.timingCell d = 0 := fun d => by rw [htcellE]
  have hcode : M.code r4 = elaborateText r4 :=
    code_eq_elaborate hE (devices_printNil r4_textOk r4_ne)
  have hpc : (TCtl.init (M.code r4) 0).pc = 0 := by
    show (M.code r4).entry 0 = 0
    rw [hcode]
    exact entry_printTextOf_default (fun d hd => absurd hd List.not_mem_nil)
      r4_textOk r4_ne 0 (by rfl)
  have hinstr : (M.code r4).instr (TCtl.init (M.code r4) 0).pc =
      some (.crypto 0 none 0 none) := by
    rw [hpc, hcode]
    have h0 := elaborateText_printTextOf_instr r4_textOk r4_ne (i := 0)
      (s := .crypto (.num 0) none 0 none)
      (by simp only [r4S, List.getElem?_cons_zero])
    simpa only [r4, elaborateStmt, elaborateOperand, List.length_nil, Option.map_none]
      using h0
  have hctxOf : ∀ e ∈ evsCrypto4, e.ctx = 0 ∧ e.ofHw = false := by
    intro e he
    simp only [evsCrypto4, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hctx0 : ∀ (i : Nat) (e : Ev), evsCrypto4[i]? = some e → e.ctx = 0 :=
    fun i e hi => (hctxOf e (List.mem_of_getElem? hi)).1
  have hsw : ∀ (i c d : Nat) shp, evsCrypto4[i]? ≠ some (Ev.switchDomain c d shp) := by
    intro i c d hi
    have hc := evsCrypto4_cases hi
    rcases hc with hcase | hcase | hcase <;>
      simp only [cryptoEv4, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hsp : ∀ (i c₀ c d : Nat), evsCrypto4[i]? ≠ some (Ev.spawn c₀ c d) := by
    intro i c₀ c d hi
    have hc := evsCrypto4_cases hi
    rcases hc with hcase | hcase | hcase <;>
      simp only [cryptoEv4, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hdom : xCrypto4.DomainAt 0 0 0 := domainAt_zero_ofList hsw hsp 0
  have hu : xCrypto4.uarchAt 1 (h.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hemits : Emits xCrypto4 h
      (fun ins' => h.dur ins' 0 ((TCtl.init (M.code r4) 0).view ins')) 0 0
      ((TCtl.init (M.code r4) 0).atJoin (M.code r4).joinAt)
      (.crypto 0 none 0 none) cryptoEv4
      (((TCtl.init (M.code r4) 0).atJoin (M.code r4).joinAt).next) := by
    convert Emits.crypto 0 none 0 none none none none rfl rfl using 2
    simp only [cryptoEv4, hdur, TCtl.atJoin, TCtl.init]
  have hthread : Thread xCrypto4 (M.code r4) h 0 (TCtl.init (M.code r4) 0)
      (idxFrom 0 evsCrypto4) :=
    thread_emit_tick_touch0 rfl hinstr hemits hdom hu (hdur _ _ _) rfl
      (htouch _ _ _) (tcell 0) (Thread.done _)
  have houtall : ∀ c, (M.decl r4).outside c = false := by
    intro c
    show (Decl.ofText (printTextOf [] r4S)).outside c = false
    rw [decl_outside_printTextOf (fun d hd => absurd hd List.not_mem_nil) r4_textOk r4_ne]
    rfl
  have hdoms : ∀ c, M.initDom r4 c = 0 := by
    intro c
    show domainsOfText r4 c = 0
    rw [show r4 = printTextOf [] r4S from rfl,
      domainsOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) r4_textOk r4_ne]
    rfl
  have hdurable : durableOfText r4 = none := by
    rw [show r4 = printTextOf [] r4S from rfl,
      durableOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) r4_textOk r4_ne]
    rfl
  have hrowsH : M.rowsHold r4 h :=
    rowsHold_printNil hE r4_textOk r4_ne hplat hblind hholds
  have hexecs : M.execsB r4 h xCrypto4 :=
    execsB_of_classified_ctx0 hmcaE hdoms hdurable houtall hctx0
      (eventsOf_idxFrom_zero (fun e he => (hctxOf e he).1) (fun e he => (hctxOf e he).2))
      hthread
      (runtime_of_classified (fun hi => evsCrypto4_no_alloc hi)
        (fun hi => evsCrypto4_no_access hi) (fun hi => evsCrypto4_no_crash hi)
        (fun hi => evsCrypto4_no_lockWait hi) (fun hi => evsCrypto4_no_join hi)
        (fun hi => evsCrypto4_no_lockAcquire hi))
      (fun i l v hi => evsCrypto4_no_fault hi)
      (fun i hi => evsCrypto4_no_crash hi)
      (fun i cell w hi => evsCrypto4_no_noise hi)
      (fun i l hi => evsCrypto4_no_writeBack hi)
      (fun i l hi => evsCrypto4_no_drainDev hi)
      (fun i hh e hi => evsCrypto4_no_devWrite hi)
      (fun i c c' hs hi => evsCrypto4_no_preempt hi)
      (fun i c m hi => (evsCrypto4_no_recv hi).elim)
      (fun i hh e a d hi _ => (evsCrypto4_no_access hi).elim)
      (fun i c base size gen owner label kind purpose du ly shp hi _ =>
        (evsCrypto4_no_alloc hi).elim)
  refine ⟨r4, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r4_wellFormed, hrowsH, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), xCrypto4, hexecs, ?_⟩
  intro hg
  have h12 : CryptoHygiene xCrypto4 := hg
  obtain ⟨⟨n, size, owner, label, hcreated, -⟩, -, -⟩ :=
    h12.2.1 0 0 noHandle none 0 none 1 none rfl
  obtain ⟨c, dur, ly, shp, hevent⟩ := hcreated
  exact evsCrypto4_no_alloc hevent


end Gabbro.Core.Goal.M1.RefAB3
