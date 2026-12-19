module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists1.ListsB3
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  B-side refuters (NV:230) on the switch text `r31`: runtime consistency of a
  classified execution with no allocation, access, crash, lock wait, join or
  lock acquisition, its three-event execution, thread, and the
  `SwitchesDeclared` refutation (index `34`).
-/

/-- Runtime consistency of an execution with no allocation, access, crash,
    lock wait, join or lock acquisition: every runtime field is vacuous. -/
theorem runtime_of_classified {x : Execution}
    (hnoAlloc : ∀ {k c base size gen owner label purpose du shp : Nat}
      {kind : CellKind} {ly : Nat → Option (Nat × Nat)},
      x.event k = some (.alloc c base size gen owner label kind purpose du ly shp) →
      False)
    (hnoAccess : ∀ {k : Nat} {hh : Handle} {e : Event} {a : Option Nat} {d : Nat},
      x.event k = some (.access hh e a d) → False)
    (hnoCrash : ∀ {k : Nat}, x.event k = some .crash → False)
    (hnoWait : ∀ {k c l : Nat}, x.event k = some (.lockWait c l) → False)
    (hnoJoin : ∀ {k c c' : Nat}, x.event k = some (.join c c') → False)
    (hnoAcq : ∀ {k c l r : Nat}, x.event k = some (.lockAcquire c l r) → False) :
    Runtime x := by
  refine ⟨⟨fun a b s g o l k p hc => by
      obtain ⟨c, du, ly, _, ha⟩ := hc
      exact (hnoAlloc ha).elim, fun a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 hc1 =>
    by obtain ⟨c, du, ly, _, ha⟩ := hc1; exact (hnoAlloc ha).elim⟩,
    fun a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂ _ ha _ =>
      (hnoAlloc ha).elim,
    ?_, fun j hh e a d w hj => (hnoAccess hj).elim,
    fun i j c c' l r r' hi => (hnoAcq hi).elim,
    fun j hh e a d hj => (hnoAccess hj).elim,
    fun k i hk => (hnoCrash hk).elim,
    fun i j c c' l hi => (hnoWait hi).elim,
    fun w₁ w₂ a₂ c₁ c₂ l r₂ hw1 => (hnoWait hw1).elim,
    ⟨fun i j => i < j, fun i h => Nat.lt_irrefl i h,
      fun i j k h1 h2 => Nat.lt_trans h1 h2,
      fun i j hi _ _ => by
        obtain ⟨hh, e, a, d, ha, -⟩ := hi
        exact (hnoAccess ha).elim,
      fun i j hi _ h => by
        obtain ⟨hh, e, a, d, ha, -⟩ := hi
        exact (hnoAccess ha).elim,
      fun j hh e a d w v hj => (hnoAccess hj).elim⟩,
    fun j c c' hj => (hnoJoin hj).elim,
    fun a c l r ha => (hnoAcq ha).elim,
    fun w₁ w₂ c l hw1 => (hnoWait hw1).elim⟩
  intro j hh e a d i hj
  exact (hnoAccess hj).elim

/-- The domain-switch event of the switch refuter: context `0` switches to
    domain `1`. -/
def switchEv31 : Ev := .switchDomain 0 1 shp

/-- The events of the switch refuter, with tick and touch. -/
def evsSw31 : List Ev := [switchEv31, tickEvN, touchEvN]

/-- The execution of the switch of `r31`. -/
def xSw31 : Execution := Execution.ofList evsSw31 (fun _ => 0) none

/-- Every event of the switch list is one of its three events. -/
theorem evsSw31_cases {i : Nat} {e : Ev} (h : evsSw31[i]? = some e) :
    e = switchEv31 ∨ e = tickEvN ∨ e = touchEvN := by
  have hm : e ∈ evsSw31 := List.mem_of_getElem? h
  simp only [evsSw31, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- No allocation stands in the switch list. -/
theorem evsSw31_no_alloc {i : Nat} {c b s g o l p du : Nat} {k : CellKind}
    {ly : Nat → Option (Nat × Nat)}
    (hi : evsSw31[i]? = some (.alloc c b s g o l k p du ly shp)) : False := by
  have hc := evsSw31_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [switchEv31, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No access stands in the switch list. -/
theorem evsSw31_no_access {i : Nat} {hh : Handle} {e : Event} {a : Option Nat}
    {d : Nat} (hi : evsSw31[i]? = some (.access hh e a d)) : False := by
  have hc := evsSw31_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [switchEv31, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No fault stands in the switch list. -/
theorem evsSw31_no_fault {i l v : Nat} (hi : evsSw31[i]? = some (.fault l v)) :
    False := by
  have hc := evsSw31_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [switchEv31, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No crash stands in the switch list. -/
theorem evsSw31_no_crash {i : Nat} (hi : evsSw31[i]? = some .crash) : False := by
  have hc := evsSw31_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [switchEv31, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No write-back stands in the switch list. -/
theorem evsSw31_no_writeBack {i l : Nat}
    (hi : evsSw31[i]? = some (.writeBack l)) : False := by
  have hc := evsSw31_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [switchEv31, tickEvN, touchEvN, reduceCtorEq] at hcase

theorem evsSw31_no_devWrite {i : Nat} {hh : Handle} {e : Event}
    (hi : evsSw31[i]? = some (.devWrite hh e)) : False := by
  have hc := evsSw31_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [switchEv31, tickEvN, touchEvN, reduceCtorEq] at hcase

theorem evsSw31_no_drainDev {i l : Nat}
    (hi : evsSw31[i]? = some (.drainDev l)) : False := by
  have hc := evsSw31_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [switchEv31, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No noise stands in the switch list. -/
theorem evsSw31_no_noise {i cell w : Nat}
    (hi : evsSw31[i]? = some (.noise cell w)) : False := by
  have hc := evsSw31_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [switchEv31, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No forced exit stands in the switch list. -/
theorem evsSw31_no_preempt {i c c' : Nat} {hs : List Handle}
    (hi : evsSw31[i]? = some (.preempt c c' hs shp)) : False := by
  have hc := evsSw31_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [switchEv31, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No lock wait stands in the switch list. -/
theorem evsSw31_no_lockWait {i c l : Nat}
    (hi : evsSw31[i]? = some (.lockWait c l)) : False := by
  have hc := evsSw31_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [switchEv31, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No join stands in the switch list. -/
theorem evsSw31_no_join {i c c' : Nat} (hi : evsSw31[i]? = some (.join c c')) :
    False := by
  have hc := evsSw31_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [switchEv31, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No lock acquire stands in the switch list. -/
theorem evsSw31_no_lockAcquire {i c l r : Nat}
    (hi : evsSw31[i]? = some (.lockAcquire c l r)) : False := by
  have hc := evsSw31_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [switchEv31, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No receive stands in the switch list. -/
theorem evsSw31_no_recv {i c : Nat} {m : Message}
    (hi : evsSw31[i]? = some (.recv c m)) : False := by
  have hc := evsSw31_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [switchEv31, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- Context `0` is in domain `0` at the switch event of `r31`. -/
theorem domainAtSw31_zero : xSw31.DomainAt 0 0 0 := by
  refine Or.inr ⟨?_, Or.inr ⟨?_, rfl⟩⟩
  · intro s d' hpo _
    have hlt := (ofList_wellFormed_any (evs := evsSw31) (dom := fun _ => 0)
      (dur := none)).hbForward s 0 (Hb.po hpo)
    exact (Nat.not_lt_zero s hlt).elim
  · intro s c0 d' _ hhb
    have hlt := (ofList_wellFormed_any (evs := evsSw31) (dom := fun _ => 0)
      (dur := none)).hbForward s 0 hhb
    omega

/-- The events of context `0` in the switch execution are its three events. -/
theorem eventsOfSw31_zero :
    xSw31.EventsOf 0 [(0, switchEv31), (1, tickEvN), (2, touchEvN)] := by
  have hpo : ∀ {a b : Nat} {ea eb : Ev}, a < b → evsSw31[a]? = some ea →
      evsSw31[b]? = some eb → ea.ctx = eb.ctx → ea.ofHw = false →
      eb.ofHw = false → Hb xSw31 a b := by
    intro a b ea eb hlt ha hb hctx hfa hfb
    exact Hb.po ⟨hlt, ea, eb, ha, hb, hctx, hfa, hfb⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi hdisj
    have hi3 : i < 3 := (List.getElem_of_getElem? hi).1
    have hc := evsSw31_cases hi
    rcases hc with rfl | rfl | rfl <;> interval_cases i <;>
      first
        | exact List.mem_cons_self
        | exact List.mem_cons_of_mem _ List.mem_cons_self
        | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        | (rw [show xSw31.event 0 = some switchEv31 from rfl] at hi; cases hi)
        | (rw [show xSw31.event 1 = some tickEvN from rfl] at hi; cases hi)
        | (rw [show xSw31.event 2 = some touchEvN from rfl] at hi; cases hi)
  · intro p hp
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  · apply List.Pairwise.cons
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact hpo (by omega) rfl rfl rfl rfl rfl
    · apply List.Pairwise.cons
      · intro p hp
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
        subst hp
        exact hpo (by omega) rfl rfl rfl rfl rfl
      · exact List.Pairwise.cons (fun a ha => absurd ha List.not_mem_nil) List.Pairwise.nil

/-- The thread of context `0` for the single switch of `r31`: the switch, its
    tick and its touch. -/
theorem threadSw31 {M : CodeModel} (hE : M.elaborate = elaborateText) {hw : Hw}
    (hdur : ∀ ins w v, hw.dur ins w v = 1)
    (htouch : ∀ w ins t, hw.touch w ins t = 0) (tcell : ∀ d, hw.timingCell d = 0) :
    Thread xSw31 (M.code r31) hw 0 (TCtl.init (M.code r31) 0)
      [(0, switchEv31), (1, tickEvN), (2, touchEvN)] := by
  have hcode : M.code r31 = elaborateText r31 :=
    code_eq_elaborate hE (devices_printNil r31_textOk r31_ne)
  have hpc : (TCtl.init (M.code r31) 0).pc = 0 := by
    show (M.code r31).entry 0 = 0
    rw [hcode]
    exact entry_printTextOf_default (fun d hd => absurd hd List.not_mem_nil)
      r31_textOk r31_ne 0 (by rfl)
  have hinstr : (M.code r31).instr (TCtl.init (M.code r31) 0).pc =
      some (.switchDomain 1) := by
    rw [hpc, hcode]
    have h0 := elaborateText_printTextOf_instr r31_textOk r31_ne (i := 0)
      (s := .switchDomain 1) (by simp only [r31S, List.getElem?_cons_zero])
    simpa only [r31, elaborateStmt, elaborateOperand, List.length_nil] using h0
  have hemits : Emits xSw31 hw (fun ins' => hw.dur ins' 0
        ((TCtl.init (M.code r31) 0).atJoin (M.code r31).joinAt |>.view ins')) 0 0
      ((TCtl.init (M.code r31) 0).atJoin (M.code r31).joinAt)
      (.switchDomain 1) switchEv31
      (((TCtl.init (M.code r31) 0).atJoin (M.code r31).joinAt).cleared) :=
    Emits.switchDomain 1
  have hrest : Thread xSw31 (M.code r31) hw 0
      { ((TCtl.init (M.code r31) 0).atJoin (M.code r31).joinAt).cleared with
        owed := some ⟨.switchDomain 1,
          (TCtl.init (M.code r31) 0).view (.switchDomain 1),
          (TCtl.init (M.code r31) 0).touchOf
            (((TCtl.init (M.code r31) 0).atJoin (M.code r31).joinAt).cleared)
            (.switchDomain 1), hw.timingCell 0, 0, false⟩ }
      [(1, tickEvN), (2, touchEvN)] := by
    have hu : xSw31.uarchAt 1 (hw.timingCell 0) = 0 := by
      rw [tcell 0]
      rfl
    have htick : Thread xSw31 (M.code r31) hw 0
        { ((TCtl.init (M.code r31) 0).atJoin (M.code r31).joinAt).cleared with
          owed := some ⟨.switchDomain 1,
            (TCtl.init (M.code r31) 0).view (.switchDomain 1),
            (TCtl.init (M.code r31) 0).touchOf
              (((TCtl.init (M.code r31) 0).atJoin (M.code r31).joinAt).cleared)
              (.switchDomain 1), hw.timingCell 0, 0, true⟩ }
        [(2, touchEvN)] := by
      rw [show touchEvN = .touch 0 (hw.timingCell 0)
          (hw.touch (xSw31.uarchAt 2 (hw.timingCell 0)) (.switchDomain 1)
            ((TCtl.init (M.code r31) 0).touchOf
              (((TCtl.init (M.code r31) 0).atJoin (M.code r31).joinAt).cleared)
              (.switchDomain 1))) from by
        simp only [touchEvN, tcell 0, htouch]]
      exact @Thread.touch xSw31 (M.code r31) hw 0 _ ⟨.switchDomain 1,
            (TCtl.init (M.code r31) 0).view (.switchDomain 1),
            (TCtl.init (M.code r31) 0).touchOf
              (((TCtl.init (M.code r31) 0).atJoin (M.code r31).joinAt).cleared)
              (.switchDomain 1), hw.timingCell 0, 0, true⟩
        2 [] rfl rfl (Thread.done _)
    rw [show tickEvN = .tick 0 (hw.dur (.switchDomain 1) 0
        ((TCtl.init (M.code r31) 0).view (.switchDomain 1))) false from by
      simp only [tickEvN, hdur]]
    exact @Thread.tick xSw31 (M.code r31) hw 0 _ ⟨.switchDomain 1,
            (TCtl.init (M.code r31) 0).view (.switchDomain 1),
            (TCtl.init (M.code r31) 0).touchOf
              (((TCtl.init (M.code r31) 0).atJoin (M.code r31).joinAt).cleared)
              (.switchDomain 1), hw.timingCell 0, 0, false⟩
        1 [(2, touchEvN)] rfl rfl hu htick
  exact Thread.emit 0 0 rfl hinstr hemits domainAtSw31_zero hrest

/-- NV:230 index `34` (`SwitchesDeclared`): the switch of `r31` goes to domain
    `1`, which no switch line declares. -/
theorem k3m1_nv230_j34 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r31 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ x, M.execsB p h x ∧ ¬ (M.BList p h x).getD 34 True := by
  obtain ⟨h, hplat, _, _, _, hblind, hpage, _, _, _, _, _, hdurE, htouchE, _,
      htcellE, _, hmcaE, hholds⟩ :=
    refHwExists
  have hdur : ∀ ins w v, h.dur ins w v = 1 := fun ins w v => by rw [hdurE]
  have htouch : ∀ w ins t, h.touch w ins t = 0 := fun w ins t => by rw [htouchE]
  have tcell : ∀ d, h.timingCell d = 0 := fun d => by rw [htcellE]
  have hctx0 : ∀ (i : Nat) (e : Ev), evsSw31[i]? = some e → e.ctx = 0 := by
    intro i e hi
    have hm := List.mem_of_getElem? hi
    simp only [evsSw31, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false] at hm
    rcases hm with rfl | rfl | rfl <;> rfl
  have houtall : ∀ c, (M.decl r31).outside c = false := by
    intro c
    show (Decl.ofText (printTextOf [] r31S)).outside c = false
    rw [decl_outside_printTextOf (fun d hd => absurd hd List.not_mem_nil)
      r31_textOk r31_ne]
    rfl
  have hdoms : ∀ c, M.initDom r31 c = 0 := by
    intro c
    show domainsOfText r31 c = 0
    rw [show r31 = printTextOf [] r31S from rfl,
      domainsOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil)
        r31_textOk r31_ne]
    rfl
  have hdurable : durableOfText r31 = none := by
    rw [show r31 = printTextOf [] r31S from rfl,
      durableOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil)
        r31_textOk r31_ne]
    rfl
  have hrowsH : M.rowsHold r31 h :=
    rowsHold_printNil hE r31_textOk r31_ne hplat hblind hholds
  have hexecs : M.execsB r31 h xSw31 :=
    execsB_of_classified_ctx0 hmcaE hdoms hdurable houtall hctx0
      eventsOfSw31_zero (threadSw31 hE hdur htouch tcell)
      (runtime_of_classified (fun hi => evsSw31_no_alloc hi)
        (fun hi => evsSw31_no_access hi) (fun hi => evsSw31_no_crash hi)
        (fun hi => evsSw31_no_lockWait hi) (fun hi => evsSw31_no_join hi)
        (fun hi => evsSw31_no_lockAcquire hi))
      (fun i l v hi => evsSw31_no_fault hi)
      (fun i hi => evsSw31_no_crash hi)
      (fun i cell w hi => evsSw31_no_noise hi)
      (fun i l hi => evsSw31_no_writeBack hi)
      (fun i l hi => evsSw31_no_drainDev hi)
      (fun i hh e hi => evsSw31_no_devWrite hi)
      (fun i c c' hs hi => evsSw31_no_preempt hi)
      (fun i c m hi => (evsSw31_no_recv hi).elim)
      (fun i hh e a d hi _ => (evsSw31_no_access hi).elim)
      (fun i c base size gen owner label kind purpose du ly shp hi _ =>
        (evsSw31_no_alloc hi).elim)
  refine ⟨r31, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r31_wellFormed, hrowsH, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), xSw31, hexecs, ?_⟩
  intro hg
  have h34 : xSw31.SwitchesDeclared (M.decl r31).switches := hg
  have h0 := h34.1 0 0 1 rfl 0 domainAtSw31_zero
  have hsw : (M.decl r31).switches 0 1 = false := by
    simp only [r31, CodeModel.decl,
      decl_switches_printTextOf (fun d hd => absurd hd List.not_mem_nil)
        r31_textOk r31_ne, List.any_nil, Bool.false_or,
      show decide ((0 : Nat) = 1) = false from rfl]
  rw [hsw] at h0
  exact Bool.false_ne_true h0

end Gabbro.Core.Goal.M1.RefAB3
