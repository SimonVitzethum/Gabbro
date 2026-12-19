module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists1.ListsB1
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-- The events of context `0` in the spawn execution are its three events. -/
theorem eventsOfSpawn6_zero :
    xSpawn6.EventsOf 0 [(0, spawnEv6), (1, tickEvN), (2, touchEvN)] := by
  have hpo : ∀ {a b : Nat} {ea eb : Ev}, a < b → evsSpawn6[a]? = some ea →
      evsSpawn6[b]? = some eb → ea.ctx = eb.ctx → ea.ofHw = false → eb.ofHw = false →
      Hb xSpawn6 a b := by
    intro a b ea eb hlt ha hb hctx hfa hfb
    exact Hb.po ⟨hlt, ea, eb, ha, hb, hctx, hfa, hfb⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi hdisj
    have hi3 : i < 3 := (List.getElem_of_getElem? hi).1
    have hc := evsSpawn6_cases hi
    rcases hc with rfl | rfl | rfl <;> interval_cases i <;>
      first
        | exact List.mem_cons_self
        | exact List.mem_cons_of_mem _ List.mem_cons_self
        | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        | (rw [show xSpawn6.event 0 = some spawnEv6 from rfl] at hi; cases hi)
        | (rw [show xSpawn6.event 1 = some tickEvN from rfl] at hi; cases hi)
        | (rw [show xSpawn6.event 2 = some touchEvN from rfl] at hi; cases hi)
  · intro p hp
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  · apply List.Pairwise.cons
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact hpo (by omega) rfl rfl rfl rfl rfl
    · apply List.Pairwise.cons
      · intro p hp
        simp only [List.mem_singleton, List.not_mem_nil, or_false] at hp
        subst hp
        exact hpo (by omega) rfl rfl rfl rfl rfl
      · exact List.Pairwise.cons (fun a ha => absurd ha List.not_mem_nil) List.Pairwise.nil

/-- A positive context has no events in a list whose events all lie in
    context `0` and none of which is a crash. -/
theorem eventsOf_empty_of_ctx0 {evs : List Ev} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    {c : Ctx} (hc : c ≠ 0)
    (hctx0 : ∀ (i : Nat) (e : Ev), evs[i]? = some e → e.ctx = 0)
    (hnoCrash : ∀ (i : Nat), evs[i]? ≠ some (.crash : Ev)) :
    (Execution.ofList evs dom dur).EventsOf c [] := by
  refine ⟨?_, fun p hp => absurd hp List.not_mem_nil, List.Pairwise.nil⟩
  intro i e hi hdisj
  rcases hdisj with ⟨hctx, -⟩ | hcr
  · exact absurd (hctx.symm.trans (hctx0 i e hi)) hc
  · exact (hnoCrash i (hcr ▸ hi)).elim

/-- The thread of context `0` for the spawn of `r6`: the spawn, its tick and
    its touch. -/
theorem threadSpawn6 {M : CodeModel} (hE : M.elaborate = elaborateText) {hw : Hw}
    (hdur : ∀ ins w v, hw.dur ins w v = 1)
    (htouch : ∀ w ins t, hw.touch w ins t = 0) (tcell : ∀ d, hw.timingCell d = 0) :
    Thread xSpawn6 (M.code r6) hw 0 (TCtl.init (M.code r6) 0)
      [(0, spawnEv6), (1, tickEvN), (2, touchEvN)] := by
  have hcode : M.code r6 = elaborateText r6 :=
    code_eq_elaborate hE (devices_printNil r6_textOk r6_ne)
  have hpc : (TCtl.init (M.code r6) 0).pc = 0 := by
    show (M.code r6).entry 0 = 0
    rw [hcode]
    exact entry_printTextOf_default (fun d hd => absurd hd List.not_mem_nil)
      r6_textOk r6_ne 0 (by rfl)
  have hinstr : (M.code r6).instr (TCtl.init (M.code r6) 0).pc = some (.spawn 0 0) := by
    rw [hpc, hcode]
    have h0 := elaborateText_printTextOf_instr r6_textOk r6_ne (i := 0)
      (s := .spawn (.num 0) 0) (by simp only [r6S, List.getElem?_cons_zero])
    simpa only [r6, elaborateStmt, elaborateOperand, List.length_nil] using h0
  have hemits : Emits xSpawn6 hw (fun ins' => hw.dur ins' 0
        ((TCtl.init (M.code r6) 0).atJoin (M.code r6).joinAt |>.view ins')) 0 0
      ((TCtl.init (M.code r6) 0).atJoin (M.code r6).joinAt)
      (.spawn 0 0) spawnEv6
      (((TCtl.init (M.code r6) 0).atJoin (M.code r6).joinAt).next) :=
    Emits.spawn 0 0
  have hrest : Thread xSpawn6 (M.code r6) hw 0
      { ((TCtl.init (M.code r6) 0).atJoin (M.code r6).joinAt).next with
        owed := some ⟨.spawn 0 0,
          (TCtl.init (M.code r6) 0).view (.spawn 0 0),
          (TCtl.init (M.code r6) 0).touchOf
            (((TCtl.init (M.code r6) 0).atJoin (M.code r6).joinAt).next)
            (.spawn 0 0), hw.timingCell 0, 0, false⟩ }
      [(1, tickEvN), (2, touchEvN)] := by
    have hu : xSpawn6.uarchAt 1 (hw.timingCell 0) = 0 := by
      rw [tcell 0]
      rfl
    have htick : Thread xSpawn6 (M.code r6) hw 0
        { ((TCtl.init (M.code r6) 0).atJoin (M.code r6).joinAt).next with
          owed := some ⟨.spawn 0 0,
            (TCtl.init (M.code r6) 0).view (.spawn 0 0),
            (TCtl.init (M.code r6) 0).touchOf
              (((TCtl.init (M.code r6) 0).atJoin (M.code r6).joinAt).next)
              (.spawn 0 0), hw.timingCell 0, 0, true⟩ }
        [(2, touchEvN)] := by
      rw [show touchEvN = .touch 0 (hw.timingCell 0)
          (hw.touch (xSpawn6.uarchAt 2 (hw.timingCell 0)) (.spawn 0 0)
            ((TCtl.init (M.code r6) 0).touchOf
              (((TCtl.init (M.code r6) 0).atJoin (M.code r6).joinAt).next)
              (.spawn 0 0))) from by
        simp only [touchEvN, tcell 0, htouch]]
      exact @Thread.touch xSpawn6 (M.code r6) hw 0 _ ⟨.spawn 0 0,
            (TCtl.init (M.code r6) 0).view (.spawn 0 0),
            (TCtl.init (M.code r6) 0).touchOf
              (((TCtl.init (M.code r6) 0).atJoin (M.code r6).joinAt).next)
              (.spawn 0 0), hw.timingCell 0, 0, true⟩
        2 [] rfl rfl (Thread.done _)
    rw [show tickEvN = .tick 0 (hw.dur (.spawn 0 0) 0
        ((TCtl.init (M.code r6) 0).view (.spawn 0 0))) false from by
      simp only [tickEvN, hdur]]
    exact @Thread.tick xSpawn6 (M.code r6) hw 0 _ ⟨.spawn 0 0,
            (TCtl.init (M.code r6) 0).view (.spawn 0 0),
            (TCtl.init (M.code r6) 0).touchOf
              (((TCtl.init (M.code r6) 0).atJoin (M.code r6).joinAt).next)
              (.spawn 0 0), hw.timingCell 0, 0, false⟩
        1 [(2, touchEvN)] rfl rfl hu htick
  exact Thread.emit 0 0 rfl hinstr hemits domainAtSpawn6_zero hrest

/-- The thread of context `0` for the two asks of `r8`. -/
theorem threadAsk8 {M : CodeModel} (hE : M.elaborate = elaborateText) {hw : Hw}
    (hdur : ∀ ins w v, hw.dur ins w v = 1)
    (htouch : ∀ w ins t, hw.touch w ins t = 0) (tcell : ∀ d, hw.timingCell d = 0) :
    Thread xAsk8 (M.code r8) hw 0 (TCtl.init (M.code r8) 0)
      [(0, askEv8), (1, tickEvN), (2, touchEvN), (3, askEv8), (4, tickEvN), (5, touchEvN)] := by
  have hcode : M.code r8 = elaborateText r8 :=
    code_eq_elaborate hE (devices_printNil r8_textOk r8_ne)
  have hpc0 : (TCtl.init (M.code r8) 0).pc = 0 := by
    show (M.code r8).entry 0 = 0
    rw [hcode]
    exact entry_printTextOf_default (fun d hd => absurd hd List.not_mem_nil)
      r8_textOk r8_ne 0 (by rfl)
  have hinstr0 : (M.code r8).instr (TCtl.init (M.code r8) 0).pc = some (.ask 0) := by
    rw [hpc0, hcode]
    have h0 := elaborateText_printTextOf_instr r8_textOk r8_ne (i := 0)
      (s := .ask (.num 0)) (by simp only [r8S, List.getElem?_cons_zero])
    simpa only [r8, elaborateStmt, elaborateOperand, List.length_nil] using h0
  set t0 : TCtl := (TCtl.init (M.code r8) 0).atJoin (M.code r8).joinAt with ht0
  set t1 : TCtl := t0.next with ht1
  have hpc1 : t1.pc = 1 := by
    show t0.pc + 1 = 1
    rw [show t0.pc = 0 from hpc0]
  have hinstr1 : (M.code r8).instr (t1.atJoin (M.code r8).joinAt).pc = some (.ask 0) := by
    show (M.code r8).instr t1.pc = some (.ask 0)
    rw [hpc1, hcode]
    have h0 := elaborateText_printTextOf_instr r8_textOk r8_ne (i := 1)
      (s := .ask (.num 0))
      (by simp only [r8S, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [r8, elaborateStmt, elaborateOperand, List.length_nil] using h0
  have hemits0 : Emits xAsk8 hw (fun ins' => hw.dur ins' 0 (t0.view ins')) 0 0 t0
      (.ask 0) askEv8 t1 :=
    Emits.ask 0
  have hemits1 : Emits xAsk8 hw (fun ins' => hw.dur ins' 0
        ((t1.atJoin (M.code r8).joinAt).view ins')) 0 3
      (t1.atJoin (M.code r8).joinAt) (.ask 0) askEv8
      ((t1.atJoin (M.code r8).joinAt).next) :=
    Emits.ask 0
  have hdom0 : xAsk8.DomainAt 0 0 0 := domainAtAsk8 0
  have hdom3 : xAsk8.DomainAt 0 3 0 := domainAtAsk8 3
  have hrest2 : Thread xAsk8 (M.code r8) hw 0
      { (t1.atJoin (M.code r8).joinAt).next with
        owed := some ⟨.ask 0, t1.view (.ask 0),
          t1.touchOf ((t1.atJoin (M.code r8).joinAt).next) (.ask 0),
          hw.timingCell 0, 0, false⟩ }
      [(4, tickEvN), (5, touchEvN)] := by
    have hu4 : xAsk8.uarchAt 4 (hw.timingCell 0) = 0 := by
      rw [tcell 0]
      rfl
    have htick2 : Thread xAsk8 (M.code r8) hw 0
        { (t1.atJoin (M.code r8).joinAt).next with
          owed := some ⟨.ask 0, t1.view (.ask 0),
            t1.touchOf ((t1.atJoin (M.code r8).joinAt).next) (.ask 0),
            hw.timingCell 0, 0, true⟩ }
        [(5, touchEvN)] := by
      rw [show touchEvN = .touch 0 (hw.timingCell 0)
          (hw.touch (xAsk8.uarchAt 5 (hw.timingCell 0)) (.ask 0)
            (t1.touchOf ((t1.atJoin (M.code r8).joinAt).next) (.ask 0))) from by
        simp only [touchEvN, tcell 0, htouch]]
      exact @Thread.touch xAsk8 (M.code r8) hw 0 _ ⟨.ask 0, t1.view (.ask 0),
            t1.touchOf ((t1.atJoin (M.code r8).joinAt).next) (.ask 0),
            hw.timingCell 0, 0, true⟩
        5 [] rfl rfl (Thread.done _)
    rw [show tickEvN = .tick 0 (hw.dur (.ask 0) 0 (t1.view (.ask 0))) false from by
      simp only [tickEvN, hdur]]
    exact @Thread.tick xAsk8 (M.code r8) hw 0
        { (t1.atJoin (M.code r8).joinAt).next with owed := some ⟨.ask 0, t1.view (.ask 0),
          t1.touchOf ((t1.atJoin (M.code r8).joinAt).next) (.ask 0),
          hw.timingCell 0, 0, false⟩ }
        ⟨.ask 0, t1.view (.ask 0),
          t1.touchOf ((t1.atJoin (M.code r8).joinAt).next) (.ask 0),
          hw.timingCell 0, 0, false⟩
      4 [(5, touchEvN)] rfl rfl hu4 htick2
  have hemit2 : Thread xAsk8 (M.code r8) hw 0 { t1 with owed := none }
      [(3, askEv8), (4, tickEvN), (5, touchEvN)] :=
    Thread.emit 0 0 rfl hinstr1 hemits1 hdom3 hrest2
  have hrest1 : Thread xAsk8 (M.code r8) hw 0
      { t1 with owed := some ⟨.ask 0, (TCtl.init (M.code r8) 0).view (.ask 0),
        (TCtl.init (M.code r8) 0).touchOf t1 (.ask 0), hw.timingCell 0, 0, false⟩ }
      [(1, tickEvN), (2, touchEvN), (3, askEv8), (4, tickEvN), (5, touchEvN)] := by
    have hu1 : xAsk8.uarchAt 1 (hw.timingCell 0) = 0 := by
      rw [tcell 0]
      rfl
    have htick1 : Thread xAsk8 (M.code r8) hw 0
        { t1 with owed := some ⟨.ask 0, (TCtl.init (M.code r8) 0).view (.ask 0),
          (TCtl.init (M.code r8) 0).touchOf t1 (.ask 0), hw.timingCell 0, 0, true⟩ }
        [(2, touchEvN), (3, askEv8), (4, tickEvN), (5, touchEvN)] := by
      nth_rewrite 1 [show touchEvN = .touch 0 (hw.timingCell 0)
          (hw.touch (xAsk8.uarchAt 2 (hw.timingCell 0)) (.ask 0)
            ((TCtl.init (M.code r8) 0).touchOf t1 (.ask 0))) from by
        simp only [touchEvN, tcell 0, htouch]]
      exact @Thread.touch xAsk8 (M.code r8) hw 0
        { t1 with owed := some ⟨.ask 0, (TCtl.init (M.code r8) 0).view (.ask 0),
            (TCtl.init (M.code r8) 0).touchOf t1 (.ask 0), hw.timingCell 0, 0, true⟩ }
        ⟨.ask 0, (TCtl.init (M.code r8) 0).view (.ask 0),
            (TCtl.init (M.code r8) 0).touchOf t1 (.ask 0), hw.timingCell 0, 0, true⟩
        2 [(3, askEv8), (4, tickEvN), (5, touchEvN)] rfl rfl hemit2
    nth_rewrite 1 [show tickEvN = .tick 0 (hw.dur (.ask 0) 0
        ((TCtl.init (M.code r8) 0).view (.ask 0))) false from by
      simp only [tickEvN, hdur]]
    exact @Thread.tick xAsk8 (M.code r8) hw 0
        { t1 with owed := some ⟨.ask 0, (TCtl.init (M.code r8) 0).view (.ask 0),
            (TCtl.init (M.code r8) 0).touchOf t1 (.ask 0), hw.timingCell 0, 0, false⟩ }
        ⟨.ask 0, (TCtl.init (M.code r8) 0).view (.ask 0),
            (TCtl.init (M.code r8) 0).touchOf t1 (.ask 0), hw.timingCell 0, 0, false⟩
      1 [(2, touchEvN), (3, askEv8), (4, tickEvN), (5, touchEvN)] rfl rfl hu1 htick1
  exact Thread.emit 0 0 rfl hinstr0 hemits0 hdom0 hrest1

/-- The ask-twice execution of `r8` is an execution of B. -/
theorem execsB_ask8 {M : CodeModel} (hE : M.elaborate = elaborateText) {hw : Hw}
    (hdur : ∀ ins w v, hw.dur ins w v = 1)
    (htouch : ∀ w ins t, hw.touch w ins t = 0) (tcell : ∀ d, hw.timingCell d = 0)
    (hmca : hw.mca = false) (hout : ∀ c, (M.decl r8).outside c = false) :
    M.execsB r8 hw xAsk8 := by
  have hpre : ∀ j c₀ hs shp, xAsk8.event j = some (.preempt c₀ 0 hs shp) →
      ∀ p ∈ [(0, askEv8), (1, tickEvN), (2, touchEvN), (3, askEv8), (4, tickEvN),
        (5, touchEvN)], j < p.1 →
      (∃ m, p.2 = .recv 0 m) ∨ p.2 = .crash ∨
        ∃ k, j < k ∧ k < p.1 ∧ xAsk8.event k = some .crash :=
    fun j c₀ hs hj => (evsAsk8_no_preempt hj).elim
  have hpre2 : ∀ j c₀ hs shp, xAsk8.event j = some (.preempt c₀ 0 hs shp) →
      ∀ p ∈ [(0, askEv8), (1, tickEvN), (2, touchEvN), (3, askEv8), (4, tickEvN),
        (5, touchEvN)], p.1 < j →
      (∀ q ∈ [(0, askEv8), (1, tickEvN), (2, touchEvN), (3, askEv8), (4, tickEvN),
        (5, touchEvN)], p.1 < q.1 → q.1 < j → ∃ m, q.2 = .recv 0 m) →
      (∃ m, p.2 = .recv 0 m) ∨ p.2 = .crash ∨ (∃ cell w, p.2 = .touch 0 cell w) ∨
        (∃ pc n cell w sc ds, p.2 = .spec 0 pc n cell w sc ds) ∨
        ∃ pc r v h, p.2 = .glitch 0 pc r v h :=
    fun j c₀ hs hj => (evsAsk8_no_preempt hj).elim
  refine ⟨⟨ofList_wellFormed_any, ?_, runtimeAsk8,
    fun i l v hi => (evsAsk8_no_fault hi).elim,
    fun i hi => (evsAsk8_no_crash hi).elim,
    fun hm => absurd hm (by rw [hmca]; exact Bool.false_ne_true),
    fun i cell w hi => (evsAsk8_no_noise hi).elim,
    fun i l hi => (evsAsk8_no_writeBack hi).elim,
    fun i l hi => (evsAsk8_no_drainDev hi).elim,
    fun i hh e hi => (evsAsk8_no_devWrite hi).elim, ?_, rfl⟩,
    rfl, fun i c m hi => (evsAsk8_no_recv hi).elim,
    fun i hh e a d hi => (evsAsk8_no_access hi).elim,
    fun i l v hi => (evsAsk8_no_fault hi).elim,
    fun i c base size gen owner label kind purpose du ly shp hi =>
      (evsAsk8_no_alloc hi).elim⟩
  · funext c
    show (0 : Nat) = domainsOfText r8 c
    rw [show r8 = printTextOf [] r8S from rfl,
      domainsOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) r8_textOk r8_ne]
    rfl
  · intro c
    by_cases hc : c = 0
    · subst hc
      exact ⟨[(0, askEv8), (1, tickEvN), (2, touchEvN), (3, askEv8), (4, tickEvN),
          (5, touchEvN)], eventsOfAsk8_zero,
        fun _ => ⟨threadAsk8 hE hdur htouch tcell, fun hne => absurd rfl hne, hpre, hpre2⟩,
        fun ht => absurd ht (by rw [hout 0]; exact Bool.false_ne_true)⟩
    · have hpreC : ∀ j c₀ hs shp, xAsk8.event j = some (.preempt c₀ c hs shp) →
          ∀ p ∈ ([] : List (Nat × Ev)), j < p.1 →
          (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨
            ∃ k, j < k ∧ k < p.1 ∧ xAsk8.event k = some .crash :=
        fun j c₀ hs hj => (evsAsk8_no_preempt hj).elim
      have hpreC2 : ∀ j c₀ hs shp, xAsk8.event j = some (.preempt c₀ c hs shp) →
          ∀ p ∈ ([] : List (Nat × Ev)), p.1 < j →
          (∀ q ∈ ([] : List (Nat × Ev)), p.1 < q.1 → q.1 < j →
            ∃ m, q.2 = .recv c m) →
          (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨ (∃ cell w, p.2 = .touch c cell w) ∨
            (∃ pc n cell w sc ds, p.2 = .spec c pc n cell w sc ds) ∨
            ∃ pc r v h, p.2 = .glitch c pc r v h :=
        fun j c₀ hs hj => (evsAsk8_no_preempt hj).elim
      have hctx0 : ∀ (i : Nat) (e : Ev), evsAsk8[i]? = some e → e.ctx = 0 := by
        intro i e hi
        have hcc := evsAsk8_cases hi
        rcases hcc with rfl | rfl | rfl <;> rfl
      exact ⟨[], eventsOf_empty_of_ctx0 hc hctx0 (fun i hi => evsAsk8_no_crash hi),
        fun _ => ⟨Thread.done _, fun _ p hp => absurd hp List.not_mem_nil, hpreC, hpreC2⟩,
        fun ht => absurd ht (by rw [hout c]; exact Bool.false_ne_true)⟩

/-- The spawn execution of `r6` is an execution of B. -/
theorem execsB_spawn6 {M : CodeModel} (hE : M.elaborate = elaborateText) {hw : Hw}
    (hdur : ∀ ins w v, hw.dur ins w v = 1)
    (htouch : ∀ w ins t, hw.touch w ins t = 0) (tcell : ∀ d, hw.timingCell d = 0)
    (hmca : hw.mca = false) (hout : ∀ c, (M.decl r6).outside c = false) :
    M.execsB r6 hw xSpawn6 := by
  have hpre : ∀ j c₀ hs shp, xSpawn6.event j = some (.preempt c₀ 0 hs shp) →
      ∀ p ∈ [(0, spawnEv6), (1, tickEvN), (2, touchEvN)], j < p.1 →
      (∃ m, p.2 = .recv 0 m) ∨ p.2 = .crash ∨
        ∃ k, j < k ∧ k < p.1 ∧ xSpawn6.event k = some .crash :=
    fun j c₀ hs hj => (evsSpawn6_no_preempt hj).elim
  have hpre2 : ∀ j c₀ hs shp, xSpawn6.event j = some (.preempt c₀ 0 hs shp) →
      ∀ p ∈ [(0, spawnEv6), (1, tickEvN), (2, touchEvN)], p.1 < j →
      (∀ q ∈ [(0, spawnEv6), (1, tickEvN), (2, touchEvN)], p.1 < q.1 → q.1 < j →
        ∃ m, q.2 = .recv 0 m) →
      (∃ m, p.2 = .recv 0 m) ∨ p.2 = .crash ∨ (∃ cell w, p.2 = .touch 0 cell w) ∨
        (∃ pc n cell w sc ds, p.2 = .spec 0 pc n cell w sc ds) ∨
        ∃ pc r v h, p.2 = .glitch 0 pc r v h :=
    fun j c₀ hs hj => (evsSpawn6_no_preempt hj).elim
  refine ⟨⟨ofList_wellFormed_any, ?_, runtimeSpawn6,
    fun i l v hi => (evsSpawn6_no_fault hi).elim,
    fun i hi => (evsSpawn6_no_crash hi).elim,
    fun hm => absurd hm (by rw [hmca]; exact Bool.false_ne_true),
    fun i cell w hi => (evsSpawn6_no_noise hi).elim,
    fun i l hi => (evsSpawn6_no_writeBack hi).elim,
    fun i l hi => (evsSpawn6_no_drainDev hi).elim,
    fun i hh e hi => (evsSpawn6_no_devWrite hi).elim, ?_, rfl⟩,
    rfl, fun i c m hi => (evsSpawn6_no_recv hi).elim,
    fun i hh e a d hi => (evsSpawn6_no_access hi).elim,
    fun i l v hi => (evsSpawn6_no_fault hi).elim,
    fun i c base size gen owner label kind purpose du ly shp hi =>
      (evsSpawn6_no_alloc hi).elim⟩
  · funext c
    show (0 : Nat) = domainsOfText r6 c
    rw [show r6 = printTextOf [] r6S from rfl,
      domainsOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) r6_textOk r6_ne]
    rfl
  · intro c
    by_cases hc : c = 0
    · subst hc
      exact ⟨[(0, spawnEv6), (1, tickEvN), (2, touchEvN)], eventsOfSpawn6_zero,
        fun _ => ⟨threadSpawn6 hE hdur htouch tcell, fun hne => absurd rfl hne, hpre, hpre2⟩,
        fun ht => absurd ht (by rw [hout 0]; exact Bool.false_ne_true)⟩
    · have hpreC : ∀ j c₀ hs shp, xSpawn6.event j = some (.preempt c₀ c hs shp) →
          ∀ p ∈ ([] : List (Nat × Ev)), j < p.1 →
          (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨
            ∃ k, j < k ∧ k < p.1 ∧ xSpawn6.event k = some .crash :=
        fun j c₀ hs hj => (evsSpawn6_no_preempt hj).elim
      have hpreC2 : ∀ j c₀ hs shp, xSpawn6.event j = some (.preempt c₀ c hs shp) →
          ∀ p ∈ ([] : List (Nat × Ev)), p.1 < j →
          (∀ q ∈ ([] : List (Nat × Ev)), p.1 < q.1 → q.1 < j →
            ∃ m, q.2 = .recv c m) →
          (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨ (∃ cell w, p.2 = .touch c cell w) ∨
            (∃ pc n cell w sc ds, p.2 = .spec c pc n cell w sc ds) ∨
            ∃ pc r v h, p.2 = .glitch c pc r v h :=
        fun j c₀ hs hj => (evsSpawn6_no_preempt hj).elim
      have hctx0 : ∀ (i : Nat) (e : Ev), evsSpawn6[i]? = some e → e.ctx = 0 := by
        intro i e hi
        have hcc := evsSpawn6_cases hi
        rcases hcc with rfl | rfl | rfl <;> rfl
      exact ⟨[], eventsOf_empty_of_ctx0 hc hctx0 (fun i hi => evsSpawn6_no_crash hi),
        fun _ => ⟨Thread.done _, fun _ p hp => absurd hp List.not_mem_nil, hpreC, hpreC2⟩,
        fun ht => absurd ht (by rw [hout c]; exact Bool.false_ne_true)⟩

theorem askCount3_of {x : Execution}
    (hev0 : x.event 0 = some askEv8) (hev1 : x.event 1 = some tickEvN)
    (hev2 : x.event 2 = some touchEvN)
    (hnc : ∀ k, ¬ x.CrashBetween k 3) :
    x.askCount 3 0 0 = 1 := by
  classical
  have hdec0 : decide (x.CrashBetween 0 3) = false := decide_eq_false (hnc 0)
  have hr : List.range 3 = [0, 1, 2] := rfl
  simp only [Execution.askCount, hr, List.countP_cons, List.countP_nil, hev0, hev1, hev2,
    askEv8, tickEvN, touchEvN, hdec0, Bool.and_true, Bool.and_false, Bool.not_false,
    ↓reduceIte]
  simp only [show ((0 : Nat) == 0) = true from rfl, Bool.and_true, reduceCtorEq,
    eq_self_iff_true, if_true, if_false]

theorem recvCount3_of {x : Execution}
    (hev0 : x.event 0 = some askEv8) (hev1 : x.event 1 = some tickEvN)
    (hev2 : x.event 2 = some touchEvN) :
    x.recvCount 3 0 0 = 0 := by
  classical
  have hr : List.range 3 = [0, 1, 2] := rfl
  simp only [Execution.recvCount, hr, List.countP_cons, List.countP_nil, hev0, hev1, hev2,
    askEv8, tickEvN, touchEvN]
  simp only [reduceCtorEq, if_true, if_false]

/-- NV:230 index `29` (`AskOnce`): the second ask of `r8` stands before any
    answer, so its ask count exceeds its receive count. -/
theorem k3m1_nv230_j29 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r8 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ x, M.execsB p h x ∧ ¬ (M.BList p h x).getD 29 True := by
  obtain ⟨h, hplat, _, _, _, hblind, hpage, _, _, _, _, _, hdurE, htouchE, _, htcellE, _,
      hmcaE, hholds⟩ :=
    refHwExists
  have hdur : ∀ ins w v, h.dur ins w v = 1 := fun ins w v => by rw [hdurE]
  have htouch : ∀ w ins t, h.touch w ins t = 0 := fun w ins t => by rw [htouchE]
  have tcell : ∀ d, h.timingCell d = 0 := fun d => by rw [htcellE]
  have houtall : ∀ c, (M.decl r8).outside c = false := by
    intro c
    show (Decl.ofText (printTextOf [] r8S)).outside c = false
    rw [decl_outside_printTextOf (fun d hd => absurd hd List.not_mem_nil) r8_textOk r8_ne]
    rfl
  have hrow : ∀ i ∈ rowsOfText r8, (catalogue i).holds h := by
    intro i hi
    have h1 : rowsOfText r8 = [] := by
      show rowsOfText (printTextOf [] r8S) = []
      rw [rowsOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) r8_textOk r8_ne]
      rfl
    rw [h1] at hi
    exact absurd hi List.not_mem_nil
  have hos : osOfText r8 = 0 := by
    show osOfText (printTextOf [] r8S) = 0
    rw [osOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) r8_textOk r8_ne]
    rfl
  have hrowsH : M.rowsHold r8 h :=
    rowsHold_printHeader hE (fun d hd => absurd hd List.not_mem_nil) r8_textOk r8_ne hplat
      hblind hholds hrow hos
  refine ⟨r8, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true], r8_wellFormed,
    hrowsH, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), xAsk8,
    execsB_ask8 hE hdur htouch tcell hmcaE houtall, ?_⟩
  intro hg
  have h29 : AskOnce xAsk8 := hg
  have hle := h29 3 0 0 rfl
  have hnc : ∀ k, ¬ xAsk8.CrashBetween k 3 := by
    intro k hk
    obtain ⟨k', hk', -, -⟩ := hk
    exact evsAsk8_no_crash hk'
  have hr : List.range 3 = [0, 1, 2] := rfl
  have hev0 : xAsk8.event 0 = some askEv8 := rfl
  have hev1 : xAsk8.event 1 = some tickEvN := rfl
  have hev2 : xAsk8.event 2 = some touchEvN := rfl
  rw [askCount3_of hev0 hev1 hev2 hnc, recvCount3_of hev0 hev1 hev2] at hle
  omega

/-- NV:230 index `30` (`SpawnsConfined`): the spawn of `r6` spawns context
    `0`, which already runs. -/
theorem k3m1_nv230_j30 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r6 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ x, M.execsB p h x ∧ ¬ (M.BList p h x).getD 30 True := by
  obtain ⟨h, hplat, _, _, _, hblind, hpage, _, _, _, _, _, hdurE, htouchE, _, htcellE, _,
      hmcaE, hholds⟩ :=
    refHwExists
  have hdur : ∀ ins w v, h.dur ins w v = 1 := fun ins w v => by rw [hdurE]
  have htouch : ∀ w ins t, h.touch w ins t = 0 := fun w ins t => by rw [htouchE]
  have tcell : ∀ d, h.timingCell d = 0 := fun d => by rw [htcellE]
  have houtall : ∀ c, (M.decl r6).outside c = false := by
    intro c
    show (Decl.ofText (printTextOf [] r6S)).outside c = false
    rw [decl_outside_printTextOf (fun d hd => absurd hd List.not_mem_nil) r6_textOk r6_ne]
    rfl
  have hrow : ∀ i ∈ rowsOfText r6, (catalogue i).holds h := by
    intro i hi
    have h1 : rowsOfText r6 = [] := by
      show rowsOfText (printTextOf [] r6S) = []
      rw [rowsOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) r6_textOk r6_ne]
      rfl
    rw [h1] at hi
    exact absurd hi List.not_mem_nil
  have hos : osOfText r6 = 0 := by
    show osOfText (printTextOf [] r6S) = 0
    rw [osOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) r6_textOk r6_ne]
    rfl
  have hrowsH : M.rowsHold r6 h :=
    rowsHold_printHeader hE (fun d hd => absurd hd List.not_mem_nil) r6_textOk r6_ne hplat
      hblind hholds hrow hos
  refine ⟨r6, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true], r6_wellFormed,
    hrowsH, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), xSpawn6,
    execsB_spawn6 hE hdur htouch tcell hmcaE houtall, ?_⟩
  intro hg
  have h30 : SpawnsConfined xSpawn6 (M.decl r6).device := hg
  obtain ⟨hsp, -, -⟩ := h30
  exact hsp 0 0 0 rfl

end Gabbro.Core.Goal.M1.RefAB3
