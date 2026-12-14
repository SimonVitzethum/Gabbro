module

public import Core.Trusted.Proofs.K3.M1.RefNamed.Shares296

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The thread classification and the shares refuter over B (NV:296), continued from
  `Shares296`: every thread of the constant/jump loop has only non-synchronising
  events, since its instructions are silent.
-/

/-- Every thread of `r294` from a state at one of its three relevant addresses has
    only non-synchronising events, and its end state is again at such an address:
    the constant and jump are silent, so no event is ever emitted. -/
theorem thread296_class {M : CodeModel} (hE : M.elaborate = elaborateText) {hw : Hw}
    (hout : ∀ c, (M.decl r294).outside c = false)
    {x : Execution} {c : Ctx} {t : TCtl} {evs : List (Nat × Ev)}
    (ht : Thread x (M.code r294) hw c t evs)
    (hpc : t.pc = 0 ∨ t.pc = 1 ∨ t.pc = 2 ∨ t.pc = 3) :
    (t.pc = 0 ∨ t.pc = 1 ∨ t.pc = 2 ∨ t.pc = 3) ∧
      ∀ p ∈ evs, p.2.synchronizes (M.decl r294).outside = false := by
  induction ht with
  | done t =>
    exact ⟨hpc, fun p hp => (List.not_mem_nil hp).elim⟩
  | silent _ _ _ hinstr hsilent _ _ ih =>
    obtain (⟨hpc1, hins⟩ | ⟨hpc2, hins⟩) := r294_code_cases hE hinstr
    · subst hins
      cases hsilent with
      | const _ _ =>
        refine ⟨?_, ?_⟩
        · have hsucc : (t.put 0 7 t.ctlLab).next.pc = 2 := by
            simp only [TCtl.next, TCtl.put, hpc1]
          exact ih (Or.inr (Or.inr (Or.inl hsucc)))
        · intro p hp
          exact (ih (Or.inr (Or.inr (Or.inl (show (t.put 0 7 t.ctlLab).next.pc = 2 by
            simp only [TCtl.next, TCtl.put, hpc1]))))).2 p hp
    · subst hins
      cases hsilent with
      | jump k =>
        refine ⟨?_, ?_⟩
        · have hsucc : ({ t with pc := k } : TCtl).pc = 1 := rfl
          exact ih (Or.inr (Or.inl hsucc))
        · intro p hp
          exact (ih (Or.inr (Or.inl (rfl : ({ t with pc := k } : TCtl).pc = 1)))).2 p hp
  | emit _ _ _ hinstr hemits _ _ _ =>
    obtain (⟨-, hins⟩ | ⟨-, hins⟩) := r294_code_cases hE hinstr
    · subst hins
      cases hemits
    · subst hins
      cases hemits
  | tick _ _ _ _ ih =>
    refine ⟨ih hpc |>.1, ?_⟩
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp only [Ev.synchronizes]
    · exact (ih hpc).2 p hp
  | touch _ _ ih =>
    refine ⟨ih hpc |>.1, ?_⟩
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp only [Ev.synchronizes]
    · exact (ih hpc).2 p hp
  | spec _ _ _ _ _ _ _ ih =>
    refine ⟨ih hpc |>.1, ?_⟩
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp only [Ev.synchronizes]
    · exact (ih hpc).2 p hp
  | stop _ _ hinstr _ _ =>
    obtain (⟨-, hins⟩ | ⟨-, hins⟩) := r294_code_cases hE hinstr
    · cases hins
    · cases hins
  | stopCrash _ _ hinstr _ _ _ ih =>
    obtain (⟨-, hins⟩ | ⟨-, hins⟩) := r294_code_cases hE hinstr
    · cases hins
    · cases hins
  | answer _ ih =>
    refine ⟨ih hpc |>.1, ?_⟩
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp only [Ev.synchronizes]
    · exact (ih hpc).2 p hp
  | crash _ ih =>
    refine ⟨?_, ?_⟩
    · have hentry : (TCtl.init (M.code r294) c).pc = 1 := by
        simp only [TCtl.init, r294_entry_all hE c]
      exact (ih (Or.inr (Or.inl hentry))).1
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · simp only [Ev.synchronizes]
      · exact (ih (Or.inr (Or.inl (by
          simp only [TCtl.init, r294_entry_all hE c])))).2 p hp
  | glitch _ _ _ ih =>
    refine ⟨ih hpc |>.1, ?_⟩
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp only [Ev.synchronizes]
    · exact (ih hpc).2 p hp

/-- The empty execution of `r294` in B. -/
theorem execsB296_empty {M : CodeModel} (hE : M.elaborate = elaborateText) {hw : Hw} :
    M.execsB r294 hw (Execution.ofList [] (fun _ => 0) none) := by
  have hmem : ∀ (i : Nat) (e : Ev), ([] : List Ev)[i]? = some e →
      e = sendEvN ∨ e = noiseEvN ∨ e = tickEvN ∨ e = touchEvN := by
    intro i e hi
    rw [List.getElem?_nil] at hi
    cases hi
  have houtside : ∀ c, (M.decl r294).outside c = false := by
    intro c
    show (Decl.ofText (printTextOf r294D r294S)).outside c = false
    rw [decl_outside_printTextOf r294_declPrintable r294_textOk r294_ne]
    rfl
  refine ⟨⟨ofList_wellFormed [] _ (mem4_no_sw hmem), ?_, mem4_runtime hmem,
    fun i l v hi => (mem4_no_fault hmem hi).elim,
    fun i hi => (mem4_no_crash hmem hi).elim, fun _ => mem4_mca hmem,
    fun i cell w hi => by
      have h2 : ([] : List Ev)[i]? = some (.noise cell w) := hi
      rw [List.getElem?_nil] at h2
      cases h2,
    fun i l hi => (mem4_no_writeBack hmem hi).elim, ?_, rfl⟩,
    ?_, fun i c m hi => (mem4_no_recv hmem hi).elim,
    fun i hh e a d hi => (mem4_no_access hmem hi).elim,
    fun i l v hi => (mem4_no_fault hmem hi).elim,
    fun i c base size gen owner label kind purpose du ly hi =>
      (mem4_no_alloc hmem hi).elim⟩
  · funext c
    show (fun _ => 0) c = domainsOfText r294 c
    show (0 : Nat) = domainsOfText (printTextOf r294D r294S) c
    rw [domainsOfText_printTextOf r294_declPrintable r294_textOk r294_ne]
    rfl
  · intro c
    refine ⟨[], ⟨?_, fun p hp => absurd hp List.not_mem_nil, List.Pairwise.nil⟩,
      fun _ => ⟨Thread.done _, fun _ p hp => absurd hp List.not_mem_nil,
        fun j c₀ hs hj => (mem4_no_preempt hmem hj).elim,
        fun j c₀ hs hj => (mem4_no_preempt hmem hj).elim⟩,
      fun ht => absurd ht (by rw [houtside c]; exact Bool.false_ne_true)⟩
    intro i e hi _
    change ([] : List Ev)[i]? = some e at hi
    rw [List.getElem?_nil] at hi
    cases hi
  · show none = durableOfText r294
    show none = durableOfText (printTextOf r294D r294S)
    rw [durableOfText_printTextOf r294_declPrintable r294_textOk r294_ne]
    rfl

/-- The two-step execution of `r294` in B. -/
theorem execsB296 {M : CodeModel} (hE : M.elaborate = elaborateText) {hw : Hw}
    (hdur : ∀ ins w v, hw.dur ins w v = 1)
    (htouch : ∀ w ins t, hw.touch w ins t = 0) (tcell : ∀ d, hw.timingCell d = 0) :
    M.execsB r294 hw x296 := by
  have houtside : ∀ c, (M.decl r294).outside c = false := by
    intro c
    show (Decl.ofText (printTextOf r294D r294S)).outside c = false
    rw [decl_outside_printTextOf r294_declPrintable r294_textOk r294_ne]
    rfl
  have hthread : Thread x296 (M.code r294) hw 0 (TCtl.init (M.code r294) 0)
      [(0, tickEvN), (1, touchEvN), (2, tickEvN), (3, touchEvN)] :=
    thread296 hE hdur htouch tcell
  have hpre : ∀ j c₀ hs, x296.event j = some (.preempt c₀ 0 hs) →
      ∀ p ∈ [(0, tickEvN), (1, touchEvN), (2, tickEvN), (3, touchEvN)], j < p.1 →
      (∃ m, p.2 = .recv 0 m) ∨ p.2 = .crash ∨ ∃ k, j < k ∧ k < p.1 ∧
        x296.event k = some .crash :=
    fun j c₀ hs hj => (mem4_no_preempt evs296_mem hj).elim
  have hpre2 : ∀ j c₀ hs, x296.event j = some (.preempt c₀ 0 hs) →
      ∀ p ∈ [(0, tickEvN), (1, touchEvN), (2, tickEvN), (3, touchEvN)], p.1 < j →
      (∀ q ∈ [(0, tickEvN), (1, touchEvN), (2, tickEvN), (3, touchEvN)], p.1 < q.1 →
        q.1 < j → ∃ m, q.2 = .recv 0 m) →
      (∃ m, p.2 = .recv 0 m) ∨ p.2 = .crash ∨ (∃ cell w, p.2 = .touch 0 cell w) ∨
        (∃ pc n cell w sc ds, p.2 = .spec 0 pc n cell w sc ds) ∨
        ∃ pc r v h, p.2 = .glitch 0 pc r v h :=
    fun j c₀ hs hj => (mem4_no_preempt evs296_mem hj).elim
  refine ⟨⟨ofList_wellFormed evs296 _ (mem4_no_sw evs296_mem), ?_, mem4_runtime evs296_mem,
    fun i l v hi => (mem4_no_fault evs296_mem hi).elim,
    fun i hi => (mem4_no_crash evs296_mem hi).elim, fun _ => mem4_mca evs296_mem,
    fun i cell w hi => by
      have hc := evs296_cases hi
      rcases hc with h1 | h1 <;> simp only [tickEvN, touchEvN, reduceCtorEq] at h1,
    fun i l hi => (mem4_no_writeBack evs296_mem hi).elim, ?_, rfl⟩,
    ?_, fun i c m hi => (mem4_no_recv evs296_mem hi).elim,
    fun i hh e a d hi => (mem4_no_access evs296_mem hi).elim,
    fun i l v hi => (mem4_no_fault evs296_mem hi).elim,
    fun i c base size gen owner label kind purpose du ly hi =>
      (mem4_no_alloc evs296_mem hi).elim⟩
  · funext c
    show (fun _ => 0) c = domainsOfText r294 c
    show (0 : Nat) = domainsOfText (printTextOf r294D r294S) c
    rw [domainsOfText_printTextOf r294_declPrintable r294_textOk r294_ne]
    rfl
  · intro c
    by_cases hc : c = 0
    · subst hc
      exact ⟨[(0, tickEvN), (1, touchEvN), (2, tickEvN), (3, touchEvN)], eventsOf296_zero,
        fun _ => ⟨hthread, fun hne => absurd rfl hne, hpre, hpre2⟩,
        fun ht => absurd ht (by rw [houtside 0]; exact Bool.false_ne_true)⟩
    · have hpreC : ∀ j c₀ hs, x296.event j = some (.preempt c₀ c hs) →
          ∀ p ∈ ([] : List (Nat × Ev)), j < p.1 →
          (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨ ∃ k, j < k ∧ k < p.1 ∧
            x296.event k = some .crash :=
        fun j c₀ hs hj => (mem4_no_preempt evs296_mem hj).elim
      have hpreC2 : ∀ j c₀ hs, x296.event j = some (.preempt c₀ c hs) →
          ∀ p ∈ ([] : List (Nat × Ev)), p.1 < j →
          (∀ q ∈ ([] : List (Nat × Ev)), p.1 < q.1 → q.1 < j → ∃ m, q.2 = .recv c m) →
          (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨
            (∃ cell w, p.2 = .touch c cell w) ∨
            (∃ pc n cell w sc ds, p.2 = .spec c pc n cell w sc ds) ∨
            ∃ pc r v h, p.2 = .glitch c pc r v h :=
        fun j c₀ hs hj => (mem4_no_preempt evs296_mem hj).elim
      exact ⟨[], mem4_eventsOf_ne_zero evs296_mem hc,
        fun _ => ⟨Thread.done _, fun _ p hp => absurd hp List.not_mem_nil, hpreC,
          hpreC2⟩,
        fun ht => absurd ht (by rw [houtside c]; exact Bool.false_ne_true)⟩
  · show none = durableOfText r294
    show none = durableOfText (printTextOf r294D r294S)
    rw [durableOfText_printTextOf r294_declPrintable r294_textOk r294_ne]
    rfl

/-- NV:296: a refused well-formed text breaking the shares leg over B. -/
theorem k3m1_nv296 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r294 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧
      ¬ SharesKeptB (M.execsB p h) (M.code p) h (fun c =>
        (M.decl p).outside c || deviceCtx p c) (deviceCtx p) (M.decl p).share := by
  obtain ⟨h, hplat, -, -, -, hblindH, -, -, -, -, -, hdurEq, htouchEq, -, htcellEq,
    hholds⟩ := refHwExists
  have hdur : ∀ ins w v, h.dur ins w v = 1 := fun ins w v => by simp only [hdurEq]
  have htouch : ∀ w ins t, h.touch w ins t = 0 := fun w ins t => by simp only [htouchEq]
  have htcell : ∀ d, h.timingCell d = 0 := fun d => by simp only [htcellEq]
  have hrows : M.rowsHold r294 h := by
    refine ⟨?_, hplat, ?_⟩
    · intro i hi
      rw [r294_rowsOf hE] at hi
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · have hmem7 : (7 : Nat) ∈ [3, 5, 7, 10, 12, 15] :=
          List.mem_cons_of_mem 3 (List.mem_cons_of_mem 5 List.mem_cons_self)
        exact hholds 7 hmem7
      · have hmem3 : (3 : Nat) ∈ [3, 5, 7, 10, 12, 15] := List.mem_cons_self
        exact hholds 3 hmem3
    · have hos : osOfText r294 = 0 := by
        show osOfText (printTextOf r294D r294S) = 0
        rw [osOfText_printTextOf r294_declPrintable r294_textOk r294_ne]
        rfl
      rw [hblindH, hos]
      rfl
  have houtside : ∀ c, (M.decl r294).outside c = false := by
    intro c
    show (Decl.ofText (printTextOf r294D r294S)).outside c = false
    rw [decl_outside_printTextOf r294_declPrintable r294_textOk r294_ne]
    rfl
  have hshare : (M.decl r294).share 0 = some 1 := by
    show (Decl.ofText (printTextOf r294D r294S)).share 0 = some 1
    rw [decl_share_printTextOf r294_declPrintable r294_textOk r294_ne]
    rfl
  refine ⟨r294, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r294_wellFormed, hrows, ?_⟩
  intro hsk
  have hx0 : M.execsB r294 h (Execution.ofList [] (fun _ => 0) none) :=
    execsB296_empty hE
  have hy : M.execsB r294 h x296 := execsB296 hE hdur htouch htcell
  have hExtends : (Execution.ofList [] (fun _ => 0) none).Extends x296 := by
    refine ⟨Nat.zero_le _, rfl, fun i hi => absurd hi (Nat.not_lt_zero i),
      fun i j hi _ => absurd hi (Nat.not_lt_zero i)⟩
  have hNoCrash : ∀ i, (Execution.ofList [] (fun _ => 0) none).size ≤ i →
      x296.event i ≠ some .crash := by
    intro i _ hi
    have hc := evs296_cases hi
    rcases hc with rfl | rfl <;> simp only [tickEvN, touchEvN, reduceCtorEq] at hi
  have hNotEnded : x296.NotEnded 0 := by
    intro i hi
    have hc := evs296_cases hi
    rcases hi with hi | ⟨c₀, hs, hi⟩
    · rcases hc with rfl | rfl <;> simp only [tickEvN, touchEvN, reduceCtorEq] at hi
    · rcases hc with rfl | rfl <;> simp only [tickEvN, touchEvN, reduceCtorEq] at hi
  have hCurrent : x296.CurrentDomain 0 0 := by
    refine Or.inr ⟨?_, Or.inr ⟨rfl, ?_, rfl⟩⟩
    · intro i hi
      obtain ⟨e, hei, -, hacts⟩ := hi
      have hc := evs296_cases hei
      rcases hc with rfl | rfl <;> simp only [tickEvN, touchEvN, Ev.acts, Ev.timing] at hacts
    · intro i c0 _ hi
      have hc := evs296_cases hi
      rcases hc with rfl | rfl <;> simp only [tickEvN, touchEvN, reduceCtorEq] at hi
  have hsk1 := hsk.1 _ hx0 0 0 1
    (by simp only [houtside 0, deviceCtx, r294_devices, List.any_nil, Bool.false_or])
    hshare (by omega) (Or.inl rfl) _ hy hExtends hNoCrash hNotEnded hCurrent
  rcases hsk1 with hw | ⟨z, hzB, -, -, -, ⟨i, hiGe, hadv⟩⟩
  · cases hw with
    | answer _ _ _ _ hinstr _ _ _ =>
      obtain (⟨-, h1⟩ | ⟨-, h1⟩) := r294_code_cases hE hinstr
      · cases h1
      · cases h1
    | lock _ _ _ _ hinstr _ _ =>
      obtain (⟨-, h1⟩ | ⟨-, h1⟩) := r294_code_cases hE hinstr
      · cases h1
      · cases h1
    | join _ _ _ _ hinstr _ _ =>
      obtain (⟨-, h1⟩ | ⟨-, h1⟩) := r294_code_cases hE hinstr
      · cases h1
      · cases h1
    | poll _ _ _ _ hinstr _ _ _ _ _ _ _ _ _ =>
      obtain (⟨-, h1⟩ | ⟨-, h1⟩) := r294_code_cases hE hinstr
      · cases h1
      · cases h1
    | pollAsked _ _ _ _ hinstr _ _ _ _ _ _ _ _ _ _ _ _ =>
      obtain (⟨-, h1⟩ | ⟨-, h1⟩) := r294_code_cases hE hinstr
      · cases h1
      · cases h1
    | preempt _ _ _ _ hinstr _ _ =>
      obtain (⟨-, h1⟩ | ⟨-, h1⟩) := r294_code_cases hE hinstr
      · cases h1
      · cases h1
  · obtain ⟨e, hevent, hctx, hsync, -⟩ := hadv
    have hofw : e.ofHw = false := by
      cases e <;> simp_all only [Ev.synchronizes, Ev.ofHw]
    obtain ⟨-, -, -, -, -, -, -, -, hforall, -⟩ := hzB.1
    obtain ⟨evs0, hev0, hth, -⟩ := hforall 0
    have hthread := (hth (houtside 0)).1
    have hmem : (i, e) ∈ evs0 := hev0.1 i e hevent (Or.inl ⟨hctx, hofw⟩)
    have hpcInit : (TCtl.init (M.code r294) 0).pc = 1 := by
      simp only [TCtl.init, r294_entry_all hE 0]
    have hclass := (thread296_class hE houtside hthread
      (Or.inr (Or.inl hpcInit))).2 (i, e) hmem
    rw [hsync] at hclass
    cases hclass

end Gabbro.Core.Goal.M1.RefNamed
