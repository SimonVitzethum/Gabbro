module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn5.DoneSj10
public import Core.Trusted.Proofs.K3.PG.PrefixB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Spawn5

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.ProbB
open Gabbro.Core.Goal

/-!
  Assembly of an appended execution (assignment K3-W6 r5): an execution built by
  appending tail events to the event list of a B execution is again a B execution
  when the whole list has the classified forms (no allocation, access or lock
  event), the tail has no crash, fault, noise, write-back or answer, every join
  in the whole list has its end before it, and every context's thread and side
  conditions are supplied in the appended execution. The runtime and
  multi-copy-atomicity of a list execution follow from its forms.
-/

/-- The form properties the runtime of a list execution needs. -/
def BFormProps (F : Ev → Prop) : Prop :=
  (∀ e, F e → ∀ c b s g o l kk p du ly, e ≠ .alloc c b s g o l kk p du ly) ∧
  (∀ e, F e → ∀ hh ea a d, e ≠ .access hh ea a d) ∧
  (∀ e, F e → ∀ c l r, e ≠ .lockAcquire c l r) ∧
  ∀ e, F e → ∀ c l, e ≠ .lockWait c l

/-- The runtime of an execution from a list of classified events. -/
theorem forms_runtime {evs : List Ev} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    {F : Ev → Prop} (hforms : ∀ e ∈ evs, F e) (hprops : BFormProps F)
    (hjoin : ∀ j c c', (Execution.ofList evs dom dur).event j = some (.join c c') →
      ∃ e, ((Execution.ofList evs dom dur).event e = some (.endCtx c') ∨
        ∃ c₀ hs, (Execution.ofList evs dom dur).event e =
          some (.preempt c₀ c' hs)) ∧ e < j ∧ ∀ k, e < k → k < j →
        (Execution.ofList evs dom dur).event k ≠ some .crash) :
    Runtime (Execution.ofList evs dom dur) := by
  obtain ⟨hnoAlloc, hnoAcc, hnoAcq, hnoWait⟩ := hprops
  have hna : ∀ {k : Nat} {c b s g o l kk p du ly},
      (Execution.ofList evs dom dur).event k = some (.alloc c b s g o l kk p du ly) → False :=
    fun hk => hnoAlloc _ (hforms _ (List.mem_of_getElem? hk)) _ _ _ _ _ _ _ _ _ _ rfl
  have hnc : ∀ {k : Nat} {hh : Handle} {ea : Event} {a : Option Nat} {d : Nat},
      (Execution.ofList evs dom dur).event k = some (.access hh ea a d) → False :=
    fun hk => hnoAcc _ (hforms _ (List.mem_of_getElem? hk)) _ _ _ _ rfl
  have hnq : ∀ {k : Nat} {c l r : Nat},
      (Execution.ofList evs dom dur).event k = some (.lockAcquire c l r) → False :=
    fun hk => hnoAcq _ (hforms _ (List.mem_of_getElem? hk)) _ _ _ rfl
  have hnw : ∀ {k : Nat} {c l : Nat},
      (Execution.ofList evs dom dur).event k = some (.lockWait c l) → False :=
    fun hk => hnoWait _ (hforms _ (List.mem_of_getElem? hk)) _ _ rfl
  have hwf := ofList_wellFormed_any (evs := evs) (dom := dom) (dur := dur)
  refine ⟨⟨fun a b s g o l k p hc => by
      obtain ⟨c, du, ly, ha⟩ := hc
      exact (hna ha).elim, fun a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 hc1 => by
      obtain ⟨c, du, ly, ha⟩ := hc1
      exact (hna ha).elim⟩,
    fun a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ _ ha _ =>
      (hna ha).elim,
    ?_, fun j hh ea a d w hj => (hnc hj).elim,
    fun i j c c' l r r' hi => (hnq hi).elim,
    fun j hh ea a d hj => (hnc hj).elim,
    ?_, fun i j c c' l hi => (hnw hi).elim,
    fun w₁ w₂ a₂ c₁ c₂ l r₂ hw1 => (hnw hw1).elim,
    ⟨fun i j => i < j, fun i h => Nat.lt_irrefl i h, fun i j k h1 h2 => Nat.lt_trans h1 h2,
      fun i j hi _ _ => by
        obtain ⟨hh, ea, a, d, ha, -⟩ := hi
        exact (hnc ha).elim,
      fun i j hi _ h => by
        obtain ⟨hh, ea, a, d, ha, -⟩ := hi
        exact (hnc ha).elim,
      fun j hh ea a d w v hj => (hnc hj).elim⟩,
    fun j c c' hj => hjoin j c c' hj,
    fun a c l r ha => (hnq ha).elim,
    fun w₁ w₂ c l hw1 => (hnw hw1).elim⟩
  · intro j hh ea a d i hj
    exact (hnc hj).elim
  · intro k i hk hik hikne
    by_cases hlt : i < k
    · exact Or.inl (hwf.crashIn k i hk hlt)
    · have hgt : k < i := by omega
      have hik' : i < evs.length := hik
      refine Or.inr (hwf.crashOut k i hk ⟨evs[i]'hik', ?_⟩ hgt)
      rw [ofList_event]
      exact List.getElem?_eq_getElem hik'

/-- Multi-copy atomicity of an execution from a list of classified events. -/
theorem forms_mca {evs : List Ev} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    {outside : Ctx → Bool} {F : Ev → Prop} (hforms : ∀ e ∈ evs, F e)
    (hprops : BFormProps F) :
    (Execution.ofList evs dom dur).MultiCopyAtomic outside := by
  obtain ⟨-, hnoAcc, -, -⟩ := hprops
  have hnoSc : ∀ k, ¬ (Execution.ofList evs dom dur).IsScOrOutside outside k := by
    intro k hk
    rcases hk with hk | hk
    · obtain ⟨hh, ea, a, d, hi, -⟩ := hk
      exact hnoAcc _ (hforms _ (List.mem_of_getElem? hi)) hh ea a d rfl
    · obtain ⟨hh, ea, a, d, hi, -⟩ := hk
      exact hnoAcc _ (hforms _ (List.mem_of_getElem? hi)) hh ea a d rfl
  refine ⟨fun i j => i < j, fun i h => Nat.lt_irrefl i h, fun i j k h1 h2 => Nat.lt_trans h1 h2,
    fun i j hi hj _ => (hnoSc i hi).elim, fun i j hi _ => (hnoSc i hi).elim, ?_, ?_⟩
  · intro j hh ea a d w v hj
    exact (hnoAcc _ (hforms _ (List.mem_of_getElem? hj)) hh ea a d rfl).elim
  · intro j hh ea a d v hj
    exact (hnoAcc _ (hforms _ (List.mem_of_getElem? hj)) hh ea a d rfl).elim

/-- The indexed events of a list are pairwise increasing. -/
theorem idxList_pairwise_lt_gen {n : Nat} {l : List Ev} :
    (idxList n l).Pairwise (fun p q => p.1 < q.1) := by
  induction l generalizing n with
  | nil => exact List.Pairwise.nil
  | cons e l ih =>
    refine List.Pairwise.cons (fun p hp => ?_) ih
    obtain ⟨k, hik, -⟩ := mem_idxList.mp hp
    omega

/-- The events of a context in an appended execution are its old events followed
    by the tail events of that context. -/
theorem eventsOf_append_gen {y : Execution} (hWF : y.WellFormed)
    (hHoffY : y.handoff = canonicalHandoff y.event)
    {c : Ctx} {evs : List (Nat × Ev)} (hEvOf : y.EventsOf c evs)
    {dom0 : Ctx → Nat} {dur : Option (Nat × Nat)} {tail : List Ev}
    (htailctx : ∀ e ∈ tail, e.ctx = c ∧ e.ofHw = false) :
    (Execution.ofList (evList y ++ tail) dom0 dur).EventsOf c
      (evs ++ idxList (evList y).length tail) := by
  have hlen : (evList y).length = y.size := length_evList hWF
  have hevZ : ∀ k, k < y.size →
      (Execution.ofList (evList y ++ tail) dom0 dur).event k = y.event k :=
    fun k hk => ofList_append_event_term hWF tail hk
  have hltOfMem : ∀ p ∈ evs, p.1 < y.size := by
    intro p hp
    have hevp := (hEvOf.2.1 p hp).1
    exact (hWF.domain p.1).mp (by rw [hevp]; exact Option.isSome_some)
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi hdisj
    by_cases hi2 : i < y.size
    · have hiy : y.event i = some e := by
        rw [← hevZ i hi2]
        exact hi
      exact List.mem_append_left _ (hEvOf.1 i e hiy hdisj)
    · have hi' : (evList y ++ tail)[i]? = some e := hi
      have hk : tail[i - (evList y).length]? = some e := by
        rw [List.getElem?_append_right (by omega : (evList y).length ≤ i)] at hi'
        exact hi'
      exact List.mem_append_right _ (mem_idxList.mpr ⟨i - (evList y).length, by omega, hk⟩)
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨hev, hcond⟩ := hEvOf.2.1 p hp
      refine ⟨?_, hcond⟩
      rw [hevZ p.1 (hltOfMem p hp)]
      exact hev
    · obtain ⟨k, hik, hk⟩ := mem_idxList.mp hp
      have hform : p.2 ∈ tail := List.mem_of_getElem? hk
      refine ⟨?_, Or.inl (htailctx p.2 hform)⟩
      show (Execution.ofList (evList y ++ tail) dom0 dur).event p.1 = some p.2
      rw [hik, ofList_event, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
      exact hk
  · refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
    · exact hEvOf.2.2.imp_of_mem (fun {p} {q} hp hq hHb =>
        (hb_append_iff_gen hWF hHoffY tail (hltOfMem p hp) (hltOfMem q hq)).mp hHb)
    · exact idxList_pairwise_lt_gen.imp_of_mem (fun {p} {q} hp hq hlt => by
        obtain ⟨kp, hkp, hkpe⟩ := mem_idxList.mp hp
        obtain ⟨kq, hkq, hkqe⟩ := mem_idxList.mp hq
        have hevp : (evList y ++ tail)[p.1]? = some p.2 := by
          rw [hkp, List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left]
          exact hkpe
        have hevq : (evList y ++ tail)[q.1]? = some q.2 := by
          rw [hkq, List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left]
          exact hkqe
        exact Hb.po ⟨hlt, p.2, q.2, hevp, hevq, by
          rw [(htailctx p.2 (List.mem_of_getElem? hkpe)).1,
            (htailctx q.2 (List.mem_of_getElem? hkqe)).1],
          (htailctx p.2 (List.mem_of_getElem? hkpe)).2,
          (htailctx q.2 (List.mem_of_getElem? hkqe)).2⟩)
    · intro p hp q hq
      obtain ⟨k', hik', hk'⟩ := mem_idxList.mp hq
      have hlt : p.1 < q.1 := by
        have hp1 := hltOfMem p hp
        omega
      have hevp : (evList y ++ tail)[p.1]? = some p.2 := by
        obtain ⟨e, hev, hget⟩ := getElem_evList hWF (hltOfMem p hp)
        have heq : e = p.2 :=
          Option.some.inj (hev.symm.trans (hEvOf.2.1 p hp).1)
        subst heq
        rwa [List.getElem?_append_left (by rw [hlen]; exact hltOfMem p hp)]
      have hevq : (evList y ++ tail)[q.1]? = some q.2 := by
        rw [hik', List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left]
        exact hk'
      have hformq : q.2 ∈ tail := List.mem_of_getElem? hk'
      by_cases hcrp : p.2 = .crash
      · rw [hcrp] at hevp
        exact hb_crash_left_pg hlt hevp ⟨q.2, hevq⟩
      by_cases hcrq : q.2 = .crash
      · rw [hcrq] at hevq
        exact hb_crash_right_pg hlt ⟨p.2, hevp⟩ hevq
      · have hcondp := (hEvOf.2.1 p hp).2
        rcases hcondp with ⟨hctxp, hofp⟩ | hcrp2
        · exact Hb.po ⟨hlt, p.2, q.2, hevp, hevq, by
            rw [hctxp, (htailctx q.2 hformq).1], hofp,
            (htailctx q.2 hformq).2⟩
        · exact (hcrp hcrp2).elim


/-- Folding lock steps over events with no acquire or release from the empty
    lock state stays empty. -/
theorem foldl_lockStep_none {l : List Ev}
    (h : ∀ e ∈ l, (∀ c l r, e ≠ .lockAcquire c l r) ∧ (∀ c l, e ≠ .lockRelease c l)) :
    l.foldl lockStep (fun _ => none) = fun _ => none := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have he : (∀ c l r, e ≠ .lockAcquire c l r) ∧ (∀ c l, e ≠ .lockRelease c l) :=
      h e List.mem_cons_self
    have hl : ∀ e ∈ l, (∀ c l r, e ≠ .lockAcquire c l r) ∧
        (∀ c l, e ≠ .lockRelease c l) :=
      fun e' he' => h e' (List.mem_cons_of_mem _ he')
    simp only [List.foldl_cons]
    cases e with
    | lockAcquire c l r => exact (he.1 c l r rfl).elim
    | lockRelease c l =>
      have hstep : lockStep (fun _ => none) (.lockRelease c l) = fun _ => none := by
        funext l'
        by_cases hl' : l' = l <;>
          simp only [lockStep, hl', eq_self_iff_true, Option.map_none, reduceCtorEq,
            and_false, if_false, if_true, true_and]
      rw [hstep]
      exact ih hl
    | crash => exact ih hl
    | _ => exact ih hl

/-- The events of a list execution below an index are the take of the list. -/
theorem filterMap_range_ofList_event {L : List Ev} {dom0 : Ctx → Nat}
    {dur : Option (Nat × Nat)} : ∀ i,
      (List.range i).filterMap (Execution.ofList L dom0 dur).event = L.take i := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.range_succ, List.filterMap_append, ih, List.take_succ]
    rfl

/-- No lock is held at any index of a list execution with no acquire or release. -/
theorem locksAt_ofList_none {L : List Ev} {dom0 : Ctx → Nat} {dur : Option (Nat × Nat)}
    (h : ∀ e ∈ L, (∀ c l r, e ≠ .lockAcquire c l r) ∧ (∀ c l, e ≠ .lockRelease c l))
    (i : Nat) :
    (Execution.ofList L dom0 dur).locksAt i = fun _ => none := by
  show ((List.range i).filterMap (Execution.ofList L dom0 dur).event).foldl lockStep
      (fun _ => none) = fun _ => none
  rw [filterMap_range_ofList_event]
  exact foldl_lockStep_none (fun e he => h e (List.mem_of_mem_take he))

/-- Folding ticket steps over events with no acquire or wait from the empty
    ticket state keeps the first component empty. -/
theorem foldl_ticketStep_fst_none {l : List Ev}
    (h : ∀ e ∈ l, (∀ c l r, e ≠ .lockAcquire c l r) ∧ (∀ c l, e ≠ .lockWait c l)) :
    ∀ tk : (Ctx → Nat → Option Nat) × (Nat → Nat), tk.1 = (fun _ _ => none) →
      (l.foldl ticketStep tk).1 = (fun _ _ => none) := by
  induction l with
  | nil => intro tk htk; exact htk
  | cons e l ih =>
    intro tk htk
    have he : (∀ c l r, e ≠ .lockAcquire c l r) ∧ (∀ c l, e ≠ .lockWait c l) :=
      h e List.mem_cons_self
    have hl : ∀ e ∈ l, (∀ c l r, e ≠ .lockAcquire c l r) ∧ (∀ c l, e ≠ .lockWait c l) :=
      fun e' he' => h e' (List.mem_cons_of_mem _ he')
    simp only [List.foldl_cons]
    by_cases hacq : ∃ c l r, e = .lockAcquire c l r
    · obtain ⟨c, l, r, rfl⟩ := hacq
      exact (he.1 c l r rfl).elim
    by_cases hwait : ∃ c l, e = .lockWait c l
    · obtain ⟨c, l, rfl⟩ := hwait
      exact (he.2 c l rfl).elim
    by_cases hcrash : e = .crash
    · subst hcrash
      have h1 : (ticketStep tk .crash).1 = fun _ _ => none := rfl
      exact ih hl _ h1
    · have h1 : (ticketStep tk e).1 = tk.1 := by
        cases e <;> first
          | rfl
          | exact (hacq ⟨_, _, _, rfl⟩).elim
          | exact (hwait ⟨_, _, rfl⟩).elim
          | exact (hcrash rfl).elim
      exact ih hl (ticketStep tk e) (by rw [h1]; exact htk)

/-- No ticket is outstanding at any index of a list execution with no acquire
    or wait. -/
theorem ticketsAt_fst_none_ofList {L : List Ev} {dom0 : Ctx → Nat}
    {dur : Option (Nat × Nat)}
    (h : ∀ e ∈ L, (∀ c l r, e ≠ .lockAcquire c l r) ∧ (∀ c l, e ≠ .lockWait c l))
    (i : Nat) :
    ((Execution.ofList L dom0 dur).ticketsAt i).1 = fun _ _ => none := by
  show (((List.range i).filterMap (Execution.ofList L dom0 dur).event).foldl ticketStep
      (fun _ _ => none, fun _ => 0)).1 = fun _ _ => none
  rw [filterMap_range_ofList_event]
  exact foldl_ticketStep_fst_none (fun e he => h e (List.mem_of_mem_take he)) _ rfl

/-- Assembly of an appended B execution: appending tail events to a B execution
    whose whole event list has the classified forms, with no crash, fault,
    noise, write-back, glitch or answer in the tail, every join in the whole
    list ended before it, and every context's thread and side conditions
    supplied in the appended execution, is again a B execution extending it. -/
theorem execsB_append_one {M : CodeModel} {p : String} {h : Hw}
    (hdurable : durableOfText p = none)
    {y : Execution} (hyE : M.execsB p h y) {tail : List Ev}
    {F : Ev → Prop} (hforms : ∀ e ∈ evList y ++ tail, F e) (hprops : BFormProps F)
    (hrecvF : ∀ e, F e → ∀ c m, e = .recv c m →
      m.label = labelOfText p m.qid ∧ m.payload < 2 ^ 64)
    (hjoin : ∀ j c c',
      (Execution.ofList (evList y ++ tail) (M.initDom p) none).event j =
        some (.join c c') →
      ∃ e, ((Execution.ofList (evList y ++ tail) (M.initDom p) none).event e =
          some (.endCtx c') ∨ ∃ c₀ hs,
          (Execution.ofList (evList y ++ tail) (M.initDom p) none).event e =
            some (.preempt c₀ c' hs)) ∧ e < j ∧ ∀ k, e < k → k < j →
        (Execution.ofList (evList y ++ tail) (M.initDom p) none).event k ≠ some .crash)
    (htailnc : ∀ e ∈ tail, e ≠ .crash)
    (htailnf : ∀ e ∈ tail, ∀ l v, e ≠ .fault l v)
    (htailnnoise : ∀ e ∈ tail, ∀ cell w, e ≠ .noise cell w)
    (htailnwb : ∀ e ∈ tail, ∀ l, e ≠ .writeBack l)
    (htailng : ∀ e ∈ tail, ∀ c pc r v hh, e ≠ .glitch c pc r v hh)
    (htailnrecv : ∀ e ∈ tail, ∀ c m, e ≠ .recv c m)
    (hctxdata : ∀ c, ∃ evs,
      (Execution.ofList (evList y ++ tail) (M.initDom p) none).EventsOf c evs ∧
      (((M.decl p).outside c = false →
        Thread (Execution.ofList (evList y ++ tail) (M.initDom p) none) (M.code p) h c
          (TCtl.init (M.code p) c) evs ∧
        (c ≠ 0 → ∀ q ∈ evs, q.2 ≠ .crash → ∃ s c₀ d,
          (Execution.ofList (evList y ++ tail) (M.initDom p) none).event s =
            some (.spawn c₀ c d) ∧
          Hb (Execution.ofList (evList y ++ tail) (M.initDom p) none) s q.1 ∧
          ¬ (Execution.ofList (evList y ++ tail) (M.initDom p) none).CrashBetween
            s q.1) ∧
        (∀ j c₀ hs, (Execution.ofList (evList y ++ tail) (M.initDom p) none).event j =
            some (.preempt c₀ c hs) → ∀ q ∈ evs, j < q.1 →
          (∃ m, q.2 = .recv c m) ∨ q.2 = .crash ∨ ∃ k, j < k ∧ k < q.1 ∧
            (Execution.ofList (evList y ++ tail) (M.initDom p) none).event k =
              some .crash) ∧
        (∀ j c₀ hs, (Execution.ofList (evList y ++ tail) (M.initDom p) none).event j =
            some (.preempt c₀ c hs) → ∀ q ∈ evs, q.1 < j →
          (∀ q' ∈ evs, q.1 < q'.1 → q'.1 < j → ∃ m, q'.2 = .recv c m) →
          (∃ m, q.2 = .recv c m) ∨ q.2 = .crash ∨
            (∃ cell w, q.2 = .touch c cell w) ∨
            (∃ pc n cell w sc ds, q.2 = .spec c pc n cell w sc ds) ∨
            ∃ pc r v hh, q.2 = .glitch c pc r v hh)) ∧
       ((M.decl p).outside c = true → ∀ q ∈ evs,
          (∃ m, q.2 = .recv c m) ∨ (∃ hh e, q.2 = .access hh e none 0 ∧
            e.kind = .write ∧ e.order = .rlx ∧ e.label = 0 ∧
            (h.confined c = true →
              (Execution.ofList (evList y ++ tail) (M.initDom p) none).Holds c hh q.1 ∧
              hh.write = true ∧
              (∀ r c' h', r < q.1 →
                (Execution.ofList (evList y ++ tail) (M.initDom p) none).event r =
                  some (.revoke c' h') → ¬ (h'.base = hh.base ∧ h'.gen = hh.gen)) ∧
              ∃ n c' size o lb k pu du ly,
                (Execution.ofList (evList y ++ tail) (M.initDom p) none).event n =
                  some (.alloc c' hh.base size hh.gen o lb k pu du ly) ∧
                OnPages h hh.base size e.loc ∧
                (hh.base ≤ e.loc → e.loc < hh.base + size →
                  ly (e.loc - hh.base) = some (e.ty, e.width)))) ∨
          q.2 = .crash ∨
          (∃ base size gen owner label purpose, q.2 = .alloc c base size gen owner
              label .data purpose 0 (rawLayout size) ∧
            (∀ b n, (Execution.ofList (evList y ++ tail) (M.initDom p) none).durRegion =
              some (b, n) → base + size ≤ b ∨ b + n ≤ base) ∧
            0 < size ∧ base % h.pageWords = 0 ∧ size % h.pageWords = 0 ∧
            base + size ≤ 2 ^ 64 ∧
            gen = (((Execution.ofList (evList y ++ tail) (M.initDom p) none).cellsAt
              q.1 base).elim 0 fun cc => cc.2.1 + 1)) ∨
          (∃ d hh, q.2 = .grant c d hh none ∧ (M.decl p).outside d = false ∧
            (M.decl p).device d = false ∧
            (Execution.ofList (evList y ++ tail) (M.initDom p) none).Holds c hh q.1 ∧
            (Execution.ofList (evList y ++ tail) (M.initDom p) none).LiveAt q.1 hh.base
              hh.gen) ∨
          (∃ d hh, q.2 = .share c d hh ∧ (M.decl p).outside d = false ∧
            (M.decl p).device d = false ∧
            (Execution.ofList (evList y ++ tail) (M.initDom p) none).Holds c hh q.1 ∧
            (Execution.ofList (evList y ++ tail) (M.initDom p) none).LiveAt q.1 hh.base
              hh.gen)))) :
    M.execsB p h (Execution.ofList (evList y ++ tail) (M.initDom p) none) ∧
    y.Extends (Execution.ofList (evList y ++ tail) (M.initDom p) none) ∧
    (∀ i, y.size ≤ i →
      (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i ≠ some .crash ∧
      (∀ l v, (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i ≠
        some (.fault l v)) ∧
      ∀ c' pc r v hh, (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i ≠
        some (.glitch c' pc r v hh)) ∧
    (Execution.ofList (evList y ++ tail) (M.initDom p) none).size =
      y.size + tail.length := by
  obtain ⟨hExec, hDurY, hRecvY, -, hFaultValY, -⟩ := hyE
  obtain ⟨hWF, hDom0, -, hFaultY, hCrashY, -, hNoiseY, hWbY, -, hHoffY⟩ := hExec
  have hlen : (evList y).length = y.size := length_evList hWF
  have hsizeZ : (Execution.ofList (evList y ++ tail) (M.initDom p) none).size =
      y.size + tail.length := by
    rw [ofList_size, List.length_append, length_evList hWF]
  have hevZ : ∀ k, k < y.size →
      (Execution.ofList (evList y ++ tail) (M.initDom p) none).event k = y.event k :=
    fun k hk => ofList_append_event_term hWF tail hk
  have htailmem : ∀ {i : Nat} {e : Ev}, y.size ≤ i →
      (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i = some e →
      e ∈ tail := by
    intro i e hi hev
    have hk : tail[i - (evList y).length]? = some e := by
      have h2 : (evList y ++ tail)[i]? = some e := hev
      rwa [List.getElem?_append_right (by rw [hlen]; exact hi)] at h2
    exact List.mem_of_getElem? hk
  have hFaultZ : ∀ i l v, (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i =
      some (.fault l v) → h.faults = true := by
    intro i l v hi
    by_cases hi2 : i < y.size
    · have hiy : y.event i = some (.fault l v) := by
        rw [← hevZ i hi2]
        exact hi
      exact hFaultY i l v hiy
    · exact (htailnf _ (htailmem (by omega) hi) l v rfl).elim
  have hCrashZ : ∀ i, (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i =
      some .crash → h.crashes = true := by
    intro i hi
    by_cases hi2 : i < y.size
    · have hiy : y.event i = some .crash := by
        rw [← hevZ i hi2]
        exact hi
      exact hCrashY i hiy
    · exact (htailnc _ (htailmem (by omega) hi) rfl).elim
  have hNoiseZ : ∀ i cell w,
      (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i =
        some (.noise cell w) → h.outsideTouches cell = true := by
    intro i cell w hi
    by_cases hi2 : i < y.size
    · have hiy : y.event i = some (.noise cell w) := by
        rw [← hevZ i hi2]
        exact hi
      exact hNoiseY i cell w hiy
    · exact (htailnnoise _ (htailmem (by omega) hi) cell w rfl).elim
  have hWbZ : ∀ i l, (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i =
      some (.writeBack l) → h.crashes = true := by
    intro i l hi
    by_cases hi2 : i < y.size
    · have hiy : y.event i = some (.writeBack l) := by
        rw [← hevZ i hi2]
        exact hi
      exact hWbY i l hiy
    · exact (htailnwb _ (htailmem (by omega) hi) l rfl).elim
  have hRecvZ : ∀ i c m,
      (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i =
        some (.recv c m) → m.label = labelOfText p m.qid ∧ m.payload < 2 ^ 64 := by
    intro i c m hi
    by_cases hi2 : i < y.size
    · have hiy : y.event i = some (.recv c m) := by
        rw [← hevZ i hi2]
        exact hi
      exact hRecvY i c m hiy
    · exact (htailnrecv _ (htailmem (by omega) hi) c m rfl).elim
  have hFaultValZ : ∀ i l v, (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i =
      some (.fault l v) → v < 2 ^ 64 := by
    intro i l v hi
    by_cases hi2 : i < y.size
    · have hiy : y.event i = some (.fault l v) := by
        rw [← hevZ i hi2]
        exact hi
      exact hFaultValY i l v hiy
    · exact (htailnf _ (htailmem (by omega) hi) l v rfl).elim
  have hExtendsZ : y.Extends (Execution.ofList (evList y ++ tail) (M.initDom p) none) := by
    refine ⟨?_, hDom0.symm, fun i hi => hevZ i hi, fun i j hi hj => ?_⟩
    · rw [hsizeZ]
      exact Nat.le_add_right _ _
    · refine ⟨po_append_iff_term hWF tail hi hj, ?_⟩
      show canonicalHandoff
          (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i j ↔
        y.handoff i j
      rw [hHoffY]
      exact canonical_append_iff_term hWF tail hi hj
  have hNoBadZ : ∀ i, y.size ≤ i →
      (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i ≠ some .crash ∧
      (∀ l v, (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i ≠
        some (.fault l v)) ∧
      ∀ c' pc r v hh, (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i ≠
        some (.glitch c' pc r v hh) := by
    intro i hi
    refine ⟨fun hc => (htailnc _ (htailmem hi hc) rfl).elim, fun l v hc => ?_,
      fun c' pc r v hh hc => ?_⟩
    · exact htailnf _ (htailmem hi hc) l v rfl
    · exact htailng _ (htailmem hi hc) c' pc r v hh rfl
  refine ⟨⟨⟨ofList_wellFormed_any, rfl, forms_runtime hforms hprops hjoin, hFaultZ,
      hCrashZ, fun _ => forms_mca hforms hprops, hNoiseZ, hWbZ, ?_, rfl⟩,
    hdurable.symm, hRecvZ,
    fun i hh ea a d hi _ => (hprops.2.1 _ (hforms _ (List.mem_of_getElem? hi)) hh ea a d
      rfl).elim, hFaultValZ,
    fun i c base size gen owner label kind purpose du ly hi =>
      (hprops.1 _ (hforms _ (List.mem_of_getElem? hi)) c base size gen owner label kind
        purpose du ly rfl).elim⟩, hExtendsZ, hNoBadZ, hsizeZ⟩
  intro c
  obtain ⟨evs, hEvOf, hconds⟩ := hctxdata c
  exact ⟨evs, hEvOf, hconds⟩

end Gabbro.Core.Goal.M1.Spawn5
