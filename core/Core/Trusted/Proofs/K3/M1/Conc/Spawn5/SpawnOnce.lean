module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn5.SpawnPc

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Spawn once per start on machine B, as a general lemma over the instruction table
  (`thread_spawn_props`, `spawnOnce_execution`): the program counters split into a
  pre-spawn set `Pre` containing the unique spawn address and a post-spawn set `Post`
  disjoint from it, closed under the successor addresses `PcNext` of the table (from a
  pre-spawn address other than the spawn address a step stays pre-spawn, from the spawn
  address it reaches post-spawn addresses, from a post-spawn address it stays
  post-spawn). By induction on the thread, a spawn of the target in a thread whose
  control stands pre-spawn is the spawn of that start, the continuation after it stands
  post-spawn, and in a post-spawn continuation every further spawn of the target comes
  after a crash in the thread; at the execution level two spawns of the target therefore
  have a crash between them. The `preempt` lemma below is the same induction for the
  spawn a forced exit cites (the premise the `Emits.preempt` constructor carries).
-/

/-- Prepending a non-spawn event to a thread list preserves the spawn properties,
    provided the left (pre-spawn start) case transfers. -/
theorem spawnProps_cons {x : Execution} {hw : Hw} {code : Code} {c tgt : Nat}
    {hd : Nat × Ev} {evs : List (Nat × Ev)} {L L' : Prop} {P2 : TCtl → Prop}
    (hne : ¬ ∃ d, hd.2 = .spawn c tgt d) (hL : L → L')
    (h : (∀ p ∈ evs, (∃ d, p.2 = .spawn c tgt d) → L ∨
        ∃ pre suf qq, evs = pre ++ qq :: suf ∧ qq.2 = .crash ∧ p ∈ suf) ∧
      (∀ p ∈ evs, (∃ d, p.2 = .spawn c tgt d) → ∃ pre t2 evs2, evs = pre ++ p :: evs2 ∧
        Thread x code hw c t2 evs2 ∧ P2 t2)) :
    (∀ p ∈ hd :: evs, (∃ d, p.2 = .spawn c tgt d) → L' ∨
      ∃ pre suf qq, hd :: evs = pre ++ qq :: suf ∧ qq.2 = .crash ∧ p ∈ suf) ∧
    (∀ p ∈ hd :: evs, (∃ d, p.2 = .spawn c tgt d) → ∃ pre t2 evs2,
      hd :: evs = pre ++ p :: evs2 ∧ Thread x code hw c t2 evs2 ∧ P2 t2) := by
  obtain ⟨hA, hB⟩ := h
  refine ⟨fun p hp hpSp => ?_, fun p hp hpSp => ?_⟩
  · simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact (hne hpSp).elim
    · rcases hA p hp hpSp with hl | hr
      · exact Or.inl (hL hl)
      · obtain ⟨pre, suf, qq, hdecomp, hqq, hpmem⟩ := hr
        exact Or.inr ⟨hd :: pre, suf, qq, by rw [hdecomp, List.cons_append], hqq, hpmem⟩
  · simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact (hne hpSp).elim
    · obtain ⟨pre, t2, evs2, hdecomp, hth2, hpost2⟩ := hB p hp hpSp
      exact ⟨hd :: pre, t2, evs2, by rw [hdecomp, List.cons_append], hth2, hpost2⟩

/-- An emitting step whose event is a spawn of `c` is the spawn instruction, at the
    successor address of that instruction. -/
theorem emits_spawn {x : Execution} {hw : Hw} {dur : Instr → Nat} {c tgt i : Nat}
    {t : TCtl} {ins : Instr} {e : Ev} {t' : TCtl}
    (hs : Emits x hw dur c i t ins e t') (he : ∃ d, e = .spawn c tgt d) :
    ∃ r d, ins = .spawn r d ∧ PcNext ins t.pc t'.pc := by
  obtain ⟨d, rfl⟩ := he
  cases hs with
  | spawn r d0 =>
    refine ⟨r, d, rfl, Or.inl ⟨?_, ?_, ?_⟩⟩
    · exact rfl
    · intro k hk
      simp only [reduceCtorEq] at hk
    · intro h
      simp only [reduceCtorEq] at h

/-- The spawn properties of a thread over an instruction table whose program counters
    split into pre-spawn `Pre` and post-spawn `Post` as in the module note. -/
theorem thread_spawn_props {C : Code} {x : Execution} {hw : Hw} {c tgt spPc : Nat}
    {Pre Post : Nat → Prop}
    (hTableSpawn : ∀ pc i, C.instr pc = some i → (∃ r d, i = .spawn r d) → pc = spPc)
    (hStepPc : ∀ pc i, C.instr pc = some i → ∀ pc', PcNext i pc pc' →
      (Pre pc ∧ pc ≠ spPc → Pre pc') ∧ (pc = spPc → Post pc') ∧ (Post pc → Post pc'))
    (hSpawnPre : Pre spPc) (hDisj : ∀ pc, Pre pc → Post pc → False)
    (hEntryPre : Pre (C.entry c)) (hnd : hw.noUndeclaredAccess = true)
    (hnr : hw.noRestore = true) :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x C hw c t evs →
      (Pre t.pc ∨ Post t.pc) →
      (∀ p ∈ evs, (∃ d, p.2 = .spawn c tgt d) → Pre t.pc ∨
        ∃ pre suf qq, evs = pre ++ qq :: suf ∧ qq.2 = .crash ∧ p ∈ suf) ∧
      (∀ p ∈ evs, (∃ d, p.2 = .spawn c tgt d) → ∃ pre t2 evs2, evs = pre ++ p :: evs2 ∧
        Thread x C hw c t2 evs2 ∧ Post t2.pc) := by
  intro t evs hth
  induction hth with
  | @done t =>
    intro _
    refine ⟨fun _ hq _ => ?_, fun _ hq _ => ?_⟩ <;> cases hq
  | @silent t t' ins evs dm w hown hins hs hdm hcont ih =>
    intro hphase
    have hpcn0 := silent_pc hs
    have hpcn : PcNext ins t.pc t'.pc := hpcn0
    have hstep := hStepPc t.pc ins hins t'.pc hpcn
    have hphase' : Pre ({t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
        hw.timingCell dm, w, false⟩} : TCtl).pc ∨
        Post ({t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
          hw.timingCell dm, w, false⟩} : TCtl).pc := by
      by_cases hsp : t.pc = spPc
      · exact Or.inr (hstep.2.1 hsp)
      · rcases hphase with hpre | hpost
        · exact Or.inl (hstep.1 ⟨hpre, hsp⟩)
        · exact Or.inr (hstep.2.2 hpost)
    have hL : Pre ({t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
        hw.timingCell dm, w, false⟩} : TCtl).pc → Pre t.pc := by
      intro hpre'
      rcases hphase with hpre | hpost
      · exact hpre
      · exact (hDisj _ hpre' (hstep.2.2 hpost)).elim
    obtain ⟨ihA, ihB⟩ := ih hphase'
    refine ⟨fun p hp hpSp => ?_, fun p hp hpSp => ihB p hp hpSp⟩
    rcases ihA p hp hpSp with hl | hr
    · exact Or.inl (hL hl)
    · exact Or.inr hr
  | @emit t t' ins i e evs dm w hown hins hem hdm hcont ih =>
    intro hphase
    have hpcn0 := emits_pc hem
    have hpcn : PcNext ins t.pc t'.pc := hpcn0
    have hstep := hStepPc t.pc ins hins t'.pc hpcn
    have hphase' : Pre ({t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
        hw.timingCell dm, w, false⟩} : TCtl).pc ∨
        Post ({t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
          hw.timingCell dm, w, false⟩} : TCtl).pc := by
      by_cases hsp : t.pc = spPc
      · exact Or.inr (hstep.2.1 hsp)
      · rcases hphase with hpre | hpost
        · exact Or.inl (hstep.1 ⟨hpre, hsp⟩)
        · exact Or.inr (hstep.2.2 hpost)
    have hL : Pre ({t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
        hw.timingCell dm, w, false⟩} : TCtl).pc → Pre t.pc := by
      intro hpre'
      rcases hphase with hpre | hpost
      · exact hpre
      · exact (hDisj _ hpre' (hstep.2.2 hpost)).elim
    obtain ⟨ihA, ihB⟩ := ih hphase'
    refine ⟨fun p hp hpSp => ?_, fun p hp hpSp => ?_⟩
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · obtain ⟨r, d0, hinsSp, -⟩ := emits_spawn hem hpSp
        have hsp : t.pc = spPc := hTableSpawn t.pc ins hins ⟨r, d0, hinsSp⟩
        exact Or.inl (by rw [hsp]; exact hSpawnPre)
      · rcases ihA p hp hpSp with hl | hr
        · exact Or.inl (hL hl)
        · obtain ⟨pre, suf, qq, hdecomp, hqq, hpmem⟩ := hr
          exact Or.inr ⟨(i, e) :: pre, suf, qq, by rw [hdecomp, List.cons_append], hqq, hpmem⟩
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · obtain ⟨r, d0, hinsSp, hpcnSp⟩ := emits_spawn hem hpSp
        have hsp : t.pc = spPc := hTableSpawn t.pc ins hins ⟨r, d0, hinsSp⟩
        refine ⟨[], _, evs, rfl, hcont, ?_⟩
        have hstepSp := (hStepPc t.pc ins hins t'.pc hpcn).2.1 hsp
        exact hstepSp
      · obtain ⟨pre, t2, evs2, hdecomp, hth2, hpost2⟩ := ihB p hp hpSp
        exact ⟨(i, e) :: pre, t2, evs2, by rw [hdecomp, List.cons_append], hth2, hpost2⟩
  | @tick t pd i evs hown htk hu hcont ih =>
    intro hphase
    exact spawnProps_cons (by
      rintro ⟨d, hd⟩
      cases hd) (fun h => h) (ih hphase)
  | @touch t pd i evs hown htk hcont ih =>
    intro hphase
    exact spawnProps_cons (by
      rintro ⟨d, hd⟩
      cases hd) (fun h => h) (ih hphase)
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htr hcont ih =>
    intro hphase
    exact spawnProps_cons (by
      rintro ⟨d, hd⟩
      cases hd) (fun h => h) (ih hphase)
  | @stop t i evs dm hown hins hdom htail =>
    intro _
    refine ⟨fun p hp hpSp => ?_, fun p hp hpSp => ?_⟩
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · obtain ⟨d, hd⟩ := hpSp
        cases hd
      · obtain ⟨d, hd⟩ := hpSp
        rcases htail.1 p hp with ⟨m, hm⟩ | hm | hm <;>
          simp only [hm, reduceCtorEq] at hd
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · obtain ⟨d, hd⟩ := hpSp
        cases hd
      · obtain ⟨d, hd⟩ := hpSp
        rcases htail.1 p hp with ⟨m, hm⟩ | hm | hm <;>
          simp only [hm, reduceCtorEq] at hd
  | @stopCrash t i k evs rest dm hown hins hdom htail hcont ih =>
    intro _
    obtain ⟨ihA, ihB⟩ := ih (Or.inl hEntryPre)
    refine ⟨fun p hp hpSp => ?_, fun p hp hpSp => ?_⟩
    · simp only [List.mem_cons, List.mem_append] at hp
      rcases hp with rfl | hp | hp
      · obtain ⟨d, hd⟩ := hpSp
        cases hd
      · obtain ⟨d, hd⟩ := hpSp
        rcases htail.1 p hp with ⟨m, hm⟩ | hm | hm <;>
          simp only [hm, reduceCtorEq] at hd
      · rcases hp with rfl | hp
        · obtain ⟨d, hd⟩ := hpSp
          cases hd
        · exact Or.inr ⟨(i, .endCtx c) :: evs, rest, (k, .crash), rfl, rfl, hp⟩
    · simp only [List.mem_cons, List.mem_append] at hp
      rcases hp with rfl | hp | hp
      · obtain ⟨d, hd⟩ := hpSp
        cases hd
      · obtain ⟨d, hd⟩ := hpSp
        rcases htail.1 p hp with ⟨m, hm⟩ | hm | hm <;>
          simp only [hm, reduceCtorEq] at hd
      · rcases hp with rfl | hp
        · obtain ⟨d, hd⟩ := hpSp
          cases hd
        · obtain ⟨pre, t2, evs2, hdecomp, hth2, hpost2⟩ := ihB p hp hpSp
          refine ⟨(i, .endCtx c) :: (evs ++ (k, .crash) :: pre), t2, evs2, ?_, hth2, hpost2⟩
          rw [hdecomp]
          simp only [List.cons_append, List.append_assoc]
  | @answer t i m evs hcont ih =>
    intro hphase
    exact spawnProps_cons (by
      rintro ⟨d, hd⟩
      cases hd) (fun h => h) (ih hphase)
  | @crash t i evs hcont ih =>
    intro _
    obtain ⟨ihA, ihB⟩ := ih (Or.inl hEntryPre)
    refine ⟨fun p hp hpSp => ?_, fun p hp hpSp => ?_⟩
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · obtain ⟨d, hd⟩ := hpSp
        cases hd
      · exact Or.inr ⟨[], evs, (i, .crash), rfl, rfl, hp⟩
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · obtain ⟨d, hd⟩ := hpSp
        cases hd
      · obtain ⟨pre, t2, evs2, hdecomp, hth2, hpost2⟩ := ihB p hp hpSp
        exact ⟨(i, .crash) :: pre, t2, evs2, by rw [hdecomp, List.cons_append], hth2, hpost2⟩
  | @glitch t i r v h evs hg hown hcont ih =>
    intro hphase
    exact spawnProps_cons (by
      rintro ⟨d, hd⟩
      cases hd) (fun h => h) (ih hphase)
  | @undSet t i r v h npc evs hg _ _ ih =>
    rw [hnd] at hg; cases hg
  | @restore t t' i evs hg ih =>
    rw [hnr] at hg; cases hg

/-- Two distinct members of a list stand one before the other in the list order. -/
theorem mem_split_order {α : Type} {l : List α} {p q : α} (hp : p ∈ l) (hq : q ∈ l)
    (hne : p ≠ q) :
    (∃ pre suf, l = pre ++ p :: suf ∧ q ∈ suf) ∨
    (∃ pre suf, l = pre ++ q :: suf ∧ p ∈ suf) := by
  induction l with
  | nil => cases hp
  | cons a l ih =>
    simp only [List.mem_cons] at hp hq
    rcases hp with rfl | hp
    · rcases hq with rfl | hq
      · exact (hne rfl).elim
      · exact Or.inl ⟨[], l, rfl, hq⟩
    · rcases hq with rfl | hq
      · exact Or.inr ⟨[], l, rfl, hp⟩
      · rcases ih hp hq with ⟨pre, suf, hl, hq2⟩ | ⟨pre, suf, hl, hq2⟩
        · exact Or.inl ⟨a :: pre, suf, by rw [hl, List.cons_append], hq2⟩
        · exact Or.inr ⟨a :: pre, suf, by rw [hl, List.cons_append], hq2⟩

/-- Spawn once per start at the execution level: two spawns of the target by context
    `c` in one thread of an execution have a crash between them. -/
theorem spawnOnce_execution {C : Code} {x : Execution} {hw : Hw} {c tgt spPc : Nat}
    {Pre Post : Nat → Prop}
    (hTableSpawn : ∀ pc i, C.instr pc = some i → (∃ r d, i = .spawn r d) → pc = spPc)
    (hStepPc : ∀ pc i, C.instr pc = some i → ∀ pc', PcNext i pc pc' →
      (Pre pc ∧ pc ≠ spPc → Pre pc') ∧ (pc = spPc → Post pc') ∧ (Post pc → Post pc'))
    (hSpawnPre : Pre spPc) (hDisj : ∀ pc, Pre pc → Post pc → False)
    (hEntryPre : Pre (C.entry c)) (hnd : hw.noUndeclaredAccess = true)
    (hnr : hw.noRestore = true) (hwf : x.WellFormed)
    {evs : List (Nat × Ev)} (hth : Thread x C hw c (TCtl.init C c) evs)
    (hpair : evs.Pairwise (fun p q => Hb x p.1 q.1))
    (hev : ∀ p ∈ evs, x.event p.1 = some p.2)
    (hmem : ∀ (i d : Nat), x.event i = some (.spawn c tgt d) → (i, .spawn c tgt d) ∈ evs) :
    ∀ i j d1 d2, x.event i = some (.spawn c tgt d1) → x.event j = some (.spawn c tgt d2) →
      i ≠ j → x.CrashBetween i j ∨ x.CrashBetween j i := by
  have hprops := thread_spawn_props (tgt := tgt) hTableSpawn hStepPc hSpawnPre hDisj
    hEntryPre hnd hnr hth (Or.inl hEntryPre)
  have key : ∀ p q : Nat × Ev, (∃ d, p.2 = .spawn c tgt d) → (∃ d, q.2 = .spawn c tgt d) →
      p.1 ≠ q.1 → (∃ pre suf, evs = pre ++ p :: suf ∧ q ∈ suf) →
      x.CrashBetween p.1 q.1 := by
    intro p q hp hq hpq hdecomp
    obtain ⟨pre, suf, hdecomp, hqmem⟩ := hdecomp
    obtain ⟨preB, t2, evs2, hdecompB, hth2, hpost2⟩ := hprops.2 p
      (by rw [hdecomp]; exact List.mem_append.mpr (Or.inr List.mem_cons_self)) hp
    have hqevs2 : q ∈ evs2 := by
      have hqmem' : q ∈ evs := by
        rw [hdecomp]
        exact List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr hqmem)))
      rw [hdecompB] at hqmem'
      simp only [List.mem_append, List.mem_cons] at hqmem'
      rcases hqmem' with hpre | rfl | hmem2
      · have hpairB := hpair
        rw [hdecompB] at hpairB
        have hbqp : Hb x q.1 p.1 := (List.pairwise_append.mp hpairB).2.2 q hpre p
          List.mem_cons_self
        have hpairP := hpair
        rw [hdecomp] at hpairP
        have hbpq : Hb x p.1 q.1 := (List.pairwise_cons.mp
          (List.pairwise_append.mp hpairP).2.1).1 q hqmem
        have h1 := hwf.hbForward q.1 p.1 hbqp
        have h2 := hwf.hbForward p.1 q.1 hbpq
        omega
      · exact (hpq rfl).elim
      · exact hmem2
    obtain ⟨hA2, -⟩ := thread_spawn_props hTableSpawn hStepPc hSpawnPre hDisj hEntryPre hnd hnr hth2
      (Or.inr hpost2)
    rcases hA2 q hqevs2 hq with hpre | hr
    · exact (hDisj _ hpre hpost2).elim
    · obtain ⟨pre2, suf2, qq, hdecomp2, hqq, hqmem2⟩ := hr
      have hpairB := hpair
      rw [hdecompB] at hpairB
      have hpairPE : ((p :: evs2).Pairwise (fun a b => Hb x a.1 b.1)) :=
        (List.pairwise_append.mp hpairB).2.1
      have hbqqmem : qq ∈ evs2 := by
        rw [hdecomp2]
        exact List.mem_append.mpr (Or.inr List.mem_cons_self)
      have hbpqq : Hb x p.1 qq.1 := (List.pairwise_cons.mp hpairPE).1 qq hbqqmem
      have hpair2 : evs2.Pairwise (fun a b => Hb x a.1 b.1) :=
        (List.pairwise_cons.mp hpairPE).2
      rw [hdecomp2] at hpair2
      have hbqqq : Hb x qq.1 q.1 := (List.pairwise_cons.mp
        (List.pairwise_append.mp hpair2).2.1).1 q hqmem2
      refine ⟨qq.1, ?_, hbpqq, hbqqq⟩
      rw [hev qq (by
        rw [hdecompB]
        exact List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr hbqqmem))))]
      rw [hqq]
  intro i j d1 d2 hi hj hij
  have hpmem := hmem i d1 hi
  have hqmem := hmem j d2 hj
  have hne : (i, Ev.spawn c tgt d1) ≠ (j, Ev.spawn c tgt d2) := by
    intro h
    exact hij (congrArg Prod.fst h)
  rcases mem_split_order hpmem hqmem hne with hdecomp | hdecomp
  · exact Or.inl (key _ _ ⟨d1, rfl⟩ ⟨d2, rfl⟩ hij hdecomp)
  · exact Or.inr (key _ _ ⟨d2, rfl⟩ ⟨d1, rfl⟩ (fun h => hij h.symm) hdecomp)

/-- An emitting step whose event is a forced exit is the preempt instruction, and the
    spawn premise of that constructor is the spawn of the victim in the same start. -/
theorem emits_preempt {x : Execution} {hw : Hw} {dur : Instr → Nat} {c tgt i : Nat}
    {t : TCtl} {ins : Instr} {e : Ev} {t' : TCtl}
    (hs : Emits x hw dur c i t ins e t') (he : ∃ hs, e = .preempt c tgt hs) :
    ∃ r, ins = .preempt r ∧ t.reg r = tgt ∧
      (t.reg r = 0 ∨ ∃ s c₀ d, x.event s = some (.spawn c₀ (t.reg r) d) ∧ s < i ∧
        ∀ k, s < k → k < i → x.event k ≠ some .crash) := by
  obtain ⟨hs0, rfl⟩ := he
  cases hs with
  | preempt r _ hprem _ _ =>
    exact ⟨r, rfl, rfl, hprem⟩

/-- A forced exit of `tgt` in a thread has a spawn of `tgt` before it with no crash
    between: the step that emits the exit cites it. -/
theorem thread_preempt_spawn {C : Code} {x : Execution} {hw : Hw} {c tgt : Nat}
    (htgt : tgt ≠ 0) (hnd : hw.noUndeclaredAccess = true) (hnr : hw.noRestore = true) :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x C hw c t evs →
      ∀ p ∈ evs, ∀ hs, p.2 = .preempt c tgt hs → ∃ s c₀ d,
        x.event s = some (.spawn c₀ tgt d) ∧ s < p.1 ∧
        ∀ k, s < k → k < p.1 → x.event k ≠ some .crash := by
  intro t evs hth
  induction hth with
  | @done t =>
    intro p hp _
    cases hp
  | @silent t t' ins evs dm w hown hins hs hdm hcont ih =>
    intro p hp hs2 hpp
    exact ih p hp hs2 hpp
  | @emit t t' ins i e evs dm w hown hins hem hdm hcont ih =>
    intro p hp hs2 hpp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · obtain ⟨r, -, hreg, hprem⟩ := emits_preempt hem ⟨hs2, hpp⟩
      rcases hprem with hzero | ⟨s, c₀, d, hsev, hslt, hnc⟩
      · rw [hreg] at hzero
        exact (htgt hzero).elim
      · refine ⟨s, c₀, d, ?_, hslt, hnc⟩
        rwa [hreg] at hsev
    · exact ih p hp hs2 hpp
  | @tick t pd i evs hown htk hu hcont ih =>
    intro p hp hs2 hpp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · cases hpp
    · exact ih p hp hs2 hpp
  | @touch t pd i evs hown htk hcont ih =>
    intro p hp hs2 hpp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · cases hpp
    · exact ih p hp hs2 hpp
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htr hcont ih =>
    intro p hp hs2 hpp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · cases hpp
    · exact ih p hp hs2 hpp
  | @stop t i evs dm hown hins hdom htail =>
    intro p hp hs2 hpp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · cases hpp
    · rcases htail.1 p hp with ⟨m, hm⟩ | hm | hm <;>
        simp only [hm, reduceCtorEq] at hpp
  | @stopCrash t i k evs rest dm hown hins hdom htail hcont ih =>
    intro p hp hs2 hpp
    simp only [List.mem_cons, List.mem_append] at hp
    rcases hp with rfl | hp | hp
    · cases hpp
    · rcases htail.1 p hp with ⟨m, hm⟩ | hm | hm <;>
        simp only [hm, reduceCtorEq] at hpp
    · rcases hp with rfl | hp
      · cases hpp
      · exact ih p hp hs2 hpp
  | @answer t i m evs hcont ih =>
    intro p hp hs2 hpp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · cases hpp
    · exact ih p hp hs2 hpp
  | @crash t i evs hcont ih =>
    intro p hp hs2 hpp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · cases hpp
    · exact ih p hp hs2 hpp
  | @glitch t i r v h evs hg hown hcont ih =>
    intro p hp hs2 hpp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · cases hpp
    · exact ih p hp hs2 hpp
  | @undSet t i r v h npc evs hg _ _ ih =>
    rw [hnd] at hg; cases hg
  | @restore t t' i evs hg _ ih =>
    rw [hnr] at hg; cases hg

end Gabbro.Core.Goal.M1
