module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn3.PmRunsB
public import Core.Trusted.Proofs.K3.M1.Conc.Spawn5.SpawnPc

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  No context holds a handle in an execution of a `p_preempt`-shaped program: nothing
  allocates, grants, shares or protects, and the one forced exit passes the victim's
  handles, which is the empty list because context `2` itself holds nothing
  (`pm_heldList_nil`: the fold over the classified events never puts a handle in).
  The handle list a forced exit carries is the victim's held list at its index
  (`thread_preempt_hs`, from the `Emits.preempt` constructor).
-/

/-- An emitting forced exit carries the victim's held list at its index. -/
theorem emits_preempt_hs {x : Execution} {hw : Hw} {dur : Instr → Nat} {c tgt i : Nat}
    {t : TCtl} {ins : Instr} {e : Ev} {t' : TCtl}
    (hs : Emits x hw dur c i t ins e t') (he : ∃ hs shp, e = .preempt c tgt hs shp) :
    ∃ r, ins = .preempt r ∧ t.reg r = tgt ∧
      ∃ hs shp, e = .preempt c tgt hs shp ∧ hs = x.heldList tgt i := by
  obtain ⟨hs0, shp0, rfl⟩ := he
  cases hs with
  | preempt r _ _ _ _ =>
    exact ⟨r, rfl, rfl, x.heldList (t.reg r) i, _, rfl, rfl⟩

/-- A forced exit in a thread carries the victim's held list at its own index. -/
theorem thread_preempt_hs {C : Code} {x : Execution} {hw : Hw} {c tgt : Nat} :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x C hw c t evs →
      ∀ p ∈ evs, ∀ hs shp, p.2 = .preempt c tgt hs shp → hs = x.heldList tgt p.1 := by
  intro t evs hth
  induction hth with
  | @done t =>
    intro p hp _
    cases hp
  | @silent t t' ins evs dm w hown hins hs hdm hcont ih =>
    intro p hp hs2 shp hpp
    exact ih p hp hs2 shp hpp
  | @emit t t' ins i e evs dm w hown hins hem hdm hcont ih =>
    intro p hp hs2 shp hpp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · obtain ⟨r, -, -, hs', shp', hev, hhs⟩ := emits_preempt_hs hem ⟨hs2, shp, hpp⟩
      have hpp2 : e = .preempt c tgt hs2 shp := hpp
      rw [hev] at hpp2
      simp only [Ev.preempt.injEq] at hpp2
      obtain ⟨-, -, rfl, -⟩ := hpp2
      exact hhs
    · exact ih p hp hs2 shp hpp
  | @tick t pd i evs hown htk hu hcont ih =>
    intro p hp hs2 shp hpp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · cases hpp
    · exact ih p hp hs2 shp hpp
  | @touch t pd i evs hown htk hcont ih =>
    intro p hp hs2 shp hpp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · cases hpp
    · exact ih p hp hs2 shp hpp
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htr hcont ih =>
    intro p hp hs2 shp hpp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · cases hpp
    · exact ih p hp hs2 shp hpp
  | @stop t i evs dm hown hins hdom htail =>
    intro p hp hs2 shp hpp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · cases hpp
    · rcases htail.1 p hp with ⟨m, hm⟩ | hm | hm <;>
        simp only [hm, reduceCtorEq] at hpp
  | @stopCrash t i k evs rest dm hown hins hdom htail hcont ih =>
    intro p hp hs2 shp hpp
    simp only [List.mem_cons, List.mem_append] at hp
    rcases hp with rfl | hp | hp
    · cases hpp
    · rcases htail.1 p hp with ⟨m, hm⟩ | hm | hm <;>
        simp only [hm, reduceCtorEq] at hpp
    · rcases hp with rfl | hp
      · cases hpp
      · exact ih p hp hs2 shp hpp
  | @answer t i m evs hcont ih =>
    intro p hp hs2 shp hpp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · cases hpp
    · exact ih p hp hs2 shp hpp
  | @crash t i evs hcont ih =>
    intro p hp hs2 shp hpp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · cases hpp
    · exact ih p hp hs2 shp hpp
  | @glitch t i r v h evs hg hown hcont ih =>
    intro p hp hs2 shp hpp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · cases hpp
    · exact ih p hp hs2 shp hpp

/-- Context `2` holds no handle before any index in an execution of a
    `p_preempt`-shaped program: the fold over the classified events never puts one in
    (a forced exit of context `2` clears it). -/
theorem pm_heldList_nil {x : Execution} {qlab : Nat → Nat}
    (hform : ∀ i e, x.event i = some e → PmBEventForm qlab e) (n : Nat) :
    x.heldList 2 n = [] := by
  have key : ∀ (l : List Ev), (∀ e ∈ l, ∃ i, x.event i = some e ∧ i < n) →
      l.foldl (heldStep 2) [] = [] := by
    intro l
    induction l with
    | nil =>
      intro _
      rfl
    | cons e l ih =>
      intro hl
      have he : ∃ i, x.event i = some e ∧ i < n := hl e List.mem_cons_self
      obtain ⟨i, hi, -⟩ := he
      have hstep : heldStep 2 [] e = [] := by
        rcases hform i e hi with heq | heq | heq | heq | ⟨hsP, shp, heq⟩ | ⟨shp, heq⟩ |
          ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ |
          ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
          ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
          ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;>
          rw [heq] <;> first
            | rfl
            | simp only [heldStep]
            | (simp only [heldStep]
               rw [if_pos rfl])
            | (simp only [heldStep]
               rw [if_neg (show ¬ ((0 : Nat) = 2) from by omega)])
      simp only [List.foldl_cons, hstep]
      exact ih (fun e he => hl e (List.mem_cons_of_mem _ he))
  unfold Execution.heldList
  refine key _ ?_
  intro e he
  simp only [List.mem_filterMap, List.mem_range] at he
  obtain ⟨i, hi, hie⟩ := he
  exact ⟨i, hie, hi⟩

/-- No context holds a handle in an execution of a `p_preempt`-shaped program:
    nothing gives one, and the forced exit gives only the victim's held list, which
    is empty. -/
theorem pm_holds_none {M : CodeModel} {p : String} {qlab : Nat → Nat}
    (hInstr : PmInstrTable (M.code p))
    (hentry0 : ∀ c, c ≠ 2 → (M.code p).entry c = 4) (hentry2 : (M.code p).entry 2 = 11)
    (hout : ∀ c, (M.decl p).outside c = false)
    (hlabel : ∀ q, labelOfText p q = qlab q) {h : Hw} (hcpu : h.cpuFaults = false)
    {x : Execution} (hx : M.execsB p h x) (c : Ctx) (hh : Handle) (i : Nat) :
    ¬ x.Holds c hh i := by
  have hx2 := hx
  have hform : ∀ i e, x.event i = some e → PmBEventForm qlab e :=
    pm_b_class hInstr hentry0 hentry2 hout hlabel hcpu hx2
  have hpreemptHs : ∀ (i : Nat) (hs : List Handle) shp,
      x.event i = some (.preempt 0 2 hs shp) → hs = [] := by
    intro i hs shp hi
    obtain ⟨hexec, -, -, -, -, -⟩ := hx2
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hctxs, -⟩ := hexec
    obtain ⟨evs0, hevOf, hcInfo⟩ := hctxs 0
    have hth := (hcInfo.1 (hout 0)).1
    have hmem : (i, Ev.preempt 0 2 hs shp) ∈ evs0 := hevOf.1 i _ hi (Or.inl ⟨rfl, rfl⟩)
    rw [thread_preempt_hs hth (i, Ev.preempt 0 2 hs shp) hmem hs shp rfl]
    exact pm_heldList_nil hform i
  intro hholds
  obtain ⟨s, -, hgives, -⟩ := hholds
  rcases hgives with ⟨size', owner', label', kind', purpose', dur', ly', shp', hev, -⟩ |
    ⟨d, a, shp, hev⟩ | ⟨d, shp, hev⟩ | ⟨h0, hev, -, -⟩ | ⟨c', hs, shp, hev, -, hmem⟩
  · rcases hform s _ hev with heq | heq | heq | heq | ⟨hsP, shp, heq⟩ | ⟨shp, heq⟩ |
      ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ |
      ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
      ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  · rcases hform s _ hev with heq | heq | heq | heq | ⟨hsP, shp, heq⟩ | ⟨shp, heq⟩ |
      ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ |
      ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
      ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  · rcases hform s _ hev with heq | heq | heq | heq | ⟨hsP, shp, heq⟩ | ⟨shp, heq⟩ |
      ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ |
      ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
      ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  · rcases hform s _ hev with heq | heq | heq | heq | ⟨hsP, shp, heq⟩ | ⟨shp, heq⟩ |
      ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ |
      ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
      ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  · rcases hform s _ hev with heq | heq | heq | heq | ⟨hsP, shp, heq⟩ | ⟨shp, heq⟩ |
      ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ |
      ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
      ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · simp only [Ev.preempt.injEq] at heq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      rw [hpreemptHs s hs shp hev] at hmem
      cases hmem
    all_goals cases heq

/-- The table of a `p_preempt`-shaped code spawns only at address `6`. -/
theorem pm_table_spawn {C : Code} (hInstr : PmInstrTable C) :
    ∀ pc i, C.instr pc = some i → (∃ r d, i = .spawn r d) → pc = 6 := by
  intro pc i hi hsp
  rcases hInstr pc i hi with ⟨hpc, hi2⟩ | ⟨hpc, hi2⟩ | ⟨hpc, -⟩ | ⟨hpc, hi2⟩ | ⟨hpc, hi2⟩ |
    ⟨hpc, hi2⟩ | ⟨hpc, hi2⟩ | ⟨hpc, hi2⟩ | ⟨hpc, hi2⟩
  · obtain ⟨r, d, hid⟩ := hsp
    rw [hi2] at hid
    cases hid
  · obtain ⟨r, d, hid⟩ := hsp
    rw [hi2] at hid
    cases hid
  · exact hpc
  · obtain ⟨r, d, hid⟩ := hsp
    rw [hi2] at hid
    cases hid
  · obtain ⟨r, d, hid⟩ := hsp
    rw [hi2] at hid
    cases hid
  · obtain ⟨r, d, hid⟩ := hsp
    rw [hi2] at hid
    cases hid
  · obtain ⟨r, d, hid⟩ := hsp
    rw [hi2] at hid
    cases hid
  · obtain ⟨r, d, hid⟩ := hsp
    rw [hi2] at hid
    cases hid
  · obtain ⟨r, d, hid⟩ := hsp
    rw [hi2] at hid
    cases hid

/-- The program-counter successor steps of a `p_preempt` table stay in the pre-spawn
    addresses `4, 5, 6` before the spawn at `6` and in the post-spawn addresses
    `7, 8, 9, 10` from the spawn on. -/
theorem pm_table_step {C : Code} (hInstr : PmInstrTable C) :
    ∀ pc i, C.instr pc = some i → ∀ pc', PcNext i pc pc' →
      ((pc = 4 ∨ pc = 5 ∨ pc = 6) ∧ pc ≠ 6 → pc' = 4 ∨ pc' = 5 ∨ pc' = 6) ∧
      (pc = 6 → pc' = 7 ∨ pc' = 8 ∨ pc' = 9 ∨ pc' = 10) ∧
      ((pc = 7 ∨ pc = 8 ∨ pc = 9 ∨ pc = 10) →
        pc' = 7 ∨ pc' = 8 ∨ pc' = 9 ∨ pc' = 10) := by
  intro pc i hi pc' hpcn
  rcases hInstr pc i hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hpcn with ⟨h1, hne, hstop⟩ | ⟨k, hk, h2⟩ | ⟨r, k, hk, -⟩ | ⟨l, rk, hk, -⟩ <;>
    first
      | (subst h2
         cases hk
         exact ⟨fun h => by omega, fun _ => by omega, fun h => by omega⟩)
      | exact (hne _ rfl).elim
      | exact (hstop rfl).elim
      | (subst h1
         exact ⟨fun h => by omega, fun _ => by omega, fun h => by omega⟩)
      | cases hk

end Gabbro.Core.Goal.M1
