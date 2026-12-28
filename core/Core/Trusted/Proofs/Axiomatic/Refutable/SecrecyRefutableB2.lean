module

public import Core.Trusted.Proofs.Axiomatic.Refutable.SecrecyRefutableA
public import Core.Trusted.Proofs.Axiomatic.Refutable.SecrecyRefutableB1
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

def witBProps (sh : Shadow Nat) : Prop :=
  sh.capAns 0 = [0] ∧ sh.ans 2 = [] ∧ sh.ans 3 = [] ∧ sh.ctl = []

def witBP (t : TCtl) (sh : Shadow Nat) (evs : List (Nat × Ev)) : Prop :=
  (t.pc = 0 ∧ t.owed = none ∧ (∃ la lk, sh = Shadow.start la lk) ∧ evs = witBEv0) ∨
  (t.pc = 1 ∧ (∃ p, t.owed = some p ∧ p.ins = .pick 0 1 ∧ p.ticked = false) ∧
    witBProps sh ∧ evs = witBEv0) ∨
  (t.pc = 1 ∧ (∃ p, t.owed = some p ∧ p.ins = .pick 0 1 ∧ p.ticked = true) ∧
    witBProps sh ∧ evs = [(3, .touch 0 0 0), (4, .access witBHandle ⟨0, .write, 4096, .rlx, 0, none, 0, 0, 0, {}, none,
        none⟩
        none 0),
      (5, .tick 0 0 false), (6, .touch 0 0 0)]) ∨
  (t.pc = 1 ∧ t.owed = none ∧ witBProps sh ∧
    evs = [(4, .access witBHandle ⟨0, .write, 4096, .rlx, 0, none, 0, 0, 0, {}, none, none⟩ none 0),
      (5, .tick 0 0 false), (6, .touch 0 0 0)]) ∨
  (t.pc = 2 ∧ (∃ p, t.owed = some p ∧ p.ins = .store 0 2 3 .rlx 0 0 none ∧ p.ticked = false) ∧
    witBProps sh ∧ evs = [(5, .tick 0 0 false), (6, .touch 0 0 0)]) ∨
  (t.pc = 2 ∧ (∃ p, t.owed = some p ∧ p.ins = .store 0 2 3 .rlx 0 0 none ∧ p.ticked = true) ∧
    witBProps sh ∧ evs = [(6, .touch 0 0 0)]) ∨
  (t.pc = 2 ∧ t.owed = none ∧ witBProps sh ∧ evs = [])

def witBQ (u : TCtl) (sh' : Shadow Nat) (rest : List (Nat × Ev)) : Prop :=
  (rest = witBEv0 ∧ (u.pc = 0 ∨ u.pc = 1)) ∨
  (rest = [(3, .touch 0 0 0), (4, .access witBHandle ⟨0, .write, 4096, .rlx, 0, none, 0, 0, 0, {}, none, none⟩ none 0),
      (5, .tick 0 0 false), (6, .touch 0 0 0)] ∧ u.pc = 1) ∨
  (rest = [(4, .access witBHandle ⟨0, .write, 4096, .rlx, 0, none, 0, 0, 0, {}, none, none⟩ none 0),
      (5, .tick 0 0 false), (6, .touch 0 0 0)] ∧ u.pc = 1 ∧ u.owed = none ∧ witBProps sh') ∨
  (rest = [(5, .tick 0 0 false), (6, .touch 0 0 0)] ∧ u.pc = 2) ∨
  (rest = [(6, .touch 0 0 0)] ∧ u.pc = 2) ∨
  (rest = [] ∧ u.pc = 2 ∧ u.owed = none ∧ witBProps sh')

theorem witBPlantProps (upto : Nat) (sh : Shadow Nat) :
    (Shadow.plantTo witBX witCode hwZero witOutside 0 upto sh).capAns = sh.capAns ∧
    (Shadow.plantTo witBX witCode hwZero witOutside 0 upto sh).ans = sh.ans ∧
    (Shadow.plantTo witBX witCode hwZero witOutside 0 upto sh).ctl = sh.ctl := by
  induction upto generalizing sh with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    have hstep : Shadow.plantTo witBX witCode hwZero witOutside 0 (n + 1) sh =
        (fun s j => if s.faultsTo ≤ j then
          match witBX.event j with
          | some (.fault l v) => { s with memAns := fun w => if w = l then [witBX.size] else s.memAns w, faultsTo := j + 1 }
          | some e => if e.shapeCarrying && decide (e.ctx ≠ 0) then
              { s with faultsTo := j + 1, shape := s.shape ||| e.shapeContrib, shapeAns :=
                  if witOutside e.ctx = true ∧ e.shapeContrib = 0 then s.shapeAns
                  else s.shapeAns ++ recvIdxTo witBX witCode hwZero witOutside e.ctx j }
            else { s with faultsTo := j + 1 }
          | none => { s with faultsTo := j + 1 }
          else s) (Shadow.plantTo witBX witCode hwZero witOutside 0 n sh) n := by
      simp only [Shadow.plantTo, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rfl
    rw [hstep]
    dsimp only
    obtain ⟨h1, h2, h3⟩ := ih sh
    split
    · cases h : witBX.event n with
      | none => exact ⟨h1, h2, h3⟩
      | some e =>
        cases e <;> first
          | exact ⟨h1, h2, h3⟩
          | (dsimp only; split <;> exact ⟨h1, h2, h3⟩)
    · exact ⟨h1, h2, h3⟩

/-- A control a thread restarts from stands at the entry and owes nothing. -/
theorem restart_entry {code : Code} {c : Ctx} {t : TCtl} (h : RestartTCtlOk code c t) :
    t.pc = code.entry c ∧ t.owed = none := by
  rcases h with h | rfl
  · exact ⟨h.1, h.2.2.2⟩
  · exact ⟨rfl, rfl⟩

theorem witBStages {t : TCtl} {sh : Shadow Nat} {evs : List (Nat × Ev)} {u : TCtl}
    {sh' : Shadow Nat} {rest : List (Nat × Ev)}
    (h : ShadowVisits witBX witCode hwZero witOutside 0 t sh evs u sh' rest) :
    witBP t sh evs → witBQ u sh' rest := by
  induction h with
  | here _ =>
    intro hp
    rcases hp with ⟨hpc, hno, ⟨la, lk, rfl⟩, rfl⟩ | ⟨hpc, _, _, rfl⟩ | ⟨hpc, _, _, rfl⟩ | ⟨hpc, howed, hprops, rfl⟩ |
      ⟨hpc, _, _, rfl⟩ | ⟨hpc, _, _, rfl⟩ | ⟨hpc, howed, hprops, rfl⟩
    · exact Or.inl ⟨rfl, Or.inl hpc⟩
    · exact Or.inl ⟨rfl, Or.inr hpc⟩
    · exact Or.inr (Or.inl ⟨rfl, hpc⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hpc, howed, hprops⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hpc⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hpc⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hpc, howed, hprops⟩))))
  | silent dm0 w0 howed0 hins0 hsil _ _ hsub ih =>
    intro hp
    rcases hp with ⟨hpc, hno, ⟨la, lk, rfl⟩, rfl⟩ | ⟨hpc, howed, -, -⟩ | ⟨hpc, howed, -, -⟩ | ⟨hpc, -, -, -⟩ |
      ⟨hpc, howed, -, -⟩ | ⟨hpc, howed, -, -⟩ | ⟨hpc, -, -, -⟩
    · rw [hpc] at hins0
      cases hins0
      cases hsil
      have hev0 : witBX.event 0 = some (.recv 1 witBMsg) := rfl
      have hev1 : witBX.event 1 = some (.grant 1 0 witBHandle none 8) := rfl
      have hrecv : recvIdxTo witBX witCode hwZero witOutside 1 1 = [0] := by
        simp only [recvIdxTo, List.range_one, List.filterMap_cons, List.filterMap_nil, hev0]
        have hcond : (1 = 1 ∧ TakenByB witBX witCode hwZero witOutside 1 witBMsg.qid 0 1) :=
          ⟨rfl, Or.inl ⟨rfl, Nat.zero_lt_one, witBMsg, rfl, rfl, witBNoCrash, fun r msg hr _ _ => by
            interval_cases r
            exact Nat.le_refl 0⟩⟩
        rw [if_pos hcond]
      have hplant : Shadow.plantTo witBX witCode hwZero witOutside 0 2 (Shadow.start la lk) =
          { Shadow.start la lk with faultsTo := 2, shape := 8, shapeAns := [0] } := by
        simp only [show List.range 2 = [0, 1] from rfl, Shadow.plantTo, Shadow.start, Shadow.empty, Ev.ctx,
          List.foldl_cons, List.foldl_nil, hev0, hev1, Ev.shapeCarrying, Ev.shapeContrib, hrecv,
          show decide ((1 : Nat) ≠ 0) = true from rfl, Nat.le_refl, if_true, Bool.false_and, Bool.false_eq_true,
          if_false, Nat.zero_add, Bool.true_and, ne_eq, Nat.one_ne_zero, not_false_eq_true, decide_true]
        all_goals rfl
      refine ih (Or.inr (Or.inl ⟨congrArg Nat.succ hpc, ⟨_, rfl, rfl, rfl⟩, ?_, rfl⟩))
      simp only [ShadowVisits.clearFor, Shadow.step, Instr.flow, Shadow.inAns, Shadow.ctlAns,
        Shadow.at, show nextIndex witBX witBEv0 = 2 from rfl, hplant, tookB, freeLabB,
        Instr.memWords, Instr.memAddr]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · obtain ⟨p, hp1, -, -⟩ := howed
      rw [hp1] at howed0
      cases howed0
    · obtain ⟨p, hp1, -, -⟩ := howed
      rw [hp1] at howed0
      cases howed0
    · rw [hpc] at hins0
      cases hins0
      cases hsil
    · obtain ⟨p, hp1, -, -⟩ := howed
      rw [hp1] at howed0
      cases howed0
    · obtain ⟨p, hp1, -, -⟩ := howed
      rw [hp1] at howed0
      cases howed0
    · rw [hpc] at hins0
      cases hins0
  | emit dm0 w0 howed0 hins0 hem _ _ hsub ih =>
    intro hp
    rcases hp with ⟨hpc, hno, -, -⟩ | ⟨hpc, howed, -, -⟩ | ⟨hpc, howed, -, -⟩ | ⟨hpc, -, hprops, hev⟩ |
      ⟨hpc, howed, -, -⟩ | ⟨hpc, howed, -, -⟩ | ⟨hpc, -, -, -⟩
    · rw [hpc] at hins0
      cases hins0
      cases hem
    · obtain ⟨p, hp1, -, -⟩ := howed
      rw [hp1] at howed0
      cases howed0
    · obtain ⟨p, hp1, -, -⟩ := howed
      rw [hp1] at howed0
      cases howed0
    · rw [hpc] at hins0
      cases hins0
      cases hem
      injection hev with _ htail
      subst htail
      refine ih (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp only [TCtl.next]; change _ + 1 = 2; rw [show ∀ l : TCtl, (TCtl.atJoin witCode.joinAt l).pc = l.pc from fun l => rfl, hpc], ⟨_, rfl, rfl, rfl⟩, ?_, rfl⟩)))))
      obtain ⟨hcap, hans2, hans3, hctl⟩ := hprops
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [ShadowVisits.clearForEv, ShadowVisits.clearFor, Shadow.step, Instr.flow, Shadow.at,
          List.mem_nil_iff, if_false, Instr.memWords, Instr.memAddr, Option.map_some,
          Option.toList_some, (witBPlantProps _ _).1, hcap]
      · simp only [ShadowVisits.clearForEv, ShadowVisits.clearFor, Shadow.step, Instr.flow, Shadow.at,
          List.mem_nil_iff, if_false, Instr.memWords, Instr.memAddr, Option.map_some, Option.toList_some, (witBPlantProps _ _).2.1, hans2]
        try split <;> simp only [(witBPlantProps _ _).2.1, hans2]
      · simp only [ShadowVisits.clearForEv, ShadowVisits.clearFor, Shadow.step, Instr.flow, Shadow.at,
          List.mem_nil_iff, if_false, Instr.memWords, Instr.memAddr, Option.map_some, Option.toList_some, (witBPlantProps _ _).2.1, hans3]
        try split <;> simp only [(witBPlantProps _ _).2.1, hans3]
      · simp only [ShadowVisits.clearForEv, ShadowVisits.clearFor, Shadow.step, Instr.flow, Shadow.at,
          List.mem_nil_iff, if_false, Instr.memWords, Instr.memAddr, Option.map_some,
          Option.toList_some, (witBPlantProps _ _).2.2, hctl]
        try split <;> simp only [(witBPlantProps _ _).2.2, List.filter_nil, hctl]
        try rfl
    · obtain ⟨p, hp1, -, -⟩ := howed
      rw [hp1] at howed0
      cases howed0
    · obtain ⟨p, hp1, -, -⟩ := howed
      rw [hp1] at howed0
      cases howed0
    · rw [hpc] at hins0
      cases hins0
  | tick ht1 ht2 hsub ih =>
    intro hp
    rcases hp with ⟨hpc, hno, -, -⟩ | ⟨hpc, howed, hprops, hev⟩ | ⟨hpc, howed, hprops, hev⟩ |
      ⟨hpc, howed, hprops, hev⟩ | ⟨hpc, howed, hprops, hev⟩ | ⟨hpc, howed, hprops, hev⟩ |
      ⟨hpc, howed, hprops, hev⟩
    · rw [hno] at ht1
      cases ht1
    · obtain ⟨p, hp1, hpins, -⟩ := howed
      obtain rfl := Option.some.inj (ht1.symm.trans hp1)
      refine ih (Or.inr (Or.inr (Or.inl ⟨hpc, ⟨_, rfl, hpins, rfl⟩, hprops, ?_⟩)))
      have h2 := congrArg List.tail hev
      simpa only [witBEv0, List.tail_cons] using h2
    · obtain ⟨p, hp1, -, hticked⟩ := howed
      obtain rfl := Option.some.inj (ht1.symm.trans hp1)
      rw [hticked] at ht2
      cases ht2
    · rw [howed] at ht1
      cases ht1
    · obtain ⟨p, hp1, hpins, -⟩ := howed
      obtain rfl := Option.some.inj (ht1.symm.trans hp1)
      refine ih (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp only [hpc], ⟨_, rfl, hpins, rfl⟩, hprops, ?_⟩))))))
      have h2 := congrArg List.tail hev
      simpa only [List.tail_cons] using h2
    · obtain ⟨p, hp1, -, hticked⟩ := howed
      obtain rfl := Option.some.inj (ht1.symm.trans hp1)
      rw [hticked] at ht2
      cases ht2
    · rw [howed] at ht1
      cases ht1
  | touch ht1 ht2 hsub ih =>
    intro hp
    rcases hp with ⟨hpc, hno, -, -⟩ | ⟨hpc, howed, hprops, hev⟩ | ⟨hpc, howed, hprops, hev⟩ |
      ⟨hpc, howed, hprops, hev⟩ | ⟨hpc, howed, hprops, hev⟩ | ⟨hpc, howed, hprops, hev⟩ |
      ⟨hpc, howed, hprops, hev⟩
    · rw [hno] at ht1
      cases ht1
    · obtain ⟨p, hp1, -, hticked⟩ := howed
      obtain rfl := Option.some.inj (ht1.symm.trans hp1)
      rw [hticked] at ht2
      cases ht2
    · refine ih (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpc, rfl, hprops, ?_⟩))))
      have h2 := congrArg List.tail hev
      simpa only [List.tail_cons] using h2
    · rw [howed] at ht1
      cases ht1
    · obtain ⟨p, hp1, -, hticked⟩ := howed
      obtain rfl := Option.some.inj (ht1.symm.trans hp1)
      rw [hticked] at ht2
      cases ht2
    · refine ih (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hpc, rfl, hprops, ?_⟩))))))
      have h2 := congrArg List.tail hev
      simpa only [List.tail_cons] using h2
    · rw [howed] at ht1
      cases ht1
  | spec _ _ _ _ _ _ =>
    intro hp
    rcases hp with ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ |
      ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ <;>
      first
        | (simp only [witBEv0] at hev; injection hev with hhead _; cases hhead)
        | cases hev
  | answer _ =>
    intro hp
    rcases hp with ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ |
      ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ <;>
      first
        | (simp only [witBEv0] at hev; injection hev with hhead _; cases hhead)
        | cases hev
  | crash he _ _ =>
    intro hp
    rcases he with rfl | rfl <;> rcases hp with ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ |
      ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ <;>
      first
        | (simp only [witBEv0] at hev; injection hev with hhead _; cases hhead)
        | cases hev
  | glitch _ _ _ =>
    intro hp
    rcases hp with ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ |
      ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ <;>
      first
        | (simp only [witBEv0] at hev; injection hev with hhead _; cases hhead)
        | cases hev
  | glitchPc _ _ _ _ =>
    intro hp
    rcases hp with ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ |
      ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ <;>
      first
        | (simp only [witBEv0] at hev; injection hev with hhead _; cases hhead)
        | cases hev
  | stopCrash _ _ _ _ _ _ _ _ =>
    intro hp
    rcases hp with ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ |
      ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ <;>
      first
        | (simp only [witBEv0] at hev; injection hev with hhead _; cases hhead)
        | cases hev

theorem answersCurrentB_erfuellbar :
    ∃ (E : Execution → Prop) (code : Code) (hw : Hw) (decl : Decl),
      AnswersCurrentB E code hw decl := by
  refine ⟨fun x => x = witBX, witCode, hwZero, { Decl.ofText "" with outside := witOutside }, ?_, ?_⟩
  · intro x hx c evs t0 u sh i e rest ins w t' hout hev hst hderiv howed hins hemit j hj
    subst hx
    have hc1 : c ≠ 1 := by
      intro hcc
      subst hcc
      change witOutside 1 = false at hout
      cases hout
    by_cases hc0 : c = 0
    · subst hc0
      have hq := witBStages hderiv (Or.inl ⟨(restart_entry hst).1, (restart_entry hst).2, ⟨_, _, rfl⟩, witBEventsOf0 hev⟩)
      rcases hq with ⟨hrest, hpc⟩ | ⟨hrest, hpc⟩ | ⟨hrest, hpc, -, hprops⟩ | ⟨hrest, hpc⟩ |
        ⟨hrest, hpc⟩ | ⟨hrest, -, -, -⟩
      · simp only [witBEv0] at hrest
        injection hrest with hhead _
        cases hhead
        rcases hpc with hpc | hpc
        · rw [hpc] at hins
          cases hins
          cases hemit
        · rw [hpc] at hins
          cases hins
          cases hemit
      · injection hrest with hhead _
        cases hhead
        rw [hpc] at hins
        cases hins
        cases hemit
      · injection hrest with hhead _
        cases hhead
        obtain ⟨hcap, hans2, hans3, hctl⟩ := hprops
        have hins2 : ins = .store 0 2 3 .rlx 0 0 none := by
          rw [hpc] at hins
          exact (Option.some.inj hins).symm
        subst hins2
        simp only [Shadow.deps, Instr.effect, Shadow.inAns, Instr.flow, Shadow.at, Shadow.ctlAns,
          show Width.regs 0 2 = [2] from rfl, List.cons_append,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_nil,
          Option.toList_none, if_true, hcap, hans2, hans3, hctl] at hj
        have hj0 : j = 0 := by
          rcases List.mem_append.mp hj with h | h
          · obtain ⟨r, h1, h2⟩ := List.mem_flatMap.mp h
            cases List.mem_singleton.mp h1
            rw [hans3] at h2
            cases h2
          · exact List.mem_singleton.mp h
        subst hj0
        refine Or.inr ⟨1, witBMsg, rfl, Or.inl (Or.inl ⟨rfl, by omega, witBMsg, rfl, rfl, witBNoCrash, ?_⟩)⟩
        intro r msg hr hev2 _
        by_cases hr0 : r = 0
        · subst hr0
          omega
        · interval_cases r
          · exact absurd hr0 (by decide)
          · simp only [witBX, Execution.ofList, List.getElem?_cons_succ,
              List.getElem?_cons_zero] at hev2
            cases hev2
          · simp only [witBX, Execution.ofList, List.getElem?_cons_succ,
              List.getElem?_cons_zero] at hev2
            cases hev2
          · simp only [witBX, Execution.ofList, List.getElem?_cons_succ,
              List.getElem?_cons_zero] at hev2
            cases hev2
      · rw [hpc] at hins
        cases hins
      · rw [hpc] at hins
        cases hins
      · cases hrest
    · have hev0 : evs = [] := witBEventsOfNe hc0 hc1 hev
      subst hev0
      cases hderiv with
      | silent _ _ _ _ _ _ _ hsub =>
        cases hsub with
        | silent _ _ h1 _ _ _ _ _ => cases h1
  · intro x hx c evs t0 u sh i rest shp hout hev hst hderiv howed hins j hj
    subst hx
    have hc1 : c ≠ 1 := by
      intro hcc
      subst hcc
      change witOutside 1 = false at hout
      cases hout
    by_cases hc0 : c = 0
    · subst hc0
      have hq := witBStages hderiv (Or.inl ⟨(restart_entry hst).1, (restart_entry hst).2, ⟨_, _, rfl⟩, witBEventsOf0 hev⟩)
      rcases hq with ⟨hrest, -⟩ | ⟨hrest, -⟩ | ⟨hrest, -, -, -⟩ | ⟨hrest, -⟩ | ⟨hrest, -⟩ |
        ⟨hrest, -, -, -⟩ <;>
        first
          | (simp only [witBEv0] at hrest; injection hrest with hhead _; cases hhead)
          | cases hrest
    · have hev0 : evs = [] := witBEventsOfNe hc0 hc1 hev
      subst hev0
      cases hderiv with
      | silent _ _ _ _ _ _ _ hsub =>
        cases hsub with
        | silent _ _ h1 _ _ _ _ _ => cases h1


end Gabbro.Core.Axiomatic
