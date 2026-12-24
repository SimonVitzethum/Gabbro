module

public import Core.Trusted.Proofs.AB.Runtime.Mca
public import Core.Trusted.Proofs.AB.Run.Between
public import Core.Trusted.Proofs.Memory.Found
public import Core.Trusted.Proofs.AB.Run.Theorem.TheoremCache
public import Mathlib.Tactic.IntervalCases

/-
  Every run of A that keeps A's guarantees, crashes included, read as events, is an execution of B of the same
  code under the same hardware choice: the reading is well formed (`reading_wf`), satisfies B's runtime
  (`reading_runtime`), every context of the program follows its code from its entry and again from its entry
  after every crash (`sim_run`) and acts only after its spawn, and every outside party only receives answers and
  writes as B allows.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

theorem outside_dom_eq_dom {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom dR) run (Origin decl hw))
    (hg : RunGuarantees decl (State.empty dom dR) run hw) {c : Ctx} (hc : decl.outside c = true)
    {τ : Nat} (hτ : τ ≤ run.length) :
    ((State.empty dom dR).after (run.take τ)).dom c = dom c := by
  have hres := not_mem_restore_of_cryptoHygienic hg.cryptoHygienic
  rcases domCase dom run c hres τ hτ with ⟨-, hdom⟩ | ⟨s, hs, hcase, -⟩
  · exact hdom
  · rcases hcase with ⟨c0, hs0⟩ | ⟨shp, hs0⟩ | ⟨hs0, hcrashdom⟩
    · have hconf := allSteps_at hg.outsideCleared (show s < run.length by omega)
      have hseq : run[s] =
          .spawn c0 c (((State.empty dom dR).after (run.take τ)).dom c) :=
        Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hs0)
      rw [hseq] at hconf
      have hconf' : decl.outside c = false := hconf
      rw [hconf'] at hc
      cases hc
    · have horigs := allSteps_at horig (show s < run.length by omega)
      have hseq : run[s] =
          .switchDomain c (((State.empty dom dR).after (run.take τ)).dom c) shp :=
        Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hs0)
      rw [hseq] at horigs
      rcases horigs with ⟨c1, -, -, hout1, hctx1, -, -⟩ | ho | ⟨hT, -, -⟩
      · have hcc1 : c = c1 := hctx1
        subst hcc1
        rw [hout1] at hc
        cases hc
      · exact (ho : False).elim
      · cases hT
    · rw [hcrashdom]
      rcases startCase dom run c hres τ hτ with ⟨-, hstart⟩ | ⟨s2, _, hs2, hs0, -⟩
      · exact hstart
      · have hconf := allSteps_at hg.outsideCleared (show s2 < run.length by omega)
        have hseq : run[s2] =
            .spawn _ c (((State.empty dom dR).after (run.take τ)).startDom c) :=
          Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hs0)
        rw [hseq] at hconf
        have hconf' : decl.outside c = false := hconf
        rw [hconf'] at hc
        cases hc

/-- An outside party never ends: only a context of the program stops. -/
theorem outside_not_ended {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {c : Ctx} (hc : decl.outside c = true) (n : Nat) (hn : n ≤ run.length) :
    ((State.empty dom dR).after (run.take n)).ended c = false := by
  cases he : ((State.empty dom dR).after (run.take n)).ended c with
  | false => rfl
  | true =>
    obtain ⟨k, _shp, hk, hrk, _⟩ :=
      ended_origin dom run c (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) n hn he
    have hkl : k < run.length := by omega
    rcases hrk with hrk | ⟨c₀, _shp2, hrk⟩
    · have ho := allSteps_at hR.origin hkl
      rw [List.getElem?_eq_getElem hkl] at hrk
      rw [Option.some.inj hrk] at ho
      rcases ho with ⟨c', _, _, hout, hctx, _⟩ | ho | ⟨hTk, _⟩
      · have hcc : c = c' := hctx
        rw [← hcc, hc] at hout
        cases hout
      · exact (ho : False).elim
      · cases hTk
    · have hoc := allSteps_at hR.guar.outsideCleared hkl
      rw [List.getElem?_eq_getElem hkl] at hrk
      rw [Option.some.inj hrk] at hoc
      have hoc' : decl.outside c = false := hoc.1
      rw [hc] at hoc'
      cases hoc'

/-- The step at an index of an event of the reading has the context of the event. -/
theorem reading_step_ctx {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {k : Nat} {e : Ev} (hk : k < run.length)
    (he : e = readStep ((State.empty dom dR).after (run.take k)) (readRun (State.empty dom dR) [] (run.take k)) run[k]) :
    run[k].ctx = e.ctx := by
  rw [he, readStep_ctx (allSteps_at (hR.guar.faithful hR.coh) hk)]

/-- Two events a context follows, in index order, are ordered by happens-before. -/
theorem hb_of_mine {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {c : Ctx} {p q : Nat × Ev} (hpq : p.1 < q.1)
    (hp : (readX dom dR ua run).event p.1 = some p.2) (hpm : Mine c p.2)
    (hq : (readX dom dR ua run).event q.1 = some q.2) (hqm : Mine c q.2) : Hb (readX dom dR ua run) p.1 q.1 := by
  have hp' : (readRun (State.empty dom dR) [] run)[p.1]? = some p.2 := hp
  have hq' : (readRun (State.empty dom dR) [] run)[q.1]? = some q.2 := hq
  rcases mine_iff.mp hqm with hqc | hqc
  · rcases mine_iff.mp hpm with hpc | hpc
    · exact hb_to_mine hpq hp' hpc hq' hqm
    · rcases hpc with hpc | hpc
      · rw [hpc] at hp'
        exact hb_from_crash hpq hp' (by rw [hq']; rfl)
      · rw [hpc] at hp'
        exact hb_from_crashWarm hpq hp' (by rw [hq']; rfl)
  · rcases hqc with hqc | hqc
    · rw [hqc] at hq'
      exact hb_to_crash hpq (by rw [hp']; rfl) hq'
    · rw [hqc] at hq'
      exact hb_to_crashWarm hpq (by rw [hp']; rfl) hq'

/-- A function update at a point takes the new value there and the old value elsewhere. -/
theorem upd_cases {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) (x : α) :
    upd f a b x = b ∨ upd f a b x = f x := by
  unfold upd
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- An instruction step from a control whose registers are below `2 ^ 64` reaches such a control:
every register write masks to 64 bits. -/
theorem exec_reg_lt {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat} {tl : List (Ctx × Nat)}
    {ins : Instr} {r : Option Step} {l' : Ctl} (hx : Exec hw s c l d tl ins r l')
    (h : ∀ q, l.reg q < 2 ^ 64) (hword : ∀ x, s.word x < 2 ^ 64) : ∀ q, l'.reg q < 2 ^ 64 := by
  cases hx with
  | rmw | rmwFail =>
    refine Ctl.found_of (P := fun l => ∀ q, l.reg q < 2 ^ 64) (fun l r v b h q => ?_) h
    show (if q = r then v % 2 ^ 64 else l.reg q) < 2 ^ 64
    split
    · exact Nat.mod_lt _ (Nat.two_pow_pos 64)
    · exact h q
  | _ =>
    intro q
    have hq := h q
    (try simp only [Ctl.set, Ctl.setRel, Ctl.next, Ctl.branched, Ctl.withCap, Ctl.withCapLab,
      Ctl.cleared, Ctl.protectNext, upd]) <;> (try split) <;>
      first | exact hq | exact hword _ | (apply Nat.mod_lt; positivity) | omega

/-- An instruction step from a state whose words and durable contents are below `2 ^ 64`, with
registers below `2 ^ 64`, writes no word or durable word at or above `2 ^ 64`: the only word
write takes a register value, and the only durable write copies a word. -/
theorem exec_state_lt {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat} {tl : List (Ctx × Nat)}
    {ins : Instr} {r : Option Step} {l' : Ctl} (hx : Exec hw s c l d tl ins r l')
    (hword : ∀ x, s.word x < 2 ^ 64) (hdurable : ∀ x, s.durable x < 2 ^ 64)
    (hreg : ∀ q, l.reg q < 2 ^ 64) (hfit : Fits r.toList) :
    (∀ x, (applyOpt s r).word x < 2 ^ 64) ∧ ∀ x, (applyOpt s r).durable x < 2 ^ 64 := by
  cases hx with
  | allocFresh k size label kind purpose layout exec base content hz hkeep hpos halign hdisj hfreed hbnd hdur hcontent =>
    constructor <;> intro x <;> simp only [applyOpt, Step.apply] <;> split <;>
      first | exact hcontent x | exact hword x | exact hdurable x
  | allocSFresh k st size label kind purpose layout exec base content hz hkeep hpos halign hdisj hfreed hbnd hdur hcontent =>
    constructor <;> intro x <;> simp only [applyOpt, Step.apply] <;> split <;>
      first | exact hcontent x | exact hword x | exact hdurable x
  | allocPFresh k st pages label purpose base content hz hkeep hpos halign hdisj hfreed hbnd hdur hcontent =>
    constructor <;> intro x <;> simp only [applyOpt, Step.apply] <;> split <;>
      first | exact hcontent x | exact hword x | exact hdurable x
  | load | rmwFail => exact ⟨hword, hdurable⟩
  | store k off v order ty width auth =>
    refine ⟨fun x => ?_, fun x => hdurable x⟩
    show upd s.word _ _ x < 2 ^ 64
    rcases upd_cases s.word _ _ x with h | h <;> rw [h]
    · exact Bytes.set_lt (hfit _ _ _ _ _ List.mem_cons_self) (hword _) (hreg _)
    · exact hword x
  | rmw op r k off v order ty width n hn =>
    have hp := hfit _ _ _ _ _ List.mem_cons_self
    refine ⟨fun x => ?_, fun x => hdurable x⟩
    show upd s.word _ _ x < 2 ^ 64
    rcases upd_cases s.word _ _ x with h | h <;> rw [h]
    · exact Bytes.set_lt hp (hword _) (RmwOp.eval_lt (Nat.le_trans (Nat.le_add_left _ _) hp)
        (Nat.lt_of_le_of_lt (Bytes.get_le _ _) (hword _)) (hreg _) hn)
    · exact hword x
  | _ =>
    constructor <;> intro x <;> have hw1 := hword x <;> have hd1 := hdurable x <;>
      (try simp only [applyOpt, Step.apply]) <;> (try split) <;>
      first | exact hw1 | exact hd1 | exact hword _ | exact hdurable _ | exact hreg _ | omega |
        (rcases upd_cases _ _ _ x with h | h <;> rw [h] <;>
          first | exact hw1 | exact hd1 | exact hword _ | exact hdurable _ | exact hreg _ | omega)

/-- One code step keeps registers, words, durable contents and queued device values below
`2 ^ 64`, unless it emits a restore or an undeclared write (both excluded): register writes mask
to 64 bits, word writes take a register value, a device value the outside step bounds, a queued
device value, or the durable contents on a crash, and the other steps leave them alone. -/
theorem cstep_bounds {code : Code} {decl : Decl} {hw : Hw} {u t : CSys} {e : Option CEv}
    (hst : CStep code decl hw u e t)
    (hreg : ∀ c r, (u.ctl c).reg r < 2 ^ 64) (hword : ∀ l, u.ref.word l < 2 ^ 64)
    (hdurable : ∀ l, u.ref.durable l < 2 ^ 64)
    (hpend : ∀ p ∈ u.ref.devPending, p.2.2.value < 2 ^ 64)
    (hres : ∀ snap : Snap, .restore snap ∉ CEv.emit e)
    (huw : ∀ l v, .undWrite l v ∉ CEv.emit e) (hfit : Fits (CEv.emit e)) :
    (∀ c r, (t.ctl c).reg r < 2 ^ 64) ∧ (∀ l, t.ref.word l < 2 ^ 64) ∧
      (∀ l, t.ref.durable l < 2 ^ 64) ∧ ∀ p ∈ t.ref.devPending, p.2.2.value < 2 ^ 64 := by
  cases hst with
  | @act c ins ro l _ _ _ _ _ hx =>
    refine ⟨fun c' q => ?_, (exec_state_lt hx hword hdurable (fun q => hreg c q) fun _ _ _ _ _ h => hfit _ _ _ _ _
        (List.mem_append_left _ h)).1,
      (exec_state_lt hx hword hdurable (fun q => hreg c q) fun _ _ _ _ _ h => hfit _ _ _ _ _ (List.mem_append_left _
          h)).2, fun p hp => ?_⟩
    · by_cases hcc : c' = c
      · simp only [upd, if_pos hcc]
        exact exec_reg_lt hx (fun q => hreg c q) hword q
      · simp only [upd, if_neg hcc]
        exact hreg c' q
    · cases hx <;> simp only [applyOpt, Step.apply] at hp <;> exact hpend p hp
  | spec => exact ⟨hreg, fun x => hword x, fun x => hdurable x, hpend⟩
  | noise => exact ⟨hreg, fun x => hword x, fun x => hdurable x, hpend⟩
  | @env r' ctl' ho hnd =>
    cases r' with
    | undWrite l v =>
      exact absurd (by simp only [CEv.emit]; exact List.mem_cons_self) (huw l v)
    | devWrite c0 via ev =>
      refine ⟨fun c r => by rw [hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))]; exact hreg c r, fun x => hword x, fun x => hdurable x, fun p hp => ?_⟩
      simp only [Step.apply, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ho.2.2.2.2.2.2.2.2.1
      · exact hpend p hp
    | crash =>
      refine ⟨fun c r => by
        rcases hnd.1 (Or.inl rfl) c with hadm | hinit
        · exact (hadm.2.1 r).2.2.2.2.2.2.1
        · show (ctl' c).reg r < 2 ^ 64
          rw [hinit]; show (0 : Nat) < 2 ^ 64; positivity, fun x => hdurable x,
        fun x => hdurable x, fun p hp => by simp only [Step.apply, List.not_mem_nil] at hp⟩
    | fault l v =>
      refine ⟨fun c r => by rw [hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))]; exact hreg c r, fun x => ?_, fun x => ?_, hpend⟩
      · by_cases hxx : x = l
        · subst hxx
          simp only [Step.apply, upd, if_pos rfl]
          exact ho.2
        · simp only [Step.apply, upd, if_neg hxx]
          exact hword x
      · by_cases hxx : x = l
        · subst hxx
          simp only [Step.apply, upd, if_pos rfl]
          exact ho.2
        · simp only [Step.apply, upd, if_neg hxx]
          exact hdurable x
    | drainDev ll =>
      refine ⟨fun c r => by rw [hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))]; exact hreg c r, fun x => ?_, fun x => hdurable x, fun p hp => ?_⟩
      · by_cases hxx : x = ll
        · simp only [Step.apply, if_pos hxx]
          cases hfind : u.ref.devPending.find? (fun p => p.2.2.loc = ll) with
          | none => exact hword x
          | some p =>
            exact hpend p (by
              have hgen : ∀ (l : List (Ctx × Cap × Event)),
                  (l.find? (fun p => p.2.2.loc = ll)) = some p → p ∈ l := by
                intro l
                induction l with
                | nil =>
                  intro h
                  cases h
                | cons a l ih =>
                  intro h
                  simp only [List.find?_cons] at h
                  split at h
                  · next hpa =>
                    have hpa2 : p = a := Option.some.inj h.symm
                    subst hpa2
                    exact List.mem_cons_self ..
                  · exact List.mem_cons_of_mem _ (ih h)
              exact hgen _ hfind)
        · simp only [Step.apply, if_neg hxx]
          exact hword x
      · simp only [Step.apply, List.mem_filter] at hp
        exact hpend p hp.1
    | restore snap =>
      exact absurd (by simp only [CEv.emit]; exact List.mem_cons_self) (hres snap)
    | access c0 via ev a dur =>
      refine ⟨fun c r => by rw [hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))]; exact hreg c r, fun x => ?_, fun x => hdurable x, hpend⟩
      by_cases hw : ev.kind.writes = true
      · by_cases hxx : x = ev.loc
        · subst hxx
          simp only [Step.apply, hw, ↓reduceIte]
          have hupd : upd u.ref.word ev.loc ev.value ev.loc = ev.value := by
            unfold upd
            rw [if_pos rfl]
          rw [hupd]
          exact ho.2.2.2.2.2.2.2.2.2.2.2.2.1
        · simp only [Step.apply, hw, ↓reduceIte]
          have hupd : upd u.ref.word ev.loc ev.value x = u.ref.word x := by
            unfold upd
            rw [if_neg hxx]
          rw [hupd]
          exact hword x
      · simp only [Step.apply, hw, ↓reduceIte]
        exact hword x
    | allocFresh c0 base size label kind _ dur layout exec shape content =>
      obtain ⟨_, _, _, _, hkf, _, _, _, _, _, _, _, _, _, _, _, hcontent, _⟩ := ho
      refine ⟨fun c r => by
        rw [hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))]
        exact hreg c r, fun x => ?_, fun x => ?_, hpend⟩
      · by_cases hx : u.ref.keeps c0 base size label kind exec = false ∧ base ≤ x ∧ x < base + size
        · simp only [Step.apply, if_pos hx]
          exact hcontent x
        · simp only [Step.apply, if_neg hx]
          exact hword x
      · by_cases hx : u.ref.keeps c0 base size label kind exec = false ∧ base ≤ x ∧ x < base + size
        · simp only [Step.apply, if_pos hx]
          exact hcontent x
        · simp only [Step.apply, if_neg hx]
          exact hdurable x
    | resetDev d =>
      refine ⟨fun c r => ?_, fun x => ?_, fun x => ?_, fun p hp => ?_⟩
      · rw [hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))]
        show (upd u.ctl d (Ctl.init code d) c).reg r < 2 ^ 64
        rcases upd_cases u.ctl d (Ctl.init code d) c with h | h <;> rw [h]
        · positivity
        · exact hreg c r
      · by_cases hx : ∃ b cell, u.ref.cells b = some cell ∧ u.ref.creator b cell.gen = d ∧ x < b + cell.size ∧ b ≤ x
        · simp only [Step.apply]
          split
          · positivity
          · exact hword x
        · simp only [Step.apply]
          split
          · positivity
          · exact hword x
      · by_cases hx : ∃ b cell, u.ref.cells b = some cell ∧ u.ref.creator b cell.gen = d ∧ x < b + cell.size ∧ b ≤ x
        · simp only [Step.apply]
          split
          · positivity
          · exact hdurable x
        · simp only [Step.apply]
          split
          · positivity
          · exact hdurable x
      · simp only [Step.apply] at hp
        cases hp
    | crashWarm =>
      refine ⟨fun c r => by
        rcases hnd.1 (Or.inr rfl) c with hadm | hinit
        · exact (hadm.2.1 r).2.2.2.2.2.2.1
        · show (ctl' c).reg r < 2 ^ 64
          rw [hinit]; show (0 : Nat) < 2 ^ 64; positivity, fun x => hdurable x,
        fun x => hdurable x, hpend⟩
    | clockJump c0 d0 =>
      refine ⟨fun c r => by
        rw [hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))]
        exact hreg c r, fun x => hword x, fun x => hdurable x, hpend⟩
    | drainDevTo c via ev v =>
      refine ⟨fun c r => by
        rw [hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))]
        exact hreg c r, fun x => by
        by_cases hx : x = ev.loc
        · subst hx
          simp only [Step.apply, upd]
          exact ho.2.2.2.2.1
        · simp only [Step.apply, upd]
          rw [if_neg hx]
          exact hword x, fun x => by
        simp only [Step.apply]
        exact hdurable x, fun p hp => by
        simp only [Step.apply] at hp
        exact hpend p (List.mem_reverse.mp (List.mem_of_mem_eraseP (List.mem_reverse.mp hp)))⟩
    | _ => exact ⟨by
        intro c r
        rw [hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))]
        exact hreg c r, fun x => by
        have hx2 := hword x
        have hx3 := hdurable x
        simp only [Step.apply]
        (try unfold upd)
        (try split) <;> first | exact hx2 | exact hx3 | exact hword _ | exact hdurable _ | positivity | (apply Nat.mod_lt; positivity) | omega,
        fun x => by
        have hx2 := hword x
        have hx3 := hdurable x
        simp only [Step.apply]
        (try unfold upd)
        (try split) <;> first | exact hx2 | exact hx3 | exact hword _ | exact hdurable _ | positivity | (apply Nat.mod_lt; positivity) | omega,
        fun p hp => by
        simp only [Step.apply] at hp
        exact hpend p hp⟩
  | @glitch c0 r0 v0 cap0 hfin hcpu hout hstart hend =>
    refine ⟨fun c' q => by
      have hq := hreg c' q
      have hq0 := hreg c0 q
      by_cases hcc : c' = c0
      · simp only [upd, if_pos hcc]
        show upd (u.ctl c0).reg r0 (v0 % 2 ^ 64) q < 2 ^ 64
        rcases upd_cases _ _ _ q with h | h <;> rw [h] <;> first | exact hq0 | (apply Nat.mod_lt; positivity)
      · unfold upd
        simp only []
        rw [if_neg hcc]
        exact hq, fun x => hword x, fun x => hdurable x, hpend⟩
  | @glitchPc c0 r0 v0 cap0 npc0 hfin hcpu hout hstart hend hn =>
    refine ⟨fun c' q => by
      have hq := hreg c' q
      have hq0 := hreg c0 q
      by_cases hcc : c' = c0
      · simp only [upd, if_pos hcc]
        show upd (u.ctl c0).reg r0 (v0 % 2 ^ 64) q < 2 ^ 64
        rcases upd_cases _ _ _ q with h | h <;> rw [h] <;> first | exact hq0 | (apply Nat.mod_lt; positivity)
      · unfold upd
        simp only []
        rw [if_neg hcc]
        exact hq, fun x => hword x, fun x => hdurable x, hpend⟩
  | clockJump => exact ⟨hreg, fun x => hword x, fun x => hdurable x, hpend⟩
  | @undSet c0 r0 v0 cap0 npc0 hfin hno hout hstart hend hv hn =>
    refine ⟨fun c' q => by
      have hq := hreg c' q
      have hq0 := hreg c0 q
      by_cases hcc : c' = c0
      · simp only [upd, if_pos hcc]
        show upd (u.ctl c0).reg r0 (v0 % 2 ^ 64) q < 2 ^ 64
        rcases upd_cases _ _ _ q with h | h <;> rw [h] <;> first | exact hq0 | (apply Nat.mod_lt; positivity)
      · unfold upd
        simp only []
        rw [if_neg hcc]
        exact hq, fun x => hword x, fun x => hdurable x, hpend⟩
  | @undRegRead c0 r0 v0 _ _ _ =>
    exact ⟨hreg, fun x => hword x, fun x => hdurable x, hpend⟩
  | @physObsCF c0 pc0 nxt0 _ _ _ =>
    exact ⟨hreg, fun x => hword x, fun x => hdurable x, hpend⟩
  | @restore snap0 _ =>
    exact absurd (List.mem_singleton.mpr rfl) (hres snap0)

end Gabbro.Core.AB
