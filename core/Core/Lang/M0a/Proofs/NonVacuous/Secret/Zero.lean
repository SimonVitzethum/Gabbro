module

public import Core.Trusted.Proofs.Axiomatic.Extra.New.BuiltIn
public import Core.Trusted.Proofs.AB.Read.Facts
public import Core.Trusted.Goal.Legs2

/-
  A program that writes no word reads zero wherever no other party writes another number. On machine A the memory keeps
  its zeros step by step; on machine B a read names the update it reads from, and each of them left a zero. The refuters
  of noninterference rest on it: a run without a secret of such a program shows no other value.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

/-- The instruction writes no word of its own choice. -/
def writesNone : Instr → Bool
  | .store .. | .rmw .. => false
  | _ => true

/-- Hardware on which nothing but the program and the declared parties acts: no fault, no crash, no undeclared party. -/
structure Shut (h : Hw) : Prop where
  faults : h.faults = false
  crashes : h.crashes = false
  steady : h.stableHw = true
  closed : h.noUndeclaredAccess = true
  quiet : h.deviceReadsQuiet = true
  kept : h.noRestore = true
  coherent : h.dmaCoherent = true
  fresh : h.zeroesFresh = true
  whole : h.noPartialReset = true

/-- The step writes no number but zero for an outside party. -/
def ZeroOutside (d : Decl) : Step → Prop
  | .access _ _ ev _ _ => d.outside ev.ctx = true → ev.kind.writes = true → ev.value = 0
  | _ => True

/-- An access of a context of the program has the value zero. -/
def ZeroInside (d : Decl) : Step → Prop
  | .access _ _ ev _ _ => d.outside ev.ctx = false → ev.value = 0
  | _ => True

variable {code : Code} {decl : Decl} {hw : Hw}

/-- An instruction that writes no word leaves a memory of zeros one, and what it reads is zero. -/
theorem exec_zero {s : State} {c : Ctx} {l l' : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {i : Instr} {r : Option Step}
    (hf : hw.zeroesFresh = true)
    (hs : ∀ a, s.word a = 0) (hi : writesNone i = true) (h : Exec hw s c l d tl i r l') :
    (∀ a, (applyOpt s r).word a = 0) ∧ ∀ t, r = some t → ZeroInside decl t := by
  cases h with
  | store | rmw | rmwFail => cases hi
  | load =>
    refine ⟨hs, fun t ht => ?_⟩
    cases ht
    intro _
    show Bytes.keep _ _ = 0
    rw [hs]
    exact Bytes.keep_zero _
  | alloc | allocS | allocP | erase =>
    refine ⟨fun a => ?_, fun t ht => (by cases ht; trivial)⟩
    show (if _ then 0 else s.word a) = 0
    rw [hs, ite_self]
  | allocFresh | allocSFresh | allocPFresh =>
    rename hw.zeroesFresh = false => h1
    rw [hf] at h1
    cases h1
  | _ => exact ⟨hs, fun t ht => (by cases ht <;> trivial)⟩

/-- A step of the environment likewise, where the outside writes zeros. -/
theorem outside_zero (H : Shut hw) {s : State} {r : Step} (hs : ∀ a, s.word a = 0) (hz : ZeroOutside decl r)
    (h : OutsideStep decl hw hw.confined hw.faults hw.crashes s r) :
    (∀ a, (r.apply s).word a = 0) ∧ ZeroInside decl r := by
  cases r with
  | access c via ev a d =>
    have ho : decl.outside ev.ctx = true := by rw [h.2.2.2.1]; exact h.1
    refine ⟨fun l => ?_, fun h1 => (by rw [ho] at h1; cases h1)⟩
    show (if ev.kind.writes then upd s.word ev.loc ev.value else s.word) l = 0
    split
    · rename_i h1
      rw [hz ho h1]
      unfold upd
      split
      · rfl
      · exact hs l
    · exact hs l
  | alloc =>
    refine ⟨fun a => ?_, trivial⟩
    show (if _ then 0 else s.word a) = 0
    rw [hs, ite_self]
  | recv | grant | share | preempt | flushDev => exact ⟨hs, trivial⟩
  | devWrite => exact absurd (H.coherent.symm.trans h.2.1) nofun
  | drainDev | drainDevTo => exact absurd (H.coherent.symm.trans h.1) nofun
  | crash | writeBack =>
    exact h.elim (fun h => absurd (H.crashes.symm.trans h) nofun) fun h => absurd (H.steady.symm.trans h) nofun
  | crashWarm => exact absurd (H.whole.symm.trans h.2) nofun
  | fault =>
    exact h.1.elim (fun h => absurd (H.faults.symm.trans h) nofun) fun h => absurd (H.steady.symm.trans h) nofun
  | resetDev => exact absurd (H.whole.symm.trans h.1) nofun
  | allocFresh => exact absurd (H.fresh.symm.trans h.2.2.2.1) nofun
  | undWrite =>
    exact h.1.elim (fun h => absurd (H.closed.symm.trans h) nofun) fun h => absurd (H.quiet.symm.trans h.1) nofun
  | undRead | copyOut | aliasPage | undRegRead | physObsCF | physObs | hwFlip | fork => exact ⟨hs, trivial⟩
  | _ => exact h.elim

/-- A step of the program or of its environment likewise. -/
theorem step_zero (hc : ∀ pc i, code.instr pc = some i → writesNone i = true) (H : Shut hw) {u v : CSys}
    {e : Option CEv} (hs : ∀ a, u.ref.word a = 0) (hz : ∀ r ∈ CEv.emit e, ZeroOutside decl r)
    (h : CStep code decl hw u e v) :
    (∀ a, v.ref.word a = 0) ∧ ∀ r ∈ CEv.emit e, ZeroInside decl r := by
  cases h with
  | act _ _ _ _ hi hx =>
    obtain ⟨h1, h2⟩ := exec_zero (decl := decl) H.fresh hs (hc _ _ hi) hx
    refine ⟨h1, fun r hr => ?_⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact h2 r (Option.mem_toList.mp hr)
    · rcases List.mem_cons.mp hr with rfl | hr
      · trivial
      · rcases List.mem_singleton.mp hr with rfl
        trivial
  | env h1 _ =>
    obtain ⟨h2, h3⟩ := outside_zero H hs (hz _ (.head _)) h1
    refine ⟨h2, fun r hr => ?_⟩
    rcases List.mem_singleton.mp hr with rfl
    exact h3
  | restore h1 => rw [H.kept] at h1; cases h1
  | spec | noise | glitch | undSet | clockJump | undRegRead | physObsCF | glitchPc =>
    refine ⟨hs, fun r hr => ?_⟩
    rcases List.mem_singleton.mp hr with rfl
    trivial

/-- In every run in which the outside writes zeros, the accesses of the program have the value zero. -/
theorem run_zero (hc : ∀ pc i, code.instr pc = some i → writesNone i = true) (H : Shut hw) {u v : CSys}
    {es : List (Option CEv)} (h : ReachesBy (CStep code decl hw) u es v) (hs : ∀ a, u.ref.word a = 0)
    (hz : ∀ r ∈ emitted CEv.emit es, ZeroOutside decl r) : ∀ r ∈ emitted CEv.emit es, ZeroInside decl r := by
  induction h with
  | refl => intro r hr; cases hr
  | cons e h1 _ ih =>
    have hz : ∀ r ∈ CEv.emit e ++ emitted CEv.emit _, ZeroOutside decl r := hz
    obtain ⟨h2, h3⟩ := step_zero hc H hs (fun r hr => hz r (List.mem_append_left _ hr)) h1
    intro r hr
    rcases List.mem_append.mp (show r ∈ CEv.emit e ++ emitted CEv.emit _ from hr) with hr | hr
    · exact h3 r hr
    · exact ih h2 (fun r hr => hz r (List.mem_append_right _ hr)) r hr

end Gabbro.Core.Lang.M0a
