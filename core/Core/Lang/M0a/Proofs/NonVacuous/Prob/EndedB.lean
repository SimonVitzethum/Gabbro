module

public import Core.Lang.M0a.Proofs.NonVacuous.Prob.Ended
public import Core.Lang.M0a.Proofs.NonVacuous.Prob.FollowB
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Algebra.Order.Field.Basic

/-
  The accepted program that says of itself that it ends and in how many steps, on machine B: it takes its first step and
  gets answers nobody asked for from then on.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core.Axiomatic (Ev Fated played playing history AdversaryB ReachedBF probBF expBF lastExec
  beforeHwB StepsWithoutEndB)

/-- One instruction that nobody but the program sees, and answers behind it. -/
def oneStep : Nat → Ev
  | 0 => .tick 0 1 false
  | 1 => .touch 0 0 0
  | _ + 2 => .recv 0 ⟨9, 0, 0⟩

theorem oneStep_plain : ∀ i, (oneStep i).plain = true
  | 0 | 1 | _ + 2 => rfl

theorem oneStep_recv {i : Nat} {c : Ctx} {m : Axiomatic.Message} (h : oneStep i = .recv c m) : m = ⟨9, 0, 0⟩ := by
  match i, h with
  | _ + 2, h => cases h; rfl

/-- The first instruction of a program whose tree begins with a number. -/
theorem Prog.Lone.first {p : Prog} (hp : p.Lone) {r v : Nat} {k : KCode} (h : p.code = .set r (.lit v) k) :
    ∃ d, (elaborateText p.text).instr ((elaborateText p.text).entry 0) = some (.const d v) := by
  refine ⟨wordReg (coreText p.headLines p.whole) r, ?_⟩
  rw [hp.entry 0, show p.text = coreText p.headLines p.whole from rfl, instr_core headLines_ne, hp.whole_one, h,
    ite_eq_right (Nat.lt_irrefl _), Nat.sub_self]
  rfl

/-- The step and the answers behind it are ones of a program that begins with a number. -/
theorem oneStep_thread {code : Code} {dom : Ctx → Nat} {dur : Option (Nat × Nat)} {h : Hw} (hh : PlainHw h)
    (hd : dom 0 = 0) {d v : Nat} (h0 : code.instr (code.entry 0) = some (.const d v)) (n : Nat) :
    Axiomatic.Thread (played dom dur oneStep n) code h 0 (Axiomatic.TCtl.init code 0)
      (Axiomatic.onward oneStep 0 n) :=
  Axiomatic.follow_quiet (k := 0) oneStep_plain hh hd rfl h0 (fun _ => .const d v) rfl rfl
    (Axiomatic.follow_answers fun i hi => match i, hi with
      | _ + 2, _ => ⟨_, rfl⟩)

/-- Such a step is a run of the program. -/
theorem Prog.Lone.stepped_run {p : Prog} (hp : p.Lone) {hw : Hw} (hs : Selected p.text hw) (hh : PlainHw hw) {d v : Nat}
    (h0 : (elaborateText p.text).instr ((elaborateText p.text).entry 0) = some (.const d v)) (n : Nat) :
    Axiomatic.ExecutionOf (stage.code p.text) hw (stage.decl p.text).outside (stage.decl p.text).device
      (stage.decl p.text).clearance (stage.initDom p.text)
      (Axiomatic.played (stage.initDom p.text) none oneStep n) := by
  have hd : stage.initDom p.text 0 = 0 := hp.home (by rw [hp.contexts_eq]; exact .head _)
  rw [← hp.model_code stage fun _ => ⟨rfl, rfl⟩] at h0
  have h1 := oneStep_thread (dur := none) hh hd h0 n
  rw [Axiomatic.onward_all] at h1
  exact Axiomatic.played_execution (t0 := Axiomatic.TCtl.init (stage.code p.text)) oneStep_plain (hp.toOk.calm hs).main
    h1

/-- It is an execution of the program. -/
theorem Prog.Lone.stepped {p : Prog} (hp : p.Lone) {hw : Hw} (hs : Selected p.text hw) (hh : PlainHw hw) {d v : Nat}
    (h0 : (elaborateText p.text).instr ((elaborateText p.text).entry 0) = some (.const d v)) (n : Nat) :
    InEnvelopeB (stage.decl p.text) (stage.execsB p.text hw)
      (Axiomatic.played (stage.initDom p.text) none oneStep n) := by
  have no : ∀ {P : Prop} {i : Nat} {e : Ev},
      (Axiomatic.played (stage.initDom p.text) none oneStep n).event i = some e → e.plain = false → P :=
    fun h h' => Axiomatic.played_no oneStep_plain h h'
  have answers : ∀ {i c m}, (Axiomatic.played (stage.initDom p.text) none oneStep n).event i = some (.recv c m) →
      m = ⟨9, 0, 0⟩ := fun h => oneStep_recv (Axiomatic.played_some h).2
  have label : labelOfText p.text 9 = 0 := hp.headed.label 9
  have random : (stage.decl p.text).random 9 = [] := hp.headed.random 9
  refine ⟨⟨hp.stepped_run hs hh h0 n, hp.headed.durable.symm, fun i c m h => ?_, fun _ i c m h' h => ?_,
    fun _ _ _ _ _ h => no h rfl, fun _ _ _ h => no h rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ h => no h rfl,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => no h rfl, fun _ _ _ _ _ _ h => no h rfl, fun _ _ _ _ _ h => no h rfl⟩, ?_⟩
  · rw [answers h]
    exact ⟨label.symm, Nat.two_pow_pos 64⟩
  · rw [answers h'] at h
    exact absurd random h
  · intro k pt hf
    exact ⟨[], Nat.zero_le _, fun _ _ _ h => no h rfl⟩

/-- An execution with an instruction of a context has some. -/
theorem act_counts {x : Axiomatic.Execution} {c : Ctx} {i d : Nat} {rd : Bool} (hi : i < x.size)
    (h : x.event i = some (.tick c d rd)) : 0 < x.actsOf c :=
  List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr hi,
    (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr ⟨d, rd, h⟩⟩)

/-- The adversary of `Prog.ender` on B. -/
theorem ender_plays : ∃ h, ∃ A : AdversaryB, stage.rowsHold Prog.ender.text h ∧ h.cpuFaults = false ∧
    A.ValidF h.freshRandom (InEnvelopeB (stage.decl Prog.ender.text) (stage.execsB Prog.ender.text h))
      (stage.decl Prog.ender.text) (stage.initDom Prog.ender.text) ∧
    A.ValidF h.freshRandom (stage.execsB Prog.ender.text h) (stage.decl Prog.ender.text)
      (stage.initDom Prog.ender.text) ∧
    A.OncePerAskF h.freshRandom (stage.decl Prog.ender.text) (stage.initDom Prog.ender.text) ∧
    (∃ hs, ReachedBF h.freshRandom (stage.decl Prog.ender.text) (stage.initDom Prog.ender.text) A hs ∧
      0 < (lastExec (stage.initDom Prog.ender.text) (beforeHwB hs)).actsOf 0 ∧
      expBF h.freshRandom (stage.decl Prog.ender.text) (stage.initDom Prog.ender.text) A
        (fun h => ((lastExec (stage.initDom Prog.ender.text) (beforeHwB h)).actsOf 0 : ℚ)) 1 =
          ((lastExec (stage.initDom Prog.ender.text) (beforeHwB hs)).actsOf 0 : ℚ)) ∧
    ∀ k, ∃ hs, ∀ P : List Axiomatic.Execution → Prop,
      probBF h.freshRandom (stage.decl Prog.ender.text) (stage.initDom Prog.ender.text) A P k = 1 ∧ P hs ∨
      probBF h.freshRandom (stage.decl Prog.ender.text) (stage.initDom Prog.ender.text) A P k = 0 ∧ ¬ P hs := by
  have hp := Prog.ender_ok
  obtain ⟨d, h0⟩ := hp.first (r := 0) (v := 1) (k := _) rfl
  generalize Prog.ender = p at hp h0 ⊢
  obtain ⟨h', hc⟩ := Hw.CryptoOk_erfuellbar
  obtain ⟨h, hr, hf, hh⟩ : ∃ h, stage.rowsHold p.text h ∧ h.cpuFaults = false ∧ PlainHw h :=
    ⟨_, rowsHold_good hc stage p.text (accepted_kept hp.accepts), rfl, rfl, rfl, rfl, rfl⟩
  have hd : ∀ q, (stage.decl p.text).random q = [] := hp.headed.random
  have fated : Fated h.freshRandom (stage.decl p.text) oneStep := fun _ _ _ _ => .inr (.inl (hd _))
  have hE := hp.stepped (hw := h) ⟨hr.1, hr.2.1, hr.2.2.2.2.2.2⟩ hh h0
  refine ⟨h, playing (stage.initDom p.text) none oneStep, hr, hf,
    Axiomatic.playing_valid oneStep_plain fated hE, Axiomatic.playing_valid oneStep_plain fated fun n => (hE n).1,
    Axiomatic.playing_once fun _ _ _ _ => hd _,
    ⟨history (stage.initDom p.text) none oneStep 1, ?_, ?_, Axiomatic.playing_exp fated _ 1⟩,
    fun k => ⟨history (stage.initDom p.text) none oneStep k, fun P => ?_⟩⟩
  · obtain ⟨hs, h1, h2⟩ := expects_reached (undrawnB hd h.freshRandom (stage.initDom p.text))
      (A := playing (stage.initDom p.text) none oneStep)
      (fill := Axiomatic.fillBF h.freshRandom (stage.initDom p.text)) (fun h => (h.length : ℚ)) 1 .nil
    have h3 := (Axiomatic.playing_exp (dom := stage.initDom p.text) (dur := none) fated
      (fun h => (h.length : ℚ)) 1).symm.trans h2
    have h4 := Axiomatic.playing_reached fated h1
    rw [Axiomatic.history_length] at h3
    rw [← Nat.cast_inj.mp h3] at h4
    exact h4 ▸ h1
  · rw [Axiomatic.playing_before oneStep_plain, Axiomatic.history_last Nat.one_pos]
    exact act_counts (i := 0) Nat.one_pos rfl
  · by_cases hP : P (history (stage.initDom p.text) none oneStep k)
    · exact .inl ⟨Axiomatic.playing_true fated hP, hP⟩
    · exact .inr ⟨Axiomatic.playing_false fated hP, hP⟩

/-- More executions let a program go on where fewer do. -/
theorem StepsWithoutEndB.fewer {E E' : Axiomatic.Execution → Prop} {o : Ctx → Bool} {dom0 : Ctx → Nat} {c : Ctx}
    {n : Nat} {h : List Axiomatic.Execution} (hE : ∀ x, E x → E' x) (H : StepsWithoutEndB E' o dom0 c n h) :
    StepsWithoutEndB E o dom0 c n h := by
  refine ⟨H.1, H.2.1.imp id (Or.imp id fun h1 h2 => h1 ?_), H.2.2⟩
  obtain ⟨y, h3, h4⟩ := h2
  exact ⟨y, hE y h3, h4⟩

/-- **On B an accepted program that says it ends does.** -/
theorem open_endsB : ∃ p h c, ∃ A : AdversaryB, stage.accepts p ∧ stage.rowsHold p h ∧
    (stage.decl p).terminates c = true ∧
    A.ValidF h.freshRandom (stage.execsB p h) (stage.decl p) (stage.initDom p) ∧
    A.OncePerAskF h.freshRandom (stage.decl p) (stage.initDom p) ∧
    ∃ hs, ReachedBF h.freshRandom (stage.decl p) (stage.initDom p) A hs ∧
      0 < (lastExec (stage.initDom p) (beforeHwB hs)).actsOf c ∧
    (∀ ε : ℚ, 0 < ε → ∃ n, ∀ k, probBF h.freshRandom (stage.decl p) (stage.initDom p) A
      (fun hh => StepsWithoutEndB (stage.execsB p h) (stage.decl p).outside (stage.initDom p) c n
        (beforeHwB hh)) k ≤ ε) := by
  obtain ⟨h, A, hr, hf, h1, h2, h3, ⟨hs, h4, h5, -⟩, h6⟩ := ender_plays
  have ha := Prog.ender_ok.accepts
  have he : (stage.decl Prog.ender.text).terminates 0 = true := Prog.says_end rfl
  have G := ((goal_probGuarantees stage (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) _ h ha hr hf 0).2.2 A h1 fun _ => h3).2.1 0
      he
  refine ⟨_, h, 0, A, ha, hr, he, h2, h3, hs, h4, h5, fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := G (1 / 2) one_half_pos
  refine ⟨n, fun k => ?_⟩
  obtain ⟨hk, h6⟩ := h6 k
  rcases h6 fun hh => StepsWithoutEndB (stage.execsB Prog.ender.text h) (stage.decl Prog.ender.text).outside
      (stage.initDom Prog.ender.text) 0 n (beforeHwB hh) with ⟨-, h7⟩ | ⟨h7, -⟩
  · have h8 := hn k
    rcases h6 fun hh => StepsWithoutEndB (InEnvelopeB (stage.decl Prog.ender.text) (stage.execsB Prog.ender.text h))
        (stage.decl Prog.ender.text).outside (stage.initDom Prog.ender.text) 0 n (beforeHwB hh) with ⟨h9, -⟩ | ⟨-, h9⟩
    · rw [h9] at h8
      exact absurd h8 (not_le.mpr one_half_lt_one)
    · exact absurd (StepsWithoutEndB.fewer (fun _ h => h.1) h7) h9
  · rw [h7]
    exact le_of_lt hε

/-- **On B an accepted program that says how many steps it takes takes some, and no more than it says.** -/
theorem open_stepsB : ∃ p h c b, ∃ A : AdversaryB, stage.accepts p ∧ stage.rowsHold p h ∧
    (stage.decl p).expected c = some b ∧
    A.ValidF h.freshRandom (stage.execsB p h) (stage.decl p) (stage.initDom p) ∧
    A.OncePerAskF h.freshRandom (stage.decl p) (stage.initDom p) ∧
    ∃ hs, ReachedBF h.freshRandom (stage.decl p) (stage.initDom p) A hs ∧
      0 < (lastExec (stage.initDom p) (beforeHwB hs)).actsOf c ∧
    ∃ k, 0 < expBF h.freshRandom (stage.decl p) (stage.initDom p) A (fun h => ((lastExec (stage.initDom p)
      (beforeHwB h)).actsOf c : ℚ)) k ∧
      expBF h.freshRandom (stage.decl p) (stage.initDom p) A (fun h => ((lastExec (stage.initDom p)
        (beforeHwB h)).actsOf c : ℚ)) k ≤ b := by
  obtain ⟨h, A, hr, hf, h1, h2, h3, ⟨hs, h4, h5, h6⟩, -⟩ := ender_plays
  have ha := Prog.ender_ok.accepts
  obtain ⟨b, he⟩ : ∃ b, (stage.decl Prog.ender.text).expected 0 = some b := Prog.says_steps rfl
  have G := ((goal_probGuarantees stage (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) _ h ha hr hf 0).2.2 A h1 fun _ => h3).2.2.1
      0 b he
  refine ⟨_, h, 0, b, A, ha, hr, he, h2, h3, hs, h4, h5, 1, ?_, G 1⟩
  rw [h6]
  exact Nat.cast_pos.mpr h5

end Gabbro.Core.Lang.M0a
