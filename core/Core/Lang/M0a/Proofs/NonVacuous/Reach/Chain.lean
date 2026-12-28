module

public import Core.Lang.M0a.Proofs.NonVacuous.Reach.Choices
public import Core.Lang.M0a.Proofs.NonVacuous.Reach.Both
public import Core.Lang.M0a.Proofs.NonVacuous.Reach.Served
public import Core.Trusted.Proofs.Ideal.Later.Pays
public import Core.Trusted.Proofs.Memory.Litmus.SettlesB

/-
  A fair chain of executions of B of an accepted text (`open_fairB`): every context that can act is served in
  turn, and where none can act a timing cell the outside shares changes. The text neither reads nor writes a word, and
  an outside party goes on with a flush, so every update reaches every context.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.Axiomatic
open Gabbro.Core

/-- The hardware whose timing cells the outside shares. -/
def sharedHw (h : Hw) : Hw := { h with outsideTouches := fun _ => true }

/-- No row of an accepted text speaks of who else touches a timing cell. -/
theorem accepted_shared {p : String} (ha : accepts p = true) :
    ∃ h, stage.rowsHold p (sharedHw h) ∧ CalmHw (sharedHw h) := by
  obtain ⟨h₀, hc₀⟩ := Hw.CryptoOk_erfuellbar
  have hk := accepted_kept ha
  have hr := rowsHold_good hc₀ stage p hk
  refine ⟨goodHw { h₀ with pool := none } _ _ _, ⟨fun i hi => ?_, hr.2⟩, ⟨rfl, rfl, rfl, rfl, Nat.one_pos, rfl, rfl,
      rfl, rfl⟩⟩
  have hold := hr.1 i hi
  rcases accepted_row ha hi with h1 | h1 | rfl | rfl
  · simp only [rowsNamed, List.mem_cons, List.not_mem_nil, _root_.or_false] at h1
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hold
  · unfold catalogue at hold ⊢
    rw [h1] at hold ⊢
    exact hold
  · exact hold
  · exact hold

/-- Context `c` does the event, as `EnabledB` counts it. -/
def Doing (e : Axiomatic.Ev) (c : Ctx) : Prop := e.ctx = c ∧ (e.acts = true ∨ ∃ cell w, e = .touch c cell w)

/-- An event that neither reads nor changes a word, and ends no run. -/
def _root_.Gabbro.Core.Axiomatic.Ev.mute : Axiomatic.Ev → Bool
  | .send .. | .ask .. | .recv .. | .tick .. | .touch .. | .noise .. | .flushDev .. | .endCtx .. | .clause .. => true
  | _ => false

/-- An instruction whose event, if it has one, is mute. -/
def _root_.Gabbro.Core.Ref.Instr.mute : Instr → Bool
  | .const .. | .arith .. | .jump _ | .branch .. | .ask _ | .take .. | .msgPresent .. | .msgPayload .. | .assert _
  | .stop | .send .. => true
  | _ => false

theorem emits_mute {x : Execution} {hw : Hw} {dur : Instr → Nat} {c : Ctx} {i : Nat} {t t' : TCtl} {ins : Instr}
    {e : Axiomatic.Ev} (h : Axiomatic.Emits x hw dur c i t ins e t') (hm : ins.mute = true) : e.mute = true := by
  cases h <;> first | rfl | cases hm

/-- What a context acts whose code is mute is mute. -/
theorem thread_mute {x : Execution} {code : Code} {hw : Hw} {c : Ctx} {t : TCtl} {evs : List (Nat × Axiomatic.Ev)}
    (hc : ∀ pc ins, code.instr pc = some ins → ins.mute = true) (h : Thread x code hw c t evs) :
    ∀ p ∈ evs, p.2.acts = true → p.2.mute = true := by
  have hend : ∀ {dm n : Nat} {t : TCtl} {evs : List (Nat × Axiomatic.Ev)}, Ended x hw c dm n t evs →
      ∀ p ∈ evs, p.2.acts = true → p.2.mute = true := fun h p hp _ => by
    rcases h.1 p hp with ⟨m, hm⟩ | hm | hm <;> (rw [hm]; rfl)
  have two : ∀ {evs rest : List (Nat × Axiomatic.Ev)} {i k : Nat} {a : Nat} {e' : Axiomatic.Ev}, e'.acts = false →
      (∀ p ∈ evs, p.2.acts = true → p.2.mute = true) → (∀ p ∈ rest, p.2.acts = true → p.2.mute = true) →
      ∀ p ∈ (i, .endCtx c a) :: (evs ++ (k, e') :: rest), p.2.acts = true → p.2.mute = true := fun h2 h3 h4 =>
    List.forall_mem_cons.mpr ⟨fun _ => rfl, List.forall_mem_append.mpr ⟨h3, List.forall_mem_cons.mpr
      ⟨fun h => absurd (h2.symm.trans h) Bool.false_ne_true, h4⟩⟩⟩
  induction h with
  | done t => intro p hp; cases hp
  | silent dm w h1 h2 h3 h4 h5 _ h6 ih => exact ih
  | emit dm w h1 h2 h3 h4 h5 h6 ih => exact List.forall_mem_cons.mpr ⟨fun _ => emits_mute h3 (hc _ _ h2), ih⟩
  | stop dm h1 h2 h3 h4 => exact List.forall_mem_cons.mpr ⟨fun _ => rfl, hend h4⟩
  | stopCrash dm h1 h2 h3 h4 h5 h6 ih => exact two rfl (hend h4) ih
  | stopResetDev dm h1 h2 h3 h4 h5 ih => exact two rfl (hend h4) ih
  | stopCrashWarm dm h1 h2 h3 h4 h5 h6 ih => exact two rfl (hend h4) ih
  | _ => exact List.forall_mem_cons.mpr ⟨fun h => (by first | rfl | cases h), by assumption⟩

/-- In an execution of mute events nothing changes a word. -/
theorem no_updates {x : Execution} (h : ∀ i e, x.event i = some e → e.mute = true) {u l : Nat} : ¬ x.Updates u l := by
  rintro ((⟨_, _, _, _, h1, -⟩ | ⟨_, _, _, _, h1, -⟩ | ⟨_, _, _, _, h1, -⟩ | ⟨_, _, h1, -⟩) |
    (⟨_, _, _, _, _, _, _, _, _, _, _, h1, -⟩ | ⟨_, _, h1, -⟩) | ⟨_, _, _, _, _, _, _, _, _, _, _, _, h1, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, h1, -⟩ | ⟨_, h1⟩) <;> cases h _ _ h1

/-- Where nothing reads or changes a word, the updates reach every context. -/
theorem settles_of_mute {xs : Nat → Execution} (hw : ∀ n, (xs n).WellFormed)
    (h : ∀ n i e, (xs n).event i = some e → e.mute = true) : Settles xs :=
  Litmus.settles_of_newest (fun n i => ⟨fun h1 => (by cases h n i _ h1), fun h1 => (by cases h n i _ h1)⟩)
    (fun n => (hw n).hbForward) (fun n i _ _ _ _ h1 => by cases h n i _ h1)
    (fun n i e l p s h1 h2 => by
      have h3 := h n i e h1
      cases e <;> first | cases h3; done | cases h2)
    (fun n _ _ h1 => absurd h1 (no_updates (h n))) fun n _ _ h1 => absurd h1 (no_updates (h n))

/-- **Where the executions of B go on by noise, and a context that can act can act without a word, a fair chain of
    them starts at every one without events**, and it adds only what the contexts do, and noise. -/
theorem fair_chain {E : Execution → Prop} {x : Execution} (h0 : E x) (hw : ∀ x, E x → x.WellFormed)
    (hx : ∀ i, x.event i = none)
    (noise : ∀ x, E x → ∃ y, E y ∧ x.Extends y ∧ y.size = x.size + 1 ∧ y.event x.size = some (.noise 0 0))
    (muted : ∀ x y e c, E x → E y → x.Extends y → y.size = x.size + 1 → y.event x.size = some e → Doing e c →
      ∃ y e, E y ∧ x.Extends y ∧ y.size = x.size + 1 ∧ y.event x.size = some e ∧ Doing e c ∧ e.mute = true) :
    ∃ xs, xs 0 = x ∧ ChainB E xs ∧ FairChainB E xs ∧ (∀ n i e, (xs n).event i = some e → e.mute = true) ∧
      ∀ n, ∃ e, chainEvent xs n = some e ∧ (e = .noise 0 0 ∨ ∃ c, Doing e c) := by
  obtain ⟨st, lb, h1, h2, h3, h4⟩ := Served.fair_exists (S := {x // E x}) (num := fun c : Ctx => c)
    (step := fun x e y => x.1.Extends y.1 ∧ y.1.size = x.1.size + 1 ∧ y.1.event x.1.size = some e ∧ e.mute = true)
    (serves := Doing) (quiet := fun e => e = .noise 0 0) (fun _ _ h => h) (fun x => by
      obtain ⟨y, g1, g2, g3, g4⟩ := noise x.1 x.2
      exact ⟨_, ⟨y, g1⟩, ⟨g2, g3, g4, rfl⟩, rfl⟩) ⟨x, h0⟩
  have hm : ∀ n i e, (st n).1.event i = some e → e.mute = true := by
    intro n
    induction n with
    | zero => exact fun i e h => by rw [h1, hx i] at h; cases h
    | succ n ih =>
      intro i e h
      have h5 := ((hw _ (st (n + 1)).2).domain i).mp (by rw [h]; rfl)
      rw [(h2 n).2.1] at h5
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h5) with h6 | rfl
      · exact ih i e (((h2 n).1.2.2.1 i h6).symm.trans h)
      · cases (h2 n).2.2.1.symm.trans h
        exact (h2 n).2.2.2
  refine ⟨fun n => (st n).1, congrArg _ h1, fun n => ⟨(st n).2, (h2 n).1, (h2 n).2.1⟩, ⟨fun _ _ _ _ _ _ h => (by
    cases h), settles_of_mute (fun n => hw _ (st n).2) hm, fun c _ hc n => ?_⟩, hm, fun n => ⟨lb n, (h2 n).2.2.1, h3 n⟩⟩
  obtain ⟨m, h5, h6, h7⟩ := h4 c (fun n => by
    obtain ⟨m, g1, y, e, g2, g3, g4, g5, g6⟩ := hc n
    obtain ⟨y, e, k1, k2, k3, k4, k5, k6⟩ := muted _ y e c (st m).2 g2 g3 g4 g5 g6
    exact ⟨m, g1, e, ⟨y, k1⟩, ⟨k2, k3, k4, k6⟩, k5⟩) n
  exact ⟨m, lb m, h5, (h2 m).2.2.1, h6, h7⟩

/-- Every instruction of the text that asks and sends is mute. -/
theorem asker_mute {pc : Nat} {i : Instr} (h : (elaborateText Prog.asker.text).instr pc = some i) : i.mute = true := by
  have all : ∀ ρ t j a, (Prog.asker.whole.instrs ρ t j a).all (fun x => x.1.mute) = true := fun _ _ _ _ => rfl
  rw [show Prog.asker.text = coreText Prog.asker.headLines Prog.asker.whole from rfl,
    instr_core (show Prog.asker.headLines ≠ [] from headerWith_ne)] at h
  split at h
  · cases h
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    exact List.all_eq_true.mp (all _ _ _ _) x (List.mem_of_getElem? hx)

theorem execsB_formed (M : CodeModel) {p : String} {h : Hw} {x : Execution} (hx : M.execsB p h x) : x.WellFormed :=
  hx.1.2.2.1

/-- Where the code of the program is mute, a context that can act can act without a word. -/
theorem muted_of (M : CodeModel) {p : String} {h : Hw} (hm : ∀ pc ins, (M.code p).instr pc = some ins → ins.mute = true)
    {x y : Execution} {e : Axiomatic.Ev} {c : Ctx} (hx : M.execsB p h x) (hy : M.execsB p h y) (h1 : x.Extends y)
    (h2 : y.size = x.size + 1) (h3 : y.event x.size = some e) (h4 : Doing e c) :
    ∃ y e, M.execsB p h y ∧ x.Extends y ∧ y.size = x.size + 1 ∧ y.event x.size = some e ∧ Doing e c ∧
      e.mute = true := by
  cases ho : (M.decl p).outside c with
  | true =>
    obtain ⟨y, g1, g2, g3, g4⟩ := CodeModel.execsB_flushed hx ho
    exact ⟨y, _, g1, g2, g3, g4, ⟨rfl, .inl rfl⟩, rfl⟩
  | false =>
    refine ⟨y, e, hy, h1, h2, h3, h4, ?_⟩
    rcases h4.2 with h5 | ⟨_, _, rfl⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h6, _⟩ := hy.1
      obtain ⟨evs, h7, h8, -⟩ := h6 c
      refine thread_mute hm (h8 ho).1 _ (h7.1 _ _ h3 (.inl ⟨h4.1, ?_⟩)) h5
      cases e <;> first | rfl | cases h5
    · rfl

/-- What such a chain adds is no fault and no crash. -/
theorem chain_clean {e : Axiomatic.Ev} (h : e = .noise 0 0 ∨ ∃ c, Doing e c) :
    (∀ l v, some e ≠ some (.fault l v)) ∧ (∀ c pc r v h, some e ≠ some (.glitch c pc r v h)) ∧
      (∀ c pc r v h npc, some e ≠ some (.glitchPc c pc r v h npc)) ∧ some e ≠ some .crash ∧
      some e ≠ some .crashWarm := by
  refine ⟨fun _ _ h1 => ?_, fun _ _ _ _ _ h1 => ?_, fun _ _ _ _ _ _ h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩ <;>
  · cases h1
    rcases h with h | ⟨_, -, h | ⟨_, _, h⟩⟩ <;> cases h

/-- A model whose code is mute has a fair chain from every execution without events. -/
theorem chain_of (M : CodeModel) {p : String} {h : Hw} {x : Execution} (h0 : M.execsB p h x)
    (hx : ∀ i, x.event i = none) (hm : ∀ pc ins, (M.code p).instr pc = some ins → ins.mute = true)
    (ho : h.outsideTouches 0 = true) : ∃ xs, xs 0 = x ∧ ChainB (M.execsB p h) xs ∧ FairChainB (M.execsB p h) xs ∧
      (∀ n i e, (xs n).event i = some e → e.mute = true) ∧ ∀ n, ∃ e, chainEvent xs n = some e ∧ (e = .noise 0 0 ∨ ∃ c, Doing e c) :=
  fair_chain h0 (fun _ => execsB_formed M) hx (fun _ hx => CodeModel.execsB_noisy hx ho 0)
    fun _ _ _ _ hx hy => muted_of M hm hx hy

/-- An accepted text on hardware it runs on has the empty execution. -/
theorem execsB_empty {p : String} {h : Hw} (ha : accepts p = true) (hr : stage.rowsHold p h)
    (hd : h.dmaCoherent = true) : ∃ x, stage.execsB p h x ∧ ∀ i, x.event i = none :=
  ⟨_, asked_execB (es := []) ha hr hd (.refl _) fun _ ho => absurd ho List.not_mem_nil, fun _ => rfl⟩

/-- A program in order whose code is mute has a fair chain from the empty execution. -/
theorem chain_starts {q : Prog} (hp : q.Ok)
    (hm : ∀ pc ins, (elaborateText q.text).instr pc = some ins → ins.mute = true) :
    ∃ h xs, stage.rowsHold q.text (sharedHw h) ∧ CalmHw (sharedHw h) ∧ (∀ i, (xs 0).event i = none) ∧
      ChainB (stage.execsB q.text (sharedHw h)) xs ∧ FairChainB (stage.execsB q.text (sharedHw h)) xs ∧
      ∀ n, ∃ e, chainEvent xs n = some e ∧ (e = .noise 0 0 ∨ ∃ c, Doing e c) := by
  obtain ⟨h, hr, H⟩ := accepted_shared hp.accepts
  obtain ⟨x, h0, hx⟩ := execsB_empty hp.accepts hr H.dma
  obtain ⟨xs, h1, h2, h3, -, h4⟩ := chain_of stage h0 hx (by
    rw [show stage.code q.text = elaborateText q.text from Prog.Ok.model_code stage (fun _ => ⟨rfl, rfl⟩) hp]
    exact hm) rfl
  exact ⟨h, xs, hr, H, fun i => by rw [h1]; exact hx i, h2, h3, h4⟩

/-- A program in order whose code is mute has a fair chain (`open_fairB`). -/
theorem fairB_of {q : Prog} (hp : q.Ok) (hm : ∀ pc ins, (elaborateText q.text).instr pc = some ins → ins.mute = true) :
    ∃ p h xs n c, stage.accepts p ∧ stage.rowsHold p h ∧ h.faults = false ∧ h.cpuFaults = false ∧
    h.crashes = false ∧ h.fair = true ∧ 0 < h.fairBound ∧ 19 ∈ stage.rowsOf p ∧ ChainB (stage.execsB p h) xs ∧
    FairChainB (stage.execsB p h) xs ∧ (∃ N, ∀ m, N ≤ m → (∀ l v, chainEvent xs m ≠ some (.fault l v)) ∧
      (∀ c pc r v h, chainEvent xs m ≠ some (.glitch c pc r v h)) ∧
      (∀ c pc r v h npc, chainEvent xs m ≠ some (.glitchPc c pc r v h npc)) ∧
      chainEvent xs m ≠ some .crash ∧ chainEvent xs m ≠ some .crashWarm) ∧
    (stage.decl p).outside c = false ∧ deviceCtx p c = false ∧ (xs n).StartedThisStart c ∧ (xs n).NotEnded c := by
  obtain ⟨h, xs, hr, H, h5, h2, h3, h4⟩ := chain_starts hp hm
  have ha : ∀ t, accepts t = true → stage.accepts t := fun _ h => h
  refine ⟨_, sharedHw h, xs, 0, 0, ha _ hp.accepts, hr, H.faults, H.cpuFaults, H.crashes, H.fair, H.bound,
    goal_always stage (fun _ => rfl) _ (ha _ hp.accepts) 19 (.tail _ (.tail _ (.head _))), h2, h3, ⟨0, fun m _ => ?_⟩,
    hp.home_inside, ?_, .inl rfl, fun i shp h => ?_⟩
  · obtain ⟨e, h7, h8⟩ := h4 m
    rw [h7]
    exact chain_clean h8
  · unfold deviceCtx
    rw [hp.headed.devices]
    rfl
  · rcases h with h | ⟨_, _, _, h⟩ <;> cases (h5 i).symm.trans h

/-- **A fair chain of executions of B of an accepted text.** -/
theorem open_fairB : ∃ p h xs n c, stage.accepts p ∧ stage.rowsHold p h ∧ h.faults = false ∧ h.cpuFaults = false ∧
    h.crashes = false ∧ h.fair = true ∧ 0 < h.fairBound ∧ 19 ∈ stage.rowsOf p ∧ ChainB (stage.execsB p h) xs ∧
    FairChainB (stage.execsB p h) xs ∧ (∃ N, ∀ m, N ≤ m → (∀ l v, chainEvent xs m ≠ some (.fault l v)) ∧
      (∀ c pc r v h, chainEvent xs m ≠ some (.glitch c pc r v h)) ∧
      (∀ c pc r v h npc, chainEvent xs m ≠ some (.glitchPc c pc r v h npc)) ∧
      chainEvent xs m ≠ some .crash ∧ chainEvent xs m ≠ some .crashWarm) ∧
    (stage.decl p).outside c = false ∧ deviceCtx p c = false ∧ (xs n).StartedThisStart c ∧ (xs n).NotEnded c :=
  fairB_of Prog.asker_ok.toOk fun _ _ => asker_mute

end Gabbro.Core.Lang.M0a
