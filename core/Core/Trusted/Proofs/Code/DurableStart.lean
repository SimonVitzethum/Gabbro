module

public import Core.Trusted.RunGuarantees
public import Core.Trusted.Platform.Start
public import Core.Trusted.Axiomatic.Consistent
public import Core.Trusted.Runs.CodeTransient
public import Core.Trusted.Axiomatic.Thread
public import Core.Trusted.Proofs.Decl.PrintDeclText
public import Core.Trusted.Proofs.Ref.Satisfiable.BaseCore

/-
  A start finds what an earlier one left: the first creation of exactly the declared durable region keeps the
  contents of a free start, and so does its recreation by the same key after a crash. From every contents that satisfy
  the recovery invariant, creation, crash, recreation and crash keep it, on A and on B, together with the rule that
  every creation of the region keeps it (`CrashScoped`). Below also: a durable text without row 8, and a transient
  run past the end of a thread or a domain switch.
-/

@[expose] public section

namespace Gabbro.Core.Ref

open Gabbro.Core.Axiomatic

/-- Two numbers with the same digits to a base `B` are equal. -/
theorem eq_of_digits {B : Nat} (hB : 1 < B) : ∀ (m v w : Nat), v ≤ m → w ≤ m →
    (∀ i, (v / B ^ i) % B = (w / B ^ i) % B) → v = w := by
  intro m
  induction m with
  | zero => intro v w hv hw _; exact (Nat.le_zero.mp hv).trans (Nat.le_zero.mp hw).symm
  | succ m ih =>
    intro v w hv hw h
    have hle : ∀ x, x ≤ m + 1 → x / B ≤ m := by
      intro x hx
      rcases Nat.eq_zero_or_pos x with rfl | h0
      · rw [Nat.zero_div]
        exact Nat.zero_le _
      · exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.div_lt_self h0 hB) hx)
    have h0 := h 0
    rw [Nat.pow_zero, Nat.div_one, Nat.div_one] at h0
    have hd : v / B = w / B := ih _ _ (hle v hv) (hle w hw) fun i => by
      have hi := h (i + 1)
      rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hi
      exact hi
    calc v = B * (v / B) + v % B := (Nat.div_add_mod v B).symm
      _ = B * (w / B) + w % B := by rw [hd, h0]
      _ = w := Nat.div_add_mod w B

/-- A word torn from one value is that value. -/
theorem eq_of_tornOf {P : Nat → Prop} {a v : Nat} (hP : ∀ x, P x → x = a) (h : TornOf P v) : v = a := by
  refine eq_of_digits (Nat.succ_lt_succ (Nat.succ_pos 254)) (max v a) v a
    (Nat.le_max_left _ _) (Nat.le_max_right _ _) fun i => ?_
  obtain ⟨x, hx, he⟩ := h i
  rw [he, hP x hx]

section A
variable (dom : Ctx → Domain) (b n : Nat) (img : Loc → Nat) (c : Ctx) (label : Label) (kind : Kind)
  (purpose dur : Nat) (ly : Nat → Option (Nat × Nat)) (ex : Bool) (shp : Nat)

/-- The creation of the durable region `[b, b + n)`. -/
def durCreate : Step := .alloc c b n label kind purpose dur ly ex shp

/-- Two starts that create the region, each ended by a crash. -/
def durRun : Run :=
  [durCreate b n c label kind purpose dur ly ex shp, .crash, durCreate b n c label kind purpose dur ly ex shp, .crash]

/-- Without an earlier cell the creation of exactly the declared region keeps what it finds. -/
theorem keeps_first {s : State} (hd : s.durRegion = some (b, n)) (hc : s.cells b = none) :
    s.keeps c b n label kind ex = true := by
  unfold State.keeps
  rw [hd, hc]
  show (decide (b = b) && decide (n = n)) = true
  rw [decide_eq_true rfl, decide_eq_true rfl]
  rfl

/-- After an earlier cell of the same key the creation keeps what it finds. -/
theorem keeps_again {s : State} {cell : Cell} (hd : s.durRegion = some (b, n)) (hc : s.cells b = some cell)
    (hl : cell.label = label) (ho : cell.owner = s.dom c) (hk : cell.kind = kind) (hx : cell.exec = ex) :
    s.keeps c b n label kind ex = true := by
  unfold State.keeps Cell.keepsFor
  rw [hd, hc]
  show (decide (b = b) && decide (n = n) && (decide (Flows cell.label label) && decide (cell.owner = s.dom c) &&
    decide (cell.kind = kind) && decide (kind = .data → cell.exec = ex))) = true
  rw [decide_eq_true rfl, decide_eq_true rfl,
    decide_eq_true (show Flows cell.label label by rw [hl]; exact Nat.and_self _),
    decide_eq_true ho, decide_eq_true hk, decide_eq_true (fun _ => hx)]
  rfl

/-- A keeping creation changes no word, no durable word and no pending write-back. -/
theorem durCreate_keeps {s : State} (h : s.keeps c b n label kind ex = true) :
    ((durCreate b n c label kind purpose dur ly ex shp).apply s).word = s.word ∧
      ((durCreate b n c label kind purpose dur ly ex shp).apply s).durable = s.durable ∧
      ((durCreate b n c label kind purpose dur ly ex shp).apply s).dirty = s.dirty := by
  refine ⟨?_, ?_, ?_⟩
  · funext l
    exact if_neg fun hk => Bool.noConfusion (h.symm.trans hk.1)
  · funext l
    exact if_neg fun hk => Bool.noConfusion (h.symm.trans hk.1)
  · refine List.filter_eq_self.mpr fun p _ => ?_
    rw [h]
    rfl

/-- The states of `durRun`: before its second creation and before its second crash. -/
theorem durRun_keeps₁ : (State.at dom (some (b, n)) img).keeps c b n label kind ex = true :=
  keeps_first b n c label kind ex rfl rfl

theorem durRun_keeps₂ : (Step.apply ((durCreate b n c label kind purpose dur ly ex shp).apply
    (State.at dom (some (b, n)) img)) .crash).keeps c b n label kind ex = true := by
  refine keeps_again b n c label kind ex
    (cell := ⟨n, dom c, 0, label, kind, purpose, .freed, ly, ex⟩) rfl ?_ rfl rfl rfl rfl
  show (Option.map (fun cell : Cell => { cell with state := .freed }) (if b = b then _ else _)) = _
  rw [if_pos rfl]
  rfl

/-- The durable contents of the start are those before both crashes, with nothing waiting to be written back. -/
theorem durRun_durable :
    let s := State.at dom (some (b, n)) img
    let a := durCreate b n c label kind purpose dur ly ex shp
    ((a.apply s).durable = s.durable ∧ (a.apply s).dirty = [] ∧ (a.apply s).word = s.word) ∧
      (a.apply (Step.apply (a.apply s) .crash)).durable = s.durable ∧
      (a.apply (Step.apply (a.apply s) .crash)).dirty = [] ∧
      (a.apply (Step.apply (a.apply s) .crash)).word = s.durable := by
  intro s a
  have h1 := durCreate_keeps b n c label kind purpose dur ly ex shp
    (durRun_keeps₁ dom b n img c label kind ex)
  have h2 := durCreate_keeps b n c label kind purpose dur ly ex shp
    (durRun_keeps₂ dom b n img c label kind purpose dur ly ex shp)
  exact ⟨⟨h1.2.1, h1.2.2, h1.1⟩, h2.2.1.trans h1.2.1, h2.2.2, h2.1.trans h1.2.1⟩

/-- `CrashScoped` can be kept with a real durable region, created, lost at a crash and created again. -/
theorem crashScoped_durable_erfuellbar (outside : Ctx → Bool) :
    CrashScoped (some (b, n)) outside (State.at dom (some (b, n)) img)
      (durRun b n c label kind purpose dur ly ex shp) := by
  have hal : ∀ {s : State}, s.keeps c b n label kind ex = true →
      ∀ c' base size lb k p d ly' ex' shp' b' n', durCreate b n c label kind purpose dur ly ex shp =
        .alloc c' base size lb k p d ly' ex' shp' → some (b, n) = some (b', n') → base < b' + n' → b' < base + size →
          base = b' ∧ size = n' ∧ s.keeps c' base size lb k ex' = true := by
    intro s hs c' base size lb k p d ly' ex' shp' b' n' he hd _ _
    cases he
    cases hd
    exact ⟨rfl, rfl, hs⟩
  unfold CrashScoped durRun
  exact allSteps_step ⟨fun _ _ h => (by cases h), hal (durRun_keeps₁ dom b n img c label kind ex)⟩
    (allSteps_step ⟨fun _ _ h => (by cases h), fun _ _ _ _ _ _ _ _ _ _ _ _ h => (by cases h)⟩
    (allSteps_step ⟨fun _ _ h => (by cases h), hal (durRun_keeps₂ dom b n img c label kind purpose dur ly ex shp)⟩
    (allSteps_step ⟨fun _ _ h => (by cases h), fun _ _ _ _ _ _ _ _ _ _ _ _ h => (by cases h)⟩ (allSteps_done _))))

/-- A recovery invariant the found contents satisfy holds of what both crashes fall back to, with or without word
atomicity. -/
theorem durRun_crashConsistent (d : Decl) (atomic : Bool)
    (h : d.recover (State.at dom (some (b, n)) img).durable = true) :
    CrashConsistent d (State.at dom (some (b, n)) img) (durRun b n c label kind purpose dur ly ex shp) atomic := by
  have hat : ∀ {s : State}, s.durable = (State.at dom (some (b, n)) img).durable → s.dirty = [] →
      crashConsistentAt d atomic s .crash := by
    intro s hs hd
    cases atomic with
    | true =>
      intro im him
      have : im = (State.at dom (some (b, n)) img).durable := by
        funext l
        rcases him l with hl | hl
        · rw [hl, hs]
        · rw [hd] at hl
          cases hl
      rw [this]
      exact h
    | false =>
      intro im him
      have : im = (State.at dom (some (b, n)) img).durable := by
        funext l
        refine eq_of_tornOf (fun x hx => ?_) (him l)
        rcases hx with hx | hx
        · rw [hx, hs]
        · rw [hd] at hx
          cases hx
      rw [this]
      exact h
  obtain ⟨h1, h2, h3, -⟩ := durRun_durable dom b n img c label kind purpose dur ly ex shp
  have hno : ∀ s, crashConsistentAt d atomic s (durCreate b n c label kind purpose dur ly ex shp) := by
    intro s
    cases atomic <;> exact True.intro
  unfold CrashConsistent durRun
  exact allSteps_step (hno _) (allSteps_step (hat h1.1 h1.2.1) (allSteps_step (hno _)
    (allSteps_step (hat h2 h3) (allSteps_done _))))

/-- No step of `durRun` updates a word. -/
theorem durRun_noUpdate (u l : Nat) :
    ¬ UpdatesStep (State.at dom (some (b, n)) img) (durRun b n c label kind purpose dur ly ex shp) u l := by
  rintro ⟨r, hr, hu⟩
  rcases u with _ | _ | _ | _ | u
  · cases hr
    rcases hu with hu | hu
    · exact hu
    · exact Bool.noConfusion ((durRun_keeps₁ dom b n img c label kind ex).symm.trans hu.1)
  · cases hr
    rcases hu with hu | hu <;> exact hu
  · cases hr
    rcases hu with hu | hu
    · exact hu
    · exact Bool.noConfusion ((durRun_keeps₂ dom b n img c label kind purpose dur ly ex shp).symm.trans hu.1)
  · cases hr
    rcases hu with hu | hu <;> exact hu
  · cases hr

/-- The same over every order of the run's unordered steps. -/
theorem durRun_crashImages (d : Decl) (h : d.recover (State.at dom (some (b, n)) img).durable = true) :
    CrashImages d (State.at dom (some (b, n)) img) (durRun b n c label kind purpose dur ly ex shp) true := by
  intro k _ im him
  have : im = (State.at dom (some (b, n)) img).durable := by
    funext l
    rcases him l with ⟨u, r, _, hu, _⟩ | ⟨hl, _⟩ | ⟨p, ⟨r, hr, hp⟩, _⟩
    · exact absurd hu (durRun_noUpdate dom b n img c label kind purpose dur ly ex shp u l)
    · exact hl
    · rcases p with _ | _ | _ | _ | p <;> cases hr <;> exact absurd hp id
  rw [this]
  exact h

end A

/-- A flag and the data word it announces: from durable contents with flag `1` and data `5`, the recovery invariant
"the flag is not `1` or the data is `5`" survives creation, crash and recreation, and the recovery code reads both
words after each creation as the earlier start left them. -/
theorem flagData_survives (dom : Ctx → Domain) (b : Nat) (img : Loc → Nat) (hf : img b = 1) (hv : img (b + 1) = 5)
    (c : Ctx) (label purpose dur : Nat) (ly : Nat → Option (Nat × Nat)) (shp : Nat) (d : Decl)
    (hd : d.recover = fun w => decide (w b ≠ 1) || decide (w (b + 1) = 5)) :
    let s := State.at dom (some (b, 2)) img
    let a := durCreate b 2 c label .data purpose dur ly false shp
    (∀ atomic, CrashConsistent d s (durRun b 2 c label .data purpose dur ly false shp) atomic) ∧
      CrashImages d s (durRun b 2 c label .data purpose dur ly false shp) true ∧
      ((a.apply s).word b = 1 ∧ (a.apply s).word (b + 1) = 5) ∧
      (a.apply (Step.apply (a.apply s) .crash)).word b = 1 ∧
      (a.apply (Step.apply (a.apply s) .crash)).word (b + 1) = 5 := by
  intro s a
  have hin : ∀ l, b ≤ l → l < b + 2 → s.durable l = img l ∧ s.word l = img l := by
    intro l h1 h2
    have hi : (State.empty dom (some (b, 2))).inDurable l = true := by
      show decide (b ≤ l ∧ l < b + 2) = true
      rw [decide_eq_true_eq]
      exact ⟨h1, h2⟩
    exact ⟨if_pos hi, if_pos hi⟩
  have h0 := hin b (Nat.le_refl _) (by omega)
  have h1 := hin (b + 1) (by omega) (by omega)
  have hr : d.recover s.durable = true := by
    rw [hd]
    show (decide (s.durable b ≠ 1) || decide (s.durable (b + 1) = 5)) = true
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    exact Or.inr (h1.1.trans hv)
  obtain ⟨⟨-, -, w1⟩, -, -, w2⟩ := durRun_durable dom b 2 img c label .data purpose dur ly false shp
  refine ⟨fun at' => durRun_crashConsistent dom b 2 img c label .data purpose dur ly false shp d at' hr,
    durRun_crashImages dom b 2 img c label .data purpose dur ly false shp d hr, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact (congrFun w1 b).trans (h0.2.trans hf)
  · exact (congrFun w1 (b + 1)).trans (h1.2.trans hv)
  · exact (congrFun w2 b).trans (h0.1.trans hf)
  · exact (congrFun w2 (b + 1)).trans (h1.1.trans hv)

/-- A thread's end and a domain switch are passed transiently on A, with the registers the run has. -/
theorem pass_end_erfuellbar (code : Code) (hw : Hw) (s : State) (c : Ctx) (tl : List (Ctx × Nat)) (l : Ctl) (w : Nat)
    (i : Instr) (hi : code.instr l.pc = some i) (h : i = .stop ∨ ∃ d, i = .switchDomain d) :
    Transient code hw s c tl [] [] 1 l w (hw.touch w i (touchOf s l l.next i)) (hw.dur i w (ctlView s l i) + 0) [.pass] ∧
      l.next.reg = l.reg := by
  refine ⟨Transient.pass hi ?_ Transient.stop, rfl⟩
  rcases h with rfl | h
  · exact Or.inl rfl
  · exact Or.inr h

/-- A text with a durable region that does not select row 8, and one that does: the goal's rule about them neither is
empty nor holds of every text. -/
theorem durableText_erfuellbar :
    (∃ p, durableOfText p = some (2 ^ 29, 2) ∧ 8 ∉ rowsOfText p) ∧
      ∃ p, durableOfText p = some (2 ^ 29, 2) ∧ 8 ∈ rowsOfText p := by
  have hp : ∀ d ∈ ([.durable (2 ^ 29) 2, .row 3] : List DeclLine), DeclPrintable d := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> exact True.intro
  have hq : ∀ d ∈ ([.durable (2 ^ 29) 2, .row 8] : List DeclLine), DeclPrintable d := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> exact True.intro
  refine ⟨⟨printDeclText [.durable (2 ^ 29) 2, .row 3], ?_, ?_⟩, ⟨printDeclText [.durable (2 ^ 29) 2, .row 8], ?_, ?_⟩⟩
  · unfold durableOfText
    rw [declLines_printDeclText hp]
    rfl
  · unfold rowsOfText
    rw [declLines_printDeclText hp]
    show 8 ∉ ([3, 29, 30] : List Nat)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  · unfold durableOfText
    rw [declLines_printDeclText hq]
    rfl
  · unfold rowsOfText
    rw [declLines_printDeclText hq]
    exact List.mem_cons_self

end Gabbro.Core.Ref

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref (Ctx Code Hw Instr)

section B
variable (dom : Ctx → Nat) (b n : Nat) (img : Nat → Nat) (c : Ctx) (owner label : Nat) (kind : CellKind)
  (purpose dur : Nat) (ly : Nat → Option (Nat × Nat)) (shp : Nat)

/-- The same two starts on B, from the start image `img`. -/
def durEx : Execution := Execution.ofList
  [.alloc c b n 0 owner label kind purpose dur ly shp, .crash, .alloc c b n 1 owner label kind purpose dur ly shp,
    .crash] dom (some (b, n)) img

/-- Both creations keep what they find. -/
theorem durEx_keeps₁ : (durEx dom b n img c owner label kind purpose dur ly shp).KeepsAt 0 :=
  ⟨c, b, n, 0, owner, label, kind, purpose, dur, ly, shp, rfl, Or.inl rfl,
    fun _ _ _ _ _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩

theorem durEx_keeps₂ : (durEx dom b n img c owner label kind purpose dur ly shp).KeepsAt 2 := by
  refine ⟨c, b, n, 1, owner, label, kind, purpose, dur, ly, shp, rfl, Or.inl rfl, ?_⟩
  intro a c' s' g' o' l' k' p' d' y' q' ha he _
  rcases a with _ | _ | a
  · rcases he with he | ⟨_, he⟩ <;> cases he
    exact ⟨Nat.and_self _, rfl, rfl⟩
  · rcases he with he | ⟨_, he⟩ <;> cases he
  · omega

/-- No event of the two starts updates a word. -/
theorem durEx_noUpdate (u l : Nat) : ¬ (durEx dom b n img c owner label kind purpose dur ly shp).Updates u l := by
  have k1 := durEx_keeps₁ dom b n img c owner label kind purpose dur ly shp
  have k2 := durEx_keeps₂ dom b n img c owner label kind purpose dur ly shp
  intro h
  rcases u with _ | _ | _ | _ | u
  all_goals
    rcases h with (⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, h, _⟩) |
      (⟨_, _, _, _, _, _, _, _, _, _, _, h, _, _, hk⟩ | ⟨_, _, h, _⟩) |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩ | ⟨_, h⟩
  all_goals first
    | exact hk k1
    | exact hk k2
    | cases h

/-- B's `CrashScoped` can be kept with a real durable region, created, lost at a crash and created again. -/
theorem crashScopedB_durable_erfuellbar (outside : Ctx → Bool) :
    CrashScoped (durEx dom b n img c owner label kind purpose dur ly shp) outside (some (b, n)) := by
  constructor
  · intro i e c' h he hu
    rcases i with _ | _ | _ | _ | i <;> cases he <;>
      rcases hu with hu | ⟨_, _, _, hu⟩ | ⟨_, _, hu⟩ <;> first | cases hu | exact absurd hu id
  · intro a base size gen o lb k p b' n' hc hd _ _
    cases hd
    rcases a with _ | _ | _ | _ | a
    · rcases hc with ⟨_, _, _, _, hc⟩ | ⟨_, _, _, _, _, hc⟩ <;> cases hc
      exact ⟨rfl, rfl, durEx_keeps₁ dom b n img c owner label kind purpose dur ly shp⟩
    · rcases hc with ⟨_, _, _, _, hc⟩ | ⟨_, _, _, _, _, hc⟩ <;> cases hc
    · rcases hc with ⟨_, _, _, _, hc⟩ | ⟨_, _, _, _, _, hc⟩ <;> cases hc
      exact ⟨rfl, rfl, durEx_keeps₂ dom b n img c owner label kind purpose dur ly shp⟩
    · rcases hc with ⟨_, _, _, _, hc⟩ | ⟨_, _, _, _, _, hc⟩ <;> cases hc
    · rcases hc with ⟨_, _, _, _, hc⟩ | ⟨_, _, _, _, _, hc⟩ <;> cases hc

/-- A recovery invariant the found contents satisfy holds of what both crashes fall back to on B. -/
theorem durEx_crashConsistent (recover : (Nat → Nat) → Bool) (atomic : Bool)
    (h : recover (durEx dom b n img c owner label kind purpose dur ly shp).seedVal = true) :
    CrashConsistent (durEx dom b n img c owner label kind purpose dur ly shp) recover atomic := by
  intro k _ im him
  have : im = (durEx dom b n img c owner label kind purpose dur ly shp).seedVal := by
    funext l
    cases atomic with
    | true =>
      rcases him l with ⟨u, hu, _⟩ | ⟨hl, _⟩
      · exact absurd hu (durEx_noUpdate dom b n img c owner label kind purpose dur ly shp u l)
      · exact hl
    | false =>
      rcases him l with ⟨u, hu, _⟩ | ⟨hl, _⟩
      · exact absurd hu (durEx_noUpdate dom b n img c owner label kind purpose dur ly shp u l)
      · exact Ref.eq_of_tornOf (fun _ hx => hx) hl
  rw [this]
  exact h

end B

/-- The flag and data word on B, from the start image flag `1`, data `5`. -/
theorem flagDataB_survives (dom : Ctx → Nat) (b : Nat) (img : Nat → Nat) (hv : img (b + 1) = 5) (c : Ctx)
    (owner label purpose dur : Nat) (kind : CellKind) (ly : Nat → Option (Nat × Nat)) (shp : Nat) (atomic : Bool) :
    CrashConsistent (durEx dom b 2 img c owner label kind purpose dur ly shp)
      (fun w => decide (w b ≠ 1) || decide (w (b + 1) = 5)) atomic := by
  refine durEx_crashConsistent dom b 2 img c owner label kind purpose dur ly shp _ atomic ?_
  have h5 : (durEx dom b 2 img c owner label kind purpose dur ly shp).seedVal (b + 1) = 5 :=
    Eq.trans (if_pos ⟨by omega, by omega⟩ : (if b ≤ b + 1 ∧ b + 1 < b + 2 then img (b + 1) else 0) = img (b + 1)) hv
  rw [h5, decide_eq_true rfl]
  exact Bool.or_true _

/-- A thread's end and a domain switch are passed transiently on B, with the registers the run has. -/
theorem passB_end_erfuellbar (x : Execution) (code : Code) (hw : Hw) (c : Ctx) (i : Nat) (t : TCtl) (w : Nat)
    (ins : Instr) (hi : code.instr t.pc = some ins) (h : ins = .stop ∨ ∃ d, ins = .switchDomain d) :
    TransientB x code hw c i [] [] 1 t w (hw.touch w ins (t.touchOf x i t.next ins)) (hw.dur ins w (t.view x i ins) + 0)
      [.pass] ∧ t.next.reg = t.reg := by
  refine ⟨TransientB.pass hi ?_ TransientB.done, rfl⟩
  rcases h with rfl | h
  · exact Or.inl rfl
  · exact Or.inr h

end Gabbro.Core.Axiomatic
