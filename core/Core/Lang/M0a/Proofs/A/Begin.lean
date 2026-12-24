module

public import Core.Lang.M0a.Proofs.Run.Program
public import Core.Lang.M0a.Proofs.A.Asks
public import Core.Trusted.Platform.Start

/-
  The starts of a program: the first one, from any contents of the registers a loader may leave, and every one after a
  crash. From each of them a run without a crash is a run of the source from its beginning.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

/-- What a loader or a crash hands over to the program: each context at its entry, with words in its registers, no
    answer, no question asked and no cell of its own. -/
structure Begins (code : Code) (decl : Decl) (hw : Hw) (u : CSys) : Prop where
  world : World decl hw.pageWords u.ref
  ended : ∀ c, u.ref.ended c = false
  bare : ∀ c b x, ¬ Mine u.ref b x c
  asked : u.ref.askedBy = []
  ctl : ∀ c, AdmissibleCtlOne code c (u.ctl c) ∨ u.ctl c = Ctl.init code c

variable {code : Code} {decl : Decl} {hw : Hw} {u v w : CSys}

theorem Begins.pc (h : Begins code decl hw u) : (u.ctl 0).pc = code.entry 0 :=
  (h.ctl 0).elim And.left fun h => by rw [h]; rfl

theorem Begins.word (h : Begins code decl hw u) (r : Reg) : (u.ctl 0).reg r < wordBound := by
  rcases h.ctl 0 with h | h
  · exact (h.2.1 r).2.2.2.2.2.2.1
  · rw [h]
    exact word_pos

theorem Begins.msg (h : Begins code decl hw u) (r : Reg) : (u.ctl 0).msg r = none := by
  rcases h.ctl 0 with h | h
  · exact (h.2.1 r).2.2.2.2.1
  · rw [h]
    rfl

/-- The registers of the text at a start: whatever words the machine registers hold. -/
def found (ρ : Nat → Reg) (u : CSys) : Regs := ⟨fun r => (u.ctl 0).reg (ρ r), fun _ => none, fun _ => none⟩

theorem Begins.new (h : Begins code decl hw u) (ρ : Nat → Reg) : (found ρ u).New :=
  ⟨⟨fun r => h.word (ρ r), fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩, fun _ => rfl⟩

theorem Begins.whole (h : Begins code decl hw u) (ρ : Nat → Reg) (W : List Nat) (M : Nat) :
    Whole decl hw ρ W M (found ρ u) u where
  left := {
    world := h.world
    ended := h.ended 0
    num := fun _ _ => rfl
    word := fun r => h.word (ρ r)
    msg := fun r _ => by rw [h.msg]; rfl
    arr := fun _ _ _ h => by cases h
    apart := fun _ _ _ _ _ h => absurd rfl h
    grip := fun _ _ h => absurd rfl h }
  right := {
    cover := fun b x hx => (h.bare 0 b x hx).elim
    room := fun bs _ hb => by
      cases bs with
      | nil => exact Nat.zero_le _
      | cons b bs => obtain ⟨x, hx⟩ := hb b List.mem_cons_self; exact (h.bare 0 b x hx).elim }

/-- A state without cells, handles and answers, where only context 0 has started. -/
theorem bare_world {s : State} (h1 : ∀ c, s.started c = decide (c = 0)) (h2 : s.durRegion = none)
    (h3 : ∀ b x, s.cells b = some x → x.state = .freed) (h4 : ∀ c, s.held c = []) (h5 : s.devCache = [])
    (h6 : s.received = []) (pw : Nat) : World decl pw s ∧ ∀ c b x, ¬ Mine s b x c :=
  ⟨⟨h1, h2, fun b _ x _ hx _ h => absurd (h3 b x hx) h, fun b x hx h => absurd (h3 b x hx) h,
    fun c cap _ h => by rw [h4] at h; (cases h), fun _ h => by rw [h5] at h; (cases h),
      fun _ h => by rw [h6] at h; (cases h)⟩,
    fun _ b x h => by have := h.2.1; rw [h3 b x h.1] at this; cases this⟩

/-- After a crash the program starts again. -/
theorem Begins.again {ctl : Ctx → Ctl} (h : u.ref.durRegion = none) (hc : RestartCtlOk code ctl) :
    Begins code decl hw ⟨Step.apply u.ref .crash, ctl, u.uarch, u.timeline⟩ := by
  obtain ⟨h1, h2⟩ := bare_world (decl := decl) (s := Step.apply u.ref .crash) (fun _ => rfl) h (fun b x hx => by
    obtain ⟨y, _, rfl⟩ := Option.map_eq_some_iff.mp hx
    rfl) (fun _ => rfl) rfl rfl hw.pageWords
  exact ⟨h1, fun _ => rfl, h2, rfl, hc⟩

theorem Begins.crash {ctl : Ctx → Ctl} (h : World decl hw.pageWords u.ref) (hc : RestartCtlOk code ctl) :
    Begins code decl hw ⟨Step.apply u.ref .crash, ctl, u.uarch, u.timeline⟩ := .again h.durable hc

/-- Every start the goal allows is one. -/
theorem Begins.free {s : State} {ctl : Ctx → Ctl} {ua : Nat → Nat} (h : AdmissibleStart s) (hd : s.durRegion = none)
    (hc : AdmissibleCtl code ctl) : Begins code decl hw ⟨s, ctl, ua, []⟩ := by
  obtain ⟨h1, _, h2, h3, _, _, _, _, _, _, _, _, _, _, _, h4, _, h5, _, _, _, h6, h7⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h8, _⟩ := h7
  obtain ⟨h9, h10⟩ := bare_world
    (decl := decl) (s := s) (fun c => by rw [h6]) hd (fun b x hx => by rw [h1] at hx; cases hx)
    (fun c => by rw [h2]) h8 h4 hw.pageWords
  exact ⟨h9, fun _ => by rw [h3], h10, h5, fun c => .inl (hc c)⟩

theorem Begins.init (code : Code) (decl : Decl) (hw : Hw) (dom : Ctx → Domain) : Begins code decl hw
    (codeInit code dom none) :=
  ⟨empty_world decl hw.pageWords dom, fun _ => rfl, fun _ _ _ h => (by cases h.1), rfl, fun _ => .inr rfl⟩

variable {p : Prog} {n : Nat} {tr : List Exchange}

/-- The registers of a start of a program. -/
abbrev Prog.found (p : Prog) (u : CSys) : Regs := M0a.found (wordReg p.text) u

/-- From any start a run without a crash stays inside the lines of the program. -/
theorem Prog.Accepted.stands (hp : p.Accepted) (hw' : Selected p.text hw)
    (hb : Begins (elaborateText p.text) (Decl.ofText p.text) hw w)
    (h : Goes (elaborateText p.text) (Decl.ofText p.text) hw n w tr u) :
    Stand (elaborateText p.text) (Decl.ofText p.text) hw (wordReg p.text) p.code.regs p.decls.memory (p.found w)
    p.code tr
      u := by
  have hnew := hb.new (wordReg p.text)
  have hf : Follows (elaborateText p.text) (Decl.ofText p.text) hw (wordReg p.text) p.code.regs p.decls.memory
      (p.found w)
      p.code (p.headLines.length + p.code.size) n tr u :=
    lines_back (hp.calm hw') (hp.calm hw').main Prog.Ok.names p.code Prog.Ok.holding (fun _ => id) (hp.spotEntry hnew)
        (fun h => .off (h.all hp.code_plain))
      (hb.whole _ _ _)
      (hb.pc.trans (hp.entry 0)) (h.walk (hp.calm hw'))
  rcases hf with h | ⟨S, _, _, t1, t2, _, h1, _⟩
  · exact h
  · rcases hp.bodyRuns p.zero_context hnew (by rw [p.codeOf_zero]; exact h1) with ⟨_, h4⟩ | ⟨_, _, _, _, _, _, h4⟩
    · cases h4
    · rcases h4 with h4 | h4 <;> cases h4

/-- Preservation from any start: between two crashes a run is a run of the source from its beginning. -/
theorem Prog.Accepted.backNew (hp : p.Accepted) (hw' : Selected p.text hw)
    (hb : Begins (elaborateText p.text) (Decl.ofText p.text) hw w)
    (h : Goes (elaborateText p.text) (Decl.ofText p.text) hw n w tr u) :
    ∃ o, p.Runs p.number tr o ∧ o ≠ .wrong ∧ (u.ref.ended 0 = true → o.over) :=
  hp.source (hb.new _) (hp.stands hw' hb h)

/-- What the machine has on record as asked are the questions of the run since the start. -/
theorem asked_step (hf : ∀ i, code.instr (u.ctl 0).pc = some i → InstrForm i) (hu : World decl hw.pageWords u.ref)
    (hc : Calm decl hw) {e : Option CEv} (h : CStep code decl hw u e v) (hn : ¬ Crash e) :
    v.ref.askedBy = u.ref.askedBy ++ (asksOf (seen code u e)).map (0, ·) := by
  have none_ : ∀ {l : List (Ctx × Nat)}, l = l ++ ([] : List (Ctx × Nat)) := fun {l} => (List.append_nil l).symm
  cases h with
  | @act c i r l h1 h2 h3 h4 h5 h6 =>
    have h0 : c = 0 := by
      rw [hu.started] at h3
      exact decide_eq_true_eq.mp h3
    subst h0
    have hform := hf i h5
    show (applyOpt u.ref r).askedBy = _ ++
      (asksOf ((code.instr (u.ctl 0).pc).elim [] (shown u.ref (u.ctl 0) r))).map (0, ·)
    rw [h5]
    cases h6 with
    | ask => rfl
    | _ => first | exact none_ | exact hform.elim
  | @env r ctl' h1 h2 =>
    have ff : ∀ {b : Bool}, b = true → b = false → False := fun h h' => by rw [h] at h'; cases h'
    show (r.apply u.ref).askedBy = u.ref.askedBy ++ []
    rw [List.append_nil]
    cases r with
    | crash => exact absurd (.inl rfl) hn
    | crashWarm => exact absurd (.inr rfl) hn
    | ask => exact h1.elim
    | restore => exact h1.elim
    | _ => rfl
  | restore h => rw [hc.restore] at h; cases h
  | _ => exact none_

end Gabbro.Core.Lang.M0a
