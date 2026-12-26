module

public import Core.Lang.M0a.Proofs.Image.Forward.Same

/-
  One event of machine A: a step of the outside, which the program does not notice, an answer that arrives, or an
  instruction of the program. `Tells` compares what the steps show with the deeds of the lines; an outside party has
  marks of its own, which no context of the program has.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Forward

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

/-- The steps show the deeds, and no context of the program but `0` has a mark. -/
structure Tells (decl : Decl) (r : Ref.Run) (l : List (Option Deed)) : Prop where
  ex : aExchangesAll r = l.filterMap Deed.shown
  marks : aMarksOf r 0 = l.filterMap Deed.mark
  other : ∀ c, decl.outside c = false → c ≠ 0 → aMarksOf r c = []

variable {decl : Decl} {hw : Hw} {code : Code} {r r' : Ref.Run} {l l' : List (Option Deed)} {u v : CSys}

theorem Tells.nil : Tells decl [] [] := ⟨rfl, rfl, fun _ _ _ => rfl⟩

theorem Tells.of (h : Says r l) : Tells decl r l := ⟨h.ex, h.marks, fun c _ hc => h.other c hc⟩

theorem Tells.append (h : Tells decl r l) (h' : Tells decl r' l') : Tells decl (r ++ r') (l ++ l') where
  ex := by
    rw [List.filterMap_append, ← h.ex, ← h'.ex]
    exact List.filterMap_append
  marks := by
    rw [List.filterMap_append, ← h.marks, ← h'.marks]
    exact List.flatMap_append
  other c ho hc := by
    have : aMarksOf (r ++ r') c = aMarksOf r c ++ aMarksOf r' c := List.flatMap_append
    rw [this, h.other c ho hc, h'.other c ho hc]
    rfl

/-- A step without an exchange that has no mark, or that no context of the program does. -/
theorem tells_none {x : Step} (hm : decl.outside 0 = false) (h1 : aExchangesAll [x] = [])
    (h2 : decl.outside x.ctx = true ∨ x.ofHw = true ∨ aMarkList x = []) : Tells decl [x] [] := by
  have h : ∀ c, decl.outside c = false → aMarksOf [x] c = [] := fun c hc => by
    refine List.flatMap_eq_nil_iff.mpr fun y hy => ?_
    rw [List.mem_singleton.mp hy]
    rcases h2 with h2 | h2 | h2
    · refine if_neg fun h => ?_
      rw [h.1, hc] at h2
      cases h2
    · refine if_neg fun h => ?_
      rw [h.2] at h2
      cases h2
    · rw [h2]
      split <;> rfl
  exact ⟨h1, h 0 hm, fun c hc _ => h c hc⟩

/-- A step of the outside that is no crash and no answer shows nothing. -/
theorem outside_tells {s : State} {x : Step} {mo : Crowd} (hc : Calm decl hw) (hw' : World decl hw.pageWords s mo)
    (h : OutsideStep decl hw hw.confined hw.faults hw.crashes s x) (h1 : x ≠ .crash) (h2 : x ≠ .crashWarm)
    (h3 : ∀ c m, x ≠ .recv c m) :
    Tells decl [x] [] ∧ (x.apply s).received = s.received ∧
      (x.apply s).askedBy = s.askedBy ∧ ∀ c q, x ≠ .ask c q := by
  have ff : ∀ {b : Bool}, b = true → b = false → False := fun h h' => by rw [h] at h'; cases h'
  have hm := hc.main
  cases x with
  | recv c m => exact absurd rfl (h3 c m)
  | crash => exact absurd rfl h1
  | crashWarm => exact absurd rfl h2
  | access | alloc | grant | share => exact ⟨tells_none hm rfl (.inl h.1), rfl, rfl, nofun⟩
  | flushDev => exact ⟨tells_none hm rfl (.inr (.inr rfl)), rfl, rfl, nofun⟩
  | writeBack => exact ⟨tells_none hm rfl (.inr (.inr rfl)), rfl, rfl, nofun⟩
  | allocFresh => exact (ff hc.zeroes h.2.2.2.1).elim
  | devWrite => exact (ff hc.coherent h.2.1).elim
  | drainDev => exact (ff hc.coherent h.1).elim
  | drainDevTo => exact (ff hc.coherent h.1).elim
  | preempt c c' shp =>
    rcases h.2.2.2 with ⟨_, h3, _⟩ | ⟨h3, _⟩
    · exact (ff hc.signals h3).elim
    · exact (ff h3 (hc.device _)).elim
  | fault l v =>
    rcases h.1 with h | h
    · exact (ff h hc.faults).elim
    · exact (ff hc.stable h).elim
  | resetDev => exact (ff hc.reset h.1).elim
  | undRead | undRegRead => exact (ff hc.undeclared h.1).elim
  | undWrite => exact h.1.elim (fun h => (ff hc.undeclared h).elim) fun h => (ff hc.quiet h.1).elim
  | copyOut | aliasPage => exact (ff hc.resident h.1).elim
  | physObsCF | physObs => exact (ff hc.physical h.1).elim
  | hwFlip k v =>
    rcases h with h | h
    · exact (ff hc.stable h).elim
    · exact (ff hc.image h.2).elim
  | fork => exact (ff hc.restore h).elim
  | _ => exact h.elim

/-- What an event that is no instruction of the program does to the reference state. -/
def goOn : Option CEv → State → State
  | some (.env x), s => x.apply s
  | some (.spec c pc n cell w sc ds), s => (Step.spec c pc n cell w sc ds).apply s
  | _, s => s

theorem goOn_spec {c pc n cell w ds : Nat} {sc : List TChoice} {s : State} :
    goOn (some (.spec c pc n cell w sc ds)) s = (Step.spec c pc n cell w sc ds).apply s := rfl

/-- An event the program does not notice. -/
structure Unseen (decl : Decl) (hw : Hw) (u : CSys) (e : Option CEv) (v : CSys) : Prop where
  near : Calmly decl hw u v
  ctl : v.ctl 0 = u.ctl 0
  tells : Tells decl (CEv.emit e) []
  received : v.ref.received = u.ref.received
  askedBy : v.ref.askedBy = u.ref.askedBy
  asks : ∀ c q, Step.ask c q ∉ CEv.emit e
  ref : v.ref = goOn e u.ref
  idle : ∀ x b d cell w rd, e ≠ some (.act 0 x b d cell w rd)

/-- An answer that arrives. -/
structure Hears (decl : Decl) (hw : Hw) (u : CSys) (m : Msg) (e : Option CEv) (v : CSys) : Prop where
  event : e = some (.env (.recv 0 m))
  near : Calmly decl hw u v
  ctl : v.ctl 0 = u.ctl 0
  word : m.payload < 2 ^ 64
  received : v.ref.received = u.ref.received ++ [(0, m)]
  ref : v.ref = goOn e u.ref

/-- Context `me` executes `i`, whose reference step is `x`. -/
structure Did (code : Code) (hw : Hw) (u : CSys) (i : Instr) (x : Option Step) (e : Option CEv) (v : CSys)
    (me : Ctx := 0) : Prop where
  ended : u.ref.ended me = false
  instr : code.instr (u.ctl me).pc = some i
  acts : ∃ d tl rd, Exec hw u.ref me ((u.ctl me).atJoin code) d tl i x (v.ctl me) ∧
    v.ref = Step.apply (applyOpt u.ref x) (.tick me d rd) ∧ ∃ b cell w, e = some (.act me x b d cell w rd)

theorem event_cases {e : Option CEv} (hc : Calm decl hw) (hu : World decl hw.pageWords u.ref)
    (h : CStep code decl hw u e v) (hn : ¬ Crash e) :
    Unseen decl hw u e v ∨ (∃ m, Hears decl hw u m e v) ∨ ∃ i x, Did code hw u i x e v := by
  have ff : ∀ {b : Bool}, b = true → b = false → False := fun h h' => by rw [h] at h'; cases h'
  have quiet : ∀ {x : Step}, aExchangesAll [x] = [] → aMarkList x = [] → Tells decl [x] [] :=
    fun h1 h2 => tells_none hc.main h1 (.inr (.inr h2))
  have none_ : ∀ {x : Step}, (∀ c q, x ≠ .ask c q) → ∀ c q, Step.ask c q ∉ [x] :=
    fun h c q hm => h c q (List.mem_singleton.mp hm).symm
  cases h with
  | @act c i x l h1 h2 h3 h4 h5 h6 =>
    have h0 : c = 0 := by
      rw [hu.started] at h3
      exact decide_eq_true_eq.mp h3
    subst h0
    refine .inr (.inr ⟨i, x, h4, h5, _, (u.ref.clockTicks hw.isolated 0), i.readsArrival, ?_, rfl, _, _, _, rfl⟩)
    exact exec_eq h6 (by show upd u.ctl 0 l 0 = l; exact upd_self ..)
  | @env x ctl' h1 h2 =>
    have h3 : x ≠ .crash := fun h => hn (.inl (by rw [h]))
    have h4 : x ≠ .crashWarm := fun h => hn (.inr (by rw [h]))
    obtain ⟨h5, h6, h7⟩ := outside_world hu hc h1 h3 h4
    have h8 : ctl' = u.ctl := (h2.2 ⟨h3, h4⟩).trans (afterOutside_main h3 h4 fun d hd => by
      rw [hd] at h1
      exact ff hc.reset h1.1)
    subst h8
    have h9 : Calmly decl hw u ⟨x.apply u.ref, u.ctl, u.uarch, u.timeline⟩ :=
      ⟨h5, congrFun h7 0, h6, outside_firm hu hc h1 h3 h4, rfl, rfl, fun _ _ => rfl⟩
    by_cases hr : ∃ c m, x = .recv c m
    · obtain ⟨c, m, rfl⟩ := hr
      have h0 : c = 0 := by
        have := h1.1
        rw [hu.started] at this
        exact decide_eq_true_eq.mp this
      subst h0
      exact .inr (.inl ⟨m, rfl, h9, rfl, h1.2.2.1, rfl, rfl⟩)
    · obtain ⟨g1, g2, g4, g3⟩ := outside_tells hc hu h1 h3 h4 fun c m h => hr ⟨c, m, h⟩
      exact .inl ⟨h9, rfl, g1, g2, g4, none_ g3, rfl, fun _ _ _ _ _ _ h => by cases h⟩
  | spec =>
    obtain ⟨h1, h2⟩ := charge_world (t := State.charge u.ref _ _) hu rfl rfl rfl rfl rfl rfl rfl rfl
    exact .inl ⟨⟨h1, rfl, h2, .same rfl rfl rfl, rfl, rfl, fun _ _ => rfl⟩, rfl, quiet rfl rfl, rfl, rfl, none_ nofun,
      goOn_spec.symm, fun _ _ _ _ _ _ h => by cases h⟩
  | noise | clockJump =>
    exact .inl ⟨⟨hu, rfl, Kept.refl _, .refl _, rfl, rfl, fun _ _ => rfl⟩, rfl, quiet rfl rfl, rfl, rfl,
      none_ nofun, rfl,
      fun _ _ _ _ _ _ h => by cases h⟩
  | undRegRead h | physObsCF h => first | exact (ff hc.undeclared h).elim | exact (ff hc.physical h).elim
  | glitch _ h | glitchPc _ h =>
    rcases h with h | h
    · exact (ff h hc.cpuFaults).elim
    · exact (ff hc.stable h).elim
  | undSet _ h => exact (ff hc.undeclared h).elim
  | restore h => exact (ff hc.restore h).elim

variable {i : Instr} {x : Option Step} {e : Option CEv} {me : Ctx}

theorem Did.event (h : Did code hw u i x e v me) : ∃ b d cell w rd, e = some (.act me x b d cell w rd) :=
  let ⟨d, _, rd, _, _, b, cell, w, h1⟩ := h.acts
  ⟨b, d, cell, w, rd, h1⟩

/-- A line waits for no lock. -/
theorem Did.awake {a : Atom} {ρ : Nat → Reg} (h : Did code hw u (a.instr ρ) x e v me)
    (hpl : a.Plain := by exact trivial) : ¬ Waits x := fun hx => by
  obtain ⟨d, tl, rd, h1, _⟩ := h.acts
  generalize v.ctl me = l at h1
  cases a with
  | more x on => exact hpl.elim
  | _ => cases h1 <;> exact hx

theorem Did.acts' (h : Did code hw u i x e v me) (hx : ¬ Waits x) :
    Acts code hw u i (shown u.ref (u.ctl me) x i me) v me :=
  let ⟨d, tl, rd, h1, h2, _⟩ := h.acts
  ⟨d, tl, x, rd, h1, h2, rfl, hx⟩

/-- An instruction shows what its reference step shows. -/
theorem Did.tells (h : Did code hw u i x e v) (hm : decl.outside 0 = false) (h' : Tells decl x.toList l) :
    Tells decl (CEv.emit e) l := by
  obtain ⟨b, d, cell, w, rd, rfl⟩ := h.event
  have h1 : Tells decl [Step.tick 0 d rd, .touch 0 cell w] [] :=
    (tells_none (x := .tick 0 d rd) hm rfl (.inr (.inr rfl))).append
      (tells_none (x := .touch 0 cell w) hm rfl (.inr (.inr rfl)))
  have h2 := h'.append h1
  rw [List.append_nil] at h2
  exact h2

theorem Did.asks (h : Did code hw u i x e v) (h' : ∀ c q, x ≠ some (.ask c q)) (c q : Nat) :
    Step.ask c q ∉ CEv.emit e := by
  obtain ⟨b, d, cell, w, rd, rfl⟩ := h.event
  intro hm
  rcases List.mem_append.mp hm with hm | hm
  · exact h' c q (Option.mem_toList.mp hm)
  · rcases List.mem_cons.mp hm with hm | hm
    · cases hm
    · cases List.mem_singleton.mp hm

/-- Computing has no reference step. -/
theorem silent_step {s : State} {c d : Nat} {m n : Ctl} {tl : List (Ctx × Nat)} (hq : Silent i)
    (h : Exec hw s c m d tl i x n) : x = none := by
  cases h <;> first | rfl | exact hq.elim

end Gabbro.Core.Lang.M0a.OnS.Forward
