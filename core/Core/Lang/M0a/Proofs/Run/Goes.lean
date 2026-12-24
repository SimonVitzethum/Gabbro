module

public import Core.Trusted.Proofs.Ref.Independent.Marks
public import Core.Lang.M0a.Exchanges
public import Core.Lang.M0a.Proofs.Run.Served
public import Core.Lang.M0a.Proofs.A.Outer

/-
  A step of a run is one of the program, which executes the instruction at its address, or one of the outside or the
  hardware, which changes nothing the program relies on.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- From `u` to `v` nothing changed that context `me` relies on, but number registers in `D`. -/
structure Near (decl : Decl) (hw : Hw) (D : Reg → Prop) (u v : CSys) (me : Ctx := 0)
    (mo : Crowd := .alone) : Prop where
  world : World decl hw.pageWords v.ref mo
  ended : v.ref.ended me = u.ref.ended me
  kept : Kept u.ref v.ref me
  firm : Firm u.ref v.ref me
  cap : (v.ctl me).cap = (u.ctl me).cap
  msg : (v.ctl me).msg = (u.ctl me).msg
  reg : ∀ q, ¬ D q → (v.ctl me).reg q = (u.ctl me).reg q

variable {code : Code} {decl : Decl} {hw : Hw} {me : Ctx} {mo : Crowd}

theorem Near.refl {u : CSys} (h : World decl hw.pageWords u.ref mo) (D : Reg → Prop) : Near decl hw D u u me mo :=
  ⟨h, rfl, Kept.refl _, .refl _, rfl, rfl, fun _ _ => rfl⟩

theorem Near.trans {D E F : Reg → Prop} {u v w : CSys} (h : Near decl hw D u v me mo) (h' : Near decl hw E v w me mo)
    (hd : ∀ q, D q → F q) (he : ∀ q, E q → F q) : Near decl hw F u w me mo :=
  ⟨h'.world, h'.ended.trans h.ended, h.kept.trans h'.kept, h.firm.trans h'.firm, h'.cap.trans h.cap,
    h'.msg.trans h.msg, fun q hq => (h'.reg q fun h => hq (he q h)).trans (h.reg q fun h => hq (hd q h))⟩

theorem Near.weaken {D F : Reg → Prop} {u v : CSys} (h : Near decl hw D u v me mo)
    (hd : ∀ q, D q → F q) : Near decl hw F u v me mo :=
  ⟨h.world, h.ended, h.kept, h.firm, h.cap, h.msg, fun q hq => h.reg q fun h => hq (hd q h)⟩

/-- The context only starts to wait for a lock, and stays where it is. -/
def Waits : Option Step → Prop
  | some (.lockWait ..) => True
  | _ => False

/-- Context `me` executes instruction `i` between `u` and `v`, with the exchanges `tr`. -/
def Acts (code : Code) (hw : Hw) (u : CSys) (i : Instr) (tr : List Exchange) (v : CSys)
    (me : Ctx := 0) : Prop :=
  ∃ d tl r rd, Exec hw u.ref me ((u.ctl me).atJoin code) d tl i r (v.ctl me) ∧
    v.ref = Step.apply (applyOpt u.ref r) (.tick me d rd) ∧ tr = shown u.ref (u.ctl me) r i me ∧ ¬ Waits r

/-- What charges time changes nothing else. -/
theorem charge_world {pw : Nat} {s t : State} (h : World decl pw s mo) (h1 : t.cells = s.cells) (h2 : t.word = s.word)
    (h3 : t.held = s.held) (h4 : t.started = s.started) (h5 : t.durRegion = s.durRegion) (h6 : t.creator = s.creator)
    (h7 : t.devCache = s.devCache) (h8 : t.received = s.received) {me : Owner} (h9 : t.locks = s.locks := by rfl) :
    World decl pw t mo ∧ Kept s t me :=
  ⟨h.same h4 h5 h1 h6 (by rw [h3]; exact h.held) (by rw [h7]; exact h.cache) (by rw [h8]; exact h.words) h2 h9,
    Kept.same h1 h6 h2 h9⟩

theorem upd_self {α : Type} (f : Ctx → α) (c : Ctx) (x : α) : upd f c x c = x := if_pos rfl

theorem exec_eq {s : State} {c : Ctx} {k l m : Ctl} {d : Nat} {tl : List (Ctx × ℕ)} {i : Instr} {r : Option Step}
    (h : Exec hw s c k d tl i r l) (e : m = l) : Exec hw s c k d tl i r m := by
  rw [e]
  exact h

theorem afterOutside_main {r : Step} {ctl : Ctx → Ctl} (h1 : r ≠ .crash) (h2 : r ≠ .crashWarm)
    (h3 : ∀ d, r ≠ .resetDev d) : afterOutside code r ctl = ctl := by
  cases r with
  | crash => exact absurd rfl h1
  | crashWarm => exact absurd rfl h2
  | resetDev d => exact absurd rfl (h3 d)
  | _ => rfl

theorem reachesBy_append {Sys Ev : Type} {step : Sys → Option Ev → Sys → Prop} {u v w : Sys}
    {es es' : List (Option Ev)} (h : ReachesBy step u es v) (h' : ReachesBy step v es' w) :
    ReachesBy step u (es ++ es') w := by
  induction h with
  | refl => exact h'
  | cons e h _ ih => exact .cons e h (ih h')

/-- To start to wait for a lock changes nothing any context relies on. -/
theorem wait_near {u v : CSys} {c d : Nat} {l : Lock} {rd : Bool} (hu : World decl hw.pageWords u.ref mo)
    (h : v.ref = Step.apply (Step.apply u.ref (.lockWait c l)) (.tick c d rd)) (h1 : (v.ctl me).cap = (u.ctl me).cap)
    (h2 : (v.ctl me).msg = (u.ctl me).msg) (h3 : (v.ctl me).reg = (u.ctl me).reg) :
    Near decl hw (fun _ => False) u v me mo := by
  refine ⟨?_, by rw [h]; rfl, by rw [h]; exact Kept.same rfl rfl rfl, by rw [h]; exact .same rfl rfl rfl, h1, h2,
    fun q _ => congrFun h3 q⟩
  rw [h]
  exact hu.same rfl rfl rfl rfl hu.held hu.cache hu.words

/-- A step is an instruction of one context, or it leaves every context of the program alone and, but for one that
    starts to wait for a lock, in the state it was in. -/
theorem step_split {u v : CSys} {e : Option CEv} (hc : Calm decl hw) (h : CStep code decl hw u e v) (hn : ¬ Crash e) :
    ((∀ me mo, decl.outside me = false → World decl hw.pageWords u.ref mo →
        Near decl hw (fun _ => False) u v me mo) ∧ (∀ c, v.ctl c = u.ctl c ∨ (v.ctl c).pc = (u.ctl c).pc ∧
          u.ref.started c = true ∧ ∃ r a d cell x rd, e = some (.act c r a d cell x rd)) ∧ seen code u e = [] ∧
        v.ref.started = u.ref.started ∧ v.ref.askedBy = u.ref.askedBy ∧
          (∀ see, knownAfter see (CEv.emit e) = see) ∧
            (World decl hw.pageWords u.ref .many → ∀ l b x, LockPlace u.ref l b x →
              LockPlace v.ref l b x ∧ v.ref.word b = u.ref.word b)) ∨
      ∃ me i r a d cell x rd, e = some (.act me r a d cell x rd) ∧ decl.outside me = false ∧ u.ref.started me = true ∧
        u.ref.ended me = false ∧ code.instr (u.ctl me).pc = some i ∧
        Acts code hw u i (shown u.ref (u.ctl me) r i me) v me ∧ (∀ c, c ≠ me → v.ctl c = u.ctl c) ∧
          (∃ d' tl, Exec hw u.ref me ((u.ctl me).atJoin code) d' tl i r (v.ctl me)) ∧
            v.ref = Step.apply (applyOpt u.ref r) (.tick me d rd) := by
  have ff : ∀ {b : Bool}, b = true → b = false → False := fun h h' => by rw [h] at h'; cases h'
  cases h with
  | @act c i r l h1 h2 h3 h4 h5 h6 =>
    by_cases hwt : Waits r
    · cases r with
      | none => exact hwt.elim
      | some r =>
        cases r with
        | lockWait c' k =>
          cases h6
          have hctl : ∀ me, (upd u.ctl c ((u.ctl c).atJoin code) me).cap = (u.ctl me).cap ∧
              (upd u.ctl c ((u.ctl c).atJoin code) me).msg = (u.ctl me).msg ∧
              (upd u.ctl c ((u.ctl c).atJoin code) me).reg = (u.ctl me).reg ∧
              (upd u.ctl c ((u.ctl c).atJoin code) me).pc = (u.ctl me).pc := fun me => by
            rw [upd]
            split
            · rename_i he
              rw [he]
              exact ⟨rfl, rfl, rfl, rfl⟩
            · exact ⟨rfl, rfl, rfl, rfl⟩
          refine .inl ⟨fun me mo _ hu => wait_near (rd := false) hu rfl (hctl me).1 (hctl me).2.1 (hctl me).2.2.1,
            fun e => ?_, ?_, rfl,
            rfl, fun _ => rfl, fun _ _ _ _ hp => ⟨(place_same rfl rfl).mpr hp, rfl⟩⟩
          · by_cases he : e = c
            · rw [he]
              exact .inr ⟨(hctl c).2.2.2, h3, _, _, _, _, _, _, rfl⟩
            · exact .inl (if_neg he)
          · rw [seen]
            split
            · rename_i h0
              rw [← h0, h5]
              rfl
            · rfl
        | _ => exact hwt.elim
    have h7 := exec_eq h6 (show upd u.ctl c l c = l from upd_self ..)
    exact .inr ⟨c, i, r, _, _, _, _, _, rfl, h2, h3, h4, h5, ⟨_, u.ref.clockTicks hw.isolated c, r, i.readsArrival,
      h7, rfl, rfl, hwt⟩, fun d hd => if_neg hd, ⟨_, _, h7⟩, rfl⟩
  | @env r ctl' h1 h2 =>
    have h3 : r ≠ .crash := fun h => hn (.inl (by rw [h]))
    have h4 : r ≠ .crashWarm := fun h => hn (.inr (by rw [h]))
    have h8 : ctl' = u.ctl := (h2.2 ⟨h3, h4⟩).trans (afterOutside_main h3 h4 fun d hd => by
      rw [hd] at h1
      exact ff hc.reset h1.1)
    subst h8
    refine .inl ⟨fun me mo hme hu => ?_, fun _ => .inl rfl, rfl, outside_started hc h1 h3 h4, and_assoc.mp
      ⟨?_, fun hu l b x hp => ?_⟩⟩
    obtain ⟨h5, h6, h7⟩ := outside_world hu hc h1 h3 h4 (ctx_out hme)
    · exact ⟨h5, congrFun h7 me, h6, outside_firm hu hc h1 h3 h4 hme, rfl, rfl, fun _ _ => rfl⟩
    · cases r with
      | crash => exact absurd rfl h3
      | crashWarm => exact absurd rfl h4
      | ask | mark | spawn | restore => exact h1.elim
      | _ => exact ⟨rfl, fun _ => rfl⟩
    · obtain ⟨g1, g3, g2⟩ := (outside_world hu hc h1 h3 h4 (hu.place_in hp)).2.1 b x hp.owned
      exact ⟨⟨g1.1, g1.2.1, g2.trans hp.2.2⟩, g3 0 (by rw [(hu.small l b x hp).1]; exact Nat.one_pos)⟩
  | spec =>
    refine .inl ⟨fun me mo _ hu => ?_, fun _ => .inl rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ _ _ hp =>
      ⟨(place_same rfl rfl).mpr hp, rfl⟩⟩
    obtain ⟨h1, h2⟩ := charge_world (t := State.charge u.ref _ _) hu rfl rfl rfl rfl rfl rfl rfl rfl
    exact ⟨h1, rfl, h2, .same rfl rfl rfl, rfl, rfl, fun _ _ => rfl⟩
  | noise | clockJump =>
    exact .inl ⟨fun me mo _ hu => ⟨hu, rfl, Kept.refl _, .refl _, rfl, rfl, fun _ _ => rfl⟩, fun _ => .inl rfl, rfl,
      rfl, rfl,
      fun _ => rfl, fun _ _ _ _ hp => ⟨hp, rfl⟩⟩
  | undRegRead | physObsCF => exact .inl ⟨fun me mo _ hu => Near.refl hu _, fun _ => .inl rfl, rfl, rfl, rfl, fun _ =>
    rfl, fun _ _ _ _ hp => ⟨hp, rfl⟩⟩
  | glitch _ h | glitchPc _ h =>
    rcases h with h | h
    · exact (ff h hc.cpuFaults).elim
    · exact (ff hc.stable h).elim
  | undSet _ h => exact (ff hc.undeclared h).elim
  | restore h => exact (ff hc.restore h).elim

/-- A step of the run as context `me` sees it: nothing it relies on changes, or the instruction it is at. -/
theorem step_cases {u v : CSys} {e : Option CEv} (hc : Calm decl hw) (hu : World decl hw.pageWords u.ref)
    (h : CStep code decl hw u e v) (hn : ¬ Crash e) :
    (Near decl hw (fun _ => False) u v ∧ (v.ctl 0).pc = (u.ctl 0).pc ∧ seen code u e = []) ∨
      ∃ i, u.ref.ended 0 = false ∧ code.instr (u.ctl 0).pc = some i ∧ Acts code hw u i (seen code u e) v := by
  rcases step_split hc h hn with ⟨h1, h2, h3, _⟩ | ⟨me, i, r, a, d, cell, x, rd, rfl, _, h3, h4, h5, h6, _⟩
  · exact .inl ⟨h1 0 .alone hc.main hu, (h2 0).elim (congrArg Ctl.pc) And.left, h3⟩
  · rw [hu.started] at h3
    cases decide_eq_true_eq.mp h3
    refine .inr ⟨i, h4, h5, ?_⟩
    rw [seen, if_pos rfl, h5]
    exact h6

/-- A run as context `me` sees it: its own instructions with their exchanges, and between them steps of the outside, of
    the hardware and of the other contexts, none of which changes what it relies on. -/
inductive Walk (code : Code) (decl : Decl) (hw : Hw) (me : Ctx) (mo : Crowd) :
    Nat → CSys → List Exchange → CSys → Prop where
  | refl (u : CSys) : Walk code decl hw me mo 0 u [] u
  | rest {n : Nat} {u v w : CSys} {tr : List Exchange} :
      (World decl hw.pageWords u.ref mo → Near decl hw (fun _ => False) u v me mo ∧ (v.ctl me).pc = (u.ctl me).pc) →
      Walk code decl hw me mo n v tr w → Walk code decl hw me mo (n + 1) u tr w
  | act {n : Nat} {u v w : CSys} {i : Instr} {ev tr : List Exchange} : u.ref.ended me = false →
      code.instr (u.ctl me).pc = some i → Acts code hw u i ev v me → Walk code decl hw me mo n v tr w →
      Walk code decl hw me mo (n + 1) u (ev ++ tr) w

/-- A run in which context 0 runs alone is one as context 0 sees it. -/
theorem Goes.walk {n : Nat} {u v : CSys} {tr : List Exchange} (hc : Calm decl hw) (h : Goes code decl hw n u tr v) :
    Walk code decl hw 0 .alone n u tr v := by
  induction h with
  | refl => exact .refl _
  | @step n u v w e tr hs hn _ ih =>
    rcases step_split hc hs hn with ⟨h1, h2, h3, _⟩ | ⟨me, i, r, a, d, cell, x, rd, rfl, _, h3, h4, h5, h6, _⟩
    · rw [h3]
      exact .rest (fun hu => ⟨h1 0 .alone hc.main hu, (h2 0).elim (congrArg Ctl.pc) And.left⟩) ih
    · by_cases h0 : me = 0
      · subst h0
        rw [seen, if_pos rfl, h5]
        exact .act h4 h5 h6 ih
      · rw [seen, if_neg h0]
        refine .rest (fun hu => ?_) ih
        rw [hu.started] at h3
        exact absurd (decide_eq_true_eq.mp h3) h0

theorem Walk.trans {n m : Nat} {u v w : CSys} {tr tr' : List Exchange} (h : Walk code decl hw me mo n u tr v)
    (h' : Walk code decl hw me mo m v tr' w) : ∃ k, Walk code decl hw me mo k u (tr ++ tr') w := by
  induction h with
  | refl => exact ⟨_, h'⟩
  | rest h1 _ ih => obtain ⟨k, hk⟩ := ih h'; exact ⟨_, .rest h1 hk⟩
  | act h1 h2 h3 _ ih => obtain ⟨k, hk⟩ := ih h'; exact ⟨_, by rw [List.append_assoc]; exact .act h1 h2 h3 hk⟩

/-- Steps of the others until context `me` executes the instruction it is at, or until the end of the run. -/
theorem first_act {n : Nat} {u v : CSys} {tr : List Exchange} {i : Instr} (h : Walk code decl hw me mo n u tr v) :
    World decl hw.pageWords u.ref mo → code.instr (u.ctl me).pc = some i →
    (tr = [] ∧ Near decl hw (fun _ => False) u v me mo ∧ (v.ctl me).pc = (u.ctl me).pc) ∨
      ∃ u' w t t' n', n' < n ∧ Near decl hw (fun _ => False) u u' me mo ∧ (u'.ctl me).pc = (u.ctl me).pc ∧
        Acts code hw u' i t w me ∧ Walk code decl hw me mo n' w t' v ∧ tr = t ++ t' := by
  induction h with
  | refl => exact fun hu _ => .inl ⟨rfl, .refl hu _, rfl⟩
  | rest h _ ih =>
    intro hu hi
    obtain ⟨h1, h2⟩ := h hu
    rcases ih h1.world (by rw [h2]; exact hi) with h | ⟨u', w', t, t', n', h4, h5, h6, h7, h8, h9⟩
    · exact .inl ⟨h.1, h1.trans h.2.1 (fun _ => id) fun _ => id, h.2.2.trans h2⟩
    · exact .inr ⟨u', w', t, t', n', Nat.lt_succ_of_lt h4, h1.trans h5 (fun _ => id) fun _ => id, h6.trans h2, h7,
        h8, h9⟩
  | act _ h2 h3 h4 =>
    intro hu hi
    rw [hi] at h2
    cases h2
    exact .inr ⟨_, _, _, _, _, Nat.lt_succ_self _, Near.refl hu _, rfl, h3, h4, rfl⟩

/-- The program can execute an instruction whose meaning allows it, whatever time `d` it takes. -/
theorem act_step {u : CSys} {i : Instr} {r : Nat → Option Step} {l : Ctl} (hc : Calm decl hw)
    (hu : World decl hw.pageWords u.ref) (he : u.ref.ended 0 = false) (hi : code.instr (u.ctl 0).pc = some i)
    (h : ∀ d tl, Exec hw u.ref 0 ((u.ctl 0).atJoin code) d tl i (r d) l)
    (hnw : ∀ d, ¬ Waits (r d) := by exact fun _ => id) :
    ∃ v d rd, Goes code decl hw 1 u (shown u.ref (u.ctl 0) (r d) i) v ∧
      Served code decl hw u (unfound (shown u.ref (u.ctl 0) (r d) i)) v ∧
      Acts code hw u i (shown u.ref (u.ctl 0) (r d) i) v ∧ v.ref = Step.apply (applyOpt u.ref (r d))
          (.tick 0 d rd) := by
  have h0 : u.ref.started 0 = true := by
    rw [hu.started]
    rfl
  have hs := CStep.act (decl := decl) (fun hf => by
    have := hf 0 h0 hc.main
    rw [he] at this
    cases this) hc.main h0 he hi (h _ _)
  have hg := Goes.step hs (fun h => by rcases h with h | h <;> cases h) (.refl _)
  rw [seen, if_pos rfl, hi, Option.elim, List.append_nil] at hg
  have hv := Served.act (code := code) (ev := unfound (shown u.ref (u.ctl 0) (r _) i)) hs (exec_byMain (h _ []))
    (fun _ hq => exec_ask (k := u.ctl 0) (h _ []) rfl hq) (fun _ _ => look_unfound) (.refl _)
  rw [List.append_nil] at hv
  have hl : upd u.ctl 0 l 0 = l := upd_self ..
  exact ⟨_, _, i.readsArrival, hg, hv, ⟨_, (u.ref.clockTicks hw.isolated 0), _, i.readsArrival,
    exec_eq (h _ _) (by show upd u.ctl 0 l 0 = l; exact hl), rfl, rfl, hnw _⟩, rfl⟩

/-- After its end the program shows nothing more. -/
theorem ended_quiet {n : Nat} {u v : CSys} {tr : List Exchange} (hc : Calm decl hw) (h : Goes code decl hw n u tr v) :
    World decl hw.pageWords u.ref → u.ref.ended 0 = true → tr = [] := by
  induction h with
  | refl => exact fun _ _ => rfl
  | step hs hn _ ih =>
    intro hu he
    rcases step_cases hc hu hs hn with ⟨h1, _, h3⟩ | ⟨_, h1, _⟩
    · rw [h3, ih h1.world (h1.ended.trans he)]
      rfl
    · rw [he] at h1
      cases h1

theorem Goes.trans {n m : Nat} {u v w : CSys} {tr tr' : List Exchange} (h : Goes code decl hw n u tr v)
    (h' : Goes code decl hw m v tr' w) : ∃ k, Goes code decl hw k u (tr ++ tr') w := by
  induction h with
  | refl => exact ⟨_, h'⟩
  | step hs hn _ ih =>
    obtain ⟨k, hk⟩ := ih h'
    exact ⟨_, by rw [List.append_assoc]; exact .step hs hn hk⟩

/-- A run with these exchanges in which the outside does nothing but answer. -/
def Plays (code : Code) (decl : Decl) (hw : Hw) (n : Nat) (u : CSys) (tr : List Exchange) (v : CSys) : Prop :=
  Goes code decl hw n u tr v ∧ Served code decl hw u tr v

theorem Plays.refl (u : CSys) : Plays code decl hw 0 u [] u := ⟨.refl u, .refl u⟩

theorem Plays.trans {n m : Nat} {u v w : CSys} {tr tr' : List Exchange} (h : Plays code decl hw n u tr v)
    (h' : Plays code decl hw m v tr' w) : ∃ k, Plays code decl hw k u (tr ++ tr') w :=
  let ⟨k, h1⟩ := h.1.trans h'.1
  ⟨k, h1, h.2.trans h'.2⟩

/-- Every run without a crash, event by event, is one with exchanges. -/
theorem goes_of_reaches {u v : CSys} {es : List (Option CEv)} (h : ReachesBy (CStep code decl hw) u es v) :
    (∀ e ∈ es, ¬ Crash e) → ∃ tr, Goes code decl hw es.length u tr v := by
  induction h with
  | refl => exact fun _ => ⟨[], .refl _⟩
  | cons e hs _ ih =>
    intro hn
    obtain ⟨tr, ht⟩ := ih fun e he => hn e (List.mem_cons_of_mem _ he)
    exact ⟨_, .step hs (hn e List.mem_cons_self) ht⟩

end Gabbro.Core.Lang.M0a
