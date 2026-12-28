module

public import Core.Lang.M0a.Proofs.NonVacuous.Reach.Kinds.Straight

/-
  Steps of A and events of B behind a start or an allocation: a wait for the end of a context, a lock that is waited
  for, taken and given back, and a clause.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core OnS

/-- The instructions of a tree stand where its program has its code. -/
theorem Prog.Ok.tree_at {p : Prog} {k : KCode} (hk : p.code = k) :
    AllAt (Holding (elaborateText p.text)) ((elaborateText p.text).entry 0)
      (k.instrs (wordReg p.text) (tempBase p.text) (p.headLines.length + (p.front 0).len)
        ((elaborateText p.text).entry 0)) := by
  have hh := Prog.Ok.holdingAt (p := p) p.zero_context
  rw [Prog.codeOf_zero, hk] at hh
  exact hh

/-- A step of the kind of `r` that context 0 makes from a state it reached by steps of the contexts is seen. -/
theorem own_seen {p : Prog} {h : Hw} (hp : p.Ok) (hr : stage.rowsHold p.text h) (hd : h.dmaCoherent = true)
    {es : List (Option CEv)} {v t : CSys} (k1 : ReachesBy (CStep (elaborateText p.text) (Decl.ofText p.text) h)
      (codeInit (elaborateText p.text) (domainsOfText p.text) (durableOfText p.text)) es v)
    (k2 : ∀ o ∈ es, CEv.Asked o) {c : Ctx} {r' : Step} {a : Bool} {d cell x : Nat} {rd : Bool}
    (k5 : CStep (elaborateText p.text) (Decl.ofText p.text) h v (some (.act c (some r') a d cell x rd)) t)
    {r : Step} {e : Axiomatic.Ev} (hr' : r'.ctorIdx = r.ctorIdx)
    (he : ∀ s evs, (AB.readStep s evs r').ctorIdx = e.ctorIdx) : StepSeen r ∧ EvSeen e := by
  have hc : stage.code p.text = elaborateText p.text := Prog.Ok.model_code stage (fun _ => ⟨rfl, rfl⟩) hp
  have go : ∀ t, accepts t = true → stage.accepts t := fun _ h => h
  have k1' : ReachesBy (stage.step p.text h) (stage.init p.text) es v := by
    rw [CodeModel.step, CodeModel.init, hc]; exact k1
  have k5' : stage.step p.text h v (some (.act c (some r') a d cell x rd)) t := by
    rw [CodeModel.step, hc]; exact k5
  exact step_seen (go _ hp.accepts) hr hd k1' k2 k5' hr' he

/-- **Context 0 starts another and comes to its end**: the lines from the start to the wait. -/
theorem Rig.Alive.waits {G : Rig} {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat}
    {see : Ctx → List Nat} {u : CSys} (hG : G.Ok code decl hw ρ t W) (h : G.Alive code decl hw see u)
    (hd : decl.outside 0 = false) (hc : u.ref.started 0 = true) (he : u.ref.ended 0 = false) {a b n dm : Nat}
    {r s r' q q' k : Reg} (hp : (u.ctl 0).pc = a) (l0 : code.instr a = some (.const r n))
    (l1 : code.instr (a + 1) = some (.spawn s r dm)) (l2 : code.instr (a + 2) = some (.arith .lor q s s))
    (l3 : code.instr (a + 3) = some (.const q' 0)) (l4 : code.instr (a + 4) = some (.arith .eq r' q q'))
    (l5 : code.instr (a + 5) = some (.branch r' (a + 7))) (l6 : code.instr (a + 6) = some (.jump b)) (hn : q ≠ q')
    (l7 : code.instr b = some (.join k)) :
    ∃ es v t c' x d cell y rd, ReachesBy (CStep code decl hw) u es v ∧ (∀ e ∈ es, ∃ d, ActOf e d) ∧
      CStep code decl hw v (some (.act 0 (some (.join 0 c')) x d cell y rd)) t := by
  obtain ⟨es₁, s₁, v₁, a1, a2, a3, a4, a5, a6⟩ := h.still hG hc he (hp ▸ l0) (Q := fun l => l.pc = a + 1)
    fun s d tl r l hx => by cases hx; exact ⟨rfl, congrArg (· + 1) hp⟩
  obtain ⟨t, _, _, _, _, _, _, b1, b2, b3⟩ := acts_at (R := fun _ _ => some (.spawn ..)) hd a4 a5 (a6 ▸ l1)
    fun d tl => .spawn ..
  obtain ⟨s₂, b4⟩ := a3.next hG b1
  have h1 : (t.ctl 0).reg s = 1 := by
    rw [b2]
    show upd _ _ _ _ = 1
    rw [upd, if_pos rfl]
  obtain ⟨es₃, s₃, v₃, c1, c2, c3, c4, c5, c6⟩ := b4.tested hG (c := 0) (by
      rw [b3]
      show upd _ _ _ _ = true
      rw [upd]
      split
      · rfl
      · exact a4) (by rw [b3]; exact a5) (by rw [b2]; exact congrArg (· + 1) a6) l2 l3 l4 l5 l6 hn
    (by rw [h1]; exact Nat.one_lt_two_pow (by omega))
  rw [if_neg (by rw [h1]; exact Nat.one_ne_zero)] at c6
  obtain ⟨es₄, s₄, x, e, v, d1, d2, d3, -, -, -, r, d, tl, rd, ⟨a, d', cell, y, rd', rfl⟩, d5, -⟩ :=
    c3.line hG c4 c5 (c6 ▸ l7)
  generalize v.ctl 0 = l at d5
  cases d5 with
  | join =>
    exact ⟨_, _, _, _, _, _, _, _, _, reachesBy_append a1 (.cons _ b1 (reachesBy_append c1 d1)), fun o ho =>
      (List.mem_append.mp ho).elim (a2 o) fun ho => (List.mem_cons.mp ho).elim
        (fun h => ⟨0, _, _, _, _, _, _, h⟩) fun ho => (List.mem_append.mp ho).elim (c2 o) (d2 o), d3⟩

/-- Where the lines of `Prog.mother` stand, context 0 comes to its wait. -/
theorem mother_waits {G : Rig} {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat}
    {see : Ctx → List Nat} {u : CSys} (hG : G.Ok code decl hw ρ t W) (h : G.Alive code decl hw see u)
    (hd : decl.outside 0 = false) (hc : u.ref.started 0 = true) (he : u.ref.ended 0 = false) {e j : Nat}
    (hp : (u.ctl 0).pc = e) (hh : AllAt (Holding code) e (motherTree.whole.instrs ρ t j e)) :
    ∃ es v t c' x d cell y rd, ReachesBy (CStep code decl hw) u es v ∧ (∀ e ∈ es, ∃ d, ActOf e d) ∧
      CStep code decl hw v (some (.act 0 (some (.join 0 c')) x d cell y rd)) t := by
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, -, -, l9, -⟩ := hh
  exact h.waits hG hd hc he hp l0 l1 l2 l3 l4 l5 l6 (Nat.ne_of_lt (Nat.lt_succ_self _)) l9

/-- **A wait for the end of a context occurs**, on A and on B. -/
theorem join_seen (c c' : Ctx) : StepSeen (.join c c') ∧ EvSeen (.join c c') := by
  have go : ∀ t, accepts t = true → stage.accepts t := fun _ h => h
  obtain ⟨h, hr, H⟩ := accepted_calm (go _ mother_ok.accepts)
  have h0 := mother_ok.init h
  obtain ⟨es, v, t, d, _, _, _, _, _, k1, k2, k3⟩ := mother_waits (mother_ok.rig ⟨hr.1, hr.2.1, hr.2.2.2.2.2.2⟩)
    (h0.rig mother_ok ⟨hr.1, hr.2.1, hr.2.2.2.2.2.2⟩) mother_ok.home_inside rfl rfl h0.begins.pc
    (Prog.Ok.tree_at (p := .mother) (k := motherTree.whole) rfl)
  exact own_seen mother_ok hr H.dma k1 (asked_acts k2) k3 rfl fun _ _ => rfl

/-- What context 0 reaches by steps of the contexts and does there. -/
def Does (code : Code) (decl : Decl) (hw : Hw) (u : CSys) (r : Step) : Prop :=
  ∃ es v t x d cell y rd, ReachesBy (CStep code decl hw) u es v ∧ (∀ e ∈ es, ∃ d, ActOf e d) ∧
    CStep code decl hw v (some (.act 0 (some r) x d cell y rd)) t

/-- **A free lock is waited for, taken and, where the allocation behind it fails, given back**: the first lines of
    `Prog.locker`. -/
theorem locker_locks {G : Rig} {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat}
    {see : Ctx → List Nat} {u : CSys} (hG : G.Ok code decl hw ρ t W) (h : G.Alive code decl hw see u)
    (hd : decl.outside 0 = false) (hc : u.ref.started 0 = true) (he : u.ref.ended 0 = false) {e j : Nat}
    (hp : (u.ctl 0).pc = e) (hh : AllAt (Holding code) e (lockerTree.whole.instrs ρ t j e))
    (h1 : u.ref.ticket 0 1 = none) (h2 : u.ref.locks 1 = none) (h3 : u.ref.serving 1 = u.ref.nextTicket 1) :
    Does code decl hw u (.lockWait 0 1) ∧ Does code decl hw u (.lockAcquire 0 1 1) ∧
      Does code decl hw u (.lockRelease 0 1) := by
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, -⟩ := hh
  obtain ⟨v₁, _, _, _, _, _, _, a1, a2, a3⟩ := acts_at (R := fun _ _ => some (.lockWait ..)) hd hc he (hp ▸ l0)
    fun d tl => .lockWait _ _ h1
  obtain ⟨s₁, a4⟩ := h.next hG a1
  have a5 : (v₁.ctl 0).pc = e := by rw [a2]; exact hp
  obtain ⟨v₂, _, _, _, _, _, _, b1, b2, b3⟩ := acts_at (R := fun _ _ => some (.lockAcquire ..)) (u := v₁) hd
    (by rw [a3]; exact hc) (by rw [a3]; exact he) (a5 ▸ l0) fun d tl => .lock _ _ (by rw [a3]; exact h2) (by
      rw [a3]
      show upd u.ref.ticket 0 (upd (u.ref.ticket 0) 1 (some (u.ref.nextTicket 1))) 0 1 = some (u.ref.serving 1)
      rw [upd, if_pos rfl, upd, if_pos rfl]
      exact congrArg some h3.symm)
  obtain ⟨s₂, b4⟩ := a4.next hG b1
  obtain ⟨es₃, s₃, v₃, c1, c2, c3, c4, c5, c6⟩ := b4.still hG (c := 0) (by rw [b3, a3]; exact hc)
    (by rw [b3, a3]; exact he) (by rw [b2]; exact (congrArg (fun n => code.instr (n + 1)) a5).trans l1)
    (Q := fun l => l.pc = e + 2) fun s d tl r l hx => by
      cases hx
      refine ⟨rfl, ?_⟩
      rw [b2]
      exact congrArg (· + 2) a5
  obtain ⟨v₄, _, _, _, _, _, _, d1, d2, d3⟩ := acts_at (R := fun _ _ => some (.allocFail ..)) hd c4 c5 (c6 ▸ l2)
    fun d tl => .allocSFail_none hG.calm.pool ..
  obtain ⟨s₄, d4⟩ := c3.next hG d1
  have hz : (v₄.ctl 0).reg (ρ 3) = 0 := by
    rw [d2]
    show upd _ _ _ _ = 0
    rw [upd, if_pos rfl]
  obtain ⟨es₅, s₅, v₅, f1, f2, f3, f4, f5, f6⟩ := d4.tested hG (c := 0) (by rw [d3]; exact c4) (by rw [d3]; exact c5)
    (by rw [d2]; exact congrArg (· + 1) c6) l3 l4 l5 l6 l7 (Nat.ne_of_lt (Nat.lt_succ_self _))
    (by rw [hz]; exact Nat.two_pow_pos 64)
  rw [if_pos hz] at f6
  obtain ⟨v₆, _, _, _, _, _, _, g1, -⟩ := acts_at (R := fun _ _ => some (.lockRelease ..)) hd f4 f5 (f6 ▸ l8)
    fun d tl => .unlock ..
  refine ⟨⟨[], _, _, _, _, _, _, _, .refl _, fun _ h => absurd h List.not_mem_nil, a1⟩, ⟨[_], _, _, _, _, _, _, _,
    .cons _ a1 (.refl _), fun o ho => ⟨0, _, _, _, _, _, _, List.mem_singleton.mp ho⟩, b1⟩,
    ⟨_, _, _, _, _, _, _, _, .cons _ a1 (.cons _ b1 (reachesBy_append c1 (.cons _ d1 f1))), fun o ho => ?_, g1⟩⟩
  rcases List.mem_cons.mp ho with h | ho
  · exact ⟨0, _, _, _, _, _, _, h⟩
  rcases List.mem_cons.mp ho with h | ho
  · exact ⟨0, _, _, _, _, _, _, h⟩
  rcases List.mem_append.mp ho with ho | ho
  · exact c2 o ho
  exact (List.mem_cons.mp ho).elim (fun h => ⟨0, _, _, _, _, _, _, h⟩) (f2 o)

/-- **A lock is waited for, taken and given back**, on A and on B. -/
theorem lock_seen (c l n : Nat) : (StepSeen (.lockWait c l) ∧ EvSeen (.lockWait c l)) ∧
    (StepSeen (.lockAcquire c l n) ∧ EvSeen (.lockAcquire c l n)) ∧
      StepSeen (.lockRelease c l) ∧ EvSeen (.lockRelease c l) := by
  have go : ∀ t, accepts t = true → stage.accepts t := fun _ h => h
  obtain ⟨h, hr, H⟩ := accepted_calm (go _ Prog.locker_ok.accepts)
  have h0 := Prog.locker_ok.init h
  obtain ⟨⟨_, _, _, _, _, _, _, _, a1, a2, a3⟩, ⟨_, _, _, _, _, _, _, _, b1, b2, b3⟩, _, _, _, _, _, _, _, _, c1, c2,
      c3⟩ :=
    locker_locks (Prog.locker_ok.rig ⟨hr.1, hr.2.1, hr.2.2.2.2.2.2⟩) (h0.rig Prog.locker_ok ⟨hr.1, hr.2.1,
        hr.2.2.2.2.2.2⟩) Prog.locker_ok.home_inside
      rfl rfl h0.begins.pc (Prog.Ok.tree_at (p := .locker) (k := lockerTree.whole) rfl) rfl rfl rfl
  exact ⟨own_seen Prog.locker_ok hr H.dma a1 (asked_acts a2) a3 rfl fun _ _ => rfl,
    own_seen Prog.locker_ok hr H.dma b1 (asked_acts b2) b3 rfl fun _ _ => rfl,
    own_seen Prog.locker_ok hr H.dma c1 (asked_acts c2) c3 rfl fun _ _ => rfl⟩

/-- Takes an array, gives it back and sends. -/
def Prog.closer : Prog :=
  ⟨[(['d'], 512)], [['p']], [⟨['c'], false, ['p']⟩], ['m'], ['d'],
    .alloc ['a'] true (.lit 1) .ret <| .free ['a'] <| .send ['c'] (.lit 1) .done, []⟩

theorem closer_ok : Prog.closer.Lone := ⟨Prog.ok_of rfl (Nat.le_of_ble_eq_true rfl), rfl⟩

/-- Says of a value what it is, and sends it. -/
def Prog.sayer : Prog :=
  ⟨[(['d'], 0)], [['p']], [⟨['c'], false, ['p']⟩], ['m'], ['d'],
    .letNum ['n'] false (some .u64) (.lit 1) <| .assert ⟨⟨.eq, .var ['n'], .lit 1⟩, []⟩ <|
      .send ['c'] (.var ['n']) .done, []⟩

theorem sayer_ok : Prog.sayer.Lone := ⟨Prog.ok_of rfl (Nat.le_of_ble_eq_true rfl), rfl⟩

/-- The lines of the program up to the end of its array. -/
theorem closer_story : ∃ b n R B L a k,
    Story (.first Prog.closer.code) [some (.room b n)] ⟨R, B, L, .atom (.free a) k, [], false⟩ := by
  refine ⟨ownWord, 1, _, _, _, _, _, .step (.step (.deed (l := []) (.step (.step .nil .set) .set)
    (.room (b := ownWord) ?_ ?_ ?_)) .set) (.skip ?_)⟩
  · exact Nat.one_ne_zero
  · exact fun _ h => absurd h List.not_mem_nil
  · exact ⟨Nat.le_refl _, rfl, Nat.le_of_ble_eq_true rfl⟩
  · exact rfl

/-- The program comes to the end of its array by its own steps. -/
theorem closer_frees {h : Hw} (hs : Selected Prog.closer.text h) (H : CalmHw h) :
    ∃ es w v d cell x rd u cap sh,
      ReachesBy (CStep (elaborateText Prog.closer.text) (Decl.ofText Prog.closer.text) h)
        (codeInit (elaborateText Prog.closer.text) (domainsOfText Prog.closer.text) none) es w ∧
      CStep (elaborateText Prog.closer.text) (Decl.ofText Prog.closer.text) h w
        (some (.act 0 (some (.free 0 cap d sh)) v d cell x rd)) u ∧ ∀ o ∈ es, Lang.M0a.CEv.Asked o := by
  have hp := closer_ok
  obtain ⟨b, n, R, B, L, a, k, st⟩ := closer_story
  have hk := hp.calm hs
  have short : ∀ l₁, l₁ <+: [some (Deed.room b n)] → exs l₁ = [] ∨ exs l₁ = [.room n true] := fun l₁ h => by
    rcases List.prefix_cons_iff.mp h with rfl | ⟨t, rfl, h'⟩
    · exact .inl rfl
    · rw [List.prefix_nil.mp h']
      exact .inr rfl
  obtain ⟨es, w, h1, h2, h3, -⟩ := story_onA hk Prog.Ok.names H.page rfl (prog_lies hp)
    (start_stands (w := fun _ => 0) (dom := domainsOfText Prog.closer.text) hp.meek.main (prog_lies hp)) st
    (fun h => by rcases List.mem_singleton.mp h with h; cases h)
    (fun l₁ _ _ q h _ _ => by rcases short l₁ h with h | h <;> rw [h] <;> exact List.not_mem_nil)
    (fun l₁ _ _ q h _ _ => by rcases short l₁ h with h | h <;> rw [h] <;> exact List.not_mem_nil)
  have ho := h3.on rfl
  have h0 : w.ref.started 0 = true := by rw [ho.carries.world.started]; rfl
  exact ⟨es, w, _, _, _, _, _, _, _, _, h1, .act (fun hf => Bool.false_ne_true (ho.carries.ended.symm.trans
    (hf 0 h0 hk.main))) hk.main h0 ho.carries.ended ho.lies.atom.1 (.free ..),
    asked_of h2.sound (steady_run H.crashes H.stable h1)⟩

/-- **An array is given back**, on A and on B. -/
theorem free_seen (c : Ctx) (cap : Cap) (d sh : Nat) (hd : Axiomatic.Handle) :
    StepSeen (.free c cap d sh) ∧ EvSeen (.free c hd d sh) := by
  have go : ∀ t, accepts t = true → stage.accepts t := fun _ h => h
  obtain ⟨h, hr, H⟩ := accepted_calm (go _ closer_ok.accepts)
  obtain ⟨es, w, v, d', cell, x, rd, u, cap', sh', h1, h2, h3⟩ := closer_frees ⟨hr.1, hr.2.1, hr.2.2.2.2.2.2⟩ H
  exact own_seen closer_ok.toOk hr H.dma (by rw [closer_ok.toOk.headed.durable]; exact h1) h3 h2 rfl fun _ _ => rfl

def isAssert : Instr → Bool | .assert .. => true | _ => false

/-- **A clause is stated**, on A and on B. -/
theorem clause_seen (c : Ctx) (b : Bool) : StepSeen (.clause c b) ∧ EvSeen (.clause c b) := by
  refine line_seen sayer_ok.toOk (P := isAssert) rfl fun i hi h _ s l => ?_
  cases i with
  | assert => exact ⟨_, _, fun d tl => ⟨.assert .., rfl, fun _ _ => rfl⟩⟩
  | _ => cases hi

/-- The kinds of steps not shown to occur. -/
def stepRest : Step → Bool
  | .spawn .. | .spawnFail .. | .allocFail .. | .join .. | .lockWait .. | .lockAcquire .. | .lockRelease .. | .free ..
  | .clause .. => false
  | r => stepLater r

/-- The kinds of events not shown to occur. -/
def evRest : Axiomatic.Ev → Bool
  | .spawn .. | .spawnFail .. | .allocFail .. | .join .. | .lockWait .. | .lockAcquire .. | .lockRelease .. | .free ..
  | .clause .. => false
  | e => evLater e

/-- **Every other kind of step occurs in a run of an accepted text on A.** -/
theorem steps_occur (r : Step) (hl : stepRest r = false) : StepSeen r := by
  cases r with
  | spawn c c' dm => exact (spawn_seen c c' dm 0).1.1
  | spawnFail c n dm => exact (spawn_seen c 0 dm n).2.1
  | allocFail => exact (allocFail_seen (e := .allocFail 0 0 0 .data 0 0 (fun _ => none) false 0 0)
      (fun _ _ _ _ _ _ _ _ _ _ => rfl) fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl).1
  | join c c' => exact (join_seen c c').1
  | lockWait c l => exact (lock_seen c l 0).1.1
  | lockAcquire c l n => exact (lock_seen c l n).2.1.1
  | lockRelease c l => exact (lock_seen c l 0).2.2.1
  | free c cap d sh => exact (free_seen c cap d sh ⟨0, 0, false⟩).1
  | clause c b => exact (clause_seen c b).1
  | _ => exact steps_seen _ hl

/-- **Every other kind of event occurs in an execution of an accepted text on B.** -/
theorem evs_occur (e : Axiomatic.Ev) (hl : evRest e = false) : EvSeen e := by
  cases e with
  | spawn c c' dm => exact (spawn_seen c c' dm 0).1.2
  | spawnFail c n dm => exact (spawn_seen c 0 dm n).2.2
  | allocFail => exact (allocFail_seen (r := .allocFail 0 0 0 .data 0 0 (fun _ => none) false 0 0)
      (fun _ _ _ _ _ _ _ _ _ _ => rfl) fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl).2
  | join c c' => exact (join_seen c c').2
  | lockWait c l => exact (lock_seen c l 0).1.2
  | lockAcquire c l n => exact (lock_seen c l n).2.1.2
  | lockRelease c l => exact (lock_seen c l 0).2.2.2
  | free c cap d sh => exact (free_seen c noCap d sh cap).2
  | clause c b => exact (clause_seen c b).2
  | _ => exact evs_seen _ hl

end Gabbro.Core.Lang.M0a
