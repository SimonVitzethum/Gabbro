module

public import Core.Lang.M0a.Proofs.Run.Back

/-
  What the outside has to do so that machine A does the exchanges of a run of the source: to grant the rooms one behind
  the other, and to send each answer just before it is looked at.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The words an exchange takes when every room begins at a new page behind the one before. -/
def Exchange.space (pw : Nat) : Exchange → Nat
  | .room n true => n + pw
  | _ => 0

/-- The words all rooms granted in a run take one behind the other. -/
def space (pw : Nat) (tr : List Exchange) : Nat := (tr.map (Exchange.space pw)).sum

/-- An answer that was found once is found again: machine A keeps the newest answer to a question. `A` are the questions
    answered before. -/
def Steady : List Nat → List Exchange → Prop
  | _, [] => True
  | A, .look q none :: tr => q ∉ A ∧ Steady A tr
  | A, .look q (some _) :: tr => Steady (q :: A) tr
  | A, _ :: tr => Steady A tr

/-- The questions answered after the exchanges. -/
def answered : List Nat → List Exchange → List Nat
  | A, [] => A
  | A, .look q (some _) :: tr => answered (q :: A) tr
  | A, _ :: tr => answered A tr

theorem space_append (pw : Nat) (t t' : List Exchange) : space pw (t ++ t') = space pw t + space pw t' := by
  rw [space, List.map_append, List.sum_append]
  rfl

theorem steady_append : ∀ {A : List Nat} {t t' : List Exchange}, Steady A (t ++ t') →
    Steady A t ∧ Steady (answered A t) t'
  | _, [], _, h => ⟨trivial, h⟩
  | A, .look q none :: t, _, h => ⟨⟨h.1, (steady_append (t := t) h.2).1⟩, (steady_append (t := t) h.2).2⟩
  | A, .look q (some _) :: t, _, h => steady_append (A := q :: A) (t := t) h
  | A, .send .. :: t, _, h => steady_append (A := A) (t := t) h
  | A, .ask .. :: t, _, h => steady_append (A := A) (t := t) h
  | A, .room .. :: t, _, h | A, .start .. :: t, _, h | A, .wait _ :: t, _, h | A, .mark _ :: t, _, h
  | A, .require _ :: t, _, h => steady_append (A := A) (t := t) h

theorem answered_append : ∀ {A : List Nat} {t t' : List Exchange}, answered A (t ++ t') = answered (answered A t) t'
  | _, [], _ => rfl
  | A, .look q none :: t, _ => answered_append (A := A) (t := t)
  | A, .look q (some _) :: t, _ => answered_append (A := q :: A) (t := t)
  | A, .send .. :: t, _ => answered_append (A := A) (t := t)
  | A, .ask .. :: t, _ => answered_append (A := A) (t := t)
  | A, .room .. :: t, _ | A, .start .. :: t, _ | A, .wait _ :: t, _ | A, .mark _ :: t, _
  | A, .require _ :: t, _ => answered_append (A := A) (t := t)

/-- All cells lie below `b`, and only questions in `A` have an answer. -/
structure Ready (b : Nat) (A : List Nat) (s : State) : Prop where
  cells : ∀ d x, s.cells d = some x → d < b ∧ d + x.size ≤ b
  heard : ∀ m ∈ s.received, m.2.qid ∈ A

theorem Ready.same {b : Nat} {A : List Nat} {s t : State} (h : Ready b A s) (h1 : t.cells = s.cells)
    (h2 : t.received = s.received) : Ready b A t := ⟨by rw [h1]; exact h.cells, by rw [h2]; exact h.heard⟩

/-- The first page behind `b`. -/
def pageUp (pw b : Nat) : Nat := (b + pw) / pw * pw

theorem pageUp_le (pw b : Nat) : pageUp pw b ≤ b + pw := Nat.div_mul_le_self _ _

theorem le_pageUp {pw : Nat} (h : pw ≠ 0) (b : Nat) : b ≤ pageUp pw b := by
  have h1 := Nat.div_add_mod (b + pw) pw
  have h2 := Nat.mod_lt (b + pw) (Nat.pos_of_ne_zero h)
  rw [Nat.mul_comm] at h1
  rw [pageUp]
  omega

theorem pageUp_mod (pw b : Nat) : pageUp pw b % pw = 0 := Nat.mul_mod_left _ _

variable {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {R S : Regs} {u : CSys}
  {ev : List Exchange}

/-- An exchange decides what a line leaves. -/
theorem does_det {a : Atom} {S' : Regs} (h : a.Does R ev S) (h' : a.Does R ev S') : S = S' := by
  cases h with
  | load h1 h2 =>
    cases h' with
    | load h3 h4 =>
      rw [h1] at h3
      cases h3
      rw [h2] at h4
      cases h4
      rfl
  | store h1 =>
    cases h' with
    | store h3 =>
      rw [h1] at h3
      cases h3
      rfl
  | more h1 => cases h' with | more h2 => cases h1 <;> cases h2 <;> rfl
  | _ => cases h'; rfl

theorem does_sound {a : Atom} (h : a.Does R ev S) : ¬ a.Breaks R := by
  cases h with
  | load h1 h2 => exact fun h => Nat.not_le.mpr (List.getElem?_eq_some_iff.mp h2).1 (h _ h1)
  | store h1 h2 => exact fun h => Nat.not_le.mpr h2 (h _ h1)
  | granted h | refused h | assert h => exact h
  | free h1 => exact fun h => by rw [Atom.Breaks, h1] at h; cases h
  | send h1 => exact fun h => h h1
  | more h1 => cases h1 <;> exact id
  | _ => exact id

/-- What a run of a line on machine A leaves; the answers in `ev` may have come before it. -/
def Did (code : Code) (decl : Decl) (hw : Hw) (ρ : Nat → Reg) (W : List Nat) (u : CSys) (ev : List Exchange) (S : Regs)
    (b : Nat) (A : List Nat) : Prop :=
  ∃ m v b', (Goes code decl hw m u ev v ∧ Served code decl hw u (unfound ev) v) ∧ Carries decl hw ρ W S v ∧
    (v.ctl 0).pc = (u.ctl 0).pc + 1 ∧ Ready b' (answered A ev) v.ref ∧ b' ≤ b + space hw.pageWords ev

/-- What a run of a line on machine A leaves. -/
def Done (code : Code) (decl : Decl) (hw : Hw) (ρ : Nat → Reg) (W : List Nat) (u : CSys) (ev : List Exchange) (S : Regs)
    (b : Nat) (A : List Nat) : Prop :=
  ∃ m v b', Plays code decl hw m u ev v ∧ Carries decl hw ρ W S v ∧ (v.ctl 0).pc = (u.ctl 0).pc + 1 ∧
    Ready b' (answered A ev) v.ref ∧ b' ≤ b + space hw.pageWords ev

/-- The program can do a line where machine A can execute its instruction with the exchange. -/
theorem can_do {a : Atom} {b b' : Nat} {A : List Nat} {r : Nat → Option Step} {l : Ctl} (hc : Calm decl hw)
    (hn : Names ρ t W)
    (hr : ∀ r ∈ a.writes ++ a.reads, r ∈ W) (hu : Carries decl hw ρ W R u)
    (hi : code.instr (u.ctl 0).pc = some (a.instr ρ)) (hd : a.Does R ev S)
    (h : ∀ d tl, Exec hw u.ref 0 ((u.ctl 0).atJoin code) d tl (a.instr ρ) (r d) l)
    (hs : ∀ d, shown u.ref (u.ctl 0) (r d) (a.instr ρ) = ev)
    (hb : ∀ d, Ready b' (answered A ev) (applyOpt u.ref (r d)))
    (hle : b' ≤ b + space hw.pageWords ev) : Did code decl hw ρ W u ev S b A := by
  obtain ⟨v, d, rd, h1, h1', h2, h3⟩ := act_step hc hu.world hu.ended hi h
  rw [hs] at h1 h1' h2
  have hstop : a ≠ .stop := fun h => by rw [h] at hd; cases hd
  rcases did hc hn hstop hr hu h2 with ⟨S', h4, h5, h6⟩ | h4
  · rw [does_det hd h4]
    exact ⟨1, v, b', ⟨h1, h1'⟩, h5, h6, (hb d).same (by rw [h3]; rfl) (by rw [h3]; rfl), hle⟩
  · exact absurd h4 (does_sound hd)

/-- The same for a line that finds no answer. -/
theorem can {a : Atom} {b b' : Nat} {A : List Nat} {r : Nat → Option Step} {l : Ctl} (hc : Calm decl hw)
    (hn : Names ρ t W)
    (hr : ∀ r ∈ a.writes ++ a.reads, r ∈ W) (hu : Carries decl hw ρ W R u)
    (hi : code.instr (u.ctl 0).pc = some (a.instr ρ)) (hd : a.Does R ev S)
    (h : ∀ d tl, Exec hw u.ref 0 ((u.ctl 0).atJoin code) d tl (a.instr ρ) (r d) l)
    (hs : ∀ d, shown u.ref (u.ctl 0) (r d) (a.instr ρ) = ev)
    (hb : ∀ d, Ready b' (answered A ev) (applyOpt u.ref (r d)))
    (hle : b' ≤ b + space hw.pageWords ev) (hf : unfound ev = ev := by rfl) : Done code decl hw ρ W u ev S b A := by
  have h := can_do hc hn hr hu hi hd h hs hb hle
  rw [Did, hf] at h
  exact h

/-- The outside answers question `q` with `w`, where the program is about to look for it. -/
theorem hear {b q w : Nat} {A : List Nat} (hc : Calm decl hw) (hn : Names ρ t W) (hu : Carries decl hw ρ W R u)
    (hb : Ready b A u.ref) (hw' : w < wordBound) {x p : Reg} (hi : code.instr (u.ctl 0).pc = some (.take x p))
    (hq : (u.ctl 0).reg p = q) :
    ∃ v, Goes code decl hw 1 u [] v ∧ Served code decl hw u [.look q (some w)] v ∧ Carries decl hw ρ W R v ∧
      v.ctl = u.ctl ∧ Ready b (q :: A) v.ref ∧ (newestReceived v.ref 0 q).map Msg.payload = some w := by
  have ho : OutsideStep decl hw hw.confined hw.faults hw.crashes u.ref (.recv 0 ⟨q, decl.qlabel q, w⟩) :=
    ⟨by rw [hu.world.started]; rfl, rfl, hw', fun h => absurd (hc.random q) h⟩
  have hs := CStep.env (code := code) (ctl' := u.ctl) ho ⟨fun h => (by rcases h with h | h <;> cases h), fun _ => rfl⟩
  obtain ⟨h1, h2, h3⟩ := outside_world hu.world hc ho nofun nofun
  have hg := Goes.step hs (fun h => by rcases h with h | h <;> cases h) (.refl _)
  refine ⟨_, hg, .answer hs hi hq hu.ended (.refl _), hu.near hn (D := fun _ => False) ⟨h1, congrFun h3 0, h2,
      outside_firm hc ho nofun nofun,
    rfl, rfl, fun _ _ => rfl⟩
    fun _ => False.elim, rfl, ⟨hb.cells, fun m hm => ?_⟩, ?_⟩
  · rcases List.mem_append.mp hm with hm | hm
    · exact List.mem_cons_of_mem _ (hb.heard m hm)
    · rw [List.mem_singleton.mp hm]
      exact List.mem_cons_self
  · show Option.map _ (newestReceived (Step.apply u.ref (.recv 0 ⟨q, decl.qlabel q, w⟩)) 0 q) = _
    rw [newestReceived, show (Step.apply u.ref (.recv 0 ⟨q, decl.qlabel q, w⟩)).received =
      u.ref.received ++ [(0, ⟨q, decl.qlabel q, w⟩)] from rfl, List.filter_append,
      show [((0 : Ctx), (⟨q, decl.qlabel q, w⟩ : Msg))].filter (fun p => decide (p.1 = 0 ∧ p.2.qid = q)) =
        [(0, ⟨q, decl.qlabel q, w⟩)] from List.filter_cons_of_pos (decide_eq_true ⟨rfl, rfl⟩),
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl

theorem newest_none {b q : Nat} {A : List Nat} {s : State} (h : Ready b A s) (hq : q ∉ A) :
    newestReceived s 0 q = none := by
  have : (s.received.filter fun p => decide (p.1 = 0 ∧ p.2.qid = q)) = [] :=
    List.filter_eq_nil_iff.mpr fun m hm hd => hq ((decide_eq_true_eq.mp hd).2 ▸ h.heard m hm)
  rw [newestReceived, this]
  rfl

end Gabbro.Core.Lang.M0a
