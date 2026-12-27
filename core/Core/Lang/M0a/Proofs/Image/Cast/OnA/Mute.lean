module

public import Core.Lang.M0a.Proofs.Image.Cast.OnA.Act
public import Core.Lang.M0a.Proofs.Image.OnA.Place

/-
  The instructions of one context of several between two lines, on machine A: a run that computes an expression or goes
  to another block and shows nothing.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.ByA

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

variable {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {R : Regs} {u v w : CSys}
  {c : Ctx} {es es' : List (Option CEv)}

/-- Context `c` executes instructions from `u` to `v` that show nothing. -/
inductive Mutes (code : Code) (decl : Decl) (hw : Hw) (c : Ctx) : CSys → List (Option CEv) → CSys → Prop where
  | refl (u : CSys) : Mutes code decl hw c u [] u
  | step {u v w : CSys} {i : Instr} {b : Bool} {d cell x : Nat} {rd : Bool} {es : List (Option CEv)} :
      CStep code decl hw u (some (.act c none b d cell x rd)) v → code.instr (u.ctl c).pc = some i →
      Acts code hw u i [] v c → (∀ e, e ≠ c → v.ctl e = u.ctl e) →
      v.ref = Step.apply u.ref (.tick c d rd) → shown u.ref (u.ctl c) none i c = [] → Mutes code decl hw c v es w →
      Mutes code decl hw c u (some (.act c none b d cell x rd) :: es) w

theorem Mutes.trans (h : Mutes code decl hw c u es v) (h' : Mutes code decl hw c v es' w) :
    Mutes code decl hw c u (es ++ es') w := by
  induction h with
  | refl => exact h'
  | step h1 h2 h3 h4 h5 h6 _ ih => exact .step h1 h2 h3 h4 h5 h6 (ih h')

theorem Mutes.reaches (h : Mutes code decl hw c u es v) : ReachesBy (CStep code decl hw) u es v := by
  induction h with
  | refl => exact .refl _
  | step h1 _ _ _ _ _ _ ih => exact .cons _ h1 ih

/-- An instruction of a context and its exchanges. -/
theorem _root_.Gabbro.Core.Lang.M0a.GoesAll.one {i : Instr} {r : Option Step} {b : Bool} {d cell x : Nat} {rd : Bool}
    {ev : List Exchange} (hs : CStep code decl hw u (some (.act c r b d cell x rd)) v)
    (hi : code.instr (u.ctl c).pc = some i) (hx : shown u.ref (u.ctl c) r i c = ev) :
    GoesAll code decl hw 1 u (ev.map (c, ·)) v := by
  have h := GoesAll.step hs (fun h => by rcases h with h | h <;> cases h) (.refl v)
  rwa [List.append_nil, seenAll, hi, Option.elim, hx] at h

/-- A step no context does. -/
theorem _root_.Gabbro.Core.Lang.M0a.GoesAll.env {r : Step} (hs : CStep code decl hw u (some (.env r)) v)
    (h1 : r ≠ .crash) (h2 : r ≠ .crashWarm) : GoesAll code decl hw 1 u [] v :=
  .step hs (fun h => by rcases h with h | h <;> cases h <;> contradiction) (.refl v)

theorem _root_.Gabbro.Core.Lang.M0a.GoesAll.trans {n m : Nat} {E F : List (Ctx × Exchange)}
    (h : GoesAll code decl hw n u E v) (h' : GoesAll code decl hw m v F w) :
    GoesAll code decl hw (n + m) u (E ++ F) w := by
  induction h with
  | refl => rwa [Nat.zero_add]
  | step h1 h2 _ ih =>
    rw [List.append_assoc, Nat.add_right_comm]
    exact .step h1 h2 (ih h')

theorem Mutes.goes (h : Mutes code decl hw c u es v) : GoesAll code decl hw es.length u [] v := by
  induction h with
  | refl => exact .refl _
  | step h1 h2 _ _ _ h6 _ ih =>
    have := (GoesAll.one h1 h2 h6).trans ih
    rwa [Nat.add_comm] at this

theorem Mutes.tells (h : Mutes code decl hw c u es v) : Tells es c [] [] [] := by
  induction h with
  | refl => exact .nil
  | step _ _ _ _ _ _ _ ih => exact (Tells.act (x := none) .nil).append ih

theorem Mutes.others (h : Mutes code decl hw c u es v) {e : Ctx} (he : e ≠ c) : v.ctl e = u.ctl e := by
  induction h with
  | refl => rfl
  | step _ _ _ h4 _ _ _ ih => exact ih.trans (h4 e he)

/-- Nothing the contexts rely on changed from `s` to `t`: at most time went by, an answer came or a context queued. -/
structure Late (s t : State) : Prop where
  cells : t.cells = s.cells
  word : t.word = s.word
  creator : t.creator = s.creator
  held : t.held = s.held
  locks : t.locks = s.locks
  ended : t.ended = s.ended
  started : t.started = s.started
  askedBy : t.askedBy = s.askedBy

theorem Late.refl (s : State) : Late s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Late.trans {s t u : State} (h : Late s t) (h' : Late t u) : Late s u :=
  ⟨h'.cells.trans h.cells, h'.word.trans h.word, h'.creator.trans h.creator, h'.held.trans h.held,
    h'.locks.trans h.locks, h'.ended.trans h.ended, h'.started.trans h.started,
    h'.askedBy.trans h.askedBy⟩

theorem Late.tick {s t : State} {d : Nat} {rd : Bool} (h : t = Step.apply s (.tick c d rd)) : Late s t := by
  rw [h]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Mutes.late (h : Mutes code decl hw c u es v) : Late u.ref v.ref := by
  induction h with
  | refl => exact .refl _
  | step _ _ _ _ h5 _ _ ih => exact (Late.tick h5).trans ih

theorem Mutes.received (h : Mutes code decl hw c u es v) : v.ref.received = u.ref.received := by
  induction h with
  | refl => rfl
  | step _ _ _ _ h5 _ _ ih => exact ih.trans (by rw [h5]; rfl)

theorem Mutes.ticket (h : Mutes code decl hw c u es v) : v.ref.ticket = u.ref.ticket := by
  induction h with
  | refl => rfl
  | step _ _ _ _ h5 _ _ ih => exact ih.trans (by rw [h5]; rfl)

/-- From `u` context `c` comes to a state with `P` and shows nothing. -/
def Mute (code : Code) (decl : Decl) (hw : Hw) (c : Ctx) (u : CSys) (P : CSys → Prop) : Prop :=
  ∃ es w, Mutes code decl hw c u es w ∧ P w

theorem Mute.here {P : CSys → Prop} (h : P u) : Mute code decl hw c u P := ⟨[], u, .refl u, h⟩

theorem Mute.trans {P Q : CSys → Prop} (h : Mute code decl hw c u P) (h' : ∀ w, P w → Mute code decl hw c w Q) :
    Mute code decl hw c u Q := by
  obtain ⟨es, w, h1, h2⟩ := h
  obtain ⟨es', w', h3, h4⟩ := h' w h2
  exact ⟨es ++ es', w', h1.trans h3, h4⟩

theorem Mute.mono {P Q : CSys → Prop} (h : Mute code decl hw c u P) (h' : ∀ w, P w → Q w) : Mute code decl hw c u Q :=
  let ⟨es, w, h1, h2⟩ := h
  ⟨es, w, h1, h' w h2⟩

theorem _root_.Gabbro.Core.Lang.M0a.Carries.awake (h : Carries decl hw ρ W R u c .many) (ho : decl.outside c = false) :
    Awake decl hw u c := ⟨h.world, ho, (h.locks rfl).on, h.ended⟩

theorem Awake.near {D : Reg → Prop} (h : Awake decl hw u c) (h' : Near decl hw D u v c .many) : Awake decl hw v c :=
  ⟨h'.world, h.ours, h'.firm.on h.started, h'.ended.trans h.ended⟩

/-- An instruction that shows nothing. -/
theorem mute_act {i : Instr} {P : CSys → Prop} (hu : Awake decl hw u c) (hi : code.instr (u.ctl c).pc = some i)
    (h : ∃ l, ∀ d tl, Exec hw u.ref c ((u.ctl c).atJoin code) d tl i none l)
    (h0 : shown u.ref (u.ctl c) none i c = [])
    (h' : ∀ w, Acts code hw u i [] w c → P w) : Mute code decl hw c u P := by
  obtain ⟨l, h⟩ := h
  obtain ⟨d, b, cell, w, rd, v, h1, h2, h3, _, h4⟩ := act_any (r := fun _ => none) hu hi h
  have h2 := h2 id
  rw [h0] at h2
  exact ⟨_, v, .step h1 hi h2 h4 h3 h0 (.refl v), h' v h2⟩

/-- An instruction that writes the low bits of `x` into number register `r` and does nothing else. -/
theorem mute_set {i : Instr} {r : Reg} {x : Nat} (hu : Awake decl hw u c)
    (hi : code.instr (u.ctl c).pc = some i)
    (h : ∃ l, ∀ d tl, Exec hw u.ref c ((u.ctl c).atJoin code) d tl i none l)
    (h0 : shown u.ref (u.ctl c) none i c = [])
    (hx : ∀ d tl z m, Exec hw u.ref c ((u.ctl c).atJoin code) d tl i z m →
      z = none ∧ ∃ lb, m = (((u.ctl c).atJoin code).set r x lb).next) :
    Mute code decl hw c u fun w => Near decl hw (· = r) u w c .many ∧ (w.ctl c).pc = (u.ctl c).pc + 1 ∧
      (w.ctl c).reg r = x % wordBound := by
  refine mute_act hu hi h h0 fun w ha => ?_
  obtain ⟨d, tl, z, rd, h1, h2, h3, _⟩ := ha
  obtain ⟨rfl, lb, h4⟩ := hx d tl z _ h1
  exact near_set hu.world (Kept.refl _) (.refl _) rfl h2 h4

theorem mute_expr (ho : decl.outside c = false) (hn : Names ρ t W) (e : KExpr) :
    ∀ {dst tmp : Reg} {a : Nat} {u : CSys},
    AllAt (Has code) a (e.instrs ρ dst tmp) → (∀ r ∈ e.regs, r ∈ W) → t ≤ tmp → Carries decl hw ρ W R u c .many →
    (u.ctl c).pc = a → Mute code decl hw c u fun w => Near decl hw (fun q => q = dst ∨ tmp ≤ q) u w c .many ∧
      (w.ctl c).pc = a + e.size ∧ (w.ctl c).reg dst = e.val R := by
  have arith : ∀ {o : ArithOp} {r a b : Reg} {u : CSys}, Carries decl hw ρ W R u c .many →
      code.instr (u.ctl c).pc = some (.arith o r a b) → Mute code decl hw c u fun w =>
        Near decl hw (· = r) u w c .many ∧
        (w.ctl c).pc = (u.ctl c).pc + 1 ∧ (w.ctl c).reg r = o.eval ((u.ctl c).reg a) ((u.ctl c).reg b) % wordBound :=
    fun {o r a b u} hu hi => mute_set (hu.awake ho) hi ⟨_, fun _ _ => .arith o r a b⟩ rfl fun d tl z m h => by
      cases h
      exact ⟨rfl, _, rfl⟩
  induction e with
  | lit n =>
    intro dst tmp a u hl _ _ hu hp
    refine (mute_set (i := .const dst n) (hu.awake ho) (by rw [hp]; exact hl.1)
      ⟨_, fun _ _ => .const dst n⟩ rfl fun d tl z m h => by cases h; exact ⟨rfl, _, rfl⟩).mono fun w h => ?_
    exact ⟨h.1.weaken fun _ => .inl, by rw [h.2.1, hp]; rfl, h.2.2⟩
  | reg r =>
    intro dst tmp a u hl hr _ hu hp
    refine (arith hu (by rw [hp]; exact hl.1)).mono fun w h => ⟨h.1.weaken fun _ => .inl, by rw [h.2.1, hp]; rfl, ?_⟩
    rw [h.2.2, hu.num r (hr r (List.mem_singleton.mpr rfl))]
    show Nat.lor _ _ % _ = _
    rw [lor_self, Nat.mod_eq_of_lt (hu.word r)]
    rfl
  | bin o x y ihx ihy =>
    intro dst tmp a u hl hr ht hu hp
    obtain ⟨hl, h3⟩ := AllAt.append.mp hl
    obtain ⟨h1, h2⟩ := AllAt.append.mp hl
    rw [length_instrs] at h2
    rw [List.length_append, length_instrs, length_instrs] at h3
    have hb : ∀ q, q = tmp ∨ tmp + 2 ≤ q → tmp ≤ q := fun q hq => hq.elim (fun h => Nat.le_of_eq h.symm) fun h =>
      Nat.le_trans (Nat.le_add_right _ 2) h
    have hb' : ∀ q, q = tmp + 1 ∨ tmp + 2 ≤ q → tmp ≤ q := fun q hq => hq.elim
      (fun h => h ▸ Nat.le_add_right _ 1) fun h => Nat.le_trans (Nat.le_add_right _ 2) h
    have ht' := Nat.le_trans ht (Nat.le_add_right _ 2)
    refine (ihx h1 (fun r h => hr r (List.mem_append_left _ h)) ht' hu hp).trans fun w1 hw1 => ?_
    have hu1 := hu.near hn hw1.1 fun q hq => Nat.le_trans ht (hb q hq)
    refine (ihy h2 (fun r h => hr r (List.mem_append_right _ h)) ht' hu1 hw1.2.1).trans fun w2 hw2 => ?_
    have hu2 := hu1.near hn hw2.1 fun q hq => Nat.le_trans ht (hb' q hq)
    refine (arith hu2 (by rw [hw2.2.1, Nat.add_assoc]; exact h3.1)).mono fun w3 hw3 => ?_
    have h4 : (w2.ctl c).reg tmp = x.val R := (hw2.1.reg _ fun hq => hq.elim (fun h => Nat.succ_ne_self tmp h.symm)
      fun h => Nat.not_succ_le_self tmp (Nat.le_trans (Nat.le_succ _) h)).trans hw1.2.2
    refine ⟨((hw1.1.trans hw2.1 hb hb').trans hw3.1 (fun _ => .inr) fun _ => .inl), ?_, ?_⟩
    · rw [hw3.2.1, hw2.2.1]
      show _ = a + (x.size + y.size + 1)
      rw [Nat.add_assoc, Nat.add_assoc]
      rfl
    · rw [hw3.2.2, h4, hw2.2.2]
      rfl

theorem mute_jump {q : Nat} (hu : Awake decl hw u c) (hi : code.instr (u.ctl c).pc = some (.jump q)) :
    Mute code decl hw c u fun w => Near decl hw (fun _ => False) u w c .many ∧ (w.ctl c).pc = q := by
  refine mute_act (i := .jump q) hu hi ⟨_, fun _ _ => .jump q⟩ rfl fun w ⟨d, tl, r, rd, h1, h2, h3⟩ => ?_
  generalize hl : w.ctl c = l at h1
  cases h1
  refine ⟨near_next hu.world (Kept.refl _) (.refl _) rfl h2 ?_ ?_ ?_, rfl⟩ <;> (rw [hl]; rfl)

/-- The beginning of an `if` or `while`: a branch into the block and a jump over it. -/
theorem mute_open {a q r : Nat} (ho : decl.outside c = false) (hu : Carries decl hw ρ W R u c .many) (hr : r ∈ W)
    (hp : (u.ctl c).pc = a) (h1 : code.instr a = some (.branch (ρ r) (a + 2)))
    (h2 : code.instr (a + 1) = some (.jump q)) :
    Mute code decl hw c u fun w => Near decl hw (fun _ => False) u w c .many ∧
      (w.ctl c).pc = if R.num r = 0 then q else a + 2 := by
  have hreg := hu.num r hr
  have hb : Mute code decl hw c u fun w => Near decl hw (fun _ => False) u w c .many ∧
      (w.ctl c).pc = if R.num r = 0 then a + 1 else a + 2 := by
    refine mute_act (i := .branch (ρ r) (a + 2)) (hu.awake ho) (by rw [hp]; exact h1) ?_ rfl
      fun w ⟨d, tl, o, rd, h1, h2, h3⟩ => ?_
    · by_cases h : R.num r = 0
      · exact ⟨_, fun _ _ => .branchNext _ _ (hreg.trans h)⟩
      · exact ⟨_, fun _ _ => .branchTaken _ _ fun h' => h (hreg.symm.trans h')⟩
    · generalize hl : w.ctl c = l at h1
      cases h1 with
      | branchTaken _ _ hne =>
        refine ⟨near_next hu.world (Kept.refl _) (.refl _) rfl h2 (by rw [hl]; rfl) (by rw [hl]; rfl)
          (by rw [hl]; rfl), ?_⟩
        rw [if_neg fun h => hne (hreg.trans h)]
        rfl
      | branchNext _ _ hz =>
        refine ⟨near_next hu.world (Kept.refl _) (.refl _) rfl h2 (by rw [hl]; rfl) (by rw [hl]; rfl)
          (by rw [hl]; rfl), ?_⟩
        rw [if_pos (hreg.symm.trans hz)]
        exact congrArg (· + 1) hp
  by_cases h : R.num r = 0
  · rw [if_pos h] at hb ⊢
    refine hb.trans fun w hw => ?_
    exact (mute_jump ((hu.awake ho).near hw.1) (by rw [hw.2]; exact h2)).mono fun x hx =>
      ⟨hw.1.trans hx.1 (fun _ => id) fun _ => id, hx.2⟩
  · rw [if_neg h] at hb ⊢
    exact hb

/-- Over jumps nothing changes but the address. -/
theorem mute_hops {p q : Nat} (h : Hops code p q) : ∀ {a : CSys}, Awake decl hw a c → (a.ctl c).pc = p →
    Mute code decl hw c a fun w => Near decl hw (fun _ => False) a w c .many ∧ (w.ctl c).pc = q := by
  induction h with
  | here => exact fun hu hp => .here ⟨.refl hu.world _, hp⟩
  | jump hj _ ih =>
    intro a hu hp
    exact (mute_jump hu (by rw [hp]; exact hj)).trans fun w hw =>
      (ih (hu.near hw.1) hw.2).mono fun y hy => ⟨hw.1.trans hy.1 (fun _ => id) fun _ => id, hy.2⟩

end Gabbro.Core.Lang.M0a.OnS.ByA
