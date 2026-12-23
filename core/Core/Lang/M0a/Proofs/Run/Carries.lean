module

public import Core.Lang.M0a.Machine
public import Core.Lang.M0a.Proofs.Keep.Quiet
public import Core.Lang.M0a.Proofs.Run.Goes

/-
  The registers of the text and the state of machine A: each number in its machine register, each message with its
  answer, and behind each handle a cell of its own with the words of its array.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The registers `W` of the text have machine registers of their own, below the intermediate ones. -/
structure Names (ρ : Nat → Reg) (t : Reg) (W : List Nat) : Prop where
  inj : ∀ a ∈ W, ∀ b ∈ W, ρ a = ρ b → a = b
  low : ∀ a ∈ W, ρ a < t

/-- The cell at `b` is one of the program with the words `ws`. -/
def Filled (s : State) (b : Loc) (ws : List Nat) : Prop :=
  ∃ x, Mine s b x ∧ x.size = ws.length ∧ ∀ i w, ws[i]? = some w → s.word (b + i) = w

/-- Context 0 holds the handle, which is one for writing, and it is that of the cell at its address. -/
structure Grip (s : State) (cap : Cap) : Prop where
  held : cap ∈ s.held 0
  write : cap.write = true
  gen : ∀ x, Mine s cap.loc x → cap.gen = x.gen

theorem Firm.grip {s t : State} {cap : Cap} (h : Firm s t) (hg : Grip s cap) : Grip t cap :=
  ⟨h.held _ hg.held, hg.write, fun x hx => hg.gen x (h.mine _ x hx)⟩

/-- The state of machine A holds the registers `R` of the text. -/
structure Carries (decl : Decl) (hw : Hw) (ρ : Nat → Reg) (W : List Nat) (R : Regs) (u : CSys) : Prop where
  world : World decl hw.pageWords u.ref
  ended : u.ref.ended 0 = false
  num : ∀ r ∈ W, (u.ctl 0).reg (ρ r) = R.num r
  word : ∀ r, R.num r < wordBound
  msg : ∀ r ∈ W, ((u.ctl 0).msg (ρ r)).map Msg.payload = R.msg r
  arr : ∀ a ∈ W, ∀ ws, R.arr a = some ws → Filled u.ref ((u.ctl 0).cap (ρ a)).loc ws
  apart : ∀ a ∈ W, ∀ b ∈ W, a ≠ b → R.arr a ≠ none → R.arr b ≠ none →
    ((u.ctl 0).cap (ρ a)).loc ≠ ((u.ctl 0).cap (ρ b)).loc
  grip : ∀ a ∈ W, R.arr a ≠ none → Grip u.ref ((u.ctl 0).cap (ρ a))

variable {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {R : Regs} {u v : CSys}

theorem Kept.filled {s t : State} {b : Loc} {ws : List Nat} (h : Kept s t) (ha : Filled s b ws) : Filled t b ws := by
  obtain ⟨x, h1, h2, h3⟩ := ha
  obtain ⟨h4, h5⟩ := h b x h1
  exact ⟨x, h4, h2, fun i w hw => (h5 i (by rw [h2]; exact (List.getElem?_eq_some_iff.mp hw).1)).trans (h3 i w hw)⟩

/-- What the program relies on is unchanged. -/
theorem Carries.near {D : Reg → Prop} (hn : Names ρ t W) (h : Carries decl hw ρ W R u) (h' : Near decl hw D u v)
    (hd : ∀ q, D q → t ≤ q) : Carries decl hw ρ W R v where
  world := h'.world
  ended := h'.ended.trans h.ended
  num r hr := (h'.reg _ fun hq => Nat.not_lt.mpr (hd _ hq) (hn.low r hr)).trans (h.num r hr)
  word := h.word
  msg r hr := by rw [h'.msg]; exact h.msg r hr
  arr a ha ws he := by rw [h'.cap]; exact h'.kept.filled (h.arr a ha ws he)
  apart a ha b hb := by rw [h'.cap]; exact h.apart a ha b hb
  grip a ha hr := by rw [h'.cap]; exact h'.firm.grip (h.grip a ha hr)

/-- A number register of the text is written. -/
theorem Carries.set {D : Reg → Prop} (hn : Names ρ t W) (h : Carries decl hw ρ W R u)
    (h' : Near decl hw D u v) {r x : Nat}
    (hr : r ∈ W) (hd : ∀ q, D q → q = ρ r ∨ t ≤ q) (hx : (v.ctl 0).reg (ρ r) = x % wordBound) :
    Carries decl hw ρ W (R.set r x) v where
  world := h'.world
  ended := h'.ended.trans h.ended
  num s hs := by
    rw [Regs.set]
    show _ = upd R.num r (x % wordBound) s
    rw [upd]
    split
    · rename_i he
      rw [he]
      exact hx
    · rename_i he
      refine (h'.reg _ fun hq => ?_).trans (h.num s hs)
      rcases hd _ hq with hq | hq
      · exact he (hn.inj s hs r hr hq)
      · exact Nat.not_lt.mpr hq (hn.low s hs)
  word s := by
    show upd R.num r (x % wordBound) s < _
    rw [upd]
    split
    · exact Nat.mod_lt _ word_pos
    · exact h.word s
  msg r hr := by rw [h'.msg]; exact h.msg r hr
  arr a ha ws he := by rw [h'.cap]; exact h'.kept.filled (h.arr a ha ws he)
  apart a ha b hb := by rw [h'.cap]; exact h.apart a ha b hb
  grip a ha hr := by rw [h'.cap]; exact h'.firm.grip (h.grip a ha hr)

/-- Time passes. -/
theorem tick_world {pw d : Nat} {rd : Bool} {s : State} (h : World decl pw s) :
    World decl pw (Step.apply s (.tick 0 d rd)) ∧ Kept s (Step.apply s (.tick 0 d rd)) :=
  charge_world h rfl rfl rfl rfl rfl rfl rfl rfl

theorem Firm.of_tick {s t : State} {d : Nat} {rd : Bool} (h : t = Step.apply s (.tick 0 d rd)) : Firm s t := by
  rw [h]
  exact .same rfl rfl rfl

/-- An instruction that writes number register `r` and leaves the memory alone. -/
theorem near_set {s : State} {r : Reg} {x lb d : Nat} {rd : Bool} (h : World decl hw.pageWords s)
    (hk : Kept u.ref s) (hf : Firm u.ref s)
    (he : s.ended = u.ref.ended) (hv : v.ref = Step.apply s (.tick 0 d rd))
    (hl : v.ctl 0 = (((u.ctl 0).atJoin code).set r x lb).next) :
    Near decl hw (· = r) u v ∧ (v.ctl 0).pc = (u.ctl 0).pc + 1 ∧ (v.ctl 0).reg r = x % wordBound := by
  obtain ⟨h1, h2⟩ := tick_world (d := d) (rd := rd) h
  rw [← hv] at h1 h2
  refine ⟨⟨h1, by rw [hv]; exact congrFun he 0, hk.trans h2, hf.trans (.of_tick hv), by rw [hl]; rfl,
      by rw [hl]; rfl, fun q hq => ?_⟩,
    by rw [hl]; rfl, ?_⟩
  · rw [hl]
    exact if_neg hq
  · rw [hl]
    exact if_pos rfl

/-- An instruction that writes no register and leaves the memory alone. -/
theorem near_next {s : State} {d : Nat} {rd : Bool} (h : World decl hw.pageWords s) (hk : Kept u.ref s)
    (hf : Firm u.ref s)
    (he : s.ended = u.ref.ended) (hv : v.ref = Step.apply s (.tick 0 d rd)) (h1 : (v.ctl 0).cap = (u.ctl 0).cap)
    (h2 : (v.ctl 0).msg = (u.ctl 0).msg) (h3 : (v.ctl 0).reg = (u.ctl 0).reg) :
    Near decl hw (fun _ => False) u v := by
  obtain ⟨h4, h5⟩ := tick_world (d := d) (rd := rd) h
  rw [← hv] at h4 h5
  exact ⟨h4, by rw [hv]; exact congrFun he 0, hk.trans h5, hf.trans (.of_tick hv), h1, h2, fun q _ => congrFun h3 q⟩

/-- An instruction that computes a number or goes on elsewhere, and can do no harm. -/
def Silent : Instr → Prop
  | .const .. | .arith .. | .jump _ | .branch .. => True
  | _ => False

/-- The program is at such an instruction. -/
def Idle (code : Code) (v : CSys) : Prop := ∃ i, code.instr (v.ctl 0).pc = some i ∧ Silent i

/-- From `u` the program goes to a state with `P` and shows nothing on the way, where `M` holds; where the outside does
    nothing, the cells and the answers stay the same. -/
def Thru (code : Code) (decl : Decl) (hw : Hw) (M : CSys → Prop) (u : CSys) (P : CSys → Prop) : Prop :=
  (∃ m w, Plays code decl hw m u [] w ∧ (w.ref.cells = u.ref.cells ∧ w.ref.received = u.ref.received) ∧ P w) ∧
    ∀ n tr v, Goes code decl hw n u tr v → (tr = [] ∧ v.ref.ended 0 = false ∧ M v) ∨
      ∃ m w, m < n ∧ Goes code decl hw m w tr v ∧ P w

theorem Thru.trans {M P Q : CSys → Prop} (h : Thru code decl hw M u P) (h' : ∀ w, P w → Thru code decl hw M w Q) :
    Thru code decl hw M u Q := by
  constructor
  · obtain ⟨m, w, h1, hs, h2⟩ := h.1
    obtain ⟨m', w', h3, hs', h4⟩ := (h' w h2).1
    obtain ⟨k, h5⟩ := h1.trans h3
    exact ⟨k, w', h5, ⟨hs'.1.trans hs.1, hs'.2.trans hs.2⟩, h4⟩
  · intro n tr v hg
    rcases h.2 n tr v hg with h1 | ⟨m, w, h1, h2, h3⟩
    · exact .inl h1
    · rcases (h' w h3).2 m tr v h2 with h4 | ⟨m', w', h4, h5, h6⟩
      · exact .inl h4
      · exact .inr ⟨m', w', Nat.lt_trans h4 h1, h5, h6⟩

theorem Thru.mono {M P Q : CSys → Prop} (h : Thru code decl hw M u P) (h' : ∀ w, P w → Q w) :
    Thru code decl hw M u Q := by
  obtain ⟨⟨m, w, h1, hs, h2⟩, h3⟩ := h
  refine ⟨⟨m, w, h1, hs, h' w h2⟩, fun n tr v hg => ?_⟩
  rcases h3 n tr v hg with h | ⟨m, w, h4, h5, h6⟩
  · exact .inl h
  · exact .inr ⟨m, w, h4, h5, h' w h6⟩

/-- An instruction that shows nothing. -/
theorem thru_act {i : Instr} {M P : CSys → Prop} (hM : ∀ v, Near decl hw (fun _ => False) u v → Idle code v → M v)
    (hq : Silent i) (hc : Calm decl hw) (hu : World decl hw.pageWords u.ref)
    (he : u.ref.ended 0 = false) (hi : code.instr (u.ctl 0).pc = some i)
    (h : ∃ l, ∀ d tl, Exec hw u.ref 0 ((u.ctl 0).atJoin code) d tl i none l)
    (h' : ∀ u' tr w, Near decl hw (fun _ => False) u u' → (u'.ctl 0).pc = (u.ctl 0).pc → Acts code hw u' i tr w →
      tr = [] ∧ P w) : Thru code decl hw M u P := by
  constructor
  · obtain ⟨l, h⟩ := h
    obtain ⟨v, d, rd, h1, h1', h2, hv⟩ := act_step (r := fun _ => none) hc hu he hi h
    obtain ⟨h3, h4⟩ := h' u _ v (Near.refl hu _) rfl h2
    exact ⟨1, v, by rw [h3] at h1 h1'; exact ⟨h1, h1'⟩, ⟨by rw [hv]; rfl, by rw [hv]; rfl⟩, h4⟩
  · intro n tr v hg
    rcases first_act hc hg hu hi with ⟨h1, h2, h3⟩ | ⟨u', w, t, t', n', h1, h2, h3, h4, h5, h6⟩
    · exact .inl ⟨h1, h2.ended.trans he, hM v h2 ⟨i, by rw [h3]; exact hi, hq⟩⟩
    · obtain ⟨h7, h8⟩ := h' u' t w h2 h3 h4
      rw [h6, h7, List.nil_append]
      exact .inr ⟨n', w, h1, h5, h8⟩

end Gabbro.Core.Lang.M0a
