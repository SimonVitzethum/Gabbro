module

public import Core.Lang.M0a.Machine
public import Core.Lang.M0a.Proofs.Keep.Quiet
public import Core.Lang.M0a.Proofs.Run.Lock.Gifts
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
def Filled (s : State) (b : Loc) (ws : List Nat) (me : Ctx := 0) : Prop :=
  ∃ x, Mine s b x me ∧ x.size = ws.length ∧ ∀ i w, ws[i]? = some w → s.word (b + i) = w

/-- Context `me` holds the handle, which is one for writing, and it is that of the cell at its address. -/
structure Grip (s : State) (cap : Cap) (me : Ctx := 0) : Prop where
  held : cap ∈ s.held me
  write : cap.write = true
  gen : ∀ x, Mine s cap.loc x me → cap.gen = x.gen

theorem Firm.grip {me : Ctx} {s t : State} {cap : Cap} (h : Firm s t me) (hg : Grip s cap me) : Grip t cap me :=
  ⟨h.held _ hg.held, hg.write, fun x hx => hg.gen x (h.mine _ x hx)⟩

/-- What context `me` knows of the locks and their places, by the registers `R` of the text and the handles `cap`. -/
structure Latched (ρ : Nat → Reg) (W : List Nat) (R : Regs) (s : State) (cap : Reg → Cap) (me : Ctx) : Prop where
  /-- A register that names the place of a lock has the handle of it. -/
  key : ∀ l, R.key l = true → l ∈ W ∧ cap (ρ l) ∈ s.held me ∧ (cap (ρ l)).write = true ∧
    ∃ x, LockPlace s l (cap (ρ l)).loc x ∧ (cap (ρ l)).gen = x.gen
  /-- Context 0, which makes the places, knows of each. -/
  none : me = 0 → ∀ l, R.key l = false → ∀ b x, ¬ LockPlace s l b x
  mine : ∀ l r, s.locks l = some (me, r) ↔ R.mine l = some r
  /-- A register with the array of the place of a lock is the one that names it. -/
  tied : ∀ a ∈ W, R.arr a ≠ .none → ∀ l x, LockPlace s l (cap (ρ a)).loc x → l = a ∧ R.key a = true
  on : s.started me = true
  /-- The context has the handles it was given, in their order. Context 0 is given none. -/
  gifts : R.given ≠ [] → me ≠ 0 ∧ Gifted R.given s me

/-- What the context knows of the locks stays true as long as no step of its own changes it. -/
theorem Latched.firm {ρ : Nat → Reg} {W : List Nat} {R S : Regs} {s t : State} {cap cap' : Reg → Cap} {me : Ctx}
    (h : Latched ρ W R s cap me) (hf : Firm s t me) (hkp : Kept s t me) (he : s.ended me = false)
    (hc : cap' = cap) (hw : ∀ a ∈ W, R.arr a ≠ .none → ∃ x, Mine s (cap (ρ a)).loc x me)
    (hk : S.key = R.key := by rfl) (hm : S.mine = R.mine := by rfl) (hg : S.given = R.given := by rfl)
      (ha : ∀ a, S.arr a ≠ .none → R.arr a ≠ .none := by
      exact fun _ => id) : Latched ρ W S t cap' me := by
  subst hc
  refine ⟨fun l hl => ?_, fun h0 l hl b x hx => ?_, fun l r => by rw [hf.locks, hm]; exact h.mine l r,
    fun a haw har l x hx => ?_, hf.on h.on, fun hne => ?_⟩
  · obtain ⟨h1, h2, h3, x, h4, h5⟩ := h.key l (hk ▸ hl)
    exact ⟨h1, hf.held _ h2, h3, x, hf.stay h.on he _ _ _ h4, h5⟩
  · exact h.none h0 l (hk ▸ hl) b x (hf.none h0 _ _ _ hx)
  · obtain ⟨y, hy⟩ := hw a haw (ha a har)
    obtain ⟨h1, _, h2⟩ := hkp _ _ hy
    have := hx.1.symm.trans h1.1
    cases this
    rw [hk]
    exact h.tied a haw (ha a har) l x ⟨hy.1, hy.2.1, h2.symm.trans hx.2.2⟩
  · rw [hg] at hne ⊢
    obtain ⟨h1, h2⟩ := h.gifts hne
    exact ⟨h1, h2.mono (hf.hand.2 h1) (fun c hc => hc.kept hkp) fun l c ⟨g1, x, g2, g3⟩ =>
      ⟨g1, x, hf.stay h.on he _ _ _ g2, g3⟩⟩

/-- The state of machine A holds the registers `R` of the text. -/
structure Carries (decl : Decl) (hw : Hw) (ρ : Nat → Reg) (W : List Nat) (R : Regs) (u : CSys)
    (me : Ctx := 0) (mo : Crowd := .alone) : Prop where
  world : World decl hw.pageWords u.ref mo
  ended : u.ref.ended me = false
  num : ∀ r ∈ W, (u.ctl me).reg (ρ r) = R.num r
  word : ∀ r, R.num r < wordBound
  msg : ∀ r ∈ W, ((u.ctl me).msg (ρ r)).map Msg.payload = R.msg r
  arr : ∀ a ∈ W, ∀ ws, R.arr a = some ws → Filled u.ref ((u.ctl me).cap (ρ a)).loc ws me
  apart : ∀ a ∈ W, ∀ b ∈ W, a ≠ b → R.arr a ≠ none → R.arr b ≠ none →
    ((u.ctl me).cap (ρ a)).loc ≠ ((u.ctl me).cap (ρ b)).loc
  grip : ∀ a ∈ W, R.arr a ≠ none → Grip u.ref ((u.ctl me).cap (ρ a)) me
  locks : mo = .many → Latched ρ W R u.ref (u.ctl me).cap me

variable {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {R : Regs} {u v : CSys}
  {me : Ctx} {mo : Crowd}

theorem Kept.filled {s t : State} {b : Loc} {ws : List Nat} (h : Kept s t me)
    (ha : Filled s b ws me) : Filled t b ws me := by
  obtain ⟨x, h1, h2, h3⟩ := ha
  obtain ⟨h4, h5, _⟩ := h b x h1
  exact ⟨x, h4, h2, fun i w hw => (h5 i (by rw [h2]; exact (List.getElem?_eq_some_iff.mp hw).1)).trans (h3 i w hw)⟩

theorem Carries.owned (h : Carries decl hw ρ W R u me mo) (a : Nat) (ha : a ∈ W) (hr : R.arr a ≠ none) :
    ∃ x, Mine u.ref ((u.ctl me).cap (ρ a)).loc x me :=
  let ⟨ws, hws⟩ := Option.ne_none_iff_exists'.mp hr
  let ⟨x, hx, _⟩ := h.arr a ha ws hws
  ⟨x, hx⟩

/-- What the program relies on is unchanged. -/
theorem Carries.near {D : Reg → Prop} (hn : Names ρ t W) (h : Carries decl hw ρ W R u me mo)
    (h' : Near decl hw D u v me mo)
    (hd : ∀ q, D q → t ≤ q) : Carries decl hw ρ W R v me mo where
  world := h'.world
  ended := h'.ended.trans h.ended
  num r hr := (h'.reg _ fun hq => Nat.not_lt.mpr (hd _ hq) (hn.low r hr)).trans (h.num r hr)
  word := h.word
  msg r hr := by rw [h'.msg]; exact h.msg r hr
  arr a ha ws he := by rw [h'.cap]; exact h'.kept.filled (h.arr a ha ws he)
  apart a ha b hb := by rw [h'.cap]; exact h.apart a ha b hb
  grip a ha hr := by rw [h'.cap]; exact h'.firm.grip (h.grip a ha hr)
  locks hm := (h.locks hm).firm h'.firm h'.kept h.ended h'.cap h.owned

/-- A number register of the text is written. -/
theorem Carries.set {D : Reg → Prop} (hn : Names ρ t W) (h : Carries decl hw ρ W R u me mo)
    (h' : Near decl hw D u v me mo) {r x : Nat}
    (hr : r ∈ W) (hd : ∀ q, D q → q = ρ r ∨ t ≤ q) (hx : (v.ctl me).reg (ρ r) = x % wordBound) :
    Carries decl hw ρ W (R.set r x) v me mo where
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
  locks hm := (h.locks hm).firm h'.firm h'.kept h.ended h'.cap h.owned

/-- Time passes. -/
theorem tick_world {pw d : Nat} {rd : Bool} {s : State} (h : World decl pw s mo) :
    World decl pw (Step.apply s (.tick me d rd)) mo ∧ Kept s (Step.apply s (.tick me d rd)) me :=
  charge_world (t := Step.apply s (.tick me d rd)) h rfl rfl rfl rfl rfl rfl rfl rfl

theorem Firm.of_tick {s t : State} {d : Nat} {rd : Bool} (h : t = Step.apply s (.tick me d rd)) : Firm s t me := by
  rw [h]
  exact .same rfl rfl rfl

/-- An instruction that writes number register `r` and leaves the memory alone. -/
theorem near_set {s : State} {r : Reg} {x lb d : Nat} {rd : Bool} (h : World decl hw.pageWords s mo)
    (hk : Kept u.ref s me) (hf : Firm u.ref s me)
    (he : s.ended = u.ref.ended) (hv : v.ref = Step.apply s (.tick me d rd))
    (hl : v.ctl me = (((u.ctl me).atJoin code).set r x lb).next) :
    Near decl hw (· = r) u v me mo ∧ (v.ctl me).pc = (u.ctl me).pc + 1 ∧ (v.ctl me).reg r = x % wordBound := by
  obtain ⟨h1, h2⟩ := tick_world (d := d) (rd := rd) h
  rw [← hv] at h1 h2
  refine ⟨⟨h1, by rw [hv]; exact congrFun he me, hk.trans h2, hf.trans (.of_tick hv), by rw [hl]; rfl,
      by rw [hl]; rfl, fun q hq => ?_⟩,
    by rw [hl]; rfl, ?_⟩
  · rw [hl]
    exact if_neg hq
  · rw [hl]
    exact if_pos rfl

/-- An instruction that writes no register and leaves the memory alone. -/
theorem near_next {s : State} {d : Nat} {rd : Bool} (h : World decl hw.pageWords s mo) (hk : Kept u.ref s me)
    (hf : Firm u.ref s me)
    (he : s.ended = u.ref.ended) (hv : v.ref = Step.apply s (.tick me d rd)) (h1 : (v.ctl me).cap = (u.ctl me).cap)
    (h2 : (v.ctl me).msg = (u.ctl me).msg) (h3 : (v.ctl me).reg = (u.ctl me).reg) :
    Near decl hw (fun _ => False) u v me mo := by
  obtain ⟨h4, h5⟩ := tick_world (d := d) (rd := rd) h
  rw [← hv] at h4 h5
  exact ⟨h4, by rw [hv]; exact congrFun he me, hk.trans h5, hf.trans (.of_tick hv), h1, h2, fun q _ => congrFun h3 q⟩

/-- An instruction that computes a number or goes on elsewhere, and can do no harm. -/
def Silent : Instr → Prop
  | .const .. | .arith .. | .jump _ | .branch .. => True
  | _ => False

/-- The program is at such an instruction. -/
def Idle (code : Code) (v : CSys) (me : Ctx := 0) : Prop := ∃ i, code.instr (v.ctl me).pc = some i ∧ Silent i

/-- From `u` context `me` goes to a state with `P` and shows nothing on the way, where `M` holds; where the program is
    context 0 alone and the outside does nothing, the cells, the questions and the answers stay the same. -/
def Thru (code : Code) (decl : Decl) (hw : Hw) (M : CSys → Prop) (u : CSys) (P : CSys → Prop)
    (me : Ctx := 0) (mo : Crowd := .alone) : Prop :=
  (me = 0 → mo = .alone → ∃ m w, Plays code decl hw m u [] w ∧ (w.ref.cells = u.ref.cells ∧
      w.ref.received = u.ref.received ∧ w.ref.askedBy = u.ref.askedBy) ∧ P w) ∧
    ∀ n tr v, Walk code decl hw me mo n u tr v → (tr = [] ∧ v.ref.ended me = false ∧ M v) ∨
      ∃ m w, m < n ∧ Walk code decl hw me mo m w tr v ∧ P w

theorem Thru.trans {M P Q : CSys → Prop} (h : Thru code decl hw M u P me mo)
    (h' : ∀ w, P w → Thru code decl hw M w Q me mo) :
    Thru code decl hw M u Q me mo := by
  constructor
  · intro h0 h0'
    obtain ⟨m, w, h1, hs, h2⟩ := h.1 h0 h0'
    obtain ⟨m', w', h3, hs', h4⟩ := (h' w h2).1 h0 h0'
    obtain ⟨k, h5⟩ := h1.trans h3
    exact ⟨k, w', h5, ⟨hs'.1.trans hs.1, hs'.2.1.trans hs.2.1, hs'.2.2.trans hs.2.2⟩, h4⟩
  · intro n tr v hg
    rcases h.2 n tr v hg with h1 | ⟨m, w, h1, h2, h3⟩
    · exact .inl h1
    · rcases (h' w h3).2 m tr v h2 with h4 | ⟨m', w', h4, h5, h6⟩
      · exact .inl h4
      · exact .inr ⟨m', w', Nat.lt_trans h4 h1, h5, h6⟩

theorem Thru.mono {M P Q : CSys → Prop} (h : Thru code decl hw M u P me mo) (h' : ∀ w, P w → Q w) :
    Thru code decl hw M u Q me mo := by
  obtain ⟨h1, h3⟩ := h
  refine ⟨fun h0 h0' => (h1 h0 h0').imp fun m ⟨w, h1, hs, h2⟩ => ⟨w, h1, hs, h' w h2⟩, fun n tr v hg => ?_⟩
  rcases h3 n tr v hg with h | ⟨m, w, h4, h5, h6⟩
  · exact .inl h
  · exact .inr ⟨m, w, h4, h5, h' w h6⟩

/-- An instruction that shows nothing. -/
theorem thru_act {i : Instr} {M P : CSys → Prop} (hM : ∀ v, Near decl hw
    (fun _ => False) u v me mo → Idle code v me → M v)
    (hq : Silent i) (hc : Calm decl hw) (hu : World decl hw.pageWords u.ref mo)
    (he : u.ref.ended me = false) (hi : code.instr (u.ctl me).pc = some i)
    (h : ∃ l, ∀ d tl, Exec hw u.ref me ((u.ctl me).atJoin code) d tl i none l)
    (h' : ∀ u' tr w, Near decl hw (fun _ => False) u u' me mo → (u'.ctl me).pc =
        (u.ctl me).pc → Acts code hw u' i tr w me →
      tr = [] ∧ P w) : Thru code decl hw M u P me mo := by
  constructor
  · rintro rfl rfl
    obtain ⟨l, h⟩ := h
    obtain ⟨v, d, rd, h1, h1', h2, hv⟩ := act_step (r := fun _ => none) hc hu he hi h
    obtain ⟨h3, h4⟩ := h' u _ v (Near.refl hu _) rfl h2
    exact ⟨1, v, by rw [h3] at h1 h1'; exact ⟨h1, h1'⟩, ⟨by rw [hv]; rfl, by rw [hv]; rfl, by rw [hv]; rfl⟩, h4⟩
  · intro n tr v hg
    rcases first_act hg hu hi with ⟨h1, h2, h3⟩ | ⟨u', w, t, t', n', h1, h2, h3, h4, h5, h6⟩
    · exact .inl ⟨h1, h2.ended.trans he, hM v h2 ⟨i, by rw [h3]; exact hi, hq⟩⟩
    · obtain ⟨h7, h8⟩ := h' u' t w h2 h3 h4
      rw [h6, h7, List.nil_append]
      exact .inr ⟨n', w, h1, h5, h8⟩

end Gabbro.Core.Lang.M0a
