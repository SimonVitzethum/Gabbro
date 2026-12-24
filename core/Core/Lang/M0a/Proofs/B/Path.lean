module

public import Core.Lang.M0a.Proofs.Decls.Forms
public import Core.Lang.M0a.Proofs.B.Spot
public import Core.Lang.M0a.Proofs.Run.Program

/-
  A machine of registers alone: what the instructions of a text do to them, with the words of an array standing behind
  its handle. It belongs to neither machine of the trusted base; what it does follows the lines of the text.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- A line of a thin form over other registers. -/
def Extra.ren (ρ : Nat → Reg) : Extra → Extra
  | .spawn s c d => .spawn (ρ s) (ρ c) d
  | .join c => .join (ρ c)
  | .preempt c => .preempt (ρ c)
  | .lock l n => .lock l n
  | .unlock l => .unlock l
  | .loadO x a i o => .loadO (ρ x) (ρ a) (ρ i) o
  | .storeO a i v o => .storeO (ρ a) (ρ i) (ρ v) o
  | .swap x a i v o => .swap (ρ x) (ρ a) (ρ i) (ρ v) o
  | .fence o => .fence o
  | .grant a c => .grant (ρ a) (ρ c)
  | .grantBy a c g => .grantBy (ρ a) (ρ c) (ρ g)
  | .share a c => .share (ρ a) (ρ c)
  | .pick a i => .pick (ρ a) (ρ i)
  | .protect a => .protect (ρ a)
  | .revoke a => .revoke (ρ a)
  | .quarantine a => .quarantine (ρ a)
  | .allocP a s w l p => .allocP (ρ a) (ρ s) (ρ w) l p
  | .persist a => .persist (ρ a)
  | .allocL a s w l k p => .allocL (ρ a) (ρ s) (ρ w) l k p
  | .sendL z v l c => .sendL (ρ z) (ρ v) l c
  | .sendR z v l c => .sendR (ρ z) (ρ v) l c
  | .sendBy z v l c g => .sendBy (ρ z) (ρ v) l c (ρ g)
  | .ctEq x a b => .ctEq (ρ x) (ρ a) (ρ b)
  | .erase a => .erase (ρ a)
  | .mac x k v p => .mac (ρ x) (ρ k) (ρ v) p
  | .hash x a b => .hash (ρ x) (ρ a) (ρ b)
  | .seal k n p => .seal (ρ k) (ρ n) p
  | .wrap k a => .wrap (ρ k) (ρ a)
  | .mark n => .mark n
  | .require n => .require n
  | .switchDomain d => .switchDomain d
  | .flushTiming => .flushTiming
  | .clock x => .clock (ρ x)

/-- An allocation of the first stage makes no place of a lock. -/
theorem unplaced {ρ : Nat → Reg} {a s w l k p : Nat} (hx : (Extra.allocL a s w l k p).on = true)
    (hf : InstrForm ((Extra.allocL a s w l k p).instr ρ)) : False := by
  obtain ⟨h1, h2, h3, _⟩ := hf
  subst h1 h2 h3
  cases hx

theorem Extra.breaks_ren {ρ : Nat → Reg} {x : Extra} {R M : Regs} (hx : x.on = true) (hm : M.mine = R.mine)
    (hk : ∀ l, R.key l = false ∧ M.key l = false) (hg : R.given = []) (hf : InstrForm (x.instr ρ)) :
    (x.ren ρ).Breaks M → x.Breaks R := by
  cases x with
  | lock l n => exact fun h => by rw [Extra.ren, Extra.Breaks, hm] at h; exact h
  | unlock l =>
    refine fun h => h.imp (fun h => ?_) fun h => absurd (hk l).2 (h none)
    rwa [hm] at h
  | allocL a s w l k p => exact (unplaced hx hf).elim
  | share a c => exact fun _ => (hk a).1
  | grant a c => exact fun _ => .inl (hk a).1
  | pick a i => exact fun _ => .inl (by rw [hg]; exact nofun)
  | _ => exact id

theorem Extra.on_ren (ρ : Nat → Reg) (x : Extra) : (x.ren ρ).on = x.on := by cases x <;> rfl

/-- An instruction line over other registers. -/
def Atom.ren (ρ : Nat → Reg) : Atom → Atom
  | .load x a i => .load (ρ x) (ρ a) (ρ i)
  | .store a i v => .store (ρ a) (ρ i) (ρ v)
  | .allocS a s w => .allocS (ρ a) (ρ s) (ρ w)
  | .free a => .free (ρ a)
  | .send z v c => .send (ρ z) (ρ v) c
  | .ask z => .ask (ρ z)
  | .take m p => .take (ρ m) (ρ p)
  | .present h m => .present (ρ h) (ρ m)
  | .payload x m => .payload (ρ x) (ρ m)
  | .assert r => .assert (ρ r)
  | .more x h => .more (x.ren ρ) ((x.on_ren ρ).trans h)
  | .stop => .stop

theorem Atom.instr_ren (ρ : Nat → Reg) (s : Atom) : (s.ren ρ).instr id = s.instr ρ := by
  cases s with
  | more x _ => cases x <;> rfl
  | _ => rfl

theorem Atom.instr_inj {s s' : Atom} (h : s.instr id = s'.instr id) : s = s' := by
  cases s with
  | more x on => rcases Extra.on_cases on with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩
      | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> cases
      s' with
    | more x' on' => rcases Extra.on_cases on' with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩
      | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
        cases h <;> rfl
    | _ => cases h <;> cases on
  | _ => cases s' with
    | more x' on' => rcases Extra.on_cases on' with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩
      | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
        (cases h; try cases on')
    | _ => cases h <;> rfl

/-- One instruction: address and registers before and after it, with its exchanges. -/
inductive Move (code : Code) : Nat × Regs → List Exchange → Nat × Regs → Prop where
  | const {a r v : Nat} {M : Regs} : code.instr a = some (.const r v) → Move code (a, M) [] (a + 1, M.set r v)
  | arith {a r x y : Nat} {o : ArithOp} {M : Regs} : code.instr a = some (.arith o r x y) →
      Move code (a, M) [] (a + 1, M.set r (o.eval (M.num x) (M.num y)))
  | jump {a q : Nat} {M : Regs} : code.instr a = some (.jump q) → Move code (a, M) [] (q, M)
  | branch {a r q : Nat} {M : Regs} : code.instr a = some (.branch r q) →
      Move code (a, M) [] (if M.num r = 0 then a + 1 else q, M)
  | atom {a : Nat} {s : Atom} {ev : List Exchange} {M N : Regs} : code.instr a = some (s.instr id) →
      s.Does M ev N → Move code (a, M) ev (a + 1, N)

/-- `n` instructions. -/
inductive Path (code : Code) : Nat → Nat × Regs → List Exchange → Nat × Regs → Prop where
  | refl (x : Nat × Regs) : Path code 0 x [] x
  | step {n : Nat} {x y z : Nat × Regs} {ev tr : List Exchange} :
      Move code x ev y → Path code n y tr z → Path code (n + 1) x (ev ++ tr) z

variable {code : Code} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {R : Regs} {M N : Regs} {x y z : Nat × Regs}
  {tr ev : List Exchange} {n : Nat}

theorem Path.snoc (h : Path code n x tr y) (h' : Move code y ev z) : Path code (n + 1) x (tr ++ ev) z := by
  induction h with
  | refl =>
    have := Path.step h' (.refl _)
    rwa [List.append_nil] at this
  | step h1 _ ih => rw [List.append_assoc]; exact .step h1 (ih h')

/-- The instruction is that of a line, not one of the moves between the lines. -/
def _root_.Gabbro.Core.Ref.Instr.isLine : Instr → Bool
  | .const .. | .arith .. | .jump _ | .branch .. => false
  | _ => true

theorem Atom.instr_isLine (s : Atom) (ρ : Nat → Reg) : (s.instr ρ).isLine = true := by
  cases s with
  | more x _ => cases x <;> rfl
  | _ => rfl

theorem no_line {a : Nat} {s : Atom} {i : Instr} (h : code.instr a = some i) (h' : code.instr a = some (s.instr ρ)) :
    i.isLine = true := by
  cases h.symm.trans h'
  exact s.instr_isLine ρ

/-- The instruction has no exchange and writes at most one number register. -/
def Quiet (code : Code) (x : Nat × Regs) : Prop :=
  (∃ r v, code.instr x.1 = some (.const r v)) ∨ (∃ o r a b, code.instr x.1 = some (.arith o r a b)) ∨
    (∃ q, code.instr x.1 = some (.jump q)) ∨ ∃ r q, code.instr x.1 = some (.branch r q)

theorem move_const {a r v : Nat} (h : code.instr a = some (.const r v)) (hm : Move code (a, M) ev y) :
    ev = [] ∧ y = (a + 1, M.set r v) := by
  cases hm with
  | const h' => cases h.symm.trans h'; exact ⟨rfl, rfl⟩
  | arith h' | jump h' | branch h' => cases h.symm.trans h'
  | atom h' => cases no_line h h'

theorem move_arith {a r b c : Nat} {o : ArithOp} (h : code.instr a = some (.arith o r b c))
    (hm : Move code (a, M) ev y) : ev = [] ∧ y = (a + 1, M.set r (o.eval (M.num b) (M.num c))) := by
  cases hm with
  | arith h' => cases h.symm.trans h'; exact ⟨rfl, rfl⟩
  | const h' | jump h' | branch h' => cases h.symm.trans h'
  | atom h' => cases no_line h h'

theorem move_jump {a q : Nat} (h : code.instr a = some (.jump q)) (hm : Move code (a, M) ev y) :
    ev = [] ∧ y = (q, M) := by
  cases hm with
  | jump h' => cases h.symm.trans h'; exact ⟨rfl, rfl⟩
  | const h' | arith h' | branch h' => cases h.symm.trans h'
  | atom h' => cases no_line h h'

theorem move_branch {a r q : Nat} (h : code.instr a = some (.branch r q)) (hm : Move code (a, M) ev y) :
    ev = [] ∧ y = (if M.num r = 0 then a + 1 else q, M) := by
  cases hm with
  | branch h' => cases h.symm.trans h'; exact ⟨rfl, rfl⟩
  | const h' | arith h' | jump h' => cases h.symm.trans h'
  | atom h' => cases no_line h h'

theorem move_atom {a : Nat} {s : Atom} (h : code.instr a = some (s.instr ρ)) (hm : Move code (a, M) ev y) :
    y.1 = a + 1 ∧ (s.ren ρ).Does M ev y.2 := by
  rw [← s.instr_ren] at h
  cases hm with
  | const h' | arith h' | jump h' | branch h' =>
    cases no_line h' h
  | atom h' hd => rw [Atom.instr_inj (Option.some.inj (h.symm.trans h'))]; exact ⟨rfl, hd⟩

/-- The registers of the machine hold those of the text, and no array the text does not know. -/
structure Carr (ρ : Nat → Reg) (W : List Nat) (R M : Regs) : Prop where
  num : ∀ r ∈ W, M.num (ρ r) = R.num r
  word : ∀ r, R.num r < wordBound
  arr : ∀ a ∈ W, M.arr (ρ a) = R.arr a
  msg : ∀ m ∈ W, M.msg (ρ m) = R.msg m
  only : ∀ k, M.arr k ≠ none → ∃ a ∈ W, ρ a = k
  mine : M.mine = R.mine
  key : ∀ l, R.key l = false ∧ M.key l = false
  given : R.given = [] ∧ M.given = []

/-- Only the number registers of `D` differ. -/
structure Off (D : Reg → Prop) (M N : Regs) : Prop where
  num : ∀ q, ¬ D q → N.num q = M.num q
  arr : N.arr = M.arr
  msg : N.msg = M.msg
  mine : N.mine = M.mine
  key : N.key = M.key
  given : N.given = M.given

theorem Off.refl (D : Reg → Prop) (M : Regs) : Off D M M := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Off.trans {D D' E : Reg → Prop} {L : Regs} (h : Off D M N) (h' : Off D' N L) (h1 : ∀ q, D q → E q)
    (h2 : ∀ q, D' q → E q) : Off E M L :=
  ⟨fun q hq => (h'.num q fun h => hq (h2 q h)).trans (h.num q fun h => hq (h1 q h)), h'.arr.trans h.arr,
    h'.msg.trans h.msg, h'.mine.trans h.mine, h'.key.trans h.key, h'.given.trans h.given⟩

theorem off_set (M : Regs) (r v : Nat) : Off (· = r) M (M.set r v) := 
  ⟨fun _ hq => if_neg hq, rfl, rfl, rfl, rfl, rfl⟩

theorem Carr.off {D : Reg → Prop} (hn : Names ρ t W) (h : Carr ρ W R M) (h' : Off D M N) (hd : ∀ q, D q → t ≤ q) :
    Carr ρ W R N where
  num r hr := (h'.num _ fun hq => Nat.not_lt.mpr (hd _ hq) (hn.low r hr)).trans (h.num r hr)
  word := h.word
  arr a ha := by rw [h'.arr]; exact h.arr a ha
  msg m hm := by rw [h'.msg]; exact h.msg m hm
  only k hk := h.only k (by rw [← h'.arr]; exact hk)
  mine := h'.mine.trans h.mine
  key l := ⟨(h.key l).1, (congrFun h'.key l).trans (h.key l).2⟩
  given := ⟨h.given.1, h'.given.trans h.given.2⟩

/-- A number register of the text is written. -/
theorem Carr.set {D : Reg → Prop} (hn : Names ρ t W) (h : Carr ρ W R M) (h' : Off D M N) {r x : Nat} (hr : r ∈ W)
    (hd : ∀ q, D q → q = ρ r ∨ t ≤ q) (hx : N.num (ρ r) = x % wordBound) : Carr ρ W (R.set r x) N where
  num s hs := by
    show _ = upd R.num r (x % wordBound) s
    rw [upd]
    split
    · rename_i he
      rw [he]
      exact hx
    · rename_i he
      refine (h'.num _ fun hq => ?_).trans (h.num s hs)
      rcases hd _ hq with hq | hq
      · exact he (hn.inj s hs r hr hq)
      · exact Nat.not_lt.mpr hq (hn.low s hs)
  word s := by
    show upd R.num r (x % wordBound) s < _
    rw [upd]
    split
    · exact Nat.mod_lt _ word_pos
    · exact h.word s
  arr a ha := by rw [h'.arr]; exact h.arr a ha
  msg m hm := by rw [h'.msg]; exact h.msg m hm
  only k hk := h.only k (by rw [← h'.arr]; exact hk)
  mine := h'.mine.trans h.mine
  key l := ⟨(h.key l).1, (congrFun h'.key l).trans (h.key l).2⟩
  given := ⟨h.given.1, h'.given.trans h.given.2⟩

theorem Carr.setNum (hn : Names ρ t W) (h : Carr ρ W R M) {r x : Nat} (hr : r ∈ W) :
    Carr ρ W (R.set r x) (M.set (ρ r) x) := h.set hn (off_set M (ρ r) x) hr (fun _ => .inl) (if_pos rfl)

theorem setArr_key {R : Regs} (a : Nat) (ws : Option (List Nat)) {l : Nat} (h : R.key l = false) :
    (R.setArr a ws).key l = false := by
  cases ws with
  | some _ => exact h
  | none =>
    show (if (R.arr a).isSome then upd R.key a false else R.key) l = false
    split
    · rw [upd]
      split
      · rfl
      · exact h
    · exact h

/-- A lock is taken or given back whose place no register names. -/
theorem Carr.held (h : Carr ρ W R M) (l : Nat) (n : Option Nat) :
    Carr ρ W { R with mine := upd R.mine l n } { M with mine := upd M.mine l n } :=
  ⟨h.num, h.word, h.arr, h.msg, h.only, congrArg (upd · l n) h.mine, h.key, h.given⟩

theorem Carr.setArr (hn : Names ρ t W) (h : Carr ρ W R M) {a : Nat} (ha : a ∈ W) (ws : Option (List Nat)) :
    Carr ρ W (R.setArr a ws) (M.setArr (ρ a) ws) where
  num := h.num
  word := h.word
  arr b hb := by
    show upd M.arr (ρ a) ws (ρ b) = upd R.arr a ws b
    rw [upd, upd]
    by_cases he : b = a
    · rw [if_pos he, if_pos (he ▸ rfl)]
    · rw [if_neg he, if_neg fun hq => he (hn.inj b hb a ha hq)]
      exact h.arr b hb
  msg := h.msg
  only k hk := by
    by_cases he : k = ρ a
    · exact ⟨a, ha, he.symm⟩
    · exact h.only k fun hq => hk ((if_neg he).trans hq)
  mine := h.mine
  key l := ⟨setArr_key _ _ (h.key l).1, setArr_key _ _ (h.key l).2⟩
  given := h.given

theorem Carr.setMsg (hn : Names ρ t W) (h : Carr ρ W R M) {m : Nat} (hm : m ∈ W) (w : Option Nat) :
    Carr ρ W (R.setMsg m w) (M.setMsg (ρ m) w) where
  num := h.num
  word := h.word
  arr := h.arr
  msg b hb := by
    show upd M.msg (ρ m) w (ρ b) = upd R.msg m w b
    rw [upd, upd]
    by_cases he : b = m
    · rw [if_pos he, if_pos (he ▸ rfl)]
    · rw [if_neg he, if_neg fun hq => he (hn.inj b hb m hm hq)]
      exact h.msg b hb
  only := h.only
  mine := h.mine
  key := h.key
  given := h.given

/-- What an instruction line does to the registers of the machine it does to those of the text. -/
theorem Carr.does (hn : Names ρ t W) (h : Carr ρ W R M) {s : Atom} (hs : ∀ r ∈ s.writes ++ s.reads, r ∈ W)
    (hf : InstrForm (s.instr ρ)) (hd : (s.ren ρ).Does M ev N) : ∃ S, s.Does R ev S ∧ Carr ρ W S N := by
  cases s with
  | load x a i =>
    have hx := hs x (.head _)
    have ha := hs a (.tail _ (.head _))
    have hi := hs i (.tail _ (.tail _ (.head _)))
    cases hd with
    | load h1 h2 => exact ⟨_, .load ((h.arr a ha).symm.trans h1) (by rw [← h.num i hi]; exact h2), h.setNum hn hx⟩
  | store a i v =>
    have ha := hs a (.head _)
    have hi := hs i (.tail _ (.head _))
    have hv := hs v (.tail _ (.tail _ (.head _)))
    cases hd with
    | store h1 h2 =>
      rw [h.num i hi] at h2 ⊢
      rw [h.num v hv]
      exact ⟨_, .store ((h.arr a ha).symm.trans h1) h2, h.setArr hn ha _⟩
  | allocS a s w =>
    have ha := hs a (.head _)
    have hst := hs s (.tail _ (.head _))
    have hw := hs w (.tail _ (.tail _ (.head _)))
    cases hd with
    | granted h1 =>
      rw [h.num w hw] at h1 ⊢
      exact ⟨_, .granted h1, (h.setArr hn ha _).setNum hn hst⟩
    | refused h1 =>
      rw [h.num w hw] at h1 ⊢
      exact ⟨_, .refused h1, (h.setArr hn ha _).setNum hn hst⟩
  | free a =>
    have ha := hs a (.head _)
    cases hd with
    | free h1 => exact ⟨_, .free ((h.arr a ha).symm.trans h1), h.setArr hn ha _⟩
  | send q v c =>
    have hq := hs q (.head _)
    have hv := hs v (.tail _ (.head _))
    cases hd with
    | send h1 =>
      rw [h.num v hv]
      exact ⟨_, .send ((h.num q hq).symm.trans h1), h⟩
  | ask q =>
    cases hd
    rw [h.num q (hs q (.head _))]
    exact ⟨_, .ask, h⟩
  | take m p =>
    cases hd with
    | take h1 =>
      rw [h.num p (hs p (.tail _ (.head _)))]
      exact ⟨_, .take h1, h.setMsg hn (hs m (.head _)) _⟩
  | present r m =>
    cases hd
    rw [h.msg m (hs m (.tail _ (.head _)))]
    exact ⟨_, .present, h.setNum hn (hs r (.head _))⟩
  | payload r m =>
    cases hd
    rw [h.msg m (hs m (.tail _ (.head _)))]
    exact ⟨_, .payload, h.setNum hn (hs r (.head _))⟩
  | more x on =>
    rcases Extra.on_cases on with ⟨a, c, d, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨l, n, rfl⟩ | ⟨l, rfl⟩ |
      ⟨a, c, rfl⟩ | ⟨a, i, rfl⟩ | ⟨a, c, rfl⟩ | ⟨a, s, w, q, rfl⟩ <;>
      cases hd with | more hd => ?_
    · have ha := hs a (.head _)
      have hc := hs c (.tail _ (.head _))
      cases hd <;> rw [h.num c hc]
      · exact ⟨_, .more .started, h.setNum hn ha⟩
      · exact ⟨_, .more .notStarted, h.setNum hn ha⟩
    · cases hd
      rw [h.num c (hs c (.head _))]
      exact ⟨_, .more .join, h⟩
    · cases hd
    · cases hd with
      | @lock _ _ w h1 h2 h3 =>
        have hw : w = none := Option.isNone_iff_eq_none.mp (by rw [← Option.not_isSome, h3.1, (h.key _).2]; rfl)
        subst hw
        rw [h.mine] at h1 h2
        exact ⟨_, .more (.lock h1 h2 ⟨(h.key _).1.symm, nofun⟩), h.held _ _⟩
    · cases hd with
      | @unlock _ w h1 h2 =>
        rw [h.mine] at h1
        cases w with
        | none => exact ⟨_, .more (.unlock h1 (h.key _).1), h.held _ _⟩
        | some v => exact nomatch (h.key _).2.symm.trans h2.1
    · cases hd with
      | share h1 => exact nomatch (h.key _).2.symm.trans h1
    · cases hd with
      | pick h1 => rw [h.given.2] at h1; cases h1
    · cases hd with
      | give h1 => exact nomatch (h.key _).2.symm.trans h1
    · exact (unplaced on hf).elim
  | assert r =>
    cases hd with
    | assert h1 => exact ⟨_, .assert (by rw [← h.num r (hs r (.head _))]; exact h1), h⟩
  | stop => cases hd

end Gabbro.Core.Lang.M0a
