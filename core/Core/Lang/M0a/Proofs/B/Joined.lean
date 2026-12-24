module

public import Core.Lang.M0a.Proofs.B.Alone
public import Core.Lang.M0a.Proofs.B.Stand

/-
  The control of the program context in B and the registers of the text (`Joined`): between two events of the context
  its control is that of a path of the register machine from the last start on, and the arrays of the registers are the
  cells its handles name. `Joined.ran` and `Joined.go`: every instruction keeps it.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Axiomatic Gabbro.Core.Goal

/-- From the start at `z` on to event `n` the program context went a path of the register machine to its control `t`. -/
structure Joined (p : Prog) (x : Execution) (n : Nat) (t : TCtl) (z len : Nat) (M0 M : Regs) (tr : List Exchange) :
    Prop where
  reset : M0.Reset
  path : Path (elaborateText p.text) len (p.headLines.length, M0) tr (t.pc, M)
  num : ∀ r, M.num r = t.reg r
  msg : ∀ m, M.msg m = (t.msg m).map (·.2.payload)
  said : ∀ m a, t.msg m = some a → x.event a.1 = some (.recv 0 a.2)
  cells : x.Cells z n t.cap M.arr
  first : z = 0 ∨ x.Down (z - 1)
  asked : ∀ j q, z ≤ j → j < n → x.event j = some (.ask 0 q) → .ask q ∈ tr

/-- `Joined` for some path. -/
def At (p : Prog) (x : Execution) (n : Nat) (t : TCtl) : Prop := ∃ z len M0 M tr, Joined p x n t z len M0 M tr

variable {x : Execution} {hw : Hw} {p : Prog} {t0 : Ctx → TCtl} {n m z len : Nat} {t t' : TCtl} {M0 M N : Regs}
  {tr ev : List Exchange}

theorem setNum_reg {r v : Nat} {reg : Reg → Nat} (h : ∀ r, M.num r = reg r) (q : Nat) :
    (M.set r v).num q = if q = r then v % 2 ^ 64 else reg q := by
  show (if q = r then v % wordBound else M.num q) = _
  rw [h q]

/-- The control only changes in what the text does not see. -/
theorem Joined.same (J : Joined p x n t z len M0 M tr) (h1 : t'.pc = t.pc) (h2 : t'.reg = t.reg) (h3 : t'.msg = t.msg)
    (h4 : t'.cap = t.cap) : Joined p x n t' z len M0 M tr where
  reset := J.reset
  path := by rw [h1]; exact J.path
  num r := by rw [h2]; exact J.num r
  msg r := by rw [h3]; exact J.msg r
  said r a := by rw [h3]; exact J.said r a
  cells := by rw [h4]; exact J.cells
  first := J.first
  asked := J.asked

/-- Events pass that change no cell and ask nothing. -/
theorem Joined.still (S : Solo x hw) (J : Joined p x n t z len M0 M tr) (hn : n ≤ m)
    (hq : ∀ k, n ≤ k → k < m → x.Still k ∧ ∀ q, x.event k ≠ some (.ask 0 q)) : Joined p x m t z len M0 M tr where
  reset := J.reset
  path := J.path
  num := J.num
  msg := J.msg
  said := J.said
  cells := J.cells.still S hn fun k h1 h2 => (hq k h1 h2).1
  first := J.first
  asked j q h1 h2 h3 := by
    rcases Nat.lt_or_ge j n with h4 | h4
    · exact J.asked j q h1 h4 h3
    · exact ((hq j h4 h2).2 q h3).elim

/-- An instruction without an event, or whose event changes no cell and asks nothing. -/
theorem Joined.move (J : Joined p x n t z len M0 M tr) (h : Move (elaborateText p.text) (t.pc, M) ev (t'.pc, N))
    (h1 : ∀ r, N.num r = t'.reg r) (h2 : ∀ m, N.msg m = (t'.msg m).map (·.2.payload))
    (h3 : ∀ m a, t'.msg m = some a → x.event a.1 = some (.recv 0 a.2)) (h4 : t'.cap = t.cap) (h5 : N.arr = M.arr) :
    Joined p x n t' z (len + 1) M0 N (tr ++ ev) where
  reset := J.reset
  path := J.path.snoc h
  num := h1
  msg := h2
  said := h3
  cells := by rw [h4, h5]; exact J.cells
  first := J.first
  asked j q h6 h7 h8 := List.mem_append_left _ (J.asked j q h6 h7 h8)

/-- A new start stands at the first instruction. -/
theorem Joined.fresh (hp : p.Accepted) (ht : RestartTCtlOk (elaborateText p.text) 0 t) (hz : z = 0 ∨ x.Down (z - 1))
    (htd : x.Tidy z) : ∃ M0, Joined p x z t z 0 M0 M0 [] := by
  have key : t.pc = p.headLines.length ∧ (∀ r, t.reg r < 2 ^ 64) ∧ ∀ m, t.msg m = none := by
    rcases ht with ⟨h1, h2, -⟩ | rfl
    · exact ⟨h1.trans (hp.entry 0), fun r => (h2 r).2.2.2.2.2.1, fun m => (h2 m).2.2.2.2.1⟩
    · exact ⟨hp.entry 0, fun _ => Nat.two_pow_pos 64, fun _ => rfl⟩
  obtain ⟨h1, h2, h3⟩ := key
  refine ⟨⟨t.reg, fun _ => none, fun _ => none, fun _ => false, fun _ => none, []⟩, ⟨h2, fun _ => rfl,
    fun _ _ h => (by cases h), fun _ => rfl, fun _ => rfl, rfl⟩, ?_,
    fun _ => rfl, fun m => ?_, fun m a h => ?_, .new (fun _ => rfl) htd, hz,
    fun j q h4 h5 => absurd h5 (Nat.not_lt.mpr h4)⟩
  · rw [h1]; exact .refl _
  · rw [h3]; rfl
  · rw [h3] at h; cases h

theorem Joined.new (hp : p.Accepted) (ht : RestartTCtlOk (elaborateText p.text) 0 t) (hz : z = 0 ∨ x.Down (z - 1))
    (htd : x.Tidy z) : At p x z t :=
  let ⟨M0, h⟩ := Joined.fresh hp ht hz htd
  ⟨z, 0, M0, M0, [], h⟩

/-- Where the control stands at an instruction line, the line breaks no guarantee, and the run goes on with it. -/
theorem Joined.stand (hp : p.Accepted) (J : Joined p x n t z len M0 M tr) {s : Atom}
    (h : (elaborateText p.text).instr t.pc = some (s.instr id)) : Safely p.decls.memory s M ∧
      ∀ ev N, s.Does M ev N → ∃ o, p.Runs p.number (tr ++ ev) o := by
  rcases hp.stand J.reset J.path with h1 | ⟨s', h1, h2, h3⟩
  · cases s with
    | more x on =>
      rcases Extra.on_cases on with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩
      | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
        rcases h1 with ⟨_, _, h1⟩ | ⟨_, _, _, _, h1⟩ | ⟨_, h1⟩ | ⟨_, _, h1⟩ <;> cases h.symm.trans h1
    | _ => rcases h1 with ⟨_, _, h1⟩ | ⟨_, _, _, _, h1⟩ | ⟨_, h1⟩ | ⟨_, _, h1⟩ <;> cases h.symm.trans h1
  · cases Atom.instr_inj (Option.some.inj (h.symm.trans h1))
    exact ⟨h2, h3⟩

theorem setMsg_msg {k : Nat} {w : Option (Nat × Message)} {msg : Reg → Option (Nat × Message)}
    (h : ∀ m, M.msg m = (msg m).map (·.2.payload)) (q : Nat) :
    (M.setMsg k (w.map (·.2.payload))).msg q = (if q = k then w else msg q).map (·.2.payload) := by
  show (if q = k then w.map _ else M.msg q) = _
  split
  · rfl
  · exact h q

/-- A take leaves the control on a path that looked at its question. -/
theorem Joined.look (J : Joined p x n t z len M0 M tr) {m q : Reg}
    (h1 : (elaborateText p.text).instr t.pc = some (.take m q)) (o : Option (Nat × Message))
    (ho : ∀ a, o = some a → x.event a.1 = some (.recv 0 a.2) ∧ a.2.payload < 2 ^ 64) (e1 : t'.pc = t.pc + 1)
    (e2 : t'.reg = t.reg) (e3 : t'.cap = t.cap) (e4 : t'.msg = fun r => if r = m then o else t.msg r) :
    Joined p x n t' z (len + 1) M0 (M.setMsg m (o.map (·.2.payload)))
      (tr ++ [.look (t.reg q) (o.map (·.2.payload))]) := by
  refine J.move ?_ (fun r => by rw [e2]; exact J.num r) (fun r => by rw [e4]; exact setMsg_msg J.msg r)
    (fun r a h => ?_) e3 rfl
  · rw [e1, ← J.num q]
    refine .atom (s := .take m q) h1 (.take fun w hw' => ?_)
    obtain ⟨a, h2, rfl⟩ := Option.map_eq_some_iff.mp hw'
    exact (ho a h2).2
  · rw [e4] at h
    dsimp only at h
    split at h
    · exact (ho a h).1
    · exact J.said r a h

/-- An instruction without an event keeps the control on a path. -/
theorem Joined.ran (hp : p.Accepted) (R : Ran p hw t0 x) (J : Joined p x n t z len M0 M tr)
    (h : ThreadRan x (elaborateText p.text) hw 0 n t t') : ∃ M' ev, Joined p x n t' z (len + 1) M0 M' (tr ++ ev) := by
  obtain ⟨-, ins, u, dm, h1, h2, -, rfl⟩ := h
  have hi := hp.instrForm h1
  have flat : ∀ {r v lb : Nat} {ev : List Exchange}, Move (elaborateText p.text) (t.pc, M) ev (t.pc + 1, M.set r v) →
      ∀ o : Option Pending, Joined p x n { ((t.atJoin (elaborateText p.text).joinAt).put r v lb).next with owed := o } z
        (len + 1) M0 (M.set r v) (tr ++ ev) := fun h o =>
    J.move h (fun q => setNum_reg J.num q) J.msg J.said rfl rfl
  cases h2 with
  | const r v => exact ⟨_, _, flat (.const h1) _⟩
  | arith o r a b =>
    have := Move.arith (M := M) h1
    rw [J.num a, J.num b] at this
    exact ⟨_, _, flat this _⟩
  | jump k => exact ⟨_, _, J.move (N := M) (.jump h1) J.num J.msg J.said rfl rfl⟩
  | branchTaken r k h3 =>
    have := Move.branch (M := M) h1
    rw [if_neg (fun h => h3 ((J.num r).symm.trans h))] at this
    exact ⟨_, _, J.move this J.num J.msg J.said rfl rfl⟩
  | branchNext r k h3 =>
    have := Move.branch (M := M) h1
    rw [if_pos ((J.num r).trans h3)] at this
    exact ⟨_, _, J.move this J.num J.msg J.said rfl rfl⟩
  | take m q j msg h3 =>
    exact ⟨_, _, J.look h1 (some (j, msg)) (fun a h => by cases h; exact ⟨h3, (R.msgs _ _ _ h3).2⟩) rfl rfl rfl rfl⟩
  | takeNone m q => exact ⟨_, _, J.look h1 none (fun _ h => by cases h) rfl rfl rfl rfl⟩
  | msgPresent r m =>
    have := Move.atom (s := .present r m) h1 (.present (R := M))
    rw [J.msg m, Option.isSome_map] at this
    exact ⟨_, _, flat this _⟩
  | msgPayload r m =>
    have := Move.atom (s := .payload r m) h1 (.payload (R := M))
    rw [J.msg m, show ((t.msg m).map (·.2.payload)).getD 0 = (t.msg m).elim 0 (·.2.payload) by cases t.msg m <;> rfl]
      at this
    exact ⟨_, _, flat this _⟩
  | hash | pick | flushTiming => exact hi.elim

end Gabbro.Core.Lang.M0a
