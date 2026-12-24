module

public import Core.Lang.M0a.Proofs.B.Joined

/-
  An event of the program context in B keeps its control on a path of the register machine and breaks no guarantee
  (`stage_go`); so before each of its events it stands on one (`Ran.at`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Axiomatic Gabbro.Core.Goal

/-- What holds of the event `n` of the program context in the start at `z`: it reaches cells of the context in use, asks
    for no more memory than the program declares, speaks as the program does, holds its clause,
    and ends without a cell. -/
def Deed (p : Prog) (x : Execution) (z n : Nat) : Ev → Prop
  | .access h e _ _ => ∃ a m, z ≤ a ∧ x.Mine a h.base m h.gen ∧ x.Alive a h.base h.gen n ∧ h.write = true ∧
      h.base ≤ e.loc ∧ e.loc < h.base + m
  | .free _ h _ _ => ∃ a m, z ≤ a ∧ x.Mine a h.base m h.gen ∧ x.Alive a h.base h.gen n ∧ h.write = true
  | .alloc _ _ s .. => ∀ cs : List Nat, cs.Nodup → (∀ a ∈ cs, z ≤ a ∧ ∃ b m g, x.Mine a b m g ∧ x.Alive a b g n) →
      (cs.map x.allocSize).sum + s ≤ p.decls.memory
  | .send _ m ch _ _ => ∃ tr o, p.Runs p.number (tr ++ [.send ch m.payload]) o
  | .ask _ q => ∃ tr o, p.Runs p.number (tr ++ [.ask q]) o ∧
      ∀ j, z ≤ j → j < n → x.event j = some (.ask 0 q) → .ask q ∈ tr
  | .clause _ b => b = true
  | .endCtx .. => ∀ a b m g, x.Mine a b m g → z ≤ a → a < n → ∃ f, f < n ∧ x.Frees f b g
  | _ => True

variable {x : Execution} {hw : Hw} {p : Prog} {t0 : Ctx → TCtl} {n z len : Nat} {t t' : TCtl} {M0 M N : Regs}
  {tr ev : List Exchange}

/-- An instruction with an event. -/
theorem Joined.act (J : Joined p x n t z len M0 M tr) (h : Move (elaborateText p.text) (t.pc, M) ev (t'.pc, N))
    (h1 : ∀ r, N.num r = t'.reg r) (h2 : ∀ m, N.msg m = (t'.msg m).map (·.2.payload))
    (h3 : ∀ m a, t'.msg m = some a → x.event a.1 = some (.recv 0 a.2)) (h4 : x.Cells z (n + 1) t'.cap N.arr)
    (h5 : ∀ q, x.event n = some (.ask 0 q) → .ask q ∈ ev) : Joined p x (n + 1) t' z (len + 1) M0 N (tr ++ ev) where
  reset := J.reset
  path := J.path.snoc h
  num := h1
  msg := h2
  said := h3
  cells := h4
  first := J.first
  asked j q h6 h7 h8 := by
    rcases Nat.lt_succ_iff_lt_or_eq.mp h7 with h9 | rfl
    · exact List.mem_append_left _ (J.asked j q h6 h9 h8)
    · exact List.mem_append_right _ (h5 q h8)

/-- The event changes no cell. -/
def Ev.Calm : Ev → Prop
  | .crash | .crashWarm | .alloc .. | .free .. => False
  | .access _ e _ _ => e.kind ≠ .write
  | _ => True

theorem still_calm {e : Ev} (he : x.event n = some e) (h : Ev.Calm e) : x.Still n where
  up := by rintro (h' | h') <;> cases he.symm.trans h' <;> exact h
  mine := by rintro _ _ _ ⟨_, _, _, h'⟩; cases he.symm.trans h'; exact h
  puts := by rintro _ _ ⟨_, _, _, h'⟩; cases he.symm.trans h'; exact h rfl
  free _ _ _ h' := by cases he.symm.trans h'; exact h

/-- The cells stay over an event that changes none. -/
theorem Joined.keep (S : Solo x hw) (J : Joined p x n t z len M0 M tr) {e : Ev} (he : x.event n = some e)
    (h : Ev.Calm e) : x.Cells z (n + 1) t.cap M.arr :=
  J.cells.still S (Nat.le_succ n) fun k h1 h2 => by
    cases Nat.le_antisymm h1 (Nat.le_of_lt_succ h2)
    exact still_calm he h

theorem Joined.calm (S : Solo x hw) (J : Joined p x n t z len M0 M tr) {e : Ev} (he : x.event n = some e)
    (h : Ev.Calm e) (hq : ∀ q, e ≠ .ask 0 q) : Joined p x (n + 1) t z len M0 M tr :=
  J.still S (Nat.le_succ n) fun k h1 h2 => by
    cases Nat.le_antisymm h1 (Nat.le_of_lt_succ h2)
    exact ⟨still_calm he h, fun q h' => hq q (Option.some.inj (he.symm.trans h'))⟩

/-- An access of the text goes to the array of its handle register. -/
theorem Joined.place (S : Solo x hw) (J : Joined p x n t z len M0 M tr) {k off : Nat}
    (h : ¬ ∀ ws, M.arr k = some ws → ws.length ≤ M.num off) : ∃ ws, M.arr k = some ws ∧ t.reg off < ws.length ∧
      t.addr k off = (t.cap k).base + t.reg off := by
  obtain ⟨ws, h⟩ := Classical.not_forall.mp h
  obtain ⟨h1, h2⟩ := Classical.not_imp.mp h
  rw [J.num, Nat.not_le] at h2
  exact ⟨ws, h1, h2, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left h2 _) (J.cells.inside S h1))⟩

/-- An instruction with an event keeps the control on a path, one step longer. -/
theorem Joined.emit (hp : p.Accepted) (S : Solo x hw) (J : Joined p x n t z len M0 M tr) {dur : Instr → Nat}
    {ins : Instr}
    {e : Ev} {u : TCtl} (he : x.event n = some e) (h1 : (elaborateText p.text).instr t.pc = some ins)
    (h : Emits x hw dur 0 n (t.atJoin (elaborateText p.text).joinAt) ins e u) :
    (∃ N ev, Joined p x (n + 1) u z (len + 1) M0 N (tr ++ ev)) ∧ Deed p x z n e := by
  have hi := hp.instrForm h1
  cases h with
  | load r k off o ty w rf v lb h2 h3 =>
    obtain ⟨rfl, rfl, rfl⟩ := hi
    obtain ⟨h4, -⟩ := J.stand hp (s := .load r k off) h1
    obtain ⟨ws, h5, h6, h7⟩ := J.place S h4.1
    rw [show (t.atJoin (elaborateText p.text).joinAt).addr k off = _ from h7] at h2 he ⊢
    have h8 := J.cells.load S h5 h6 h3 h2 he
    have hK := J.keep S he (fun h => by cases h)
    refine ⟨⟨M.set r v, _, J.act (.atom (s := .load r k off) h1 (.load h5 (by rw [J.num]; exact h8)))
      (setNum_reg J.num) J.msg J.said hK fun q h => by cases he.symm.trans h⟩, ?_⟩
    obtain ⟨a, H⟩ := J.cells.has k ws h5
    exact ⟨a, _, H.from_, H.mine, H.alive S J.cells.up, H.write, Nat.le_add_right _ _, Nat.add_lt_add_left h6 _⟩
  | store k off v o ty w au ai b old h2 hb =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hi
    cases h2
    cases (if_pos (rfl : (1 : Width).bytes (t.atJoin (elaborateText p.text).joinAt).reg = {})).mp hb
    rw [show ((1 : Width).bytes (t.atJoin (elaborateText p.text).joinAt).reg).set old
      ((t.atJoin (elaborateText p.text).joinAt).reg v) = _ from Bytes.set_whole _ _] at he
    obtain ⟨h4, -⟩ := J.stand hp (s := .store k off v) h1
    obtain ⟨ws, h5, h6, h7⟩ := J.place S h4.1
    rw [show (t.atJoin (elaborateText p.text).joinAt).addr k off = _ from h7] at he ⊢
    have h8 := J.cells.store S h5 h6 he
    refine ⟨⟨M.setArr k (some (ws.set (M.num off) (M.num v))), _, J.act
      (.atom (s := .store k off v) h1 (.store h5 (by rw [J.num]; exact h6)))
      J.num J.msg J.said (by rw [J.num, J.num]; exact h8) fun q h => by cases he.symm.trans h⟩, ?_⟩
    obtain ⟨a, H⟩ := J.cells.has k ws h5
    exact ⟨a, _, H.from_, H.mine, H.alive S J.cells.up, H.write, Nat.le_add_right _ _, Nat.add_lt_add_left h6 _⟩
  | free k lb h2 =>
    obtain ⟨h4, -⟩ := J.stand hp (s := .free k) h1
    obtain ⟨ws, h5⟩ := Option.ne_none_iff_exists'.mp h4.1
    have h8 := J.cells.free S h5 he
    refine ⟨⟨M.setArr k none, _, J.act (.atom (s := .free k) h1 (.free h5)) J.num J.msg J.said h8
      fun q h => by cases he.symm.trans h⟩, ?_⟩
    obtain ⟨a, H⟩ := J.cells.has k ws h5
    exact ⟨a, _, H.from_, H.mine, H.alive S J.cells.up, H.write⟩
  | allocS k st sz l kd pu ly ex b g o h2 h3 h5 h6 h7 h8 =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hi
    obtain ⟨h4, -⟩ := J.stand hp (s := .allocS k st sz) h1
    have hm : x.Mine n b (t.reg sz) g := ⟨_, _, _, he⟩
    refine ⟨⟨(M.setArr k (some (List.replicate (M.num sz) 0))).set st 1, _, J.act
      (.atom (s := .allocS k st sz) h1 (.granted h4.1)) (setNum_reg J.num) J.msg J.said
      (by rw [J.num]; exact J.cells.alloc S h4.2.1 hm) fun q h => by cases he.symm.trans h⟩, fun cs h9 h10 => ?_⟩
    have h11 := J.cells.room S (B := p.decls.memory - M.num sz) (fun l hl => Nat.le_sub_of_add_le (h4.2.2 l hl)) cs h9
      h10
    have h12 := h4.2.2 [] List.nodup_nil
    rw [List.map_nil, List.sum_nil, Nat.zero_add] at h12
    show _ + t.reg sz ≤ _
    rw [← J.num]
    exact Nat.add_le_of_le_sub h12 h11
  | allocSFail k st sz l kd pu ly ex o h2 =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hi
    obtain ⟨h4, -⟩ := J.stand hp (s := .allocS k st sz) h1
    refine ⟨⟨(M.setArr k none).set st 0, _, J.act (.atom (s := .allocS k st sz) h1 (.refused h4.1))
      (setNum_reg J.num) J.msg J.said ((J.keep S he trivial).other (fun q => ?_) fun q hq => ?_)
      fun q h => by cases he.symm.trans h⟩, trivial⟩
    · show (if q = k then none else M.arr q) = _
      split
      · rename_i hq; rw [hq]; exact h4.2.1.symm
      · rfl
    · exact if_neg fun hq' : q = k => hq (by rw [hq']; exact h4.2.1)
  | send q pp l ch rel au ai h2 =>
    obtain ⟨rfl, rfl, rfl⟩ := hi
    cases h2
    obtain ⟨h4, h5⟩ := J.stand hp (s := .send q pp ch) h1
    have hK := J.keep S he trivial
    have h6 := Atom.Does.send (v := pp) (Classical.not_not.mp h4.1)
    refine ⟨⟨M, _, J.act (.atom (s := .send q pp ch) h1 h6) J.num J.msg J.said hK
      fun q h => by cases he.symm.trans h⟩, ?_⟩
    obtain ⟨o, h7⟩ := h5 _ _ h6
    rw [J.num] at h7
    exact ⟨tr, o, h7⟩
  | ask q =>
    obtain ⟨-, h5⟩ := J.stand hp (s := .ask q) h1
    have hK := J.keep S he trivial
    have h6 := Atom.Does.ask (R := M) (z := q)
    refine ⟨⟨M, _, J.act (.atom (s := .ask q) h1 h6) J.num J.msg J.said hK fun q' h => ?_⟩,
      ?_⟩
    · cases he.symm.trans h
      rw [J.num]
      exact List.mem_singleton.mpr rfl
    · obtain ⟨o, h7⟩ := h5 _ _ h6
      rw [J.num] at h7
      exact ⟨tr, o, h7, fun j h8 h9 h10 => J.asked j _ h8 h9 h10⟩
  | assert r =>
    obtain ⟨h4, -⟩ := J.stand hp (s := .assert r) h1
    have hK := J.keep S he trivial
    have h5 : t.reg r ≠ 0 := by rw [← J.num]; exact h4.1
    refine ⟨⟨M, _, J.act (.atom (s := .assert r) h1 (.assert h4.1)) J.num J.msg J.said hK
      fun q h => by cases he.symm.trans h⟩, ?_⟩
    exact decide_eq_true h5
  | allocSFresh => rcases S.ev _ _ he with h | h | h <;> cases h
  | _ => exact hi.elim

end Gabbro.Core.Lang.M0a
