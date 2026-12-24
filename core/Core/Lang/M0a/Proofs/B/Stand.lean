module

public import Core.Lang.M0a.Proofs.B.Path
public import Core.Lang.M0a.Proofs.B.Text
public import Core.Lang.M0a.Proofs.Decls.Single

/-
  Where the machine of registers stands: at an instruction without exchange, or at an instruction line the run of the
  lines comes to, with the same registers.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {code : Code} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {R : Regs} {M N : Regs} {z : Nat × Regs}
  {tr ev : List Exchange} {n : Nat}

/-- The instructions of an expression: the run is still inside them, or it has done them, one step each, and `dst` has
    its value. -/
theorem expr_path (hn : Names ρ t W) (e : KExpr) : ∀ {dst tmp : Reg} {a n : Nat} {M : Regs} {tr : List Exchange},
    AllAt (Has code) a (e.instrs ρ dst tmp) → (∀ r ∈ e.regs, r ∈ W) → t ≤ tmp → Carr ρ W R M →
    Path code n (a, M) tr z → (Quiet code z ∧ n < e.size) ∨ ∃ m N, n = m + e.size ∧ Path code m (a + e.size, N) tr z ∧
      Off (fun q => q = dst ∨ tmp ≤ q) M N ∧ N.num dst = e.val R := by
  induction e with
  | lit c =>
    intro dst tmp a n M tr hl _ _ _ hp
    cases hp with
    | refl => exact .inl ⟨.inl ⟨_, _, hl.1⟩, Nat.one_pos⟩
    | step hm hp =>
      obtain ⟨rfl, rfl⟩ := move_const hl.1 hm
      exact .inr ⟨_, _, rfl, hp, (off_set _ _ _).trans (.refl (· = dst) _) (fun _ => .inl) (fun _ => .inl),
        if_pos rfl⟩
  | reg r =>
    intro dst tmp a n M tr hl hr _ hc hp
    cases hp with
    | refl => exact .inl ⟨.inr (.inl ⟨_, _, _, _, hl.1⟩), Nat.one_pos⟩
    | step hm hp =>
      obtain ⟨rfl, rfl⟩ := move_arith hl.1 hm
      refine .inr ⟨_, _, rfl, hp, (off_set _ _ _).trans (.refl (· = dst) _) (fun _ => .inl) (fun _ => .inl),
        (if_pos rfl).trans ?_⟩
      rw [hc.num r (hr r (List.mem_singleton.mpr rfl))]
      show Nat.lor _ _ % _ = _
      rw [lor_self, Nat.mod_eq_of_lt (hc.word r)]
      rfl
  | bin o x y ihx ihy =>
    intro dst tmp a n M tr hl hr ht hc hp
    obtain ⟨hl, h3⟩ := AllAt.append.mp hl
    obtain ⟨h1, h2⟩ := AllAt.append.mp hl
    rw [length_instrs] at h2
    rw [List.length_append, length_instrs, length_instrs] at h3
    have hb : ∀ q, q = tmp ∨ tmp + 2 ≤ q → tmp ≤ q := fun q hq => hq.elim (fun h => Nat.le_of_eq h.symm) fun h =>
      Nat.le_trans (Nat.le_add_right _ 2) h
    have hb' : ∀ q, q = tmp + 1 ∨ tmp + 2 ≤ q → tmp ≤ q := fun q hq => hq.elim
      (fun h => h ▸ Nat.le_add_right _ 1) fun h => Nat.le_trans (Nat.le_add_right _ 2) h
    rcases ihx h1 (fun r h => hr r (List.mem_append_left _ h)) (Nat.le_trans ht (Nat.le_add_right _ 2)) hc hp with
      ⟨hq, hn1⟩ | ⟨m1, N1, hm1, hp1, o1, v1⟩
    · exact .inl ⟨hq, by rw [KExpr.size]; omega⟩
    have hc1 := hc.off hn o1 fun q hq => Nat.le_trans ht (hb q hq)
    rcases ihy h2 (fun r h => hr r (List.mem_append_right _ h)) (Nat.le_trans ht (Nat.le_add_right _ 2)) hc1 hp1 with
      ⟨hq, hn2⟩ | ⟨m2, N2, hm2, hp2, o2, v2⟩
    · exact .inl ⟨hq, by rw [KExpr.size]; omega⟩
    have h3 := h3.1
    rw [← Nat.add_assoc] at h3
    cases hp2 with
    | refl => exact .inl ⟨.inr (.inl ⟨_, _, _, _, h3⟩), by rw [KExpr.size]; omega⟩
    | @step l _ _ _ _ _ hm hp3 =>
      obtain ⟨rfl, rfl⟩ := move_arith h3 hm
      have h4 : N2.num tmp = x.val R := (o2.num _ fun hq => hq.elim (fun h => Nat.succ_ne_self tmp h.symm)
        fun h => Nat.not_succ_le_self tmp (Nat.le_trans (Nat.le_succ _) h)).trans v1
      refine .inr ⟨l, N2.set dst (o.eval (N2.num tmp) (N2.num (tmp + 1))),
        by rw [KExpr.size]; omega, ?_, (o1.trans o2 hb hb').trans
        (off_set N2 dst (o.eval (N2.num tmp) (N2.num (tmp + 1)))) (fun _ => .inr) fun _ => .inl, ?_⟩
      · rw [KExpr.size, ← Nat.add_assoc, ← Nat.add_assoc]
        exact hp3
      · refine (if_pos rfl).trans ?_
        rw [h4, v2]
        rfl

/-- A path from the first instruction of the lines `k` with the registers `R`: it stands at an instruction without
    exchange, or at a line the run of the lines comes to, or it goes on behind them at address `e`. -/
def Stands (code : Code) (ρ : Nat → Reg) (W : List Nat) (R : Regs) (k : KCode) (e n : Nat) (tr : List Exchange)
    (z : Nat × Regs) : Prop :=
  Quiet code z ∨ (∃ s S, code.instr z.1 = some (s.instr ρ) ∧ (∀ r ∈ s.writes ++ s.reads, r ∈ W) ∧ Spot R k tr s S ∧
    Carr ρ W S z.2) ∨
    ∃ S m N t1 t2, tr = t1 ++ t2 ∧ Lines R k t1 (.fin S) ∧ m ≤ n ∧ Path code m (e, N) t2 z ∧ Carr ρ W S N

theorem Stands.lift {S : Regs} {k m : KCode} {e n n' : Nat} (h : Stands code ρ W S k e n tr z) (hn : n ≤ n')
    (hs : ∀ tr s T, Spot S k tr s T → Spot R m (ev ++ tr) s T)
    (hl : ∀ tr T, Lines S k tr (.fin T) → Lines R m (ev ++ tr) (.fin T)) : Stands code ρ W R m e n' (ev ++ tr) z := by
  rcases h with h | ⟨s, T, h, h', h1, h2⟩ | ⟨T, l, N, t1, t2, rfl, h1, h2, h3⟩
  · exact .inl h
  · exact .inr (.inl ⟨s, T, h, h', hs _ _ _ h1, h2⟩)
  · exact .inr (.inr ⟨T, l, N, _, t2, (List.append_assoc ..).symm, hl _ _ h1, Nat.le_trans h2 hn, h3⟩)

/-- The lines of a block, then those behind it. -/
theorem Stands.block {x k m : KCode} {e e' n n' : Nat} (h : Stands code ρ W R x e n tr z) (hn : n ≤ n')
    (h1 : ∀ S t t' T, Lines R x t (.fin S) → Lines S k t' (.fin T) → Lines R m (t ++ t') (.fin T))
    (h2 : ∀ S t t' s T, Lines R x t (.fin S) → Spot S k t' s T → Spot R m (t ++ t') s T)
    (h3 : ∀ t s T, Spot R x t s T → Spot R m t s T)
    (h4 : ∀ S l N t, l ≤ n → Carr ρ W S N → Path code l (e, N) t z → Stands code ρ W S k e' l t z) :
    Stands code ρ W R m e' n' tr z := by
  rcases h with h | ⟨s, T, h, h', h5, h6⟩ | ⟨T, l, N, t1, t2, rfl, h5, h6, h7, h8⟩
  · exact .inl h
  · exact .inr (.inl ⟨s, T, h, h', h3 _ _ _ h5, h6⟩)
  · exact (h4 T l N t2 h6 h8 h7).lift (Nat.le_trans h6 hn) (fun t s U => h2 T t1 t s U h5) fun t U => h1 T t1 t U h5

/-- A jump on the way. -/
theorem stands_jump {k : KCode} {e a q : Nat} (hj : code.instr a = some (.jump q)) (hp : Path code n (a, M) tr z)
    (h : ∀ m, m < n → Path code m (q, M) tr z → Stands code ρ W R k e n tr z) : Stands code ρ W R k e n tr z := by
  cases hp with
  | refl => exact .inl (.inr (.inr (.inl ⟨_, hj⟩)))
  | step hm hp =>
    obtain ⟨rfl, rfl⟩ := move_jump hj hm
    exact h _ (Nat.lt_succ_self _) hp

/-- The beginning of an `if` or `while`: a branch into the block and a jump over it. -/
theorem stands_open {k : KCode} {e a q r : Nat} (hc : Carr ρ W R M) (hr : r ∈ W)
    (h1 : code.instr a = some (.branch (ρ r) (a + 2))) (h2 : code.instr (a + 1) = some (.jump q))
    (hp : Path code n (a, M) tr z)
    (h : ∀ m, m < n → Path code m (if R.num r = 0 then q else a + 2, M) tr z → Stands code ρ W R k e n tr z) :
    Stands code ρ W R k e n tr z := by
  cases hp with
  | refl => exact .inl (.inr (.inr (.inr ⟨_, _, h1⟩)))
  | step hm hp =>
    obtain ⟨rfl, rfl⟩ := move_branch h1 hm
    rw [hc.num r hr] at hp
    by_cases hz : R.num r = 0
    · rw [if_pos hz] at hp h
      cases hp with
      | refl => exact .inl (.inr (.inr (.inl ⟨_, h2⟩)))
      | step hm hp =>
        obtain ⟨rfl, rfl⟩ := move_jump h2 hm
        exact h _ (Nat.lt_succ_of_lt (Nat.lt_succ_self _)) hp
    · rw [if_neg hz] at hp h
      exact h _ (Nat.lt_succ_self _) hp

theorem stands_all (hn : Names ρ t W) (hf : ∀ pc i, code.instr pc = some i → InstrForm i) (k : KCode) :
    ∀ {j a n : Nat} {R M : Regs} {tr : List Exchange},
    AllAt (Holding code) a (k.instrs ρ t j a) → (∀ r ∈ k.regs, r ∈ W) → Carr ρ W R M → Path code n (a, M) tr z →
    Stands code ρ W R k (a + k.size) n tr z := by
  induction k with
  | done =>
    intro j a n R M tr _ _ hc hp
    exact .inr (.inr ⟨R, n, M, [], tr, rfl, .done R, Nat.le_refl n, hp, hc⟩)
  | set r e k ih =>
    intro j a n R M tr hl hr hc hp
    obtain ⟨h1, h2⟩ := AllAt.append.mp hl
    rw [List.length_map, length_instrs] at h2
    have h1 := (AllAt.map (·, (none : Option Nat))).mp h1
    rcases expr_path hn e h1 (fun s hs => hr s (.tail _ (List.mem_append_left _ hs))) (Nat.le_refl t) hc hp with
      ⟨hq, -⟩ | ⟨m, N, hm, hp, ho, hv⟩
    · exact .inl hq
    have := ih h2 (fun s hs => hr s (.tail _ (List.mem_append_right _ hs))) (hc.set (x := e.val R) hn ho
      (hr r (.head _)) (fun q => id) (by rw [hv, Nat.mod_eq_of_lt (val_lt hc.word e)])) hp
    rw [Nat.add_assoc] at this
    exact this.lift (ev := []) (hm ▸ Nat.le_add_right _ _) (fun _ _ _ => .set) fun _ _ => .set
  | atom s k ih =>
    intro j a n R M tr hl hr hc hp
    cases hp with
    | refl => exact .inr (.inl ⟨s, R, hl.1, fun r h => hr r (List.mem_append_left _ h), .here _ _ _, hc⟩)
    | @step _ _ y _ _ _ hm hp =>
      obtain ⟨h1, h2⟩ := move_atom hl.1 hm
      obtain ⟨S, h3, h4⟩ := hc.does hn (fun r h => hr r (List.mem_append_left _ h)) (hf _ _ hl.1) h2
      have := ih hl.2 (fun r h => hr r (List.mem_append_right _ h)) h4 (by rw [← h1]; exact hp)
      rw [Nat.add_assoc, Nat.add_comm 1] at this
      exact this.lift (Nat.le_succ _) (fun _ _ _ => .atom h3) fun _ _ => .atom h3
  | cond r x k ihx ihk =>
    intro j a n R M tr hl hr hc hp
    rw [regs_cond] at hr
    obtain ⟨h1, h2, h3⟩ := hl
    obtain ⟨h3, h4, h5⟩ := AllAt.append.mp h3
    rw [length_instrs_code] at h4 h5
    have hk : ∀ {S m N t}, Carr ρ W S N → Path code m (a + x.size + 3, N) t z →
        Stands code ρ W S k (a + (KCode.cond r x k).size) m t z := fun {S m N t} hc hp => by
      have := ihk (j := j + x.len + 2) (a := a + x.size + 3)
        (by rw [show a + 1 + 1 + x.size + 1 = a + x.size + 3 by omega] at h5; exact h5)
        (fun s hs => hr s (.tail _ (List.mem_append_right _ hs))) hc hp
      rwa [show a + x.size + 3 + k.size = a + (KCode.cond r x k).size by rw [KCode.size]; omega] at this
    refine stands_open hc (hr r (.head _)) h1 h2 hp fun m hm hp => ?_
    by_cases hz : R.num r = 0
    · rw [if_pos hz] at hp
      exact (hk hc hp).lift (ev := []) (Nat.le_of_lt hm) (fun tr s T h => .condPast (by rw [if_pos hz]; exact .done R)
        h)
        fun tr T h => .cond (by rw [if_pos hz]; exact .done R) h
    · rw [if_neg hz] at hp
      refine (ihx h3 (fun s hs => hr s (.tail _ (List.mem_append_left _ hs))) hc hp).block (Nat.le_of_lt hm)
        (fun S t t' T h h' => .cond (by rw [if_neg hz]; exact h) h')
        (fun S t t' s T h h' => .condPast (by rw [if_neg hz]; exact h) h')
        (fun t s T h => .condIn (by rw [if_neg hz]; exact h)) fun S l N t _ hc hp => ?_
      exact stands_jump h4 hp fun m hm hp =>
        (hk hc hp).lift (ev := []) (Nat.le_of_lt hm) (fun _ _ _ => id) fun _ _ => id
  | alt r x e k ihx ihe ihk =>
    intro j a n R M tr hl hr hc hp
    rw [regs_alt] at hr
    obtain ⟨h1, h2, h3⟩ := hl
    obtain ⟨h3, h6, h7⟩ := (AllAt.append (l := x.instrs ρ t (j + 1) (a + 2) ++ (.jump (a + x.size + e.size + 3),
      none) ::
      e.instrs ρ t (j + x.len + 2) (a + x.size + 3))).mp h3
    obtain ⟨h3, h4, h5⟩ := AllAt.append.mp h3
    rw [length_instrs_code] at h4 h5
    rw [List.length_append, List.length_cons, length_instrs_code, length_instrs_code] at h6 h7
    have h6' : code.instr (a + x.size + e.size + 3) = some (.jump (a + x.size + e.size + 4)) := by
      rw [show a + x.size + e.size + 3 = a + 1 + 1 + (x.size + (e.size + 1)) by omega]
      exact h6
    have hk : ∀ {S m N t}, Carr ρ W S N → Path code m (a + x.size + e.size + 4, N) t z →
        Stands code ρ W S k (a + (KCode.alt r x e k).size) m t z := fun {S m N t} hc hp => by
      have := ihk (j := j + x.len + e.len + 3) (a := a + x.size + e.size + 4)
        (by rw [show a + 1 + 1 + (x.size + (e.size + 1)) + 1 = a + x.size + e.size + 4 by omega] at h7; exact h7)
        (fun s hs => hr s (.tail _ (List.mem_append_right _ (List.mem_append_right _ hs)))) hc hp
      rwa [show a + x.size + e.size + 4 + k.size = a + (KCode.alt r x e k).size by rw [KCode.size]; omega] at this
    have hj : ∀ {S m N t}, Carr ρ W S N → Path code m (a + x.size + e.size + 3, N) t z →
        Stands code ρ W S k (a + (KCode.alt r x e k).size) m t z := fun {S m N t} hc hp =>
      stands_jump h6' hp fun m hm hp =>
        (hk hc hp).lift (ev := []) (Nat.le_of_lt hm) (fun _ _ _ => id) fun _ _ => id
    refine stands_open hc (hr r (.head _)) h1 h2 hp fun m hm hp => ?_
    by_cases hz : R.num r = 0
    · rw [if_pos hz] at hp
      have he := ihe (j := j + x.len + 2) (a := a + x.size + 3)
        (by rw [show a + 1 + 1 + x.size + 1 = a + x.size + 3 by omega] at h5; exact h5)
        (fun s hs => hr s (.tail _ (List.mem_append_right _ (List.mem_append_left _ hs)))) hc hp
      rw [show a + x.size + 3 + e.size = a + x.size + e.size + 3 by omega] at he
      exact he.block (Nat.le_of_lt hm) (fun S t t' T h h' => .alt (by rw [if_pos hz]; exact h) h')
        (fun S t t' s T h h' => .altPast (by rw [if_pos hz]; exact h) h')
        (fun t s T h => .altIn (by rw [if_pos hz]; exact h)) fun S l N t _ hc hp => hj hc hp
    · rw [if_neg hz] at hp
      refine (ihx h3 (fun s hs => hr s (.tail _ (List.mem_append_left _ hs))) hc hp).block (Nat.le_of_lt hm)
        (fun S t t' T h h' => .alt (by rw [if_neg hz]; exact h) h')
        (fun S t t' s T h h' => .altPast (by rw [if_neg hz]; exact h) h')
        (fun t s T h => .altIn (by rw [if_neg hz]; exact h)) fun S l N t _ hc hp => ?_
      exact stands_jump h4 hp fun m hm hp =>
        (hj hc hp).lift (ev := []) (Nat.le_of_lt hm) (fun _ _ _ => id) fun _ _ => id
  | loop r x k ihx ihk =>
    intro j a n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro R M tr hl hr hc hp
      have hl' := hl
      have hr' := hr
      rw [regs_loop] at hr
      obtain ⟨h1, h2, h3⟩ := hl
      obtain ⟨h3, h4, h5⟩ := AllAt.append.mp h3
      rw [length_instrs_code] at h4 h5
      refine stands_open hc (hr r (.head _)) h1 h2 hp fun m hm hp => ?_
      by_cases hz : R.num r = 0
      · rw [if_pos hz] at hp
        have := ihk (j := j + x.len + 2) (a := a + x.size + 3)
          (by rw [show a + 1 + 1 + x.size + 1 = a + x.size + 3 by omega] at h5; exact h5)
          (fun s hs => hr s (.tail _ (List.mem_append_right _ hs))) hc hp
        rw [show a + x.size + 3 + k.size = a + (KCode.loop r x k).size by rw [KCode.size]; omega] at this
        exact this.lift (ev := []) (Nat.le_of_lt hm) (fun _ _ _ => .loopPast hz) fun _ _ => .loopEnd hz
      · rw [if_neg hz] at hp
        refine (ihx h3 (fun s hs => hr s (.tail _ (List.mem_append_left _ hs))) hc hp).block (Nat.le_of_lt hm)
          (fun S t t' T => .loopPass hz) (fun S t t' s T => .loopPass hz) (fun t s T => .loopIn hz)
          fun S l N t hlm hc hp => ?_
        exact stands_jump h4 hp fun m' hm' hp =>
          (ih m' (Nat.lt_trans (Nat.lt_of_lt_of_le hm' hlm) hm) hl' hr' hc hp).lift (ev := []) (Nat.le_of_lt hm')
            (fun _ _ _ => id) fun _ _ => id

/-- What the instruction at which the machine of an accepted text stands has before it. -/
def Safely (M : Nat) (s : Atom) (N : Regs) : Prop :=
  ¬ s.Breaks N ∧ match s with
    | .allocS a _ w => N.arr a = none ∧ ∀ l : List Nat, l.Nodup →
        (l.map fun k => ((N.arr k).map List.length).getD 0).sum + N.num w ≤ M
    | .stop => ∀ a, N.arr a = none
    | _ => True

/-- The registers of a new start, of the machine. -/
structure Regs.Reset (M : Regs) : Prop where
  num : ∀ r, M.num r < wordBound
  bare : ∀ a, M.arr a = none
  msg : ∀ m w, M.msg m = some w → w < wordBound
  key : ∀ l, M.key l = false
  mine : ∀ l, M.mine l = none
  given : M.given = []

/-- The registers of the text at a new start. -/
def Regs.pull (ρ : Nat → Reg) (M : Regs) : Regs :=
  ⟨fun r => M.num (ρ r), fun _ => none, fun m => M.msg (ρ m), fun _ => false, fun _ => none, []⟩

theorem Regs.Reset.pull (h : M.Reset) (ρ : Nat → Reg) (W : List Nat) :
    (M.pull ρ).New ∧ Carr ρ W (M.pull ρ) M :=
  ⟨⟨⟨fun _ => h.num _, fun _ _ h => (by cases h), fun _ _ => h.msg _ _⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩,
   fun _ _ => rfl,
  fun _ => h.num _,
    fun _ _ => h.bare _, fun _ _ => rfl, fun k hk => absurd (h.bare k) hk,
    funext h.mine, fun l => ⟨rfl, h.key l⟩, rfl, h.given⟩

/-- Wherever the machine of an accepted text stands, after whatever start: at an instruction without exchange, or at
    one that breaks no guarantee, puts an array only into an empty register where it has room, and leaves none behind;
    and its exchanges with those before are the ones of a run of the source. -/
theorem Prog.Accepted.stand {p : Prog} (hp : p.Accepted) {M0 : Regs} (h0 : M0.Reset)
    (h : Path (elaborateText p.text) n (p.headLines.length, M0) tr z) : Quiet (elaborateText p.text) z ∨
      ∃ s : Atom, (elaborateText p.text).instr z.1 = some (s.instr id) ∧ Safely p.decls.memory s z.2 ∧
        ∀ ev N, s.Does z.2 ev N → ∃ o, p.Runs p.number (tr ++ ev) o := by
  obtain ⟨hR, hc⟩ := h0.pull (wordReg p.text) p.code.regs
  rcases stands_all Prog.Ok.names (fun _ _ => hp.instrForm) p.code Prog.Ok.holding (fun _ h => h)
    hc h with hq | ⟨s, S, h1, hs, h2, h3⟩ |
    ⟨S, _, _, _, _, _, h1, _⟩
  · exact .inl hq
  · refine .inr ⟨s.ren (wordReg p.text), h1.trans (congrArg some (s.instr_ren _).symm), ?_, fun ev N hd => ?_⟩
    · obtain ⟨h4, h5⟩ := hp.spotEntry hp.no_locks hR h2
      cases s with
      | load x a i =>
        refine ⟨fun hb => h4 fun ws hw => ?_, trivial⟩
        rw [← h3.num i (hs i (.tail _ (.tail _ (.head _))))]
        exact hb ws (by rw [← hw]; exact h3.arr a (hs a (.tail _ (.head _))))
      | store a i v =>
        refine ⟨fun hb => h4 fun ws hw => ?_, trivial⟩
        rw [← h3.num i (hs i (.tail _ (.head _)))]
        exact hb ws (by rw [← hw]; exact h3.arr a (hs a (.head _)))
      | allocS a st w =>
        have hw := h3.num w (hs w (.tail _ (.tail _ (.head _))))
        obtain ⟨h6, h7⟩ := h5
        refine ⟨fun hb => h4 (hw.symm.trans hb), (h3.arr a (hs a (.head _))).trans h6.1, fun l hl => ?_⟩
        show _ + z.2.num (wordReg p.text w) ≤ _
        rw [hw]
        exact h6.2.through (f := wordReg p.text) (fun k ws hk => by
          obtain ⟨a, ha, rfl⟩ := h3.only k (by rw [hk]; exact nofun)
          exact ⟨a, rfl, (h3.arr a ha).symm.trans hk⟩) hl
      | free a => exact ⟨fun hb => h4 ((h3.arr a (hs a (.head _))).symm.trans hb), trivial⟩
      | send q v c => exact ⟨fun hb => h4 fun he => hb ((h3.num q (hs q (.head _))).trans he), trivial⟩
      | assert r => exact ⟨fun hb => h4 ((h3.num r (hs r (.head _))).symm.trans hb), trivial⟩
      | stop =>
        refine ⟨fun hb => hb, fun a => ?_⟩
        cases ha : z.2.arr a with
        | none => rfl
        | some ws =>
          obtain ⟨b, hb, rfl⟩ := h3.only a (by rw [ha]; exact nofun)
          exact absurd (ha.symm.trans ((h3.arr b hb).trans (h5.1 b))) nofun
      | more x on => exact ⟨fun hb => h4 (Extra.breaks_ren on h3.mine h3.key h3.given.1 (hp.instrForm h1) hb), trivial⟩
      | _ => exact ⟨fun hb => hb, trivial⟩
    · obtain ⟨T, h4, _⟩ := h3.does Prog.Ok.names hs (hp.instrForm h1) hd
      exact hp.traceNew hR (h2.cut h4)
  · exact absurd (hp.unfinished hR h1) id

end Gabbro.Core.Lang.M0a
