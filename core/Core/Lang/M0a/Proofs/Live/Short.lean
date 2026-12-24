module

public import Core.Lang.M0a.Proofs.Live.Body
public import Core.Lang.M0a.Proofs.B.Stand

/-
  How far the machine of an accepted text can go from one start: a number of steps that depends on the text alone
  (`Prog.Accepted.pathBound`), because every loop has a bounded number of passes.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {code : Code} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {R : Regs} {M : Regs} {z : Nat × Regs}
  {tr ev : List Exchange} {n : Nat}

/-- A path from the first instruction of the lines `k` with the registers `R`: it has at most `K` steps, or it goes on
    behind the lines at address `e` after at most `K` steps. -/
def Spent (code : Code) (ρ : Nat → Reg) (W : List Nat) (R : Regs) (k : KCode) (e K n : Nat) (tr : List Exchange)
    (z : Nat × Regs) : Prop :=
  n ≤ K ∨ ∃ S m N t1 t2, tr = t1 ++ t2 ∧ Lines R k t1 (.fin S) ∧ n ≤ m + K ∧ Path code m (e, N) t2 z ∧ Carr ρ W S N

theorem Spent.lift {S : Regs} {k m : KCode} {e K c n n' : Nat} (h : Spent code ρ W S k e K n tr z) (hn : n' ≤ n + c)
    (hl : ∀ tr T, Lines S k tr (.fin T) → Lines R m (ev ++ tr) (.fin T)) :
    Spent code ρ W R m e (K + c) n' (ev ++ tr) z := by
  rcases h with h | ⟨T, l, N, t1, t2, rfl, h1, h2, h3⟩
  · exact .inl (Nat.le_trans hn (Nat.add_le_add_right h c))
  · exact .inr ⟨T, l, N, _, t2, (List.append_assoc ..).symm, hl _ _ h1, by omega, h3⟩

theorem Spent.mono {k : KCode} {e K K' n : Nat} (h : Spent code ρ W R k e K n tr z) (hK : K ≤ K') :
    Spent code ρ W R k e K' n tr z := by
  rcases h with h | ⟨T, l, N, t1, t2, h0, h1, h2, h3⟩
  · exact .inl (Nat.le_trans h hK)
  · exact .inr ⟨T, l, N, t1, t2, h0, h1, Nat.le_trans h2 (Nat.add_le_add_left hK _), h3⟩

/-- The lines of a block, then those behind it. -/
theorem Spent.block {x k m : KCode} {e e' K K' c n n' : Nat} (h : Spent code ρ W R x e K n tr z) (hn : n' ≤ n + c)
    (h1 : ∀ S t t' T, Lines R x t (.fin S) → Lines S k t' (.fin T) → Lines R m (t ++ t') (.fin T))
    (h2 : ∀ S l N t t', Lines R x t' (.fin S) → Carr ρ W S N → Path code l (e, N) t z →
      Spent code ρ W S k e' K' l t z) : Spent code ρ W R m e' (K' + (K + c)) n' tr z := by
  rcases h with h | ⟨T, l, N, t1, t2, rfl, h5, h6, h7, h8⟩
  · exact .inl (by omega)
  · exact (h2 T l N t2 t1 h5 h8 h7).lift (by omega) fun t U => h1 T t1 t U h5

/-- A jump on the way. -/
theorem spent_jump {k : KCode} {e a q K : Nat} (hj : code.instr a = some (.jump q)) (hp : Path code n (a, M) tr z)
    (h : ∀ m, Path code m (q, M) tr z → Spent code ρ W R k e K m tr z) : Spent code ρ W R k e (K + 1) n tr z := by
  cases hp with
  | refl => exact .inl (Nat.zero_le _)
  | step hm hp =>
    obtain ⟨rfl, rfl⟩ := move_jump hj hm
    exact (h _ hp).lift (ev := []) (Nat.le_refl _) fun _ _ => id

/-- The beginning of an `if` or `while`: a branch into the block and a jump over it. -/
theorem spent_open {k : KCode} {e a q r K : Nat} (hc : Carr ρ W R M) (hr : r ∈ W)
    (h1 : code.instr a = some (.branch (ρ r) (a + 2))) (h2 : code.instr (a + 1) = some (.jump q))
    (hp : Path code n (a, M) tr z)
    (h : ∀ m, Path code m (if R.num r = 0 then q else a + 2, M) tr z → Spent code ρ W R k e K m tr z) :
    Spent code ρ W R k e (K + 2) n tr z := by
  cases hp with
  | refl => exact .inl (Nat.zero_le _)
  | step hm hp =>
    obtain ⟨rfl, rfl⟩ := move_branch h1 hm
    rw [hc.num r hr] at hp
    by_cases hz : R.num r = 0
    · rw [if_pos hz] at hp h
      cases hp with
      | refl => exact .inl (by omega)
      | step hm hp =>
        obtain ⟨rfl, rfl⟩ := move_jump h2 hm
        exact (h _ hp).lift (ev := []) (Nat.le_refl _) fun _ _ => id
    · rw [if_neg hz] at hp h
      exact (h _ hp).lift (ev := []) (Nat.le_succ _) fun _ _ => id

/-- The lines `k` take at most `K` steps, wherever they lie and whatever comes after them. -/
def Brief (code : Code) (ρ : Nat → Reg) (t : Reg) (W : List Nat) (k : KCode) (K : Nat) : Prop :=
  ∀ {z : Nat × Regs} {j a n : Nat} {R M : Regs} {tr : List Exchange}, AllAt (Holding code) a (k.instrs ρ t j a) →
    (∀ r ∈ k.regs, r ∈ W) → Carr ρ W R M → Path code n (a, M) tr z → Spent code ρ W R k (a + k.size) K n tr z

/-- A loop, by the number its passes make smaller. -/
theorem brief_loop {r : Nat} {x k : KCode} {Kx Kk : Nat} (hx : Brief code ρ t W x Kx) (hk : Brief code ρ t W k Kk)
    {μ : Regs → Nat} (hμ : ∀ T S, Pass r x T S → μ T < μ S) : ∀ v : Nat, ∃ K, ∀ {z : Nat × Regs} {j a n : Nat}
      {R M : Regs} {tr : List Exchange}, μ R < v → AllAt (Holding code) a ((KCode.loop r x k).instrs ρ t j a) →
      (∀ s ∈ (KCode.loop r x k).regs, s ∈ W) → Carr ρ W R M → Path code n (a, M) tr z →
        Spent code ρ W R (.loop r x k) (a + (KCode.loop r x k).size) K n tr z := by
  intro v
  induction v with
  | zero => exact ⟨0, fun h => absurd h (Nat.not_lt_zero _)⟩
  | succ v ih =>
    obtain ⟨K, ih⟩ := ih
    refine ⟨Kk + (K + 1 + (Kx + 0)) + 2, fun {z j a n R M tr} hv hl hr hc hp => ?_⟩
    have hl' := hl
    have hr' := hr
    rw [regs_loop] at hr
    obtain ⟨h1, h2, h3⟩ := hl
    obtain ⟨h3, h4, h5⟩ := AllAt.append.mp h3
    rw [length_instrs_code] at h4 h5
    refine spent_open hc (hr r (.head _)) h1 h2 hp fun m hp => ?_
    by_cases hz : R.num r = 0
    · rw [if_pos hz] at hp
      have := hk (j := j + x.len + 2) (a := a + x.size + 3)
        (by rw [show a + 1 + 1 + x.size + 1 = a + x.size + 3 by omega] at h5; exact h5)
        (fun s hs => hr s (.tail _ (List.mem_append_right _ hs))) hc hp
      rw [show a + x.size + 3 + k.size = a + (KCode.loop r x k).size by rw [KCode.size]; omega] at this
      exact this.lift (ev := []) (Nat.le_add_right _ _) fun _ _ => .loopEnd hz
    · rw [if_neg hz] at hp
      refine ((hx h3 (fun s hs => hr s (.tail _ (List.mem_append_left _ hs))) hc hp).block (Nat.le_refl _)
        (fun S t t' T => .loopPass hz) fun S l N t t' hS hc hp => ?_).mono (Nat.le_add_left _ _)
      have hS := Nat.lt_of_lt_of_le (hμ _ _ ⟨hz, _, hS⟩) (Nat.le_of_lt_succ hv)
      exact spent_jump h4 hp fun m' hp => ih hS hl' hr' hc hp

theorem brief_all (hn : Names ρ t W) (hf : ∀ pc i, code.instr pc = some i → InstrForm i) (k : KCode) : k.Stops → ∃ K,
    Brief code ρ t W k K := by
  induction k with
  | done => exact fun _ => ⟨0, fun {z j a n R M tr} _ _ hc hp => .inr ⟨R, n, M, [], tr, rfl, .done R, Nat.le_refl n,
      hp, hc⟩⟩
  | set r e k ih =>
    intro hs
    obtain ⟨K, ih⟩ := ih hs
    refine ⟨K + e.size, fun {z j a n R M tr} hl hr hc hp => ?_⟩
    obtain ⟨h1, h2⟩ := AllAt.append.mp hl
    rw [List.length_map, length_instrs] at h2
    have h1 := (AllAt.map (·, (none : Option Nat))).mp h1
    rcases expr_path hn e h1 (fun s hs => hr s (.tail _ (List.mem_append_left _ hs))) (Nat.le_refl t) hc hp with
      ⟨-, hq⟩ | ⟨m, N, hm, hp, ho, hv⟩
    · exact .inl (Nat.le_trans (Nat.le_of_lt hq) (Nat.le_add_left _ _))
    have := ih h2 (fun s hs => hr s (.tail _ (List.mem_append_right _ hs))) (hc.set (x := e.val R) hn ho
      (hr r (.head _)) (fun q => id) (by rw [hv, Nat.mod_eq_of_lt (val_lt hc.word e)])) hp
    rw [Nat.add_assoc] at this
    exact this.lift (ev := []) (Nat.le_of_eq hm) fun _ _ => .set
  | atom s k ih =>
    intro hs
    obtain ⟨K, ih⟩ := ih hs
    refine ⟨K + 1, fun {z j a n R M tr} hl hr hc hp => ?_⟩
    cases hp with
    | refl => exact .inl (Nat.zero_le _)
    | @step _ _ y _ _ _ hm hp =>
      obtain ⟨h1, h2⟩ := move_atom hl.1 hm
      obtain ⟨S, h3, h4⟩ := hc.does hn (fun r h => hr r (List.mem_append_left _ h)) (hf _ _ hl.1) h2
      have := ih hl.2 (fun r h => hr r (List.mem_append_right _ h)) h4 (by rw [← h1]; exact hp)
      rw [Nat.add_assoc, Nat.add_comm 1] at this
      exact this.lift (Nat.le_refl _) fun _ _ => .atom h3
  | cond r x k ihx ihk =>
    intro hs
    obtain ⟨Kx, ihx⟩ := ihx hs.1
    obtain ⟨Kk, ihk⟩ := ihk hs.2
    refine ⟨Kk + 1 + (Kx + 0) + 2, fun {z j a n R M tr} hl hr hc hp => ?_⟩
    rw [regs_cond] at hr
    obtain ⟨h1, h2, h3⟩ := hl
    obtain ⟨h3, h4, h5⟩ := AllAt.append.mp h3
    rw [length_instrs_code] at h4 h5
    have hk : ∀ {S m N t}, Carr ρ W S N → Path code m (a + x.size + 3, N) t z →
        Spent code ρ W S k (a + (KCode.cond r x k).size) Kk m t z := fun {S m N t} hc hp => by
      have := ihk (j := j + x.len + 2) (a := a + x.size + 3)
        (by rw [show a + 1 + 1 + x.size + 1 = a + x.size + 3 by omega] at h5; exact h5)
        (fun s hs => hr s (.tail _ (List.mem_append_right _ hs))) hc hp
      rwa [show a + x.size + 3 + k.size = a + (KCode.cond r x k).size by rw [KCode.size]; omega] at this
    refine spent_open hc (hr r (.head _)) h1 h2 hp fun m hp => ?_
    by_cases hz : R.num r = 0
    · rw [if_pos hz] at hp
      exact ((hk hc hp).lift (ev := []) (Nat.le_add_right _ 0) fun tr T h =>
        .cond (by rw [if_pos hz]; exact .done R) h).mono (by omega)
    · rw [if_neg hz] at hp
      exact (ihx h3 (fun s hs => hr s (.tail _ (List.mem_append_left _ hs))) hc hp).block (Nat.le_refl _)
        (fun S t t' T h h' => .cond (by rw [if_neg hz]; exact h) h') fun S l N t _ _ hc hp =>
          spent_jump h4 hp fun m hp => hk hc hp
  | alt r x e k ihx ihe ihk =>
    intro hs
    obtain ⟨Kx, ihx⟩ := ihx hs.1
    obtain ⟨Ke, ihe⟩ := ihe hs.2.1
    obtain ⟨Kk, ihk⟩ := ihk hs.2.2
    refine ⟨Kk + 1 + 1 + (Kx + Ke + 0) + 2, fun {z j a n R M tr} hl hr hc hp => ?_⟩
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
    have hj : ∀ {S m N t}, Carr ρ W S N → Path code m (a + x.size + e.size + 3, N) t z →
        Spent code ρ W S k (a + (KCode.alt r x e k).size) (Kk + 1) m t z := fun {S m N t} hc hp =>
      spent_jump h6' hp fun m hp => by
        have := ihk (j := j + x.len + e.len + 3) (a := a + x.size + e.size + 4)
          (by rw [show a + 1 + 1 + (x.size + (e.size + 1)) + 1 = a + x.size + e.size + 4 by omega] at h7; exact h7)
          (fun s hs => hr s (.tail _ (List.mem_append_right _ (List.mem_append_right _ hs)))) hc hp
        rwa [show a + x.size + e.size + 4 + k.size = a + (KCode.alt r x e k).size by rw [KCode.size]; omega] at this
    refine spent_open hc (hr r (.head _)) h1 h2 hp fun m hp => ?_
    by_cases hz : R.num r = 0
    · rw [if_pos hz] at hp
      have he := ihe (j := j + x.len + 2) (a := a + x.size + 3)
        (by rw [show a + 1 + 1 + x.size + 1 = a + x.size + 3 by omega] at h5; exact h5)
        (fun s hs => hr s (.tail _ (List.mem_append_right _ (List.mem_append_left _ hs)))) hc hp
      rw [show a + x.size + 3 + e.size = a + x.size + e.size + 3 by omega] at he
      exact (he.block (K' := Kk + 1) (c := 0) (Nat.le_refl _)
          (fun S t t' T h h' => .alt (by rw [if_pos hz]; exact h) h')
        fun S l N t _ _ hc hp => hj hc hp).mono (by omega)
    · rw [if_neg hz] at hp
      exact ((ihx h3 (fun s hs => hr s (.tail _ (List.mem_append_left _ hs))) hc hp).block (K' := Kk + 1 + 1) (c := 0)
          (Nat.le_refl _)
        (fun S t t' T h h' => .alt (by rw [if_neg hz]; exact h) h') fun S l N t _ _ hc hp =>
          spent_jump h4 hp fun m hp => hj hc hp).mono (by omega)
  | loop r x k ihx ihk =>
    intro hs
    obtain ⟨Kx, ihx⟩ := ihx hs.2.1
    obtain ⟨Kk, ihk⟩ := ihk hs.2.2
    obtain ⟨μ, B, hB, hμ⟩ := hs.1
    obtain ⟨K, h⟩ := brief_loop ihx ihk hμ (B + 1)
    exact ⟨K, fun hl hr hc hp => h (Nat.lt_succ_of_le (hB _ hc.word)) hl hr hc hp⟩

/-- From any start the machine of an accepted text makes at most so many steps. -/
theorem Prog.Accepted.pathBound {p : Prog} (hp : p.Accepted) : ∃ K, ∀ {M0 : Regs} {n : Nat} {tr : List Exchange}
    {z : Nat × Regs},
    M0.Reset → Path (elaborateText p.text) n (p.headLines.length, M0) tr z → n ≤ K := by
  obtain ⟨K, h⟩ := brief_all (code := elaborateText p.text) (ρ := wordReg p.text) (t := _) (W := p.code.regs)
    Prog.Ok.names (fun _ _ => hp.instrForm) p.code hp.stopsEntry
  refine ⟨K, fun h0 hP => ?_⟩
  obtain ⟨hR, hc⟩ := h0.pull (wordReg p.text) p.code.regs
  rcases h Prog.Ok.holding (fun _ h => h) hc hP with h | ⟨_, _, _, _, _, _, h1, _⟩
  · exact h
  · exact absurd (hp.unfinished hR h1) id

end Gabbro.Core.Lang.M0a
