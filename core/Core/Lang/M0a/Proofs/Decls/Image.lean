module

public import Core.Lang.M0a.Proofs.Decls.Static
public import Core.Lang.M0a.Proofs.Place.Closed

/-
  The conjuncts of the goal about the code of accepted texts: every step goes on to an instruction, all of them lie
  below the devices, and no line maps memory, names an operating system or isolates a domain.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

theorem joinLines_sum : ∀ ls : List (List Char), (ls.map List.length).sum ≤ (joinLines ls).length
  | [] => Nat.le_refl _
  | l :: ls => by
    have ih := joinLines_sum ls
    rw [joinLines, List.length_append, List.map_cons, List.sum_cons]
    split
    · rename_i he
      rw [List.isEmpty_iff.mp he, List.map_nil, List.sum_nil]
      omega
    · rw [List.length_cons]
      omega

theorem size_text (e : KExpr) : e.size ≤ e.text.length := by
  induction e with
  | lit n => exact List.length_pos_iff.mpr (decimal_ne_nil n)
  | reg r =>
    rw [KExpr.text, regName, List.length_cons]
    exact Nat.succ_le_succ (Nat.zero_le _)
  | bin o a b iha ihb =>
    rw [KExpr.size, KExpr.text, List.length_append, List.length_cons, List.length_append, List.length_cons,
      List.length_cons, List.length_cons, List.length_cons]
    omega

theorem atom_text (a : Atom) : 1 ≤ (KLine.atom a).text.length := by
  cases a
  case more x _ => cases x <;> exact Nat.succ_le_succ (Nat.zero_le _)
  all_goals exact Nat.succ_le_succ (Nat.zero_le _)

/-- A tree has at most as many instructions as its lines have characters. -/
theorem size_lines (k : KCode) : k.size ≤ ((k.lines.map KLine.text).map List.length).sum := by
  induction k with
  | done => exact Nat.zero_le _
  | set r e k ih =>
    have := size_text e
    rw [KCode.lines, List.map_cons, List.map_cons, List.sum_cons, KCode.size, KLine.text, List.length_append,
      List.length_cons, List.length_cons, List.length_cons]
    omega
  | atom a k ih =>
    have := atom_text a
    rw [KCode.lines, List.map_cons, List.map_cons, List.sum_cons, KCode.size]
    omega
  | cond r t k iht ih =>
    rw [KCode.lines, List.cons_append, List.map_cons, List.map_cons, List.sum_cons, List.map_append, List.map_append,
      List.sum_append, List.map_cons, List.map_cons, List.sum_cons, KCode.size, KLine.text, List.cons_append,
      List.length_cons, List.cons_append, List.length_cons, List.cons_append, List.length_cons]
    omega
  | loop r t k iht ih =>
    rw [KCode.lines, List.cons_append, List.map_cons, List.map_cons, List.sum_cons, List.map_append, List.map_append,
      List.sum_append, List.map_cons, List.map_cons, List.sum_cons, KCode.size, KLine.text, List.cons_append,
      List.length_cons, List.cons_append, List.length_cons, List.cons_append, List.length_cons]
    omega
  | alt r t e k iht ihe ih =>
    rw [KCode.lines, List.cons_append, List.map_cons, List.map_cons, List.sum_cons, List.map_append, List.map_append,
      List.sum_append, List.map_cons, List.map_cons, List.sum_cons, List.map_append, List.map_append, List.sum_append,
      List.map_cons, List.map_cons, List.sum_cons, KCode.size, KLine.text, List.cons_append,
      List.length_cons, List.cons_append, List.length_cons, List.cons_append, List.length_cons,
      show KLine.elseL.text.length = 8 from rfl]
    omega

theorem coreText_size (h : List HLine) (k : KCode) :
    h.length + k.size ≤ (coreText h k).toList.length + (coreText h k).toList.length := by
  have h1 := coreText_length h k
  have h2 := joinLines_sum (coreLines h k)
  have h3 := size_lines k
  rw [coreText_toList] at h1 ⊢
  rw [coreLines, List.map_append, List.sum_append] at h2
  rw [coreLines] at h1 ⊢
  exact Nat.add_le_add (Nat.le_trans (Nat.le_add_right _ _) h1)
    (Nat.le_trans h3 (Nat.le_trans (Nat.le_add_left _ _) h2))

variable {p : Prog}

/-- Where the instructions of a program lie, and where they go. -/
theorem Prog.Ok.placed (hp : p.Ok) {pc : Nat} {i : Instr} (h : (elaborateText p.text).instr pc = some i) :
    pc < 2 ^ 40 ∧ ∀ q ∈ i.succs pc, q < 2 ^ 40 ∧ (elaborateText p.text).instr q ≠ none := by
  have hne : p.headLines ≠ [] := headLines_ne
  obtain ⟨k, hk⟩ := p.whole_ending
  obtain ⟨N, hN⟩ : ∃ N : Nat, N = 2 ^ 40 := ⟨_, rfl⟩
  have hs : p.headLines.length + p.whole.size < N := by
    refine Nat.lt_of_le_of_lt (coreText_size p.headLines p.whole)
        (Nat.lt_of_le_of_lt (Nat.add_le_add hp.short hp.short) ?_)
    rw [← Nat.two_mul, textLimit, ← Nat.pow_succ', hN]
    exact Nat.pow_lt_pow_right Nat.one_lt_two (Nat.le_add_right 26 14)
  rw [← hN]
  have hsize : p.whole.size = k.size + 1 := by rw [hk]; exact size_whole k
  rw [show p.text = coreText p.headLines p.whole from rfl] at h ⊢
  rw [instr_core hne] at h
  split at h
  · cases h
  · rename_i ha
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    have hlen := (List.getElem?_eq_some_iff.mp hx).1
    rw [length_instrs_code] at hlen
    refine ⟨by omega, fun q hq => ?_⟩
    have hw : ∀ ρ t, AllAt (Within p.headLines.length (p.headLines.length + k.size)) p.headLines.length
        (p.whole.instrs ρ t p.headLines.length p.headLines.length) := by
      intro ρ t
      rw [hk]
      exact whole_within ρ t k _ _
    have hw := (hw _ _).get _ x hx
    rw [show p.headLines.length + (pc - p.headLines.length) = pc by omega] at hw
    obtain ⟨h1, h2⟩ := hw q hq
    refine ⟨by omega, ?_⟩
    rw [instr_core hne, if_neg (Nat.not_lt.mpr h1), List.getElem?_eq_getElem (by
      rw [length_instrs_code]
      omega)]
    exact nofun

theorem Prog.Ok.closed (hp : p.Ok) : (elaborateText p.text).Closed := fun _ _ h t ht => ((hp.placed h).2 t ht).2

/-- The conjuncts of the goal about the code of accepted texts and the lines that name an operating system, durable
    memory or an isolated domain. -/
theorem code_conjuncts (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t)
    (he : ∀ t, M.elaborate t = elaborateText t ∧ M.pool t = none) :
    ∀ t, M.accepts t → (S.osCatalogue (osOfText t)).isSome ∧ durableMappableS t ∧ Code.Closed (M.elaborate t) ∧
      (∀ pc k size label kind purpose layout exec, (M.code t).instr pc ≠
        some (.alloc k size label kind purpose layout exec)) ∧
      (∀ a, deviceBaseOfText t ≤ a → (M.elaborate t).instr a = none) ∧
      (∀ pc q, pc < deviceBaseOfText t → (M.code t).instr pc = some (.jump q) → q < deviceBaseOfText t) ∧
      (∀ pc r q, pc < deviceBaseOfText t → (M.code t).instr pc = some (.branch r q) → q < deviceBaseOfText t) ∧
      (∀ pc i, pc + 1 = deviceBaseOfText t → (M.code t).instr pc = some i → (∃ q, i = .jump q) ∨ i = .stop) ∧
      ∀ n, DeclLine.isolated n ∈ declLines t → 32 * n + 2 ∈ M.rowsOf t ∧ 14 ∈ M.rowsOf t := by
  intro t h
  rw [ha] at h
  obtain ⟨p, hp, rfl⟩ := accepts_program h
  have hd := hp.headed
  have hcode : M.code p.text = elaborateText p.text := by
    rw [CodeModel.code, hd.devices, (he _).1]
    rfl
  rw [hcode, (he _).1, hd.deviceBase]
  have hos : osOfText p.text = 0 :=
    foldl_keep fun d h => by have := hd d h; cases d <;> first | exact this.elim | rfl
  refine ⟨by rw [hos]; rfl, fun b n h => ?_, hp.closed, fun pc k s l kd pu ly ex h => (Prog.heldForm h).team.elim,
    fun a h => ?_, fun pc q _ h => ((hp.placed h).2 q (List.mem_singleton.mpr rfl)).1,
    fun pc r q _ h => ((hp.placed h).2 q ?_).1, fun pc i hpc h => ?_, fun n h => (hd _ h).elim⟩
  · exact (hd (.durable b n) (List.mem_filterMap.mpr ⟨_, h, rfl⟩)).elim
  · cases hi : (elaborateText p.text).instr a with
    | none => rfl
    | some i => exact absurd (hp.placed hi).1 (Nat.not_lt.mpr h)
  · first
      | exact List.mem_cons_self
      | exact List.mem_cons_of_mem _ List.mem_cons_self
  · by_contra hn
    have hs : pc + 1 ∈ i.succs pc := by
      cases i <;> first
        | exact List.mem_cons_self
        | exact List.mem_cons_of_mem _ List.mem_cons_self
        | exact absurd (.inl ⟨_, rfl⟩) hn
        | exact absurd (.inr rfl) hn
        | exact (Prog.heldForm h).team.elim
    exact absurd ((hp.placed h).2 _ hs).1 (by omega)

end Gabbro.Core.Lang.M0a
