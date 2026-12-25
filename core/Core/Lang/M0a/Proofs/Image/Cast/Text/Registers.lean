module

public import Core.Lang.M0a.Proofs.Front.Words
public import Core.Lang.M0a.Proofs.Image.Cast.Text.Sizes
public import Core.Lang.M0a.Proofs.Image.Conjuncts

/-
  The registers of all contexts of a program have small numbers (`Prog.Ok.regs_short`), so each lock can have a place of
  its own beyond all rooms.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core Gabbro.Core.Ref

variable {p : Prog}

section registers

variable {N : Nat} {k : KCode}

theorem pickAll_inside {n : Nat} (hn : n < N) (hk : k.Inside N) : ∀ (ls : List Nat) (i : Nat), (∀ l ∈ ls, l < N) →
    (pickAll n i ls k).Inside N
  | [], _, _ => hk
  | l :: ls, i, h =>
    have hl := h l List.mem_cons_self
    ⟨hn, below_nil, below_cons hl (below_cons hl (below_cons hn below_nil)),
      pickAll_inside hn hk ls (i + 1) fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem pickLines_inside {n : Nat} (hn : n < N) (hk : k.Inside N) {ls : List Nat} (h : ∀ l ∈ ls, l < N) :
    (pickLines n ls k).Inside N := by
  rw [pickLines]
  split
  · exact hk
  · exact ⟨below_nil, pickAll_inside hn (by exact ⟨below_nil, hk⟩) ls 0 h⟩

theorem pickAll_length {n : Nat} (k : KCode) : ∀ (ls : List Nat) (i : Nat),
    k.lines.length ≤ (pickAll n i ls k).lines.length
  | [], _ => Nat.le_refl _
  | _ :: ls, i => Nat.le_succ_of_le (Nat.le_succ_of_le (pickAll_length k ls (i + 1)))

end registers

/-- The registers of a context that is started. -/
theorem Prog.Ok.crew_inside (hp : p.Ok) {i : Nat} {b : Body} (hb : p.crew[i]? = some b) : (p.crewCode b).Inside
    (max (p.locks.length + 4) (b.low (p.crewNumber b) [] p.base).2) := by
  have h0 := hp.names_at (p.firstStarted + i)
  rw [Prog.numberAt, if_neg (p.started_ne i), p.bodyOf_started hb] at h0
  have h1 : (p.linesOf (p.crewNumber b) b).Inside (max (p.locks.length + 4) (b.low (p.crewNumber b) [] p.base).2) :=
    KCode.Inside.app (by exact ⟨below_nil, trivial⟩) ((names_inside _ (Nat.le_add_left 1 _) b h0 [] p.base nofun).mono
      (Nat.max_le.mpr ⟨Nat.le_trans (Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl : 1 ≤ 4) _) (Nat.le_max_left _ _),
        Nat.le_max_right _ _⟩))
  rw [Prog.crewCode]
  refine pickLines_inside (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.le_of_ble_eq_true rfl : 1 < 4) _)
    (Nat.le_max_left _ _)) (requireAll_inside h1 _) fun l hl => ?_
  have h2 := (Prog.lock_bounds (p.gifts_sub b hl)).2
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_trans h2 (Nat.le_add_right _ 3))) (Nat.le_max_left _ _)

theorem Prog.base_le (p : Prog) : p.base ≤ p.locks.length + 4 := by
  rw [Prog.base]
  split
  · exact Nat.zero_le _
  · exact Nat.le_refl _

/-- The numbers of the registers of a program are small. -/
theorem Prog.Ok.regs_short (hp : p.Ok) : ∀ r ∈ p.whole.regs, r < 2 ^ 32 := by
  intro r hr
  have h1 := (chars_core p.headLines p.whole).1.trans ((chars_core p.headLines p.whole).2.trans hp.short)
  have h2 := hp.locks_short
  have h3 := p.base_le
  have fits : ∀ {m n : Nat}, r < max (p.locks.length + 4) m → m ≤ p.base + n → n ≤ textLimit → r < 2 ^ 32 := by
    intro m n h4 h5 h6
    have h7 : 2 * textLimit + 4 < 2 ^ 32 := Nat.le_of_ble_eq_true rfl
    refine Nat.lt_of_lt_of_le h4 (Nat.le_trans (Nat.max_le.mpr ⟨Nat.le_add_right _ n, Nat.le_trans h5
      (Nat.add_le_add_right h3 n)⟩) (Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right h2 4) h6) ?_))
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_of_lt h7)
    rw [Nat.two_mul, Nat.add_right_comm]
  rw [KCode.regs, Prog.whole, app_lines, List.flatMap_append] at hr
  rw [p.whole_length] at h1
  rcases List.mem_append.mp hr with hr | hr
  · refine fits (hp.code_inside.regs r hr) (n := p.code.lines.length) ?_ ((Nat.le_add_right _ _).trans h1)
    refine (low_lines p.number p.main [] p.base).trans (Nat.add_le_add_left ?_ _)
    rw [p.code_lead, Prog.linesOf, app_lines, app_lines, List.length_append, List.length_append]
    exact (Nat.le_add_right _ _).trans (Nat.le_add_left _ _)
  · obtain ⟨b, hb, h4⟩ : ∃ b ∈ p.crew, r ∈ (p.crewCode b).regs := by
      clear h1
      generalize p.crew = bs at hr
      induction bs with
      | nil => cases hr
      | cons b l ih =>
        rw [List.map_cons, List.foldr_cons, app_lines, List.flatMap_append] at hr
        rcases List.mem_append.mp hr with hr | hr
        · exact ⟨b, List.mem_cons_self, hr⟩
        · obtain ⟨b', h5, h6⟩ := ih hr
          exact ⟨b', List.mem_cons_of_mem _ h5, h6⟩
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hb
    refine fits ((hp.crew_inside hi).regs r h4) (n := (p.crewCode b).lines.length) ?_
      ((le_sum (List.mem_map_of_mem hb)).trans ((Nat.le_add_left _ _).trans h1))
    refine (low_lines (p.crewNumber b) b [] p.base).trans (Nat.add_le_add_left ?_ _)
    rw [Prog.crewCode, pickLines]
    have h7 : (b.low (p.crewNumber b) [] p.base).1.lines.length ≤
        (requireAll ((List.range p.statics.length).map (· + 1)) (p.linesOf (p.crewNumber b) b)).lines.length := by
      refine Nat.le_trans ?_ (requireAll_length _ _)
      rw [Prog.linesOf, app_lines, List.length_append]
      exact Nat.le_add_right _ _
    split
    · exact h7
    · refine h7.trans (Nat.le_succ_of_le ?_)
      exact (Nat.le_succ _).trans (pickAll_length (.atom (.more (.unlock 0) rfl) _) _ _)

end Gabbro.Core.Lang.M0a
