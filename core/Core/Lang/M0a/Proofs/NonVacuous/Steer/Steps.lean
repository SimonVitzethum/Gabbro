module

public import Core.Lang.M0a.Proofs.NonVacuous.Steer.Marks
public import Core.Lang.M0a.Proofs.Image.Compare.Follow

/-
  Legs of the list of a run on S that fail in a run faults steer to more than a mark: with a trap, a crash, an act of a
  party outside, or a count of steps, words and bytes.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

section

variable {p : String} {a b : Nat} {r : S.GReg} {v : Nat}

/-- The visit of the instruction at `a` in a longer run. -/
abbrev visited (p : String) (r : S.GReg) (v a : Nat) (rest : S.STrace) : S.STrace :=
  (S.SState.start (textHost p), .glitchPc 0 r v a flat) ::
    (putT (S.SState.start (textHost p)) (jumped (first p) r v a), .exec 0 a) :: rest

/-- An instruction that adds to a word at a register, with a mark. -/
structure AtLocked (img : S.SImage) (a : Nat) (o : S.SOp) : Prop where
  code : ∃ l m r, img.code a = some (.locked l m r) ∧ (S.SInstr.locked l m r).encodable = true
  mark : img.ann a = some o
  near : a < 2 ^ 64

/-- A lock released that no step took. -/
theorem steer_lockDiscipline (L : Driven p) {l : Nat} (M : AtLocked (stage.simage p) a (.release l)) : SRefuted 3 := by
  obtain ⟨_, _, _, hc, he⟩ := M.code
  obtain ⟨s, hs⟩ := ((on_start (textHost p)).jumped .rax 0 a).locked rfl hc he
  refine .of_inner L (tr := visited p .rax 0 a []) (.cons ((on_start _).jump .rax nought_word M.near)
    (.cons hs (.nil _))) rfl fun h => ?_
  obtain ⟨c, _, h0, h1, _⟩ := (show S.LockDiscipline _ _ from h).2.1 1 0 l rfl
    ((op_exec (t := jumped (first p) .rax 0 a) rfl rfl).trans (by rw [M.mark]; rfl))
  obtain rfl := Nat.lt_one_iff.mp h0
  cases h1

/-- A thread that ends with a lock. -/
theorem steer_noLeak (L : Driven p) {l q : Nat} (M : AtMark (stage.simage p) a (.acquire l q))
    (hb : (stage.simage p).code b = none) (nb : b < 2 ^ 64) : SRefuted 6 := by
  obtain ⟨s, t, U, -, -, hs⟩ := visit p M .rax nought_word
  have V := U.jumped .rax 0 b
  refine .of_inner L (tr := visited p .rax 0 a [(s, .glitchPc 0 .rax 0 b flat), (putT s (jumped t .rax 0 b), .trap 0)])
    (hs.append (.cons (U.jump .rax nought_word nb) (.cons (V.trap hb) (.nil _)))) rfl fun h => ?_
  refine (show S.NoLeak _ _ _ from h).2 3 0 (.inr (.inl (.inr (.inl ⟨0, _, rfl, congrArg some V.runs, rfl, rfl⟩))))
    l 1 q ⟨by omega, rfl, visit_op M _ _ _ _ _, ?_, ?_⟩
  · rintro ⟨c, _, h1, h2, h3⟩
    obtain rfl : c = 2 := by omega
    cases h3
  · intro c h1 h2 h3
    obtain rfl : c = 2 := by omega
    cases h3

/-- The thread of the first context stands in domain `0` where no step changes the domain. -/
theorem in_domain {tr : S.STrace} {img : S.SImage} {i : Nat} {t : S.Thread} (hn : ∀ c d, tr.op img c ≠ some (.switchDomain d))
    (ht : tr.threadAt i 0 = some t) (he : t.entry = (0, 0)) (hc : img.decl.ctxOf (0, 0) = some 0)
    (hd : img.decl.domain0 0 = 0) : S.DomainAt tr img 0 i 0 :=
  .inr ⟨fun c d _ _ h => absurd h (hn c d), 0, by rw [S.STrace.ctx, ht]; exact (congrArg _ he).trans hc, hd⟩

/-- One instruction in a domain that may take none. -/
theorem steer_budgetsMet (L : Driven p) {o : S.SOp} (M : AtMark (stage.simage p) a o)
    (ho : ∀ t d, o.read t ≠ .switchDomain d) (hc : (stage.simage p).decl.ctxOf (0, 0) = some 0)
    (hd : (stage.simage p).decl.domain0 0 = 0) (hb : (stage.simage p).decl.budget 0 = some 0) : SRefuted 16 := by
  obtain ⟨s, t, -, -, -, hs⟩ := visit p M .rax nought_word
  refine .of_inner L hs rfl fun h => ?_
  have hn : ∀ c d, S.STrace.op (visited p .rax 0 a []) (stage.simage p) c ≠ some (.switchDomain d) := fun c d h1 => by
    rcases visit_marks M (S.SState.start (textHost p)) (S.SState.start (textHost p)) (jumped (first p) .rax 0 a)
      (r := .rax) (v := 0) (b := a) c with h2 | h2
    · rw [h1] at h2
      cases h2
    · rw [h1] at h2
      exact ho _ _ (Option.some.inj h2).symm
  exact Nat.not_succ_le_zero 0 ((show S.BudgetsMet _ _ from h) 0 0 hb [1] (List.nodup_singleton 1)
    (fun i j hi hj => by
      obtain rfl := List.mem_singleton.mp hi
      obtain rfl := List.mem_singleton.mp hj
      rintro ⟨c, _, h1, h2, _⟩
      omega)
    fun i hi => by
      obtain rfl := List.mem_singleton.mp hi
      exact ⟨0, rfl, in_domain hn rfl rfl hc hd⟩)

/-- One instruction under a lock that allows none. -/
theorem steer_holdWithin (L : Driven p) {l q : Nat} (M : AtMark (stage.simage p) a (.acquire l q))
    (hc : (stage.simage p).decl.ctxOf (0, 0) = some 0) (hd : (stage.simage p).decl.domain0 0 = 0)
    (hb : (stage.simage p).decl.holdLimit l = some 0) : SRefuted 17 := by
  obtain ⟨s₁, t₁, s, hs, he⟩ := visits p M .rax nought_word
  refine .of_inner L hs rfl fun h => ?_
  have K := visits_op M (S.SState.start (textHost p)) (S.SState.start (textHost p)) s₁ s₁ (jumped (first p) .rax 0 a)
    (jumped t₁ .rax 0 a) (r := .rax) (v := 0) (b := a)
  have hn : ∀ c x, S.STrace.op _ (stage.simage p) c = some x → x = .acquire l q := fun c x h1 => by
    by_cases c1 : c = 1
    · subst c1
      exact Option.some.inj (h1.symm.trans (K 0).1)
    · by_cases c3 : c = 3
      · subst c3
        exact Option.some.inj (h1.symm.trans (K 0).2.1)
      · rw [(K c).2.2 c1 c3] at h1
        cases h1
  have hn' : ∀ c d, S.STrace.op _ (stage.simage p) c ≠ some (.switchDomain d) := fun c d h1 => by cases hn c _ h1
  refine Nat.not_succ_le_zero 0 ((show S.HoldWithin _ _ from h).1 1 0 l q 0 rfl (K 0).1 hb [3]
    (List.nodup_singleton 3) fun m hm => ?_)
  obtain rfl := List.mem_singleton.mp hm
  refine ⟨by omega, ?_, ⟨0, 0, in_domain hn' rfl rfl hc hd, rfl, in_domain hn' rfl he hc hd⟩,
    fun j _ _ _ h1 => by cases hn j _ h1⟩
  rintro ⟨c, _, h1, h2, h3⟩
  rcases (by omega : c = 2 ∨ c = 3) with rfl | rfl <;> cases h3

/-- A region in a domain that may have none. -/
theorem steer_memoryWithin (L : Driven p) {base : S.GReg} {l k q : Nat}
    (M : AtMark (stage.simage p) a (.alloc base r l k q))
    (hc : (stage.simage p).decl.ctxOf (0, 0) = some 0) (hd : (stage.simage p).decl.domain0 0 = 0)
    (hb : (stage.simage p).decl.memLimit 0 = some 0) : SRefuted 8 := by
  obtain ⟨s₁, t₁, s, hs, he⟩ := visits p M r (v := 8) (small_word (Nat.le_of_ble_eq_true rfl))
  refine .of_inner L hs rfl fun h => ?_
  have K := visits_op M (S.SState.start (textHost p)) (S.SState.start (textHost p)) s₁ s₁ (jumped (first p) r 8 a)
    (jumped t₁ r 8 a) (r := r) (v := 8) (b := a)
  have hn : ∀ c x, S.STrace.op _ (stage.simage p) c = some x → ∃ b s l k q y, x = .alloc b s l k q y := fun c x h1 => by
    by_cases c1 : c = 1
    · subst c1
      exact ⟨_, _, _, _, _, _, Option.some.inj (h1.symm.trans (K 0).1)⟩
    · by_cases c3 : c = 3
      · subst c3
        exact ⟨_, _, _, _, _, _, Option.some.inj (h1.symm.trans (K 0).2.1)⟩
      · rw [(K c).2.2 c1 c3] at h1
        cases h1
  have hs8 : (jumped (first p) r 8 a).reg r = 8 := (if_pos rfl).trans (Nat.mod_eq_of_lt (small_word (by omega)))
  have h1 := (K 0).1
  have hA : S.Allocates _ (stage.simage p) 1 _ _ l := ⟨_, _, _, h1⟩
  have h2 := (show S.MemoryWithin _ _ from h).2 3 0 0 hb [1] (List.nodup_singleton 1) fun c hm => by
    obtain rfl := List.mem_singleton.mp hm
    refine ⟨_, _, _, 0, hA, rfl, in_domain (fun c d h1 => ?_) rfl rfl hc hd, _, _, _, hA,
      .po (k := 0) (by omega) rfl rfl ?_, ?_, fun f _ h2 _ => ?_⟩
    · obtain ⟨_, _, _, _, _, _, h2⟩ := hn c _ h1
      cases h2
    · rintro ⟨c, _, h1, h2, h3⟩
      obtain rfl : c = 2 := by omega
      cases h3
    · rintro ⟨c, _, h1, h2, h3⟩
      obtain rfl : c = 2 := by omega
      cases h3
    · exfalso
      rcases h2 with ⟨_, h2⟩ | h2 | h2 <;> obtain ⟨_, _, _, _, _, _, h3⟩ := hn f _ h2 <;> cases h3
  rw [List.map_cons, List.map_nil, h1] at h2
  have h3 : ((jumped (first p) r 8 a).reg r + 7) / 8 + 0 ≤ 0 := h2
  rw [hs8] at h3
  exact Nat.not_succ_le_zero 0 h3

end

end Gabbro.Core.Lang.M0a
