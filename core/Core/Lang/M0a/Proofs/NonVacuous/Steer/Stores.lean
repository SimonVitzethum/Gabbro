module

public import Core.Lang.M0a.Proofs.NonVacuous.Steer.Flow

/-
  Legs of the list of a run on S that fail at a store faults steer to: of a value a loader left, into a region that may
  not hold it, and into memory that keeps it when the program ends.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

section

variable {p : String} {a b : Nat}

theorem access_store {tr : S.STrace} {img : S.SImage} {i k : Nat} {s : S.SState} {t : S.Thread} {r : S.GReg} {o : S.Mem}
    (h : tr[i]? = some (s, .exec k a)) (ht : s.threads k = some t) (hc : img.code a = some (.store o r)) :
    ∃ m, tr.access img i = some ⟨k, t.addr o, true, t.reg r, false, m⟩ := by
  unfold S.STrace.access
  rw [h]
  dsimp only
  rw [ht, Option.bind_some, hc]
  exact ⟨_, rfl⟩

theorem label_store {tr : S.STrace} {img : S.SImage} {i k : Nat} {s : S.SState} {t : S.Thread} {r : S.GReg} {o : S.Mem}
    (h : tr[i]? = some (s, .exec k a)) (ht : s.threads k = some t) (hc : img.code a = some (.store o r)) :
    tr.writeLabel img i = (tr.taint img i).reg k r ||| (tr.taint img i).reg k o.base ||| (tr.taint img i).pc k := by
  unfold S.STrace.writeLabel
  rw [h]
  dsimp only
  rw [ht, hc]

/-- The label of a store is above that of its value and that of its address. -/
theorem label_above {x y z : Nat} : x ≤ x ||| y ||| z ∧ y ≤ x ||| y ||| z :=
  ⟨Nat.le_trans Nat.left_le_or Nat.left_le_or, Nat.le_trans Nat.right_le_or Nat.left_le_or⟩

/-- A visit of an allocation, then a visit of a store. -/
abbrev filled (p : String) (a b : Nat) (s : S.SState) (t : S.Thread) : S.STrace :=
  visited p .rdi 8 a [(s, .glitchPc 0 .rax 0 b flat), (putT s (jumped t .rax 0 b), .exec 0 b)]

theorem filled_quiet {i : Nat} {s : S.SState} {t : S.Thread} : ¬ S.CrashBetween (filled p a b s t) 1 i := by
  rintro ⟨c, _, h1, -, h3⟩
  match c with
  | 0 => cases h1
  | 1 => exact Nat.lt_irrefl 1 h1
  | 2 => cases h3
  | 3 => cases h3
  | _ + 4 => cases h3

theorem filled_left {w : Nat} {s : S.SState} {t : S.Thread} (hc : (stage.simage p).code a = some (.movRI .rcx w)) :
    ((filled p a b s t).taint (stage.simage p) 3).reg 0 .rax = 1 <<< 64 := by
  show (S.Taint.step _ (S.Taint.step _ (S.Taint.step _ S.Taint.start _) _) _).reg 0 .rax = _
  rw [taint_fault, taint_move (d := .rcx) (q := .rax) (w := w) (t := jumped (first p) .rdi 8 a) rfl hc (fun h => nomatch h),
    taint_fault]
  exact left_label fun h => nomatch h

/-- The store writes what a loader left into the public region the allocation made. -/
theorem filled_fails {w k q : Nat} {s : S.SState} {t : S.Thread}
    (M : AtMark (stage.simage p) a (.alloc .rax .rdi 0 k q)) (hc : (stage.simage p).code a = some (.movRI .rcx w))
    (W : AtStore (stage.simage p) b .rax .rcx) : ¬ S.StoresWithinLabel (filled p a b s t) (stage.simage p) := by
  intro h
  obtain ⟨m, hx⟩ := access_store (tr := filled p a b s t) (i := 3) (t := jumped t .rax 0 b) rfl rfl W.code
  rw [addr_jumped _ _ _ nought_word] at hx
  have hA : S.Allocates (filled p a b s t) (stage.simage p) 1 0 8 0 := ⟨_, _, _, visit_op M _ _ _ _ _⟩
  have h1 := h.1 3 _ hx rfl 1 0 8 0 hA (Nat.le_refl 0) (Nat.le_refl 8)
    ⟨_, _, _, hA, .po (k := 0) (by omega) rfl rfl filled_quiet, filled_quiet, fun f h1 h2 _ => ?_⟩
  · rw [label_store (i := 3) (t := jumped t .rax 0 b) rfl rfl W.code] at h1
    have h2 := Nat.le_trans (label_above).2 (Nat.le_of_eq (h1.symm.trans (Nat.and_zero _)))
    exact Nat.not_lt.mpr (Nat.le_trans (Nat.le_of_eq (filled_left hc).symm) h2) left_pos
  · match f with
    | 0 => cases h1
    | 1 => exact absurd h1 (Nat.lt_irrefl 1)
    | 2 => exact False.elim (by rcases h2 with ⟨_, h2⟩ | h2 | h2 <;> cases h2)
    | 3 => exact .inl rfl
    | _ + 4 => exact False.elim (by rcases h2 with ⟨_, h2⟩ | h2 | h2 <;> cases h2)

theorem steer_storesWithinLabel (L : Driven p) {w k q : Nat} (M : AtMark (stage.simage p) a (.alloc .rax .rdi 0 k q))
    (hc : (stage.simage p).code a = some (.movRI .rcx w)) (W : AtStore (stage.simage p) b .rax .rcx) : SRefuted 25 := by
  have he : (S.SInstr.movRI .rcx w).encodable = true := by
    obtain ⟨_, _, h1, h2⟩ := M.code
    rw [hc] at h1
    cases h1
    exact h2
  have U := ((on_start (textHost p)).jumped .rdi 8 a).moved .rcx w
  exact .of_inner L (tr := filled p a b _ _)
    (.cons ((on_start _).jump .rdi (small_word (Nat.le_of_ble_eq_true rfl)) M.near)
      (.cons (((on_start (textHost p)).jumped .rdi 8 a).move hc he) (.cons (U.jump .rax nought_word W.near)
        (.cons ((U.jumped .rax 0 b).store W.code rfl) (.nil _))))) rfl (filled_fails M hc W)

/-- A store, then the end of the program. -/
abbrev ending (p : String) (a b : Nat) (s : S.SState) (t : S.Thread) : S.STrace :=
  visited p .rcx 1 a [(s, .glitchPc 0 .rax 0 b flat), (putT s (jumped t .rax 0 b), .trap 0)]

theorem ending_fails {s s' : S.SState} {t : S.Thread} (W : AtStore (stage.simage p) a .rax .rcx)
    (hd : ¬ S.InDurable (stage.simage p) 0) (h0 : s'.mem 0 = 1) :
    ¬ S.Erasure (ending p a b s t) (stage.simage p) s' := by
  intro h
  obtain ⟨m, hx⟩ := access_store (tr := ending p a b s t) (i := 1) (t := jumped (first p) .rcx 1 a) rfl rfl W.code
  have h2 := (h.2.2.2.1 3 0 0 _ rfl).2.2.2.1 1 0 0 (by omega) (.inl ⟨_, hx, rfl, rfl, rfl, ?_⟩)
    0 (Nat.le_refl 0) (Nat.succ_pos 7) hd
  · exact Nat.one_ne_zero (h0.symm.trans h2)
  · rw [label_store (i := 1) (t := jumped (first p) .rcx 1 a) rfl rfl W.code]
    refine Nat.lt_of_lt_of_le left_pos (Nat.le_trans (Nat.le_of_eq ?_) (label_above).1)
    show _ = (S.Taint.step _ S.Taint.start _).reg 0 .rcx
    rw [taint_fault]
    exact (left_label (q := .rcx) fun h => nomatch h).symm

/-- The first thread starts with zero registers under the generic host. -/
theorem first_reg (p : String) (q : S.GReg) : (first p).reg q = 0 := Nat.zero_mod _

theorem ending_buf (p : String) (a b : Nat) :
    (jumped (stored (jumped (first p) .rcx 1 a) ⟨.rax, 0⟩ .rcx) .rax 0 b).buf = [⟨0, S.bytesOf 1⟩] := by
  show [S.Pending.mk (S.word ((first p).reg .rax + 0)) (S.bytesOf (S.word 1))] = _
  rw [first_reg, show S.word (0 + 0) = 0 from Nat.zero_mod _,
    show S.word 1 = 1 from Nat.mod_eq_of_lt (small_word (Nat.le_of_ble_eq_true rfl))]

theorem ending_mem {l : List S.Pending} (h : l = [⟨0, S.bytesOf 1⟩]) (m : S.Bytes)
    (st : List (Option Nat × Nat × Nat × List Nat)) : (S.drainAll 0 l m st).1 0 = 1 := by
  subst h
  show S.Pending.apply ⟨0, S.bytesOf 1⟩ m 0 = 1
  unfold S.Pending.apply
  exact (if_pos ⟨Nat.le_refl 0, Nat.succ_pos 7⟩).trans rfl

/-- A value a loader left stands in memory when the program ends. -/
theorem steer_erasure (L : Driven p) (W : AtStore (stage.simage p) a .rax .rcx)
    (hb : (stage.simage p).code b = none) (nb : b < 2 ^ 64) (hd : ¬ S.InDurable (stage.simage p) 0) : SRefuted 7 := by
  have U := (on_start (textHost p)).jumped .rcx 1 a
  have U' := U.put (t' := stored (jumped (first p) .rcx 1 a) ⟨.rax, 0⟩ .rcx) (b := a + 1) rfl rfl rfl
    (Nat.succ_le_succ (Nat.zero_le 6))
  refine .of_inner L (tr := ending p a b _ _)
    (.cons ((on_start _).jump .rcx (small_word (Nat.le_of_ble_eq_true rfl)) W.near) (.cons (U.store W.code rfl)
      (.cons (U'.jump .rax nought_word nb) (.cons ((U'.jumped .rax 0 b).trap hb) (.nil _))))) rfl
    (ending_fails W hd ?_)
  exact ending_mem (ending_buf p a b) (S.SState.start (textHost p)).mem (S.SState.start (textHost p)).stale

end

end Gabbro.Core.Lang.M0a
