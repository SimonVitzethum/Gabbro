module

public import Core.Lang.M0a.Proofs.Image.Cast.Text.Names
public import Core.Lang.M0a.Proofs.Image.Cast.Text.Sizes
public import Core.Lang.M0a.Proofs.Image.Sim.Start
public import Core.Lang.M0a.Proofs.Image.Whole
public import Core.Lang.M0a.Proofs.Image.Several.Text.Encodes

/-
  Every instruction of the image of a program that starts contexts has an encoding (`Prog.Ok.crew_encodes`), if what its
  lines name of the other contexts has one.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core
open Gabbro.Core.Lang.M0a.OnS (inside_regs inside_count)

variable {p : Prog} {k : KCode} {m : Around} {i : S.SInstr} {n l off : Nat}

/-- Moving code changes no more than the targets of its jumps. -/
theorem encodable_reloc (i : S.SInstr) (off : Nat) : (i.reloc off).encodable = i.encodable := by cases i <;> rfl

theorem layout_encoded {T : String → SCode} : ∀ (fs : List String) (off : Nat), (∀ f ∈ fs, Encoded (T f)) →
    Encoded (S.layout T off fs)
  | [], _, _ => fun _ h => nomatch h
  | f :: fs, off, h => by
    rw [S.layout]
    refine .append (fun x hx => ?_) (layout_encoded fs _ fun g hg => h g (List.mem_cons_of_mem _ hg))
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact (encodable_reloc y.1 off).trans (h f List.mem_cons_self y hy)

/-- The first instructions of a context and its lines. -/
theorem context_encoded {c : SCode} (hc : Encoded c) (hk : k.slots ≤ 2 ^ 27)
    (hf : ∀ a, KLine.atom a ∈ k.lines → m.Fits a) : Encoded (c ++ k.image k.sizeReg m k.tmp l) := by
  have h1 : k.regCount ≤ 2 ^ 28 := by
    have h2 : k.regCount - 5 ≤ 2 ^ 27 := (Nat.le_add_right _ k.depth).trans hk
    exact (Nat.sub_le_iff_le_add.mp h2).trans (Nat.le_of_ble_eq_true rfl)
  have h3 : k.tmp + k.depth ≤ 2 ^ 28 := hk.trans (Nat.le_of_ble_eq_true rfl)
  have h4 : ∀ r, InReach (k.sizeReg r) := fun r =>
    sizeReg_lt (Nat.two_pow_pos 28) (inside_regs fun x hx => Nat.lt_of_lt_of_le ((inside_count k).regs x hx) h1) r
  exact .append hc (sits_image h1 h3 h4 k l _ (inside_count k)
    (fun x hx => (foldl_max _ 0).2 _ (List.mem_map_of_mem hx)) (Nat.le_refl _) hf).encoded

/-- What is known of the locks below `N` and of the contexts the lines name has an encoding, so each line has one. -/
theorem fits_yard {y : Yard} {o : Option S.SOp} {N : Nat} (hl : k.All (Atom.LockUnder N))
    (h1 : ∀ l, l < N → y.node l < 2 ^ 28 ∧ y.before l < 2 ^ 28 ∧ 8 * y.tail l < 2 ^ 64)
    (h4 : ∀ a c, y.cell a = some c → 8 * c < 2 ^ 64)
    (h : ∀ r ∈ k.names, y.entry r < 2 ^ 64 ∧ y.stack r < 2 ^ 64 ∧ y.kid r < 2 ^ 28)
    (h5 : ∀ r ∈ k.names, y.ctx r < 2 ^ 64) (a : Atom)
    (ha : KLine.atom a ∈ k.lines) : (⟨o, some y⟩ : Around).Fits a := by
  have hn := hl.lines ha
  unfold Around.Fits
  split
  · intro y' e
    cases e
    exact h _ (List.mem_flatMap.mpr ⟨_, ha, List.mem_cons_self⟩)
  · intro y' e
    cases e
    exact ⟨h5 _ (List.mem_flatMap.mpr ⟨_, ha, List.mem_cons_self⟩),
      (h _ (List.mem_flatMap.mpr ⟨_, ha, List.mem_cons_self⟩)).2.2⟩
  · intro y' e
    cases e
    exact h1 _ hn
  · intro y' e
    cases e
    exact ⟨(h1 _ hn).1, (h1 _ hn).2.1⟩
  · exact h4 _
  · exact h4 _
  · exact h4 _
  · trivial

section locks

variable {N : Nat}

/-- The words of the locks have an address. -/
theorem lock_word (h : l ≤ textLimit + 1) : 8 * (lockWord l + 2) < 2 ^ 64 := by
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_left 3 h) _)
    2)) ?_
  rw [textLimit, ownBase]
  exact Nat.le_of_ble_eq_true rfl

/-- What the lines know of the locks. -/
theorem yard_locks (k : KCode) (own : Nat) (h : k.filled ≤ 7 * textLimit + 7) (hl : l < textLimit + 2) :
    (k.yardAt own).node l < 2 ^ 28 ∧ (k.yardAt own).before l < 2 ^ 28 ∧ 8 * (k.yardAt own).tail l < 2 ^ 64 := by
  have h1 : k.words ≤ 7 * textLimit + 7 := ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans h
  have h2 : 9 * textLimit + 10 < 2 ^ 28 := by
    rw [textLimit]
    exact Nat.le_of_ble_eq_true rfl
  have h3 : k.words + 2 * l + 1 ≤ 9 * textLimit + 10 := by
    have h4 : 2 * l ≤ 2 * textLimit + 2 := Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ hl)
    rw [show 9 * textLimit = 7 * textLimit + 2 * textLimit from Nat.add_mul 7 2 _]
    generalize 7 * textLimit = a at h1 ⊢
    generalize 2 * textLimit = b at h4 ⊢
    generalize 2 * l = c at h4 ⊢
    omega
  exact ⟨Nat.lt_of_le_of_lt (Nat.le_of_succ_le h3) h2, Nat.lt_of_le_of_lt h3 h2, Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left 8 (Nat.le_add_right _ 2)) (lock_word (Nat.le_of_lt_succ hl))⟩

theorem yard_cells (k : KCode) (own : Nat) (h : k.latchEnd ≤ textLimit + 1) (a c : Nat)
    (hc : (k.yardAt own).cell a = some c) : 8 * c < 2 ^ 64 := by
  replace hc : (if 0 < a ∧ a < k.latchEnd then some (lockWord a + 2) else none) = some c := hc
  split at hc
  · rename_i h1
    cases hc
    exact lock_word ((Nat.le_of_lt h1.2).trans h)
  · cases hc

/-- The first instructions of a context. -/
theorem enter_encoded (hi : Straight i) (k : KCode) (own : Nat) (h : k.filled ≤ 7 * textLimit + 7)
    (hl : k.latchEnd ≤ textLimit + 1) : Encoded (k.enter i (k.yardAt own)) := by
  refine .append (homes_encoded hi fun l h1 => ⟨?_, ?_⟩) fun x hx => (straight_prologue hi _ x hx).1
  all_goals have h2 := KCode.lt_latchEnd (KCode.mem_takes.mp h1)
  · refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 ((Nat.add_le_add_left (Nat.le_of_lt h2) _).trans h)) ?_
    rw [textLimit]
    exact Nat.le_of_ble_eq_true rfl
  · exact (yard_locks k own h (Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le h2 hl))).1

theorem lead_encoded (k : KCode) (own : Nat) (h : k.filled ≤ 7 * textLimit + 7) (hl : k.latchEnd ≤ textLimit + 1) :
    Encoded (k.lead (k.yardAt own)) := by
  have h2 : ∀ {l}, l ≤ k.latchEnd → 8 * (lockWord l + 2) < 2 ^ 64 := fun h => lock_word (h.trans hl)
  refine .append (opens_encoded fun l h1 => ?_) (enter_encoded (straight_movRI _ ?_) k own h hl)
  · have h3 := h2 (Nat.le_of_lt (List.mem_range.mp h1))
    exact ⟨Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 (Nat.le_add_right _ 2)) h3,
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 (Nat.le_succ _)) h3⟩
  · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 (Nat.le_add_right _ 2)) (h2 (Nat.le_refl _))

end locks

theorem worker_filled {k : KCode} (h : k.filled ≤ workerWords) : k.filled ≤ 7 * textLimit + 7 := by
  refine h.trans ?_
  rw [workerWords, textLimit]
  exact Nat.le_of_ble_eq_true rfl

/-- **Every instruction of the image has an encoding.** -/
theorem Prog.Ok.crew_encodes (hp : p.Ok) (hc : p.crew ≠ [])
    (h : ∀ r ∈ p.code.names, p.code.yard.entry r < 2 ^ 64 ∧ p.code.yard.stack r < 2 ^ 64 ∧ p.code.yard.kid r < 2 ^ 28) :
    Encoded (srules.code p.text) := by
  obtain ⟨f, gs, h1, h2, -, h3, h4⟩ := hp.forms_crew hc
  have hs : p.locks.length + 1 ≤ textLimit + 2 := Nat.succ_le_succ (hp.locks_short.trans (Nat.le_succ _))
  rw [S.Rules.code, srules_forms, h1]
  refine layout_encoded _ _ (List.forall_mem_cons.mpr ⟨?_, fun g hg => ?_⟩) <;> rw [srules_template]
  · have hw : ∀ r, p.code.litOf r < 2 ^ 64 :=
      litOf_word (p.codeOf_zero ▸ hp.codeWords (p.mem_contexts.mpr (.inl rfl)))
    rw [h2]
    have hu := hp.code_lockUnder 0
    rw [p.codeOf_zero] at hu
    refine context_encoded (lead_encoded _ _ hp.filled_main hp.latch_main) (hp.slots_main.trans ?_)
      (fits_yard hu (fun l hl => yard_locks _ _ hp.filled_main (Nat.lt_of_lt_of_le hl hs))
          (yard_cells _ _ hp.latch_main) h fun r _ => hw r)
    rw [textLimit]
    exact Nat.le_of_ble_eq_true rfl
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
    have hb := List.getElem?_eq_getElem (h3 ▸ hj)
    obtain ⟨g', h5, h6⟩ := h4 j _ hb
    rw [List.getElem?_eq_getElem hj] at h5
    cases h5
    have hm := List.mem_of_getElem? hb
    have hu := hp.code_lockUnder (p.firstStarted + j)
    have hw := hp.latch_short (p.firstStarted + j)
    rw [p.codeOf_started hb] at hu hw
    have hf := (hp.fitsWorker hm).2
    have hf' := worker_filled hf
    rw [h6]
    refine .append (context_encoded (enter_encoded (straight_movRR _ _) _ _ hf' hw) ((KCode.slots_filled _).trans
      (hf.trans (by rw [workerWords]; exact Nat.le_of_ble_eq_true rfl)))
      (fits_yard hu (fun l hl => yard_locks _ _ hf' (Nat.lt_of_lt_of_le hl hs)) (yard_cells _ _ hw)
        (fun r hr => ?_) fun r hr => ?_))
      fun x hx => ?_
    · rw [hp.nameless hm] at hr
      cases hr
    · rw [hp.nameless hm] at hr
      cases hr
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      rw [List.eq_of_mem_replicate hy]
      rfl

end Gabbro.Core.Lang.M0a
