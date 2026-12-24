module

public import Core.Lang.M0a.Proofs.Image.Cast.Sizes
public import Core.Lang.M0a.Proofs.Image.Sim.Start
public import Core.Lang.M0a.Proofs.Image.Whole

/-
  Every instruction of the image of a program that starts contexts has an encoding (`Prog.Ok.crew_encodes`), if what its
  lines name of the other contexts has one.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core
open Gabbro.Core.Lang.M0a.OnS (inside_regs inside_count)

variable {p : Prog} {k : KCode} {m : Around} {i : S.SInstr} {n l off : Nat}

/-- Each instruction of the code has an encoding. -/
def Encoded (c : SCode) : Prop := ∀ x ∈ c, x.1.encodable = true

theorem Encoded.append {a b : SCode} (ha : Encoded a) (hb : Encoded b) : Encoded (a ++ b) :=
  fun x hx => (List.mem_append.mp hx).elim (ha x) (hb x)

theorem Sits.encoded {c : SCode} {hi : Nat} (h : Sits c l hi) : Encoded c := fun x hx => by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
  exact (h j x hj).1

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
theorem context_encoded (hi : Straight i) (hk : k.slots ≤ 2 ^ 27) (hf : ∀ a, KLine.atom a ∈ k.lines → m.Fits a) :
    Encoded (prologueAt i n ++ k.image k.sizeReg m k.tmp l) := by
  have h1 : k.regCount ≤ 2 ^ 28 := by
    have h2 : k.regCount - 5 ≤ 2 ^ 27 := (Nat.le_add_right _ k.depth).trans hk
    exact (Nat.sub_le_iff_le_add.mp h2).trans (Nat.le_of_ble_eq_true rfl)
  have h3 : k.tmp + k.depth ≤ 2 ^ 28 := hk.trans (Nat.le_of_ble_eq_true rfl)
  have h4 : ∀ r, InReach (k.sizeReg r) := fun r =>
    sizeReg_lt (Nat.two_pow_pos 28) (inside_regs fun x hx => Nat.lt_of_lt_of_le ((inside_count k).regs x hx) h1) r
  exact .append (fun x hx => (straight_prologue hi n x hx).1) (sits_image h1 h3 h4 k l _ (inside_count k)
    (fun x hx => (foldl_max _ 0).2 _ (List.mem_map_of_mem hx)) (Nat.le_refl _) hf).encoded

/-- A line that names no context fits what is known of any. -/
theorem fits_yard {y : Yard} {o : Option S.SOp} (h1 : ∀ l, y.node l = 0) (h2 : ∀ l, y.before l = 0)
    (h3 : ∀ l, y.tail l = 0)
    (h : ∀ r ∈ k.names, y.entry r < 2 ^ 64 ∧ y.stack r < 2 ^ 64 ∧ y.kid r < 2 ^ 28) (a : Atom)
    (ha : KLine.atom a ∈ k.lines) : (⟨o, some y⟩ : Around).Fits a := by
  unfold Around.Fits
  split
  · intro y' e
    cases e
    exact h _ (List.mem_flatMap.mpr ⟨_, ha, List.mem_cons_self⟩)
  · intro y' e
    cases e
    exact (h _ (List.mem_flatMap.mpr ⟨_, ha, List.mem_cons_self⟩)).2.2
  · intro y' e
    cases e
    rw [h1, h2, h3]
    exact ⟨Nat.two_pow_pos 28, Nat.two_pow_pos 28, Nat.two_pow_pos 64⟩
  · intro y' e
    cases e
    rw [h1, h2]
    exact ⟨Nat.two_pow_pos 28, Nat.two_pow_pos 28⟩
  · trivial

/-- **Every instruction of the image has an encoding.** -/
theorem Prog.Ok.crew_encodes (hp : p.Ok) (hc : p.crew ≠ [])
    (h : ∀ r ∈ p.code.names, p.code.yard.entry r < 2 ^ 64 ∧ p.code.yard.stack r < 2 ^ 64 ∧ p.code.yard.kid r < 2 ^ 28) :
    Encoded (srules.code p.text) := by
  obtain ⟨f, gs, h1, h2, -, h3, h4⟩ := hp.forms_crew hc
  rw [S.Rules.code, srules_forms, h1]
  refine layout_encoded _ _ (List.forall_mem_cons.mpr ⟨?_, fun g hg => ?_⟩) <;> rw [srules_template]
  · rw [h2]
    exact context_encoded (straight_movRI _ (Nat.le_of_ble_eq_true rfl))
      (hp.words_main.1.trans (by rw [textLimit]; exact Nat.le_of_ble_eq_true rfl))
      (fits_yard (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) h)
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
    have hb := List.getElem?_eq_getElem (h3 ▸ hj)
    obtain ⟨g', h5, h6⟩ := h4 j _ hb
    rw [List.getElem?_eq_getElem hj] at h5
    cases h5
    have hm := List.mem_of_getElem? hb
    rw [h6]
    refine .append (context_encoded (straight_movRR _ _)
      ((hp.fitsWorker hm).2.trans (by rw [workerWords]; exact Nat.le_of_ble_eq_true rfl))
      (fits_yard (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun r hr => ?_)) fun x hx => ?_
    · rw [hp.nameless hm] at hr
      cases hr
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      rw [List.eq_of_mem_replicate hy]
      rfl

end Gabbro.Core.Lang.M0a
