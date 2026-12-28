module

public import Core.Lang.M0a.Proofs.Bounds.TollBody
public import Core.Lang.M0a.Proofs.Bounds.Score
public import Core.Lang.M0a.Proofs.Decls.Whole

/-
  The code of context 0 is a closed road: from its first instruction to the jump to itself behind the call that ends
  it (`Prog.paved_alone`, `Prog.paved_main`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core

variable {l hi : Nat} {b : Bool} {p : Prog}

theorem linear_prologue (i : S.SInstr) (h : linear i = true) (n : Nat) :
    ((prologueAt i n).all fun x => linear x.1) = true := by
  rw [prologueAt, List.all_append, Bool.and_eq_true_iff]
  constructor
  · simp only [plain, List.map_cons, List.map_nil, List.all_cons, List.all_nil, h]
    rfl
  · split <;> rfl

/-- The code that ends a context goes nowhere behind itself. -/
theorem road_end (m : Option S.SOp) (l : Nat) (b : Bool) : Road (stopI m l) l (l + 5) b true := by
  have h1 : Road (plain [.movRI .rdi 0, .movRI .rsi 0, .movRI .rdx 0] ++ [(.movRI .rax 4, m)] ++
      [((.syscall, none) : S.SInstr × Option S.SOp)] ++ []) l (l + 5) b true :=
    .flatToll (c₁ := plain [.movRI .rdi 0, .movRI .rsi 0, .movRI .rdx 0] ++ [(.movRI .rax 4, m)]) (c₂ := []) rfl rfl b
  have h2 : AllAt (fun a x => Leap (l + 5) a x) (l + 5) [((.jmp (l + 5), none) : S.SInstr × Option S.SOp)] :=
    ⟨leap_stay, trivial⟩
  exact h1.append (.ahead h2 true) (Nat.le_refl _)

/-- Lines that end with the end of their context, behind instructions that go on one by one. -/
theorem road_whole {c : SCode} (hc : (c.all fun x => linear x.1) = true) {k : KCode} (ht : k.Tolled)
    (hl : k.All Atom.Loose) (size : Nat → Nat) (m : Around) (tmp : Nat) :
    let e := c ++ (k.app (.atom .stop .done)).image size m tmp c.length
    ∃ T, OnS.Paved (fun a => e[a]?) T e.length := by
  intro e
  have he : e = c ++ (k.image size m tmp c.length ++
      (KCode.atom .stop .done).image size m tmp (c.length + (k.image size m tmp c.length).length)) := by
    show c ++ _ = _
    rw [image_app]
  generalize hq : c.length + (k.image size m tmp c.length).length = q at he
  obtain ⟨d, h1, h2, h3⟩ : ∃ d : SCode, (KCode.atom .stop .done).image size m tmp q = d ∧
      d.length = (d.length - 1) + 1 ∧ ∀ b, Road d q (q + (d.length - 1)) b true := by
    cases hy : m.yard with
    | none =>
      refine ⟨stopI m.mark q, ?_, rfl, road_end m.mark q⟩
      show Atom.image size m .stop q ++ [] = _
      rw [List.append_nil, Atom.image, Around.stop, hy]
    | some y =>
      refine ⟨endI m.mark q, ?_, rfl, fun b => ?_⟩
      · show Atom.image size m .stop q ++ [] = _
        rw [List.append_nil, Atom.image, Around.stop, hy]
      · exact .append (c₁ := [(.mfence, none)]) (.flat rfl (Nat.le_refl _) b) (road_end m.mark (q + 1) b)
          (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) _)
  rw [h1] at he
  have hn : e.length = q + (d.length - 1) + 1 := by
    rw [he, List.length_append, List.length_append, ← hq]
    omega
  have r1 := image_road size m tmp k ht hl c.length false
  rw [hq] at r1
  have r2 : Road (k.image size m tmp c.length ++ d) c.length (q + (d.length - 1)) false true :=
    .append (by rw [hq]; exact r1) (by rw [hq]; exact h3 _) (by rw [hq]; exact Nat.le_add_right _ _)
  have r3 : Road (c ++ (k.image size m tmp c.length ++ d)) 0 (q + (d.length - 1)) false true :=
    .append (b₁ := false) (.flat hc (Nat.le_refl _) false) (by rw [Nat.zero_add]; exact r2)
      (by rw [Nat.zero_add, ← hq]; omega)
  rw [← he] at r3
  obtain ⟨T, t1, _, t3⟩ := r3
  refine ⟨T, ?_, fun a x hx => ?_⟩
  · cases h : T 0 with
    | false => rfl
    | true => cases t1 h
  · have h4 := t3 a x hx
    rw [Nat.zero_add] at h4
    rw [hn, Nat.add_sub_cancel]
    exact ⟨hn ▸ (List.getElem?_eq_some_iff.mp hx).1, h4⟩

theorem Prog.entry_loose (h : p.Lockless) : p.lowBody.1.All Atom.Loose := by
  have h1 : p.code.All Atom.Tame := (KCode.All.of_app (Prog.whole_tame h)).1
  rw [p.code_split h.locks] at h1
  refine (KCode.All.of_app h1).1.mono fun a ha => ?_
  cases a with
  | more x _ => cases x <;> first | exact ha.elim | trivial
  | _ => trivial

theorem Prog.entry_tolled (h : p.locks = []) : p.lowBody.1.Tolled := by
  rw [p.lowBody_main h]
  exact (low_loops (num := p.number) p.main (vs := []) (n := 0)).1

/-- The image of a program of one context is a closed road. -/
theorem Prog.paved_alone (h : p.Lockless) :
    ∃ T, OnS.Paved (fun a => p.code.fullImage[a]?) T p.code.fullImage.length := by
  have h1 := road_whole (linear_prologue (.movRI .rbp ownBase) rfl p.code.slots) (p.entry_tolled h.locks)
    (p.entry_loose h) p.code.sizeReg (ownEnd p.code.slots) p.code.tmp
  rw [← p.code_split h.locks] at h1
  exact h1

/-- The code of context 0 in the image of a program of several is a closed road. -/
theorem Prog.paved_main (h : p.Lockless) :
    ∃ T, OnS.Paved (fun a => p.code.mainImage[a]?) T p.code.mainImage.length := by
  have h1 := road_whole (linear_prologue (.movRI .rbp (8 * p.code.yard.base)) rfl p.code.words)
    (p.entry_tolled h.locks) (p.entry_loose h) p.code.sizeReg ⟨(ownEnd p.code.words).mark, some p.code.yard⟩ p.code.tmp
  rw [← p.code_split h.locks] at h1
  exact h1

end Gabbro.Core.Lang.M0a
