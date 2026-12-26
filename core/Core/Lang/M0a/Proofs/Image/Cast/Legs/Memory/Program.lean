module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Memory.Within
public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Regions.Program
public import Core.Lang.M0a.Proofs.Image.Regions.Program

/-
  The memory limit an accepted program declares has room for what its contexts take (`Prog.Ok.budget`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

theorem sum_under {α : Type} {f g : α → Nat} : ∀ l : List α, (∀ a ∈ l, f a ≤ g a) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => Nat.le_refl 0
  | a :: l, h => by
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self) (sum_under l fun b hb => h b (List.mem_cons_of_mem _ hb))

variable {p : Prog} (hp : p.Ok)

include hp in
/-- The registers of context 0 behind those of the machine are registers its body takes. -/
theorem Prog.Ok.tmp_le : p.code.tmp ≤ p.lowBody.2 := by
  have h1 : p.code.regCount ≤ max (p.locks.length + 4) p.lowBody.2 := foldl_regs_le _ 0 (Nat.zero_le _)
      hp.code_inside.regs
  have h2 : p.base ≤ p.lowBody.2 := low_le p.number p.main [] p.base
  rw [KCode.tmp, cellRegs]
  by_cases h : p.locks = []
  · rw [h, List.length_nil] at h1
    omega
  · rw [Prog.base, if_neg fun hn => h (List.isEmpty_iff.mp hn)] at h2
    omega

include hp in
/-- The words of the locks and of context 0 fit into the pages the limit counts for them. -/
theorem Prog.Ok.room_le : wholePages p.code.room ≤ p.frame := by
  refine wholePages_mono ?_
  rw [KCode.room, KCode.words, KCode.slots, Nat.add_comm (3 * _)]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hp.tmp_le _) _) _

/-- What a context may take of the host, with a page for the place of each lock it takes. -/
def Prog.takesAt (p : Prog) (c : Ctx) : Nat := roomWith (p.roomAt c) (p.numberAt c)

include hp in
theorem Prog.Ok.limit_sum : p.limit = (p.contexts.map p.takesAt).sum + (p.contexts.map p.frameAt).sum +
    p.locks.length := by
  rw [hp.limitRight.2.1, ← sum_add]
  rfl

theorem Prog.sum_frames (p : Prog) : (p.contexts.map p.frameAt).sum = p.frame + workerWords * p.crew.length := by
  rw [Prog.contexts, List.map_cons, List.sum_cons, sum_offset (h := fun _ => workerWords) _ _
    fun i _ _ => if_neg (p.started_ne i), sum_same]
  rfl

/-- The regions of a program at fixed places: the private memory of its contexts, and the places of its locks. -/
def Prog.fixedAt (p : Prog) : List (Nat × Nat) :=
  p.contexts.map (fun c => (p.baseOf c, (p.codeOf c).words)) ++
    (List.range p.code.latchEnd).map fun a => (lockWord a + 2, 1)

include hp in
theorem Prog.Ok.fixed_sum : (p.fixedAt.map Prod.snd).sum ≤ (p.contexts.map p.frameAt).sum := by
  have h1 : (((List.range p.code.latchEnd).map fun a => (lockWord a + 2, 1)).map Prod.snd).sum = p.code.latchEnd := by
    rw [List.map_map]
    exact (sum_same 1 _).trans ((Nat.one_mul _).trans List.length_range)
  have h2 : (((List.range p.crew.length).map (p.firstStarted + ·)).map fun c => (p.codeOf c).words).sum ≤
      (((List.range p.crew.length).map (p.firstStarted + ·)).map p.frameAt).sum := sum_under _ fun c hc => by
    have h3 : c ≠ 0 := by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
      exact p.started_ne i
    obtain ⟨h4, h5⟩ := (hp.limitRight.2.2 c (List.mem_cons_of_mem _ hc)).2.2.1 h3
    rw [h4]
    exact h5
  have h3 := (le_wholePages _).trans hp.room_le
  rw [Prog.fixedAt, List.map_append, List.sum_append, h1, List.map_map, Prog.contexts, List.map_cons, List.map_cons,
    List.sum_cons, List.sum_cons]
  have h4 : (p.codeOf 0).words = p.code.words := by rw [p.codeOf_zero]
  have h5 : p.frameAt 0 = p.frame := if_pos rfl
  rw [KCode.room] at h3
  rw [h5]
  have h6 : (Prod.snd ∘ fun c => (p.baseOf c, (p.codeOf c).words)) 0 = p.code.words := h4
  rw [h6]
  refine Nat.le_trans (Nat.le_of_eq (Nat.add_right_comm _ _ _)) (Nat.add_le_add ?_ h2)
  rw [Nat.add_comm]
  exact (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (Nat.succ_pos 2)) _).trans h3

/-- The words of `x` pages. -/
theorem page_words (x : Nat) : (x * 4096 + 7) / 8 = 512 * x := by
  rw [show x * 4096 = 8 * (512 * x) from (Nat.mul_comm x (8 * 512)).trans (Nat.mul_assoc 8 512 x),
    Nat.mul_add_div (Nat.succ_pos 7)]
  rfl

theorem pages_after {io : S.SysIO} (h : io.pageBytes = 4096) (n m : Nat) :
    io.mappedWords (pageBytes n + 8 * workerWords * m) = wholePages n + workerWords * m := by
  have h1 : pageBytes n + 8 * workerWords * m = ((8 * n + 4095) / 4096 + 8 * m) * 4096 := by
    rw [Nat.add_mul, Nat.mul_right_comm 8 m 4096]
    rfl
  rw [S.SysIO.mappedWords, h, h1, wholePages_eq, pages_twice, page_words, page_words, Nat.mul_add,
    ← Nat.mul_assoc]
  rfl

namespace OnS

variable (hc : p.code.alone = false) (M : CodeModel) (ho : M.ownMemory = ownMemory)

include hp hc ho in
theorem Prog.Ok.loaded_le (d : Nat) : S.loadedWords (M.simage p.text) d ≤ (p.contexts.map p.frameAt).sum := by
  rw [S.loadedWords]
  split
  · have h1 : (M.simage p.text).loaded = _ := loaded_crew hp hc M ho
    have h2 : (M.simage p.text).io = (contractOf p.text).io := by
      rw [CodeModel.simage, image_io, CodeModel.scontract]
    rw [h2, h1, List.map_singleton, List.sum_singleton, pages_after (contractOf_page _), p.sum_frames]
    exact Nat.add_le_add_right hp.room_le _
  · exact Nat.zero_le _

include hc ho in
/-- **The declared limit has room for what the contexts take**, next to what the image is loaded with. -/
theorem Prog.Ok.budget : (p.cast hp).Budget (M.simage p.text) p.takesAt p.contexts p.fixedAt where
  asked h hs := (hp.spot h (Regs.begin_new _) hs).2.1
  all _ h := h
  fixed c r h hf := by
    rcases hf with ⟨rfl, _⟩ | ⟨rfl, h1, a, h2⟩
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨c, h, rfl⟩)
    · obtain ⟨_, h3, h4⟩ := cell_part h2
      refine List.mem_append_right _ (List.mem_map.mpr ⟨a, List.mem_range.mpr (p.codeOf_zero ▸ h3), ?_⟩)
      exact Prod.ext h4.symm h1.symm
  pages d lim h := by
    rw [simage_memLimit] at h
    obtain ⟨_, h1⟩ := Headed.memLimit hp.headed h
    have h2 := Prog.Ok.loaded_le hp hc M ho d
    have h3 := hp.limit_sum
    omega
  words d lim h := by
    rw [simage_memLimit] at h
    obtain ⟨_, h1⟩ := Headed.memLimit hp.headed h
    have h2 := hp.fixed_sum
    have h3 := hp.limit_sum
    omega

end OnS

end Gabbro.Core.Lang.M0a
