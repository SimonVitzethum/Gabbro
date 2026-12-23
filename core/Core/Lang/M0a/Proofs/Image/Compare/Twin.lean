module

public import Core.Lang.M0a.Proofs.Image.Compare.Mate
public import Core.Lang.M0a.Proofs.Image.Compare.Follow

/-
  The twin of a machine that runs an image: its thread has no store under way, its memory is what the thread of the
  first machine reads, and it may differ in what a call left in `rcx` and `r11`. It stands on any processor.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal

/-- `s'` is a twin of `s`, which runs the code `c`. -/
structure Twin (c : SCode) (s s' : S.SState) (t t' : S.Thread) (b : Bool) : Prop where
  only : s.threads = fun j => if j = 0 then some t else none
  only' : s'.threads = fun j => if j = 0 then some t' else none
  mate : Mate b t t'
  small : ∀ g, t.reg g < 2 ^ 64
  small' : ∀ g, t'.reg g < 2 ^ 64
  scans : scan b (c.drop t.rip) = true
  buf : t'.buf = []
  mem : s'.mem = t.view s.mem
  starts : s'.starts = s.starts
  mapped : s'.mapped = s.mapped
  offer : s'.offer = s.offer
  hist : s'.hist = s.hist
  still : s.stopping = []
  still' : s'.stopping = []
  flushing : s'.flushing = []

variable {k : KCode} {c : SCode} {img : S.SImage} {os : S.Os} {hw hw' : S.SHw} {s s' s₁ : S.SState}
  {t t' : S.Thread} {b : Bool} {e : S.SEv}

theorem only_set {th : Nat → Option S.Thread} (h : th = fun j => if j = 0 then some t else none) (u : S.Thread) :
    (fun j => if j = 0 then some u else th j) = fun j => if j = 0 then some u else none := by
  subst h
  funext j
  show (if j = 0 then some u else if j = 0 then some t else none) = _
  by_cases h0 : j = 0
  · rw [if_pos h0, if_pos h0]
  · rw [if_neg h0, if_neg h0, if_neg h0]

theorem Twin.at (h : Twin c s s' t t' b) {j : Nat} {u : S.Thread} (hu : s.threads j = some u) : j = 0 ∧ u = t := by
  rw [h.only] at hu
  replace hu : (if j = 0 then some t else none) = some u := hu
  by_cases h0 : j = 0
  · rw [if_pos h0] at hu
    exact ⟨h0, (Option.some.inj hu).symm⟩
  · rw [if_neg h0] at hu
    cases hu

theorem Twin.first (h : Twin c s s' t t' b) : s.threads 0 = some t := by rw [h.only]; rfl

theorem Twin.first' (h : Twin c s s' t t' b) : s'.threads 0 = some t' := by rw [h.only']; rfl

theorem Twin.view' (h : Twin c s s' t t' b) : t'.view s'.mem = t.view s.mem := by
  rw [S.Thread.view, h.buf, ← h.mem]
  rfl

theorem Twin.free' (h : Twin c s s' t t' b) : 0 ∉ s'.stopping.map Prod.fst := by
  rw [h.still']
  exact List.not_mem_nil

/-- A step of the first machine that leaves its thread and what the thread sees alone. -/
theorem Twin.idle (h : Twin c s s' t t' b) (h1 : s₁.threads = s.threads) (h2 : s₁.mem = s.mem)
    (h3 : s₁.starts = s.starts) (h4 : s₁.mapped = s.mapped) (h5 : s₁.offer = s.offer) (h6 : s₁.hist = s.hist)
    (h7 : s₁.stopping = s.stopping) : Twin c s₁ s' t t' b :=
  ⟨h1.trans h.only, h.only', h.mate, h.small, h.small', h.scans, h.buf, by rw [h2]; exact h.mem, h.starts.trans h3.symm,
    h.mapped.trans h4.symm, h.offer.trans h5.symm, h.hist.trans h6.symm, h7.trans h.still, h.still', h.flushing⟩

/-- What the scan knows of the instruction the thread is at. -/
theorem at_code (H : Host (treeImg k) img os hw) {rip : Nat} {i : S.SInstr} (hi : img.code rip = some i)
    (hs : scan b (k.fullImage.drop rip) = true) : ∃ m, k.fullImage[rip]? = some (i, m) ∧ img.ann rip = m ∧
      readable b (uses i) = true ∧ readable b (markUses m) = true ∧
      scan (known b i) (k.fullImage.drop (rip + 1)) = true := by
  rw [H.code] at hi
  obtain ⟨⟨i', m⟩, h1, rfl⟩ := Option.map_eq_some_iff.mp hi
  have h1 : k.fullImage[rip]? = some (i', m) := h1
  obtain ⟨h2, h3⟩ := List.getElem?_eq_some_iff.mp h1
  rw [List.drop_eq_getElem_cons h2, h3] at hs
  obtain ⟨h4, h5⟩ := Bool.and_eq_true_iff.mp hs
  have part : ∀ {u w : List S.GReg}, (∀ g ∈ u, g ∈ w) → readable b w = true → readable b u = true := by
    intro u w huw hw
    obtain ⟨h6, h7⟩ := Bool.and_eq_true_iff.mp hw
    refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
    · cases h8 : u.contains S.GReg.r11 with
      | false => rfl
      | true => rw [List.contains_iff_mem.mpr (huw _ (List.contains_iff_mem.mp h8))] at h6; cases h6
    · cases h8 : u.contains S.GReg.rcx with
      | false => rfl
      | true => rw [List.contains_iff_mem.mpr (huw _ (List.contains_iff_mem.mp h8))] at h7; exact h7
  refine ⟨m, h1, ?_, part (fun g => List.mem_append_left _) h4,
    part (fun g => List.mem_append_right _) h4, h5⟩
  rw [H.ann]
  show (k.fullImage[rip]?).bind Prod.snd = m
  rw [h1]
  rfl

/-- Where the code goes on after an instruction, the scan goes on. -/
theorem scan_next {rip r : Nat} {i : S.SInstr} {m : Option S.SOp} (hc : k.fullImage[rip]? = some (i, m))
    (hn : scan (known b i) (k.fullImage.drop (rip + 1)) = true) (hr : r = rip + 1 ∨ goes (i, m) = some r) :
    scan (known b i) (k.fullImage.drop r) = true := by
  rcases hr with rfl | hr
  · exact hn
  · exact scan_mono ((scan_full k).2 r (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hc, hr⟩))

/-- Twins show the same at a step whose own record is the same. -/
theorem Twin.acts (h : Twin c s s' t t' b) (hr : S.stepRecord img [(s', e)] 0 = S.stepRecord img [(s, e)] 0) (x : Nat) :
    actBy img x (s', e) = actBy img x (s, e) := by
  have h1 : ∀ j, S.STrace.ctx [(s', e)] img 0 j = S.STrace.ctx [(s, e)] img 0 j := fun j => by
    show (s'.threads j).bind _ = (s.threads j).bind _
    rw [h.only, h.only']
    show (if j = 0 then some t' else none).bind (fun t => img.decl.ctxOf t.entry) =
      (if j = 0 then some t else none).bind _
    split
    · exact congrArg img.decl.ctxOf h.mate.entry
    · rfl
  rw [actBy, actBy]
  simp only [h1, hr]
  rfl

/-- The operation of a step where twins stand. -/
theorem Twin.op (h : Twin c s s' t t' b) (hm : Marking (img.ann t.rip))
    (hr : readable b (markUses (img.ann t.rip)) = true) :
    ((img.ann t'.rip).map fun o => o.read t') = (img.ann t.rip).map fun o => o.read t := by
  rw [h.mate.rip]
  cases ha : img.ann t.rip with
  | none => rfl
  | some o =>
    rw [ha] at hm hr
    exact congrArg some (h.mate.mark hm hr)

end Gabbro.Core.Lang.M0a.OnS
