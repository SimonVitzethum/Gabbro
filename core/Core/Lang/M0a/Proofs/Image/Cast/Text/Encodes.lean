module

public import Core.Lang.M0a.Proofs.Image.Cast.Text.Names
public import Core.Lang.M0a.Proofs.Image.Cast.Text.Sizes
public import Core.Lang.M0a.Proofs.Image.Sim.Start
public import Core.Lang.M0a.Proofs.Image.Whole
public import Core.Lang.M0a.Proofs.Image.Several.Text.Encodes

/-
  Every instruction of the image of a program that starts contexts has an encoding and goes on inside the image
  (`Prog.Ok.crew_sits`), if what its lines name of the other contexts has an encoding.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core
open Gabbro.Core.Lang.M0a.OnS (inside_regs inside_count)

variable {p : Prog} {k : KCode} {m : Around} {i : S.SInstr} {n l off : Nat}

/-- The code goes on inside itself from its first address on, and each of its instructions has an encoding. -/
def Rounded (c : SCode) : Prop := ∃ n, c.length = n + 1 ∧ Sits c 0 n

theorem Rounded.encoded {c : SCode} (h : Rounded c) : Encoded c := fun _ hx =>
  let ⟨_, _, h1⟩ := h
  let ⟨i, h2⟩ := List.mem_iff_getElem?.mp hx
  (h1 i _ h2).1

/-- Moving code changes no more than the targets of its jumps. -/
theorem encodable_reloc (i : S.SInstr) (off : Nat) : (i.reloc off).encodable = i.encodable := by cases i <;> rfl

theorem succs_reloc (i : S.SInstr) (off a : Nat) :
    (i.reloc off).succsClosed (off + a) = (i.succsClosed a).map (· + off) := by
  have h : off + a + 1 = a + 1 + off := by rw [Nat.add_assoc, Nat.add_comm]
  cases i <;> first
    | rfl
    | exact congrArg ([·]) h
    | exact congrArg ([_, ·]) h

/-- Forms laid one behind the other go on inside the whole. -/
theorem layout_sits {T : String → SCode} : ∀ (fs : List String) (off : Nat), (∀ f ∈ fs, Rounded (T f)) →
    ∀ (i : Nat) x, (S.layout T off fs)[i]? = some x → x.1.encodable = true ∧
      ∀ t ∈ x.1.succsClosed (off + i), off ≤ t ∧ t < off + (S.layout T off fs).length
  | [], _, _, _, _, h => nomatch h
  | f :: fs, off, h, i, x, hx => by
    rw [S.layout] at hx ⊢
    rw [List.length_append, List.length_map]
    by_cases hi : i < ((T f).map fun p => (p.1.reloc off, p.2)).length
    · rw [List.getElem?_append_left hi, List.getElem?_map] at hx
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
      obtain ⟨n, h1, h2⟩ := h f List.mem_cons_self
      obtain ⟨h3, h4⟩ := h2 i y hy
      refine ⟨(encodable_reloc _ _).trans h3, fun t ht => ?_⟩
      rw [succs_reloc] at ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      have h5 := h4 u (by rwa [Nat.zero_add])
      exact ⟨Nat.le_add_left _ _, by omega⟩
    · have hi := Nat.not_lt.mp hi
      rw [List.getElem?_append_right hi] at hx
      rw [List.length_map] at hi hx
      obtain ⟨h1, h2⟩ := layout_sits fs (off + (T f).length) (fun g hg => h g (List.mem_cons_of_mem _ hg)) _ x hx
      refine ⟨h1, fun t ht => ?_⟩
      have h3 := h2 t (by rwa [Nat.add_assoc, Nat.add_sub_cancel' hi])
      exact ⟨(Nat.le_add_right _ _).trans h3.1, by omega⟩

/-- The last instructions of a context end in a jump to itself. -/
theorem stop_sits (m : Around) (l : Nat) : ∃ n, (m.stop l).length = n + 1 ∧ Sits (m.stop l) l (l + n) := by
  cases hy : m.yard with
  | none =>
    rw [stop_alone hy]
    exact ⟨5, rfl, sits_stop⟩
  | some y =>
    have h : m.stop l = endI m.mark l := by
      unfold Around.stop
      rw [hy]
    rw [h]
    exact ⟨6, rfl, end_sits⟩

/-- The first instructions of a context and its lines, which end with a `stop`. -/
theorem context_sits {c : SCode} (hc : ∀ x ∈ c, Straight x.1) (he : k.Ending) (hk : k.slots ≤ 2 ^ 27)
    (hf : ∀ a, KLine.atom a ∈ k.lines → m.Fits a) : Rounded (c ++ k.image k.sizeReg m k.tmp c.length) := by
  have h1 : k.regCount ≤ 2 ^ 28 := by
    have h2 : k.regCount - 5 ≤ 2 ^ 27 := (Nat.le_add_right _ k.depth).trans hk
    exact (Nat.sub_le_iff_le_add.mp h2).trans (Nat.le_of_ble_eq_true rfl)
  have h3 : k.tmp + k.depth ≤ 2 ^ 28 := hk.trans (Nat.le_of_ble_eq_true rfl)
  have h4 : ∀ r, InReach (k.sizeReg r) := fun r =>
    sizeReg_lt (Nat.two_pow_pos 28) (inside_regs fun x hx => Nat.lt_of_lt_of_le ((inside_count k).regs x hx) h1) r
  have h5 : ∀ x ∈ k.lines, x.depth ≤ k.depth := fun x hx => (foldl_max _ 0).2 _ (List.mem_map_of_mem hx)
  have h6 := (inside_count k).regs
  generalize k.sizeReg = size, k.tmp = tmp, k.depth = D, k.regCount = N at h1 h3 h4 h5 h6 ⊢
  obtain ⟨b, rfl⟩ := he
  have hb : ∀ x ∈ b.lines, x ∈ b.whole.lines := fun x hx => by
    rw [KCode.whole, app_lines]
    exact List.mem_append_left _ hx
  have h7 := sits_image (m := m) h1 h3 h4 b c.length _ (inside_regs fun r hr => by
      obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp hr
      exact h6 r (List.mem_flatMap.mpr ⟨x, hb x hx, h⟩))
    (fun x hx => h5 x (hb x hx)) (Nat.le_refl _) fun a ha => hf a (hb _ ha)
  have h8 : b.whole.image size m tmp c.length = b.image size m tmp c.length ++
      m.stop (c.length + (b.image size m tmp c.length).length) := by
    rw [KCode.whole, image_app]
    exact congrArg (b.image size m tmp c.length ++ ·) (List.append_nil (m.stop _))
  obtain ⟨n, h9, h10⟩ := stop_sits m (c.length + (b.image size m tmp c.length).length)
  rw [h8]
  generalize b.image size m tmp c.length = d at h7 h9 h10 ⊢
  refine ⟨c.length + d.length + n, ?_, Sits.append (Sits.straight hc ?_) (Sits.append ?_ ?_)⟩
  · rw [List.length_append, List.length_append, h9, Nat.add_assoc, Nat.add_assoc]
  · rw [Nat.zero_add]
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  · rw [Nat.zero_add]
    exact h7.mono (Nat.le_add_right _ _)
  · rw [Nat.zero_add]
    exact h10

/-- Code filled up goes on inside itself. -/
theorem padded_sits {c : SCode} (h : Rounded c) : Rounded (padded c) := by
  obtain ⟨n, h1, h2⟩ := h
  refine ⟨n + (workerRoom - c.length), ?_, Sits.append (fun i x hx => ⟨(h2 i x hx).1, fun t ht =>
    ((h2 i x hx).2 t ht).trans (Nat.le_add_right _ _)⟩) fun i x hx => ?_⟩
  · rw [padded, plain, List.length_append, List.length_map, List.length_replicate, h1]
    exact Nat.add_right_comm _ _ _
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hx)
    cases List.eq_of_mem_replicate hy
    exact ⟨rfl, fun t ht => by cases List.mem_singleton.mp ht; exact Nat.zero_le _⟩

/-- The first instructions of a context and its lines, wherever they lie. -/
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
    (h1 : ∀ l, l < N → 8 * y.next l < 2 ^ 64 ∧ 8 * y.turn l < 2 ^ 64)
    (h2 : ∀ l, l < N → 8 * y.home l < 2 ^ 64) (h4 : ∀ a c, y.cell a = some c → 8 * c < 2 ^ 64)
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
    exact (h1 _ hn).2
  · exact h4 _
  · exact h4 _
  · exact h4 _
  · exact h4 _
  · intro y' e
    cases e
    exact h2 _ hn
  · intro y' e
    cases e
    exact h2 _ hn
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
theorem yard_locks (k : KCode) (own : Nat) (hl : l < textLimit + 2) :
    8 * (k.yardAt own).next l < 2 ^ 64 ∧ 8 * (k.yardAt own).turn l < 2 ^ 64 :=
  have h := lock_word (Nat.le_of_lt_succ hl)
  ⟨Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 (Nat.le_add_right _ 2)) h,
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 (Nat.le_succ _)) h⟩

theorem yard_homes (k : KCode) (own : Nat) (hl : l < textLimit + 2) : 8 * (k.yardAt own).home l < 2 ^ 64 :=
  lock_word (Nat.le_of_lt_succ hl)

theorem yard_cells (k : KCode) (own : Nat) (h : k.latchEnd ≤ textLimit + 1) (a c : Nat)
    (hc : (k.yardAt own).cell a = some c) : 8 * c < 2 ^ 64 := by
  replace hc : (if 0 < a ∧ a < k.latchEnd then some (lockWord a + 2) else none) = some c := hc
  split at hc
  · rename_i h1
    cases hc
    exact lock_word ((Nat.le_of_lt h1.2).trans h)
  · cases hc

/-- The first instructions of context `0`. -/
theorem lead_straight (k : KCode) (own : Nat) (hl : k.latchEnd ≤ textLimit + 1) :
    ∀ x ∈ k.lead (k.yardAt own), Straight x.1 :=
  straight_prologue (straight_movRI _ (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 (Nat.le_add_right _ 2))
    (lock_word hl))) _

end locks

/-- **The code of each context goes on inside itself, and every instruction of it has an encoding.** -/
theorem Prog.Ok.crew_rounded (hp : p.Ok) (hc : p.code.alone = false)
    (h : ∀ r ∈ p.code.names, p.code.yard.entry r < 2 ^ 64 ∧ p.code.yard.stack r < 2 ^ 64 ∧ p.code.yard.kid r < 2 ^ 28) :
    ∀ f ∈ formsOf p.text, Rounded (template f) := by
  obtain ⟨f, gs, h1, h2, -, h3, h4⟩ := hp.forms_crew hc
  have hs : p.locks.length + 1 ≤ textLimit + 2 := Nat.succ_le_succ (hp.locks_short.trans (Nat.le_succ _))
  rw [h1]
  refine List.forall_mem_cons.mpr ⟨?_, fun g hg => ?_⟩
  · have hw : ∀ r, p.code.litOf r < 2 ^ 64 :=
      litOf_word (p.codeOf_zero ▸ hp.codeWords (p.mem_contexts.mpr (.inl rfl)))
    rw [h2]
    have hu := hp.code_lockUnder 0
    rw [p.codeOf_zero] at hu
    refine context_sits (lead_straight _ _ hp.latch_main) p.code_ending (hp.slots_main.trans ?_)
      (fits_yard hu (fun l hl => yard_locks _ _ (Nat.lt_of_lt_of_le hl hs))
          (fun l hl => yard_homes _ _ (Nat.lt_of_lt_of_le hl hs)) (yard_cells _ _ hp.latch_main) h fun r _ => hw r)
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
    rw [h6]
    refine padded_sits (context_sits (straight_prologue (straight_movRR _ _) _) (p.crewCode_ending _)
      ((KCode.slots_words _).trans (hf.trans (by rw [workerWords]; exact Nat.le_of_ble_eq_true rfl)))
      (fits_yard hu (fun l hl => yard_locks _ _ (Nat.lt_of_lt_of_le hl hs))
        (fun l hl => yard_homes _ _ (Nat.lt_of_lt_of_le hl hs)) (yard_cells _ _ hw)
        (fun r hr => ?_) fun r hr => ?_))
    · rw [hp.nameless hm] at hr
      cases hr
    · rw [hp.nameless hm] at hr
      cases hr

/-- What the image of a program that starts contexts does at each address: its instruction has an encoding and goes on
    inside the image. -/
theorem Prog.Ok.crew_sits (hp : p.Ok) (hc : p.code.alone = false)
    (h : ∀ r ∈ p.code.names, p.code.yard.entry r < 2 ^ 64 ∧ p.code.yard.stack r < 2 ^ 64 ∧ p.code.yard.kid r < 2 ^ 28)
    {i : Nat} {x : S.SInstr × Option S.SOp} (hx : (srules.code p.text)[i]? = some x) :
    x.1.encodable = true ∧ ∀ t ∈ x.1.succsClosed i, t < (srules.code p.text).length := by
  rw [S.Rules.code, srules_forms, srules_template] at hx ⊢
  obtain ⟨h1, h2⟩ := layout_sits _ _ (hp.crew_rounded hc h) i x hx
  exact ⟨h1, fun t ht => Nat.zero_add (S.layout _ _ _).length ▸ (h2 t ((Nat.zero_add i).symm ▸ ht)).2⟩

/-- **Every instruction of the image has an encoding.** -/
theorem Prog.Ok.crew_encodes (hp : p.Ok) (hc : p.code.alone = false)
    (h : ∀ r ∈ p.code.names, p.code.yard.entry r < 2 ^ 64 ∧ p.code.yard.stack r < 2 ^ 64 ∧ p.code.yard.kid r < 2 ^ 28) :
    Encoded (srules.code p.text) := fun _ hx =>
  let ⟨_, h1⟩ := List.mem_iff_getElem?.mp hx
  (hp.crew_sits hc h h1).1

end Gabbro.Core.Lang.M0a
