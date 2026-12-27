module

public import Core.Trusted.Platform.S.Legs
public import Core.Trusted.Proofs.Platform.S.Satisfiable.SatisfiableSteps
import all Core.Trusted.Proofs.Platform.S.Satisfiable.SatisfiableSteps

/-
  Erasure on S at the end of a region: a program that ends a region without overwriting the secrets it stored there is
  refused, private memory included and whatever it does to the address later, and one that overwrites them is not. And
  the durable region has one owner in every start, so no creation of it for another owner is to be judged.
-/

@[expose] public section

namespace Gabbro.Core.S

variable {tr : STrace} {img : SImage}

/-- Happens-before goes forward in the trace. -/
theorem SHb.lt {i j : Nat} (h : SHb tr img i j) : i < j := by
  induction h with
  | po h _ _ _ => exact h
  | sync h => exact h.1
  | trans _ _ h1 h2 => exact Nat.lt_trans h1 h2

/-- A secret stored in a region, as no zero, and never overwritten by a zero between the store and the region's end is
    refused: no later mapping, allocation or zero at the address makes up for it. -/
theorem unerased_end_refused {s : SState} {f base c size label w k a : Nat} (hf : EndsRegion tr img f base)
    (hc : Allocates tr img c base size label) (hcf : c < f)
    (hlast : ∀ m s' l', c < m → m < f → ¬ Allocates tr img m base s' l') (hcw : c < w) (hwf : w < f)
    (hw : StoresSecret tr img w k a) (h1 : base ≤ a) (h2 : a < base + size)
    (hz : ∀ z b, w ≤ z → z < f → tr.access img z = some b → b.addr = a → b.value ≠ 0) : ¬ Erasure tr img s := by
  intro h
  obtain ⟨z, b, hb, _, hv, ha, hwz, hzf, _⟩ := h.1 f base c size label hf hc hcf hlast w k a hwf hw (.inl hcw) h1 h2
  exact hz z b (hwz.elim (fun h => h ▸ Nat.le_refl _) fun h => h.lt.le) hzf.lt hb ha hv

/-- A thread that exits with a secret in a register is refused. -/
theorem secret_at_exit_refused {s st : SState} {i k n r : Nat} {args : List Nat} {ps : List Pending} {q : GReg}
    (hi : tr[i]? = some (st, .call k n args r ps)) (he : tr.ends i k ∨ tr.endsEnd s i k)
    (hq : (tr.taint img i).reg k q % 2 ^ 64 ≠ 0) : ¬ Erasure tr img s :=
  fun h => hq ((h.2.2.1 i st k n args r ps hi he).1 q)

/-- An image that stores a register holding a secret in a private region and ends it; `z` overwrites the word before. -/
def spillImg (z : SInstr) : SImage := { witImg with
  code := fun a => if a = 0 then some (.movRI .rdi (2 ^ 32)) else if a = 1 then some (.movRI .rcx 0)
    else if a = 2 then some (.store ⟨.rdi, 0⟩ .rax) else if a = 3 then some z else some (.movRI .rax 0)
  ann := fun a => if a = 1 then some (.alloc .rdi .rsi 0 privateKind 0)
    else if a = 4 then some (.finishPrivate .rdi) else none }

/-- The run of `spillImg`, step by step. -/
def spillRun : STrace := (List.range 5).map fun i => (witState i, .exec 0 i)

/-- A label of one bit is above zero. -/
theorem bit_pos {n : Nat} : 0 < 1 <<< n ||| 0 ||| 0 := by
  rw [Nat.or_zero, Nat.or_zero, Nat.one_shiftLeft]
  exact Nat.pow_pos Nat.zero_lt_two

theorem spill_reg (z : SInstr) : (spillRun.taint (spillImg z) 2).reg 0 .rax = Taint.start.reg 0 .rax := rfl

theorem spill_start : Taint.start.reg 0 .rax = 1 <<< 64 := by
  show (if GReg.rax = GReg.rsp then 0 else 1 <<< 64) = 1 <<< 64
  exact if_neg (by decide)

theorem spill_base (z : SInstr) : (spillRun.taint (spillImg z) 2).reg 0 .rdi = 0 := rfl

theorem spill_pc (z : SInstr) : (spillRun.taint (spillImg z) 2).pc 0 = 0 := rfl

theorem spill_write (z : SInstr) : spillRun.writeLabel (spillImg z) 2 = (spillRun.taint (spillImg z) 2).reg 0 .rax |||
      (spillRun.taint (spillImg z) 2).reg 0 .rdi ||| (spillRun.taint (spillImg z) 2).pc 0 := rfl

/-- The spilled register holds a secret, as the loader left it. -/
theorem spill_label (z : SInstr) : 0 < spillRun.writeLabel (spillImg z) 2 := by
  rw [spill_write, spill_reg, spill_start, spill_base, spill_pc]
  exact bit_pos

theorem spill_store_label : spillRun.writeLabel (spillImg (.store ⟨.rdi, 0⟩ .rcx)) 3 = 0 := rfl

/-- Satisfiable: the spilled secret is overwritten with zero before its private region ends. -/
theorem erasure_end_erfuellbar : ∃ img tr s, Erasure tr img s ∧ (∃ w k a, StoresSecret tr img w k a) ∧
    ∃ f base, tr.op img f = some (.finishPrivate base) := by
  refine ⟨spillImg (.store ⟨.rdi, 0⟩ .rcx), spillRun, witState 5, ?_,
    ⟨2, 0, 2 ^ 32, .inl ⟨_, rfl, rfl, rfl, rfl, spill_label _⟩⟩, 4, 2 ^ 32, rfl⟩
  have hexec : ∀ i s e, spillRun[i]? = some (s, e) → i < 5 ∧ e = .exec 0 i := by
    intro i s e h
    match i, h with
    | 0, h => cases h; exact ⟨by decide, rfl⟩
    | 1, h => cases h; exact ⟨by decide, rfl⟩
    | 2, h => cases h; exact ⟨by decide, rfl⟩
    | 3, h => cases h; exact ⟨by decide, rfl⟩
    | 4, h => cases h; exact ⟨by decide, rfl⟩
    | i + 5, h => cases h
  refine ⟨?_, fun _ _ _ _ _ _ _ _ _ _ w st _ _ _ h => (by cases (hexec w st _ h).2), ?_, ?_, ?_⟩
  · intro f base c size label hf hc _ _ w k a hwf hw _ _ _
    have hw2 : w = 2 ∧ a = 2 ^ 32 := by
      rcases hw with ⟨acc, hacc, _, _, ha, hl⟩ | ⟨s, n, args, r, ps, _, h, _⟩
      · match w, hacc, hl with
        | 0, h, _ => cases h
        | 1, h, _ => cases h
        | 2, h, _ => cases h; exact ⟨rfl, ha.symm⟩
        | 3, _, hl => rw [spill_store_label] at hl; exact absurd hl (Nat.lt_irrefl 0)
        | 4, h, _ => cases h
        | w + 5, h, _ => cases h
      · cases (hexec w s _ h).2
    have hf4 : f = 4 := by
      match f, hf with
      | 0, h => rcases h with ⟨_, h⟩ | h | h <;> cases h
      | 1, h => rcases h with ⟨_, h⟩ | h | h <;> cases h
      | 2, h => rcases h with ⟨_, h⟩ | h | h <;> cases h
      | 3, h => rcases h with ⟨_, h⟩ | h | h <;> cases h
      | 4, _ => rfl
      | f + 5, h => rcases h with ⟨_, h⟩ | h | h <;> cases h
    obtain ⟨rfl, rfl⟩ := hw2
    subst hf4
    have hno : ∀ a b, ¬ CrashBetween spillRun a b := by
      rintro a b ⟨m, s, _, _, h⟩
      cases (hexec m s _ h).2
    exact ⟨3, _, rfl, rfl, rfl, rfl, .inr (.po (k := 0) (by decide) rfl rfl (hno _ _)), .po (k := 0) (by decide) rfl rfl (hno _ _),
      fun x _ _ ⟨_, _, hd, _⟩ => by cases hd⟩
  · intro i st k n args r ps h
    cases (hexec i st _ h).2
  · intro i k kt st h
    cases (hexec i st _ h).2
  · intro i k d' _ h
    match i, h with
    | 0, h => cases h
    | 1, h => cases h
    | 2, h => cases h
    | 3, h => cases h
    | 4, h => cases h
    | i + 5, h => cases h

/-- The same image without the overwriting store is refused. -/
theorem spill_unerased_refused (s : SState) : ¬ Erasure spillRun (spillImg (.movRI .rcx 0)) s := by
  refine unerased_end_refused (f := 4) (base := 2 ^ 32) (c := 1) (size := 4096) (label := 0) (w := 2) (k := 0)
    (a := 2 ^ 32) (.inr (.inr rfl)) ⟨_, _, _, rfl⟩ (by decide) ?_ (by decide) (by decide)
    (.inl ⟨_, rfl, rfl, rfl, rfl, spill_label _⟩) (Nat.le_refl _) (Nat.lt_add_of_pos_right (Nat.succ_pos 4095)) ?_
  · intro m s' l' h1 h2 h
    obtain ⟨_, _, _, h⟩ := h
    match m, h1, h2, h with
    | 2, _, _, h => cases h
    | 3, _, _, h => cases h
  · intro z b h1 h2 h
    have hz : z = 2 ∨ z = 3 := by omega
    rcases hz with rfl | rfl
    · cases h
      exact fun _ => by decide
    · cases h

/-- All allocations of the durable region are made in one domain, in every start: a creation of it for another owner is
    refused, as `CrashScoped` refuses it on A and B, so no erasure by such a creation is ever to be judged. -/
theorem durable_one_owner (h : MemSafe tr img) {b n c c' k k' d d' size size' l l' : Nat}
    (hd : img.decl.durable = some (b, n)) (hcc : c < c') (hc : Allocates tr img c (8 * b) size l)
    (hc' : Allocates tr img c' (8 * b) size' l') (hk : tr.thread c = some k) (hk' : tr.thread c' = some k')
    (hD : DomainAt tr img k c d) (hD' : DomainAt tr img k' c' d') : d = d' := by
  obtain ⟨_, _, _, hc⟩ := hc
  obtain ⟨_, _, _, hc'⟩ := hc'
  exact (h.2.2.1 c c' b n size l _ _ _ size' l' _ _ _ hd hcc hc hc').2.2 k k' d d' hk hk' hD hD'

/-- An image that, on one side of a branch on a secret which never comes back to the other, allocates private memory,
    writes zero to it and gives it back, again and again. -/
def loopImg : SImage := { witImg with
  code := fun a => if a = 0 then some (.movRI .rcx 0) else if a = 1 then some (.cmp .rax .rax)
    else if a = 2 then some (.jcc .e 6) else if a = 3 then some (.movRI .rbx 0)
    else if a = 4 then some (.store ⟨.rdi, 0⟩ .rcx) else if a = 5 then some (.jmp 3)
    else if a = 6 then some .syscall else none
  ann := fun a => if a = 3 then some (.alloc .rdi .rsi 0 privateKind 0)
    else if a = 5 then some (.finishPrivate .rdi) else none }

/-- Where the loop stands at step `i`. -/
def loopAt (i : Nat) : Nat := if i < 3 then i else 3 + i % 3

/-- The run of `n` rounds of the loop, step by step. -/
def loopRun (n : Nat) : STrace := (List.range (3 + 3 * n)).map fun i => (witState (loopAt i), .exec 0 (loopAt i))

theorem loop_step {n i : Nat} {p : SState × SEv} (h : (loopRun n)[i]? = some p) :
    i < 3 + 3 * n ∧ p = (witState (loopAt i), .exec 0 (loopAt i)) := by
  unfold loopRun at h
  rw [List.getElem?_map] at h
  obtain ⟨j, h1, h2⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.mp h1
  rw [List.getElem_range] at h4
  subst h4
  exact ⟨by rwa [List.length_range] at h3, h2.symm⟩

theorem loop_at {n i : Nat} (h : i < 3 + 3 * n) : (loopRun n)[i]? = some (witState (loopAt i), .exec 0 (loopAt i)) := by
  unfold loopRun
  rw [List.getElem?_map, List.getElem?_range h]
  rfl

theorem loop_places (i : Nat) :
    loopAt i = 0 ∨ loopAt i = 1 ∨ loopAt i = 2 ∨ loopAt i = 3 ∨ loopAt i = 4 ∨ loopAt i = 5 := by
  unfold loopAt
  split
  · next h =>
    match i, h with
    | 0, _ => exact .inl rfl
    | 1, _ => exact .inr (.inl rfl)
    | 2, _ => exact .inr (.inr (.inl rfl))
    | m + 3, h => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 3 m))
  · have h := Nat.mod_lt i (Nat.succ_pos 2)
    generalize i % 3 = r at h ⊢
    match r, h with
    | 0, _ => exact .inr (.inr (.inr (.inl rfl)))
    | 1, _ => exact .inr (.inr (.inr (.inr (.inl rfl))))
    | 2, _ => exact .inr (.inr (.inr (.inr (.inr rfl))))
    | m + 3, h => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 3 m))

/-- What the loop stores is zero. -/
theorem loop_access {n i : Nat} {a : SAccess} (h : (loopRun n).access loopImg i = some a) :
    a.writes = true ∧ a.value = 0 ∧ a.thread = 0 := by
  unfold STrace.access at h
  cases h1 : (loopRun n)[i]? with
  | none => rw [h1] at h; cases h
  | some p =>
    obtain ⟨-, rfl⟩ := loop_step h1
    rw [h1] at h
    rcases loop_places i with h2 | h2 | h2 | h2 | h2 | h2 <;> rw [h2] at h <;> cases h
    exact ⟨rfl, rfl, rfl⟩

theorem loop_calm {n a b : Nat} : ¬ CrashBetween (loopRun n) a b := by
  rintro ⟨m, s, _, _, h⟩
  cases (loop_step h).2

theorem loop_thread {n i : Nat} (h : i < 3 + 3 * n) : (loopRun n).thread i = some 0 := by
  unfold STrace.thread
  rw [loop_at h]
  rfl

theorem loop_length {n i : Nat} {o : SOpV} (h : (loopRun n).op loopImg i = some o) : i < 3 + 3 * n := by
  unfold STrace.op at h
  cases h1 : (loopRun n)[i]? with
  | none => rw [h1] at h; cases h
  | some p => exact (loop_step h1).1

theorem loop_end {n f b : Nat} (h : EndsRegion (loopRun n) loopImg f b) : f < 3 + 3 * n :=
  h.elim (fun ⟨_, h⟩ => loop_length h) fun h => h.elim loop_length loop_length

/-- **Zeros written under a secret branch are their own overwrite**, however often the loop runs. -/
theorem loop_erases (n : Nat) (s : SState) : Erasure (loopRun n) loopImg s := by
  refine ⟨?_, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => (by cases (loop_step h).2), ?_, ?_, ?_⟩
  · intro f base c size label hf _ _ _ w k a hwf hw _ _ _
    rcases hw with ⟨acc, hacc, hwr, -, ha, -⟩ | ⟨s, n, args, r, ps, _, h, _⟩
    · have h1 := loop_end hf
      exact ⟨w, acc, hacc, hwr, (loop_access hacc).2.1, ha, .inl rfl,
        .po hwf (loop_thread (hwf.trans h1)) (loop_thread h1) loop_calm, fun x _ _ ⟨_, _, hd, _⟩ => by cases hd⟩
    · cases (loop_step h).2
  · intro i st k n args r ps h
    cases (loop_step h).2
  · intro i k kt st h
    cases (loop_step h).2
  · intro i k d' _ h
    exfalso
    unfold STrace.op at h
    cases h1 : (loopRun n)[i]? with
    | none => rw [h1] at h; cases h
    | some p =>
      obtain ⟨-, rfl⟩ := loop_step h1
      rw [h1] at h
      rcases loop_places i with h2 | h2 | h2 | h2 | h2 | h2 <;> rw [h2] at h <;> cases h

/-- The branch of the loop has no join before its other side ends. -/
theorem loop_joinless (j : Nat) (hj : j ≠ 6) : sJoinAt loopImg.code 2 ≠ some j := by
  unfold sJoinAt
  split
  · next h =>
    intro he
    have h1 := (Classical.choose_spec h).1
    rw [Option.some.inj he] at h1
    obtain ⟨-, i, hi, hq⟩ := h1
    cases hi
    cases hq 6 List.mem_cons_self with
    | here => exact hj rfl
    | step _ h2 h3 => cases h2; exact h3 rfl
  · intro h; cases h

/-- And the zero is a secret store: the last one of the loop has no later overwrite, and needs none. -/
theorem loop_stores_secret : StoresSecret (loopRun 1) loopImg 4 0 (2 ^ 32) := by
  refine .inl ⟨_, rfl, rfl, rfl, rfl, ?_⟩
  have h : (loopRun 1).writeLabel loopImg 4 = ((loopRun 1).taint loopImg 4).reg 0 .rcx |||
    ((loopRun 1).taint loopImg 4).reg 0 .rdi ||| ((loopRun 1).taint loopImg 4).pc 0 := rfl
  have h1 : ((loopRun 1).taint loopImg 4).pcs 0 =
      [((1 <<< 64 ||| 1 <<< 64 ||| 0) ||| 0, _, sJoinAt loopImg.code 2, 2)].filter
        (fun e => e.2.2.1 != some 3) := rfl
  have h2 : ((loopRun 1).taint loopImg 4).pc 0 = 0 ||| ((1 <<< 64 ||| 1 <<< 64 ||| 0) ||| 0) := by
    unfold Taint.pc
    rw [h1, List.filter_cons, if_pos (bne_iff_ne.mpr (loop_joinless 3 (by decide)))]
    rfl
  rw [h, h2]
  refine Nat.lt_of_lt_of_le ?_ Nat.right_le_or
  rw [Nat.zero_or, Nat.or_zero, Nat.or_zero, Nat.or_self, Nat.one_shiftLeft]
  exact Nat.pow_pos Nat.zero_lt_two

end Gabbro.Core.S
