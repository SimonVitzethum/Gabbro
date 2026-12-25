module

public import Core.Lang.M0a.Proofs.Image.Taint.Held
public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Labels.Calls

/-
  The answers a step of an image hands on, next to other threads: what the threads have after an instruction or a call
  depends on answers they depended on before, and on the one the call brought.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal

variable {τ : S.Taint} {img : S.SImage} {t : S.Thread} {s : S.SState} {C D : Nat × Nat → Prop} {e : S.SEv}
  {k k' q j rip : Nat} {i : S.SInstr}

/-- Every answer a thread, a buffer, memory or the memory shape depends on is one of `C`. -/
structure Drawn (C : Nat × Nat → Prop) (τ : S.Taint) : Prop where
  ans : ∀ k q, Of C (τ.ans k q)
  flag : ∀ k, Of C (τ.flagAns k)
  pcs : ∀ k, ∀ e ∈ τ.pcs k, Of C e.2.1
  buf : ∀ k, ∀ l ∈ τ.bufAns k, Of C l
  mem : ∀ x, Of C (τ.memAns x)
  shape : Of C τ.shapeAns

theorem Drawn.mono (h : Drawn C τ) (hC : ∀ a, C a → D a) : Drawn D τ :=
  ⟨fun k q a ha => hC a (h.ans k q a ha), fun k a ha => hC a (h.flag k a ha),
    fun k e he a ha => hC a (h.pcs k e he a ha), fun k l hl a ha => hC a (h.buf k l hl a ha),
    fun x a ha => hC a (h.mem x a ha), fun a ha => hC a (h.shape a ha)⟩

theorem drawn_start : Drawn C S.Taint.start :=
  ⟨fun _ _ => of_nil, fun _ => of_nil, nofun, nofun, fun _ => of_nil, of_nil⟩

theorem Drawn.pc (h : Drawn C τ) (k : Nat) : Of C (τ.pcAns k) := of_flat (h.pcs k)
theorem Drawn.args (h : Drawn C τ) (k : Nat) : Of C (τ.argsAns k) := of_app (of_flat fun _ _ => h.ans _ _) (h.pc k)
theorem Drawn.whole (h : Drawn C τ) (k : Nat) : Of C (τ.wholeAns k) :=
  of_app (of_app (of_flat fun _ _ => h.ans _ _) (h.flag k)) (h.pc k)

theorem byte_drawn (hb : ∀ l ∈ τ.bufAns k, Of C l) (hm : ∀ x, Of C (τ.memAns x)) (x : Nat) : Of C (τ.byteAns t k x) :=
  last_held (fun q hq => hb _ (List.of_mem_zip hq).2) (hm x)

theorem Drawn.range (h : Drawn C τ) (a n : Nat) : Of C (τ.rangeAns t k a n) :=
  of_flat fun _ _ => byte_drawn (h.buf k) h.mem _
theorem Drawn.word (h : Drawn C τ) (a : Nat) : Of C (τ.wordAns t k a) :=
  of_flat fun _ _ => byte_drawn (h.buf k) h.mem _

/-- A locked instruction. -/
theorem Drawn.locked (h : Drawn C τ) (ht : s.threads k = some t) {o : S.LockOp} {m : S.Mem} {r : S.GReg}
    (hc : img.code rip = some (.locked o m r)) : Drawn C (S.Taint.step0 img τ (s, .exec k rip)) := by
  have hp : ∀ e ∈ (τ.pcs k).filter (fun e => e.2.2.1 != some rip), Of C e.2.1 := fun e he =>
    h.pcs k e (List.mem_of_mem_filter he)
  have hpc : ∀ {τ' : S.Taint}, τ'.pcs k = (τ.pcs k).filter (fun e => e.2.2.1 != some rip) → Of C (τ'.pcAns k) :=
    fun e => of_flat (by rw [e]; exact hp)
  have hr := h.ans
  have hf := h.flag
  have hb := h.buf
  have hm := h.mem
  have hq := h.pcs
  have hw : ∀ {τ' : S.Taint} (a : Nat), τ'.bufAns = τ.bufAns → τ'.memAns = τ.memAns → Of C (τ'.wordAns t k a) :=
    fun a e1 e2 => of_flat fun _ _ => byte_drawn (by rw [e1]; exact hb k) (by rw [e2]; exact hm) _
  simp only [S.Taint.step0, ht, hc]
  refine ⟨fun j q => ?_, fun j => ?_, fun j => ?_, hb, fun x => ?_, of_app h.shape ?_⟩
  all_goals try dsimp only
  all_goals try cases o.out r <;> dsimp only [Option.elim]
  all_goals repeat' first
    | exact hp
    | exact hq _
    | exact hf _
    | exact hr _ _
    | exact hm _
    | exact of_nil
    | exact hpc (if_pos rfl)
    | exact hw _ rfl rfl
    | exact of_flat fun _ _ => hr _ _
    | refine of_app ?_ ?_
    | dsimp only
    | split

/-- An instruction. -/
theorem Drawn.exec (h : Drawn C τ) (ht : s.threads k = some t) (hc : img.code rip = some i) (hs : dry i = true) :
    Drawn C (S.Taint.step0 img τ (s, .exec k rip)) := by
  have hp : ∀ e ∈ (τ.pcs k).filter (fun e => e.2.2.1 != some rip), Of C e.2.1 := fun e he =>
    h.pcs k e (List.mem_of_mem_filter he)
  have hpc : ∀ {τ' : S.Taint}, τ'.pcs k = (τ.pcs k).filter (fun e => e.2.2.1 != some rip) → Of C (τ'.pcAns k) :=
    fun e => of_flat (by rw [e]; exact hp)
  have hr := h.ans
  have hf := h.flag
  have hb := h.buf
  have hm := h.mem
  have hq := h.pcs
  have hw : ∀ {τ' : S.Taint} (a : Nat), τ'.bufAns = τ.bufAns → τ'.memAns = τ.memAns → Of C (τ'.wordAns t k a) :=
    fun a e1 e2 => of_flat fun _ _ => byte_drawn (by rw [e1]; exact hb k) (by rw [e2]; exact hm) _
  have hps : ∀ e ∈ (if k = k then (τ.pcs k).filter (fun e => e.2.2.1 != some rip) else τ.pcs k), Of C e.2.1 := by
    rw [if_pos rfl]
    exact hp
  cases i <;> first | exact h.locked ht hc | cases hs | skip
  all_goals
    simp only [S.Taint.step0, ht, hc]
    refine ⟨fun j q => ?_, fun j => ?_, fun j => ?_, fun j => ?_, hm, of_app h.shape ?_⟩
  all_goals try dsimp only
  all_goals first
    | exact hq _
    | exact hb _
    | exact hf _
    | exact hr _ _
    | skip
  all_goals repeat' first
    | exact hp
    | exact hq _
    | exact hb _
    | exact hf _
    | exact hr _ _
    | exact of_nil
    | exact hpc (if_pos rfl)
    | exact hw _ rfl rfl
    | refine snoc_held (hb k) ?_
    | refine jump_held hps ?_
    | refine jump_held hp ?_
    | refine of_app ?_ ?_
    | split

theorem exec_taken : (S.Taint.step0 img τ (s, .exec k rip)).taken = τ.taken := by
  rw [S.Taint.step0]
  split
  · next t i _ _ => cases i <;> rfl
  · rfl

/-- A step of no instruction and of no call. -/
theorem Drawn.faint (h : Drawn C τ) (he : Faint e) : Drawn C (S.Taint.step0 img τ (s, e)) ∧
    (S.Taint.step0 img τ (s, e)).taken = τ.taken := by
  cases e <;> first | cases he; done | skip
  case drain k p =>
    refine ⟨⟨h.ans, h.flag, h.pcs, fun j => ?_, fun x => ?_, h.shape⟩, rfl⟩
    · simp only [S.Taint.step0]
      split
      · exact fun l hl => h.buf k l (List.mem_of_mem_tail hl)
      · exact h.buf j
    · show Of C (if _ then _ else _)
      split
      · cases hb : τ.bufAns k with
        | nil => exact of_nil
        | cons a l => exact h.buf k a (hb ▸ List.mem_cons_self)
      · exact h.mem x
  case spec k sc obs =>
    show Drawn C (if _ then _ else _) ∧ (if _ then _ else _ : S.Taint).taken = _
    split
    · exact ⟨⟨h.ans, h.flag, h.pcs, h.buf, h.mem, h.shape⟩, rfl⟩
    · exact ⟨h, rfl⟩
  all_goals first
    | exact ⟨h, rfl⟩
    | exact ⟨⟨h.ans, h.flag, h.pcs, h.buf, h.mem, h.shape⟩, rfl⟩

/-- An answered call. -/
theorem Drawn.called (h : Drawn C τ) (ht : s.threads k = some t) (n r : Nat) (args : List Nat)
    (hq : ∀ q, img.io.input n args = some q → C (q, τ.now)) :
    Drawn C (S.Taint.step0 img τ (s, .call k n args r [])) := by
  have hz : ∀ q ∈ t.buf.zip (τ.bufAns k), Of C q.2 := fun q hq => h.buf k _ (List.of_mem_zip hq).2
  have hq : Of C ((img.io.input n args).map fun q => (q, τ.now)).toList := by
    cases h1 : img.io.input n args with
    | none => exact of_nil
    | some q => exact fun a ha => List.mem_singleton.mp ha ▸ hq q h1
  have hb : ∀ {t' : S.Thread} a len, Of C (τ.rangeAns t' k a len) := h.range
  have hs := h.shape
  have hr := h.ans
  have hf := h.flag
  have hp := h.pc k
  have ha := h.args k
  have hw := h.whole k
  have hpc := h.pcs
  have hbu := h.buf
  simp only [S.Taint.step0, ht]
  refine ⟨fun j q => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun x => ?_, ?_⟩
  case refine_4 =>
    dsimp only
    split
    · split
      · exact nofun
      · rw [show S.wordPendings [] = [] from rfl, List.map_nil, List.append_nil]
        exact h.buf k
    · exact h.buf j
  case refine_5 =>
    dsimp only
    cases img.io.maps n args r with
    | some x' =>
      dsimp only
      split
      · exact of_nil
      · exact laid_held hz h.mem x
    | none =>
      dsimp only
      split
      · exact laid_held hz h.mem x
      · exact h.mem x
  case refine_3 =>
    dsimp only
    split
    · refine fun e he => List.mem_singleton.mp he ▸ ?_
      dsimp only
      repeat' first
        | exact hs
        | exact ha
        | exact hq
        | exact hb _ _
        | exact of_nil
        | refine of_app ?_ ?_
        | split
    · exact h.pcs j
  all_goals
    dsimp only
    repeat' first
      | exact hs
      | exact ha
      | exact hp
      | exact hw
      | exact hf _
      | exact hq
      | exact hb _ _
      | exact hr _ _
      | exact of_nil
      | refine of_app ?_ ?_
      | split

theorem called_taken {n r : Nat} {args : List Nat} {ps : List S.Pending} (hs : s.threads k' ≠ none)
    (hn : ¬ (k' = k ∧ img.io.input n args = some q)) :
    (S.Taint.step0 img τ (s, .call k n args r ps)).taken k' q = τ.taken k' q :=
  (if_neg hn).trans (if_neg fun h => hs (Option.isNone_iff_eq_none.mp h))

/-- A look that finds nothing. -/
theorem Drawn.missed (h : Drawn C τ) : Drawn C (S.Taint.step0 img τ (s, .miss k)) := by
  refine ⟨fun j q => ?_, h.flag, h.pcs, h.buf, h.mem, h.shape⟩
  show Of C (if _ then _ else if _ then _ else if _ then _ else _)
  split
  · exact h.args k
  · split
    · exact h.pc k
    · split
      · exact of_app (h.flag k) (h.pc k)
      · exact h.ans j q

/-- A start forgets every answer. -/
theorem drawn_begin (hD : img.decl.durable = none) : Drawn C (S.Taint.step0 img τ (s, .crash)) := by
  refine ⟨fun _ _ => of_nil, fun _ => of_nil, nofun, nofun, fun x => ?_, of_nil⟩
  show Of C (S.Taint.memAnsCrash img τ.durAns x)
  rw [S.Taint.memAnsCrash, hD]
  exact of_nil

end Gabbro.Core.Lang.M0a.OnS
