/- Reach the selected block inside an emitted conditional, before running its body. -/
module
public import Stage0.Senke.Bild.Block.Plain
public import Stage0.Senke.Anweisung.Faelle.Kontrolle.Wahl
public import Stage0.Senke.Bild.Lauf
@[expose] public section

namespace Gabbro.Stage0.Senke.BildLauf

open Gabbro.Grammatik Gabbro.Stage0.Senke Runner.IR Runner.Mem

set_option linter.unusedSectionVars false

variable {D : Deklaration} [Kern]

/-- A statement boundary whose fallthrough is supplied by an enclosing block.
    Its exit offsets already include that enclosing block's remaining suffix. -/
def BodyFrame.RandSIR (B : BodyFrame D) {l : Bool} {Γ : Ctx} {Λ Λ' : List (Res D)}
    (s : Stmt D (vertragVon D B.f) l Γ Λ Λ') (pc : Runner.W) (m : Runner.Mem)
    (σ : World D) (ρ : Env D Γ) : Prop :=
  ∃ (c : List II) (top : Nat),
    lowS (reserved := B.reserved) (sc := B.sc) B.passes B.A B.L (functionFrame B.P B.f)
      (B.cens, B.tens) B.pr B.ex s = some (c, top) ∧
    top + B.cap ≤ B.Ks ∧ 16 * c.length < 2 ^ 31 ∧
    PreS B.L m pc B.fp B.K (frei Γ B.reserved) c ρ B.reserved ∧ B.lo ≤ frei Γ B.reserved ∧
    Umf B.L B.A B.C B.dv m B.fp B.Ks B.K B.H ∧
    Kopf B.L B.f m B.fp B.K B.rp B.cfp B.ρ0 B.P B.σ0 ∧ WeltAt m B.L σ ∧
    (∀ i ∈ B.pr, i < frei Γ B.reserved) ∧ HeldIn B.H Λ (vertragVon D B.f).boden

/-- Split the first statement off an end-block boundary without executing code. -/
theorem BodyFrame.randIR_stmt {B : BodyFrame D} {l : Bool} {Γ : Ctx} {Λ Λ' : List (Res D)}
    {s : Stmt D (vertragVon D B.f) l Γ Λ Λ'} {rest : Endblock D (vertragVon D B.f) l Γ Λ'}
    {pc : Runner.W} {m : Runner.Mem} {σ : World D} {ρ : Env D Γ}
    (h : B.RandIR (.cons s rest) pc m σ ρ) : ∃ n, (B.suffix n).RandSIR s pc m σ ρ := by
  obtain ⟨c, top, hl, ht, hs, pre, hlo, hu, hk, hw, hpr, hH⟩ := h
  simp only [lowEnd, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hl
  obtain ⟨⟨cr, tr⟩, _, ⟨cs, ts⟩, hcs, hc⟩ := hl
  simp only [Prod.mk.injEq] at hc
  obtain ⟨rfl, rfl⟩ := hc
  simp only [List.length_append] at hs
  exact ⟨cr.length, cs, ts, hcs, by change ts + B.cap ≤ B.Ks; omega, by omega, pre.left, hlo, hu, hk, hw, hpr, hH⟩

/-- View the first statement of an end block as a singleton block with the
    same installed instructions and the exit offsets of that statement. -/
theorem BodyFrame.randIR_singleton {B : BodyFrame D} {l : Bool} {Γ : Ctx} {Λ Λ' : List (Res D)}
    {s : Stmt D (vertragVon D B.f) l Γ Λ Λ'} {rest : Endblock D (vertragVon D B.f) l Γ Λ'}
    {pc : Runner.W} {m : Runner.Mem} {σ : World D} {ρ : Env D Γ}
    (h : B.RandIR (.cons s rest) pc m σ ρ) (room : frei Γ B.reserved + B.cap ≤ B.Ks) :
    ∃ n, (B.suffix n).RandBIR (.cons s .nil) pc m σ ρ := by
  obtain ⟨n, c, top, lowered, fits, size, pre, result, frame, head, world, keptSlots, held⟩ :=
    BodyFrame.randIR_stmt h
  have ex0 : exPlus (B.suffix n).ex 0 = (B.suffix n).ex := by
    rcases B.ex with ⟨leave, next⟩
    simp [BodyFrame.suffix, exPlus]
  refine ⟨n, c, max top (frei Γ B.reserved), ?_, ?_, size, pre, result, frame, head, world, keptSlots, held⟩
  · simp only [lowB, List.length_nil, ex0, bind, Option.bind_some, lowered, pure, List.append_nil] <;> rfl
  · change max top (frei Γ B.reserved) + B.cap ≤ B.Ks
    change top + B.cap ≤ B.Ks at fits
    omega

/-- Split the first statement off a block boundary without executing code. -/
theorem BodyFrame.randBIR_stmt {B : BodyFrame D} {l : Bool} {Γ : Ctx} {Λ Λ' Λ'' : List (Res D)}
    {s : Stmt D (vertragVon D B.f) l Γ Λ Λ'} {rest : Block D (vertragVon D B.f) l Γ Λ' Λ''}
    {pc : Runner.W} {m : Runner.Mem} {σ : World D} {ρ : Env D Γ}
    (h : B.RandBIR (.cons s rest) pc m σ ρ) : ∃ n, (B.suffix n).RandSIR s pc m σ ρ := by
  obtain ⟨c, top, hl, ht, hs, pre, hlo, hu, hk, hw, hpr, hH⟩ := h
  simp only [lowB, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hl
  obtain ⟨⟨cr, tr⟩, _, ⟨cs, ts⟩, hcs, hc⟩ := hl
  simp only [Prod.mk.injEq] at hc
  obtain ⟨rfl, rfl⟩ := hc
  simp only [List.length_append] at hs
  exact ⟨cr.length, cs, ts, hcs, by change ts + B.cap ≤ B.Ks; omega, by omega, pre.left, hlo, hu, hk, hw, hpr, hH⟩

/-- From a checked condition value, the branch enters the actual selected
    block without changing memory. -/
theorem BodyFrame.randSIR_ite_checked {B : BodyFrame D} {l : Bool} {Γ : Ctx}
    {Λ Λ' : List (Res D)} {cnd : Expr D Γ Λ .bool} {yes no : Block D (vertragVon D B.f) l Γ Λ Λ'}
    {pc : Runner.W} {m m1 : Runner.Mem} {σ : World D} {ρ : Env D Γ} {take : Bool}
    {cc : List II} {tc : Nat} (geometry : WIn B.L B.fp B.Ks B.K)
    (resultOffset : B.lo = (functionFrame B.P B.f).internalResult)
    (h : B.RandSIR (.ite cnd yes no) pc m σ ρ)
    (lowered : lowE (reserved := B.reserved) B.L cnd (frei Γ B.reserved) = some (cc, tc))
    (changed : Agree B.fp (frei Γ B.reserved) B.Ks m m1)
    (value : ValueAt B.L m1 B.fp (frei Γ B.reserved) .bool
      (eval (σ.lese Λ cnd.orte) cnd (σ.lese Λ cnd.orte) ρ))
    (selected : wahr? (eval (σ.lese Λ cnd.orte) cnd (σ.lese Λ cnd.orte) ρ) = take) :
    ∃ n pc2, RunM (step ⟨pc + BitVec.ofNat 64 (16 * cc.length), B.fp⟩) m1 ⟨pc2, B.fp⟩ m1 ∧
      (B.suffix n).RandBIR (if take then yes else no) pc2 m1 (σ.lese Λ cnd.orte) ρ ∧
      ∃ jump word, PreS B.L m1 (pc + BitVec.ofNat 64 (16 * cc.length)) B.fp B.Ks (frei Γ B.reserved)
        [ci 19 (frei Γ B.reserved) jump 0] ρ B.reserved ∧
        m1.rd64 (slot B.fp (BitVec.ofNat 64 (frei Γ B.reserved))) = some word := by
  obtain ⟨c, top, low, fits, size, pre, hlo, hu, hk, hw, hpr, hH⟩ := h
  simp only [lowS, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at low
  obtain ⟨⟨condition, conditionTop⟩, hcc, ⟨ce, te⟩, hce, ⟨ct, tt⟩, hct, combined⟩ := low
  rw [lowered] at hcc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hcc)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj combined
  simp only [List.length_append, List.length_singleton] at size
  have q : PreS B.L m pc B.fp B.K (frei Γ B.reserved)
      (cc ++ ([ci 19 (frei Γ B.reserved) (16 * (ct.length + 2)) 0] ++
        (ct ++ ([ci 18 (16 * (ce.length + 1)) 0 0] ++ ce)))) ρ B.reserved := by
    simpa only [List.append_assoc, Int.natCast_add, Int.ofNat_one] using pre
  have world : WeltAt m1 B.L (σ.lese Λ cnd.orte) :=
    weltAt_stab (fp := B.fp) (K := B.Ks) geometry.lay geometry.lo _ _ hw (changed.mono (Nat.zero_le _))
  have allocated := geometry.ks
  have conditionBound := lowE_top cnd (frei Γ B.reserved) cc tc lowered
  have widened := Agree.widen changed allocated
  have q1 := q.next widened (Nat.le_refl _) (by omega)
  have q2 := q1.next (a := [ci 19 (frei Γ B.reserved) (16 * (ct.length + 2)) 0])
    (Agree.refl _ _ _ _) (Nat.le_refl _) (by omega)
  have hu1 := hu.agree widened pre.frame (by simp only [frei]; omega)
  have hk1 := hk.agree widened pre.frame (by rw [← resultOffset]; exact hlo)
  obtain ⟨word, read, encoded⟩ := ValueAt.word .bool _ trivial value
  have instruction := q1.left.code 0 (by simp)
  simp only [ci, II.o, List.getElem_cons_zero, Nat.mul_zero, BitVec.add_zero] at instruction
  have slotAddress : sx (II.f (frei Γ B.reserved : Int)) = BitVec.ofNat 64 (frei Γ B.reserved) := by
    have small := pre.small
    exact sx_nat (by omega)
  have branch := RunM.branch (entry := ⟨pc + BitVec.ofNat 64 (16 * cc.length), B.fp⟩) (word := word)
    instruction (by rwa [slotAddress])
  have ready : PreS B.L m1 (pc + BitVec.ofNat 64 (16 * cc.length)) B.fp B.Ks (frei Γ B.reserved)
      [ci 19 (frei Γ B.reserved) (16 * (ct.length + 2)) 0] ρ B.reserved :=
    ⟨q1.left.ctx, Nat.lt_of_le_of_lt allocated q1.left.small, frameOK_sub q1.left.frame allocated, q1.left.code,
      codeFar_sub2 q1.left.far allocated, q1.left.env, trivial, wstab_true _ _⟩
  simp only [Enc, selected] at encoded
  cases take with
  | true =>
    rw [encoded] at branch
    refine ⟨ce.length + 1, _, branch, ⟨ct, tt, hct, by change tt + B.cap ≤ B.Ks; omega,
      by omega, q2.left, hlo, hu1, hk1, world, hpr, hH⟩, _, word, ready, read⟩
  | false =>
    have jump : sx (II.f (16 * ((ct.length : Int) + 2))) = BitVec.ofNat 64 (16 * (ct.length + 2)) := by
      rw [show 16 * ((ct.length : Int) + 2) = ((16 * (ct.length + 2) : Nat) : Int) by omega]
      exact sx_nat (by omega)
    rw [encoded] at branch
    simp only [ite_true, jump] at branch
    have target : pc + BitVec.ofNat 64 (16 * cc.length) + BitVec.ofNat 64 (16 * (ct.length + 2)) =
        pc + BitVec.ofNat 64 (16 * cc.length) + BitVec.ofNat 64 (16 * 1) +
          BitVec.ofNat 64 (16 * ct.length) + BitVec.ofNat 64 (16 * 1) := by
      simp only [addr_norm]
      congr 2
      omega
    rw [target] at branch
    have q3 := (q2.next (a := ct) (Agree.refl _ _ _ _) (Nat.le_refl _) (by omega)).next
      (a := [ci 18 (16 * (ce.length + 1)) 0 0]) (Agree.refl _ _ _ _) (Nat.le_refl _) (by omega)
    refine ⟨0, _, branch, ⟨ce, te, ?_, by change te + B.cap ≤ B.Ks; omega,
      by omega, q3, hlo, hu1, hk1, world, hpr, hH⟩, _, word, ready, read⟩
    simpa only [BodyFrame.suffix, exPlus, Int.natCast_zero, Int.mul_zero, Int.add_zero, Bool.false_eq_true, ↓reduceIte] using hce

/-- Run only the condition and branch instruction. The selected block has its own
    image boundary; neither arm's body is run in the proof of this descent. -/
theorem BodyFrame.randSIR_ite {B : BodyFrame D} (hB : B.Ok) {l : Bool} {Γ : Ctx}
    {Λ Λ' : List (Res D)} {cnd : Expr D Γ Λ .bool} {t e : Block D (vertragVon D B.f) l Γ Λ Λ'}
    {pc : Runner.W} {m : Runner.Mem} {σ : World D} {ρ : Env D Γ} {take : Bool}
    (h : B.RandSIR (.ite cnd t e) pc m σ ρ)
    (hb : wahr? (eval (σ.lese Λ cnd.orte) cnd (σ.lese Λ cnd.orte) ρ) = take) :
    ∃ (n : Nat) (pc2 : Runner.W) (m2 : Runner.Mem),
      Star ⟨pc, B.fp⟩ m ⟨pc2, B.fp⟩ m2 ∧
      (B.suffix n).RandBIR (if take then t else e) pc2 m2 (σ.lese Λ cnd.orte) ρ := by
  have original := h
  obtain ⟨c, top, hl, ht, hs, pre, hlo, hu, hk, hw, hpr, hH⟩ := h
  simp only [lowS, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hl
  obtain ⟨⟨cc, tc⟩, hcc, ⟨ce, te⟩, hce, ⟨ct, tt⟩, hct, hc⟩ := hl
  simp only [Prod.mk.injEq] at hc
  obtain ⟨rfl, rfl⟩ := hc
  simp only [List.length_append, List.length_singleton] at hs
  have hW := hB.win
  have hks := hW.ks
  have htop := lowE_top cnd (frei Γ B.reserved) cc tc hcc
  have q : PreS B.L m pc B.fp B.K (frei Γ B.reserved)
      (cc ++ ([ci 19 (frei Γ B.reserved) (16 * (ct.length + 2)) 0] ++
        (ct ++ ([ci 18 (16 * (ce.length + 1)) 0 0] ++ ce)))) ρ B.reserved := by
    simpa only [List.append_assoc, Int.natCast_add, Int.ofNat_one] using pre
  have pw := PreS.welt q.left hks hw hW.lay (by have := hW.lo; omega)
  obtain ⟨m1, s1, a1s, w, hw1, hen⟩ := lowE_ok (same := by intro _; rfl)
    (σ.lese Λ cnd.orte) (σ.lese Λ cnd.orte) (fun _ h => h) hW.lay cnd
    (frei Γ B.reserved) cc tc hcc (by omega) m pc ρ pw |>.word trivial
  have checked := ValueAt.of_enc (by rfl : valueWords .bool = 1) hw1 hen
  obtain ⟨n, pc2, branch, boundary, _⟩ := BodyFrame.randSIR_ite_checked hW hB.lo0 original hcc a1s checked hb
  exact ⟨n, pc2, m1, s1.trans (Star.one branch.run), boundary⟩

end Gabbro.Stage0.Senke.BildLauf
