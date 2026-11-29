/-
  Subject: A shared call-result binding and status branch for blocks and end blocks.
-/
module
public import Stage0.Senke.Anweisung.Faelle.Kontext
public import Stage0.Senke.Anweisung.SchleifeTeile
public import Stage0.Senke.Anweisung.Bindung.Fnptr
@[expose] public section


namespace Gabbro.Stage0.Senke
open Gabbro.Grammatik Runner.IR Runner.Mem
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
variable [Kern] {D : Deklaration} {L : Lay D}
variable {H : List D.Lock}
variable {sc : List D.Lock}

/-- The continuation starts after the binding and branch, or after the skipped success arm. -/
def callBranchPC (pc : Runner.W) (cc cr : List II) (area : Nat) (ok : Bool) : Runner.W :=
  pc + BitVec.ofNat 64 (16 * (cc.length + area + if ok then 1 else cr.length + 2))

set_option maxHeartbeats 4000000 in
/-- Bind either encoded answer in the same variable slot, then read the disjoint status slot.
    This is independent of call semantics and of the continuation's kind. -/
theorem callBranch_ok {reserved : Nat} {Γ : Ctx} {τ : Ty} {signature : Signatur D.Tab D.Glob D.Lock D.Marke} {cc cr ce : List II}
    {fp pc : Runner.W} {K Ks : Nat} {m m1 : Runner.Mem} {ρ : Env D Γ} {σ : World D}
    {v : Wert D τ} {ok : Bool}
    (hp : PreS L m pc fp K (frei Γ reserved) (elseC signature (frei Γ reserved) cc cr ce) ρ reserved)
    (hs : 16 * (elseC signature (frei Γ reserved) cc cr ce).length < 2 ^ 31)
    (hW : WIn L fp Ks K) (ht : frei Γ reserved + FB + contextWords signature.params + returnWords signature.erg signature.gruende + 1 ≤ Ks)
    (s1 : Star ⟨pc, fp⟩ m ⟨pc + BitVec.ofNat 64 (16 * cc.length), fp⟩ m1)
    (a1 : AgreeW L fp (frei Γ reserved) K m m1)
    (value : ValueAt L m1 (slot fp (BitVec.ofNat 64 (frei Γ reserved)))
      (FB + contextWords signature.params) τ v)
    (width : valueWords τ ≤ returnWords signature.erg signature.gruende)
    (flag : ReturnFlag m1 (slot fp (BitVec.ofNat 64 (frei Γ reserved)))
      (contextWords signature.params) ok (returnWords signature.erg signature.gruende))
    (hWa : WeltAt m1 L σ) :
    ∃ m2, Star ⟨pc, fp⟩ m ⟨callBranchPC pc cc cr (returnWords signature.erg signature.gruende) ok, fp⟩ m2 ∧
      AgreeW L fp (frei Γ reserved) K m m2 ∧
      PreS L m2 (callBranchPC pc cc cr (returnWords signature.erg signature.gruende) ok) fp K (frei (τ :: Γ) reserved) (if ok then cr else ce) (.cons v ρ) reserved ∧
      WeltAt m2 L σ := by
  have hFB3 : FB = 4 := rfl
  have hks := hW.ks
  have hq : PreS L m pc fp K (frei Γ reserved)
      (cc ++ (receiveC signature (frei Γ reserved) ++
        ([ci 19 (frei Γ reserved + FB + contextWords signature.params + returnWords signature.erg signature.gruende) (16 * (cr.length + 2)) 0] ++
          (cr ++ ([ci 18 (16 * (ce.length + 1)) 0 0] ++ ce))))) ρ reserved := by
    simpa only [Deklaration.params, Deklaration.erg, Deklaration.gruende, elseC, List.append_assoc, Int.natCast_add, Int.ofNat_one] using hp
  have hp1 := hq.nextW hW a1 (by have := hp.ctx; omega) (Nat.le_refl _) (by omega)
  obtain ⟨m2, s2, a2s, copied, savedStatus⟩ := receive_run signature
    (frameOK_sub hp1.frame hks) (by have := hp.small; omega) ht hp1.left.code
    (codeFar_sub2 hp1.left.far hks)
  have a2 := Agree.widen a2s hks
  have hp2 := hp1.next a2 (d' := frei Γ reserved + valueWords τ) (by omega) (by omega)
  have hw2 : WeltAt m2 L σ := weltAt_stab hW.lay (by have := hW.lo; omega) m1 m2 hWa
    (a2s.mono (Nat.zero_le _))
  have received := (ValueAt.frame_shift.mp value).copy_region width
    (by simpa only [Nat.add_assoc] using copied)
  have en : EnvAt L m2 fp (.cons v ρ) reserved := envAt_cons hp2.env received
  have hf : m2.rd64 (slot fp (BitVec.ofNat 64
      (frei Γ reserved + FB + contextWords signature.params + returnWords signature.erg signature.gruende))) =
      some (if ok then 1 else 0) := by
    rw [savedStatus]
    simpa only [ReturnFlag, slot_slot, Nat.add_assoc] using flag
  have hsmall := hp.small
  have hlen : 16 * (cr.length + 2) < 2 ^ 31 := by
    simp only [elseC, List.length_append, List.length_singleton] at hs
    omega
  cases ok with
  | true =>
    have sb := brz_stay hp2.left.code (j := frei Γ reserved + FB + contextWords signature.params + returnWords signature.erg signature.gruende) (by omega) hp.small hf (by decide)
    have hp3 := hp2.next (a := [ci 19 (frei Γ reserved + FB + contextWords signature.params + returnWords signature.erg signature.gruende) (16 * (cr.length + 2)) 0])
      (Agree.refl _ _ _ _) (Nat.le_refl _) (by omega)
    have heq : pc + BitVec.ofNat 64 (16 * cc.length) + BitVec.ofNat 64 (16 * (receiveC signature (frei Γ reserved)).length) +
        BitVec.ofNat 64 (16 * 1) = callBranchPC pc cc cr (returnWords signature.erg signature.gruende) true := by
      simp only [receiveC, copyWords_length, callBranchPC, Bool.false_eq_true, ↓reduceIte, addr_norm]
      congr 2 <;> omega
    refine ⟨m2, s1.trans (s2.trans (star_cast sb rfl (by rw [heq]))), a1.trans (agreeW_of a2), ?_, hw2⟩
    change PreS L m2 (callBranchPC pc cc cr (returnWords signature.erg signature.gruende) true) fp K (frei (τ :: Γ) reserved) cr (.cons v ρ) reserved
    rw [← heq]
    exact ⟨by simp only [frei, contextWords_cons]; omega, hp3.small, hp3.frame, hp3.left.code, hp3.left.far,
      en, trivial, wstab_true _ _⟩
  | false =>
    have sb := brz_go hp2.left.code (j := frei Γ reserved + FB + contextWords signature.params + returnWords signature.erg signature.gruende) (by omega) hp.small
      (lit32_nat hlen) hf
    have hp3 := ((hp2.next (a := [ci 19 (frei Γ reserved + FB + contextWords signature.params + returnWords signature.erg signature.gruende) (16 * (cr.length + 2)) 0])
      (Agree.refl _ _ _ _) (Nat.le_refl _) (by omega)).next (a := cr)
      (Agree.refl _ _ _ _) (Nat.le_refl _) (by omega)).next
      (a := [ci 18 (16 * (ce.length + 1)) 0 0]) (Agree.refl _ _ _ _) (Nat.le_refl _) (by omega)
    have heq : pc + BitVec.ofNat 64 (16 * cc.length) +
        BitVec.ofNat 64 (16 * (receiveC signature (frei Γ reserved)).length) +
        BitVec.ofNat 64 (16 * 1) + BitVec.ofNat 64 (16 * cr.length) + BitVec.ofNat 64 (16 * 1) =
        callBranchPC pc cc cr (returnWords signature.erg signature.gruende) false := by
      simp only [receiveC, copyWords_length, callBranchPC, Bool.false_eq_true, ↓reduceIte, addr_norm]
      congr 2 <;> omega
    refine ⟨m2, s1.trans (s2.trans (star_cast sb rfl ?_)), a1.trans (agreeW_of a2), ?_, hw2⟩
    · simp only [receiveC, copyWords_length, T.mk.injEq, and_true, callBranchPC, Bool.false_eq_true, ↓reduceIte]
      rw [show (16 * ((cr.length : Int) + 2)) = ((16 * (cr.length + 2) : Nat) : Int) by omega,
        BitVec.ofInt_natCast]
      simp only [addr_norm]
      congr 2 <;> omega
    · change PreS L m2 (callBranchPC pc cc cr (returnWords signature.erg signature.gruende) false) fp K (frei (τ :: Γ) reserved) ce (.cons v ρ) reserved
      rw [← heq]
      exact ⟨by simp only [frei, contextWords_cons]; omega, hp3.small, hp3.frame, hp3.code, hp3.far,
        en, trivial, wstab_true _ _⟩

/-- A call followed by the common binder reaches precisely the continuation selected by G. -/
theorem callElse_ok {A : D.Fn → Nat} {C : D.Fn → List II}
    {R : ∀ f : D.Fn, World D → Env D (D.params f) → RufAusgang f} {dv : Runner.W} {cap : Nat}
    (hS : FunSpec L A C R dv cap) {reserved : Nat} {Γ : Ctx} {Λ : List (Res D)} {g : D.Fn} {τ : Ty}
    (hA : A g < 2 ^ 31) (args : Args D Γ Λ (D.params g)) (he : D.erg g = some τ)
    {ca cr ce : List II} {ta : Nat} {fp pc : Runner.W} {K Ks : Nat} {m : Runner.Mem}
    {ρ : Env D Γ} (σ : World D)
    (hca : lowA L args (frei Γ reserved + FB) reserved = some (ca, ta))
    (ht : max (callTop g (frei Γ reserved) ta) (frei Γ reserved + FB + (contextWords (D.params g)) + returnWords (D.erg g) (D.gruende g) + 1) + cap ≤ Ks)
    (hp : PreS L m pc fp K (frei Γ reserved)
      (elseC (D.signatur g) (frei Γ reserved) (callC A g (frei Γ reserved) ca) cr ce) ρ reserved)
    (hs : 16 * (elseC (D.signatur g) (frei Γ reserved) (callC A g (frei Γ reserved) ca) cr ce).length < 2 ^ 31)
    (hu : Umf L A C dv m fp Ks K H) (hW : WIn L fp Ks K) (hWa : WeltAt m L σ)
    (hHc : HeldIn H (Signatur.anfang D (D.signatur g)) (D.signatur g).boden) :
    (∃ σ' v m2, R g σ (evalArgs σ args σ ρ) = .ok σ' v ∧
      Star ⟨pc, fp⟩ m ⟨callBranchPC pc (callC A g (frei Γ reserved) ca) cr (returnWords (D.erg g) (D.gruende g)) true, fp⟩ m2 ∧
      AgreeW L fp (frei Γ reserved) K m m2 ∧
      PreS L m2 (callBranchPC pc (callC A g (frei Γ reserved) ca) cr (returnWords (D.erg g) (D.gruende g)) true) fp K (frei (τ :: Γ) reserved) cr (.cons (ergWert he v) ρ) reserved ∧ WeltAt m2 L σ') ∨
    (∃ σ' r m2, R g σ (evalArgs σ args σ ρ) = .why σ' r ∧
      Star ⟨pc, fp⟩ m ⟨callBranchPC pc (callC A g (frei Γ reserved) ca) cr (returnWords (D.erg g) (D.gruende g)) false, fp⟩ m2 ∧
      AgreeW L fp (frei Γ reserved) K m m2 ∧
      PreS L m2 (callBranchPC pc (callC A g (frei Γ reserved) ca) cr (returnWords (D.erg g) (D.gruende g)) false) fp K (frei (.why (D.gruende g) :: Γ) reserved) ce (Env.cons (τ := .why (D.gruende g)) r ρ) reserved ∧ WeltAt m2 L σ') ∨
    (∃ e, R g σ (evalArgs σ args σ ρ) = .logik e ∧ Stops ⟨pc, fp⟩ m (logikCode e)) ∨
    (∃ e, R g σ (evalArgs σ args σ ρ) = .hardware e ∧ Stops ⟨pc, fp⟩ m (hwCode e)) := by
  have hpc : PreS L m pc fp K (frei Γ reserved) (callC A g (frei Γ reserved) ca ++
      (receiveC (D.signatur g) (frei Γ reserved) ++ [ci 19 (frei Γ reserved + FB + (contextWords (D.params g)) + returnWords (D.erg g) (D.gruende g)) (16 * (cr.length + 2)) 0] ++
       cr ++ [ci 18 (16 * (ce.length + 1)) 0 0] ++ ce)) ρ reserved := by
    simpa only [Deklaration.params, Deklaration.erg, Deklaration.gruende, elseC, List.append_assoc, Int.natCast_add, Int.ofNat_one] using hp
  have hc := callC_ok (same := rfl) (hS.run _) hA args σ σ hca (by omega) hpc.left hu hW hWa hHc
  cases hr : R g σ (evalArgs σ args σ ρ) with
  | ok σ' v =>
    rw [hr] at hc
    obtain ⟨m1, sx, ax, ⟨value, mirror, flag⟩, hw1⟩ := hc
    obtain ⟨m2, sx2, ax2, hp2, hw2⟩ := callBranch_ok hp hs hW (by change frei Γ reserved + FB + contextWords (D.params g) + returnWords (D.erg g) (D.gruende g) + 1 ≤ Ks; omega) sx ax (resultAt_wert he value) (by change valueWords τ ≤ returnWords (D.erg g) (D.gruende g); have width := resultWords_le_returnWords (D.erg g) (D.gruende g); simpa only [he, resultWords] using width) flag hw1
    exact .inl ⟨σ', v, m2, rfl, sx2, ax2, hp2, hw2⟩
  | why σ' r =>
    rw [hr] at hc
    obtain ⟨m1, sx, ax, value, mirror, flag, hw1⟩ := hc
    obtain ⟨m2, sx2, ax2, hp2, hw2⟩ := callBranch_ok (τ := .why (D.gruende g)) (v := r) hp hs hW (by change frei Γ reserved + FB + contextWords (D.params g) + returnWords (D.erg g) (D.gruende g) + 1 ≤ Ks; omega) sx ax value (reasonWords_le_returnWords (D.erg g) (D.gruende g)) flag hw1
    exact .inr (.inl ⟨σ', r, m2, rfl, sx2, ax2, hp2, hw2⟩)
  | logik e => rw [hr] at hc; exact .inr (.inr (.inl ⟨e, rfl, hc⟩))
  | hardware e => rw [hr] at hc; exact .inr (.inr (.inr ⟨e, rfl, hc⟩))

/-- A normal block continuation skips the reason handler at its fallthrough. -/
theorem callElse_jump {reserved : Nat} {Γ : Ctx} {signature : Signatur D.Tab D.Glob D.Lock D.Marke} {cc cr ce : List II}
    {fp pc : Runner.W} {K Ks lo : Nat} {m m' : Runner.Mem} {ρ : Env D Γ}
    (hp : PreS (reserved := reserved) L m pc fp K (frei Γ reserved) (elseC signature (frei Γ reserved) cc cr ce) ρ)
    (hs : 16 * (elseC signature (frei Γ reserved) cc cr ce).length < 2 ^ 31)
    (hW : WIn L fp Ks K) (ha : AgreeW L fp lo K m m') :
    Star ⟨callBranchPC pc cc cr (returnWords signature.erg signature.gruende) true + BitVec.ofNat 64 (16 * cr.length), fp⟩ m'
      ⟨pc + BitVec.ofNat 64 (16 * (elseC signature (frei Γ reserved) cc cr ce).length), fp⟩ m' := by
  let before := cc ++ receiveC signature (frei Γ reserved) ++
    [ci 19 (frei Γ reserved + FB + contextWords signature.params + returnWords signature.erg signature.gruende) (16 * (cr.length + 2)) 0] ++ cr
  have hq : PreS (reserved := reserved) L m pc fp K (frei Γ reserved)
      (before ++ ([ci 18 (16 * (ce.length + 1)) 0 0] ++ ce)) ρ := by
    simpa only [before, elseC, List.append_assoc, Int.natCast_add, Int.ofNat_one] using hp
  have hf := codeFar_right (n := before.length) (k := ([ci 18 (16 * (ce.length + 1)) 0 0] ++ ce).length)
    (by simpa only [List.length_append] using hq.far)
  have hc := codeAt_agreeWIn hW ha (codeAt_right hq.code) hf
  have hj : lit32 (16 * ((ce.length : Int) + 1)) = true := by
    apply lit_ok (by omega)
    simp only [elseC, List.length_append, List.length_singleton] at hs
    omega
  have sj := jmp_go (fp := fp) (codeAt_left hc) hj
  refine star_cast sj ?_ ?_
  · simp only [T.mk.injEq, and_true, before, receiveC, copyWords_length, callBranchPC, ↓reduceIte,
      List.length_append, List.length_singleton, addr_norm]
    exact congrArg (fun n : Nat => pc + BitVec.ofNat 64 n) (by omega)
  · simp only [T.mk.injEq, and_true, before, elseC, List.length_append, List.length_singleton]
    rw [show 16 * ((ce.length : Int) + 1) = ((16 * (ce.length + 1) : Nat) : Int) by omega,
      BitVec.ofInt_natCast, addr_norm]
    exact congrArg (fun n : Nat => pc + BitVec.ofNat 64 n) (by omega)

theorem blockCallElse_case {O : Orakel D} [TorOK L O] [SichtOK O] {passes : Nat} {R : (f : D.Fn) → World D → Env D (D.params f) → RufAusgang f}
    {A : D.Fn → Nat} {C : D.Fn → List II} {dv : Runner.W} {cap : Nat} (hS : FunSpec L A C R dv cap)
    (hA : ∀ f, A f < 2 ^ 31) {P : Programm D} {f : D.Fn} {fp : Runner.W} {K Ks lo : Nat} {rp cfp : Runner.W}
    {σ0 : World D} {ρ0 : Env D (D.params f)} {cens : List II} {tens : Nat}
    (hlo0 : lo = (functionFrame P f).internalResult) (hens : lowPost L (functionFrame P f) P f (lo + returnWords (D.erg f) (D.gruende f)) = some (cens, tens))
    {reserved : Nat} {pr : List Nat} {ex : Int × Int}
    {l : Bool} {Γ : Ctx} {Λ Λ' : List (Res D)}
    {τ : Ty} {callee : D.Fn} {args : Args D Γ Λ (D.params callee)} {he : D.erg callee = some τ} {proof0 : _} {proof1 : _} {err : Endblock D (vertragVon D f) l (.why (D.gruende callee) :: Γ) (nach D callee Λ)} {rest : Block D (vertragVon D f) l (τ :: Γ) (nach D callee Λ) Λ'}
    (hH : HeldIn H Λ (vertragVon D f).boden) :
    (∀ {pr ex}, EndCase (reserved := reserved) L O passes R A C dv cap P f fp K Ks lo rp cfp σ0 ρ0 cens tens pr ex H sc err) →
    (∀ {pr ex}, BlockCase (reserved := reserved) L O passes R A C dv cap P f fp K Ks lo rp cfp σ0 ρ0 cens tens pr ex H sc rest) →
    BlockCase (reserved := reserved) L O passes R A C dv cap P f fp K Ks lo rp cfp σ0 ρ0 cens tens pr ex H sc (show Block D (vertragVon D f) l Γ Λ Λ' from .bindCallElse callee args he proof0 proof1 err rest) := by
  intro ihErr ihRest c top h hK hs hW m pc σ ρ hp hlo hlo2 hu hk hWa hpr
  simp only [lowB, ← hlo0, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨⟨ca, ta⟩, hca, ⟨ce, te⟩, hce, ⟨cr, tr⟩, hcr, hc⟩ := h
  simp only [Prod.mk.injEq] at hc
  obtain ⟨rfl, rfl⟩ := hc
  simp only [elseTop] at hK
  have hFB3 : FB = 4 := rfl
  have hFramePrefix := functionFrame_prefix P f
  have hpr' : ∀ j ∈ pr, j < frei (τ :: Γ) reserved := by
    intro j hj; have := hpr j hj; simp only [frei, contextWords_cons] at this ⊢; omega
  have hprE : ∀ j ∈ pr, j < frei (.why (D.gruende callee) :: Γ) reserved := by
    intro j hj; have := hpr j hj; simp only [frei, contextWords_cons] at this ⊢; omega
  simp only [execBlock]
  rcases callElse_ok hS (hA callee) args he (σ.lese Λ args.orte) hca (by omega) hp hs hu hW hWa
    (HeldIn.ruf (V := vertragVon D f) hH proof0) with
    ⟨σ', v, m2, hR, st, a, hp2, hw2⟩ | ⟨σ', r, m2, hR, st, a, hp2, hw2⟩ |
    ⟨e, hR, st⟩ | ⟨e, hR, st⟩
  · rw [hR]
    have ih := ihRest (ex := exPlus ex (ce.length + 1)) cr tr hcr (by omega)
      (by simp only [elseC, List.length_append, List.length_singleton] at hs; omega) hW m2 _ σ' _ hp2 hlo
      (by simp only [frei, contextWords_cons] at hlo2 ⊢; omega)
      (hu.agreeW hW a (by omega)) (hk.agreeW hW a (by omega)) hw2 hpr'
    refine Sim.prefix hlo st (a.mono hlo2) (keeps_of_agreeW hW a hpr (by have := hW.ks; omega))
      (Sim.cont (Sim.schrumpf ih) (fun m3 a3 => callElse_jump hp hs hW ((a.mono hlo2).trans a3)) ?_ ?_)
    · simp only [Deklaration.erg, Deklaration.gruende, receiveC, copyWords_length, callBranchPC, exPlus, elseC, ↓reduceIte, List.length_append, List.length_singleton, addr_norm]
      exact tgt_eq (by omega)
    · simp only [Deklaration.erg, Deklaration.gruende, receiveC, copyWords_length, callBranchPC, exPlus, elseC, ↓reduceIte, List.length_append, List.length_singleton, addr_norm]
      exact tgt_eq (by omega)
  · rw [hR]
    have ih := ihErr (ex := ex) ce te hce (by omega)
      (by simp only [elseC, List.length_append, List.length_singleton] at hs; omega) hW m2 _ σ' _ hp2
      (by simp only [frei, contextWords_cons] at hlo2 ⊢; omega)
      (hu.agreeW hW a (by omega)) (hk.agreeW hW a (by omega)) hw2 hprE
    refine Sim.prefix hlo st (a.mono hlo2) (keeps_of_agreeW hW a hpr (by have := hW.ks; omega))
      (Ret.zuAusgang (Ret.cast (Ret.schrumpf ih) rfl ?_ ?_))
    · simp only [Deklaration.erg, Deklaration.gruende, receiveC, copyWords_length, callBranchPC, elseC, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_singleton, addr_norm]
      exact tgt_eq0 (by omega)
    · simp only [Deklaration.erg, Deklaration.gruende, receiveC, copyWords_length, callBranchPC, elseC, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_singleton, addr_norm]
      exact tgt_eq0 (by omega)
  · rw [hR]; exact st
  · rw [hR]; exact st

theorem endCallElse_case {O : Orakel D} [TorOK L O] [SichtOK O] {passes : Nat} {R : (f : D.Fn) → World D → Env D (D.params f) → RufAusgang f}
    {A : D.Fn → Nat} {C : D.Fn → List II} {dv : Runner.W} {cap : Nat} (hS : FunSpec L A C R dv cap)
    (hA : ∀ g, A g < 2 ^ 31) {P : Programm D} {f : D.Fn} {fp : Runner.W} {K Ks lo : Nat} {rp cfp : Runner.W}
    {σ0 : World D} {ρ0 : Env D (D.params f)} {cens : List II} {tens : Nat}
    (hlo0 : lo = (functionFrame P f).internalResult) (hens : lowPost L (functionFrame P f) P f (lo + returnWords (D.erg f) (D.gruende f)) = some (cens, tens))
    {reserved : Nat} {pr : List Nat} {ex : Int × Int}
    {l : Bool} {Γ : Ctx} {Λ : List (Res D)}
    {τ : Ty} {g : D.Fn} {args : Args D Γ Λ (D.params g)} {he : D.erg g = some τ} {proof0 : _} {proof1 : _} {err : Endblock D (vertragVon D f) l (.why (D.gruende g) :: Γ) (nach D g Λ)} {rest : Endblock D (vertragVon D f) l (τ :: Γ) (nach D g Λ)}
    (hH : HeldIn H Λ (vertragVon D f).boden) :
    (∀ {pr ex}, EndCase (reserved := reserved) L O passes R A C dv cap P f fp K Ks lo rp cfp σ0 ρ0 cens tens pr ex H sc err) →
    (∀ {pr ex}, EndCase (reserved := reserved) L O passes R A C dv cap P f fp K Ks lo rp cfp σ0 ρ0 cens tens pr ex H sc rest) →
    EndCase (reserved := reserved) L O passes R A C dv cap P f fp K Ks lo rp cfp σ0 ρ0 cens tens pr ex H sc (show Endblock D (vertragVon D f) l Γ Λ from .bindCallElse g args he proof0 proof1 err rest) := by
  intro ihErr ihRest c top h hK hs hW m pc σ ρ hp hlo2 hu hk hWa hpr
  simp only [lowEnd, ← hlo0, resultWords_vertragVon, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨⟨ca, ta⟩, hca, ⟨ce, te⟩, hce, ⟨cr, tr⟩, hcr, hc⟩ := h
  simp only [Prod.mk.injEq] at hc
  obtain ⟨rfl, rfl⟩ := hc
  simp only [elseTop] at hK
  have hFB3 : FB = 4 := rfl
  have hFramePrefix := functionFrame_prefix P f
  have hlo : FB ≤ lo := by omega
  have hpr' : ∀ j ∈ pr, j < frei (τ :: Γ) reserved := by
    intro j hj; have := hpr j hj; simp only [frei, contextWords_cons] at this ⊢; omega
  have hprE : ∀ j ∈ pr, j < frei (.why (D.gruende g) :: Γ) reserved := by
    intro j hj; have := hpr j hj; simp only [frei, contextWords_cons] at this ⊢; omega
  simp only [execEnd]
  rcases callElse_ok hS (hA g) args he (σ.lese Λ args.orte) hca (by omega) hp hs hu hW hWa
    (HeldIn.ruf (V := vertragVon D f) hH proof0) with
    ⟨σ', v, m2, hR, st, a, hp2, hw2⟩ | ⟨σ', r, m2, hR, st, a, hp2, hw2⟩ |
    ⟨e, hR, st⟩ | ⟨e, hR, st⟩
  · rw [hR]
    have ih := ihRest (ex := exPlus ex (ce.length + 1)) cr tr hcr (by omega)
      (by simp only [elseC, List.length_append, List.length_singleton] at hs; omega) hW m2 _ σ' _ hp2
      (by simp only [frei, contextWords_cons] at hlo2 ⊢; omega)
      (hu.agreeW hW a (by omega)) (hk.agreeW hW a (by omega)) hw2 hpr'
    refine Ret.prefix (by omega) st (a.mono hlo2) (keeps_of_agreeW hW a hpr (by have := hW.ks; omega))
      (Ret.cast (Ret.schrumpf ih) rfl ?_ ?_)
    · simp only [Deklaration.erg, Deklaration.gruende, receiveC, copyWords_length, callBranchPC, exPlus, elseC, ↓reduceIte, List.length_append, List.length_singleton, addr_norm]
      exact tgt_eq (by omega)
    · simp only [Deklaration.erg, Deklaration.gruende, receiveC, copyWords_length, callBranchPC, exPlus, elseC, ↓reduceIte, List.length_append, List.length_singleton, addr_norm]
      exact tgt_eq (by omega)
  · rw [hR]
    have ih := ihErr (ex := ex) ce te hce (by omega)
      (by simp only [elseC, List.length_append, List.length_singleton] at hs; omega) hW m2 _ σ' _ hp2
      (by simp only [frei, contextWords_cons] at hlo2 ⊢; omega)
      (hu.agreeW hW a (by omega)) (hk.agreeW hW a (by omega)) hw2 hprE
    refine Ret.prefix (by omega) st (a.mono hlo2) (keeps_of_agreeW hW a hpr (by have := hW.ks; omega))
      (Ret.cast (Ret.schrumpf ih) rfl ?_ ?_)
    · simp only [Deklaration.erg, Deklaration.gruende, receiveC, copyWords_length, callBranchPC, elseC, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_singleton, addr_norm]
      exact tgt_eq0 (by omega)
    · simp only [Deklaration.erg, Deklaration.gruende, receiveC, copyWords_length, callBranchPC, elseC, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_singleton, addr_norm]
      exact tgt_eq0 (by omega)
  · rw [hR]; exact st
  · rw [hR]; exact st

end Gabbro.Stage0.Senke
