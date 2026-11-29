/- Extracted lowering cases; recursive subterms are supplied as induction hypotheses. -/
module
public import Stage0.Senke.Anweisung.Faelle.Kontext
@[expose] public section


namespace Gabbro.Stage0.Senke

open Gabbro.Grammatik Runner.IR Runner.Mem

set_option linter.unusedSectionVars false

variable [Kern]

variable {D : Deklaration} {L : Lay D}
variable {H : List D.Lock}
variable {sc : List D.Lock}

theorem endRet_case {passes : Nat} {A : D.Fn → Nat}
    {P : Programm D} {f : D.Fn} {fp : Runner.W} {K Ks lo : Nat} {rp cfp : Runner.W}
    {σ0 : World D} {ρ0 : Env D (D.params f)} {cens : List II} {tens : Nat}
    (hlo0 : lo = (functionFrame P f).internalResult) (hens : lowPost L (functionFrame P f) P f (lo + returnWords (D.erg f) (D.gruende f)) = some (cens, tens))
    {reserved : Nat} {pr : List Nat} {ex : Int × Int}
    {l : Bool} {Γ : Ctx} {Λ : List (Res D)}
    {e : ErgExpr D Γ Λ (vertragVon D f).erg} {proof0 : Λ.Perm (vertragVon D f).ende}
    {c : List II} {top : Nat}
    (h : lowEnd (reserved := reserved) (sc := sc) passes A L (functionFrame P f)
      (cens, tens) pr ex (Endblock.ret (l := l) e proof0) = some (c, top))
    (hK : top ≤ Ks) (hW : WIn L fp Ks K)
    {m : Runner.Mem} {pc : Runner.W} {σ : World D} {ρ : Env D Γ}
    (hp : PreS L m pc fp K (frei Γ reserved) c ρ reserved)
    (hlo : lo ≤ frei Γ reserved) (hk : Kopf L f m fp K rp cfp ρ0 P σ0) (hWa : WeltAt m L σ) :
    RetZR L P f σ0 ρ0 fp K rp cfp sc ⟨pc, fp⟩ m (σ.lese Λ e.orte)
      (evalErg (σ.lese Λ e.orte) e (σ.lese Λ e.orte) ρ) := by
  simp only [lowEnd] at h
  split at h
  · next hsc0 =>
    -- a plain return lies outside every `locks` scope of the function
    subst hsc0
    simp only [← hlo0, resultWords_vertragVon, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨⟨ce, te⟩, he, hc⟩ := h
    simp only [Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact (ret_ok hlo0 hens e he hK m pc σ ρ hp hlo hk hW hWa).toR
  · cases h

theorem endCons_case {O : Orakel D} [TorOK L O] [SichtOK O] {passes : Nat} {R : (f : D.Fn) → World D → Env D (D.params f) → RufAusgang f}
    {A : D.Fn → Nat} {C : D.Fn → List II} {dv : Runner.W} {cap : Nat} (hS : FunSpec L A C R dv cap)
    (hA : ∀ g, A g < 2 ^ 31) {P : Programm D} {f : D.Fn} {fp : Runner.W} {K Ks lo : Nat} {rp cfp : Runner.W}
    {σ0 : World D} {ρ0 : Env D (D.params f)} {cens : List II} {tens : Nat}
    (hlo0 : lo = (functionFrame P f).internalResult) (hens : lowPost L (functionFrame P f) P f (lo + returnWords (D.erg f) (D.gruende f)) = some (cens, tens))
    {reserved : Nat} {pr : List Nat} {ex : Int × Int}
    {l : Bool} {Γ : Ctx} {Λ : List (Res D)}
    {Λmid : List (Res D)} {s : Stmt D (vertragVon D f) l Γ Λ Λmid} {rest : Endblock D (vertragVon D f) l Γ Λmid} :
    (∀ {pr ex}, StmtCase L O passes R A C dv cap P f fp K Ks lo rp cfp σ0 ρ0 cens tens pr ex H sc s reserved) →
    (∀ {pr ex}, EndCase L O passes R A C dv cap P f fp K Ks lo rp cfp σ0 ρ0 cens tens pr ex H sc rest reserved) →
    EndCase L O passes R A C dv cap P f fp K Ks lo rp cfp σ0 ρ0 cens tens pr ex H sc (show Endblock D (vertragVon D f) l Γ Λ from .cons s rest) reserved := by
  intro ihS ihRest c top h hK hs hW m pc σ ρ hp hlo hu hk hWa hpr
  simp only [lowEnd, ← hlo0, resultWords_vertragVon, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨⟨cr, tr⟩, hr, ⟨cs, ts⟩, hs1, hc⟩ := h
  simp only [Prod.mk.injEq] at hc
  obtain ⟨rfl, rfl⟩ := hc
  simp only [List.length_append] at hs
  have hFB3 : FB = 4 := rfl
  have hFramePrefix := functionFrame_prefix P f
  have ih := ihS (ex := exPlus ex cr.length) cs ts
    hs1 (by omega) (by omega) hW m pc σ ρ hp.left (by omega) hlo hu hk hWa hpr
  have hL : pc + BitVec.ofNat 64 (16 * cs.length) + BitVec.ofInt 64 (exPlus ex cr.length).1 =
      pc + BitVec.ofNat 64 (16 * (cs ++ cr).length) + BitVec.ofInt 64 ex.1 := by
    simp only [exPlus, List.length_append]; exact tgt_eq (by omega)
  have hN : pc + BitVec.ofNat 64 (16 * cs.length) + BitVec.ofInt 64 (exPlus ex cr.length).2 =
      pc + BitVec.ofNat 64 (16 * (cs ++ cr).length) + BitVec.ofInt 64 ex.2 := by
    simp only [exPlus, List.length_append]; exact tgt_eq (by omega)
  simp only [execEnd]
  generalize execStmt O passes R s σ ρ = o at ih ⊢
  cases o with
  | ok σ1 ρ1 =>
    obtain ⟨m1, s1, a1, e1, hw1, k1⟩ := ih
    have hf := codeFar_right (n := cs.length) (k := cr.length) (by simpa using hp.far)
    have hp1 : PreS L m1 (pc + BitVec.ofNat 64 (16 * cs.length)) fp K (frei Γ reserved) cr ρ1 reserved :=
      ⟨hp.ctx, hp.small, frameOK_agreeW hp.frame a1, codeAt_agreeWIn hW a1 (codeAt_right hp.code) hf, hf, e1, trivial,
        wstab_true _ _⟩
    have ih2 := ihRest (ex := ex) cr tr hr
      (by omega) (by omega) hW m1 _ σ1 ρ1 hp1 hlo (hu.agreeW hW a1 (by omega)) (hk.agreeW hW a1 (by omega)) hw1 hpr
    rw [pc_add1]
    exact Ret.prefix (by omega) s1 a1 k1 ih2
  | zurueck σ' v => exact ih
  | logik e => exact ih
  | leave _ σ' ρ' => exact (show Reach L fp lo K pr _ m _ σ' ρ' reserved from hL ▸ ih)
  | next _ σ' ρ' => exact (show Reach L fp lo K pr _ m _ σ' ρ' reserved from hN ▸ ih)
  | hardware e => exact ih
  | why => exact ih

theorem endBind_case {O : Orakel D} [TorOK L O] [SichtOK O] {passes : Nat} {R : (f : D.Fn) → World D → Env D (D.params f) → RufAusgang f}
    {A : D.Fn → Nat} {C : D.Fn → List II} {dv : Runner.W} {cap : Nat} (hS : FunSpec L A C R dv cap)
    (hA : ∀ g, A g < 2 ^ 31) {P : Programm D} {f : D.Fn} {fp : Runner.W} {K Ks lo : Nat} {rp cfp : Runner.W}
    {σ0 : World D} {ρ0 : Env D (D.params f)} {cens : List II} {tens : Nat}
    (hlo0 : lo = (functionFrame P f).internalResult) (hens : lowPost L (functionFrame P f) P f (lo + returnWords (D.erg f) (D.gruende f)) = some (cens, tens))
    {reserved : Nat} {pr : List Nat} {ex : Int × Int}
    {l : Bool} {Γ : Ctx} {Λ : List (Res D)}
    {τ : Ty} {e : Expr D Γ Λ τ} {rest : Endblock D (vertragVon D f) l (τ :: Γ) Λ} :
    (∀ {pr ex}, EndCase L O passes R A C dv cap P f fp K Ks lo rp cfp σ0 ρ0 cens tens pr ex H sc rest reserved) →
    EndCase L O passes R A C dv cap P f fp K Ks lo rp cfp σ0 ρ0 cens tens pr ex H sc (show Endblock D (vertragVon D f) l Γ Λ from .bind e rest) reserved := by
  intro ihRest c top h hK hs hW m pc σ ρ hp hlo hu hk hWa hpr
  simp only [lowEnd, ← hlo0, resultWords_vertragVon, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨⟨ce, te⟩, he, ⟨cr, tr⟩, hr, hc⟩ := h
  simp only [Prod.mk.injEq] at hc
  obtain ⟨rfl, rfl⟩ := hc
  simp only [List.length_append] at hs
  have hFB3 : FB = 4 := rfl
  have hFramePrefix := functionFrame_prefix P f
  simp only [execEnd]
  have htop := lowE_top e _ _ _ he
  have hks := hW.ks
  have hpw := PreS.welt hp.left hks hWa hW.lay (by have := hW.lo; omega)
  obtain ⟨m1, s1, a1s, value⟩ :=
    lowE_ok (same := by intro _; rfl) (σ.lese Λ e.orte) (σ.lese Λ e.orte) (fun _ h => h) hW.lay e _ ce te he (by omega) m pc ρ hpw
  have a1 := Agree.widen a1s hks
  have hWa1 : WeltAt m1 L σ := hpw.wstab m m1 hWa (a1s.mono (Nat.zero_le _))
  have hf := codeFar_right (n := ce.length) (k := cr.length) (by simpa using hp.far)
  have hp1 : PreS L m1 (pc + BitVec.ofNat 64 (16 * ce.length)) fp K (frei (τ :: Γ) reserved) cr
      (Env.cons (eval (σ.lese Λ e.orte) e (σ.lese Λ e.orte) ρ) ρ) reserved :=
    ⟨by simp only [frei, contextWords_cons]; omega, hp.small, hp.frame.agree a1, (codeAt_right hp.code).agree a1 hf, hf,
     envAt_cons (envAt_agree hp.env a1 hp.frame (Nat.le_refl _) (by omega)) value, trivial, wstab_true _ _⟩
  have ih := ihRest (ex := ex) cr tr hr (by omega) (by omega) hW m1 _ (σ.lese Λ e.orte) _ hp1
    (by simp only [frei, contextWords_cons] at hlo ⊢; omega) (hu.agree a1 hp.frame (by omega))
    (hk.agree a1 hp.frame (by omega)) hWa1 (fun j hj => by have := hpr j hj; simp only [frei, contextWords_cons] at this ⊢; omega)
  rw [pc_add1]
  exact Ret.prefix (by omega) s1 (a1.mono (by omega)) (keeps_of_agreeW hW a1 hpr (by have := hW.ks; omega)) (Ret.schrumpf ih)

end Gabbro.Stage0.Senke
