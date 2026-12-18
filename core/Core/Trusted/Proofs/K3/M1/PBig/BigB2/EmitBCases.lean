module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB.EmitBDispatch
public import Core.Trusted.Proofs.K3.M1.PBig.BigB.Step2
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.Dist
public import Core.Trusted.Proofs.K3.M1.PBig.EmitBDispatch2
public import Core.Trusted.Proofs.K3.M1.PBig.EmitBDispatch3

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Generic projections of the tier-1 successor controls of machine B
  (`TCtl.put`, `TCtl.putRel`, `TCtl.next`, `TCtl.atJoin`, `TCtl.branched`,
  `TCtl.cleared`, the record update of an emitting allocation, and the
  `allocSucc`/`allocSSucc` forms of `BigB/Step2.lean`), each by `rfl` or
  `if_pos`/`if_neg` on the small successor term, and the three per-case
  contradictions for an emitting step of `p_big` (`EmitB16`, `EmitB17`,
  `EmitB20`): a successor that only advances (`t.next`), a successful
  reporting allocation (whose freshly written handle contradicts the
  no-creation hypothesis at the successor), and a failed reporting
  allocation (whose status register is `0`, contradicting a link pair).
  The address facts are hypotheses discharged at each site by unfolding
  `GenCapRangeB`/`LinkPairB` at the concrete successor address and `omega`;
  no case is selected by trying alternatives.
-/

theorem tctl_put_reg_self (t : TCtl) (r v lb : Nat) :
    (t.put r v lb).reg r = v % 2 ^ 64 :=
  if_pos rfl

theorem tctl_put_reg_ne {t : TCtl} {q r v lb : Nat} (h : q ≠ r) :
    (t.put r v lb).reg q = t.reg q :=
  if_neg h

theorem tctl_put_cap (t : TCtl) (r v lb q : Nat) :
    (t.put r v lb).cap q = t.cap q :=
  rfl

theorem tctl_put_pc (t : TCtl) (r v lb : Nat) :
    (t.put r v lb).pc = t.pc :=
  rfl

theorem tctl_putRel_reg_self (t : TCtl) (r v lb : Nat) :
    (t.putRel r v lb).reg r = v % 2 ^ 64 :=
  if_pos rfl

theorem tctl_putRel_reg_ne {t : TCtl} {q r v lb : Nat} (h : q ≠ r) :
    (t.putRel r v lb).reg q = t.reg q :=
  if_neg h

theorem tctl_putRel_cap (t : TCtl) (r v lb q : Nat) :
    (t.putRel r v lb).cap q = t.cap q :=
  rfl

theorem tctl_putRel_pc (t : TCtl) (r v lb : Nat) :
    (t.putRel r v lb).pc = t.pc :=
  rfl

theorem tctl_next_pc (t : TCtl) :
    t.next.pc = t.pc + 1 :=
  rfl

theorem tctl_next_cap (t : TCtl) (q : Nat) :
    t.next.cap q = t.cap q :=
  rfl

theorem tctl_next_reg (t : TCtl) (q : Nat) :
    t.next.reg q = t.reg q :=
  rfl

theorem tctl_atJoin_pc (ja : Nat → Option Nat) (t : TCtl) :
    (t.atJoin ja).pc = t.pc :=
  rfl

theorem tctl_atJoin_cap (ja : Nat → Option Nat) (t : TCtl) (q : Nat) :
    (t.atJoin ja).cap q = t.cap q :=
  rfl

theorem tctl_atJoin_reg (ja : Nat → Option Nat) (t : TCtl) (q : Nat) :
    (t.atJoin ja).reg q = t.reg q :=
  rfl

theorem tctl_branched_pc (t : TCtl) (r k : Nat) :
    (t.branched r k).pc = k :=
  rfl

theorem tctl_branched_cap (t : TCtl) (r k q : Nat) :
    (t.branched r k).cap q = t.cap q :=
  rfl

theorem tctl_branched_reg (t : TCtl) (r k q : Nat) :
    (t.branched r k).reg q = t.reg q :=
  rfl

theorem tctl_cleared_pc (t : TCtl) :
    t.cleared.pc = t.pc + 1 :=
  rfl

theorem tctl_cleared_reg (t : TCtl) (q : Nat) :
    t.cleared.reg q = 0 :=
  rfl

theorem tctl_cleared_cap (t : TCtl) (q : Nat) :
    t.cleared.cap q = noHandle :=
  rfl

theorem tctl_upd_cap {t : TCtl} {F : Reg → Handle} {G : Reg → Nat} {p : Nat} {q : Reg} :
    ({ t with cap := F, capLab := G, pc := p } : TCtl).cap q = F q :=
  rfl

theorem tctl_upd_pc {t : TCtl} {F : Reg → Handle} {G : Reg → Nat} {p : Nat} :
    ({ t with cap := F, capLab := G, pc := p } : TCtl).pc = p :=
  rfl

theorem tctl_upd_reg {t : TCtl} {F : Reg → Handle} {G : Reg → Nat} {p : Nat} {q : Reg} :
    ({ t with cap := F, capLab := G, pc := p } : TCtl).reg q = t.reg q :=
  rfl

theorem allocSucc_cap_self (t : TCtl) (k sz pc shp : Nat) (capv : Handle) :
    (allocSucc t k sz capv pc shp).cap k = capv :=
  if_pos rfl

theorem allocSucc_cap_ne {t : TCtl} {q k sz pc shp : Nat} {capv : Handle} (h : q ≠ k) :
    (allocSucc t k sz capv pc shp).cap q = t.cap q :=
  if_neg h

theorem allocSucc_pc (t : TCtl) (k sz pc shp : Nat) (capv : Handle) :
    (allocSucc t k sz capv pc shp).pc = pc + 1 :=
  rfl

theorem allocSucc_reg (t : TCtl) (k sz pc shp q : Nat) (capv : Handle) :
    (allocSucc t k sz capv pc shp).reg q = t.reg q :=
  rfl

theorem allocSSucc_reg_self (t : TCtl) (k st sz pv pc shp : Nat) (capv : Handle) :
    (allocSSucc t k st sz pv capv pc shp).reg st = pv % 2 ^ 64 :=
  tctl_put_reg_self _ _ _ _

theorem allocSSucc_reg_ne {t : TCtl} {q k st sz pv pc shp : Nat} {capv : Handle} (h : q ≠ st) :
    (allocSSucc t k st sz pv capv pc shp).reg q = t.reg q := by
  rw [allocSSucc, tctl_put_reg_ne h, allocSucc_reg]

theorem allocSSucc_cap_self (t : TCtl) (k st sz pv pc shp : Nat) (capv : Handle) :
    (allocSSucc t k st sz pv capv pc shp).cap k = capv := by
  rw [allocSSucc, tctl_put_cap, allocSucc_cap_self]

theorem allocSSucc_cap_ne {t : TCtl} {q k st sz pv pc shp : Nat} {capv : Handle} (h : q ≠ k) :
    (allocSSucc t k st sz pv capv pc shp).cap q = t.cap q := by
  rw [allocSSucc, tctl_put_cap, allocSucc_cap_ne h]

theorem allocSSucc_pc (t : TCtl) (k st sz pv pc shp : Nat) (capv : Handle) :
    (allocSSucc t k st sz pv capv pc shp).pc = pc + 1 := by
  rw [allocSSucc, tctl_put_pc, allocSucc_pc]

theorem allocPSucc_eq_allocSSucc (t : TCtl) (k pg st pv pc shp : Nat) (capv : Handle) :
    allocPSucc t k pg st pv capv pc shp = allocSSucc t k st pg pv capv pc shp :=
  rfl

theorem emitAlloc_cap_self {u : TCtl} {G : Reg → Nat} {p st pv lb k : Nat} {capv : Handle} :
    (({ u with cap := fun r => if r = k then capv else u.cap r, capLab := G, pc := p } :
      TCtl).put st pv lb).cap k = capv :=
  if_pos rfl

theorem emitAlloc_cap_ne {u : TCtl} {G : Reg → Nat} {p st pv lb q k : Nat} {capv : Handle}
    (h : q ≠ k) :
    (({ u with cap := fun r => if r = k then capv else u.cap r, capLab := G, pc := p } :
      TCtl).put st pv lb).cap q = u.cap q :=
  if_neg h

/-- A successor that only advances by one (`t.next` after `atJoin`): the
    handle and the registers are unchanged, and at the successor address an
    active register is either active at the current address (contradicting
    the disjointness hypothesis) or the handle equality contradicts it. -/
theorem actB_false_of_next {t t' : TCtl} {K : Nat}
    (hcap : t'.cap K = t.cap K) (hreg : ∀ r, t'.reg r = t.reg r)
    (hgen : GenCapRangeB pBigBase t'.pc K → GenCapRangeB pBigBase t.pc K)
    (hlink : ∀ st, LinkPairB pBigBase t'.pc K st → LinkPairB pBigBase t.pc K st)
    (hK : ActB t'.pc K t')
    (hdisjK : ¬ActB t.pc K t ∨ ¬t'.cap K = t.cap K) : False := by
  rcases hdisjK with hneg | hneg
  · apply hneg
    rcases hK with hR | ⟨st, hL, hr⟩
    · exact Or.inl (hgen hR)
    · refine Or.inr ⟨st, hlink st hL, ?_⟩
      rwa [hreg st] at hr
  · exact hneg hcap

/-- A successor whose address is in no generation range or link pair at
    all (a domain switch, which clears the control): activity at the
    successor address is arithmetically impossible. -/
theorem actB_false_of_altPc {t' : TCtl} {K : Nat}
    (hgenFalse : GenCapRangeB pBigBase t'.pc K → False)
    (hlinkFalse : ∀ st, LinkPairB pBigBase t'.pc K st → False)
    (hK : ActB t'.pc K t') : False := by
  rcases hK with hR | ⟨st, hL, hr⟩
  · exact hgenFalse hR
  · exact hlinkFalse st hL

/-- A successor that writes one number register and advances (`put` or
    `putRel`, then `next`): the handles are unchanged, a generation range
    at the successor address already held at the current address, and a
    link pair at the successor address (arithmetically impossible at the
    addresses of `p_big` that write a register emittingly) already gives
    activity at the current address. -/
theorem actB_false_of_putNext {t t' : TCtl} {K : Nat}
    (hcap : t'.cap K = t.cap K)
    (hgen : GenCapRangeB pBigBase t'.pc K → GenCapRangeB pBigBase t.pc K)
    (hlink : ∀ st, LinkPairB pBigBase t'.pc K st → ActB t.pc K t)
    (hK : ActB t'.pc K t')
    (hdisjK : ¬ActB t.pc K t ∨ ¬t'.cap K = t.cap K) : False := by
  rcases hdisjK with hneg | hneg
  · apply hneg
    rcases hK with hR | ⟨st, hL, hr⟩
    · exact Or.inl (hgen hR)
    · exact hlink st hL
  · exact hneg hcap

/-- A successful reporting allocation into register `k`: a link pair at
    the successor address names `k`, whose freshly written handle
    contradicts the no-creation hypothesis; in a generation range at the
    successor address, register `k` is handled the same way and every
    other register was already in its range at the current address or
    keeps its handle. -/
theorem actB_false_of_allocSucc {t t' : TCtl} {K k : Nat}
    (hnew : K = k → False)
    (hcapNe : K ≠ k → t'.cap K = t.cap K)
    (hgen : GenCapRangeB pBigBase t'.pc K → GenCapRangeB pBigBase t.pc K)
    (hlink : ∀ st, LinkPairB pBigBase t'.pc K st → K = k)
    (hK : ActB t'.pc K t')
    (hdisjK : ¬ActB t.pc K t ∨ ¬t'.cap K = t.cap K) : False := by
  rcases hK with hR | ⟨st, hL, hr⟩
  · by_cases hKk : K = k
    · exact hnew hKk
    · rcases hdisjK with hneg | hneg
      · exact hneg (Or.inl (hgen hR))
      · exact hneg (hcapNe hKk)
  · exact hnew (hlink st hL)

/-- A failed reporting allocation into register `k` with status register
    `stReg`: a link pair at the successor address either names `stReg`
    (which the failed allocation wrote `0`, contradicting the link's
    nonzero status) or already held at the current address, where it is
    arithmetically impossible; in a generation range at the successor
    address, register `k` is in no range there and every other register
    was already in its range at the current address or keeps its handle. -/
theorem actB_false_of_allocFail {t t' : TCtl} {K k stReg : Nat}
    (hstatus : t'.reg stReg = 0)
    (hcapNe : K ≠ k → t'.cap K = t.cap K)
    (hgenK : K = k → GenCapRangeB pBigBase t'.pc K → False)
    (hgen : GenCapRangeB pBigBase t'.pc K → GenCapRangeB pBigBase t.pc K)
    (hlink : ∀ st, LinkPairB pBigBase t'.pc K st →
      st = stReg ∨ LinkPairB pBigBase t.pc K st)
    (hlinkPcFalse : ∀ st, LinkPairB pBigBase t.pc K st → False)
    (hK : ActB t'.pc K t')
    (hdisjK : ¬ActB t.pc K t ∨ ¬t'.cap K = t.cap K) : False := by
  rcases hK with hR | ⟨st, hL, hr⟩
  · by_cases hKk : K = k
    · exact hgenK hKk hR
    · rcases hdisjK with hneg | hneg
      · exact hneg (Or.inl (hgen hR))
      · exact hneg (hcapNe hKk)
  · rcases hlink st hL with hst | hLp
    · subst hst
      rw [hstatus] at hr
      exact hr rfl
    · exact hlinkPcFalse st hLp

/-- The handle a successful allocation writes is the created cell of the
    allocation event, recorded live at the next index: it contradicts the
    no-creation hypothesis of the top-label case of `CellLabel`. -/
theorem false_of_newHandle {x : Execution} {i : Nat} {t' : TCtl} {K base gen : Nat}
    (hnocr : ∀ a size owner l kind purpose st,
      ¬(x.Created a (t'.cap K).base size (t'.cap K).gen owner l kind purpose ∧
        x.cellsAt (i + 1) (t'.cap K).base = some (size, (t'.cap K).gen, st) ∧
        st ≠ CellState.freed))
    (hcap : t'.cap K = ⟨base, gen, true⟩)
    {sz c owner label purpose dur shp : Nat} {kind : CellKind}
    {ly : Nat → Option (Nat × Nat)}
    (hev : x.event i = some (.alloc c base sz gen owner label kind purpose dur ly shp)) :
    False := by
  refine hnocr i sz owner label kind purpose CellState.live ⟨?_, ?_, ?_⟩
  · rw [hcap]
    exact ⟨c, dur, ly, shp, hev⟩
  · rw [hcap]
    exact cellsAt_alloc_succ (kind := 0) (ly := 0) hev
  · intro hcon
    cases hcon

end Gabbro.Core.Goal.M1.BigB
