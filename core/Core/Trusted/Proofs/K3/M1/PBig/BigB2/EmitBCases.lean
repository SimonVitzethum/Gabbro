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
  Generic projections of the tier-1 successor controls of machine B and
  per-case contradictions for emitting steps of `p_big`.
-/

set_option maxHeartbeats 30000 in
theorem tctl_put_reg_self (t : TCtl) (r v lb : Nat) :
    (t.put r v lb).reg r = v % 2 ^ 64 :=
  if_pos rfl

set_option maxHeartbeats 30000 in
theorem tctl_put_reg_ne {t : TCtl} {q r v lb : Nat} (h : q ≠ r) :
    (t.put r v lb).reg q = t.reg q :=
  if_neg h

set_option maxHeartbeats 30000 in
theorem tctl_put_cap (t : TCtl) (r v lb q : Nat) :
    (t.put r v lb).cap q = t.cap q :=
  rfl

set_option maxHeartbeats 30000 in
theorem tctl_put_pc (t : TCtl) (r v lb : Nat) :
    (t.put r v lb).pc = t.pc :=
  rfl


set_option maxHeartbeats 30000 in
theorem tctl_putRel_cap (t : TCtl) (r v lb q : Nat) :
    (t.putRel r v lb).cap q = t.cap q :=
  rfl

set_option maxHeartbeats 30000 in
theorem tctl_putRel_pc (t : TCtl) (r v lb : Nat) :
    (t.putRel r v lb).pc = t.pc :=
  rfl

set_option maxHeartbeats 30000 in
theorem tctl_next_pc (t : TCtl) :
    t.next.pc = t.pc + 1 :=
  rfl

set_option maxHeartbeats 30000 in
theorem tctl_next_cap (t : TCtl) (q : Nat) :
    t.next.cap q = t.cap q :=
  rfl

set_option maxHeartbeats 30000 in
theorem tctl_next_reg (t : TCtl) (q : Nat) :
    t.next.reg q = t.reg q :=
  rfl

set_option maxHeartbeats 30000 in
theorem tctl_atJoin_pc (ja : Nat → Option Nat) (t : TCtl) :
    (t.atJoin ja).pc = t.pc :=
  rfl

set_option maxHeartbeats 30000 in
theorem tctl_atJoin_cap (ja : Nat → Option Nat) (t : TCtl) (q : Nat) :
    (t.atJoin ja).cap q = t.cap q :=
  rfl

set_option maxHeartbeats 30000 in
theorem tctl_atJoin_reg (ja : Nat → Option Nat) (t : TCtl) (q : Nat) :
    (t.atJoin ja).reg q = t.reg q :=
  rfl

set_option maxHeartbeats 30000 in
theorem tctl_branched_pc (t : TCtl) (r k : Nat) :
    (t.branched r k).pc = k :=
  rfl

set_option maxHeartbeats 30000 in
theorem tctl_cleared_pc (t : TCtl) :
    t.cleared.pc = t.pc + 1 :=
  rfl


set_option maxHeartbeats 30000 in
theorem tctl_upd_pc {t : TCtl} {F : Reg → Handle} {G : Reg → Nat} {p : Nat} :
    ({ t with cap := F, capLab := G, pc := p } : TCtl).pc = p :=
  rfl

set_option maxHeartbeats 30000 in
theorem allocSucc_cap_self (t : TCtl) (k sz pc shp : Nat) (capv : Handle) :
    (allocSucc t k sz capv pc shp).cap k = capv :=
  if_pos rfl

set_option maxHeartbeats 30000 in
theorem allocSucc_cap_ne {t : TCtl} {q k sz pc shp : Nat} {capv : Handle} (h : q ≠ k) :
    (allocSucc t k sz capv pc shp).cap q = t.cap q :=
  if_neg h






set_option maxHeartbeats 30000 in
theorem emitAlloc_cap_self {u : TCtl} {G : Reg → Nat} {p st pv lb k : Nat} {capv : Handle} :
    (({ u with cap := fun r => if r = k then capv else u.cap r, capLab := G, pc := p } :
      TCtl).put st pv lb).cap k = capv :=
  if_pos rfl

set_option maxHeartbeats 30000 in
theorem emitAlloc_cap_ne {u : TCtl} {G : Reg → Nat} {p st pv lb q k : Nat} {capv : Handle}
    (h : q ≠ k) :
    (({ u with cap := fun r => if r = k then capv else u.cap r, capLab := G, pc := p } :
      TCtl).put st pv lb).cap q = u.cap q :=
  if_neg h

set_option maxHeartbeats 30000 in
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

set_option maxHeartbeats 30000 in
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

set_option maxHeartbeats 30000 in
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

set_option maxHeartbeats 30000 in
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

set_option maxHeartbeats 30000 in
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

set_option maxHeartbeats 30000 in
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


set_option maxHeartbeats 30000 in
theorem linkPairB_false_at_29 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 29) K st) :
    False := by
  unfold LinkPairB at h
  omega

set_option maxHeartbeats 30000 in
theorem linkPairB_false_at_37 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 37) K st) :
    False := by
  unfold LinkPairB at h
  omega

set_option maxHeartbeats 30000 in
/-- An address that is no generation-range start at or after `base + 1`
    for the offsets of `genCapRangeB_succ1`–`genCapRangeB_succ4`: if
    `base + (m + 1)` is not any of those starts, it is not `base + n` for
    any start `n`. -/
theorem genStarts_ne {base m n : Nat}
    (hn : n = 8 ∨ n = 20 ∨ n = 26 ∨ n = 33 ∨ n = 42 ∨ n = 51 ∨ n = 56 ∨
      n = 64 ∨ n = 73 ∨ n = 82 ∨ n = 90 ∨ n = 98 ∨ n = 104 ∨ n = 111 ∨ n = 122 ∨
      n = 131 ∨ n = 11 ∨ n = 14 ∨ n = 114)
    (hm : m + 1 ≠ 8 ∧ m + 1 ≠ 20 ∧ m + 1 ≠ 26 ∧ m + 1 ≠ 33 ∧ m + 1 ≠ 42 ∧
      m + 1 ≠ 51 ∧ m + 1 ≠ 56 ∧ m + 1 ≠ 64 ∧ m + 1 ≠ 73 ∧ m + 1 ≠ 82 ∧
      m + 1 ≠ 90 ∧ m + 1 ≠ 98 ∧ m + 1 ≠ 104 ∧ m + 1 ≠ 111 ∧ m + 1 ≠ 122 ∧
      m + 1 ≠ 131 ∧ m + 1 ≠ 11 ∧ m + 1 ≠ 14 ∧ m + 1 ≠ 114) :
    base + m + 1 ≠ base + n := by
  intro hEq
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19⟩ := hm
  have hmn : m + 1 = n := by omega
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 hmn
  · exact h2 hmn
  · exact h3 hmn
  · exact h4 hmn
  · exact h5 hmn
  · exact h6 hmn
  · exact h7 hmn
  · exact h8 hmn
  · exact h9 hmn
  · exact h10 hmn
  · exact h11 hmn
  · exact h12 hmn
  · exact h13 hmn
  · exact h14 hmn
  · exact h15 hmn
  · exact h16 hmn
  · exact h17 hmn
  · exact h18 hmn
  · exact h19 hmn

set_option maxHeartbeats 30000 in
/-- An address that is no link-pair address at or after `base + 1` for
    the offsets of `linkPairB_succ`: if `base + (m + 1)` is not any of
    those addresses, it is not `base + n` for any of them. -/
theorem linkStarts_ne {base m n : Nat}
    (hn : n = 6 ∨ n = 9 ∨ n = 12 ∨ n = 24 ∨ n = 31 ∨ n = 40 ∨ n = 49 ∨
      n = 54 ∨ n = 62 ∨ n = 71 ∨ n = 80 ∨ n = 88 ∨ n = 96 ∨ n = 102 ∨ n = 109 ∨
      n = 112 ∨ n = 129)
    (hm : m + 1 ≠ 6 ∧ m + 1 ≠ 9 ∧ m + 1 ≠ 12 ∧ m + 1 ≠ 24 ∧ m + 1 ≠ 31 ∧
      m + 1 ≠ 40 ∧ m + 1 ≠ 49 ∧ m + 1 ≠ 54 ∧ m + 1 ≠ 62 ∧ m + 1 ≠ 71 ∧
      m + 1 ≠ 80 ∧ m + 1 ≠ 88 ∧ m + 1 ≠ 96 ∧ m + 1 ≠ 102 ∧ m + 1 ≠ 109 ∧
      m + 1 ≠ 112 ∧ m + 1 ≠ 129) :
    base + m + 1 ≠ base + n := by
  intro hEq
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hm
  have hmn : m + 1 = n := by omega
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl
  · exact h1 hmn
  · exact h2 hmn
  · exact h3 hmn
  · exact h4 hmn
  · exact h5 hmn
  · exact h6 hmn
  · exact h7 hmn
  · exact h8 hmn
  · exact h9 hmn
  · exact h10 hmn
  · exact h11 hmn
  · exact h12 hmn
  · exact h13 hmn
  · exact h14 hmn
  · exact h15 hmn
  · exact h16 hmn
  · exact h17 hmn

set_option maxHeartbeats 30000 in
/-- A generation range at the successor address already held at the
    current address, unless the successor address is a range start. -/
theorem genCapRangeB_pred {base pc K : Nat} (h : GenCapRangeB base (pc + 1) K)
    (hstart : ∀ n, (n = 8 ∨ n = 20 ∨ n = 26 ∨ n = 33 ∨ n = 42 ∨ n = 51 ∨ n = 56 ∨
      n = 64 ∨ n = 73 ∨ n = 82 ∨ n = 90 ∨ n = 98 ∨ n = 104 ∨ n = 111 ∨ n = 122 ∨
      n = 131 ∨ n = 11 ∨ n = 14 ∨ n = 114) → pc + 1 ≠ base + n) :
    GenCapRangeB base pc K := by
  have hK : K = 1 ∨ K = 2 ∨ K = 3 ∨ K = 4 := by
    unfold GenCapRangeB at h
    omega
  rcases hK with rfl | rfl | rfl | rfl
  · rcases genCapRangeB_succ1 h with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
      | h1 | h1 | h1 | h1 | h1 | h1 | h1
    · exact h1
    all_goals exact absurd h1 (hstart _ (by omega))
  · rcases genCapRangeB_succ2 h with h1 | h1 | h1
    · exact h1
    all_goals exact absurd h1 (hstart _ (by omega))
  · rcases genCapRangeB_succ3 h with h1 | h1
    · exact h1
    all_goals exact absurd h1 (hstart _ (by omega))
  · rcases genCapRangeB_succ4 h with h1 | h1
    · exact h1
    all_goals exact absurd h1 (hstart _ (by omega))

set_option maxHeartbeats 30000 in
/-- A link pair at the successor address already held at the current
    address, unless the successor address is a link-pair address. -/
theorem linkPairB_pred {base pc K st : Nat} (h : LinkPairB base (pc + 1) K st)
    (hstart : ∀ n, (n = 6 ∨ n = 9 ∨ n = 12 ∨ n = 24 ∨ n = 31 ∨ n = 40 ∨ n = 49 ∨
      n = 54 ∨ n = 62 ∨ n = 71 ∨ n = 80 ∨ n = 88 ∨ n = 96 ∨ n = 102 ∨ n = 109 ∨
      n = 112 ∨ n = 129) → pc + 1 ≠ base + n) :
    LinkPairB base pc K st := by
  rcases linkPairB_succ h with h1 | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
    | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
    | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
    | ⟨h1, -, -⟩
  · exact h1
  all_goals exact absurd h1 (hstart _ (by omega))

set_option maxHeartbeats 30000 in
/-- Activity at the successor address transfers to the current address
    when both generation ranges and link pairs do. -/
theorem actB_transfer_gen {t t' : TCtl} {K pc pc' : Nat}
    (hpc : t.pc = pBigBase + pc) (hpc' : t'.pc = pBigBase + pc')
    (hK : ActB t'.pc K t')
    (hgen : GenCapRangeB pBigBase (pBigBase + pc') K →
      GenCapRangeB pBigBase (pBigBase + pc) K)
    (hlink : ∀ st, LinkPairB pBigBase (pBigBase + pc') K st →
      GenCapRangeB pBigBase (pBigBase + pc) K) :
    ActB t.pc K t := by
  rcases hK with hR | ⟨st, hL, hr⟩
  · rw [hpc'] at hR
    exact Or.inl (by rw [hpc]; exact hgen hR)
  · rw [hpc'] at hL
    exact Or.inl (by rw [hpc]; exact hlink st hL)

set_option maxHeartbeats 30000 in
/-- Activity at the successor address transfers to the current address
    through a link pair at register `st0` when every range and link pair
    at the successor address already gives a range or that link pair at
    the current address, and `st0` is nonzero at the current control. -/
theorem actB_silent_transfer {t t' : TCtl} {K pc pc' st0 : Nat}
    (hpc : t.pc = pBigBase + pc) (hpc' : t'.pc = pBigBase + pc')
    (hK : ActB t'.pc K t') (hreg0 : t.reg st0 ≠ 0)
    (hgen : GenCapRangeB pBigBase (pBigBase + pc') K →
      GenCapRangeB pBigBase (pBigBase + pc) K ∨ LinkPairB pBigBase (pBigBase + pc) K st0)
    (hlink : ∀ st, LinkPairB pBigBase (pBigBase + pc') K st →
      GenCapRangeB pBigBase (pBigBase + pc) K ∨ LinkPairB pBigBase (pBigBase + pc) K st0) :
    ActB t.pc K t := by
  rcases hK with hR | ⟨st, hL, hr⟩
  · rw [hpc'] at hR
    rcases hgen hR with h1 | h1
    · exact Or.inl (by rw [hpc]; exact h1)
    · exact Or.inr ⟨st0, by rw [hpc]; exact h1, hreg0⟩
  · rw [hpc'] at hL
    rcases hlink st hL with h1 | h1
    · exact Or.inl (by rw [hpc]; exact h1)
    · exact Or.inr ⟨st0, by rw [hpc]; exact h1, hreg0⟩

set_option maxHeartbeats 30000 in
/-- Activity at the successor address of an allocation step, for a
    register other than the allocation's handle register, transfers to
    the current address: ranges transfer and link pairs at the successor
    address name the handle register. -/
theorem actB_of_alloc_ne {t t' : TCtl} {K k : Nat}
    (hK : ActB t'.pc K t') (hKk : K ≠ k)
    (hgen : GenCapRangeB pBigBase t'.pc K → GenCapRangeB pBigBase t.pc K)
    (hlinkK : ∀ st, LinkPairB pBigBase t'.pc K st → K = k) :
    ActB t.pc K t := by
  rcases hK with hR | ⟨st, hL, hr⟩
  · exact Or.inl (hgen hR)
  · exact absurd (hlinkK st hL) hKk

set_option maxHeartbeats 30000 in
/-- No register is active at the successor address of a failed allocation
    into register `k` when the status register is `stReg`: ranges at the
    successor address for `k` are impossible there, and a link pair there
    names the status register, which the failure wrote `0`. -/
theorem actB_false_of_allocFail_k {t' : TCtl} {k stReg : Nat}
    (hstatus : t'.reg stReg = 0)
    (hgenK : GenCapRangeB pBigBase t'.pc k → False)
    (hlink : ∀ st, LinkPairB pBigBase t'.pc k st → st = stReg)
    (hK : ActB t'.pc k t') : False := by
  rcases hK with hR | ⟨st, hL, hr⟩
  · exact hgenK hR
  · have hst := hlink st hL
    subst hst
    rw [hstatus] at hr
    exact hr rfl

set_option maxHeartbeats 30000 in
theorem genCapRangeB_at_20 : GenCapRangeB pBigBase (pBigBase + 20) 2 := by
  unfold GenCapRangeB
  omega

set_option maxHeartbeats 30000 in
theorem genCapRangeB_at_21 : GenCapRangeB pBigBase (pBigBase + 21) 1 := by
  unfold GenCapRangeB
  omega

set_option maxHeartbeats 30000 in
theorem genCapRangeB_at_26 : GenCapRangeB pBigBase (pBigBase + 26) 1 := by
  unfold GenCapRangeB
  omega

set_option maxHeartbeats 30000 in
theorem genCapRangeB_false_at_21 (h : GenCapRangeB pBigBase (pBigBase + 21) 2) : False := by
  unfold GenCapRangeB at h
  omega

set_option maxHeartbeats 30000 in
theorem genCapRangeB_false_at_22 (h : GenCapRangeB pBigBase (pBigBase + 22) 1) : False := by
  unfold GenCapRangeB at h
  omega

set_option maxHeartbeats 30000 in
theorem genCapRangeB_false_at_27 (h : GenCapRangeB pBigBase (pBigBase + 27) 1) : False := by
  unfold GenCapRangeB at h
  omega

set_option maxHeartbeats 30000 in
theorem linkPairB_false_at_21 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 21) K st) :
    False := by
  unfold LinkPairB at h
  omega

set_option maxHeartbeats 30000 in
theorem linkPairB_false_at_22 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 22) K st) :
    False := by
  unfold LinkPairB at h
  omega

set_option maxHeartbeats 30000 in
theorem linkPairB_false_at_27 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 27) K st) :
    False := by
  unfold LinkPairB at h
  omega

set_option maxHeartbeats 30000 in
/-- The top-label case of `liveB_succ`: a handle active before the step
    and unchanged by it keeps a created, recorded-not-freed cell at the
    next index, unless the step's event frees it at its base, crashes, or
    allocates at its base. -/
theorem liveB_top_false {x : Execution} {i : Nat} {t t' : TCtl} {K : Nat} {e : Ev}
    {ja : Nat → Option Nat}
    (hgenBs : GenB x i (t.atJoin ja).pc (t.atJoin ja))
    (hact : ActB t.pc K t)
    (hcapEq : t'.cap K = t.cap K)
    (hev : x.event i = some e)
    (hfree : ∀ c h d shp, e = .free c h d shp → h.base ≠ (t.cap K).base)
    (hcrash : e ≠ .crash)
    (halloc : ∀ c sz gn ow lb kd pu du ly shp,
      e = .alloc c (t.cap K).base sz gn ow lb kd pu du ly shp → False)
    (hnocr : ∀ a size owner l kind purpose st,
      ¬(x.Created a (t'.cap K).base size (t'.cap K).gen owner l kind purpose ∧
        x.cellsAt (i + 1) (t'.cap K).base = some (size, (t'.cap K).gen, st) ∧
        st ≠ CellState.freed)) :
    False := by
  obtain ⟨a1, sz1, own1, l1, kd1, pu1, st1, hcr1, hcell1, hne1⟩ := genB_alive hgenBs hact
  obtain ⟨st2, hcell2, hne2⟩ := cellsAt_alive_of_alive (i + 1) i (t.cap K).base sz1
    (t.cap K).gen st1 (by omega) hcell1 hne1 (by
      intro f e0 hf hf1 hf2
      have hfi : f = i := by omega
      subst hfi
      have hee := Option.some.inj (hev.symm.trans hf)
      subst hee
      exact ⟨hfree, hcrash, halloc⟩)
  exact hnocr a1 sz1 own1 l1 kd1 pu1 st2
    ⟨by rw [hcapEq]; exact hcr1, by rw [hcapEq]; exact hcell2, hne2⟩

set_option maxHeartbeats 30000 in
theorem genCapRangeB_false_at_6 (h : GenCapRangeB pBigBase (pBigBase + 6) 1) : False := by
  unfold GenCapRangeB at h
  omega

set_option maxHeartbeats 30000 in
theorem genCapRangeB_false_at_9 (h : GenCapRangeB pBigBase (pBigBase + 9) 2) : False := by
  unfold GenCapRangeB at h
  omega

set_option maxHeartbeats 30000 in
theorem genCapRangeB_false_at_12 (h : GenCapRangeB pBigBase (pBigBase + 12) 3) : False := by
  unfold GenCapRangeB at h
  omega

set_option maxHeartbeats 30000 in
theorem linkPairB_at_6 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 6) K st) :
    K = 1 ∧ st = 8 := by
  unfold LinkPairB at h
  omega

set_option maxHeartbeats 30000 in
theorem linkPairB_at_9 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 9) K st) :
    K = 2 ∧ st = 8 := by
  unfold LinkPairB at h
  omega

set_option maxHeartbeats 30000 in
theorem linkPairB_at_12 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 12) K st) :
    K = 3 ∧ st = 8 := by
  unfold LinkPairB at h
  omega

set_option maxHeartbeats 30000 in
theorem linkPairB_false_at_15 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 15) K st) :
    False := by
  unfold LinkPairB at h
  omega

set_option maxHeartbeats 30000 in
theorem linkPairB_false_at_16 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 16) K st) :
    False := by
  unfold LinkPairB at h
  omega

set_option maxHeartbeats 30000 in
theorem linkPairB_false_at_17 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 17) K st) :
    False := by
  unfold LinkPairB at h
  omega

set_option maxHeartbeats 30000 in
theorem linkPairB_false_at_18 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 18) K st) :
    False := by
  unfold LinkPairB at h
  omega

set_option maxHeartbeats 30000 in
theorem linkPairB_false_at_19 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 19) K st) :
    False := by
  unfold LinkPairB at h
  omega

set_option maxHeartbeats 30000 in
theorem linkPairB_false_at_36 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 36) K st) :
    False := by
  unfold LinkPairB at h
  omega

end Gabbro.Core.Goal.M1.BigB
