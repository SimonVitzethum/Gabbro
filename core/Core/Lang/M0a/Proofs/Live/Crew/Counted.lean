module

public import Core.Lang.M0a.Proofs.Live.Crew.Within

/-
  How many instructions one context executes from a start on without a crash where no context takes a lock: no more than
  its lines cost (`Rig.Ok.counts`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

open Classical in
/-- The instructions of context `c` among the labels. -/
noncomputable def actsOfBy (c : Ctx) (es : List (Option CEv)) : Nat := es.countP fun e => decide (ActOf e c)

variable {G : Rig} {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {c : Ctx} {K : Nat}

/-- A context that is to execute at most `n` instructions more executes no more in any run. -/
theorem Rig.Ok.counts (hG : G.Ok code decl hw ρ t W) (hl : ∀ a l r, code.instr a ≠ some (.lock l r))
    (hg : ∀ tr, ¬ G.AtGate tr c) {w u v : CSys} {es : List (Option CEv)} (hr : ReachesBy (CStep code decl hw) u es v) :
    ∀ {n : Nat} {tr : Ctx → List Exchange}, G.Runs code decl hw w (u, tr) → u.ref.started c = true →
      HaltsIn code decl hw c .many n u → (∀ e ∈ es, ¬ Crash e) → actsOfBy c es ≤ n := by
  classical
  induction hr with
  | refl => intros; exact Nat.zero_le _
  | @cons u v x e es hs _ ih =>
    intro n tr ⟨see, hcrew⟩ hst hh hn
    have hn0 := hn e List.mem_cons_self
    obtain ⟨tr', hcrew', _⟩ := hcrew.step hG.ok hG.calm hs hn0
    obtain ⟨hst', n', ev, hwalk⟩ := hcrew.hop hG.ok hG.calm hs hn0 hst (hg tr)
    have next := fun {m} (h : HaltsIn code decl hw c .many m v) =>
      ih ⟨_, hcrew'⟩ hst' h fun e he => hn e (List.mem_cons_of_mem _ he)
    rw [actsOfBy, List.countP_cons]
    by_cases ha : ActOf e c
    · rw [if_pos (decide_eq_true ha)]
      obtain ⟨i, r, _, _, hend, hi, dd, tl, rd, hx, href⟩ := ha.takes hs
      have hwait : ¬ Waits r := fun hw => by
        generalize v.ctl c = l at hx
        cases hx <;> first | exact hw.elim | exact hl _ _ _ hi
      have ahead : Ahead code decl hw c .many v u := ⟨0, [], u, i, _, .refl u, hend, hi, dd, tl, r, rd, hx, href, rfl,
        hwait⟩
      cases n with
      | zero => exact (hh v ahead).elim
      | succ n => exact Nat.succ_le_succ (next (hh v ahead))
    · rw [if_neg fun h => ha (decide_eq_true_iff.mp h), Nat.add_zero]
      obtain ⟨a, _, h⟩ := hh.of_walk hwalk
      exact next (h.mono (Nat.sub_le _ _))

end Gabbro.Core.Lang.M0a
