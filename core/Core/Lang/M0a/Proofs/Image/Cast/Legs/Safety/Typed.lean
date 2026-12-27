module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Safety.Pure

/-
  **Typed memory on machine S for a text that starts contexts** (`Cast.typed`): every region is laid out in slots of
  eight bytes (`Cast.layout`), and an access covers one of them, or a word of a lock.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (Sites Book Annals)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {a b m l k p : Nat} {ly : List (Nat × Nat)}
  {tr : S.STrace} {needs : Nat → List Nat} {γ : Nat → Nat → Tale} {K : Nat → Book} {V : Nat → S.SState}
  (O : Z.Ok img os hw Q) (R : Z.Orders needs)

include O R in
/-- The layout of a region a step makes. -/
theorem Cast.layout (h : Annals (Z.trail img os Q) tr img os hw Q (Z.start 0) tr.length γ K V)
    (h1 : tr.op img m = some (.alloc b a l k p ly)) : ly = S.layoutBytes a := by
  have hm := S.Ledger.op_lt h1
  obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[m]? = some q := ⟨_, List.getElem?_eq_getElem hm⟩
  obtain ⟨rfl, _, _, _, _, _, _, _, T, _⟩ := Cast.at_turn O R h hq (op_how hq h1)
  rw [S.Ledger.op_read hq T.stepped.step T.stepped.before T.stepped.how] at h1
  obtain ⟨op, _, h2⟩ := Option.map_eq_some_iff.mp h1
  cases op <;> cases h2
  rfl

variable (P : Z.Plots img.decl.locks) (N : Z.Racked) (G : Z.Gives) (hap : S.Ledger.Apart os) (h0 : Z.entry 0 = 0)
  (hz : img.decl.ctxOf (0, 0) = some 0) (h : Annals (Z.trail img os Q) tr img os hw Q (Z.start 0) tr.length γ K V)
  (hp : ∀ i b, tr.op img i ≠ some (.protect b)) (hw' : ∀ i d, tr.op img i ≠ some (.switchDomain d))
  (F : Reticent img) (H : Z.Grounds img.decl.locks) (hE : S.LockExclusive tr img) (hl : img.loaded = os.loaded)
  (hd : ∀ x, S.Taint.inDurable img x = false) (hW : ∀ i, S.LFlows (tr.writeLabel img i) 0)

include O R P N G hap h0 hz h hp hw' F H hE hl hd hW

/-- **Typed memory.** -/
theorem Cast.typed : S.Typed tr img := fun i x hx => by
  cases h1 : x.locked with
  | true => exact .inr <| .inl (Cast.on_lock O R P N hap h H hl hd (hW i) hx h1)
  | false =>
    obtain ⟨m, j, r, h2, h3, _, ⟨z, h5, h6, h7⟩, _⟩ := Cast.reached O R P N G hap h0 hz h hp hw' F H hE hx h1
    obtain ⟨k, p, ly, h8⟩ := h2.alloc
    refine .inl ⟨m, _, _, _, k, p, ly, h8, ?_, ?_, h3, ?_, ?_⟩
    · rw [h5]; exact Nat.mul_le_mul_left 8 h6
    · rw [h5]; exact up' h7
    · rw [Cast.layout O R h h8, h5]
      refine List.mem_map.mpr ⟨z - r.1, List.mem_range.mpr ?_, ?_⟩
      · rw [Nat.mul_div_cancel_left _ (Nat.succ_pos 7)]
        exact Nat.sub_lt_left_of_lt_add h6 h7
      · rw [Nat.mul_sub]
    · rw [h5]
      exact Nat.mul_mod_right 8 z

end Gabbro.Core.Lang.M0a.OnS
