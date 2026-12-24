module

public import Core.Lang.M0a.Proofs.Image.Regions.Path
public import Core.Lang.M0a.Proofs.Image.Run.Program
public import Core.Lang.M0a.Proofs.B.Stand

/-
  The rooms of a line are those of the living handles, and together they are no larger than the memory of the program.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal Gabbro.Core.Ref

variable {I : Img} {T : Mid → Due → Pt → Prop} {o u v : Mid} {d₀ : Due} {os : S.Os} {tr : S.STrace} {fin : S.SState}
  {f : Nat → Place} {i M : Nat} {R V : Regs} {B B' : Nat → Nat} {L L' : List (Nat × Nat)} {k m : KCode}
  {K K' : List KCode} {e : Option Deed}

/-- What every line keeps holds all along a walk. -/
theorem Walk.always (W : Walk I T o d₀ os tr fin f) {P : Mid → Prop} (h0 : P o)
    (hs : ∀ u e v, u.Step e v → P u → P v) : ∀ i, i ≤ tr.length → P (f i).mid := by
  have hq : ∀ {u v}, Quiets u v → P u → P v := fun h hu => by
    induction h with
    | refl => exact hu
    | tail _ h ih => exact hs _ _ _ h.choose_spec.1 ih
  intro i
  induction i with
  | zero => exact fun _ => W.mid ▸ h0
  | succ i ih =>
    intro hi
    have hu := ih (Nat.le_of_succ_le hi)
    have hd := W.does (i := i) (s := tr[i].1) (e := tr[i].2) (List.getElem?_eq_getElem hi)
    generalize (f i).mid = u at *
    generalize (f i).due = d at *
    generalize (f (i + 1)).mid = u' at *
    generalize (f (i + 1)).due = d' at *
    cases hd with
    | still => exact hu
    | crash => exact h0
    | go _ _ _ _ _ hv => exact hq hv hu
    | mark _ _ _ _ hv hm =>
      have hu := hq hv hu
      cases hm with
      | held h | drop _ h => exact hs _ _ _ h hu
      | given | enter | leave => exact hu
    | call _ _ _ _ _ hv hc =>
      have hu := hq hv hu
      cases hc with
      | map _ _ _ _ _ _ h | noMap _ _ _ h | send _ _ _ h | look _ _ _ h | exit _ _ _ h | wait _ _ h =>
        exact hs _ _ _ h hu
      | unmap => exact hu
    | miss _ _ _ _ _ _ _ hv h | intr _ _ _ _ _ _ _ hv h => exact hs _ _ _ h (hq hv hu)

/-- The words behind a handle. -/
def Regs.size (R : Regs) (a : Nat) : Nat := ((R.arr a).map List.length).getD 0

/-- Each room is that of a living handle, and no two are the same. -/
structure Roomy (R : Regs) (B : Nat → Nat) (L : List (Nat × Nat)) : Prop where
  once : L.Nodup
  live : ∀ c ∈ L, ∃ a ws, R.arr a = some ws ∧ c = (B a, ws.length)

theorem Roomy.arr (h : Roomy R B L) (ha : ∀ a ws, R.arr a = some ws → ∃ ws', V.arr a = some ws' ∧ ws'.length =
    ws.length) :
    Roomy V B L :=
  ⟨h.once, fun c hc => let ⟨a, ws, h1, h2⟩ := h.live c hc; let ⟨ws', h3, h4⟩ := ha a ws h1;
      ⟨a, ws', h3, by rw [h2, h4]⟩⟩

/-- The handles of the rooms. -/
theorem Roomy.handles (h : Roomy R B L) : ∃ l : List Nat, l.Nodup ∧ L = l.map fun a => (B a, Regs.size R a) := by
  obtain ⟨h1, h2⟩ := h
  induction L with
  | nil => exact ⟨[], .nil, rfl⟩
  | cons c L ih =>
    obtain ⟨h3, h4⟩ := List.nodup_cons.mp h1
    obtain ⟨l, h5, h6⟩ := ih h4 fun c hc => h2 c (List.mem_cons_of_mem _ hc)
    obtain ⟨a, ws, h7, h8⟩ := h2 c List.mem_cons_self
    have h9 : c = (B a, Regs.size R a) := by rw [h8, Regs.size, h7]; rfl
    refine ⟨a :: l, List.nodup_cons.mpr ⟨fun ha => h3 ?_, h5⟩, by rw [List.map_cons, ← h9, ← h6]⟩
    rw [h6, h9]
    exact List.mem_map.mpr ⟨a, ha, rfl⟩

/-- The rooms fit into the memory next to a new array, in whole pages. -/
theorem Roomy.fits (h : Roomy R B L) {a s w : Nat} (hi : InHand M (.allocS a s w) R) :
    (L.map fun c => wholePages c.2).sum + wholePages (R.num w) ≤ M := by
  obtain ⟨_, vs, t, h1, _, _, h2⟩ := hi
  obtain ⟨l, h3, rfl⟩ := h.handles
  refine Nat.le_trans (Nat.add_le_add_right ?_ _) h2
  rw [List.map_map]
  exact own_pages (f := id) (m := R.arr) (fun k ws hk => by
    obtain ⟨v, hv, n, l, h4, h5, h6⟩ := h1 k ws hk
    exact ⟨v, hv, k, n, l, h4, rfl, h5, h6⟩) l h3

/-- What holds of the rooms at every line. -/
structure Within (M : Nat) (u : Mid) : Prop where
  fine : u.over = false → FineOn (Sound none M) u.rest u.regs u.now
  roomy : Roomy u.regs u.base u.rooms
  sum : (u.rooms.map fun c => wholePages c.2).sum ≤ M

theorem setArr_arr (R : Regs) (a b : Nat) (w : Option (List Nat)) : (R.setArr a w).arr b = if b = a then w else R.arr b
    := rfl

theorem Within.step (h : Within M u) (hs : u.Step e v) : Within M v := by
  have hf := h.fine hs.source
  refine ⟨hs.fine hf, ?_, ?_⟩
  · obtain ⟨_, h2, _⟩ := h
    cases hs with
    | store h1 _ =>
      refine h2.arr fun a ws ha => ?_
      rw [setArr_arr]
      split
      · rename_i he
        rw [he, h1] at ha
        cases ha
        exact ⟨_, rfl, List.length_set⟩
      · exact ⟨ws, ha, rfl⟩
    | noRoom h1 =>
      refine h2.arr fun a ws ha => ⟨ws, ?_, rfl⟩
      show (Regs.setArr _ _ none).arr a = _
      rw [setArr_arr, if_neg fun he => ?_]
      · exact ha
      · rw [he, (hf.here).2.1.1] at ha
        cases ha
    | @room R B L a s w k K b h1 h3 _ =>
      have hn := (hf.here).2.1.1
      refine ⟨List.nodup_cons.mpr ⟨fun hc => ?_, h2.once⟩, fun c hc => ?_⟩
      · rcases h3 _ hc with h4 | h4 <;> exact absurd h4 (Nat.not_le_of_lt (Nat.lt_add_of_pos_right
            (Nat.pos_of_ne_zero h1)))
      · rcases List.mem_cons.mp hc with rfl | hc
        · refine ⟨a, List.replicate (R.num w) 0, if_pos rfl,
            congrArg₂ Prod.mk (if_pos rfl).symm List.length_replicate.symm⟩
        · obtain ⟨a', ws, h4, h5⟩ := h2.live c hc
          have hne : a' ≠ a := fun he => by rw [he, hn] at h4; cases h4
          refine ⟨a', ws, (if_neg hne).trans h4,
            h5.trans (congrArg (fun x => (x, ws.length)) (if_neg hne).symm)⟩
    | @drop R B L a k K ws h1 =>
      refine ⟨h2.once.erase _, fun c hc => ?_⟩
      obtain ⟨h3, h4⟩ := h2.once.mem_erase_iff.mp hc
      obtain ⟨a', ws', h5, h6⟩ := h2.live c h4
      have hne : a' ≠ a := fun he => by
        rw [he, h1] at h5
        cases h5
        exact h3 (he ▸ h6)
      exact ⟨a', ws', (if_neg hne).trans h5, h6⟩
    | _ => exact h2.arr fun a ws ha => ⟨ws, ha, rfl⟩
  · cases hs with
    | room h1 h3 _ =>
      rw [List.map_cons, List.sum_cons, Nat.add_comm]
      exact h.roomy.fits (hf.here).2.1
    | @drop R B L a k K ws h1 =>
      refine Nat.le_trans ?_ h.sum
      by_cases hc : (B a, ws.length) ∈ L
      · rw [((List.perm_cons_erase hc).map fun c => wholePages c.2).sum_nat, List.map_cons, List.sum_cons]
        exact Nat.le_add_left _ _
      · rw [List.erase_of_not_mem hc]
    | _ => exact h.sum

/-- The first line of an accepted program. -/
theorem within_first {p : Prog} (hp : p.Accepted) : Within p.decls.memory (Mid.first p.code) :=
  ⟨fun _ => ⟨fun h => hp.spotSound h, fun _ => trivial⟩, ⟨.nil, nofun⟩, Nat.zero_le _⟩

end Gabbro.Core.Lang.M0a.OnS
