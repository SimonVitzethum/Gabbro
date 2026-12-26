module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Regions.Fates
public import Core.Lang.M0a.Proofs.Image.Regions.Rooms

/-
  The rooms of a context are those of its living handles, so in whole pages they are no larger than its memory
  (`Cast.Stock`), and so are they all along the steps of its thread (`Cast.Stocked.turn`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.Ref (upd)
open Gabbro.Core.S.Ledger (How Sites Sight)

/-- What the lines ask the host for: an array into an empty handle register, which fits into the `M c` words of its
    context `c` next to the arrays that are there. -/
def Cast.Asked (Z : Cast) (M : Nat → Nat) : Prop := ∀ {c t a s w S}, Z.mem c →
  Spot (Z.regs c) (Z.tree c) t (.allocS a s w) S → S.arr a = none ∧ RoomFor (M c) S (S.num w)

/-- The words of rooms, in whole pages. -/
def pagesOf (L : List (Nat × Nat)) : Nat := (L.map fun r => wholePages r.2).sum

/-- Each room at the line `u` of context `c` is that of a living handle, which names no lock, no two are the same, and
    they fit into the memory of the context. -/
structure Cast.Stock (Z : Cast) (M : Nat → Nat) (c : Nat) (u : Mid) : Prop where
  once : u.rooms.Nodup
  live : ∀ r ∈ u.rooms, ∃ a ws, (Z.img c).cell a = none ∧ u.regs.arr a = some ws ∧ r = (u.base a, ws.length)
  sum : pagesOf u.rooms ≤ M c

/-- What the thread that told `g` has from the host fits into the memory of its context. -/
structure Cast.Stocked (Z : Cast) (M : Nat → Nat) (g : Tale) : Prop where
  stock : Z.Stock M g.ctx g.line
  sum : pagesOf g.rooms ≤ M g.ctx

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {s s' : S.SState} {e : S.SEv}
  {γ γ' : Nat → Tale} {g g' : Tale} {k c : Nat} {o : How} {μ ν : Sight} {t t' : S.Thread} {M : Nat → Nat}
  {x : List Exchange} {u v : Mid} {d : Option Deed} {J : List Nat} {b : Due} {R V : Regs}

/-- The same rooms behind the same handles. -/
theorem Cast.Stock.arr (h : Z.Stock M c u) (hr : v.rooms = u.rooms) (hb : v.base = u.base)
    (ha : ∀ a ws, (Z.img c).cell a = none → u.regs.arr a = some ws → ∃ ws', v.regs.arr a = some ws' ∧
      ws'.length = ws.length) : Z.Stock M c v := by
  refine ⟨hr ▸ h.once, fun r hm => ?_, hr ▸ h.sum⟩
  rw [hr] at hm
  obtain ⟨a, ws, h1, h2, h3⟩ := h.live r hm
  obtain ⟨ws', h4, h5⟩ := ha a ws h1 h2
  exact ⟨a, ws', h1, h4, by rw [h3, hb, h5]⟩

/-- An array changes behind a handle that names a lock. -/
theorem upd_cell {l : Nat} {w : Option (List Nat)} (hl : (Z.img c).cell l ≠ none) (a : Nat) (ws : List Nat)
    (h : (Z.img c).cell a = none) (h1 : R.arr a = some ws) : ∃ ws', upd R.arr l w a = some ws' ∧
      ws'.length = ws.length := ⟨ws, (if_neg fun he => hl (by subst he; exact h)).trans h1, rfl⟩

/-- **A step of the lines keeps the memory of the context.** -/
theorem Cast.Stock.step (A : Z.Asked M) (N : Z.Racked) (h : Z.Stock M c u) (hc : Z.mem c)
    (ht : Z.Tells ⟨c, J, u, b⟩ x) (hs : u.Step d v) : Z.Stock M c v := by
  have here := ht hs.source
  cases hs with
  | store h1 _ =>
    refine h.arr rfl rfl fun a ws _ ha => ?_
    rw [setArr_arr]
    split
    · rename_i he
      rw [he, h1] at ha
      cases ha
      exact ⟨_, rfl, List.length_set⟩
    · exact ⟨ws, ha, rfl⟩
  | noRoom =>
    have h1 := (A hc here.here).1
    refine h.arr rfl rfl fun a ws _ ha => ⟨ws, ?_, rfl⟩
    show (Regs.setArr _ _ none).arr a = _
    rw [setArr_arr, if_neg fun he => ?_]
    · exact ha
    · rw [he, h1] at ha
      cases ha
  | @room R B L a s w k K b h1 h3 _ =>
    obtain ⟨hn, hf⟩ := A hc here.here
    refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, h.once⟩, fun r hm => ?_, ?_⟩
    · exact (h3 _ hm).elim (fun h4 => absurd h4 (Nat.not_le_of_lt (Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero h1))))
        fun h4 => absurd h4 (Nat.not_le_of_lt (Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero h1)))
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨a, List.replicate (R.num w) 0, N.room hc here.here, if_pos rfl,
          congrArg₂ Prod.mk (if_pos rfl).symm List.length_replicate.symm⟩
      · obtain ⟨a', ws, h4, h5, h6⟩ := h.live r hm
        have hne : a' ≠ a := fun he => by rw [he] at h5; cases hn.symm.trans h5
        exact ⟨a', ws, h4, (if_neg hne).trans h5, h6.trans (congrArg (·, ws.length) (if_neg hne).symm)⟩
    · have h4 : Roomy R B L := ⟨h.once, fun r hr => let ⟨a, ws, _, h5, h6⟩ := h.live r hr; ⟨a, ws, h5, h6⟩⟩
      obtain ⟨l, h5, rfl⟩ := h4.handles
      have h6 := hf l h5
      rw [pagesOf, List.map_cons, List.sum_cons, Nat.add_comm, List.map_map]
      exact h6
  | @drop R B L a k K ws h1 =>
    refine ⟨h.once.erase _, fun r hm => ?_, Nat.le_trans ?_ h.sum⟩
    · obtain ⟨h3, h4⟩ := h.once.mem_erase_iff.mp hm
      obtain ⟨a', ws', h5, h6, h7⟩ := h.live r h4
      have hne : a' ≠ a := fun he => by
        rw [he] at h6
        cases h1.symm.trans h6
        exact h3 (he ▸ h7)
      exact ⟨a', ws', h5, (if_neg hne).trans h6, h7⟩
    · by_cases hm : (B a, ws.length) ∈ L
      · rw [pagesOf, pagesOf, ((List.perm_cons_erase hm).map fun r => wholePages r.2).sum_nat, List.map_cons,
          List.sum_cons]
        exact Nat.le_add_left _ _
      · show pagesOf (L.erase _) ≤ pagesOf L
        rw [List.erase_of_not_mem hm]
  | _ => exact h.arr rfl rfl fun a ws _ ha => ⟨ws, ha, rfl⟩

/-- Steps nobody sees keep it. -/
theorem Cast.Stock.hush (A : Z.Asked M) (N : Z.Racked) (h : Z.Stock M g.ctx g.line) (hc : Z.mem g.ctx)
    (ht : Z.Tells g x) (hu : Relation.ReflTransGen Hush g.line v) : Z.Stock M g.ctx v := by
  induction hu with
  | refl => exact h
  | tail hu hs ih =>
    obtain ⟨y, _, h1⟩ := ht.hush hu
    cases hs with
    | quiet hs _ => exact ih.step A N hc h1 hs
    | pick hd =>
      obtain ⟨_, _, _, h2, _⟩ := pick_same hd
      exact ih.arr rfl rfl fun a ws _ ha => ⟨ws, (congrFun h2 a).trans ha, rfl⟩

/-- A room whose mark ended counts until it is given back. -/
theorem pagesOf_erase {L : List (Nat × Nat)} {r : Nat × Nat} (h : r ∈ L) : pagesOf (r :: L.erase r) = pagesOf L := by
  rw [pagesOf, pagesOf]
  exact ((List.perm_cons_erase h).map fun q : Nat × Nat => wholePages q.2).sum_nat.symm

/-- **An instruction keeps the memory of the context.** -/
theorem Cast.Acts.stocked (A : Z.Asked M) (N : Z.Racked) (L : Z.Latched Q) (h : Z.Stocked M g) (hc : Z.mem g.ctx)
    (ht : Z.Tells g x) (ha : Z.Acts img Q μ ν o g g') : Z.Stocked M g' := by
  obtain ⟨h, h'⟩ := h
  have plain : ∀ {c J u} {e : Due}, Z.Stock M c u → (∀ L, e.rooms L = L) → Z.Stocked M ⟨c, J, u, e⟩ :=
    fun h he => ⟨h, by rw [Tale.rooms, he]; exact h.sum⟩
  cases ha with
  | held _ _ hu | noRoom _ _ hu | send _ _ _ _ _ hu | look _ _ hu | miss _ _ hu | wait _ hu | intr _ hu
    | map _ _ hu => exact plain (h.step A N hc ht hu) fun _ => rfl
  | exit _ hd _ _ hu => exact plain (h.step A N hc ht hu) fun _ => by rcases hd with rfl | ⟨rfl, _⟩ <;> rfl
  | @drop c J u v r b s _ _ hm hu =>
    refine ⟨h.step A N hc ht hu, ?_⟩
    show pagesOf ((b, s) :: v.rooms) ≤ _
    rw [show v.rooms = u.rooms.erase (b, s) from hu.rooms_eq, pagesOf_erase hm]
    exact h.sum
  | given | enter | leave | unmap | asked => exact plain h fun _ => rfl
  | denied _ _ hn =>
    refine plain ?_ fun _ => rfl
    cases hn with
    | place hl hd =>
      cases hd
      exact h.arr rfl rfl (upd_cell (by rw [hl]; exact nofun))
  | lent => exact ⟨h, h'⟩
  | noted _ _ hn =>
    refine plain ?_ fun _ => rfl
    cases hn with
    | more hd hs =>
      cases hs with
      | mark | require | share | grant =>
        cases hd
        exact h.arr rfl rfl fun a ws _ ha => ⟨ws, ha, rfl⟩
      | @place a s w l r z hl =>
        cases hd
        exact h.arr rfl rfl (upd_cell (by rw [hl]; exact nofun))
    | free hl => exact h.arr rfl rfl (upd_cell (by rw [hl]; exact nofun))
  | @lock c J R V B K l w on k K' _ _ hd =>
    refine plain ?_ fun _ => rfl
    obtain ⟨_, _, _, _, h1, h2⟩ := L.locks c hc (ht rfl).here
    cases hd with
    | lock _ _ h3 =>
      cases w with
      | none => exact h.arr rfl rfl fun a ws _ ha => ⟨ws, ha, rfl⟩
      | some y => exact h.arr rfl rfl (upd_cell (h2 fun h4 => by cases h3.1.trans (h1 h4)))
  | @unlock c J R V B K l w on k K' _ _ hd =>
    refine plain ?_ fun _ => rfl
    obtain ⟨_, _, h1, h2⟩ := L.unlocks c hc (ht rfl).here
    cases hd with
    | unlock _ h3 =>
      cases w with
      | none => exact h.arr rfl rfl fun a ws _ ha => ⟨ws, ha, rfl⟩
      | some y => exact h.arr rfl rfl (upd_cell (h2 fun h4 => by cases h3.1.symm.trans (h1 h4)))
  | started | refused | joined => exact plain (h.arr rfl rfl fun a ws _ ha => ⟨ws, ha, rfl⟩) fun _ => rfl

/-- A context begins without a room. -/
theorem Cast.stocked_start (c : Nat) : Z.Stocked M (Z.start c) :=
  ⟨⟨.nil, nofun, Nat.zero_le _⟩, by rw [Z.start_rooms]; exact Nat.zero_le _⟩

/-- **What each thread has from the host fits into the memory of its context, step by step.** -/
theorem Cast.Stocked.turn (A : Z.Asked M) (N : Z.Racked) (L : Z.Latched Q) (hc : Z.mem (γ k).ctx)
    (ht : Z.Tells (γ k) x) (h : Z.Stocked M (γ k)) (T : Z.Turn img os hw Q s e s' γ γ' k o μ ν t t') :
    Z.Stocked M (γ' k) := by
  rcases T.tale with ⟨v, hv, ha⟩ | ⟨_, _, h1⟩
  · obtain ⟨y, _, h1⟩ := ht.hush hv
    have h2 : Z.Stocked M { γ k with line := v } :=
      ⟨Cast.Stock.hush (g := γ k) (v := v) A N h.stock hc ht hv, by rw [Tale.rooms_on hv]; exact h.sum⟩
    exact ha.stocked A N L h2 hc h1
  · rw [h1]
    exact h

end Gabbro.Core.Lang.M0a.OnS
