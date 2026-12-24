module

public import Core.Lang.M0a.Proofs.Image.Regions.Stays
public import Core.Lang.M0a.Proofs.Image.Regions.Rooms
public import Core.Lang.M0a.Proofs.B.Header

/-
  The regions live at a step have no more words than the memory limit.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal Gabbro.Core.S

variable {I : Img} {T : Mid → Due → Pt → Prop} {o u : Mid} {d d₀ : Due} {s : S.SState}
  {img : S.SImage} {os : S.Os} {hw : S.SHw} {tr : S.STrace} {fin : S.SState} {i c M : Nat}
  {f : Nat → Place} {b l n : Nat}

/-- Different members of a list count at most as much as the list. -/
theorem sum_sub {α : Type} [DecidableEq α] (g : α → Nat) : ∀ {l m : List α}, l.Nodup → (∀ x ∈ l, x ∈ m) →
    (l.map g).sum ≤ (m.map g).sum
  | [], _, _, _ => Nat.zero_le _
  | x :: l, m, h, hs => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp h
    have hx := hs x List.mem_cons_self
    rw [((List.perm_cons_erase hx).map g).sum_nat, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    refine Nat.add_le_add_left (sum_sub g h2 fun y hy => ?_) _
    exact (List.mem_erase_of_ne (a := y) (b := x) fun he => h1 (he ▸ hy)).mpr (hs y (List.mem_cons_of_mem _ hy))

theorem sum_tail : ∀ L : List (Nat × Nat), (L.tail.map Prod.snd).sum ≤ (L.map Prod.snd).sum
  | [] => Nat.le_refl _
  | c :: L => by rw [List.map_cons, List.sum_cons]; exact Nat.le_add_left _ _

/-- The words of a line. -/
theorem hand_sum (I : Img) (u : Mid) (d : Due) :
    ((hand I u d).map Prod.snd).sum ≤ I.own + (u.rooms.map Prod.snd).sum := by
  rw [hand, List.map_append, List.sum_append_nat]
  refine Nat.add_le_add ?_ ?_
  · have h : (I.mine.map Prod.snd).sum ≤ I.own := by
      rw [Img.mine]
      split
      · exact Nat.zero_le _
      · exact Nat.le_refl _
    cases d <;> first | exact h | exact Nat.zero_le _
  · cases d <;> first | exact Nat.le_refl _ | exact sum_tail _

namespace Traced

variable (K : Traced I T o d₀ img os hw tr fin f)

include K

/-- A live region is open, at a step of the trace. -/
theorem open_live (h : Allocates tr img c b n l) (hl : LiveAt tr img c i) : Open tr img c b i ∧ i ≤ tr.length := by
  refine ⟨K.seen.open_of hl h fun m n l _ h' => K.once h m n l h', ?_⟩
  obtain ⟨_, _, _, _, h1, h2, _⟩ := hl
  rcases shb_inside K.seen.no_warm h1 with h3 | ⟨k, s, h3, h4, h5⟩
  · exact Nat.le_of_lt h3
  · rcases Nat.lt_or_eq_of_le h3 with h3 | rfl
    · exact absurd ⟨k, s, h3, h4, h5⟩ h2
    · obtain ⟨_, _, _, h⟩ := h
      rw [S.STrace.op, h5] at h
      cases h

/-- The words of the live regions are within the memory limit. -/
theorem marksWithin (hM : ∀ i, i ≤ tr.length → ((f i).mid.rooms.map Prod.snd).sum ≤ M)
    (hl : ∀ d lim, img.decl.memLimit d = some lim → I.own + M ≤ lim) :
    ∀ i d lim, img.decl.memLimit d = some lim → ∀ cs : List Nat, cs.Nodup →
      (∀ c ∈ cs, ∃ base size label k, Allocates tr img c base size label ∧ tr.thread c = some k ∧
        DomainAt tr img k c d ∧ LiveAt tr img c i) →
      (cs.map fun c => match tr.op img c with
        | some (.alloc _ size ..) => (size + 7) / 8
        | _ => 0).sum ≤ lim := by
  intro i d lim hd cs hc h
  let g : Nat → Nat × Nat := fun c => match tr.op img c with
    | some (.alloc b n ..) => (b / 8, n / 8)
    | _ => (0, 0)
  have one : ∀ c ∈ cs, i ≤ tr.length ∧ ∃ e ∈ hand I (f i).mid (f i).due, Allocates tr img c (8 * e.1) (8 * e.2) 0 ∧
      LiveAt tr img c i ∧ g c = e ∧ (match tr.op img c with
        | some (.alloc _ size ..) => (size + 7) / 8
        | _ => 0) = e.2 := fun c hc => by
    obtain ⟨b, n, l, _, h1, _, _, h2⟩ := h c hc
    obtain ⟨h3, h4⟩ := K.open_live h1 h2
    obtain ⟨e, h5, rfl, rfl⟩ := (K.ledger i h4).only c b n l h1 h3
    obtain ⟨k, p, ly, h6⟩ := h1
    obtain ⟨s, e', hq⟩ := of_op h6
    obtain ⟨_, _, _, _, rfl, _⟩ := K.made h6 hq
    refine ⟨h4, e, h5, ⟨k, p, ly, h6⟩, h2, ?_, ?_⟩
    · simp only [g, h6, Nat.mul_div_cancel_left _ (Nat.succ_pos 7)]
    · rw [h6]
      exact Nat.mul_add_div (Nat.succ_pos 7) e.2 7
  cases hcs : cs with
  | nil => exact Nat.zero_le _
  | cons c₀ cs' =>
    rw [← hcs]
    have hi := (one c₀ (hcs ▸ List.mem_cons_self)).1
    rw [List.map_congr_left (g := fun c => (g c).2) fun c hc => by
      obtain ⟨_, e, _, _, _, h1, h2⟩ := one c hc
      rw [h1]
      exact h2, show (cs.map fun c => (g c).2) = (cs.map g).map Prod.snd from List.map_map.symm]
    have hn : (cs.map g).Nodup := List.pairwise_map.mpr (hc.imp_of_mem (by
      intro c c' hc hc' hn he
      obtain ⟨_, e, _, h1, h2, h3, _⟩ := one c hc
      obtain ⟨_, e', _, h4, h5, h6, _⟩ := one c' hc'
      rw [← h3, he, h6] at h1
      exact hn (K.disjoint.2.2.1 i c c' _ _ _ _ _ _ h2 h5 h1 h4 (Nat.lt_add_of_pos_right (K.sized h4).1)
        (Nat.lt_add_of_pos_right (K.sized h1).1))))
    have hs : ∀ x ∈ cs.map g, x ∈ hand I (f i).mid (f i).due := fun x hx => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, e, h1, _, _, h2, _⟩ := one c hc
      exact h2 ▸ h1
    exact Nat.le_trans (sum_sub Prod.snd hn hs)
      (Nat.le_trans (hand_sum I _ _) (Nat.le_trans (Nat.add_le_add_left (hM i hi) _) (hl d lim hd)))

end Traced

/-- The memory limit of a program leaves room for the pages of its private memory. -/
theorem limit_fits {p : Prog} (hp : p.Accepted) {R : Nat} {parties : Nat} {links questions starts : List Nat}
    (cls : Headed p.limit parties links questions starts p.text) (hR : (Ref.Decl.ofText p.text).memLimit R = some c) :
    wholePages (treeImg p.code).own + p.decls.memory ≤ c := by
  obtain ⟨_, rfl⟩ := Headed.memLimit cls hR
  rw [hp.limit_eq, Prog.frame, hp.code_starts, hp.code_latchEnd, List.length_nil, Nat.add_zero]
  show wholePages p.code.slots + _ ≤ p.decls.memory + wholePages (p.lowBody.2 + p.code.depth)
  rw [Nat.add_comm]
  exact Nat.add_le_add_left (wholePages_mono hp.lockless.slots_le.2) _

end Gabbro.Core.Lang.M0a.OnS
