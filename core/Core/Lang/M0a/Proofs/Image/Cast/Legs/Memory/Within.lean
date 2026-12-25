module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Memory.Stock
public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Memory.Lent
public import Core.Lang.M0a.Proofs.Image.Regions.Memory

/-
  The memory limit holds for a program of several contexts (`Cast.memoryWithin`): what the host has given away, with the
  pages the image is loaded with, and the live regions of all threads.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S (HeldMap CrashBetween Allocates LiveAt)
open Gabbro.Core.S.Ledger (How Sites Sight Few Book Annals howOf norm)

/-- The memory limit has room for the memory `M c` of each context of `cs` next to the pages the image is loaded with,
    and next to the regions `F` at fixed places. -/
structure Cast.Budget (Z : Cast) (img : S.SImage) (M : Nat → Nat) (cs : List Nat) (F : List (Nat × Nat)) : Prop where
  asked : Z.Asked M
  all : ∀ c, Z.mem c → c ∈ cs
  fixed : ∀ c r, Z.mem c → Z.Fixed c r → r ∈ F
  pages : ∀ d lim, img.decl.memLimit d = some lim → S.loadedWords img d + (cs.map M).sum ≤ lim
  words : ∀ d lim, img.decl.memLimit d = some lim → (F.map Prod.snd).sum + (cs.map M).sum ≤ lim

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {s : S.SState}
  {i n : Nat} {tr : S.STrace} {ls : List (Nat × Nat × Nat)} {needs : Nat → List Nat} {M : Nat → Nat}
  {cs : List Nat} {F : List (Nat × Nat)}

theorem pagesOf_flat {ρ : Nat → List (Nat × Nat)} (h : ∀ c, pagesOf (ρ c) ≤ M c) : ∀ cs : List Nat,
    pagesOf (cs.flatMap ρ) ≤ (cs.map M).sum
  | [] => Nat.zero_le _
  | c :: cs => by
    rw [List.flatMap_cons, pagesOf, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h c) (pagesOf_flat h cs)

/-- The rooms of all threads together fit into the memory of the contexts. -/
theorem Cast.Estate.rooms_within {γ : Nat → Tale} (E : Z.Estate γ s) (hM : ∀ c, Z.mem c → c ∈ cs)
    (h : ∀ k t, s.threads k = some t → Z.Stocked M (γ k)) : ∃ U : List (Nat × Nat),
      (∀ k t r, s.threads k = some t → r ∈ (γ k).rooms → r ∈ U) ∧ pagesOf U ≤ (cs.map M).sum := by
  have one : ∀ c, ∃ L, (∀ k t, s.threads k = some t → (γ k).ctx = c → L = (γ k).rooms) ∧ pagesOf L ≤ M c := fun c => by
    by_cases h1 : ∃ k t, s.threads k = some t ∧ (γ k).ctx = c
    · obtain ⟨k, t, h1, rfl⟩ := h1
      refine ⟨(γ k).rooms, fun j u h2 h3 => ?_, (h k t h1).sum⟩
      rw [E.one h2 h1 h3]
    · exact ⟨[], fun k t h2 h3 => absurd ⟨k, t, h2, h3⟩ h1, Nat.zero_le _⟩
  obtain ⟨ρ, h1⟩ := Classical.axiomOfChoice one
  refine ⟨cs.flatMap ρ, fun k t r h2 h3 => ?_, pagesOf_flat (fun c => (h1 c).2) cs⟩
  exact List.mem_flatMap.mpr ⟨_, hM _ (E.mem h2), by rw [(h1 _).1 k t h2 rfl]; exact h3⟩

section run

variable {γ : Nat → Nat → Tale} {K : Nat → Book} {V : Nat → S.SState} (O : Z.Ok img os hw Q) (R : Z.Orders needs)
  (P : Z.Plots ls) (N : Z.Racked) (hap : S.Ledger.Apart os) (B : Z.Budget img M cs F)
  (h : Annals (Z.trail img os Q) tr img os hw Q (Z.start 0) tr.length γ K V)

include O R P N hap h B

/-- **What each thread has from the host fits into the memory of its context, and the host gave nothing else away, all
    along a run.** -/
theorem Cast.stocks : ∀ n ≤ tr.length, (∀ k t, (V n).threads k = some t → Z.Stocked M (γ n k)) ∧
    Cast.Lent tr img n (γ n) (V n) := by
  intro n
  induction n with
  | zero =>
    refine fun _ => ⟨fun k t _ => ?_, fun _ _ _ h => absurd h.2.1 (Nat.not_lt_zero _),
      fun _ _ _ _ h => absurd h.2.1 (Nat.not_lt_zero _)⟩
    rw [h.tale]
    exact Cast.stocked_start 0
  | succ n ih =>
    intro hn
    obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[n]? = some q := ⟨_, List.getElem?_eq_getElem hn⟩
    have E := (Cast.fates O R P N hap h n (Nat.le_of_succ_le hn)).1
    obtain ⟨rfl, hp⟩ := h.passed n hn _ _ hq
    rcases hp.goes with ⟨rfl, h1, _⟩ | ⟨he, _, _, h1⟩
    · rw [h1]
      exact ⟨fun k t _ => Cast.stocked_start 0, lent_crash hq⟩
    rcases Cast.turn h1 hp.step he with ⟨h2, h3, h4⟩ | ⟨i, o, μ, ν, t, t', T, _⟩
    · obtain ⟨_, _, a2⟩ := idle_step hp.step he h2 h3
      rw [h4]
      have calls : ∀ k m args r ps, e ≠ .call k m args r ps := fun k m args r ps h5 => by
        subst h5
        cases h2
      have old : ∀ {j a l}, HeldMap tr img j (n + 1) a l → HeldMap tr img j n a l := fun {j a l} h5 => by
        rcases held_before h5 with rfl | h6
        · obtain ⟨⟨_, _, _, _, _, _, h7, _⟩, _⟩ := h5
          cases hq.symm.trans h7
          exact absurd rfl (calls _ _ _ _ _)
        · exact h6
      refine ⟨fun k t h5 => ?_, fun j a l h5 => ?_, fun j j' a l h5 h6 => ih2.once _ _ _ _ (old h5) (old h6)⟩
      · obtain ⟨u, h6, _⟩ := idle_back a2 h5
        exact ih1 k u h6
      · obtain ⟨k, u, r, h6, h7, h8⟩ := ih2.kept _ _ _ (old h5)
        obtain ⟨u', h9, h10⟩ := (a2 k).2 u h6
        exact ⟨k, u', r, h9, (congrArg S.Thread.done h10).trans h7, h8⟩
    · refine ⟨fun k u h2 => ?_, ih2.turn O hap E T hq⟩
      rcases T.who h2 with ⟨rfl, _⟩ | ⟨_, h3, h4⟩ | ⟨_, _, c, _, _, h4⟩
      · obtain ⟨hm, _, x, ht, _⟩ := Cast.pointed O R h n (Nat.le_of_succ_le hn) k t T.stepped.before
        exact (ih1 k t T.stepped.before).turn B.asked N O.latched hm ht T
      · rw [h4]
        exact ih1 k u h3
      · rw [h4]
        exact Cast.stocked_start c

/-- A region live at a step is one its thread has. -/
theorem Cast.live_owned {c b a l : Nat} (hl : LiveAt tr img c i) (hx : Allocates tr img c b a l) :
    ∃ k t r, b = 8 * r.1 ∧ a = 8 * r.2 ∧ (V (min i tr.length)).threads k = some t ∧ t.done = false ∧
      Z.Owns (γ (min i tr.length) k) r := by
  obtain ⟨_, _, _, a1, a2, a3, a4⟩ := hl
  obtain ⟨rfl, _, _⟩ := hx.same a1
  have a5 := S.shb_lt a2
  have hc : c < tr.length := by
    obtain ⟨_, _, _, h1⟩ := hx
    exact S.Ledger.op_lt h1
  obtain ⟨k, r, h1, h2, _, h3⟩ := (Cast.fates O R P N hap h _ (Nat.min_le_right i _)).2 c (Nat.lt_min.mpr ⟨a5, hc⟩)
    _ _ _ hx fun h1 => a3 (crash_wider h1 (Nat.le_refl _) (Nat.min_le_left _ _))
  subst h1
  have dead : ∀ {f}, S.FreesFrom tr img c f (8 * r.1) → f < min i tr.length → False := fun {f} b1 b2 => by
    have b3 : f < i := Nat.lt_of_lt_of_le b2 (Nat.min_le_left _ _)
    rcases a4 f b1.1 (b1.2.1.elim (fun h => .inl ⟨_, h⟩) fun h => .inr (.inr h)) b1.2.2 with rfl | b4
    · exact Nat.lt_irrefl _ b3
    · exact Nat.lt_asymm b3 (S.shb_lt b4)
  cases h3 with
  | live b1 b2 b3 => exact ⟨k, _, r, rfl, h2, b1, b2, b3.owns⟩
  | fixed b1 b2 => exact (dead b1 b2).elim
  | room b1 b2 => exact (dead b1 b2).elim

/-- **Memory stays within the declared limit.** -/
theorem Cast.memoryWithin (hD : S.Disjoint tr img) : S.MemoryWithin tr img := by
  have at_ := fun i => Cast.stocks O R P N hap B h (min i tr.length) (Nat.min_le_right i tr.length)
  have estate := fun i => (Cast.fates O R P N hap h (min i tr.length) (Nat.min_le_right i tr.length)).1
  refine ⟨fun i d lim hd ms hn hm => ?_, fun i d lim hd ds hn hm => ?_⟩
  · obtain ⟨h1, h2⟩ := at_ i
    obtain ⟨U, h3, h4⟩ := (estate i).rooms_within B.all h1
    have held : ∀ m ∈ ms, HeldMap tr img m.1 (min i tr.length) m.2.1 m.2.2 := fun m h => by
      obtain ⟨⟨h1, h2, h3, h4⟩, _⟩ := hm m h
      have h5 : m.1 < tr.length := by
        obtain ⟨_, _, _, _, _, _, h5, _⟩ := h1
        exact (List.getElem?_eq_some_iff.mp h5).1
      exact ⟨h1, Nat.lt_min.mpr ⟨h2, h5⟩, fun ⟨k, s, h6, h7, h8⟩ => h3 ⟨k, s, h6, (Nat.lt_min.mp h7).1, h8⟩,
        fun u s k n args r ps h6 h7 => h4 u s k n args r ps h6 (Nat.lt_min.mp h7).1⟩
    let g : Nat × Nat × Nat → Nat × Nat := fun m => (m.2.1 / 8, m.2.2 / 8)
    have one : ∀ m ∈ ms, g m ∈ U ∧ m.2.1 = 8 * (g m).1 ∧ m.2.2 = 8 * (g m).2 := fun m h => by
      obtain ⟨k, t, r, h5, _, h6, h7, h8⟩ := h2.kept _ _ _ (held m h)
      have h9 : g m = r := Prod.ext ((congrArg (· / 8) h7).trans (Nat.mul_div_cancel_left _ (Nat.succ_pos 7)))
        ((congrArg (· / 8) h8).trans (Nat.mul_div_cancel_left _ (Nat.succ_pos 7)))
      rw [h9]
      exact ⟨h3 k t r h5 h6, h7, h8⟩
    have hsum : (ms.map fun m => img.io.mappedWords m.2.2) = (ms.map g).map fun c => wholePages c.2 := by
      rw [List.map_map]
      refine List.map_congr_left fun m h => ?_
      rw [O.host.io, (one m h).2.2]
      rfl
    have hinj : (ms.map g).Nodup := List.pairwise_map.mpr (hn.imp_of_mem (by
      intro m m' h h' hne he
      have h5 : m.2.1 = m'.2.1 := by rw [(one m h).2.1, (one m' h').2.1, he]
      have h6 : m.2.2 = m'.2.2 := by rw [(one m h).2.2, (one m' h').2.2, he]
      refine hne (Prod.ext (h2.once _ _ m.2.1 m.2.2 (held m h) ?_) (Prod.ext h5 h6))
      rw [h5, h6]
      exact held m' h'))
    rw [hsum]
    have h5 := Nat.le_trans (sum_sub (fun c : Nat × Nat => wholePages c.2) hinj fun x hx => by
      obtain ⟨m, h, rfl⟩ := List.mem_map.mp hx
      exact (one m h).1) h4
    exact Nat.le_trans (Nat.add_le_add_left h5 _) (B.pages d lim hd)
  · obtain ⟨h1, _⟩ := at_ i
    obtain ⟨U, h3, h4⟩ := (estate i).rooms_within B.all h1
    let g : Nat → Nat × Nat := fun c => match tr.op img c with
      | some (.alloc b n ..) => (b / 8, n / 8)
      | _ => (0, 0)
    have one : ∀ c ∈ ds, ∃ r ∈ F ++ U, (∃ l, Allocates tr img c (8 * r.1) (8 * r.2) l) ∧ 0 < r.2 ∧
        LiveAt tr img c i ∧ g c = r ∧
        (match tr.op img c with
          | some (.alloc _ size ..) => (size + 7) / 8
          | _ => 0) = r.2 := fun c hc => by
      obtain ⟨b, a, l, _, h5, _, _, h6⟩ := hm c hc
      obtain ⟨k, t, r, rfl, rfl, h7, h8, h9⟩ := Cast.live_owned O R P N hap B h h6 h5
      have h10 := h5
      obtain ⟨k', p', ly, h11⟩ := h5
      refine ⟨r, List.mem_append.mpr (h9.elim (fun h9 => .inl (B.fixed _ _ ((estate i).mem h7) h9))
        fun h9 => .inr (h3 k t r h7 h9)), ⟨l, h10⟩, (estate i).pos h7 h8 h9, h6, ?_, ?_⟩
      · simp only [g, h11, Nat.mul_div_cancel_left _ (Nat.succ_pos 7)]
      · rw [h11]
        exact Nat.mul_add_div (Nat.succ_pos 7) r.2 7
    rw [List.map_congr_left (g := fun c => (g c).2) fun c hc => by
      obtain ⟨r, _, _, _, _, h5, h6⟩ := one c hc
      rw [h5]
      exact h6, show (ds.map fun c => (g c).2) = (ds.map g).map Prod.snd from List.map_map.symm]
    have hinj : (ds.map g).Nodup := List.pairwise_map.mpr (hn.imp_of_mem (by
      intro c c' hc hc' hne he
      obtain ⟨r, _, ⟨_, h5⟩, h6, h7, h8, _⟩ := one c hc
      obtain ⟨r', _, ⟨_, h9⟩, h10, h11, h12, _⟩ := one c' hc'
      rw [h8, h12] at he
      subst he
      exact hne (hD.2.2.1 i c c' _ _ _ _ _ _ h7 h11 h5 h9
        (Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos 7) h6))
        (Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos 7) h6)))))
    have h5 := sum_sub Prod.snd hinj fun x hx => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      obtain ⟨r, h5, _, _, _, h6, _⟩ := one c hc
      exact h6.symm ▸ h5
    rw [List.map_append, List.sum_append] at h5
    refine Nat.le_trans h5 (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans ?_ h4) _) (B.words d lim hd))
    exact sum_wholePages Prod.snd U

end run

end Gabbro.Core.Lang.M0a.OnS
