module

public import Core.Lang.M0a.Proofs.Image.Regions.Memory
public import Core.Lang.M0a.Proofs.Decls.Pages

/-
  What the host has given away at every step of a run: the rooms of the line, from the call that maps one to the call
  that asks the host to take it back, and nothing else. So their pages stay within the memory limit.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal Gabbro.Core.S

variable {I : Img} {T : Mid → Due → Pt → Prop} {o u u' v : Mid} {d d' d₀ : Due} {t t' : S.Thread} {s s' : S.SState}
  {img : S.SImage} {os : S.Os} {hw : S.SHw} {e : S.SEv} {tr : S.STrace} {fin : S.SState} {i j M : Nat}
  {f : Nat → Place}

/-- The room whose mark is ended and that the next call gives back. -/
def Due.back : Due → List (Nat × Nat)
  | .gone b n => [(b, n)]
  | _ => []

/-- The rooms the host still has given away. -/
def lent (u : Mid) (d : Due) : List (Nat × Nat) := d.back ++ u.rooms

/-- What the host has given away before step `i`, at the line `u`. -/
structure Lent (M : Nat) (tr : STrace) (img : SImage) (i : Nat) (u : Mid) (d : Due) : Prop where
  kept : ∀ j a l, HeldMap tr img j i a l → ∃ c ∈ lent u d, a = 8 * c.1 ∧ l = 8 * c.2
  once : ∀ j j' a l, HeldMap tr img j i a l → HeldMap tr img j' i a l → j = j'
  sum : ((lent u d).map fun c => wholePages c.2).sum ≤ M

/-- A mapping of now was one before, or the call of this step made it. -/
theorem held_before {a l : Nat} (h : HeldMap tr img j (i + 1) a l) : j = i ∨ HeldMap tr img j i a l := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h2) with h5 | h5
  · exact .inr ⟨h1, h5, fun ⟨k, s, h6, h7, h8⟩ => h3 ⟨k, s, h6, Nat.lt_succ_of_lt h7, h8⟩,
      fun u s k n args r ps h6 h7 => h4 u s k n args r ps h6 (Nat.lt_succ_of_lt h7)⟩
  · exact .inl h5

/-- A step that maps nothing. -/
theorem Lent.keep (L : Lent M tr img i u d)
    (h1 : ∀ s k n args r ps, tr[i]? = some (s, .call k n args r ps) → img.io.maps n args r = none)
    (h2 : ∀ c ∈ lent u d, (∃ j, j < i ∧ HeldMap tr img j (i + 1) (8 * c.1) (8 * c.2)) → c ∈ lent u' d')
    (h3 : ((lent u' d').map fun c => wholePages c.2).sum ≤ M) : Lent M tr img (i + 1) u' d' := by
  have old : ∀ {j a l}, HeldMap tr img j (i + 1) a l → HeldMap tr img j i a l := fun {j a l} h => by
    refine (held_before h).resolve_left fun hj => ?_
    obtain ⟨⟨s, k, n, args, r, ps, h4, h5⟩, _⟩ := h
    rw [hj] at h4
    rw [h1 _ _ _ _ _ _ h4] at h5
    cases h5
  refine ⟨fun j a l h => ?_, fun j j' a l h h' => L.once j j' a l (old h) (old h'), h3⟩
  obtain ⟨c, hc, rfl, rfl⟩ := L.kept j a l (old h)
  exact ⟨c, h2 c hc ⟨j, (old h).2.1, h⟩, rfl, rfl⟩

/-- A step that is no call. -/
theorem Lent.quiet (L : Lent M tr img i u d) (hq : tr[i]? = some (s, e)) (he : ∀ k n args r ps, e ≠ .call k n args r ps)
    (h : ∀ c ∈ lent u d, c ∈ lent u' d') (h3 : ((lent u' d').map fun c => wholePages c.2).sum ≤ M) :
    Lent M tr img (i + 1) u' d' :=
  L.keep (fun s k n args r ps h1 => absurd (congrArg Prod.snd (Option.some.inj (hq.symm.trans h1))) (he k n args r ps))
    (fun c hc _ => h c hc) h3

/-- A crash takes every mapping. -/
theorem Lent.crash (hq : tr[i]? = some (s, .crash)) (h3 : ((lent u' d').map fun c => wholePages c.2).sum ≤ M) :
    Lent M tr img (i + 1) u' d' := by
  have none_ : ∀ {j a l}, ¬ HeldMap tr img j (i + 1) a l := fun {j a l} h => by
    obtain ⟨⟨s', k, n, args, r, ps, h4, _⟩, h5, h6, _⟩ := h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h5) with h7 | rfl
    · exact h6 ⟨i, s, h7, Nat.lt_succ_self i, hq⟩
    · cases hq.symm.trans h4
  exact ⟨fun _ _ _ h => (none_ h).elim, fun _ _ _ _ h => (none_ h).elim, h3⟩

theorem lent_eq (h : d.back = d'.back) (hr : u'.rooms = u.rooms) : lent u' d' = lent u d := by rw [lent, lent, h, hr]

/-- A step keeps what is said of the host. -/
theorem Lent.step (L : Lent M tr img i u d) (H : Host I img os hw) (hL : Ledger I tr img i u d (ptOf t s))
    (hq : tr[i]? = some (s, e)) (hd : Does I os o d₀ s t e s' t' u d u' d') (h0 : d₀.back = [])
    (hr : (u'.rooms.map fun c => wholePages c.2).sum ≤ M) : Lent M tr img (i + 1) u' d' := by
  have same : d.back = d'.back → u'.rooms = u.rooms → (∀ c ∈ lent u d, c ∈ lent u' d') ∧
      ((lent u' d').map fun c => wholePages c.2).sum ≤ M := fun h1 h2 => by
    rw [lent_eq h1 h2]
    exact ⟨fun _ h => h, L.sum⟩
  cases hd with
  | still hs => exact L.quiet hq (still_no hs).2 (fun _ h => h) L.sum
  | crash he =>
    subst he
    refine Lent.crash hq ?_
    rw [lent, h0]
    exact hr
  | go he _ _ _ _ hv =>
    obtain ⟨h1, h2⟩ := same rfl (quiets_rooms hv)
    exact L.quiet hq (by rw [he]; exact nofun) h1 h2
  | @mark v _ _ _ _ _ _ he _ _ _ hv hm =>
    have hv := quiets_rooms hv
    have hn : ∀ k n args r ps, e ≠ .call k n args r ps := by rw [he]; exact nofun
    cases hm with
    | held hs =>
      obtain ⟨h1, h2⟩ := same rfl (hs.rooms_eq.trans hv)
      exact L.quiet hq hn h1 h2
    | @drop _ w r b n _ hs _ hin _ =>
      have hp : (lent u .no).Perm (lent u' (.gone b n)) := by
        show u.rooms.Perm ((b, n) :: u'.rooms)
        rw [hs.rooms_eq, ← hv]
        exact List.perm_cons_erase hin
      exact L.quiet hq hn (fun c hc => hp.mem_iff.mp hc) (((hp.map _).sum_nat).symm ▸ L.sum)
    | given | enter | leave =>
      obtain ⟨h1, h2⟩ := same rfl hv
      exact L.quiet hq hn h1 h2
  | @call v _ _ _ r he _ _ _ _ hv hcs =>
    subst he
    have hv := quiets_rooms hv
    have none_ : os.maps (t.reg .rax) t.args r = none → ∀ s' k n args r' ps,
        tr[i]? = some (s', .call k n args r' ps) → img.io.maps n args r' = none := fun hm s' k n args r' ps h1 => by
      cases hq.symm.trans h1
      rw [H.img_maps]
      exact hm
    have go : os.maps (t.reg .rax) t.args r = none → d.back = d'.back → u'.rooms = v.rooms →
        Lent M tr img (i + 1) u' d' := fun hm h1 h2 => by
      obtain ⟨h1, h2⟩ := same h1 (h2.trans hv)
      exact L.keep (none_ hm) (fun c hc _ => h1 c hc) h2
    cases hcs with
    | @map _ b n h1 h2 h3 h4 h5 _ h7 =>
      subst h3
      have hargs : t.args.getD 0 0 = 8 * n := h2
      have hm : img.io.maps (t.reg .rax) t.args (8 * b) = some (8 * b, 8 * n) := by
        rw [H.img_maps, h1, (H.maps_two t.args (8 * b)).1 (by rw [hargs]; exact fits_maps.mpr h5), hargs]
      have now : ∀ {a l}, HeldMap tr img i (i + 1) a l → a = 8 * b ∧ l = 8 * n := fun
          ⟨⟨_, _, _, _, _, _, h8, h9⟩, _⟩ => by
        cases hq.symm.trans h8
        cases hm.symm.trans h9
        exact ⟨rfl, rfl⟩
      have hu : lent u' (.room b n) = (b, n) :: u.rooms := h7.rooms_eq.trans (by rw [hv])
      have fresh : ∀ {j}, ¬ HeldMap tr img j i (8 * b) (8 * n) := fun h => by
        obtain ⟨c, hc, h8, _⟩ := L.kept _ _ _ h
        have hc : c ∈ u.rooms := hc
        exact off_ne (h7.room_off c (hv ▸ hc)) h4 (hL.large c (List.mem_append_right _ hc))
          (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) h8)
      refine ⟨fun j a l h => ?_, fun j j' a l h h' => ?_, ?_⟩
      · rw [hu]
        rcases held_before h with rfl | h8
        · exact ⟨(b, n), List.mem_cons_self, now h⟩
        · obtain ⟨c, hc, h9⟩ := L.kept j a l h8
          exact ⟨c, List.mem_cons_of_mem _ hc, h9⟩
      · rcases held_before h with rfl | h8 <;> rcases held_before h' with rfl | h9
        · rfl
        · obtain ⟨rfl, rfl⟩ := now h
          exact (fresh h9).elim
        · obtain ⟨rfl, rfl⟩ := now h'
          exact (fresh h8).elim
        · exact L.once j j' a l h8 h9
      · exact hr
    | @noMap _ n h1 h2 h3 hs =>
      refine go ?_ rfl hs.rooms_eq
      have hargs : t.args.getD 0 0 = 8 * n := h2
      rw [h1]
      exact (H.maps_two t.args r).2 (by rw [hargs]; exact h3)
    | @unmap b n h1 h2 h3 =>
      refine L.keep (none_ (by rw [h1]; exact H.maps_other (by omega) (by omega) _ _)) (fun c hc ⟨j, hj, h⟩ => ?_) hr
      rcases List.mem_cons.mp (show c ∈ (b, n) :: u.rooms from hc) with rfl | hc
      · refine absurd ?_ (h.2.2.2 i s _ _ _ _ _ hj (Nat.lt_succ_self i) hq)
        rw [H.img_unmaps, h1, H.unmaps_ten]
        exact congrArg some (Prod.ext h2 h3)
      · exact (show c ∈ u'.rooms from hv.symm ▸ hc)
    | send h1 _ _ hs => exact go (by rw [h1]; exact H.maps_other (by omega) (by omega) _ _) rfl hs.rooms_eq
    | look h1 _ _ hs | wait h1 _ hs =>
      exact go (by rw [h1]; exact H.maps_other (by omega) (by omega) _ _) rfl hs.rooms_eq
    | exit h1 h2 _ hs =>
      refine go (by rw [h1]; exact H.maps_other (by omega) (by omega) _ _) ?_ hs.rooms_eq
      rcases h2 with rfl | ⟨rfl, _⟩ <;> rfl
  | miss he _ _ _ _ _ _ hv hs | intr _ he _ _ _ _ _ hv hs =>
    obtain ⟨h1, h2⟩ := same rfl (hs.rooms_eq.trans (quiets_rooms hv))
    exact L.quiet hq (by rw [he]; exact nofun) h1 h2

namespace Traced

variable (K : Traced I T o d₀ img os hw tr fin f)

include K

/-- What the host has given away at every place of a run. -/
theorem lends (h0 : d₀.back = []) (hM : ∀ i, i ≤ tr.length → ((f i).mid.rooms.map fun c => wholePages c.2).sum ≤ M) :
    ∀ i, i ≤ tr.length → Lent M tr img i (f i).mid (f i).due
  | 0, h => by
    refine ⟨fun _ _ _ h => absurd h.2.1 (Nat.not_lt_zero _), fun _ _ _ _ h => absurd h.2.1 (Nat.not_lt_zero _), ?_⟩
    rw [lent, K.walk.due, h0]
    exact hM 0 h
  | i + 1, hi => by
    have hq : tr[i]? = some (tr[i].1, tr[i].2) := List.getElem?_eq_getElem hi
    obtain ⟨_, h1, h2⟩ := K.at_ hq
    exact (lends h0 hM i (Nat.le_of_succ_le hi)).step K.host h1 hq h2 h0 (hM (i + 1) hi)

/-- The pages the host has given away are within the memory limit. -/
theorem hostWithin (h0 : d₀.back = []) (hM : ∀ i, i ≤ tr.length → ((f i).mid.rooms.map fun c => wholePages c.2).sum ≤ M)
    (hl : ∀ d lim, img.decl.memLimit d = some lim → loadedWords img d + M ≤ lim) :
    ∀ i d lim, img.decl.memLimit d = some lim → ∀ ms : List (Nat × Nat × Nat), ms.Nodup →
      (∀ m ∈ ms, HeldMap tr img m.1 i m.2.1 m.2.2 ∧ ∃ k, tr.thread m.1 = some k ∧ DomainAt tr img k m.1 d) →
      loadedWords img d + (ms.map fun m => img.io.mappedWords m.2.2).sum ≤ lim := by
  intro i d lim hd ms hn hm
  have L := K.lends h0 hM (min i tr.length) (Nat.min_le_right _ _)
  have held : ∀ m ∈ ms, HeldMap tr img m.1 (min i tr.length) m.2.1 m.2.2 := fun m h => by
    obtain ⟨⟨h1, h2, h3, h4⟩, _⟩ := hm m h
    have h5 : m.1 < tr.length := by
      obtain ⟨_, _, _, _, _, _, h5, _⟩ := h1
      exact (List.getElem?_eq_some_iff.mp h5).1
    exact ⟨h1, Nat.lt_min.mpr ⟨h2, h5⟩, fun ⟨k, s, h6, h7, h8⟩ => h3 ⟨k, s, h6, (Nat.lt_min.mp h7).1, h8⟩,
      fun u s k n args r ps h6 h7 => h4 u s k n args r ps h6 (Nat.lt_min.mp h7).1⟩
  let g : Nat × Nat × Nat → Nat × Nat := fun m => (m.2.1 / 8, m.2.2 / 8)
  have one : ∀ m ∈ ms, g m ∈ lent (f (min i tr.length)).mid (f (min i tr.length)).due ∧ m.2.1 = 8 * (g m).1 ∧
      m.2.2 = 8 * (g m).2 := fun m h => by
    obtain ⟨c, hc, h1, h2⟩ := L.kept _ _ _ (held m h)
    have h3 : g m = c := by
      refine Prod.ext ?_ ?_
      · exact (congrArg (· / 8) h1).trans (Nat.mul_div_cancel_left _ (Nat.succ_pos 7))
      · exact (congrArg (· / 8) h2).trans (Nat.mul_div_cancel_left _ (Nat.succ_pos 7))
    rw [h3]
    exact ⟨hc, h1, h2⟩
  have hsum : (ms.map fun m => img.io.mappedWords m.2.2) = (ms.map g).map fun c => wholePages c.2 := by
    rw [List.map_map]
    refine List.map_congr_left fun m h => ?_
    rw [K.host.io, (one m h).2.2]
    rfl
  have hinj : (ms.map g).Nodup := List.pairwise_map.mpr (hn.imp_of_mem (by
    intro m m' h h' hne he
    have h1 : m.2.1 = m'.2.1 := by rw [(one m h).2.1, (one m' h').2.1, he]
    have h2 : m.2.2 = m'.2.2 := by rw [(one m h).2.2, (one m' h').2.2, he]
    refine hne (Prod.ext (L.once _ _ m.2.1 m.2.2 (held m h) ?_) (Prod.ext h1 h2))
    rw [h1, h2]
    exact held m' h'))
  rw [hsum]
  have hin : ∀ x ∈ ms.map g, x ∈ lent (f (min i tr.length)).mid (f (min i tr.length)).due := fun x hx => by
    obtain ⟨m, h, rfl⟩ := List.mem_map.mp hx
    exact (one m h).1
  have h1 := Nat.le_trans (sum_sub (fun c : Nat × Nat => wholePages c.2) hinj hin) L.sum
  exact Nat.le_trans (Nat.add_le_add_left h1 _) (hl d lim hd)

end Traced

end Gabbro.Core.Lang.M0a.OnS
