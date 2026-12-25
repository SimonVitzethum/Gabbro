module

public import Core.Lang.M0a.Proofs.Image.Regions.Ledger

/-
  Every step of a walk keeps the regions of the ledger, so they are right at every place of a run.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal Gabbro.Core.S

variable {I : Img} {T : Mid → Due → Pt → Prop} {o u u' v : Mid} {d d' d₀ : Due} {t t' : S.Thread} {s s' : S.SState}
  {img : S.SImage} {os : S.Os} {hw : S.SHw} {e : S.SEv} {tr : S.STrace} {fin : S.SState} {i : Nat} {p q : Pt}
  {f : Nat → Place}

theorem Hosted.img_maps (H : Hosted img os hw) (n : Nat) (args : List Nat) (r : Nat) :
    img.io.maps n args r = os.maps n args r := by
  obtain ⟨c, hc, hio, _⟩ := H.keeps
  rw [hc.mapsAgree, hio, H.io]

theorem Hosted.img_unmaps (H : Hosted img os hw) (n : Nat) (args : List Nat) :
    img.io.unmaps n args = os.unmaps n args := by
  obtain ⟨c, hc, hio, _⟩ := H.keeps
  rw [hc.unmapsAgree, hio, H.io]

theorem after_mapped (p : Pt) (fr : S.Flags) (i : S.SInstr) : (p.after fr i).mapped = p.mapped := by
  cases i with
  | jcc cc k =>
    show (if cc.holds p.flags then { p with rip := k } else p.next).mapped = _
    split <;> rfl
  | _ => rfl

/-- Only a store changes what the thread reads. -/
theorem after_view (p : Pt) (fr : S.Flags) {i : S.SInstr} (h : ∀ m g, i ≠ .store m g) : (p.after fr i).view = p.view := by
  cases i with
  | store m g => exact absurd rfl (h m g)
  | jcc cc k =>
    show (if cc.holds p.flags then { p with rip := k } else p.next).view = _
    split <;> rfl
  | _ => rfl

/-- The step at `i` is no call. -/
theorem no_unmap (hq : tr[i]? = some (s, e)) (h : ∀ k n args r ps, e ≠ .call k n args r ps) (x : Nat × Nat) :
    ¬ Unmaps tr img i x := fun ⟨_, _, _, _, _, h1, _⟩ => by
  cases hq.symm.trans h1
  exact h _ _ _ _ _ rfl

theorem not_crash (hq : tr[i]? = some (s, e)) (h : e ≠ .crash) : ∀ s, tr[i]? ≠ some (s, .crash) := fun _ h1 => by
  cases hq.symm.trans h1
  exact h rfl

theorem no_make (h : tr.op img i = none) : (∀ b n l, ¬ Allocates tr img i b n l) ∧ ∀ b, ¬ EndsRegion tr img i b :=
  ⟨fun _ _ _ ⟨_, _, _, h1⟩ => (by rw [h] at h1; cases h1),
    fun _ h1 => (by rcases h1 with ⟨_, h1⟩ | h1 | h1 <;> rw [h] at h1 <;> cases h1)⟩

theorem used_eq (h : u'.rooms = u.rooms) (d : Due) : hand I u' d = hand I u d := by
  show I.used d ++ u'.used d = I.used d ++ u.used d
  congr 1
  cases d <;> first | exact h | exact congrArg List.tail h

theorem Mid.Step.room_off {b n : Nat} (h : u.Step (some (.room b n)) v) : ∀ c ∈ u.rooms, Off (b, n) c := by
  cases h
  assumption

theorem still_no {e : S.SEv} (h : Still e) : e ≠ .crash ∧ ∀ k n args r ps, e ≠ .call k n args r ps := by
  constructor
  · rintro rfl; exact h
  · rintro k n args r ps rfl; exact h

section step

variable (H : Host I img os hw) (h : Alive I T u d t s)

include H h

/-- The mark of an operation keeps the ledger. -/
theorem Ledger.marks (L : Ledger I tr img i u d (ptOf t s)) (hl : img.loaded = os.loaded)
    (hload : I.own ≠ 0 → ∃ n, 8 * I.own ≤ n ∧ (8 * ownWord, n) ∈ os.loaded ∧
      ∀ j, j < i → Unmaps tr img j (8 * ownWord, n) → CrashBetween tr j i) (hq : tr[i]? = some (s, .exec 0 t.rip))
    {g : S.GReg} {n : Nat} {m : S.SOp} (hc : I.code t.rip = some (.movRI g n, some m)) (hv : v.rooms = u.rooms)
    (hm : Marks I t s.mapped m v d u' d') (he : ptOf t' s' = ((ptOf t s).set g n).next) :
    Ledger I tr img (i + 1) u' d' (ptOf t' s') := by
  have hop := shown_exec H h hq hc
  have hcr : ∀ s, tr[i]? ≠ some (s, .crash) := not_crash hq nofun
  have noEnd : ∀ {b n l k p y}, tr.op img i = some (.alloc b n l k p y) → ∀ b, ¬ EndsRegion tr img i b :=
    fun ho b h1 => by rcases h1 with ⟨_, h1⟩ | h1 | h1 <;> cases ho.symm.trans h1
  cases hm with
  | held hs =>
    have ho : tr.op img i = some (.clause (t.reg _ != 0)) := hop
    exact L.keep hcr (fun _ _ _ ⟨_, _, _, h1⟩ => by cases ho.symm.trans h1)
      (fun _ h1 => by rcases h1 with ⟨_, h1⟩ | h1 | h1 <;> cases ho.symm.trans h1) (hs.rooms_eq.trans hv)
      (used_eq (hs.rooms_eq.trans hv) _) nofun nofun nofun
  | @drop _ _ r b n hr hs hin hroom hoff =>
    have ho : tr.op img i = some (.finishRegion (8 * b) true) := by rw [← hr]; exact hop
    have hrooms : u'.rooms = u.rooms.erase (b, n) := by rw [hs.rooms_eq, ← hv]
    rw [hv] at hroom
    have hbn : (b, n) ∈ I.mine ++ u.rooms := List.mem_append_right _ hroom
    have hn := L.large _ hbn
    have hmine : ∀ c ∈ I.mine, Off c (b, n) := fun c hc => (List.pairwise_append.mp L.apart).2.2 c hc _ hroom
    refine L.done (b := b) (n := n) hcr (fun _ _ _ ⟨_, _, _, h1⟩ => by cases ho.symm.trans h1) (fun b' => ⟨fun h1 => ?_, ?_⟩)
      (fun c hc => List.mem_of_mem_erase (hrooms ▸ hc)) (hrooms ▸ List.erase_sublist) nofun nofun
      (List.mem_append_right _ hroom) (fun c hc => ?_) (fun c hc hne => ?_) fun b' n' h1 => ?_
    · rcases h1 with ⟨_, h1⟩ | h1 | h1 <;> cases ho.symm.trans h1
      rfl
    · rintro rfl
      exact .inl ⟨_, ho⟩
    · rcases List.mem_append.mp hc with hc | hc
      · exact ⟨List.mem_append_left _ hc, off_ne (hmine c hc) (L.large _ (List.mem_append_left _ hc)) hn⟩
      · have hc : c ∈ u'.rooms := hc
        have h1 := List.mem_of_mem_erase (hrooms ▸ hc)
        exact ⟨List.mem_append_right _ h1,
          (off_ne (hoff c hc) hn (L.large _ (List.mem_append_right _ h1))).symm⟩
    · rcases List.mem_append.mp hc with hc | hc
      · exact List.mem_append_left _ hc
      · refine List.mem_append_right _ (show c ∈ u'.rooms from ?_)
        rw [hrooms]
        exact (List.mem_erase_of_ne hne).mpr hc
    · cases h1
      refine ⟨hn, ?_, fun c hc => ?_⟩
      · rw [he]
        exact hin
      · exact (List.mem_append.mp hc).elim (fun h => (hmine c h).symm) (hoff c)
  | @given _ r l b n hr hn =>
    have ho : tr.op img i = some (.alloc (8 * b) (8 * n) 0 0 0 (S.layoutBytes (8 * n))) := by
      rw [← hr, ← hn]; exact hop
    obtain ⟨⟨K, hK⟩, _, m, s₁, c, args, r', ps, g1, g2, g3, g4, g5⟩ := L.room b n rfl
    refine L.mark hcr ⟨_, _, _, ho⟩ (noEnd ho) hv (fun c => ?_) (.inr ⟨_, _, _, m, 0, s₁, c, args, r', ps, _, _,
      ⟨_, _, _, ho⟩, g1, g2, ?_, g4, Nat.le_refl _, Nat.le_refl _, g5⟩)
    · show c ∈ I.mine ++ u'.rooms ↔ _ ∨ c ∈ I.mine ++ u.rooms.tail
      rw [hv, hK, List.tail_cons, List.mem_append, List.mem_append, List.mem_cons]
      exact or_left_comm
    · refine same_thread (k := 0) g3 ?_ ?_
      · rw [S.STrace.thread, g1]; rfl
      · rw [S.STrace.thread, hq]; rfl
  | @enter _ r l hr hn h1 =>
    have ho : tr.op img i = some (.alloc (8 * ownWord) (8 * I.own) 0 S.privateKind 0 (S.layoutBytes (8 * I.own))) := by
      rw [← hr, ← hn]; exact hop
    obtain ⟨N, g1, g2, g3⟩ := hload h1
    refine L.mark (b := ownWord) (n := I.own) hcr ⟨_, _, _, ho⟩ (noEnd ho) hv (fun c => ?_)
      (.inl ⟨_, _, _, _, ⟨_, _, _, ho⟩, hl ▸ g2, Nat.le_refl _, Nat.add_le_add_left g1 _, g3⟩)
    show c ∈ I.mine ++ u'.rooms ↔ _ ∨ c ∈ [] ++ u.rooms
    rw [hv, Img.mine, if_neg h1]
    exact List.mem_cons
  | @leave _ r hr h1 =>
    have ho : tr.op img i = some (.finishPrivate (8 * ownWord)) := by rw [← hr]; exact hop
    have hmem := Img.mine_mem h1
    refine L.done (b := ownWord) (n := I.own) hcr (fun _ _ _ ⟨_, _, _, h1⟩ => by cases ho.symm.trans h1)
      (fun b' => ⟨fun h1 => ?_, ?_⟩) (fun c hc => hv ▸ hc) (by rw [hv]) nofun nofun (List.mem_append_left _ hmem)
      (fun c hc => ?_) (fun c hc hne => ?_) nofun
    · rcases h1 with ⟨_, h1⟩ | h1 | h1 <;> cases ho.symm.trans h1
      rfl
    · rintro rfl
      exact .inr (.inr ho)
    · have hc : c ∈ u'.rooms := hc
      rw [hv] at hc
      refine ⟨List.mem_append_right _ hc, (off_ne ((List.pairwise_append.mp L.apart).2.2 _ hmem c hc)
        (Nat.pos_of_ne_zero h1) (L.large _ (List.mem_append_right _ hc))).symm⟩
    · rcases List.mem_append.mp hc with hc | hc
      · exact absurd (Img.mem_mine hc).2 hne
      · exact (show c ∈ u'.rooms from hv.symm ▸ hc)

omit h in
/-- A mapping goes back only where it is due. -/
theorem Does.unmaps (hd : Does I os o d₀ s t e s' t' u d u' d') (hq : tr[i]? = some (s, e)) {x : Nat × Nat}
    (hu : Unmaps tr img i x) : ∃ b n, d = .gone b n ∧ x = (8 * b, 8 * n) := by
  obtain ⟨s₁, k, n, args, ps, h1, h2⟩ := hu
  cases hq.symm.trans h1
  rw [H.img_unmaps] at h2
  cases hd with
  | still hs => exact hs.elim
  | crash he | go he | mark he | miss he | intr _ he => cases he
  | call he _ _ _ _ _ hc =>
    cases he
    have other : t.reg .rax ≠ 10 → False := fun h3 => by rw [H.unmaps_other h3] at h2; cases h2
    cases hc with
    | unmap h3 h4 h5 =>
      rw [h3, H.unmaps_ten] at h2
      refine ⟨_, _, rfl, ?_⟩
      rw [← h4, ← h5]
      exact (Option.some.inj h2).symm
    | map h3 | noMap h3 | send h3 | look h3 | exit h3 | wait h3 =>
      exact (other (by rw [h3]; exact nofun)).elim

/-- A step keeps the ledger. -/
theorem Ledger.step (L : Ledger I tr img i u d (ptOf t s)) (hl : img.loaded = os.loaded) (h0 : hand I o d₀ = [])
    (ho : o.rooms = []) (hp : ∀ b n, d₀ ≠ .room b n ∧ d₀ ≠ .gone b n)
    (hu : I.own ≠ 0 → ∀ j, j < i → ∀ n, ¬ Unmaps tr img j (8 * ownWord, n)) (hq : tr[i]? = some (s, e))
    (hd : Does I os o d₀ s t e s' t' u d u' d') : Ledger I tr img (i + 1) u' d' (ptOf t' s') := by
  have gone : ∀ {b n b' n'}, d = .room b n → ¬ Unmaps tr img i (8 * b', 8 * n') := fun hd' hx => by
    obtain ⟨_, _, h1, _⟩ := hd.unmaps H hq hx
    rw [hd'] at h1
    cases h1
  cases hd with
  | still hs hpt _ =>
    obtain ⟨h1, _⟩ := still_no hs
    have hop : tr.op img i = none := by
      rw [S.STrace.op, hq]
      cases e <;> first | rfl | exact hs.elim
    exact L.keep (not_crash hq h1) (no_make hop).1 (no_make hop).2 rfl rfl (fun b n hd => ⟨hd, by rw [hpt], gone hd⟩)
      (fun hd => ⟨hd, by rw [hpt]⟩) fun b n hd => ⟨hd, by rw [hpt]⟩
  | crash he hb =>
    subst he
    obtain ⟨⟨r, f, ht⟩, hm, _⟩ := hb
    refine .start h0 ho hp (fun x => ?_) fun m b n l h1 h2 => ?_
    · rw [ht]
      exact hm x
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h2.lt) with h3 | rfl
      · exact h2.calm ⟨i, s, h3, Nat.lt_succ_self i, hq⟩
      · obtain ⟨_, _, _, h1⟩ := h1
        rw [S.STrace.op, hq] at h1
        cases h1
  | go he _ _ hc _ hv ha hpt =>
    subst he
    obtain ⟨fr, hpt⟩ := hpt
    have hop : tr.op img i = none := shown_exec H h hq hc
    have view : d ≠ .no → (ptOf t' s').view = (ptOf t s).view := fun hn => by
      rw [hpt]
      refine after_view _ _ fun m g hi => ?_
      subst hi
      exact hn ha.1
    refine L.keep (not_crash hq nofun) (no_make hop).1 (no_make hop).2 (quiets_rooms hv) (used_eq (quiets_rooms hv) _)
      (fun b n hd => ⟨hd, view (by rw [hd]; exact nofun), gone hd⟩) (fun hd => ⟨hd, view (by rw [hd]; exact nofun)⟩)
      fun b n hd => ⟨hd, by rw [hpt, after_mapped]⟩
  | mark he _ _ hc hv hm hpt =>
    subst he
    refine L.marks H h hl (fun h1 => ?_) hq hc (quiets_rooms hv) hm hpt
    obtain ⟨n, h2, h3⟩ := H.own h1
    exact ⟨n, h2, h3, fun j hj hx => absurd hx (hu h1 j hj n)⟩
  | @call v _ _ _ r he _ _ hc _ hv hcs hpt =>
    subst he
    have hop : tr.op img i = none := shown_called H h hq hc
    have hr := quiets_rooms hv
    have keep : u'.rooms = v.rooms → d' ≠ .before → (∀ b n, d' ≠ .room b n ∧ d' ≠ .gone b n) → hand I u d' = hand I u d →
        Ledger I tr img (i + 1) u' d' (ptOf t' s') := fun h1 h2 h3 h4 =>
      L.keep (not_crash hq nofun) (no_make hop).1 (no_make hop).2 (h1.trans hr) ((used_eq (h1.trans hr) _).trans h4)
        (fun b n hd => absurd hd (h3 b n).1) (fun hd => absurd hd h2) fun b n hd => absurd hd (h3 b n).2
    cases hcs with
    | @map _ b n h1 h2 h3 h4 h5 h6 h7 =>
      subst h3
      have hargs : t.args.getD 0 0 = 8 * n := h2
      have hm : os.maps (t.reg .rax) t.args (8 * b) = some (8 * b, 8 * n) := by
        rw [h1, (H.maps_two t.args (8 * b)).1 (by rw [hargs]; exact fits_maps.mpr h5), hargs]
      obtain ⟨c, e, hpt⟩ := hpt
      refine L.map (not_crash hq nofun) (no_make hop).1 (no_make hop).2 (by rw [h7.rooms_eq, ← hr]) h4 (fun q hq' => ?_)
        (fun x hx1 hx2 => ?_) ⟨i, s, _, _, _, _, hq, (H.img_maps _ _ _).trans hm, Nat.lt_succ_self i,
          (open_new (img := img) 0).calm, fun u h8 h9 => absurd h8 (Nat.not_lt_of_le (Nat.le_of_lt_succ h9))⟩
      · rcases List.mem_append.mp hq' with hq' | hq'
        · obtain ⟨h8, rfl⟩ := Img.mem_mine hq'
          obtain ⟨N, h9, h10⟩ := h.kept.own h8
          rcases h6 _ h10 with h11 | h11
          · exact .inl (Nat.le_of_mul_le_mul_left (by rw [Nat.mul_add]; exact h11) (Nat.succ_pos 7))
          · refine .inr (Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos 7))
            rw [Nat.mul_add]
            exact Nat.le_trans (Nat.add_le_add_left h9 _) h11
        · exact h7.room_off q (hr ▸ hq')
      · rw [hpt]
        show viewAfter os t (8 * b) _ x = 0
        rw [viewAfter, hm]
        exact if_pos ⟨hx1, hx2⟩
    | noMap _ _ _ hs => exact keep hs.rooms_eq nofun (fun _ _ => ⟨nofun, nofun⟩) rfl
    | unmap => exact keep rfl nofun (fun _ _ => ⟨nofun, nofun⟩) rfl
    | send _ _ _ hs => exact keep hs.rooms_eq nofun (fun _ _ => ⟨nofun, nofun⟩) rfl
    | look _ _ _ hs | wait _ _ hs => exact keep hs.rooms_eq nofun (fun _ _ => ⟨nofun, nofun⟩) rfl
    | exit _ h2 _ hs =>
      rcases h2 with rfl | ⟨rfl, _⟩ <;> exact keep hs.rooms_eq nofun (fun _ _ => ⟨nofun, nofun⟩) rfl
  | miss he _ _ hc _ _ _ hv hs _ _ =>
    subst he
    have hop : tr.op img i = none := shown_miss H h hq hc
    have hr := hs.rooms_eq.trans (quiets_rooms hv)
    exact L.keep (not_crash hq nofun) (no_make hop).1 (no_make hop).2 hr (used_eq hr _) nofun nofun nofun
  | intr _ he _ _ hc _ _ hv hs _ _ =>
    subst he
    have hop : tr.op img i = none := shown_intr H h hq hc
    have hr := hs.rooms_eq.trans (quiets_rooms hv)
    exact L.keep (not_crash hq nofun) (no_make hop).1 (no_make hop).2 hr (used_eq hr _) nofun nofun nofun

end step

/-- **The ledger at every place of a run.** -/
theorem Walk.ledger (W : Walk I T o d₀ os tr fin f) (H : Host I img os hw) (hl : img.loaded = os.loaded)
    (h0 : hand I o d₀ = []) (ho : o.rooms = []) (hp : ∀ b n, d₀ ≠ .room b n ∧ d₀ ≠ .gone b n) :
    ∀ i, i ≤ tr.length → Ledger I tr img i (f i).mid (f i).due (ptOf (f i).thr (stateAt tr fin i)) ∧
      (I.own ≠ 0 → ∀ j, j < i → ∀ n, ¬ Unmaps tr img j (8 * ownWord, n)) := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨?_, fun _ j hj => absurd hj (Nat.not_lt_zero j)⟩
    obtain ⟨⟨r, g, ht⟩, hm, _⟩ := W.begun
    rw [W.mid, W.due]
    refine .start h0 ho hp (fun x => ?_) fun m _ _ _ _ h2 => absurd h2.lt (Nat.not_lt_zero m)
    rw [ht]
    exact hm x
  | succ i ih =>
    intro hi
    obtain ⟨L, hu⟩ := ih (Nat.le_of_succ_le hi)
    have hq : tr[i]? = some (tr[i].1, tr[i].2) := List.getElem?_eq_getElem hi
    have ha := W.alive i (Nat.le_of_succ_le hi)
    rw [state_at hq] at L ha
    have hd := W.does hq
    refine ⟨L.step H ha hl h0 ho hp hu hq hd, fun h1 j hj n hx => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
    · exact hu h1 j hj n hx
    · obtain ⟨b, m, h2, h3⟩ := hd.unmaps H hq hx
      obtain ⟨h4, _, h5⟩ := L.gone b m h2
      have h6 : b = ownWord := (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) (congrArg Prod.fst h3)).symm
      exact off_ne (h5 _ (List.mem_append_left _ (Img.mine_mem h1))) h4 (Nat.pos_of_ne_zero h1) h6

end Gabbro.Core.Lang.M0a.OnS
