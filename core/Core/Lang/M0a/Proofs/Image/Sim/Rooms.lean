module

public import Core.Lang.M0a.Proofs.Image.Sim.Holds

/-
  What the thread holds stays right when a word of a room is written, and when a room comes or goes.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref

variable {I : Img} {P : Plan I} {R : Regs} {B : Nat → Nat} {L : List (Nat × Nat)} {p q : Pt} {r a i v b n : Nat}
  {ws : List Nat} {ρ : Role}

/-- Registers of the text do not see the words of rooms. -/
theorem seat_far (hg : q.reg = p.reg) (hw : ∀ l, l < ownWord + I.own → S.wordOf q.view l = S.wordOf p.view l)
    (hr : Placed I r) : seat q r = seat p r := by
  rw [seat, seat]
  cases h : cellOf r with
  | reg g => exact congrFun hg g
  | slot i => exact hw _ (Nat.add_lt_add_left (hr i h) _)

theorem Fixed.same (h : Fixed I p) (hg : q.reg = p.reg) : Fixed I q := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rw [← hg] at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Two living handles have rooms without a common word. -/
theorem Holds.rooms_off (h : Holds P R B L p) {c : Nat} {us : List Nat} (ha : R.arr a = some ws)
    (hc : R.arr c = some us) (hn : c ≠ a) : Off (B c, us.length) (B a, ws.length) :=
  h.others (h.cell c us hc).room (h.cell a ws ha).room fun he => hn (h.apart c a us ws hc ha (congrArg Prod.fst he))

/-- The word `i` of the room of `a` gets the value `v`. -/
theorem Holds.write (h : Holds P R B L p) (ha : R.arr a = some ws) (hi : i < ws.length) (hv : v < 2 ^ 64) :
    Holds P (R.setArr a (some (ws.set i v))) B L { p with view := S.storeWord p.view (B a + i) v } := by
  have hca := h.cell a ws ha
  have hlow := (h.rooms _ hca.room).2.1
  have hs : ∀ {r}, Placed I r → seat { p with view := S.storeWord p.view (B a + i) v } r = seat p r := fun hr =>
    seat_far (I := I) rfl (fun l hl => S.wordOf_other fun he => Nat.not_le.mpr hl
      (he ▸ Nat.le_trans hlow (Nat.le_add_right _ _))) hr
  have hw : (R.setArr a (some (ws.set i v))).Words := arr_words h.words fun l hl w hw => by
    cases hl
    rcases List.mem_or_eq_of_mem_set hw with hw | rfl
    · exact h.words.arr a ws ha w hw
    · exact hv
  have hlen : ∀ {c us}, (R.setArr a (some (ws.set i v))).arr c = some us → ∃ us', R.arr c = some us' ∧
      us'.length = us.length := fun {c us} hc => by
    by_cases hca : c = a
    · subst hca
      cases (setArr_arr _ _ _).symm.trans hc
      exact ⟨ws, ha, List.length_set.symm⟩
    · exact ⟨us, (if_neg hca).symm.trans hc, rfl⟩
  refine ⟨h.fixed.same rfl, hw, fun r hr => (hs hr.placed).trans (h.num r hr),
    fun m hm => (hs hm.placed).trans (h.msg m hm), fun c us hc => ?_, fun c d us vs hc hd he => ?_, fun c hc => ?_,
    h.off, h.rooms, h.own⟩
  · by_cases hn : c = a
    · subst hn
      cases (setArr_arr _ _ _).symm.trans hc
      refine ⟨hca.is, hca.size, (hs hca.is.placed).trans hca.at_, (hs hca.size.placed).trans ?_, ?_, fun j w hj => ?_⟩
      · rw [List.length_set]; exact hca.len
      · rw [List.length_set]; exact hca.room
      · by_cases hij : j = i
        · subst hij
          rw [List.getElem?_set_self hi] at hj
          cases hj
          exact S.wordOf_store hv
        · rw [List.getElem?_set_ne (Ne.symm hij)] at hj
          exact (S.wordOf_other fun he => hij (Nat.add_left_cancel he)).trans (hca.words j w hj)
    · have hc : R.arr c = some us := (if_neg hn).symm.trans hc
      have hcc := h.cell c us hc
      refine ⟨hcc.is, hcc.size, (hs hcc.is.placed).trans hcc.at_, (hs hcc.size.placed).trans hcc.len, hcc.room,
        fun j w hj => (S.wordOf_other fun he => ?_).trans (hcc.words j w hj)⟩
      have hjl := (List.getElem?_eq_some_iff.mp hj).1
      rcases h.rooms_off ha hc hn with ho | ho <;> dsimp only at ho <;> omega
  · obtain ⟨_, h1, _⟩ := hlen hc
    obtain ⟨_, h2, _⟩ := hlen hd
    exact h.apart c d _ _ h1 h2 he
  · obtain ⟨d, us, h1, h2⟩ := h.live c hc
    by_cases hn : d = a
    · subst hn
      cases ha.symm.trans h1
      exact ⟨d, _, setArr_arr _ _ _, by rw [List.length_set]; exact h2⟩
    · exact ⟨d, us, (if_neg hn).trans h1, h2⟩

theorem Holds.nodup (h : Holds P R B L p) : L.Nodup :=
  h.off.imp_of_mem fun hc _ ho he => by
    have := (h.rooms _ hc).1
    rcases ho with ho | ho <;> rw [← he] at ho <;> omega

/-- The room of `a` goes; `M` still maps the others. -/
theorem Holds.drop (h : Holds P R B L p) (ha : R.arr a = some ws) {M : List (Nat × Nat)}
    (hM : ∀ m ∈ p.mapped, m ≠ (8 * B a, 8 * ws.length) → m ∈ M) :
    Holds P (R.setArr a none) B (L.erase (B a, ws.length)) { p with mapped := M } := by
  have hca := h.cell a ws ha
  have hlow := h.rooms _ hca.room
  have old : ∀ {c us}, (R.setArr a none).arr c = some us → c ≠ a ∧ R.arr c = some us := fun {c us} hc => by
    by_cases hn : c = a
    · subst hn; cases (setArr_arr _ _ _).symm.trans hc
    · exact ⟨hn, (if_neg hn).symm.trans hc⟩
  have hmem : ∀ c, c ∈ L.erase (B a, ws.length) ↔ c ≠ (B a, ws.length) ∧ c ∈ L := fun c => h.nodup.mem_erase_iff
  refine ⟨h.fixed.same rfl, arr_words h.words nofun, h.num, h.msg, fun c us hc => ?_,
    fun c d us vs hc hd he => h.apart c d us vs (old hc).2 (old hd).2 he, fun c hc => ?_,
    h.off.sublist List.erase_sublist, fun c hc => ?_, fun hn => ?_⟩
  · obtain ⟨hn, hc⟩ := old hc
    have hcc := h.cell c us hc
    exact ⟨hcc.is, hcc.size, hcc.at_, hcc.len, (hmem _).mpr ⟨fun he => hn (h.apart c a us ws hc ha
      (congrArg Prod.fst he)), hcc.room⟩, hcc.words⟩
  · obtain ⟨h1, h2⟩ := (hmem c).mp hc
    obtain ⟨d, us, h3, h4⟩ := h.live c h2
    refine ⟨d, us, (if_neg fun he => h1 ?_).trans h3, h4⟩
    subst he
    cases ha.symm.trans h3
    exact h4
  · obtain ⟨h1, h2⟩ := (hmem c).mp hc
    obtain ⟨h3, h4, h5, h6⟩ := h.rooms c h2
    refine ⟨h3, h4, h5, hM _ h6 fun he => h1 (Prod.ext ?_ ?_)⟩
    · exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) (congrArg Prod.fst he)
    · exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) (congrArg Prod.snd he)
  · obtain ⟨n, h1, h2⟩ := h.own hn
    refine ⟨n, h1, hM _ h2 fun he => ?_⟩
    have h3 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) (congrArg Prod.fst he)
    have h4 := hlow.2.1
    rw [← h3] at h4
    exact hn (Nat.le_zero.mp (Nat.le_of_add_le_add_left (by rw [Nat.add_zero]; exact h4)))

/-- A range the host maps lies behind private memory and has no word of a room. -/
theorem Holds.fresh (h : Holds P R B L p) (hn : 0 < n) (hb : ownWord ≤ b)
    (hd : ∀ m ∈ p.mapped, 8 * b + 8 * n ≤ m.1 ∨ m.1 + m.2 ≤ 8 * b) :
    ownWord + I.own ≤ b ∧ ∀ c ∈ L, Off (b, n) c := by
  have up : ∀ {x y}, 8 * x ≤ 8 * y → x ≤ y := fun h => Nat.le_of_mul_le_mul_left h (Nat.succ_pos 7)
  constructor
  · by_cases h0 : I.own = 0
    · rw [h0]; exact hb
    · obtain ⟨k, h1, h2⟩ := h.own h0
      rcases hd _ h2 with h3 | h3
      · rw [← Nat.mul_add] at h3
        exact absurd (Nat.le_trans (up h3) hb) (Nat.not_le.mpr (Nat.lt_add_of_pos_right hn))
      · exact up (Nat.le_trans (by rw [Nat.mul_add]; exact Nat.add_le_add_left h1 _) h3)
  · intro c hc
    rcases hd _ (h.rooms c hc).2.2.2 with h3 | h3
    · exact .inl (up (by rw [Nat.mul_add]; exact h3))
    · exact .inr (up (by rw [Nat.mul_add]; exact h3))

/-- A new room at `b` with `n` zero words, whose place and size `q` keeps. -/
theorem Holds.grant (h : Holds P R B L p) (ha : R.arr a = none) (hh : P.Is a .hand) (hz : P.Is (I.size a) .size)
    (hs : seat p (I.size a) = n) (hn : 0 < n) (hb : ownWord ≤ b) (hm : b + n ≤ mapWords)
    (hd : ∀ m ∈ p.mapped, 8 * b + 8 * n ≤ m.1 ∨ m.1 + m.2 ≤ 8 * b) (hf : Fixed I q) (h1 : seat q a = 8 * b)
    (h2 : ∀ r, r ≠ a → r < P.regs → seat q r = seat p r)
    (h3 : ∀ l, ownWord + I.own ≤ l → l < b ∨ b + n ≤ l → S.wordOf q.view l = S.wordOf p.view l)
    (h4 : ∀ l, b ≤ l → l < b + n → S.wordOf q.view l = 0) (h5 : q.mapped = (8 * b, 8 * n) :: p.mapped) :
    Holds P (R.setArr a (some (List.replicate n 0))) (upd B a b) ((b, n) :: L) q := by
  obtain ⟨hb', hoff⟩ := h.fresh hn hb hd
  have hB : ∀ {c}, c ≠ a → upd B a b c = B c := fun hc => if_neg hc
  have hBa : upd B a b a = b := if_pos rfl
  have old : ∀ {c us}, (R.setArr a (some (List.replicate n 0))).arr c = some us → c ≠ a → R.arr c = some us :=
    fun hc hn => (if_neg hn).symm.trans hc
  refine ⟨hf, arr_words h.words fun l hl w hw => (by cases hl; rw [List.eq_of_mem_replicate hw]; exact word_pos),
    fun r hr => (h2 r (hr.ne hh nofun) hr.1).trans (h.num r hr),
    fun m hm => (h2 m (hm.ne hh nofun) hm.1).trans (h.msg m hm), fun c us hc => ?_, fun c d us vs hc hd he => ?_,
    fun c hc => ?_, List.pairwise_cons.mpr ⟨hoff, h.off⟩, fun c hc => ?_, fun hn => ?_⟩
  · by_cases hca : c = a
    · subst hca
      cases (setArr_arr _ _ _).symm.trans hc
      refine ⟨hh, hz, by rw [hBa]; exact h1, ?_, ?_, fun i w hi => ?_⟩
      · rw [h2 _ (hz.ne hh nofun) hz.1, hs, List.length_replicate]
      · rw [hBa, List.length_replicate]; exact List.mem_cons_self
      · obtain ⟨h6, h7⟩ := List.getElem?_eq_some_iff.mp hi
        rw [List.getElem_replicate] at h7
        rw [List.length_replicate] at h6
        rw [hBa, ← h7]
        exact h4 _ (Nat.le_add_right _ _) (Nat.add_lt_add_left h6 _)
    · have hcc := h.cell c us (old hc hca)
      refine ⟨hcc.is, hcc.size, ?_, ?_, ?_, fun i w hi => ?_⟩
      · rw [h2 c hca hcc.is.1, hB hca]; exact hcc.at_
      · rw [h2 _ (hcc.size.ne hh nofun) hcc.size.1]; exact hcc.len
      · rw [hB hca]; exact List.mem_cons_of_mem _ hcc.room
      · have hi' := (List.getElem?_eq_some_iff.mp hi).1
        rw [hB hca, h3 _ (Nat.le_trans (h.rooms _ hcc.room).2.1 (Nat.le_add_right _ _)) ?_]
        · exact hcc.words i w hi
        · rcases hoff _ hcc.room with ho | ho <;> dsimp only at ho <;> omega
  · by_cases hca : c = a
    · by_cases hda : d = a
      · rw [hca, hda]
      · rw [hca, hBa, hB hda] at he
        rcases hoff _ (h.cell d vs (old hd hda)).room with ho | ho <;> dsimp only at ho
        · omega
        · have := (h.rooms _ (h.cell d vs (old hd hda)).room).1
          dsimp only at this; omega
    · by_cases hda : d = a
      · rw [hda, hBa, hB hca] at he
        rcases hoff _ (h.cell c us (old hc hca)).room with ho | ho <;> dsimp only at ho
        · omega
        · have := (h.rooms _ (h.cell c us (old hc hca)).room).1
          dsimp only at this; omega
      · rw [hB hca, hB hda] at he
        exact h.apart c d us vs (old hc hca) (old hd hda) he
  · rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨a, _, setArr_arr _ _ _, by rw [hBa, List.length_replicate]⟩
    · obtain ⟨d, us, h6, h7⟩ := h.live c hc
      have hda : d ≠ a := fun he => by rw [he, ha] at h6; cases h6
      exact ⟨d, us, (if_neg hda).trans h6, by rw [hB hda]; exact h7⟩
  · rw [h5]
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨hn, hb', hm, List.mem_cons_self⟩
    · obtain ⟨h6, h7, h8, h9⟩ := h.rooms c hc
      exact ⟨h6, h7, h8, List.mem_cons_of_mem _ h9⟩
  · obtain ⟨k, h6, h7⟩ := h.own hn
    exact ⟨k, h6, by rw [h5]; exact List.mem_cons_of_mem _ h7⟩

end Gabbro.Core.Lang.M0a.OnS
