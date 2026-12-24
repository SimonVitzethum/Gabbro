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
theorem seat_far (hf : Fixed I p) (hg : q.reg = p.reg) (hw : ∀ l, l < I.base + I.own → S.wordOf q.view l = S.wordOf
    p.view l)
    (hr : Placed I r) : seat q r = seat p r := by
  rw [seat, seat]
  cases h : cellOf r with
  | reg g => exact congrFun hg g
  | slot i =>
    show S.wordOf q.view (q.reg .rbp / 8 + i) = _
    rw [hg, hf.first]
    exact hw _ (Nat.add_lt_add_left (hr i h) _)

theorem Fixed.same (h : Fixed I p) (hg : q.reg = p.reg) : Fixed I q := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rw [← hg] at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Two living handles have rooms without a common word. -/
theorem Holds.rooms_off (h : Holds P R B L p) {c : Nat} {us : List Nat} (hb : I.cell a = none) (hd : I.cell c = none)
    (ha : R.arr a = some ws) (hc : R.arr c = some us) (hn : c ≠ a) : Off (B c, us.length) (B a, ws.length) :=
  h.others (h.cell c us hd hc).room (h.cell a ws hb ha).room fun he =>
    hn (h.apart c a us ws hd hb hc ha (congrArg Prod.fst he))

/-- The word `i` of the room of `a` gets the value `v`. -/
theorem Holds.write (h : Holds P R B L p) (hb : I.cell a = none) (ha : R.arr a = some ws) (hi : i < ws.length)
    (hv : v < 2 ^ 64) :
    Holds P (R.setArr a (some (ws.set i v))) B L { p with view := S.storeWord p.view (B a + i) v } := by
  have hca := h.cell a ws hb ha
  have hlow := h.behind hca.room (Nat.le_refl _)
  have hs : ∀ {r}, Placed I r → seat { p with view := S.storeWord p.view (B a + i) v } r = seat p r := fun hr =>
    seat_far h.fixed rfl (fun l hl => S.wordOf_other fun he => Nat.not_le.mpr hl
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
    fun m hm => (hs hm.placed).trans (h.msg m hm), fun c us hu hc => ?_, fun c d us vs hu hv hc hd he => ?_,
    fun c hc => ?_, h.off, h.rooms, h.own, h.places.same rfl (fun c us l h1 h2 => (if_neg fun he => ?_).symm.trans h2)
      fun c us l h1 _ => S.wordOf_other fun he => ?_⟩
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
      have hcc := h.cell c us hu hc
      refine ⟨hcc.is, hcc.size, (hs hcc.is.placed).trans hcc.at_, (hs hcc.size.placed).trans hcc.len, hcc.room,
        fun j w hj => (S.wordOf_other fun he => ?_).trans (hcc.words j w hj)⟩
      have hjl := (List.getElem?_eq_some_iff.mp hj).1
      rcases h.rooms_off hb hu ha hc hn with ho | ho <;> dsimp only at ho <;> omega
  · obtain ⟨_, h1, _⟩ := hlen hc
    obtain ⟨_, h2, _⟩ := hlen hd
    exact h.apart c d _ _ hu hv h1 h2 he
  · obtain ⟨d, us, h0, h1, h2⟩ := h.live c hc
    by_cases hn : d = a
    · subst hn
      cases ha.symm.trans h1
      exact ⟨d, _, h0, setArr_arr _ _ _, by rw [List.length_set]; exact h2⟩
    · exact ⟨d, us, h0, (if_neg hn).trans h1, h2⟩
  · rw [he, hb] at h1
    cases h1
  · have h2 := (P.cells c l h1).2.2.1
    have h3 := (h.rooms _ hca.room).2.1
    dsimp only at h3
    omega

/-- The lock of the place `c` is held and the place has the word `v`: what the lines know after it was taken, after the
    place was made and after a store. -/
theorem Holds.placed {c : Nat} (h : Holds P R B L p) (hb : I.cell a = some c) {V : Regs} (hS : V.Words)
    (hn : V.num = R.num) (hm : V.msg = R.msg) (ha : V.arr = upd R.arr a (some [v])) (ho : V.mine a ≠ none)
    (hi : ∀ b, b ≠ a → V.mine b = R.mine b ∧ V.key b = R.key b) (hk : V.key a = true) (hg : q.reg = p.reg)
        (hM : q.mapped = p.mapped)
    (hw : ∀ l, l ≠ c → S.wordOf q.view l = S.wordOf p.view l) (hv : S.wordOf q.view c = v) : Holds P V B L q := by
  obtain ⟨-, -, hc, hc'⟩ := P.cells a c hb
  have hs : ∀ {r}, Placed I r → seat q r = seat p r := fun {r} hr => by
    rw [seat, seat]
    cases h2 : cellOf r with
    | reg g => exact congrFun hg g
    | slot j =>
      have h3 := hr j h2
      show S.wordOf q.view (q.reg .rbp / 8 + j) = _
      rw [hg]
      refine hw _ fun he => ?_
      rw [h.fixed.first] at he
      omega
  have old : ∀ {b us}, b ≠ a → V.arr b = some us → R.arr b = some us := fun h2 h3 => by
    rw [ha] at h3
    exact (if_neg h2).symm.trans h3
  have ne : ∀ {b}, I.cell b = none → b ≠ a := fun h2 he => by rw [he, hb] at h2; cases h2
  refine ⟨h.fixed.same hg, hS, fun r hr => by rw [hs hr.placed, hn]; exact h.num r hr,
    fun m hr => by rw [hs hr.placed, hm]; exact h.msg m hr, fun b us hu h2 => ?_,
    fun b d us vs h2 h3 h4 h5 => h.apart b d us vs h2 h3 (old (ne h2) h4) (old (ne h3) h5), fun d hd => ?_, h.off,
    fun d hd => by rw [hM]; exact h.rooms d hd, fun h2 => by rw [hM]; exact h.own h2,
    ⟨fun b us l h2 h3 => ?_, fun b h2 h3 => ?_, fun b h2 h3 => ?_⟩⟩
  · have hcc := h.cell b us hu (old (ne hu) h2)
    have h3 := (h.rooms _ hcc.room).2.1
    dsimp only at h3
    exact ⟨hcc.is, hcc.size, (hs hcc.is.placed).trans hcc.at_, (hs hcc.size.placed).trans hcc.len, hcc.room,
      fun j x hj => (hw _ fun he => by omega).trans (hcc.words j x hj)⟩
  · obtain ⟨b, us, h2, h3, h4⟩ := h.live d hd
    exact ⟨b, us, h2, by rw [ha]; exact (if_neg (ne h2)).trans h3, h4⟩
  · by_cases he : b = a
    · subst he
      cases hb.symm.trans h3
      rw [ha] at h2
      cases (if_pos rfl : upd R.arr b (some [v]) b = some [v]).symm.trans h2
      exact ⟨ho, v, rfl, hv⟩
    · obtain ⟨h4, x, h5, h6⟩ := h.places.word b us l (old he h2) h3
      exact ⟨by rw [(hi b he).1]; exact h4, x, h5, (hw l fun h7 => he (P.split b a l h3 (h7 ▸ hb))).trans h6⟩
  · by_cases he : b = a
    · exact ⟨c, he ▸ hb⟩
    · exact h.places.known b ((hi b he).1 ▸ h2) h3
  · by_cases he : b = a
    · exact he ▸ hk
    · obtain ⟨us, h4⟩ := Option.ne_none_iff_exists'.mp h3
      rw [(hi b he).2]
      exact h.places.named b h2 (by rw [old he h4]; exact nofun)

/-- The place of a lock the thread holds gets the value `v`. -/
theorem Holds.writeAt {c : Nat} (h : Holds P R B L p) (hb : I.cell a = some c) (ha : R.arr a = some ws)
    (hi : i < ws.length) (hv : v < 2 ^ 64) :
    Holds P (R.setArr a (some (ws.set i v))) B L { p with view := S.storeWord p.view c v } := by
  obtain ⟨h1, w, rfl, -⟩ := h.places.word a ws c ha hb
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  exact h.placed hb (arr_words h.words fun l hl x hx => by
    cases hl
    rw [List.mem_singleton.mp hx]
    exact hv) rfl rfl rfl h1 (fun _ _ => ⟨rfl, rfl⟩)
    (h.places.named a (by rw [hb]; exact nofun) (by rw [ha]; exact nofun)) rfl rfl (fun l hl => S.wordOf_other hl)
        (S.wordOf_store hv)

/-- A handle keeps its name where another register's array ends. -/
theorem setArr_key {w : Option (List Nat)} (h : (R.setArr a w).arr b ≠ none) (hk : R.key b = true) :
    (R.setArr a w).key b = true := by
  cases w with
  | some _ => exact hk
  | none =>
    have hn : b ≠ a := fun he => h (he ▸ setArr_arr R a none)
    show (if (R.arr a).isSome = true then upd R.key a false else R.key) b = true
    split
    · exact (if_neg hn).trans hk
    · exact hk

/-- The lines give up the place of a lock. -/
theorem Holds.leave {c : Nat} (h : Holds P R B L p) (hb : I.cell a = some c) : Holds P (R.setArr a none) B L p := by
  have old : ∀ {b us}, (R.setArr a none).arr b = some us → R.arr b = some us := fun {b us} hc => by
    by_cases hn : b = a
    · subst hn; cases (setArr_arr _ _ _).symm.trans hc
    · exact (if_neg hn).symm.trans hc
  refine ⟨h.fixed, arr_words h.words nofun, h.num, h.msg, fun b us h1 h2 => h.cell b us h1 (old h2),
    fun b d us vs h1 h2 h3 h4 => h.apart b d us vs h1 h2 (old h3) (old h4), fun d hd => ?_, h.off, h.rooms, h.own,
    h.places.same rfl (fun _ _ _ _ => old) (fun _ _ _ _ _ => rfl) fun _ => setArr_key⟩
  obtain ⟨b, us, h2, h3, h4⟩ := h.live d hd
  exact ⟨b, us, h2, (if_neg fun he => by rw [he, hb] at h2; cases h2).trans h3, h4⟩

theorem Holds.nodup (h : Holds P R B L p) : L.Nodup :=
  h.off.imp_of_mem fun hc _ ho he => by
    have := (h.rooms _ hc).1
    rcases ho with ho | ho <;> rw [← he] at ho <;> omega

/-- The room of `a` goes; `M` still maps the others. -/
theorem Holds.drop (h : Holds P R B L p) (hb : I.cell a = none) (ha : R.arr a = some ws) {M : List (Nat × Nat)}
    (hM : ∀ m ∈ p.mapped, m ≠ (8 * B a, 8 * ws.length) → m ∈ M) :
    Holds P (R.setArr a none) B (L.erase (B a, ws.length)) { p with mapped := M } := by
  have hca := h.cell a ws hb ha
  have hlow := h.rooms _ hca.room
  have old : ∀ {c us}, (R.setArr a none).arr c = some us → c ≠ a ∧ R.arr c = some us := fun {c us} hc => by
    by_cases hn : c = a
    · subst hn; cases (setArr_arr _ _ _).symm.trans hc
    · exact ⟨hn, (if_neg hn).symm.trans hc⟩
  have hmem : ∀ c, c ∈ L.erase (B a, ws.length) ↔ c ≠ (B a, ws.length) ∧ c ∈ L := fun c => h.nodup.mem_erase_iff
  refine ⟨h.fixed.same rfl, arr_words h.words nofun, h.num, h.msg, fun c us hu hc => ?_,
    fun c d us vs hu hv hc hd he => h.apart c d us vs hu hv (old hc).2 (old hd).2 he, fun c hc => ?_,
    h.off.sublist List.erase_sublist, fun c hc => ?_, fun hn => ?_,
    h.places.same rfl (fun _ _ _ _ hc => (old hc).2) (fun _ _ _ _ _ => rfl) fun _ => setArr_key⟩
  · obtain ⟨hn, hc⟩ := old hc
    have hcc := h.cell c us hu hc
    exact ⟨hcc.is, hcc.size, hcc.at_, hcc.len, (hmem _).mpr ⟨fun he => hn (h.apart c a us ws hu hb hc ha
      (congrArg Prod.fst he)), hcc.room⟩, hcc.words⟩
  · obtain ⟨h1, h2⟩ := (hmem c).mp hc
    obtain ⟨d, us, h0, h3, h4⟩ := h.live c h2
    refine ⟨d, us, h0, (if_neg fun he => h1 ?_).trans h3, h4⟩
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
    exact Nat.not_lt.mpr h4 hn

/-- A range the host maps lies behind private memory and has no word of a room. -/
theorem Holds.fresh (h : Holds P R B L p) (hn : 0 < n) (hb : ownWord ≤ b)
    (hd : ∀ m ∈ p.mapped, 8 * b + 8 * n ≤ m.1 ∨ m.1 + m.2 ≤ 8 * b) :
    I.top ≤ b ∧ ∀ c ∈ L, Off (b, n) c := by
  have up : ∀ {x y}, 8 * x ≤ 8 * y → x ≤ y := fun h => Nat.le_of_mul_le_mul_left h (Nat.succ_pos 7)
  constructor
  · by_cases h0 : I.top ≤ ownWord
    · exact Nat.le_trans h0 hb
    · obtain ⟨k, h1, h2⟩ := h.own (Nat.not_le.mp h0)
      rcases hd _ h2 with h3 | h3
      · rw [← Nat.mul_add] at h3
        exact absurd (Nat.le_trans (up h3) hb) (Nat.not_le.mpr (Nat.lt_add_of_pos_right hn))
      · exact up (Nat.le_trans h1 h3)
  · intro c hc
    rcases hd _ (h.rooms c hc).2.2.2 with h3 | h3
    · exact .inl (up (by rw [Nat.mul_add]; exact h3))
    · exact .inr (up (by rw [Nat.mul_add]; exact h3))

/-- A new room at `b` with `n` zero words, whose place and size `q` keeps. -/
theorem Holds.grant (h : Holds P R B L p) (ha : R.arr a = none) (hh : P.Is a .hand) (hz : P.Is (I.size a) .size)
    (hs : seat p (I.size a) = n) (hn : 0 < n) (hb : ownWord ≤ b) (hm : b + n ≤ mapWords)
    (hd : ∀ m ∈ p.mapped, 8 * b + 8 * n ≤ m.1 ∨ m.1 + m.2 ≤ 8 * b) (hf : Fixed I q) (h1 : seat q a = 8 * b)
    (h2 : ∀ r, r ≠ a → r < P.regs → seat q r = seat p r)
    (h3 : ∀ l, l < I.base ∨ I.base + I.own ≤ l → l < b ∨ b + n ≤ l → S.wordOf q.view l = S.wordOf p.view l)
    (h4 : ∀ l, b ≤ l → l < b + n → S.wordOf q.view l = 0) (h5 : q.mapped = (8 * b, 8 * n) :: p.mapped) :
    Holds P (R.setArr a (some (List.replicate n 0))) (upd B a b) ((b, n) :: L) q := by
  obtain ⟨hb', hoff⟩ := h.fresh hn hb hd
  have hB : ∀ {c}, c ≠ a → upd B a b c = B c := fun hc => if_neg hc
  have hBa : upd B a b a = b := if_pos rfl
  have old : ∀ {c us}, (R.setArr a (some (List.replicate n 0))).arr c = some us → c ≠ a → R.arr c = some us :=
    fun hc hn => (if_neg hn).symm.trans hc
  refine ⟨hf, arr_words h.words fun l hl w hw => (by cases hl; rw [List.eq_of_mem_replicate hw]; exact word_pos),
    fun r hr => (h2 r (hr.ne hh nofun) hr.1).trans (h.num r hr),
    fun m hm => (h2 m (hm.ne hh nofun) hm.1).trans (h.msg m hm), fun c us hu hc => ?_, fun c d us vs hu hv hc hd he
        => ?_,
    fun c hc => ?_, List.pairwise_cons.mpr ⟨hoff, h.off⟩, fun c hc => ?_, fun hn => ?_,
    h.places.same rfl (fun c us l h6 h7 => old h7 fun he => ?_)
      fun c us l h6 _ => h3 l (P.cells c l h6).2.2.2 (.inl (Nat.lt_of_lt_of_le (P.cells c l h6).2.2.1 hb'))⟩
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
    · have hcc := h.cell c us hu (old hc hca)
      refine ⟨hcc.is, hcc.size, ?_, ?_, ?_, fun i w hi => ?_⟩
      · rw [h2 c hca hcc.is.1, hB hca]; exact hcc.at_
      · rw [h2 _ (hcc.size.ne hh nofun) hcc.size.1]; exact hcc.len
      · rw [hB hca]; exact List.mem_cons_of_mem _ hcc.room
      · have hi' := (List.getElem?_eq_some_iff.mp hi).1
        rw [hB hca, h3 _ (.inr (h.behind hcc.room (Nat.le_add_right _ _))) ?_]
        · exact hcc.words i w hi
        · rcases hoff _ hcc.room with ho | ho <;> dsimp only at ho <;> omega
  · by_cases hca : c = a
    · by_cases hda : d = a
      · rw [hca, hda]
      · rw [hca, hBa, hB hda] at he
        rcases hoff _ (h.cell d vs hv (old hd hda)).room with ho | ho <;> dsimp only at ho
        · omega
        · have := (h.rooms _ (h.cell d vs hv (old hd hda)).room).1
          dsimp only at this; omega
    · by_cases hda : d = a
      · rw [hda, hBa, hB hca] at he
        rcases hoff _ (h.cell c us hu (old hc hca)).room with ho | ho <;> dsimp only at ho
        · omega
        · have := (h.rooms _ (h.cell c us hu (old hc hca)).room).1
          dsimp only at this; omega
      · rw [hB hca, hB hda] at he
        exact h.apart c d us vs hu hv (old hc hca) (old hd hda) he
  · rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨a, _, hh.bare, setArr_arr _ _ _, by rw [hBa, List.length_replicate]⟩
    · obtain ⟨d, us, h0, h6, h7⟩ := h.live c hc
      have hda : d ≠ a := fun he => by rw [he, ha] at h6; cases h6
      exact ⟨d, us, h0, (if_neg hda).trans h6, by rw [hB hda]; exact h7⟩
  · rw [h5]
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨hn, hb', hm, List.mem_cons_self⟩
    · obtain ⟨h6, h7, h8, h9⟩ := h.rooms c hc
      exact ⟨h6, h7, h8, List.mem_cons_of_mem _ h9⟩
  · obtain ⟨k, h6, h7⟩ := h.own hn
    exact ⟨k, h6, by rw [h5]; exact List.mem_cons_of_mem _ h7⟩
  · rw [he, hh.bare] at h6
    cases h6

end Gabbro.Core.Lang.M0a.OnS
