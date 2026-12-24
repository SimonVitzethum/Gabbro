module

public import Core.Lang.M0a.Proofs.Image.Cast.Takes

/-
  The lines that start a context, wait for one, and end one (`Cast.On.spawns`, `Cast.On.joins`, `Cast.On.stops`): each
  is a step of the books, and behind it every context is on the way of its lines. So every place of the program leads
  to one of them (`Cast.At.case`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref
open Gabbro.Core.S.Ledger (Case Sites Sight InWord)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {W : Sites} {c e j l n s x b : Nat} {J J' : List Nat}
  {d : Due} {p : Pt} {σ σ' : Sight} {q : S.Ledger.Place} {R V : Regs} {B : Nat → Nat} {L : List (Nat × Nat)} {k : KCode}
  {K : List KCode} {I : Img} {P : Plan I} {M : Nat}

/-- The place of the books at which a context is. -/
def Pt.place (p : Pt) (σ : Sight) : S.Ledger.Place :=
  ⟨p.rip, p.reg, (· = σ.t.flags), σ.own, σ.val, σ.stand, σ.clean, σ.alone, σ.deal⟩

theorem Cast.Tends.meets (h : Z.Tends os c L p σ) : S.Ledger.Meets σ (p.place σ) :=
  ⟨h.rip, h.buf, h.reg, rfl, fun _ => Iff.rfl, fun _ _ => rfl, rfl, id, id, rfl⟩

/-- A word the lines of a context use is one of its private memory. -/
theorem lands_word (h1 : (Z.img c).base ≤ l) (h2 : l < (Z.img c).base + (Z.img c).own) (h : InWord l b) :
    Z.Lands c b :=
  ⟨Nat.le_trans (Nat.mul_le_mul_left 8 h1) h.1, Nat.lt_of_lt_of_le h.2 (Nat.mul_le_mul_left 8 h2 : 8 * (l + 1) ≤ _)⟩

/-- Context 0 uses nothing it keeps for another. -/
theorem Cast.Ok.clear (O : Z.Ok img os hw W) (he : Z.mem e) (h0 : e ≠ 0) (h : Z.Lands 0 b) : ¬ Z.Sheds e b :=
  fun h1 => Nat.not_lt_of_le (O.sheds he h0 h1).1 h.2

/-- What context 0 keeps for two others is apart. -/
theorem Cast.Ok.split (O : Z.Ok img os hw W) (hd : Z.mem c) (h0 : c ≠ 0) (he : Z.mem e) (h0' : e ≠ 0) (hn : c ≠ e)
    (h : Z.Sheds c b) : ¬ Z.Sheds e b := fun h' => by
  have cut : ∀ {m n}, m < n → b < 8 * m + 8 → ¬ 8 * n ≤ b := fun {m n} h1 h2 h3 =>
    Nat.not_lt_of_le h3 (Nat.lt_of_lt_of_le h2 (Nat.mul_le_mul_left 8 h1 : 8 * (m + 1) ≤ 8 * n))
  rcases h with h | h <;> rcases h' with h' | h'
  · exact hn ((O.kid c e hd h0 he h0').2 (S.Ledger.word_same h h'))
  · exact cut (O.kid c e hd h0 he h0').1 h.2 h'.1
  · exact cut (O.kid e c he h0' hd h0).1 h'.2 h.1
  · rcases O.apart c e hd he hn with h1 | h1
    · exact Nat.not_lt_of_le (Nat.le_trans (Nat.mul_le_mul_left 8 h1) h'.1) h.2
    · exact Nat.not_lt_of_le (Nat.le_trans (Nat.mul_le_mul_left 8 h1) h.1) h'.2

/-- The word for the number of a thread is not in the private memory of that context. -/
theorem Cast.Ok.kid_lands (O : Z.Ok img os hw W) (he : Z.mem e) (h0 : e ≠ 0) (h : InWord (Z.kid e) b) : ¬ Z.Lands e b :=
  fun h' => Nat.not_lt_of_le h'.1 (Nat.lt_of_lt_of_le h.2
    (Nat.mul_le_mul_left 8 (O.kid e e he h0 he h0).1 : 8 * (Z.kid e + 1) ≤ _))

/-- The instructions of a line of the thin forms, and the lines behind it. -/
theorem more_rel {ev : List Exchange} {y : Extra} {on : y.on = true} {q : Pt}
    (h : Rel P M ⟨R, B, L, .atom (.more y on) k, K, false⟩ d p) (hd : (Atom.more y on).Does R ev V)
    (hc : ((Atom.more y on).image I.size I.ends p.rip).length = n) (hq : q.rip = p.rip + n) (hH : Holds P V B L q) :
    Rel P M ⟨V, B, L, k, K, false⟩ .no q := by
  obtain ⟨_, _, hf, ⟨o, hF, _⟩, _⟩ := h
  dsimp only at hf hF
  obtain ⟨o', ⟨_, rfl, _⟩, ht⟩ := hF.here.typed
  have hs := (stand_app.mp hF.here.stand).2
  rw [hc] at hs
  refine ⟨rfl, rfl, hf.past fun _ h => ⟨fun hl => h.at_ (.atom hd hl), fun hl => h.fin (.atom hd hl)⟩,
    ⟨.no, ?_, trivial⟩, hH⟩
  dsimp only
  rw [hq]
  refine Follow.past (m := .atom (.more y on) k) ⟨hs, ht⟩ ?_ (fun h => h.resolve_left nofun) hF
  show p.rip + n + _ = p.rip + ((Atom.more y on).image I.size I.ends p.rip ++ _).length
  rw [List.length_append, hc, Nat.add_assoc]

theorem spawn_image {y : Yard} {on : (Extra.spawn s x n).on = true} (hy : I.yard = some y) (l : Nat) :
    (Atom.more (.spawn s x n) on).image I.size I.ends l = spawnI y s x l := by
  have h : I.ends.yard = some y := hy
  show I.ends.more _ l = _
  rw [Around.more, h]
  rfl

theorem join_image {y : Yard} {on : (Extra.join x).on = true} (hy : I.yard = some y) (l : Nat) :
    (Atom.more (.join x) on).image I.size I.ends l = joinI y x := by
  have h : I.ends.yard = some y := hy
  show I.ends.more _ l = _
  rw [Around.more, h]
  rfl

/-- The starter behind the instructions of a start: it gave the bytes `N` away, `s` says `v`, and it started `J'`. -/
theorem Cast.On.starter (O : Z.Ok img os hw W) {on : (Extra.spawn s x n).on = true} {N : Nat → Prop} {v : Nat}
    {ev : List Exchange} (h : Z.On os 0 J ⟨R, B, L, .atom (.more (.spawn s x n) on) k, K, false⟩ .no p σ)
    (hr : Rel (Z.plan 0) (Z.memory 0) ⟨R, B, L, .atom (.more (.spawn s x n) on) k, K, false⟩ .no p)
    (he : Z.Named (R.num x) x) (hN : ∀ b, N b → Z.Lands (R.num x) b)
    (hd : (Atom.more (.spawn s x n) on).Does R ev (R.set s v)) (hv : v < 2 ^ 64) (hq : S.Ledger.Meets σ' q)
    (at_ : q.at_ = p.rip + 13) (reg : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdx → g ≠ .rsi → g ≠ .rdi → g ≠ .r11 →
      cellOf s ≠ .reg g → q.reg g = S.word (p.reg g)) (own : ∀ b, q.own b ↔ ¬ N b ∧ σ.own b)
    (val : ∀ b, ¬ InWord ((Z.yard 0).word ((Z.yard 0).kid x)) b →
      (∀ i, cellOf s = .slot i → ¬ InWord ((Z.yard 0).word i) b) → q.val b = σ.val b)
    (held : S.Ledger.Says (Z.yard 0) q s v) (words : ∀ g, q.reg g < 2 ^ 64) (stand : q.stand = σ.stand)
    (due : q.deal.due = σ.deal.due) (kids : Z.Kids J' σ') (knows : Z.Knows 0 J' ⟨R.set s v, B, L, k, K, false⟩) :
    S.Ledger.Safe img os hw W (Z.At os) j σ' := by
  have hT := h.tends
  have hr' := hr
  obtain ⟨_, _, _, ⟨_, hF, _⟩, hH⟩ := hr'
  obtain ⟨_, ⟨_, _, hs, _⟩, _⟩ := hF.here.typed
  dsimp only at hH
  have hword : ∀ i, (Z.yard 0).word i = (Z.img 0).base + i := fun i => congrArg (· + i) O.base
  have hkid : (Z.yard 0).word ((Z.yard 0).kid x) = Z.kid (R.num x) := he.kid
  rw [hkid] at val
  have hslot : ∀ i b, cellOf s = .slot i → InWord ((Z.yard 0).word i) b → Z.Lands 0 b := fun i b h1 h2 => by
    rw [hword] at h2
    exact lands_word (Nat.le_add_right _ _) (Nat.add_lt_add_left (hs.placed i h1) _) h2
  have hsee : ∀ b, σ.own b → ¬ Z.Sheds (R.num x) b → (∀ i, cellOf s = .slot i → ¬ InWord ((Z.yard 0).word i) b) →
      σ'.val b = p.view b := fun b h1 h2 h3 =>
    (hq.val b ((own b).mpr ⟨fun h4 => h2 (.inr (hN b h4)), h1⟩)).trans
      ((val b (fun h4 => h2 (.inl h4)) h3).trans (hT.val b h1))
  have hmine : ∀ b, Z.Lands 0 b → σ'.own b := fun b hb =>
    (hq.own b).mpr ((own b).mpr ⟨fun h4 => O.clear he.mem he.other hb (.inr (hN b h4)), hT.own b hb⟩)
  obtain ⟨r, hr1, hr2⟩ := hT.rooms
  have hH' : Holds (Z.plan 0) (R.set s v) B L ⟨q.at_, q.reg, σ'.t.flags, σ'.val, p.mapped⟩ := by
    refine hH.wrote hs hv (fun g h1 h2 => ?_) (fun g h1 => ?_) (fun i h1 => ?_) (fun l h1 h2 h3 => ?_)
      (fun c hc l h1 h2 => ?_) rfl
    · refine (reg g ?_ ?_ ?_ ?_ ?_ ?_ h2).trans (S.Ledger.word_id (hT.small g)) <;> (rintro rfl; cases h1)
    · rw [S.Ledger.Says, h1] at held
      exact held
    · rw [S.Ledger.Says, h1] at held
      refine Eq.trans ?_ held
      rw [hword]
      exact S.read64_congr fun b h2 h3 => hq.val b ((hq.own b).mp
        (hmine b (lands_word (Nat.le_add_right _ _) (Nat.add_lt_add_left (hs.placed i h1) _) ⟨h2, h3⟩)))
    · refine S.read64_congr fun b h4 h5 => ?_
      have h6 := lands_word h1 h2 ⟨h4, h5⟩
      exact hsee b (hT.own b h6) (O.clear he.mem he.other h6) fun i h7 h8 =>
        h3 i h7 ((S.Ledger.word_same ⟨h4, h5⟩ h8).trans (hword i))
    · refine S.read64_congr fun b h4 h5 => ?_
      obtain ⟨h6, _, h7⟩ := hr2.some_room hc
      have h8 : 8 * c.1 ≤ b := Nat.le_trans (Nat.mul_le_mul_left 8 h1) h4
      have h9 : 8 * Z.top ≤ b := Nat.le_trans (Nat.mul_le_mul_left 8 h6) h8
      exact hsee b (h7 b h8 (Nat.lt_of_lt_of_le h5 (Nat.mul_le_mul_left 8 h2 : 8 * (l + 1) ≤ _)))
        (fun h10 => Nat.not_lt_of_le h9 (O.sheds he.mem he.other h10).2)
        fun i h10 h11 => Nat.not_lt_of_le h9 (O.lands O.main (hslot i b h10 h11))
  have hR := more_rel (n := 13) hr hd (by rw [spawn_image (O.yard 0 O.main)]; rfl) at_ hH'
  refine Cast.Way.there (.here hR) knows O.main ⟨hq.buf, hq.rip, hq.reg, rfl, words, fun _ _ => rfl, hmine,
    ⟨r, hr1, hr2.owned fun b h1 h2 => (hq.own b).mpr ((own b).mpr ⟨fun h3 => ?_, h2⟩)⟩, ?_, ?_⟩ fun _ => kids
  · exact Nat.not_lt_of_le h1 (O.sheds he.mem he.other (.inr (hN b h3))).2
  · rw [hq.stand, stand]
    exact hT.stand
  · rw [hq.deal, due]
    exact hT.due

theorem word_small8 {m : Nat} (h : m + 2 ^ 28 ≤ 2 ^ 61) : 8 * m < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.two_pow_pos 28)) h)
    (Nat.succ_pos 7)) (Nat.le_of_eq (by rw [show 8 = 2 ^ 3 from rfl, ← Nat.pow_add]))

/-- **The line that starts a context.** -/
theorem Cast.On.spawns (O : Z.Ok img os hw W) {on : (Extra.spawn s x n).on = true}
    (h : Z.On os c J ⟨R, B, L, .atom (.more (.spawn s x n) on) k, K, false⟩ d p σ)
    (hr : Rel (Z.plan c) (Z.memory c) ⟨R, B, L, .atom (.more (.spawn s x n) on) k, K, false⟩ d p) :
    Case img os hw W (S.Ledger.Safe img os hw W (Z.At os)) j σ := by
  obtain ⟨t, rfl, hob⟩ := h.knows rfl
  obtain ⟨rfl, hnew, he⟩ := O.spawns c h.mem hob.here
  obtain rfl : d = .no := hr.due
  have hT := h.tends
  have hK := h.kids rfl
  obtain ⟨_, hF, _⟩ := hr.at_
  obtain ⟨_, ⟨_, _, hs, _⟩, _⟩ := hF.here.typed
  have hstand : S.Ledger.Holds img p.rip (spawnI (Z.yard 0) s x p.rip) := by
    rw [← spawn_image (I := Z.img 0) (on := on) (O.yard 0 O.main)]
    exact stand_ledger (O.code 0 O.main) (stand_app.mp hF.here.stand).1
  have hlow := O.low 0 O.main
  have hword : ∀ i, (Z.yard 0).word i = (Z.img 0).base + i := fun i => congrArg (· + i) O.base
  have hkid : (Z.yard 0).word ((Z.yard 0).kid x) = Z.kid (R.num x) := he.kid
  have hslot : ∀ i b, cellOf s = .slot i → InWord ((Z.yard 0).word i) b → Z.Lands 0 b := fun i b h1 h2 => by
    rw [hword] at h2
    exact lands_word (Nat.le_add_right _ _) (Nat.add_lt_add_left (hs.placed i h1) _) h2
  have hfresh := hK.fresh _ he.mem he.other hnew
  have hout : ∀ i b, cellOf s = .slot i → InWord ((Z.yard 0).word i) b → ∀ {f}, Z.mem f → f ≠ 0 → ¬ Z.Sheds f b :=
    fun i b h1 h2 _ h3 h4 => O.clear h3 h4 (hslot i b h1 h2)
  refine S.Ledger.Next.spawnI (y := Z.yard 0) (p := p.place σ) (Z.Lands (R.num x)) (fun _ _ => True)
    (by rw [S.Ledger.Low, O.base]; exact hlow.1) O.host.serves hstand (hr.holds.fixed.base.trans
        (congrArg (8 * ·) O.base.symm))
    (by rw [he.entry]; exact O.short _ he.mem) (by rw [he.stack]; exact word_small8 (O.low _ he.mem).1) he.few
    (fun i hi => ⟨Nat.lt_of_lt_of_le (hs.placed i hi) hlow.2, ?_, fun b hb => ?_⟩) (fun b hb => (hfresh b hb).1)
    (fun b hb => ?_) (fun r q hq σ' hσ => ?_) (fun q hq σ' hσ => ?_) (fun j q hq σ' hσ => ?_) σ hT.meets
  · rintro rfl
    refine hout _ (8 * Z.kid (R.num x)) hi ?_ he.mem he.other (.inl ?_)
    · rw [hkid]
      exact ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.succ_pos 7)⟩
    · exact ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.succ_pos 7)⟩
  · exact ⟨fun h1 => hout i b hi hb he.mem he.other (.inr h1), hT.own b (hslot i b hi hb)⟩
  · rw [hkid] at hb
    exact ⟨O.kid_lands he.mem he.other hb, hK.own _ he.mem he.other b hb⟩
  · have hval := hq.val
    rw [hkid] at hval
    have hsee : ∀ {f}, Z.mem f → f ≠ 0 → f ≠ R.num x → ∀ b, Z.Sheds f b → σ.own b → σ'.own b ∧ σ'.val b = σ.val b :=
      fun {f} h1 h2 h3 b h4 h5 => by
        have h6 := O.split h1 h2 he.mem he.other h3 h4
        have h7 := (hq.own b).mpr ⟨fun h7 => h6 (.inr h7), h5⟩
        exact ⟨(hσ.own b).mpr h7, (hσ.val b h7).trans (hval b (fun h8 => h6 (.inl h8)) fun i h8 h9 =>
          hout i b h8 h9 h1 h2 h4)⟩
    have hdeal : σ'.deal = σ.deal.started r ⟨(Z.yard 0).entry x, fun _ _ => True⟩ := hσ.deal.trans hq.deal
    have hnum : S.wordOf σ'.val (Z.kid (R.num x)) = r := by
      refine Eq.trans (S.read64_congr fun b h1 h2 => hσ.val b ?_) ((congrArg (S.wordOf q.val) hkid).symm.trans hq.kid)
      exact (hq.own b).mpr ⟨O.kid_lands he.mem he.other ⟨h1, h2⟩, hK.own _ he.mem he.other b ⟨h1, h2⟩⟩
    refine h.starter O hr he (N := Z.Lands (R.num x)) (v := 1) (J' := startsOf (t ++ [.start (R.num x) true]))
      (fun _ => id) (.more .started) (S.Ledger.small_word (by decide)) hσ hq.at_ hq.reg hq.own hq.val hq.held hq.words
      hq.stand (by rw [hq.deal]; rfl) ⟨fun f h1 h2 b h3 => ?_, fun f h1 h2 h3 b h4 => ?_, fun f h1 => ?_⟩
      fun _ => ⟨_, rfl, hob.act (.more .started)⟩
    · by_cases h4 : f = R.num x
      · subst h4
        exact (hσ.own b).mpr ((hq.own b).mpr ⟨O.kid_lands h1 h2 h3, hK.own _ h1 h2 b h3⟩)
      · exact (hsee h1 h2 h4 b (.inl h3) (hK.own f h1 h2 b h3)).1
    · rw [startsOf_append, List.mem_append, not_or] at h3
      obtain ⟨h5, h6⟩ := hK.fresh f h1 h2 h3.1 b h4
      obtain ⟨h7, h8⟩ := hsee h1 h2 (fun h9 => h3.2 (h9 ▸ List.mem_cons_self)) b (.inr h4) h5
      exact ⟨h7, h8.trans h6⟩
    · by_cases h4 : f = R.num x
      · subst h4
        rw [hnum, hdeal]
        exact ⟨he.mem, he.other, hq.small, _, Function.update_self .., he.entry⟩
      · rw [startsOf_append, List.mem_append] at h1
        obtain ⟨h2, h3, h5, h6⟩ := hK.runs f (h1.resolve_right fun h9 => h4 (List.mem_singleton.mp h9))
        have h7 : S.wordOf σ'.val (Z.kid f) = S.wordOf σ.val (Z.kid f) := S.read64_congr fun b c1 c2 =>
          (hsee h2 h3 h4 b (.inl ⟨c1, c2⟩) (hK.own f h2 h3 b ⟨c1, c2⟩)).2
        refine ⟨h2, h3, h7 ▸ h5, ?_⟩
        rw [h7, hdeal]
        obtain ⟨K', h8, h9⟩ := h6
        refine ⟨K', (Function.update_of_ne (fun h10 => ?_) _ _).trans h8, h9⟩
        have h11 : σ.deal.kids r = none := hq.fresh
        rw [← h10, h8] at h11
        cases h11
  · have hval := hq.val
    rw [hkid] at hval
    refine h.starter O hr he (N := fun _ => False) (v := 0) (J' := startsOf (t ++ [.start (R.num x) false]))
      (fun _ => False.elim) (.more .notStarted) (Nat.two_pow_pos 64) hσ hq.at_ hq.reg
      (fun b => by rw [hq.own]; exact ⟨fun h1 => ⟨id, h1⟩, And.right⟩) hq.val hq.held hq.words
      hq.stand (by rw [hq.deal]; rfl) ?_ fun _ => ⟨_, rfl, hob.act (.more .notStarted)⟩
    have hown : ∀ b, σ.own b → σ'.own b := fun b h1 => (hσ.own b).mpr (by rw [hq.own]; exact h1)
    rw [startsOf_append, show startsOf [.start (R.num x) false] = [] from rfl, List.append_nil]
    have hsee : ∀ {f}, Z.mem f → f ≠ 0 → ∀ b, Z.Sheds f b → σ.own b → ¬ InWord (Z.kid (R.num x)) b →
        σ'.val b = σ.val b := fun {f} h1 h2 b h4 h5 h6 =>
      (hσ.val b ((hσ.own b).mp (hown b h5))).trans (hval b h6 fun i h8 h9 => hout i b h8 h9 h1 h2 h4)
    refine ⟨fun f h1 h2 b h3 => hown b (hK.own f h1 h2 b h3), fun f h1 h2 h3 b h4 => ?_, fun f h1 => ?_⟩
    · obtain ⟨h5, h6⟩ := hK.fresh f h1 h2 h3 b h4
      refine ⟨hown b h5, (hsee h1 h2 b (.inr h4) h5 fun h7 => ?_).trans h6⟩
      by_cases h8 : f = R.num x
      · subst h8
        exact O.kid_lands h1 h2 h7 h4
      · exact O.split h1 h2 he.mem he.other h8 (.inr h4) (.inl h7)
    · obtain ⟨h2, h3, h5, h6⟩ := hK.runs f h1
      have h7 : S.wordOf σ'.val (Z.kid f) = S.wordOf σ.val (Z.kid f) := S.read64_congr fun b c1 c2 =>
        hsee h2 h3 b (.inl ⟨c1, c2⟩) (hK.own f h2 h3 b ⟨c1, c2⟩) fun h7 =>
          O.split h2 h3 he.mem he.other (fun h8 => hnew (h8 ▸ h1)) (.inl ⟨c1, c2⟩) (.inl h7)
      rw [h7, hσ.deal, hq.deal]
      exact ⟨h2, h3, h5, h6⟩
  · obtain ⟨d', h1, h2⟩ := O.begins _ he.mem ⟨q.at_, q.reg, σ'.t.flags, fun _ => 0, os.loaded⟩ (hq.at_.trans he.entry)
      (fun _ => hq.stack.trans he.stack) (fun _ => rfl) rfl
    have h3 : d'.rooms [] = [] := by
      cases d' with
      | gone b n => exact absurd rfl (h1 b n)
      | _ => rfl
    refine Cast.Way.there (J := []) h2 (fun _ => ⟨[], rfl, fun hl => hl, fun _ => trivial⟩) he.mem
      ⟨hσ.buf, hσ.rip, hσ.reg, rfl, hq.words, fun b hb => ?_, fun b hb => (hσ.own b).mpr ((hq.own b).mpr hb), ?_, ?_,
          ?_⟩
      fun h4 => absurd h4 he.other
    · have h4 := (hq.own b).mp ((hσ.own b).mp hb)
      exact (hσ.val b ((hσ.own b).mp hb)).trans ((hq.val b h4).trans (hfresh b h4).2)
    · show ∃ r, _ ∧ Rooms _ _ _ (d'.rooms []) r
      rw [h3]
      exact ⟨[], rfl, nofun, nofun, nofun, .nil, nofun, nofun, .nil⟩
    · rw [hσ.stand]
      intro l
      rw [hq.stand]
      show (σ.stand l).born = _ ∨ ∃ f, (σ.stand l).born = _
      rcases hT.stand l with h4 | ⟨f, h4⟩
      · exact .inl (congrArg S.Ledger.Stand.born h4)
      · exact .inr ⟨f, congrArg S.Ledger.Stand.born h4⟩
    · rw [hσ.deal, hq.deal]
      exact fun _ _ => trivial

end Gabbro.Core.Lang.M0a.OnS
