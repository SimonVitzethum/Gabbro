module

public import Core.Lang.M0a.Proofs.Image.Cast.Enters
public import Core.Lang.M0a.Proofs.Image.Cast.Lines

/-
  The lines that start a context, wait for one, and end one (`Cast.At.spawns`, `Cast.At.joins`, `Cast.At.stops`): each
  is a step of the books, and behind it every context is on the way of its lines. So every place of the program leads
  to one of them (`Cast.At.goes`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref
open Gabbro.Core.S.Ledger (Sites Sight InWord)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {W : Sites} {c e j l n s x b : Nat} {J J' : List Nat}
  {d : Due} {p : Pt} {σ σ' : Sight} {q : S.Ledger.Place} {R V : Regs} {B : Nat → Nat} {L : List (Nat × Nat)} {k : KCode}
  {K : List KCode} {I : Img} {P : Plan I} {M : Nat} {u₀ : Mid}
  {S' : S.Ledger.Walk Tale → Sight → Prop}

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
theorem Cast.At.starter (O : Z.Ok img os hw W) {on : (Extra.spawn s x n).on = true} {N : Nat → Prop} {v : Nat}
    {ev : List Exchange} (h : Z.At W os 0 J ⟨R, B, L, .atom (.more (.spawn s x n) on) k, K, false⟩ .no p σ)
    (hr : Rel (Z.plan 0) (Z.memory 0) ⟨R, B, L, .atom (.more (.spawn s x n) on) k, K, false⟩ .no p)
    (he : Z.Named (R.num x) x) (hN : ∀ b, N b → Z.Lands (R.num x) b)
    (hd : (Atom.more (.spawn s x n) on).Does R ev (R.set s v)) (hv : v < 2 ^ 64) (hq : S.Ledger.Meets σ' q)
    (at_ : q.at_ = p.rip + 13) (reg : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdx → g ≠ .rsi → g ≠ .rdi → g ≠ .r11 →
      cellOf s ≠ .reg g → q.reg g = S.word (p.reg g)) (own : ∀ b, q.own b ↔ ¬ N b ∧ σ.own b)
    (val : ∀ b, ¬ InWord ((Z.yard 0).word ((Z.yard 0).kid x)) b →
      (∀ i, cellOf s = .slot i → ¬ InWord ((Z.yard 0).word i) b) → q.val b = σ.val b)
    (held : S.Ledger.Says (Z.yard 0) q s v) (words : ∀ g, q.reg g < 2 ^ 64)
    (due : q.deal.due = σ.deal.due) (keeps : Z.Keeps W 0 J' R.mine σ')
      (knows : Z.Knows 0 J' ⟨R.set s v, B, L, k, K, false⟩)
    (hS : ∀ {q}, Rel (Z.plan 0) (Z.memory 0) ⟨R.set s v, B, L, k, K, false⟩ .no q →
      Z.Fed os W S' 0 ⟨R.set s v, B, L, k, K, false⟩ .no q) :
    S' ⟨⟨0, J', ⟨R.set s v, B, L, k, K, false⟩, .no⟩, j⟩ σ' := by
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
  have hpl : ∀ a x, (Z.img 0).cell a = some x → R.mine a ≠ none → S.wordOf σ'.val x = S.wordOf p.view x := by
    intro a x h1 h2
    obtain ⟨h3, rfl⟩ := O.latched.cells 0 O.main a x h1
    refine S.read64_congr fun b h4 h5 => ?_
    have h6 : W.keeps a b := (O.latched.keeps a b).mpr ⟨h3, h4, h5⟩
    exact hsee b ((h.keeps.keys a).place h2 b h6) (fun h7 => (O.sheds_rests he.mem he.other h7).2 a h6)
      fun i h7 h8 => (O.latched.keeps_still O.main h6).2.2 (hslot i b h7 h8)
  have hH' : Holds (Z.plan 0) (R.set s v) B L ⟨q.at_, q.reg, σ'.t.flags, σ'.val, p.mapped⟩ := by
    refine hH.wrote hs hv (fun g h1 h2 => ?_) (fun g h1 => ?_) (fun i h1 => ?_) (fun l h1 h2 h3 => ?_)
      (fun c hc l h1 h2 => ?_) hpl rfl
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
        (fun h10 => Nat.not_lt_of_le h9 (O.sheds he.mem he.other h10).2.1)
        fun i h10 h11 => Nat.not_lt_of_le h9 (O.lands O.main (hslot i b h10 h11))
  have hR := more_rel (n := 13) hr hd (by rw [spawn_image (O.yard 0 O.main)]; rfl) at_ hH'
  refine hS hR .refl ⟨O.main, ⟨hq.buf, hq.rip, hq.reg, rfl, words, fun _ _ => rfl, hmine,
    ⟨r, hr1, hr2.owned fun b h1 h2 => (hq.own b).mpr ((own b).mpr ⟨fun h3 => ?_, h2⟩)⟩, ?_⟩, keeps, knows⟩
  · exact Nat.not_lt_of_le h1 (O.sheds he.mem he.other (.inr (hN b h3))).2.1
  · rw [hq.deal, due]
    exact hT.due

theorem word_small8 {m : Nat} (h : m + 2 ^ 28 ≤ 2 ^ 61) : 8 * m < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.two_pow_pos 28)) h)
    (Nat.succ_pos 7)) (Nat.le_of_eq (by rw [show 8 = 2 ^ 3 from rfl, ← Nat.pow_add]))

/-- **The line that starts a context.** -/
theorem Cast.At.spawns (N : S.Ledger.Kind img os hw W (Z.trail img os W) S') (O : Z.Ok img os hw W) {on : (Extra.spawn s x n).on = true}
    (h : Z.At W os c J ⟨R, B, L, .atom (.more (.spawn s x n) on) k, K, false⟩ d p σ)
    (hu : Relation.ReflTransGen Hush u₀ ⟨R, B, L, .atom (.more (.spawn s x n) on) k, K, false⟩)
    (hr : Rel (Z.plan c) (Z.memory c) ⟨R, B, L, .atom (.more (.spawn s x n) on) k, K, false⟩ d p)
    (hS : ∀ {V ev q}, (Atom.more (.spawn s x n) on).Does R ev V → Rel (Z.plan c) (Z.memory c) ⟨V, B, L, k, K, false⟩ .no q →
      Z.Fed os W S' c ⟨V, B, L, k, K, false⟩ .no q)
    (hE : ∀ e, Z.mem e → e ≠ 0 → ∀ {p}, Z.Way e (Mid.first (Z.tree e) (Z.regs e)) (.first (Z.img e).marked) p →
      Z.Fed os W S' e (Mid.first (Z.tree e) (Z.regs e)) (.first (Z.img e).marked) p) :
    Z.Goes img os hw W S' ⟨c, J, u₀, d⟩ j σ := by
  obtain ⟨t, rfl, hob⟩ := h.knows rfl
  obtain ⟨rfl, hnew, he⟩ := O.spawns c h.mem hob.here
  obtain rfl : d = .no := hr.due
  have hT := h.tends
  have hK := h.keeps.kids rfl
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
  have asks : ∀ {τ : Sight}, S.Ledger.Calling (p.place σ) ((p.place σ).at_ + 5) 3 ((Z.yard 0).entry x) τ →
      Asks img τ none 3 (Z.entry (R.num x)) := fun {τ} h1 =>
    have h2 := hstand 5 _ rfl
    ⟨(congrArg img.code h1.rip).trans h2.1, (congrArg img.ann h1.rip).trans h2.2, h1.num, h1.arg.trans he.entry⟩
  have keeps : ∀ {R' : Regs} {J' : List Nat}, (Z.trail img os W).Keeps (Z.yard 0) s x
      ⟨0, J', ⟨R', B, L, k, K, false⟩, .no⟩ := fun {R' J'} =>
    ⟨.inr ⟨rfl, rfl, _, he.mem, he.other, congrArg (8 * ·) hkid⟩, fun i hi => .inl ⟨_, .refl, rfl, _,
      congrArg (8 * ·) (hword i), _, List.mem_cons_self, Nat.le_add_right _ _, Nat.add_lt_add_left (hs.placed i hi) _⟩⟩
  refine S.Ledger.Next.spawnI N (G := Z.trail img os W) (k := (⟨⟨0, _, _, _⟩, j⟩ : S.Ledger.Walk Tale))
    (g₁ := ⟨0, startsOf t ++ [R.num x], ⟨R.set s 1, B, L, k, K, false⟩, .no⟩)
    (g₀ := ⟨0, startsOf t, ⟨R.set s 0, B, L, k, K, false⟩, .no⟩)
    (y := Z.yard 0) (p := p.place σ) (Z.Lands (R.num x)) (fun _ _ => True)
    (by rw [S.Ledger.Low, O.base]; exact hlow.1) O.host.serves hstand (hr.holds.fixed.base.trans
        (congrArg (8 * ·) O.base.symm))
    (by rw [he.entry]; exact O.short _ he.mem) (by rw [he.stack]; exact word_small8 (O.low _ he.mem).1) he.few
    (fun i hi => ⟨Nat.lt_of_lt_of_le (hs.placed i hi) hlow.2, ?_, fun b hb => ?_⟩) (fun b hb => (hfresh b hb).1)
    (fun b hb => ?_) keeps keeps (fun r q hq σ' hσ => ?_) (fun q hq σ' hσ => ?_) (fun j q hj hq σ₀ σ' h₀ hn hσ => ?_)
    (fun σ₀ σ' h₀ h1 => ⟨_, hu, .started he.mem he.other hnew (asks h₀) h1,
      by rw [Unhurried, h₀.stand]; exact fun i => h.keeps.stands i⟩)
    (fun σ₀ σ' h₀ h1 => ⟨_, hu, .refused he.mem he.other hnew (asks h₀) h1,
      by rw [Unhurried, h₀.stand]; exact fun i => h.keeps.stands i⟩) σ hT.meets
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
    have hdeal : σ'.deal = σ.deal.started r ⟨((Z.yard 0).entry x, 0), fun _ _ => True⟩ := hσ.deal.trans hq.deal
    have hnum : S.wordOf σ'.val (Z.kid (R.num x)) = r := by
      refine Eq.trans (S.read64_congr fun b h1 h2 => hσ.val b ?_) ((congrArg (S.wordOf q.val) hkid).symm.trans hq.kid)
      exact (hq.own b).mpr ⟨O.kid_lands he.mem he.other ⟨h1, h2⟩, hK.own _ he.mem he.other b ⟨h1, h2⟩⟩
    have hstay : ∀ l b, W.keeps l b → σ.own b → σ'.own b := fun l b h1 h2 =>
      (hσ.own b).mpr ((hq.own b).mpr ⟨fun h3 => (O.sheds_rests he.mem he.other (.inr h3)).2 l h1, h2⟩)
    refine h.starter O hr he (N := Z.Lands (R.num x)) (v := 1) (J' := startsOf t ++ [R.num x])
      (fun _ => id) (.more .started) (S.Ledger.small_word (by decide)) hσ hq.at_ hq.reg hq.own hq.val hq.held hq.words
      (by rw [hq.deal]; rfl) (h.keeps.grown ⟨fun f h1 h2 b h3 => ?_, fun f h1 h2 h3 b h4 => ?_, fun f h1 => ?_⟩ hstay
        (hσ.stand.trans hq.stand))
      (fun _ => ⟨_, startsOf_append .., hob.act (.more .started)⟩) (hS (.more .started))
    · by_cases h4 : f = R.num x
      · subst h4
        exact (hσ.own b).mpr ((hq.own b).mpr ⟨O.kid_lands h1 h2 h3, hK.own _ h1 h2 b h3⟩)
      · exact (hsee h1 h2 h4 b (.inl h3) (hK.own f h1 h2 b h3)).1
    · rw [List.mem_append, not_or] at h3
      obtain ⟨h5, h6⟩ := hK.fresh f h1 h2 h3.1 b h4
      obtain ⟨h7, h8⟩ := hsee h1 h2 (fun h9 => h3.2 (h9 ▸ List.mem_cons_self)) b (.inr h4) h5
      exact ⟨h7, h8.trans h6⟩
    · by_cases h4 : f = R.num x
      · subst h4
        rw [hnum, hdeal]
        exact ⟨he.mem, he.other, hq.small, _, Function.update_self .., congrArg (·, 0) he.entry⟩
      · rw [List.mem_append] at h1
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
    refine h.starter O hr he (N := fun _ => False) (v := 0) (J' := startsOf t)
      (fun _ => False.elim) (.more .notStarted) (Nat.two_pow_pos 64) hσ hq.at_ hq.reg
      (fun b => by rw [hq.own]; exact ⟨fun h1 => ⟨id, h1⟩, And.right⟩) hq.val hq.held hq.words
      (by rw [hq.deal]; rfl) (h.keeps.grown ?_
        (fun _ b _ h1 => (hσ.own b).mpr (by rw [hq.own]; exact h1)) (hσ.stand.trans hq.stand))
      (fun _ => ⟨_, (startsOf_append ..).trans (List.append_nil _), hob.act (.more .notStarted)⟩)
      (hS (.more .notStarted))
    have hown : ∀ b, σ.own b → σ'.own b := fun b h1 => (hσ.own b).mpr (by rw [hq.own]; exact h1)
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
  · refine .born hj ⟨_, he.mem, he.other, asks h₀, hn.trans (congrArg (·, 0) he.entry), rfl⟩
      (O.enters he.mem (hE _ he.mem he.other) ⟨fun _ => hq.stack.trans he.stack, hq.words,
        fun b hb => (hq.own b).mpr hb, fun b hb =>
      (hq.val b hb).trans (hfresh b hb).2, hq.stand, ?_, fun h4 => absurd h4 he.other⟩
      (hq.at_.trans he.entry) σ' hσ)
    rw [hq.deal]
    exact fun _ _ => trivial

end Gabbro.Core.Lang.M0a.OnS
