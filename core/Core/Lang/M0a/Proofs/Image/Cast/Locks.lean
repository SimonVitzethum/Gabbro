module

public import Core.Lang.M0a.Proofs.Image.Cast.Enters
public import Core.Lang.M0a.Proofs.Image.Cast.Lines

/-
  The lines that take a lock and give it back (`Cast.On.locks`, `Cast.On.unlocks`): each is a step of the books,
  whatever the other contexts do meanwhile, and behind it the context is on the way of its lines again.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref
open Gabbro.Core.S.Ledger (Case Sites Sight InWord)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {W : Sites} {c j l n x : Nat} {J : List Nat}
  {d : Due} {p : Pt} {σ : Sight} {R : Regs} {B : Nat → Nat} {L : List (Nat × Nat)} {k : KCode} {K : List KCode}
  {I : Img} {P : Plan I}

/-- A lock held or not is no matter of the registers and the rooms. -/
theorem Holds.mined {q : Pt} {S : Regs} (h : Holds P R B L q) (h1 : S.num = R.num) (h2 : S.arr = R.arr)
    (h3 : S.msg = R.msg) : Holds P S B L q := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := S
  dsimp only at h1 h2 h3
  subst h1 h2 h3
  exact ⟨h.fixed, ⟨h.words.num, h.words.arr, h.words.msg⟩, h.num, h.msg, h.cell, h.apart, h.live, h.off, h.rooms, h.own⟩

theorem lock_image {y : Yard} {on : (Extra.lock x n).on = true} (hy : I.yard = some y) (l : Nat) :
    (Atom.more (.lock x n) on).image I.size I.ends l = lockI y x n l := by
  have h : I.ends.yard = some y := hy
  show I.ends.more _ l = _
  rw [Around.more, h]
  rfl

theorem unlock_image {y : Yard} {on : (Extra.unlock x).on = true} (hy : I.yard = some y) (l : Nat) :
    (Atom.more (.unlock x) on).image I.size I.ends l = unlockI y x := by
  have h : I.ends.yard = some y := hy
  show I.ends.more _ l = _
  rw [Around.more, h]
  rfl

/-- The registers and rooms of the lines, where a step of the templates touched only what they use for a lock. -/
theorem Cast.On.holds {u : Mid} {h : Option Nat} {q : Pt} (O : Z.Ok img os hw W) (hc : Z.mem c)
    (hT : Z.Tends os c L p σ) (hr : Holds (Z.plan c) R B L p) (hreg : ∀ g, scratch g = false → q.reg g = p.reg g)
    (hs : ∀ b, σ.own b → ¬ Z.Uses W c l h σ b → q.view b = σ.val b) (hm : q.mapped = p.mapped) :
    Holds (Z.plan c) R B L q := by
  obtain ⟨r, hr1, hr2⟩ := hT.rooms
  refine hr.like hreg (fun w h4 h5 => ?_) (fun c hc' w h4 h5 => ?_) hm
  · refine S.read64_congr fun b h6 h7 => ?_
    have h8 := lands_word h4 h5 ⟨h6, h7⟩
    exact (hs b (hT.own b h8) fun h9 => (O.latched.uses hc h9).2.2 h8).trans (hT.val b (hT.own b h8))
  · obtain ⟨h5', _, h6⟩ := hr2.some_room hc'
    refine S.read64_congr fun b h7 h8 => ?_
    have h9 := h6 b (Nat.le_trans (Nat.mul_le_mul_left 8 h4) h7)
      (Nat.lt_of_lt_of_le h8 (Nat.mul_le_mul_left 8 h5 : 8 * (w + 1) ≤ _))
    exact (hs b h9 fun g1 => Nat.not_lt_of_le (Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.le_trans h5' h4)) h7)
      (O.latched.uses hc g1).2.1).trans (hT.val b h9)

/-- **The line that takes a lock.** -/
theorem Cast.On.locks (O : Z.Ok img os hw W) {on : (Extra.lock l n).on = true}
    (h : Z.On W os c J ⟨R, B, L, .atom (.more (.lock l n) on) k, K, false⟩ d p σ)
    (hr : Rel (Z.plan c) (Z.memory c) ⟨R, B, L, .atom (.more (.lock l n) on) k, K, false⟩ d p) :
    Case img os hw W (S.Ledger.Safe img os hw W (Z.At W os)) j σ := by
  obtain ⟨t, rfl, hob⟩ := h.knows rfl
  have hc := h.mem
  have A := O.latched
  obtain ⟨hl, rfl, hfree, hord, hkey⟩ := A.locks c hc hob.here
  obtain rfl : d = .no := hr.due
  have hT := h.tends
  have hk := A.opens c hc l hl
  obtain ⟨_, hF, _⟩ := hr.at_
  have hstand : S.Ledger.Holds img p.rip (lockI (Z.yard c) l (W.rank l) p.rip) := by
    rw [← lock_image (I := Z.img c) (on := on) (O.yard c hc) p.rip]
    exact stand_ledger (O.code c hc) (stand_app.mp hF.here.stand).1
  have w1 := (A.node c hc l hl).2
  have w2 := (A.before c hc l hl).2
  have key := h.keeps.keys l
  obtain ⟨m, hm1, hm2, hm3⟩ := key.free hl hfree
  obtain ⟨x, hx, hmx, hx'⟩ := A.node_is hk hm1
  have hout : ∀ i, R.mine i = none → ∀ a e, σ.stand i ≠ .holds a e := fun i h1 a e h2 => by
    rcases (h.keeps.keys i).out h1 with h3 | ⟨_, f, h3⟩ <;> cases h2.symm.trans h3
  refine S.Ledger.Next.lock (y := Z.yard c) (m := m) (p := p.place σ) (O.seats hc hl) hstand
    ⟨hr.holds.fixed.base.trans (congrArg (8 * ·) (A.base c hc l hl).1.symm), hr.holds.fixed.zero8,
      ⟨by rw [w1]; exact fun b hb => key.own hl b (.inl hb), by rw [w1]; exact hm3⟩,
      by rw [w2]; exact fun b hb => key.own hl b (.inr hb), hmx ▸ (A.under x hx).2.2, hm1, hm2,
      (key.out hfree).resolve_right fun h1 => h1.1 hk, fun i a e h1 => ?_⟩ (fun e q T σ' hσ => ?_) σ hT.meets
  · cases h2 : R.mine i with
    | none => exact absurd h1 (hout i h2 a e)
    | some r => exact ((h.keeps.keys i).held r h2).2.1 ▸ hord i r h2
  have hown : ∀ b, σ.own b → ¬ InWord m b → σ'.own b := fun b h1 h2 => (hσ.own b).mpr ((T.own b).mpr (.inr ⟨h2, h1⟩))
  have hs : ∀ b, σ.own b → ¬ Z.Uses W c l (R.mine l) σ b → σ'.own b ∧ σ'.val b = σ.val b := fun b h1 h2 => by
    have h3 : ¬ InWord m b := fun h3 => h2 ⟨hl, .inr (.inr ⟨hfree, m, hm1, hm3, h3⟩)⟩
    have h4 := hown b h1 h3
    exact ⟨h4, (hσ.val b ((hσ.own b).mp h4)).trans
      (T.val b h3 (by rw [w2]; exact fun h5 => h2 ⟨hl, .inr (.inl h5)⟩) h1)⟩
  have hu : ∀ b, Z.Still c b ∨ ¬ Z.Uses W c l (R.mine l) σ b := fun b =>
    (Classical.em _).imp_left (A.uses hc)
  have hH := Cast.On.holds (u := ⟨R, B, L, k, K, false⟩) (q := ⟨q.at_, q.reg, σ'.t.flags, σ'.val, p.mapped⟩) O hc hT
    hr.holds (fun g h1 => T.reg g (by rintro rfl; cases h1) (by rintro rfl; cases h1) (by rintro rfl; cases h1))
    (fun b h1 h2 => (hs b h1 h2).2) rfl
  have hR := more_rel (n := 10) hr (.more (.lock (w := none) hfree hord ⟨hkey.symm, nofun⟩))
    (by rw [lock_image (O.yard c hc)]; rfl) T.at_ (hH.mined rfl rfl rfl)
  obtain ⟨r, hr1, hr2⟩ := hT.rooms
  have hnot : ∀ y, Z.Has y → y ≠ x → ∀ b, InWord (Z.latch y) b → ¬ InWord m b := fun y hy h1 b h2 h3 =>
    h1 (A.single y x hy hx (hmx ▸ S.Ledger.word_same h2 h3))
  have x1 : Latch.node c l ≠ x := by rintro rfl; rcases hx' with h1 | ⟨_, h1⟩ <;> cases h1
  have x2 : Latch.before c l ≠ x := by rintro rfl; rcases hx' with h1 | ⟨_, h1⟩ <;> cases h1
  have o1 : ∀ b, InWord (Z.latch (.node c l)) b → σ'.own b := fun b hb =>
    hown b (key.own hl b (.inl hb)) (hnot (.node c l) ⟨hc, hl⟩ x1 b hb)
  have o2 : ∀ b, InWord (Z.latch (.before c l)) b → σ'.own b := fun b hb =>
    hown b (key.own hl b (.inr hb)) (hnot (.before c l) ⟨hc, hl⟩ x2 b hb)
  refine Cast.Way.there (.here hR) (fun _ => ⟨_, by rw [startsOf_append]; exact List.append_nil _,
      hob.act (.more (.lock (w := none) hfree hord ⟨hkey.symm, nofun⟩))⟩) hc
    ⟨hσ.buf, hσ.rip, hσ.reg, rfl, T.words hT.small, fun _ _ => rfl, fun b hb =>
      (hs b (hT.own b hb) fun h1 => (A.uses hc h1).2.2 hb).1, ⟨r, hr1, hr2.owned fun b h1 h2 =>
        (hs b h2 fun h3 => Nat.not_lt_of_le h1 (A.uses hc h3).2.1).1⟩, by rw [hσ.deal, T.deal]; exact hT.due⟩
    (h.keeps.turn O hc hs (by rw [hσ.deal, T.deal]; rfl) (fun i h1 => ?_) ⟨fun _ b hb => hb.elim (o1 b) (o2 b), nofun,
      fun r h1 => ⟨hl, (Option.some.inj h1).symm, m, e, ?_, hm1, T.is, ?_, ?_⟩, nofun⟩ nofun)
  · rw [hσ.stand, T.stand]
    exact Function.update_of_ne h1 _ _
  · rw [hσ.stand, T.stand]
    exact Function.update_self ..
  · refine (S.read64_congr fun b h2 h3 => ?_).trans hm3
    refine (hσ.val b ((hσ.own b).mp (o1 b ⟨h2, h3⟩))).trans (T.val b (hnot (.node c l) ⟨hc, hl⟩ x1 b ⟨h2, h3⟩)
      (fun h4 => ?_) (key.own hl b (.inl ⟨h2, h3⟩)))
    rw [w2] at h4
    cases A.single (.node c l) (.before c l) ⟨hc, hl⟩ ⟨hc, hl⟩ (S.Ledger.word_same ⟨h2, h3⟩ h4)
  · exact (S.read64_congr fun b h2 h3 => hσ.val b ((hσ.own b).mp (o2 b ⟨h2, h3⟩))).trans (w2 ▸ T.before)

/-- **The line that gives a lock back.** -/
theorem Cast.On.unlocks (O : Z.Ok img os hw W) {on : (Extra.unlock l).on = true}
    (h : Z.On W os c J ⟨R, B, L, .atom (.more (.unlock l) on) k, K, false⟩ d p σ)
    (hr : Rel (Z.plan c) (Z.memory c) ⟨R, B, L, .atom (.more (.unlock l) on) k, K, false⟩ d p) :
    Case img os hw W (S.Ledger.Safe img os hw W (Z.At W os)) j σ := by
  obtain ⟨t, rfl, hob⟩ := h.knows rfl
  have hc := h.mem
  have A := O.latched
  obtain ⟨hheld, hkey⟩ := A.unlocks c hc hob.here
  obtain rfl : d = .no := hr.due
  have hT := h.tends
  have key := h.keeps.keys l
  obtain ⟨r, hr'⟩ := Option.ne_none_iff_exists'.mp hheld
  obtain ⟨hl, _, m, e, hst, hm1, hn1, hm3, hn3⟩ := key.held r hr'
  have hk := A.opens c hc l hl
  obtain ⟨_, hF, _⟩ := hr.at_
  have hstand : S.Ledger.Holds img p.rip (unlockI (Z.yard c) l) := by
    rw [← unlock_image (I := Z.img c) (on := on) (O.yard c hc) p.rip]
    exact stand_ledger (O.code c hc) (stand_app.mp hF.here.stand).1
  have w1 := (A.node c hc l hl).2
  have w2 := (A.before c hc l hl).2
  have small : ∀ {i}, W.node l i → 8 * i < 2 ^ 64 := fun h1 => by
    obtain ⟨x, hx, rfl, _⟩ := A.node_is hk h1
    exact (A.under x hx).2.2
  refine S.Ledger.Next.unlock (y := Z.yard c) (m := m) (n := e) (p := p.place σ) (O.seats hc hl) hstand
    (hr.holds.fixed.base.trans (congrArg (8 * ·) (A.base c hc l hl).1.symm)) hst (fun b h1 => absurd h1 (O.free l b))
    ⟨by rw [w1]; exact fun b hb => key.own hl b (.inl hb), by rw [w1]; exact hm3⟩
    ⟨by rw [w2]; exact fun b hb => key.own hl b (.inr hb), by rw [w2]; exact hn3⟩ (small hm1) (small hn1)
    (fun q T σ' hσ => ?_) σ hT.meets
  have hown : ∀ b, σ.own b → σ'.own b := fun b h1 => (hσ.own b).mpr ((T.own b).mpr (.inr ⟨O.free l b, h1⟩))
  have hs : ∀ b, σ.own b → ¬ Z.Uses W c l (R.mine l) σ b → σ'.own b ∧ σ'.val b = σ.val b := fun b h1 h2 =>
    ⟨hown b h1, (hσ.val b ((hσ.own b).mp (hown b h1))).trans
      (T.val b (by rw [w1]; exact fun h5 => h2 ⟨hl, .inl h5⟩) h1 (O.free l b))⟩
  have hH := Cast.On.holds (u := ⟨R, B, L, k, K, false⟩) (q := ⟨q.at_, q.reg, σ'.t.flags, σ'.val, p.mapped⟩) O hc hT
    hr.holds (fun g h1 => T.reg g (by rintro rfl; cases h1) (by rintro rfl; cases h1) (by rintro rfl; cases h1))
    (fun b h1 h2 => (hs b h1 h2).2) rfl
  have hR := more_rel (n := 5) hr (.more (.unlock (w := none) hheld hkey)) (by rw [unlock_image (O.yard c hc)]; rfl)
    T.at_ (hH.mined rfl rfl rfl)
  have hnode : S.wordOf σ'.val (Z.latch (.node c l)) = 8 * e :=
    (S.read64_congr fun b h2 h3 => hσ.val b ((hσ.own b).mp (hown b (key.own hl b (.inl ⟨h2, h3⟩))))).trans (w1 ▸ T.node)
  obtain ⟨r, hr1, hr2⟩ := hT.rooms
  refine Cast.Way.there (.here hR) (fun _ => ⟨_, by rw [startsOf_append]; exact List.append_nil _,
      hob.act (.more (.unlock (w := none) hheld hkey))⟩) hc
    ⟨hσ.buf, hσ.rip, hσ.reg, rfl, T.words hT.small, fun _ _ => rfl, fun b hb => hown b (hT.own b hb),
      ⟨r, hr1, hr2.owned fun b _ h2 => hown b h2⟩, by rw [hσ.deal, T.deal]; exact hT.due⟩
    (h.keeps.turn O hc hs (by rw [hσ.deal, T.deal]; rfl) (fun i h1 => ?_) ⟨fun _ b hb => hown b (key.own hl b hb),
      fun _ _ => ⟨e, hn1, fun b hb => (hσ.own b).mpr ((T.own b).mpr (.inl hb)), hnode⟩, nofun, fun _ => .inl ?_⟩
      fun h0 _ f h1 h2 h3 h4 => ?_)
  · rw [hσ.stand, T.stand]
    exact Function.update_of_ne h1 _ _
  · rw [hσ.stand, T.stand]
    exact Function.update_self ..
  · subst h0
    have h5 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) (hnode.symm.trans h4)
    have h6 : InWord e (8 * e) := ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.succ_pos 7)⟩
    exact T.fresh _ h6 ((h.keeps.kids rfl).fresh f h1.1 h2 h3 _ (.inr ⟨_, rfl, h1, h5 ▸ h6⟩)).1

end Gabbro.Core.Lang.M0a.OnS
