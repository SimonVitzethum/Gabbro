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

theorem took_words {w : Option Nat} (h : R.Words) (hw : ∀ v ∈ w, v < wordBound) : (R.took l n w).Words := by
  refine ⟨h.num, fun a ws ha v hv => ?_, h.msg⟩
  cases w with
  | none => exact h.arr a ws ha v hv
  | some x =>
    replace ha : upd R.arr l (some [x]) a = some ws := ha
    rw [upd] at ha
    split at ha
    · cases ha
      rw [List.mem_singleton.mp hv]
      exact hw x rfl
    · exact h.arr a ws ha v hv

theorem gave_words {w : Option Nat} (h : R.Words) : (R.gave l w).Words := by
  refine ⟨h.num, fun a ws ha v hv => ?_, h.msg⟩
  cases w with
  | none => exact h.arr a ws ha v hv
  | some x =>
    replace ha : upd R.arr l none a = some ws := ha
    rw [upd] at ha
    split at ha
    · cases ha
    · exact h.arr a ws ha v hv

/-- What the registers `V` say of the place of lock `l`, if they name it, is right for `q`; and they name none where the
    lock has no place the lines name. -/
structure PlaceAt (I : Img) (R V : Regs) (q : Pt) (l : Nat) : Prop where
  word : ∀ ws x, V.arr l = some ws → I.cell l = some x → V.mine l ≠ none ∧ ∃ w, ws = [w] ∧ S.wordOf q.view x = w
  known : V.mine l ≠ none → l ≠ 0 → ∃ x, I.cell l = some x
  named : I.cell l ≠ none → V.arr l ≠ none → V.key l = true
  bare : I.cell l = none → V.arr l = R.arr l

/-- The registers and rooms of the lines, where a step of the templates touched only what they use for a lock, and the
    lines know more or less of that lock alone. -/
theorem Cast.On.holds {V : Regs} {q : Pt} (O : Z.Ok img os hw W) (hc : Z.mem c)
    (hT : Z.Tends os c L p σ) (hK : Z.Keeps W c J R.mine σ) (hr : Holds (Z.plan c) R B L p)
    (hreg : ∀ g, scratch g = false → q.reg g = p.reg g)
    (hs : ∀ b, σ.own b → ¬ Z.Uses W c l (R.mine l) σ b → ¬ W.keeps l b → q.view b = σ.val b) (hm : q.mapped = p.mapped)
    (hV : V.Words) (hn : V.num = R.num) (hg : V.msg = R.msg)
    (ho : ∀ a, a ≠ l → V.arr a = R.arr a ∧ V.mine a = R.mine a ∧ V.key a = R.key a)
    (hl : PlaceAt (Z.img c) R V q l) : Holds (Z.plan c) V B L q := by
  obtain ⟨r, hr1, hr2⟩ := hT.rooms
  have hsee : ∀ b, σ.own b → ¬ Z.Uses W c l (R.mine l) σ b → ¬ W.keeps l b → q.view b = p.view b :=
    fun b h1 h2 h3 => (hs b h1 h2 h3).trans (hT.val b h1)
  refine hr.turned hreg (fun w h4 h5 => ?_) (fun q' hc' w h4 h5 => ?_) hm hV hn hg (fun a h1 => ?_)
    ⟨fun a ws x h1 h2 => ?_, fun a h1 h2 => ?_, fun a h1 h2 => ?_⟩
  · refine S.read64_congr fun b h6 h7 => ?_
    have h8 := lands_word h4 h5 ⟨h6, h7⟩
    exact hsee b (hT.own b h8) (fun h9 => (O.latched.uses hc h9).2.2 h8) fun h9 => (O.latched.keeps_still hc h9).2.2 h8
  · obtain ⟨h5', _, h6⟩ := hr2.some_room hc'
    refine S.read64_congr fun b h7 h8 => ?_
    have h9 := h6 b (Nat.le_trans (Nat.mul_le_mul_left 8 h4) h7)
      (Nat.lt_of_lt_of_le h8 (Nat.mul_le_mul_left 8 h5 : 8 * (w + 1) ≤ _))
    have h10 : ¬ Z.Still c b := fun g1 =>
      Nat.not_lt_of_le (Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.le_trans h5' h4)) h7) g1.2.1
    exact hsee b h9 (fun g1 => h10 (O.latched.uses hc g1)) fun g1 => h10 (O.latched.keeps_still hc g1)
  · by_cases h2 : a = l
    · subst h2
      exact hl.bare h1
    · exact (ho a h2).1
  · by_cases h3 : a = l
    · subst h3
      exact hl.word ws x h1 h2
    · obtain ⟨g1, g2, _⟩ := ho a h3
      obtain ⟨h4, w, h5, h6⟩ := hr.places.word a ws x (g1 ▸ h1) h2
      refine ⟨g2 ▸ h4, w, h5, Eq.trans (S.read64_congr fun b h7 h8 => ?_) h6⟩
      obtain ⟨h9, rfl⟩ := O.latched.cells c hc a x h2
      have g3 : W.keeps a b := (O.latched.keeps a b).mpr ⟨h9, h7, h8⟩
      refine hsee b ((hK.keys a).place h4 b g3) (fun g4 => ?_) fun g4 => h3 (W.keeps_one a l b g3 g4)
      exact (O.latched.uses_rests hc g4).2 a g3
  · by_cases h3 : a = l
    · subst h3
      exact hl.known h1 h2
    · exact hr.places.known a ((ho a h3).2.1 ▸ h1) h2
  · by_cases h3 : a = l
    · subst h3
      exact hl.named h1 h2
    · rw [(ho a h3).2.2]
      exact hr.places.named a h1 ((ho a h3).1 ▸ h2)

/-- **The line that takes a lock.** -/
theorem Cast.On.locks (O : Z.Ok img os hw W) {on : (Extra.lock l n).on = true}
    (h : Z.On W os c J ⟨R, B, L, .atom (.more (.lock l n) on) k, K, false⟩ d p σ)
    (hr : Rel (Z.plan c) (Z.memory c) ⟨R, B, L, .atom (.more (.lock l n) on) k, K, false⟩ d p) :
    Case img os hw W (S.Ledger.Safe img os hw W (Z.At W os)) j σ := by
  obtain ⟨t, rfl, hob⟩ := h.knows rfl
  have hc := h.mem
  have A := O.latched
  obtain ⟨hl, rfl, hfree, hord, hgate⟩ := A.locks c hc hob.here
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
  -- what lies in the place now
  obtain ⟨w, hw', hv⟩ : ∃ w : Option Nat, R.Finds l w ∧ ∀ v ∈ w, S.wordOf σ'.val (Z.latch (.cell l)) = v := by
    cases hk : R.key l with
    | false => exact ⟨none, ⟨hk.symm, nofun⟩, nofun⟩
    | true => exact ⟨some (S.wordOf σ'.val (Z.latch (.cell l))), ⟨hk.symm,
        fun v h1 => by cases h1; exact S.wordOf_lt _ _⟩,
      fun v h1 => by cases h1; rfl⟩
  have harr : ∀ ws, (R.took l (W.rank l) w).arr l = some ws → (Z.img c).cell l ≠ none → ∃ v, w = some v ∧ ws = [v] := by
    intro ws h1 h2
    cases w with
    | none => exact absurd hfree (hr.holds.places.word_mine h2 h1)
    | some v => exact ⟨v, rfl, (Option.some.inj ((if_pos rfl).symm.trans h1)).symm⟩
  have hH := Cast.On.holds (V := R.took l (W.rank l) w) (q := ⟨q.at_, q.reg, σ'.t.flags, σ'.val, p.mapped⟩) O hc hT
    h.keeps hr.holds
    (fun g h1 => T.reg g (by rintro rfl; cases h1) (by rintro rfl; cases h1) (by rintro rfl; cases h1))
    (fun b h1 h2 _ => (hs b h1 h2).2) rfl (took_words hr.holds.words hw'.2) rfl rfl
    (fun a h1 => ⟨by cases w <;> first | rfl | exact if_neg h1, if_neg h1, rfl⟩)
    ⟨fun ws x h1 h2 => by
      obtain ⟨v, h3, rfl⟩ := harr ws h1 (by rw [h2]; exact nofun)
      obtain ⟨_, rfl⟩ := A.cells c hc l x h2
      exact ⟨fun h9 => (nomatch (if_pos rfl).symm.trans h9), v, rfl, hv v h3⟩,
      fun _ h1 => Option.ne_none_iff_exists'.mp (A.named c hc l hl h1), fun h1 h2 => by
      obtain ⟨ws, h3⟩ := Option.ne_none_iff_exists'.mp h2
      obtain ⟨v, rfl, _⟩ := harr ws h3 h1
      exact hw'.1.symm, fun h1 => by
      cases w with
      | none => rfl
      | some v =>
        have h0 : l = 0 := Classical.byContradiction fun h0 => A.named c hc l hl h0 h1
        exact nomatch hw'.1.trans (hgate h0)⟩
  have hR := more_rel (n := 10) hr (.more (.lock hfree hord hw'))
    (by rw [lock_image (O.yard c hc)]; rfl) T.at_ hH
  obtain ⟨r, hr1, hr2⟩ := hT.rooms
  have hnot : ∀ y, Z.Has y → y ≠ x → ∀ b, InWord (Z.latch y) b → ¬ InWord m b := fun y hy h1 b h2 h3 =>
    h1 (A.single y x hy hx (hmx ▸ S.Ledger.word_same h2 h3))
  have x1 : Latch.node c l ≠ x := by rintro rfl; rcases hx' with h1 | ⟨_, h1⟩ <;> cases h1
  have x2 : Latch.before c l ≠ x := by rintro rfl; rcases hx' with h1 | ⟨_, h1⟩ <;> cases h1
  have o1 : ∀ b, InWord (Z.latch (.node c l)) b → σ'.own b := fun b hb =>
    hown b (key.own hl b (.inl hb)) (hnot (.node c l) ⟨hc, hl⟩ x1 b hb)
  have o2 : ∀ b, InWord (Z.latch (.before c l)) b → σ'.own b := fun b hb =>
    hown b (key.own hl b (.inr hb)) (hnot (.before c l) ⟨hc, hl⟩ x2 b hb)
  refine Cast.Way.there (.here (.inl hR)) (fun _ => ⟨_, by rw [startsOf_append]; exact List.append_nil _,
      hob.act (.more (.lock hfree hord hw'))⟩) hc
    ⟨hσ.buf, hσ.rip, hσ.reg, rfl, T.words hT.small, fun _ _ => rfl, fun b hb =>
      (hs b (hT.own b hb) fun h1 => (A.uses hc h1).2.2 hb).1, ⟨r, hr1, hr2.owned fun b h1 h2 =>
        (hs b h2 fun h3 => Nat.not_lt_of_le h1 (A.uses hc h3).2.1).1⟩, by rw [hσ.deal, T.deal]; exact hT.due⟩
    (h.keeps.turn O hc (fun b h1 h2 _ => hs b h1 h2) (by rw [hσ.deal, T.deal]; rfl) (fun i h1 => ?_)
      ⟨fun _ b hb => hb.elim (o1 b) (o2 b), nofun,
      fun r h1 => ⟨hl, (Option.some.inj h1).symm, m, e, ?_, hm1, T.is, ?_, ?_⟩,
      fun _ b hb => (hσ.own b).mpr ((T.own b).mpr (.inl hb)), nofun⟩ nofun)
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
  obtain ⟨hheld, ⟨w, hkey⟩, hgate⟩ := A.unlocks c hc hob.here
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
    (hr.holds.fixed.base.trans (congrArg (8 * ·) (A.base c hc l hl).1.symm)) hst (key.place hheld)
    ⟨by rw [w1]; exact fun b hb => key.own hl b (.inl hb), by rw [w1]; exact hm3⟩
    ⟨by rw [w2]; exact fun b hb => key.own hl b (.inr hb), by rw [w2]; exact hn3⟩ (small hm1) (small hn1)
    (fun q T σ' hσ => ?_) σ hT.meets
  have hown : ∀ b, σ.own b → ¬ W.keeps l b → σ'.own b := fun b h1 h2 => (hσ.own b).mpr ((T.own b).mpr (.inr ⟨h2, h1⟩))
  have hs : ∀ b, σ.own b → ¬ Z.Uses W c l (R.mine l) σ b → ¬ W.keeps l b → σ'.own b ∧ σ'.val b = σ.val b :=
    fun b h1 h2 h3 => ⟨hown b h1 h3, (hσ.val b ((hσ.own b).mp (hown b h1 h3))).trans
      (T.val b (by rw [w1]; exact fun h5 => h2 ⟨hl, .inl h5⟩) h1 h3)⟩
  have hq : ∀ b, InWord (Z.latch (.node c l)) b ∨ InWord (Z.latch (.before c l)) b → σ'.own b := fun b hb =>
    hown b (key.own hl b hb) (hb.elim (A.kept (x := .node c l) ⟨hc, hl⟩ nofun · l)
      (A.kept (x := .before c l) ⟨hc, hl⟩ nofun · l))
  have harr : (Z.img c).cell l ≠ none → (R.gave l w).arr l = none := fun h1 => by
    cases w with
    | none =>
      refine Classical.byContradiction fun h2 => ?_
      cases (show R.key l = false from hkey).symm.trans (hr.holds.places.named l h1 h2)
    | some v => exact if_pos rfl
  have hH := Cast.On.holds (V := R.gave l w) (q := ⟨q.at_, q.reg, σ'.t.flags, σ'.val, p.mapped⟩) O hc hT h.keeps
    hr.holds (fun g h1 => T.reg g (by rintro rfl; cases h1) (by rintro rfl; cases h1) (by rintro rfl; cases h1))
    (fun b h1 h2 h3 => (hs b h1 h2 h3).2) rfl (gave_words hr.holds.words) rfl rfl
    (fun a h1 => ⟨by cases w <;> first | rfl | exact if_neg h1, if_neg h1, rfl⟩)
    ⟨fun ws x h1 h2 => (nomatch (harr (by rw [h2]; exact nofun)).symm.trans h1), fun h1 => absurd (if_pos rfl) h1,
      fun h1 h2 => absurd (harr h1) h2, fun h1 => by
      cases w with
      | none => rfl
      | some v =>
        have h0 : l = 0 := Classical.byContradiction fun h0 => A.named c hc l hl h0 h1
        exact nomatch (hgate h0).symm.trans hkey.1⟩
  have hR := more_rel (n := 5) hr (.more (.unlock hheld hkey)) (by rw [unlock_image (O.yard c hc)]; rfl) T.at_ hH
  have hnode : S.wordOf σ'.val (Z.latch (.node c l)) = 8 * e :=
    (S.read64_congr fun b h2 h3 => hσ.val b ((hσ.own b).mp (hq b (.inl ⟨h2, h3⟩)))).trans (w1 ▸ T.node)
  obtain ⟨r, hr1, hr2⟩ := hT.rooms
  refine Cast.Way.there (.here (.inl hR)) (fun _ => ⟨_, by rw [startsOf_append]; exact List.append_nil _,
      hob.act (.more (.unlock hheld hkey))⟩) hc
    ⟨hσ.buf, hσ.rip, hσ.reg, rfl, T.words hT.small, fun _ _ => rfl,
      fun b hb => hown b (hT.own b hb) fun h1 => (A.keeps_still hc h1).2.2 hb,
      ⟨r, hr1, hr2.owned fun b h1 h2 => hown b h2 fun h3 => Nat.not_lt_of_le h1 (A.keeps_still hc h3).2.1⟩,
      by rw [hσ.deal, T.deal]; exact hT.due⟩
    (h.keeps.turn O hc hs (by rw [hσ.deal, T.deal]; rfl) (fun i h1 => ?_) ⟨fun _ b hb => hq b hb,
      fun _ _ => ⟨e, hn1, fun b hb => (hσ.own b).mpr ((T.own b).mpr (.inl hb)), hnode⟩, nofun,
        fun h1 => absurd rfl h1, fun _ => .inl ?_⟩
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
