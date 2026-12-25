module

public import Core.Lang.M0a.Proofs.Image.Cast.Enters
public import Core.Lang.M0a.Proofs.Image.Cast.Lines

/-
  The lines that take a lock and give it back (`Cast.At.locks`, `Cast.At.unlocks`): each is a step of the books,
  whatever the other contexts do meanwhile, and behind it the context is on the way of its lines again.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref
open Gabbro.Core.S.Ledger (Sites Sight InWord)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {W : Sites} {c j l n x : Nat} {J : List Nat}
  {d : Due} {p : Pt} {σ : Sight} {R : Regs} {B : Nat → Nat} {L : List (Nat × Nat)} {k : KCode} {K : List KCode} {u₀
      : Mid}
  {I : Img} {P : Plan I} {S' : S.Ledger.Walk Tale → Sight → Prop}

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

/-- The registers and rooms of the lines, where a step of the templates touched only what a lock keeps, and the lines
    know more or less of that lock alone. -/
theorem Cast.On.holds {V : Regs} {q : Pt} (O : Z.Ok img os hw W) (hc : Z.mem c)
    (hT : Z.Tends os c L p σ) (hK : Z.Keeps W c J R.mine σ) (hr : Holds (Z.plan c) R B L p)
    (hreg : ∀ g, scratch g = false → q.reg g = p.reg g)
    (hs : ∀ b, σ.own b → ¬ W.keeps l b → q.view b = σ.val b) (hm : q.mapped = p.mapped)
    (hV : V.Words) (hn : V.num = R.num) (hg : V.msg = R.msg)
    (ho : ∀ a, a ≠ l → V.arr a = R.arr a ∧ V.mine a = R.mine a ∧ V.key a = R.key a)
    (hl : PlaceAt (Z.img c) R V q l) : Holds (Z.plan c) V B L q := by
  obtain ⟨r, hr1, hr2⟩ := hT.rooms
  have hsee : ∀ b, σ.own b → ¬ W.keeps l b → q.view b = p.view b := fun b h1 h2 => (hs b h1 h2).trans (hT.val b h1)
  refine hr.turned hreg (fun w h4 h5 => ?_) (fun q' hc' w h4 h5 => ?_) hm hV hn hg (fun a h1 => ?_)
    ⟨fun a ws x h1 h2 => ?_, fun a h1 h2 => ?_, fun a h1 h2 => ?_⟩
  · refine S.read64_congr fun b h6 h7 => ?_
    have h8 := lands_word h4 h5 ⟨h6, h7⟩
    exact hsee b (hT.own b h8) fun h9 => (O.latched.keeps_still hc h9).2.2 h8
  · obtain ⟨h5', _, h6⟩ := hr2.some_room hc'
    refine S.read64_congr fun b h7 h8 => ?_
    have h9 := h6 b (Nat.le_trans (Nat.mul_le_mul_left 8 h4) h7)
      (Nat.lt_of_lt_of_le h8 (Nat.mul_le_mul_left 8 h5 : 8 * (w + 1) ≤ _))
    exact hsee b h9 fun g1 => Nat.not_lt_of_le (Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.le_trans h5' h4)) h7)
      (O.latched.keeps_still hc g1).2.1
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
      exact hsee b ((hK.keys a).place h4 b g3) fun g4 => h3 (W.keeps_one a l b g3 g4)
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
theorem Cast.At.locks (N : S.Ledger.Kind img os hw W (Z.trail img os W) S') (O : Z.Ok img os hw W) {on : (Extra.lock l n).on = true}
    (h : Z.At W os c J ⟨R, B, L, .atom (.more (.lock l n) on) k, K, false⟩ d p σ)
    (hu : Relation.ReflTransGen Hush u₀ ⟨R, B, L, .atom (.more (.lock l n) on) k, K, false⟩)
    (hr : Rel (Z.plan c) (Z.memory c) ⟨R, B, L, .atom (.more (.lock l n) on) k, K, false⟩ d p)
    (hS : ∀ {V ev q}, (Atom.more (.lock l n) on).Does R ev V → Rel (Z.plan c) (Z.memory c) ⟨V, B, L, k, K, false⟩ .no q →
      Z.Fed os W S' c ⟨V, B, L, k, K, false⟩ .no q) :
    Z.Goes img os hw W S' ⟨c, J, u₀, d⟩ j σ := by
  obtain ⟨t, rfl, hob⟩ := h.knows rfl
  have hc := h.mem
  have A := O.latched
  obtain ⟨hl, rfl, hfree, hord, hgate, hcell⟩ := A.locks c hc hob.here
  obtain rfl : d = .no := hr.due
  have hT := h.tends
  obtain ⟨_, hF, _⟩ := hr.at_
  have hstand : S.Ledger.Holds img p.rip (lockI (Z.yard c) l (W.rank l) p.rip) := by
    rw [← lock_image (I := Z.img c) (on := on) (O.yard c hc) p.rip]
    exact stand_ledger (O.code c hc) (stand_app.mp hF.here.stand).1
  refine S.Ledger.Next.lock N (k := (⟨⟨_, _, _, _⟩, j⟩ : S.Ledger.Walk Tale)) (y := Z.yard c) (p := p.place σ) (O.seats
      hc hl) hstand
    ⟨(h.keeps.keys l).out hfree, fun i => (h.keeps.stands i (P := False)).resolve_left id, fun i h1 => ?_⟩ (fun a q ha hst T σ₀ σ' hσ₀ hσ => ?_) σ hT.meets
  · cases h2 : R.mine i with
    | none => cases ((h.keeps.keys i).out h2).symm.trans h1
    | some r => exact ((h.keeps.keys i).held r h2).2.1 ▸ hord i r h2
  have hown : ∀ b, σ.own b → σ'.own b := fun b h1 => (hσ.own b).mpr ((T.own b).mpr (.inr h1))
  have hs : ∀ b, σ.own b → σ'.val b = σ.val b := fun b h1 => (hσ.val b ((hσ.own b).mp (hown b h1))).trans (T.val b h1)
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
    (fun b h1 _ => hs b h1) rfl (took_words hr.holds.words hw'.2) rfl rfl
    (fun a h1 => ⟨by cases w <;> first | rfl | exact if_neg h1, if_neg h1, rfl⟩)
    ⟨fun ws x h1 h2 => by
      obtain ⟨v, h3, rfl⟩ := harr ws h1 (by rw [h2]; exact nofun)
      obtain ⟨_, rfl⟩ := A.cells c hc l x h2
      exact ⟨fun h9 => (nomatch (if_pos rfl).symm.trans h9), v, rfl, hv v h3⟩,
      fun _ h1 => Option.ne_none_iff_exists'.mp (hcell h1), fun h1 h2 => by
      obtain ⟨ws, h3⟩ := Option.ne_none_iff_exists'.mp h2
      obtain ⟨v, rfl, _⟩ := harr ws h3 h1
      exact hw'.1.symm, fun h1 => by
      cases w with
      | none => rfl
      | some v =>
        have h0 : l = 0 := Classical.byContradiction fun h0 => hcell h0 h1
        exact nomatch hw'.1.trans (hgate h0)⟩
  have hR := more_rel (n := 8) hr (.more (.lock hfree hord hw'))
    (by rw [lock_image (O.yard c hc)]; rfl) T.at_ hH
  obtain ⟨r, hr1, hr2⟩ := hT.rooms
  refine Cast.Fed.past (fun i => ?_) (hS (.more (.lock hfree hord hw')) hR) hu (.lock hl
    ⟨by rw [hσ₀.rip, ha]; exact (hstand 7 _ rfl).2,
      by rw [hσ₀.rip, ha]; exact fun h9 => nomatch h9.symm.trans (hstand 7 _ rfl).1⟩
    (.lock hfree hord hw') hv) (fun _ => ⟨_, by rw [startsOf_append]; exact List.append_nil _,
      hob.act (.more (.lock hfree hord hw'))⟩) hc
    ⟨hσ.buf, hσ.rip, hσ.reg, rfl, T.words hT.small, fun _ _ => rfl, fun b hb => hown b (hT.own b hb),
      ⟨r, hr1, hr2.owned fun b _ => hown b⟩, by rw [hσ.deal, T.deal]; exact hT.due⟩
    (h.keeps.turn O (fun b h1 _ => ⟨hown b h1, hs b h1⟩) (by rw [hσ.deal, T.deal]; rfl) (fun i h1 => ?_)
      ⟨fun r h1 => ⟨hl, (Option.some.inj h1).symm, ?_⟩, fun _ b hb => (hσ.own b).mpr ((T.own b).mpr (.inl hb)), nofun⟩)
  · by_cases h1 : i = l
    · subst h1
      exact .inl ⟨_, by rw [hσ₀.rip, ha]; exact (hstand 7 _ rfl).2⟩
    · rw [hσ₀.stand, hst, Function.update_of_ne h1]
      exact h.keeps.stands i
  · rw [hσ.stand, T.stand]
    exact Function.update_of_ne h1 _ _
  · rw [hσ.stand, T.stand]
    exact Function.update_self ..

/-- **The line that gives a lock back.** -/
theorem Cast.At.unlocks (N : S.Ledger.Kind img os hw W (Z.trail img os W) S') (O : Z.Ok img os hw W) {on : (Extra.unlock l).on = true}
    (h : Z.At W os c J ⟨R, B, L, .atom (.more (.unlock l) on) k, K, false⟩ d p σ)
    (hu : Relation.ReflTransGen Hush u₀ ⟨R, B, L, .atom (.more (.unlock l) on) k, K, false⟩)
    (hr : Rel (Z.plan c) (Z.memory c) ⟨R, B, L, .atom (.more (.unlock l) on) k, K, false⟩ d p)
    (hS : ∀ {V ev q}, (Atom.more (.unlock l) on).Does R ev V → Rel (Z.plan c) (Z.memory c) ⟨V, B, L, k, K, false⟩ .no q →
      Z.Fed os W S' c ⟨V, B, L, k, K, false⟩ .no q) :
    Z.Goes img os hw W S' ⟨c, J, u₀, d⟩ j σ := by
  obtain ⟨t, rfl, hob⟩ := h.knows rfl
  have hc := h.mem
  have A := O.latched
  obtain ⟨hheld, ⟨w, hkey⟩, hgate, hcell⟩ := A.unlocks c hc hob.here
  obtain rfl : d = .no := hr.due
  have hT := h.tends
  have key := h.keeps.keys l
  obtain ⟨r, hr'⟩ := Option.ne_none_iff_exists'.mp hheld
  obtain ⟨hl, _, hst⟩ := key.held r hr'
  obtain ⟨_, hF, _⟩ := hr.at_
  have hstand : S.Ledger.Holds img p.rip (unlockI (Z.yard c) l) := by
    rw [← unlock_image (I := Z.img c) (on := on) (O.yard c hc) p.rip]
    exact stand_ledger (O.code c hc) (stand_app.mp hF.here.stand).1
  refine S.Ledger.Next.unlock N (k := (⟨⟨_, _, _, _⟩, j⟩ : S.Ledger.Walk Tale)) (y := Z.yard c) (p := p.place σ) (O.seats
      hc hl) hstand hst (key.place hheld)
    (fun a q ha ha₁ ha₂ hst' T σ₀ σ' hσ₀ hσ => ?_) σ hT.meets
  -- what lies in the place now
  have hv : ∀ v ∈ w, S.wordOf σ₀.val (Z.latch (.cell l)) = v := by
    intro v h1
    cases Option.mem_def.mp h1
    obtain ⟨h2, h3⟩ := hkey
    have h4 : l ≠ 0 := fun h4 => nomatch h2.symm.trans (hgate h4)
    obtain ⟨x, h5⟩ := hr.holds.places.known l hheld h4
    obtain ⟨_, u, h6, h7⟩ := hr.holds.places.word l _ x h3 h5
    cases h6
    obtain ⟨h8, rfl⟩ := A.cells c hc l x h5
    refine Eq.trans (S.read64_congr fun b h9 h10 => ?_) h7
    have h11 := key.place hheld b ((A.keeps l b).mpr ⟨h8, h9, h10⟩)
    rw [hσ₀.val b (by rw [ha₁]; exact h11), ha₂]
    exact hT.val b h11
  have hown : ∀ b, σ.own b → ¬ W.keeps l b → σ'.own b := fun b h1 h2 => (hσ.own b).mpr ((T.own b).mpr ⟨h2, h1⟩)
  have hs : ∀ b, σ.own b → ¬ W.keeps l b → σ'.own b ∧ σ'.val b = σ.val b := fun b h1 h2 =>
    ⟨hown b h1 h2, (hσ.val b ((hσ.own b).mp (hown b h1 h2))).trans (congrFun T.val b)⟩
  have harr : (Z.img c).cell l ≠ none → (R.gave l w).arr l = none := fun h1 => by
    cases w with
    | none =>
      refine Classical.byContradiction fun h2 => ?_
      cases (show R.key l = false from hkey).symm.trans (hr.holds.places.named l h1 h2)
    | some v => exact if_pos rfl
  have hH := Cast.On.holds (V := R.gave l w) (q := ⟨q.at_, q.reg, σ'.t.flags, σ'.val, p.mapped⟩) O hc hT h.keeps
    hr.holds (fun g h1 => T.reg g (by rintro rfl; cases h1) (by rintro rfl; cases h1))
    (fun b h1 h2 => (hs b h1 h2).2) rfl (gave_words hr.holds.words) rfl rfl
    (fun a h1 => ⟨by cases w <;> first | rfl | exact if_neg h1, if_neg h1, rfl⟩)
    ⟨fun ws x h1 h2 => (nomatch (harr (by rw [h2]; exact nofun)).symm.trans h1), fun h1 => absurd (if_pos rfl) h1,
      fun h1 h2 => absurd (harr h1) h2, fun h1 => by
      cases w with
      | none => rfl
      | some v =>
        have h0 : l = 0 := Classical.byContradiction fun h0 => hcell h0 h1
        exact nomatch (hgate h0).symm.trans hkey.1⟩
  have hR := more_rel (n := 3) hr (.more (.unlock hheld hkey)) (by rw [unlock_image (O.yard c hc)]; rfl) T.at_ hH
  obtain ⟨r, hr1, hr2⟩ := hT.rooms
  refine Cast.Fed.past (by rw [Unhurried, hσ₀.stand, hst']; exact fun i => h.keeps.stands i)
      (hS (.more (.unlock hheld hkey)) hR) hu (.unlock hl
    ⟨by rw [hσ₀.rip, ha]; exact (hstand 2 _ rfl).2,
      by rw [hσ₀.rip, ha]; exact fun h9 => nomatch h9.symm.trans (hstand 2 _ rfl).1⟩
    (.unlock hheld hkey) hv) (fun _ => ⟨_, by rw [startsOf_append]; exact List.append_nil _,
      hob.act (.more (.unlock hheld hkey))⟩) hc
    ⟨hσ.buf, hσ.rip, hσ.reg, rfl, T.words hT.small, fun _ _ => rfl,
      fun b hb => hown b (hT.own b hb) fun h1 => (A.keeps_still hc h1).2.2 hb,
      ⟨r, hr1, hr2.owned fun b h1 h2 => hown b h2 fun h3 => Nat.not_lt_of_le h1 (A.keeps_still hc h3).2.1⟩,
      by rw [hσ.deal, T.deal]; exact hT.due⟩
    (h.keeps.turn O hs (by rw [hσ.deal, T.deal]; rfl) (fun i h1 => ?_) ⟨nofun, fun h1 => absurd rfl h1, fun _ => ?_⟩)
  · rw [hσ.stand, T.stand]
    exact Function.update_of_ne h1 _ _
  · rw [hσ.stand, T.stand]
    exact Function.update_self ..

end Gabbro.Core.Lang.M0a.OnS
