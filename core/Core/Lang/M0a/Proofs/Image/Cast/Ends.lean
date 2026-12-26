module

public import Core.Lang.M0a.Proofs.Image.Cast.Threads
public import Core.Lang.M0a.Proofs.Image.Cast.Locks

/-
  The lines that wait for a context and that end one (`Cast.At.joins`, `Cast.At.stops`). So every place of the program
  leads on (`Cast.On.goes`), and a thread at one can go on for ever (`Cast.Can.shut`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref
open Gabbro.Core.S.Ledger (Sites Sight InWord)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {W : Sites} {c j x : Nat} {J : List Nat}
  {d : Due} {p : Pt} {σ : Sight} {R : Regs} {B : Nat → Nat} {L : List (Nat × Nat)} {k : KCode} {K : List KCode} {u u₀
      : Mid}
  {S' : S.Ledger.Walk Tale → Sight → Prop}

/-- **The line that waits for a context.** -/
theorem Cast.At.joins (N : S.Ledger.Kind img os hw W (Z.trail img os W) S') (O : Z.Ok img os hw W)
    {on : (Extra.join x).on = true}
    (h : Z.At W os c J ⟨R, B, L, .atom (.more (.join x) on) k, K, false⟩ d p σ)
    (hu : Relation.ReflTransGen Hush u₀ ⟨R, B, L, .atom (.more (.join x) on) k, K, false⟩)
    (hr : Rel (Z.plan c) (Z.memory c) ⟨R, B, L, .atom (.more (.join x) on) k, K, false⟩ d p)
    (hS : ∀ {V ev q}, (Atom.more (.join x) on).Does R ev V → Rel (Z.plan c) (Z.memory c) ⟨V, B, L, k, K, false⟩ .no q →
      Z.Fed os W S' c ⟨V, B, L, k, K, false⟩ .no q) :
    Z.Goes img os hw W S' ⟨c, J, u₀, d⟩ j σ := by
  obtain ⟨t, rfl, hob⟩ := h.knows rfl
  obtain ⟨rfl, hin, he⟩ := O.joins c h.mem hob.here
  obtain rfl : d = .no := hr.due
  have hT := h.tends
  have hK := h.keeps.kids rfl
  obtain ⟨_, hF, _⟩ := hr.at_
  have hstand : S.Ledger.Holds img p.rip (joinI (Z.yard 0) x) := by
    rw [← join_image (I := Z.img 0) (on := on) (O.yard 0 O.main) p.rip]
    exact stand_ledger (O.code 0 O.main) (stand_app.mp hF.here.stand).1
  have hkid : (Z.yard 0).word ((Z.yard 0).kid x) = Z.kid (R.num x) := he.kid
  obtain ⟨_, _, h1, K', h2, h3⟩ := hK.runs _ hin
  refine S.Ledger.Next.joinI N (k := (⟨⟨0, _, _, _⟩, j⟩ : S.Ledger.Walk Tale)) (y := Z.yard 0) (p := p.place σ)
      (K := K')
      (j := S.wordOf σ.val (Z.kid (R.num x)))
    (by rw [S.Ledger.Low, O.base]; exact (O.low 0 O.main).1) O.host.serves hstand
    (hr.holds.fixed.base.trans (congrArg (8 * ·) O.base.symm)) he.few (by rw [he.ctx]; exact hr.holds.words.num x)
    ⟨by rw [hkid]; exact hK.own _ he.mem he.other, by rw [hkid]; rfl⟩
    (show Z.May ⟨0, _, u₀, .no⟩ _ from .inr ⟨rfl, rfl, _, he.mem, he.other, congrArg (8 * ·) hkid⟩)
    (Nat.lt_of_lt_of_le h1 (Nat.sub_le _ _)) h2
    (by rw [h3, he.ctx]; exact O.context _ he.mem he.other)
    (fun σ' h4 h5 h6 => ⟨rfl, fun l => by
      rw [h4]
      exact (h.keeps.keys l).out (O.latched.joins 0 O.main hob.here l), h5, by rw [h6, he.ctx]; exact he.other, rfl,
        _, _, _, _, _, _, _, hu, h6.trans he.ctx⟩)
    (fun got q hq σ₀ σ' h₀ hx hσ => ?_) σ hT.meets
  have hown : ∀ b, σ.own b → σ'.own b := fun b h4 => (hσ.own b).mpr ((hq.own b).mpr (.inr h4))
  have hsee : ∀ b, σ.own b → σ'.val b = σ.val b := fun b h4 =>
    (hσ.val b ((hσ.own b).mp (hown b h4))).trans (hq.val b h4)
  obtain ⟨r, hr1, hr2⟩ := hT.rooms
  have hR := more_rel (n := 6) hr (.more .join) (by rw [join_image (O.yard 0 O.main)]; rfl) hq.at_
    (hr.holds.like (q := ⟨q.at_, q.reg, σ'.t.flags, σ'.val, p.mapped⟩) (fun g h4 => ?_) (fun l h4 h5 => ?_)
      (fun c hc l h4 h5 => ?_) (fun a x h4 h5 => ?_) rfl)
  · have h5 := hstand 5 _ rfl
    refine Cast.Fed.past (by rw [Unhurried, h₀.stand]; exact fun i => h.keeps.stands i) (hS (.more .join) hR)
        hu (.joined he.mem he.other hin ⟨(congrArg img.code h₀.rip).trans h5.1,
      (congrArg img.ann h₀.rip).trans h5.2, h₀.num, h₀.arg⟩ (hx.trans he.ctx)
        ((congrFun (congrArg S.Ledger.Deal.kids h₀.deal) _).trans h2) h3)
      (fun _ => ⟨_, (startsOf_append ..).trans (List.append_nil _), hob.act (.more .join)⟩) O.main
      ⟨hσ.buf, hσ.rip, hσ.reg, rfl,
      hq.words, fun _ _ => rfl, fun b hb => hown b (hT.own b hb), ⟨r, hr1, hr2.owned fun b _ h4 => hown b h4⟩, ?_⟩
      (h.keeps.grown ?_ (fun _ b _ => hown b) (hσ.stand.trans hq.stand))
    · rw [hσ.deal, hq.deal]
      exact hT.due
    · refine ⟨fun f c1 c2 b c3 => hown b (hK.own f c1 c2 b c3), fun f c1 c2 c3 b c4 => ?_, fun f c1 => ?_⟩
      · obtain ⟨c5, c6⟩ := hK.fresh f c1 c2 c3 b c4
        exact ⟨hown b c5, (hsee b c5).trans c6⟩
      · obtain ⟨c2, c3, c4, K1, c5, c6⟩ := hK.runs f c1
        have c7 : S.wordOf σ'.val (Z.kid f) = S.wordOf σ.val (Z.kid f) := S.read64_congr fun b d1 d2 =>
          hsee b (hK.own f c2 c3 b ⟨d1, d2⟩)
        rw [c7, hσ.deal, hq.deal]
        refine ⟨c2, c3, c4, ?_⟩
        by_cases c8 : S.wordOf σ.val (Z.kid f) = S.wordOf σ.val (Z.kid (R.num x))
        · refine ⟨K1.spent, ?_, c6⟩
          rw [c8] at c5 ⊢
          exact (Function.update_self ..).trans (congrArg (Option.map S.Ledger.Kid.spent) c5)
        · exact ⟨K1, (Function.update_of_ne c8 _ _).trans c5, c6⟩
  · refine (hq.reg g ?_ ?_ ?_ ?_ ?_ ?_).trans (S.Ledger.word_id (hT.small g)) <;> (rintro rfl; cases h4)
  · exact S.read64_congr fun b h6 h7 =>
      have h8 := hT.own b (lands_word h4 h5 ⟨h6, h7⟩)
      (hsee b h8).trans (hT.val b h8)
  · refine S.read64_congr fun b h6 h7 => ?_
    have h8 := (hr2.some_room hc).2.2 b (Nat.le_trans (Nat.mul_le_mul_left 8 h4) h6)
      (Nat.lt_of_lt_of_le h7 (Nat.mul_le_mul_left 8 h5 : 8 * (l + 1) ≤ _))
    exact (hsee b h8).trans (hT.val b h8)
  · obtain ⟨h6, rfl⟩ := O.latched.cells 0 O.main a x h4
    refine S.read64_congr fun b h7 h8 => ?_
    have h9 := (h.keeps.keys a).place h5 b ((O.latched.keeps a b).mpr ⟨h6, h7, h8⟩)
    exact (hsee b h9).trans (hT.val b h9)

/-- **The line that ends a context.** -/
theorem Cast.At.stops (N : S.Ledger.Kind img os hw W (Z.trail img os W) S') (O : Z.Ok img os hw W)
    (h : Z.At W os c J ⟨R, B, L, .atom .stop k, K, false⟩ d p σ)
    (hu : Relation.ReflTransGen Hush u₀ ⟨R, B, L, .atom .stop k, K, false⟩)
    (hr : Rel (Z.plan c) (Z.memory c) ⟨R, B, L, .atom .stop k, K, false⟩ d p) :
    Z.Goes img os hw W S' ⟨c, J, u₀, d⟩ j σ := by
  have hT := h.tends
  obtain ⟨t, rfl, hob⟩ := h.knows rfl
  have hm : ∀ l, R.mine l = none := fun l => by
    cases h1 : R.mine l with
    | none => rfl
    | some r =>
      exact absurd h1 (by rw [O.latched.stops c h.mem hob.here l ((h.keeps.keys l).held r h1).1]; exact nofun)
  obtain ⟨_, hF, _⟩ := hr.at_
  have hstand : S.Ledger.Holds img p.rip (endI (ownEnd (Z.img c).marked).mark p.rip) := by
    have h1 : (Z.img c).ends.yard = some (Z.yard c) := O.yard c h.mem
    have h2 : (Atom.stop).image (Z.img c).size (Z.img c).ends p.rip = endI (ownEnd (Z.img c).marked).mark p.rip := by
      show (Z.img c).ends.stop p.rip = _
      rw [Around.stop, h1]
      rfl
    rw [← h2]
    exact stand_ledger (O.code c h.mem) (stand_app.mp hF.here.stand).1
  obtain rfl : d = .no := hr.due
  have still : ∀ {ρ : Sight}, S.Ledger.Calling (p.place σ) ((p.place σ).at_ + 5) 4 0 ρ → Unhurried img ρ := fun h1 => by
    rw [Unhurried, h1.stand]
    exact fun i => h.keeps.stands i
  -- the last call
  have last : ∀ {ρ : Sight} {d : Due}, S.Ledger.Calling (p.place σ) ((p.place σ).at_ + 5) 4 0 ρ →
      (d = .left ∨ d = .no ∧ (Z.img c).marked = 0) → Z.Acts img W ρ ρ .gone
        ⟨c, startsOf t, ⟨R, B, L, .atom .stop k, K, false⟩, d⟩ ⟨c, startsOf t, ⟨R, B, L, k, K, true⟩, d⟩ := fun h1 h2 =>
    have h5 := hstand 5 _ rfl
    .exit ⟨(congrArg img.code h1.rip).trans h5.1, (congrArg img.ann h1.rip).trans h5.2, h1.num, h1.arg⟩ h2 (by
      refine List.eq_nil_iff_forall_not_mem.mpr fun q hq => ?_
      obtain ⟨a, ws, _, h3, _⟩ := hr.holds.live q hq
      exact nomatch (hr.fine.here.2.1 a).symm.trans h3) hm .stop rfl
  refine S.Ledger.Next.endI N (k := (⟨⟨c, _, _, _⟩, j⟩ : S.Ledger.Walk Tale)) (p := p.place σ) O.host.serves ?_ hstand
    (fun l => (h.keeps.keys l).out (hm l)) (fun val _ => hT.due _ val) (fun σ₀ τ h1 h2 h9 _ => ?_) σ hT.meets
  · show S.Ledger.Quiet (if _ then none else _)
    split
    · exact S.Ledger.quiet_none
    · exact quiet_some nofun nofun nofun nofun
  · by_cases h0 : (Z.img c).marked = 0
    · exact ⟨_, .inr ⟨if_pos h0, rfl⟩, fun ρ h3 => ⟨_, _, hu, last h3 (.inr ⟨rfl, h0⟩), still h3⟩⟩
    · refine ⟨⟨c, startsOf t, ⟨R, B, L, .atom .stop k, K, false⟩, .left⟩, .inl ⟨_, hu, .leave (r := .rbp) ?_ ?_ h0,
        by rw [Unhurried, h9]; exact fun i => h.keeps.stands i⟩,
        fun ρ h3 => ⟨_, _, .refl, last h3 (.inl rfl), still h3⟩⟩
      · exact ⟨((congrArg img.ann h1).trans (hstand 4 _ rfl).2).trans (if_neg h0), fun h4 =>
          nomatch ((congrArg img.code h1).trans (hstand 4 _ rfl).1).symm.trans h4⟩
      · exact h2.trans hr.holds.fixed.base

/-- **Every place of the program** leads on, whatever the hardware and the host do, and what shows is a step of the
    lines. -/
theorem Cast.On.goes (O : Z.Ok img os hw W) (h : Z.On W os c J u d p σ) (hu : Relation.ReflTransGen Hush u₀ u) :
    Z.Goes img os hw W (S.Ledger.Safe img os hw W (Z.trail img os W)) ⟨c, J, u₀, d⟩ j σ := by
  have N : S.Ledger.Kind img os hw W (Z.trail img os W) _ := S.Ledger.Safe.kind
  obtain ⟨v, h1, h2⟩ := h.way.going
  have hr := hushes_rooms h1
  have hv : (d.rooms v.rooms) = d.rooms u.rooms := congrArg d.rooms hr
  have hw := hu.trans h1
  have h3 : Z.At W os c J v d p σ :=
    ⟨h.mem, by rw [hv]; exact h.tends, (hushes_mine h1).symm ▸ h.keeps, h.knows.hush h1⟩
  rcases h2 with h2 | ⟨h2, a, k, h4, h5⟩
  · exact h3.takes O hw (h2.mono fun _ _ _ h4 => Cast.Way.there h4)
  · have ho := h2.over
    obtain ⟨R, B, L, now, K, over⟩ := v
    dsimp only at h4 ho
    subst h4 ho
    rcases h5 with ⟨rfl, _⟩ | ⟨x, on, rfl, h7⟩
    · exact h3.stops N O hw h2
    · cases x with
      | spawn => exact h3.spawns N O hw h2 (fun _ h4 => Cast.Way.there (.here h4)) fun _ _ _ _ h4 => Cast.Way.there h4
      | join => exact h3.joins N O hw h2 fun _ h4 => Cast.Way.there (.here h4)
      | lock => exact h3.locks N O hw h2 fun _ h4 => Cast.Way.there (.here h4)
      | unlock => exact h3.unlocks N O hw h2 fun _ h4 => Cast.Way.there (.here h4)
      | _ => cases h7

/-- **A thread at a place of the program goes on for ever**, and tells what its lines say. -/
theorem Cast.Can.shut {g : Tale} (O : Z.Ok img os hw W) (h : Z.Can img os hw W g j σ) :
    S.Ledger.Safe img os hw W (Z.trail img os W).shut ⟨g, j⟩ σ :=
  S.Ledger.Safe.closed (fun _ _ ⟨_, _, h1, h2⟩ _ => (h2.goes O h1).case) h

end Gabbro.Core.Lang.M0a.OnS
