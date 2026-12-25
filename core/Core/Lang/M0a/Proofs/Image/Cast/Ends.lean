module

public import Core.Lang.M0a.Proofs.Image.Cast.Threads
public import Core.Lang.M0a.Proofs.Image.Cast.Locks

/-
  The lines that wait for a context and that end one (`Cast.On.joins`, `Cast.On.stops`). So every place of the program
  leads to one of them (`Cast.At.case`), and a thread at one can go on for ever.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref
open Gabbro.Core.S.Ledger (Case Sites Sight InWord)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {W : Sites} {c j x : Nat} {J : List Nat}
  {d : Due} {p : Pt} {σ : Sight} {R : Regs} {B : Nat → Nat} {L : List (Nat × Nat)} {k : KCode} {K : List KCode}

/-- **The line that waits for a context.** -/
theorem Cast.On.joins (O : Z.Ok img os hw W) {on : (Extra.join x).on = true}
    (h : Z.On W os c J ⟨R, B, L, .atom (.more (.join x) on) k, K, false⟩ d p σ)
    (hr : Rel (Z.plan c) (Z.memory c) ⟨R, B, L, .atom (.more (.join x) on) k, K, false⟩ d p) :
    Case img os hw W (S.Ledger.Safe img os hw W (Z.At W os)) j σ := by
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
  refine S.Ledger.Next.joinI (y := Z.yard 0) (p := p.place σ) (K := K') (j := S.wordOf σ.val (Z.kid (R.num x)))
    (by rw [S.Ledger.Low, O.base]; exact (O.low 0 O.main).1) O.host.serves hstand
    (hr.holds.fixed.base.trans (congrArg (8 * ·) O.base.symm)) he.few (by rw [he.ctx]; exact hr.holds.words.num x)
    ⟨by rw [hkid]; exact hK.own _ he.mem he.other, by rw [hkid]; rfl⟩ (Nat.lt_of_lt_of_le h1 (Nat.sub_le _ _)) h2
    (by rw [h3, he.ctx]; exact O.context _ he.mem he.other) (fun got q hq σ' hσ => ?_) σ hT.meets
  have hown : ∀ b, σ.own b → σ'.own b := fun b h4 => (hσ.own b).mpr ((hq.own b).mpr (.inr h4))
  have hsee : ∀ b, σ.own b → σ'.val b = σ.val b := fun b h4 =>
    (hσ.val b ((hσ.own b).mp (hown b h4))).trans (hq.val b h4)
  obtain ⟨r, hr1, hr2⟩ := hT.rooms
  have hR := more_rel (n := 6) hr (.more .join) (by rw [join_image (O.yard 0 O.main)]; rfl) hq.at_
    (hr.holds.like (q := ⟨q.at_, q.reg, σ'.t.flags, σ'.val, p.mapped⟩) (fun g h4 => ?_) (fun l h4 h5 => ?_)
      (fun c hc l h4 h5 => ?_) (fun a x h4 h5 => ?_) rfl)
  · refine Cast.Way.there (.here (.inl hR)) (fun _ => ⟨_, rfl, hob.act (.more .join)⟩) O.main
      ⟨hσ.buf, hσ.rip, hσ.reg, rfl,
      hq.words, fun _ _ => rfl, fun b hb => hown b (hT.own b hb), ⟨r, hr1, hr2.owned fun b _ h4 => hown b h4⟩, ?_⟩
      (h.keeps.grown ?_ (fun _ h4 => startsOf_append t _ ▸ List.mem_append_left _ h4)
        (fun _ b _ h4 => ⟨hown b h4, hsee b h4⟩) (fun _ b _ => hown b) (hσ.stand.trans hq.stand))
    · rw [hσ.deal, hq.deal]
      exact hT.due
    · rw [startsOf_append, show startsOf [.wait (R.num x)] = [] from rfl, List.append_nil]
      refine ⟨fun f c1 c2 b c3 => hown b (hK.own f c1 c2 b c3), fun f c1 c2 c3 b c4 => ?_, fun f c1 => ?_⟩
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
theorem Cast.On.stops (O : Z.Ok img os hw W) (h : Z.On W os c J ⟨R, B, L, .atom .stop k, K, false⟩ d p σ)
    (hr : Rel (Z.plan c) (Z.memory c) ⟨R, B, L, .atom .stop k, K, false⟩ d p) :
    Case img os hw W (S.Ledger.Safe img os hw W (Z.At W os)) j σ := by
  have hT := h.tends
  obtain ⟨t, rfl, hob⟩ := h.knows rfl
  have hm : ∀ l, R.mine l = none := fun l => by
    cases h1 : R.mine l with
    | none => rfl
    | some r =>
      have h2 := O.latched.opens c h.mem l ((h.keeps.keys l).held r h1).1
      exact absurd h1 (by rw [O.latched.stops c h.mem hob.here l h2]; exact nofun)
  obtain ⟨_, hF, _⟩ := hr.at_
  have hstand : S.Ledger.Holds img p.rip (endI (ownEnd (Z.img c).marked).mark p.rip) := by
    have h1 : (Z.img c).ends.yard = some (Z.yard c) := O.yard c h.mem
    have h2 : (Atom.stop).image (Z.img c).size (Z.img c).ends p.rip = endI (ownEnd (Z.img c).marked).mark p.rip := by
      show (Z.img c).ends.stop p.rip = _
      rw [Around.stop, h1]
      rfl
    rw [← h2]
    exact stand_ledger (O.code c h.mem) (stand_app.mp hF.here.stand).1
  refine S.Ledger.Next.endI (p := p.place σ) O.host.serves ?_ hstand
    (fun l => ((h.keeps.keys l).out (hm l)).imp_right And.right) (fun val _ => hT.due _ val) σ hT.meets
  show S.Ledger.Quiet (if _ then none else _)
  split
  · exact S.Ledger.quiet_none
  · exact quiet_some nofun nofun nofun nofun

/-- **Every place of the program** leads to one of them, whatever the hardware and the host do. -/
theorem Cast.At.case (O : Z.Ok img os hw W) (h : Z.At W os j σ) :
    Case img os hw W (S.Ledger.Safe img os hw W (Z.At W os)) j σ := by
  obtain ⟨c, J, u, d, p, h⟩ := h
  obtain ⟨v, h1, h2⟩ := h.way.going
  have hr := hushes_rooms h1
  have hv : (d.rooms v.rooms) = d.rooms u.rooms := congrArg d.rooms hr
  have h3 : Z.Way c v d p → Z.On W os c J v d p σ := fun h4 =>
    ⟨h.mem, by rw [hv]; exact h.tends, (hushes_mine h1).symm ▸ h.keeps, h.knows.hush h1, h4⟩
  rcases h2 with h2 | ⟨h2, a, k, h4, h5⟩
  · exact (h3 (.take h2)).takes O h2
  · have h6 := h3 (.here (.inl h2))
    have ho := h2.over
    obtain ⟨R, B, L, now, K, over⟩ := v
    dsimp only at h4 ho
    subst h4 ho
    rcases h5 with ⟨rfl, _⟩ | ⟨x, on, rfl, h7, h8⟩
    · exact h6.stops O h2
    · cases x with
      | spawn => exact h6.spawns O h2
      | join => exact h6.joins O h2
      | lock => exact h6.locks O h2
      | unlock => exact h6.unlocks O h2
      | mark | require | share | pick | grant => cases h7
      | allocL => cases h8
      | _ =>
        obtain ⟨_, hF, _⟩ := h2.at_
        exact (hF.here.typed.choose_spec.1.2.2).elim

/-- A thread at a place of the program goes on for ever. -/
theorem Cast.At.safe (O : Z.Ok img os hw W) (h : Z.At W os j σ) : S.Ledger.Safe img os hw W S.Ledger.Never j σ :=
  S.Ledger.Safe.closed (fun _ _ h _ => h.case O) (S.Ledger.Safe.there h)

end Gabbro.Core.Lang.M0a.OnS
