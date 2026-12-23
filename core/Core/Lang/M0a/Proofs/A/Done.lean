module

public import Core.Lang.M0a.Proofs.A.Blank
public import Core.Lang.M0a.Proofs.A.Mild
public import Core.Lang.M0a.Proofs.Run.Back
public import Core.Trusted.Proofs.Code.Faithful

/-
  Every step of the program is one of the stage.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The registers of a line a run comes to are among those of the tree. -/
theorem Spot.regs {R S : Regs} {k : KCode} {tr : List Exchange} {a : Atom} (h : Spot R k tr a S) :
    ∀ r ∈ a.writes ++ a.reads, r ∈ k.regs := by
  have pick : ∀ {R : Regs} {r : Nat} {x y : KCode} {P : List Nat → Prop}, P x.regs → P y.regs →
      P (if R.num r = 0 then x else y).regs := fun h1 h2 => by split <;> assumption
  induction h with
  | here => exact fun r h => List.mem_append_left _ h
  | set _ ih => exact fun r h => .tail _ (List.mem_append_right _ (ih r h))
  | atom _ _ ih => exact fun r h => List.mem_append_right _ (ih r h)
  | @condIn R _ r x k _ _ _ ih =>
    intro s h
    rw [regs_cond]
    refine .tail _ (List.mem_append_left _ ?_)
    have := ih s h
    split at this
    · cases this
    · exact this
  | condPast _ _ ih => intro s h; rw [regs_cond]; exact .tail _ (List.mem_append_right _ (ih s h))
  | @altIn R _ r x e k _ _ _ ih =>
    intro s h
    rw [regs_alt]
    refine .tail _ ?_
    have := ih s h
    split at this
    · exact List.mem_append_right _ (List.mem_append_left _ this)
    · exact List.mem_append_left _ this
  | altPast _ _ ih =>
    intro s h; rw [regs_alt]; exact .tail _ (List.mem_append_right _ (List.mem_append_right _ (ih s h)))
  | loopPast _ _ ih => intro s h; rw [regs_loop]; exact .tail _ (List.mem_append_right _ (ih s h))
  | loopIn _ _ ih => intro s h; rw [regs_loop]; exact .tail _ (List.mem_append_left _ (ih s h))
  | loopPass _ _ _ ih => exact ih

variable {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {W : List Nat} {S : Regs} {u : CSys} {M : Nat}
  {cs qs : List Nat} {r : Step} {l : Ctl} {d : Nat} {tl : List (Ctx × Nat)}

/-- A handle with an array names a live cell of the program. -/
theorem Carries.usable (h : Carries decl hw ρ W S u) {a : Nat} (ha : a ∈ W) {ws : List Nat} (hs : S.arr a = some ws) :
    ∃ x, Mine u.ref ((u.ctl 0).cap (ρ a)).loc x ∧ x.size = ws.length ∧ Usable u.ref 0 ((u.ctl 0).cap (ρ a)) ∧
      ((u.ctl 0).cap (ρ a)).write = true ∧ u.ref.creator ((u.ctl 0).cap (ρ a)).loc ((u.ctl 0).cap (ρ a)).gen = 0 := by
  obtain ⟨x, h1, h2, _⟩ := h.arr a ha ws hs
  have hg := h.grip a ha (by rw [hs]; exact nofun)
  exact ⟨x, h1, h2, ⟨hg.held, x, h1.1, h1.2.1, hg.gen x h1⟩, hg.write, by rw [hg.gen x h1]; exact h1.2.2⟩

theorem usable_label {outside : Ctx → Bool} {s : State} {c : Ctx} {cap : Cap} (ht : Tidy outside s)
    (h : Usable s c cap) :
    cellLabel s cap = 0 := by
  obtain ⟨_, x, h1, h2, h3⟩ := h
  rw [cellLabel, h1]
  exact (if_pos ⟨h3.symm, live_ne h2⟩).trans (ht.cell _ _ h1).label

theorem slot_in {b i n : Nat} (h : i < n) : b ≤ b + i ∧ b + i < b + n := ⟨Nat.le_add_right _ _, Nat.add_lt_add_left h _⟩

/-- What the program does at the instruction of a line that breaks nothing. -/
theorem did_mild {a : Atom} (hc : Calm decl hw) (hr : ∀ r ∈ a.writes ++ a.reads, r ∈ W) (hu : Whole decl hw ρ W M S u)
    (hb : ¬ a.Breaks S) (hi : InHand M a S) (ht : Tidy decl.outside u.ref) (hl : Seen code (u.ctl 0) (a.instr ρ))
    (hsend : ∀ z x c, a = .send z x c → c ∈ cs)
    (hask : ∀ z, a = .ask z → S.num z ∈ qs ∧ (0, S.num z) ∉ u.ref.askedBy)
    (h : Exec hw u.ref 0 ((u.ctl 0).atJoin code) d tl (a.instr ρ) (some r) l) : Mild decl.outside cs qs u.ref r := by
  obtain ⟨hu, hv⟩ := hu
  obtain ⟨o1, o2, o3⟩ := hl
  have arr : ∀ {a i : Nat}, ¬ (∀ ws, S.arr a = some ws → ws.length ≤ S.num i) → ∃ ws, S.arr a = some ws ∧
    S.num i < ws.length :=
    fun h => by
      obtain ⟨ws, h⟩ := Classical.not_forall.mp h
      obtain ⟨h1, h⟩ := Classical.not_imp.mp h
      exact ⟨ws, h1, Nat.not_le.mp h⟩
  cases a with
  | more x on => exact (x.off on).elim
  | load x a i =>
    obtain ⟨ws, h1, h2⟩ := arr hb
    have ha := hr a (.tail _ (.head _))
    obtain ⟨y, h3, h4, h5, h6, h7⟩ := hu.usable ha h1
    have h8 : ((u.ctl 0).atJoin code).addr (ρ a) (ρ i) = ((u.ctl 0).cap (ρ a)).loc + S.num i := by
      rw [show ((u.ctl 0).atJoin code).addr (ρ a) (ρ i) =
        wrapLoc (((u.ctl 0).cap (ρ a)).loc + (u.ctl 0).reg (ρ i)) from rfl,
        hu.num i (hr i (.tail _ (.tail _ (.head _)))), (hu.arr a ha ws h1).addr hu.world h2]
    cases h
    refine ⟨h5, ⟨y, h3.1, ?_⟩, fun _ => h6, rfl, rfl, rfl, rfl, ⟨rfl, fun i hi => ?_, fun _ _ => rfl⟩, .inl ⟨rfl, h7⟩⟩
    · show _ ≤ ((u.ctl 0).atJoin code).addr (ρ a) (ρ i) ∧ ((u.ctl 0).atJoin code).addr (ρ a) (ρ i) < _
      rw [h8]
      exact slot_in (h4.symm ▸ h2)
    · obtain ⟨w, h9, h10, h11, h12⟩ := readsFrom_spec hi
      exact ⟨w, h9, h10, h11, fun _ => h12, fun _ => h12.symm, readsFrom_max hi⟩
  | store a i w =>
    obtain ⟨ws, h1, h2⟩ := arr hb
    have ha := hr a (.head _)
    obtain ⟨y, h3, h4, h5, h6, h7⟩ := hu.usable ha h1
    have h8 : ((u.ctl 0).atJoin code).addr (ρ a) (ρ i) = ((u.ctl 0).cap (ρ a)).loc + S.num i := by
      rw [show ((u.ctl 0).atJoin code).addr (ρ a) (ρ i) =
        wrapLoc (((u.ctl 0).cap (ρ a)).loc + (u.ctl 0).reg (ρ i)) from rfl,
        hu.num i (hr i (.tail _ (.head _))), (hu.arr a ha ws h1).addr hu.world h2]
    cases h
    refine ⟨h5, ⟨y, h3.1, ?_⟩, fun _ => h6, rfl, rfl, ?_, rfl, ⟨rfl, nofun, nofun⟩, .inl ⟨rfl, h7⟩⟩
    · show _ ≤ ((u.ctl 0).atJoin code).addr (ρ a) (ρ i) ∧ ((u.ctl 0).atJoin code).addr (ρ a) (ρ i) < _
      rw [h8]
      exact slot_in (h4.symm ▸ h2)
    · exact join_zero (join_zero (o1 _ (.tail _ (.head _))) (o1 _ (.head _))) (join_zero (o2 _ (.head _)) o3)
  | allocS a s w =>
    cases h with
    | allocS _ _ _ _ _ _ _ _ base g1 g2 g3 g4 g5 g6 =>
      exact ⟨g3, g4, g1, g5, rfl, rfl, rfl, fun _ _ => rfl, .inl rfl, join_zero (o1 _ (.head _)) o3⟩
    | allocSFail => trivial
    | allocSFresh =>
      have hz : hw.zeroesFresh = false := by assumption
      rw [hc.zeroes] at hz
      cases hz
  | free a =>
    obtain ⟨ws, h1⟩ := Option.ne_none_iff_exists'.mp hb
    obtain ⟨y, h3, h4, h5, h6, h7⟩ := hu.usable (hr a (.head _)) h1
    cases h
    exact ⟨rfl, h5, h6, h7, join_zero (join_zero (usable_label ht h5) (o2 _ (.head _))) o3⟩
  | send z x c =>
    cases h
    exact ⟨rfl, join_zero (join_zero (join_zero rfl (o1 _ (.head _))) (o1 _ (.tail _ (.head _)))) o3, rfl, rfl,
      hsend z x c rfl⟩
  | ask z =>
    obtain ⟨h1, h2⟩ := hask z rfl
    cases h
    rw [← hu.num z (hr z (.head _))] at h1 h2
    exact ⟨rfl, h1, h2⟩
  | assert x =>
    cases h
    refine decide_eq_true fun h => hb ?_
    show S.num x = 0
    rw [← hu.num x (hr x (.head _))]
    exact h
  | stop =>
    cases h
    exact ⟨rfl, fun b x h1 h2 h3 => hv.bare hi b x ⟨h1, h2, h3⟩, o3⟩
  | take | present | payload => cases h

/-- What the program computes takes no step in memory. -/
theorem silent_none {i : Instr} {s : State} {k : Ctl} {o : Option Step} (hq : Silent i)
    (h : Exec hw s 0 k d tl i o l) : o = none := by
  cases h <;> first | rfl | exact hq.elim

end Gabbro.Core.Lang.M0a
