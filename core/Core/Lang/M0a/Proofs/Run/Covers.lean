module

public import Core.Lang.M0a.Proofs.B.Own
public import Core.Lang.M0a.Proofs.Run.Act

/-
  Every cell the program created and did not free is behind a handle register of the text, and together they fit into the
  memory the text declares.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The size of the cell at `b`. -/
def sizeAt (s : State) (b : Loc) : Nat := (s.cells b).elim 0 Ref.Cell.size

/-- The live cells of the program are those behind the handles in `R`, at most `M` words together. -/
structure Covers (ρ : Nat → Reg) (W : List Nat) (M : Nat) (R : Regs) (u : CSys) (me : Ctx := 0) : Prop where
  cover : ∀ b x, Mine u.ref b x me → ∃ a ∈ W, R.arr a ≠ none ∧ ((u.ctl me).cap (ρ a)).loc = b
  room : ∀ bs : List Loc, bs.Nodup → (∀ b ∈ bs, ∃ x, Mine u.ref b x me) → (bs.map (sizeAt u.ref)).sum ≤ M

variable {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {R S : Regs} {u v : CSys}
  {tr : List Exchange} {M : Nat}
  {me : Ctx} {mo : Crowd}

/-- The arrays behind different registers belong to different variables. -/
theorem owned_sum (f : Nat → Nat) : ∀ (vs : Homes) (s : Vals) (as : List Nat), as.Nodup →
    (∀ a ∈ as, ∃ v ∈ vs.zip s, ∃ n l, v.1.2 = .arr a n ∧ v.2.2 = .arr l ∧ f a = max 1 l.length) →
    (as.map f).sum ≤ Vals.held s := by
  intro vs s
  induction s generalizing vs with
  | nil =>
    intro as _ h
    cases as with
    | nil => exact Nat.le_refl 0
    | cons a as =>
      obtain ⟨v, hv, _⟩ := h a List.mem_cons_self
      rw [List.zip_nil_right] at hv
      cases hv
  | cons y s ih =>
    intro as hn h
    cases vs with
    | nil =>
      cases as with
      | nil => exact Nat.zero_le _
      | cons a as =>
        obtain ⟨v, hv, _⟩ := h a List.mem_cons_self
        cases hv
    | cons x vs =>
      have hh : Vals.held s ≤ Vals.held (y :: s) := by
        rw [Vals.held, Vals.held, List.map_cons, List.sum_cons]
        exact Nat.le_add_left _ _
      by_cases hx : ∃ a ∈ as, ∃ n l, x.2 = .arr a n ∧ y.2 = .arr l ∧ f a = max 1 l.length
      · obtain ⟨a, ha, n, l, h1, h2, h3⟩ := hx
        rw [((List.perm_cons_erase ha).map f).sum_nat, List.map_cons, List.sum_cons]
        have := ih vs (as.erase a) (hn.erase a) fun b hb => by
          obtain ⟨hne, hb⟩ := (hn.mem_erase_iff).mp hb
          obtain ⟨v, hv, m, k, h4, h5⟩ := h b hb
          rw [List.zip_cons_cons] at hv
          rcases List.mem_cons.mp hv with rfl | hv
          · rw [show (x, y).1.2 = x.2 from rfl, h1] at h4
            cases h4
            exact absurd rfl hne
          · exact ⟨v, hv, m, k, h4, h5⟩
        rw [Vals.held, List.map_cons, List.sum_cons, h2, h3]
        exact Nat.add_le_add (le_wholePages _) this
      · refine Nat.le_trans (ih vs as hn fun b hb => ?_) hh
        obtain ⟨v, hv, m, k, h4, h5⟩ := h b hb
        rw [List.zip_cons_cons] at hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact absurd ⟨b, hb, m, k, h4, h5⟩ hx
        · exact ⟨v, hv, m, k, h4, h5⟩

theorem mem_map_choice {α β : Type} {P : α → β → Prop} : ∀ l : List α, (∀ a ∈ l, ∃ b, P a b) →
    ∃ m : List β, List.Forall₂ P l m
  | [], _ => ⟨[], .nil⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨m, hm⟩ := mem_map_choice l fun a ha => h a (List.mem_cons_of_mem _ ha)
    exact ⟨b :: m, .cons hb hm⟩

/-- The live cells of the program are at most as large as the arrays of the variables. -/
theorem held_sum {vs : Homes} {s : Vals} (hu : Carries decl hw ρ W R u me mo) (hc : Covers ρ W M R u me)
    (ho : Own vs s R)
    {bs : List Loc} (hn : bs.Nodup) (hb : ∀ b ∈ bs, ∃ x, Mine u.ref b x me) : (bs.map (sizeAt u.ref)).sum ≤ s.held := by
  obtain ⟨as, h⟩ := mem_map_choice (P := fun b a => (a ∈ W ∧ R.arr a ≠ none) ∧ ((u.ctl me).cap (ρ a)).loc = b) bs
    fun b hm => let ⟨x, hx⟩ := hb b hm; let ⟨a, h1, h2, h3⟩ := hc.cover b x hx; ⟨a, ⟨h1, h2⟩, h3⟩
  have he : bs = as.map fun a => ((u.ctl me).cap (ρ a)).loc := by
    clear hn hb
    induction h with
    | nil => rfl
    | cons h _ ih => rw [List.map_cons, h.2, ← ih]
  have hw' : ∀ a ∈ as, a ∈ W ∧ R.arr a ≠ none := by
    clear hn hb he
    induction h with
    | nil => exact nofun
    | cons h _ ih =>
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact h.1
      · exact ih a ha
  subst he
  rw [List.map_map]
  refine owned_sum _ vs s as (hn.of_map _ fun _ _ h he => h (he ▸ rfl)) fun a ha => ?_
  obtain ⟨h1, h2⟩ := hw' a ha
  obtain ⟨ws, hws⟩ := Option.ne_none_iff_exists'.mp h2
  obtain ⟨v, hv, n, l, h3, h4, h5⟩ := ho a ws hws
  obtain ⟨x, h6, h7, _⟩ := hu.arr a h1 ws hws
  refine ⟨v, hv, n, l, h3, h4, ?_⟩
  show sizeAt u.ref _ = _
  rw [sizeAt, h6.1, ← h5]
  exact h7

/-- A change that creates no cell and leaves the handles with an array. -/
theorem Covers.same (hc : Covers ρ W M R u me) (hm : ∀ b x, Mine v.ref b x me → Mine u.ref b x me)
    (h1 : ∀ a ∈ W, R.arr a ≠ none → S.arr a ≠ none) (h2 : ∀ a ∈ W, R.arr a ≠ none → (v.ctl me).cap (ρ a) =
        (u.ctl me).cap (ρ a)) :
    Covers ρ W M S v me where
  cover b x hx := by
    obtain ⟨a, ha, hr, hl⟩ := hc.cover b x (hm b x hx)
    exact ⟨a, ha, h1 a ha hr, by rw [h2 a ha hr]; exact hl⟩
  room bs hn hb := by
    have : bs.map (sizeAt v.ref) = bs.map (sizeAt u.ref) := List.map_congr_left fun b hm' => by
      obtain ⟨x, hx⟩ := hb b hm'
      rw [sizeAt, sizeAt, hx.1, (hm b x hx).1]
    rw [this]
    exact hc.room bs hn fun b hm' => let ⟨x, hx⟩ := hb b hm'; ⟨x, hm b x hx⟩

theorem Covers.near {D : Reg → Prop} (hc : Covers ρ W M R u me) (h : Near decl hw D u v me mo) : Covers ρ W M R v me :=
  hc.same h.firm.mine (fun _ _ => id) fun a _ _ => congrFun h.cap (ρ a)

/-- After the line `stop` no cell of the program is left. -/
theorem Covers.bare (hc : Covers ρ W M R u me) (h : ∀ a, R.arr a = none) (b : Loc)
    (x : Ref.Cell) : ¬ Mine u.ref b x me :=
  fun hx => let ⟨a, _, h1, _⟩ := hc.cover b x hx; h1 (h a)

theorem setArr_ne {a b : Nat} {ws : Option (List Nat)} (h : R.arr b ≠ none) (hw' : b = a → ws ≠ none) :
    (R.setArr a ws).arr b ≠ none := by
  show upd R.arr a ws b ≠ none
  rw [upd]
  split
  · rename_i he
    exact hw' he
  · exact h

theorem setArr_ne' (a : Nat) (ws : List Nat) : (R.setArr a (some ws)).arr a ≠ none := by
  rw [setArr_arr]
  exact nofun

/-- A line but `stop` on machine A leaves the cells behind the handles. -/
theorem did_covers {a : Atom} (hc : Calm decl hw) (hn : Names ρ t W) (hr : ∀ r ∈ a.writes ++ a.reads, r ∈ W)
    (hu : Carries decl hw ρ W R u me mo) (hv : Covers ρ W M R u me) (hi : InHand M a R) (hd : a.Does R tr S)
    (h : Acts code hw u (a.instr ρ) tr v me) : Covers ρ W M S v me := by
  obtain ⟨d, tl, r, rd, h1, h2, h3⟩ := h
  generalize hl : v.ctl me = l at h1
  cases hd with
  | @load x a i w ws h4 h5 =>
    cases h1
    exact hv.same (by rw [h2]; exact fun _ _ => id) (fun _ _ => id) fun _ _ _ => by rw [hl]; rfl
  | @store a i w ws h4 h5 =>
    cases h1
    exact hv.same (by rw [h2]; exact fun _ _ => id) (fun _ _ h => setArr_ne h fun _ => nofun) fun _ _ _ => by rw [hl]; rfl
  | more hd =>
    cases hd with
    | started | notStarted =>
      cases h1 <;> exact hv.same (by rw [h2]; exact fun _ _ => id) (fun _ _ => id) fun _ _ _ => by rw [hl]; rfl
    | _ =>
      cases h1
      exact hv.same (by rw [h2]; exact fun _ _ => id) (fun _ _ => id) fun _ _ _ => by rw [hl]; rfl
  | send | ask | present | payload | assert | take =>
    cases h1
    exact hv.same (by rw [h2]; exact fun _ _ => id) (fun _ _ => id) fun _ _ _ => by rw [hl]; rfl
  | @free a ws h4 =>
    cases h1
    have hold : ∀ b x, Mine v.ref b x me → b ≠ ((u.ctl me).cap (ρ a)).loc ∧ Mine u.ref b x me := fun b x hx => by
      rw [h2] at hx
      by_cases hb : b = ((u.ctl me).cap (ρ a)).loc
      · have h5 := (if_pos hb).symm.trans hx.1
        obtain ⟨y, _, rfl⟩ := Option.map_eq_some_iff.mp h5
        exact absurd hx.2.1 nofun
      · exact ⟨hb, (if_neg hb).symm.trans hx.1, hx.2⟩
    have hcap : ∀ b, (v.ctl me).cap (ρ b) = (u.ctl me).cap (ρ b) := fun b => by rw [hl]; rfl
    have := hv.same (v := v) (fun b x hx => (hold b x hx).2) (fun _ _ => id) fun b _ _ => hcap b
    refine ⟨fun b x hx => ?_, this.room⟩
    obtain ⟨c, h5, h6, h7⟩ := this.cover b x hx
    refine ⟨c, h5, setArr_ne h6 fun he => absurd ?_ (hold b x hx).1, h7⟩
    rw [← h7, he, hcap]
  | @refused a s w h4 =>
    have hne : ∀ b, R.arr b ≠ none → b ≠ a := fun b h he => h (he ▸ hi.1)
    cases h1 with
    | allocSFail =>
      refine hv.same (by rw [h2]; exact fun _ _ => id) (fun b _ h => setArr_ne h fun he => absurd he (hne b h))
        fun b hb h => ?_
      rw [hl]
      exact if_neg fun he => hne b h (hn.inj b hb a (hr a (.head _)) he)
    | allocS => exact absurd (Exchange.room.inj (List.cons.inj h3).1).2 Bool.false_ne_true
    | allocSFresh =>
      have hz : hw.zeroesFresh = false := by assumption
      rw [hc.zeroes] at hz
      cases hz
  | @granted a s w h4 =>
    have hne : ∀ b, R.arr b ≠ none → b ≠ a := fun b h he => h (he ▸ hi.1)
    have ha : a ∈ W := hr a (.head _)
    have hreg : ((u.ctl me).atJoin code).reg (ρ w) = R.num w := hu.num w (hr w (.tail _ (.tail _ (.head _))))
    cases h1 with
    | allocSFail => exact absurd (Exchange.room.inj (List.cons.inj h3).1).2.symm Bool.false_ne_true
    | allocSFresh =>
      have hz : hw.zeroesFresh = false := by assumption
      rw [hc.zeroes] at hz
      cases hz
    | allocS _ _ _ _ _ _ _ _ base g1 g2 g3 g4 g5 g6 =>
      rw [hreg] at h2 g1 g3 g5
      have hold : ∀ b, b ≠ base → ∀ x, Mine v.ref b x me → Mine u.ref b x me := fun b hb x hx => by
        rw [h2] at hx
        exact ⟨(if_neg hb).symm.trans hx.1, hx.2.1, (if_neg fun h => hb h.1).symm.trans hx.2.2⟩
      have hsize : ∀ b, b ≠ base → sizeAt v.ref b = sizeAt u.ref b := fun b hb => by
        rw [h2]
        exact congrArg (fun c : Option Ref.Cell => c.elim 0 Ref.Cell.size) (if_neg hb)
      have hnew : sizeAt v.ref base = R.num w := by
        rw [h2]
        exact congrArg (fun c : Option Ref.Cell => c.elim 0 Ref.Cell.size) (if_pos rfl)
      have hsum : ∀ bs : List Loc, base ∉ bs → bs.map (sizeAt v.ref) = bs.map (sizeAt u.ref) := fun bs hb =>
        List.map_congr_left fun b hm => hsize b fun he => hb (he ▸ hm)
      refine ⟨fun b x hx => ?_, fun bs hbs hb => ?_⟩
      · by_cases he : b = base
        · refine ⟨a, ha, setArr_ne' _ _, ?_⟩
          rw [hl, show Ctl.cap _ (ρ a) = _ from if_pos rfl, he]
        · obtain ⟨c, h5, h6, h7⟩ := hv.cover b x (hold b he x hx)
          refine ⟨c, h5, setArr_ne h6 fun h => absurd h (hne c h6), ?_⟩
          rw [hl, show Ctl.cap _ (ρ c) = _ from if_neg fun h => hne c h6 (hn.inj c h5 a ha h)]
          exact h7
      · by_cases he : base ∈ bs
        · obtain ⟨_, vs, s, ho, _, _, hle⟩ := hi
          have hnot : base ∉ bs.erase base := fun h => (hbs.mem_erase_iff.mp h).1 rfl
          rw [((List.perm_cons_erase he).map _).sum_nat, List.map_cons, List.sum_cons, hnew, hsum _ hnot]
          have := held_sum hu hv ho (hbs.erase base) fun b hm => by
            obtain ⟨h5, h6⟩ := hbs.mem_erase_iff.mp hm
            obtain ⟨x, hx⟩ := hb b h6
            exact ⟨x, hold b h5 x hx⟩
          have := le_wholePages (R.num w)
          omega
        · rw [hsum bs he]
          exact hv.room bs hbs fun b hm => by
            obtain ⟨x, hx⟩ := hb b hm
            exact ⟨x, hold b (fun h => he (h ▸ hm)) x hx⟩

end Gabbro.Core.Lang.M0a
