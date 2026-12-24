module

public import Core.Lang.M0a.Proofs.B.Lock.Own
public import Core.Lang.M0a.Proofs.Run.Act

/-
  Every cell the program created and did not free is behind a handle register of the text, and together they fit into
  the memory the text declares.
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

theorem mem_map_choice {α β : Type} {P : α → β → Prop} : ∀ l : List α, (∀ a ∈ l, ∃ b, P a b) →
    ∃ m : List β, List.Forall₂ P l m
  | [], _ => ⟨[], .nil⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨m, hm⟩ := mem_map_choice l fun a ha => h a (List.mem_cons_of_mem _ ha)
    exact ⟨b :: m, .cons hb hm⟩

/-- The live cells of the program are at most as large as the arrays behind the handles. -/
theorem held_sum {n : Nat} (hu : Carries decl hw ρ W R u me mo) (hc : Covers ρ W M R u me) (hr : RoomFor M R n)
    {bs : List Loc} (hn : bs.Nodup) (hb : ∀ b ∈ bs, ∃ x, Mine u.ref b x me) : (bs.map (sizeAt u.ref)).sum + n ≤ M := by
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
  have h1 : as.map (sizeAt u.ref ∘ fun a => ((u.ctl me).cap (ρ a)).loc) =
      as.map fun a => ((R.arr a).map List.length).getD 0 := List.map_congr_left fun a ha => by
    obtain ⟨h1, h2⟩ := hw' a ha
    obtain ⟨ws, hws⟩ := Option.ne_none_iff_exists'.mp h2
    obtain ⟨x, h6, h7, _⟩ := hu.arr a h1 ws hws
    show sizeAt u.ref _ = _
    rw [sizeAt, h6.1, hws]
    exact h7
  rw [List.map_map, h1]
  exact Nat.le_trans (Nat.add_le_add (sum_wholePages _ as) (le_wholePages n))
    (hr as (hn.of_map _ fun _ _ h he => h (he ▸ rfl)))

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

/-- The context gets one cell, at `base` and behind the empty register `a`, and there is room for it. -/
theorem Covers.gain {a base n : Nat} (hu : Carries decl hw ρ W R u me mo) (hv : Covers ρ W M R u me) (ha : a ∈ W)
    (hra : R.arr a = none) (hold : ∀ b, b ≠ base → ∀ x, Mine v.ref b x me → Mine u.ref b x me)
    (hsize : ∀ b, b ≠ base → sizeAt v.ref b = sizeAt u.ref b) (hnew : sizeAt v.ref base = n)
    (hcap : ((v.ctl me).cap (ρ a)).loc = base) (hcaps : ∀ c ∈ W, c ≠ a → (v.ctl me).cap (ρ c) = (u.ctl me).cap (ρ c))
    (hS : S.arr a ≠ none) (hSs : ∀ c, c ≠ a → R.arr c ≠ none → S.arr c ≠ none) (hr : RoomFor M R n) :
    Covers ρ W M S v me := by
  have hne : ∀ b, R.arr b ≠ none → b ≠ a := fun b h he => h (he ▸ hra)
  have hsum : ∀ bs : List Loc, base ∉ bs → bs.map (sizeAt v.ref) = bs.map (sizeAt u.ref) := fun bs hb =>
    List.map_congr_left fun b hm => hsize b fun he => hb (he ▸ hm)
  refine ⟨fun b x hx => ?_, fun bs hbs hb => ?_⟩
  · by_cases he : b = base
    · exact ⟨a, ha, hS, hcap.trans he.symm⟩
    · obtain ⟨c, h5, h6, h7⟩ := hv.cover b x (hold b he x hx)
      exact ⟨c, h5, hSs c (hne c h6) h6, by rw [hcaps c h5 (hne c h6)]; exact h7⟩
  · by_cases he : base ∈ bs
    · have hnot : base ∉ bs.erase base := fun h => (hbs.mem_erase_iff.mp h).1 rfl
      rw [((List.perm_cons_erase he).map _).sum_nat, List.map_cons, List.sum_cons, hnew, hsum _ hnot]
      have := held_sum hu hv hr (hbs.erase base) fun b hm => by
        obtain ⟨h5, h6⟩ := hbs.mem_erase_iff.mp hm
        obtain ⟨x, hx⟩ := hb b h6
        exact ⟨x, hold b h5 x hx⟩
      omega
    · rw [hsum bs he]
      exact hv.room bs hbs fun b hm => by
        obtain ⟨x, hx⟩ := hb b hm
        exact ⟨x, hold b (fun h => he (h ▸ hm)) x hx⟩

/-- An allocation leaves the cells behind the handles, and puts the new one there. -/
theorem Covers.alloc {a s w p : Nat} (hc : Calm decl hw) (hn : Names ρ t W) (ha : a ∈ W) (hw' : w ∈ W)
    (hu : Carries decl hw ρ W R u me mo) (hv : Covers ρ W M R u me) (hra : R.arr a = none)
    (hr : RoomFor M R (R.num w)) {g : Bool} {m : Nat} (htr : tr = [.room m g])
    (hS : g = true → S.arr a ≠ none) (hSs : ∀ c, c ≠ a → R.arr c ≠ none → S.arr c ≠ none)
    (h : Acts code hw u (.allocS (ρ a) (ρ s) (ρ w) 0 0 p (fun _ => some (0, 1)) false) tr v me) :
      Covers ρ W M S v me := by
  have hne : ∀ b, R.arr b ≠ none → b ≠ a := fun b h he => h (he ▸ hra)
  have hreg : ((u.ctl me).atJoin code).reg (ρ w) = R.num w := hu.num w hw'
  obtain ⟨d, tl, r, rd, h1, h2, h3, _⟩ := h
  generalize hl : v.ctl me = l at h1
  cases h1 with
  | allocSFail =>
    refine hv.same (by rw [h2]; exact fun _ _ => id) (fun b _ h => hSs b (hne b h) h) fun b hb h => ?_
    rw [hl]
    exact if_neg fun he => hne b h (hn.inj b hb a ha he)
  | allocSFresh =>
    have hz : hw.zeroesFresh = false := by assumption
    rw [hc.zeroes] at hz
    cases hz
  | allocS _ _ _ _ _ _ _ _ base g1 g2 g3 g4 g5 g6 =>
    rw [hreg] at h2 g1 g3 g5
    have hg : g = true := (Exchange.room.inj (List.cons.inj (htr.symm.trans h3)).1).2
    refine hv.gain hu ha hra (fun b hb x hx => ?_) (fun b hb => ?_) ?_ ?_ (fun c hcw hca => ?_) (hS hg) hSs hr
      (base := base)
    · rw [h2] at hx
      exact ⟨(if_neg hb).symm.trans hx.1, hx.2.1, by
        rw [← hx.2.2]
        symm
        refine owner_eq ?_ rfl
        exact if_neg fun h => hb h.1⟩
    · rw [h2]
      exact congrArg (fun c : Option Ref.Cell => c.elim 0 Ref.Cell.size) (if_neg hb)
    · rw [h2]
      exact congrArg (fun c : Option Ref.Cell => c.elim 0 Ref.Cell.size) (if_pos rfl)
    · rw [hl, show Ctl.cap _ (ρ a) = _ from if_pos rfl]
    · rw [hl]
      exact if_neg fun h => hca (hn.inj c hcw a ha h)

/-- A lock that is taken puts its place behind its register. -/
theorem Covers.lock {l n : Nat} {x : Option Nat} (hu : Carries decl hw ρ W R u me .many) (hv : Covers ρ W M R u me)
    (hf : R.key l = true ∨ me = 0 ∨ l = 0) (hr : R.key l = true → RoomFor M R 1) (hx : R.Finds l x)
    (h : Acts code hw u (.lock l n) tr v me) : Covers ρ W M (R.took l n x) v me := by
  obtain ⟨d, tl, r, rd, h1, h2, _, hnw⟩ := h
  generalize hl : v.ctl me = m at h1
  cases h1 with
  | lockWait => exact absurd trivial hnw
  | lock _ _ g1 g2 =>
    have hL := hu.locks rfl
    have hr' := relocked_take (s := u.ref) (l := l) (c := me) (n := n)
    have hcap : (v.ctl me).cap = (u.ctl me).cap := by rw [hl]; rfl
    rcases hL.finds hu.world hf with ⟨g3, _, _⟩ | ⟨g3, _, g4⟩ <;> rw [Regs.Finds, g3] at hx
    · obtain ⟨w, rfl⟩ := Option.isSome_iff_exists.mp hx.1
      obtain ⟨hlw, _, _, y, g5, _⟩ := hL.key l g3
      have hra : R.arr l = none := by
        refine Classical.byContradiction fun hra => ?_
        obtain ⟨z, hz⟩ := hu.owned l hlw hra
        exact hz.unlocked (fun r h => by rw [g1] at h; cases h) (by
          have := hz.1.symm.trans g5.1
          cases this
          exact g5.2.2)
      refine hv.gain hu hlw hra (fun b hb z hz => ?_) (fun b _ => by rw [h2]; rfl) (n := 1)
        (base := ((u.ctl me).cap (ρ l)).loc) ?_ (by rw [hcap]) (fun c _ _ => by rw [hcap]) (by
          show upd R.arr l (some [w]) l ≠ none
          rw [upd, if_pos rfl]
          exact nofun) (fun c hcl h => by
          show upd R.arr l (some [w]) c ≠ none
          rw [upd, if_neg hcl]
          exact h) (hr g3)
      · rw [h2] at hz
        have hz' : Mine (Step.apply u.ref (.lockAcquire me l n)) b z me := hz
        refine (hr'.mine fun h => hb ?_).mp hz'
        exact hu.world.single l b _ z y ⟨hz.1, hz.2.1, h⟩ g5
      · rw [h2]
        show (u.ref.cells _).elim 0 Ref.Cell.size = 1
        rw [g5.1]
        exact (hu.world.small _ _ _ g5).1
    · have : x = none := Option.not_isSome_iff_eq_none.mp fun h => by rw [h] at hx; cases hx.1
      subst this
      refine hv.same (fun b z hz => ?_) (fun _ _ => id) fun _ _ _ => by rw [hcap]
      rw [h2] at hz
      have hz' : Mine (Step.apply u.ref (.lockAcquire me l n)) b z me := hz
      exact (hr'.mine fun h => g4 b z ⟨hz.1, hz.2.1, h⟩).mp hz'

/-- A lock that is given back takes its place from behind its register. -/
theorem Covers.unlock {l : Nat} {x : Option Nat} (hu : Carries decl hw ρ W R u me .many) (hv : Covers ρ W M R u me)
    (h0 : R.mine l ≠ none) (h : Acts code hw u (.unlock l) tr v me) (hx : R.Leaves l x) :
    Covers ρ W M (R.gave l x) v me := by
  obtain ⟨d, tl, r, rd, h1, h2, _⟩ := h
  generalize hl : v.ctl me = m at h1
  cases h1
  have hL := hu.locks rfl
  obtain ⟨n, h0⟩ := Option.ne_none_iff_exists'.mp h0
  have hr' := relocked_give (s := u.ref) (l := l) (c := me)
  have hcap : (v.ctl me).cap = (u.ctl me).cap := by rw [hl]; rfl
  have hold : ∀ b z, Mine v.ref b z me → lockOf u.ref b z ≠ some l ∧ Mine u.ref b z me := fun b z hz => by
    rw [h2] at hz
    have hz' : Mine (Step.apply u.ref (.lockRelease me l)) b z me := hz
    have := hz'.unlocked (l := l) fun r h => by rw [give_locks ((hL.mine l n).mpr h0)] at h; cases h
    rw [hr'.lockOf] at this
    exact ⟨this, (hr'.mine this).mp hz'⟩
  have hs := hv.same (v := v) (S := R) (fun b z hz => (hold b z hz).2) (fun _ _ => id) fun _ _ _ => by rw [hcap]
  refine ⟨fun b z hz => ?_, hs.room⟩
  obtain ⟨c, h5, h6, h7⟩ := hs.cover b z hz
  refine ⟨c, h5, ?_, h7⟩
  cases x with
  | none => exact h6
  | some w =>
    show upd R.arr l none c ≠ none
    rw [upd, if_neg fun hcl => ?_]
    · exact h6
    · subst hcl
      obtain ⟨_, _, _, y, g5, _⟩ := hL.key c hx.1
      rw [hcap] at h7
      rw [h7] at g5
      have := (hold b z hz).2.1.symm.trans g5.1
      cases this
      exact (hold b z hz).1 g5.2.2

/-- A line but `stop` on machine A leaves the cells behind the handles. -/
theorem did_covers {a : Atom} (hc : Calm decl hw) (hn : Names ρ t W) (hr : ∀ r ∈ a.writes ++ a.reads, r ∈ W)
    (hu : Carries decl hw ρ W R u me mo) (hv : Covers ρ W M R u me) (hi : InHand M me a R) (hd : a.Does R tr S)
    (h : Acts code hw u (a.instr ρ) tr v me) (hf : a.Fit decl mo me R := by exact .off) : Covers ρ W M S v me := by
  have ha := h
  obtain ⟨d, tl, r, rd, h1, h2, h3, hnw⟩ := h
  generalize hl : v.ctl me = l at h1
  cases hd with
  | @load x a i w ws h4 h5 =>
    cases h1
    exact hv.same (by rw [h2]; exact fun _ _ => id) (fun _ _ => id) fun _ _ _ => by rw [hl]; rfl
  | @store a i w ws h4 h5 =>
    cases h1
    exact hv.same (by rw [h2]; exact fun _ _ => id) (fun _ _ h => setArr_ne h fun _ => nofun)
      fun _ _ _ => by rw [hl]; rfl
  | more hd =>
    cases hd with
    | started | notStarted =>
      cases h1 <;> exact hv.same (by rw [h2]; exact fun _ _ => id) (fun _ _ => id) fun _ _ _ => by rw [hl]; rfl
    | lock _ _ hx =>
      obtain ⟨rfl, hf⟩ := hf
      exact hv.lock hu hf hi.1 hx ha
    | unlock h0 hx =>
      obtain ⟨rfl, _⟩ := hf
      exact hv.unlock hu h0 ha hx
    | @placed l s w _ h4 h5 h6 =>
      exact hv.alloc hc hn (hr l (.head _)) (hr w (.tail _ (.tail _ (.head _)))) hu hi.1.1 hi.1.2 rfl
        (fun _ => setArr_ne' l [0]) (fun c hca h => setArr_ne h fun he => absurd he hca) ha
    | @notPlaced l s w _ h4 h5 h6 =>
      exact hv.alloc hc hn (hr l (.head _)) (hr w (.tail _ (.tail _ (.head _)))) hu hi.1.1 hi.1.2 (g := false) rfl nofun
        (fun c hca h => setArr_ne h fun he => absurd he hca) ha
    | pick _ _ h6 =>
      cases h1
      exact hv.same (by rw [h2]; exact fun _ _ => id) (fun _ _ => id) fun b _ hb => absurd (h6 b) hb
    | join | mark | require | share | give =>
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
    exact hv.alloc hc hn (hr a (.head _)) (hr w (.tail _ (.tail _ (.head _)))) hu hi.1.1 hi.1.2 (g := false) rfl nofun
      (fun c hca h => setArr_ne h fun he => absurd he hca) ha
  | @granted a s w h4 =>
    exact hv.alloc hc hn (hr a (.head _)) (hr w (.tail _ (.tail _ (.head _)))) hu hi.1.1 hi.1.2 rfl
      (fun _ => setArr_ne' _ _) (fun c hca h => setArr_ne h fun he => absurd he hca) ha

end Gabbro.Core.Lang.M0a
