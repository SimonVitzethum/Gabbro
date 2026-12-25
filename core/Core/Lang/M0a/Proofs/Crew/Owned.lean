module

public import Core.Lang.M0a.Proofs.B.Blocks
public import Core.Lang.M0a.Proofs.Decls.More

/-
  The arrays in the lines of a start, a wait and a lock have their owners: the place of a lock belongs to the
  variable of the lock while it is held.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {d : Decls} {num : Numbers} {f : Form} {on : f.on = true} {xs : List Name} {es : List Num} {b h k : Body}
  {vs : Homes} {s t : Vals} {R S T : Regs} {n c l : Nat} {M : Nat} {E : Regs → Prop}

/-- The place of a lock that is taken belongs to the variable of the lock. -/
theorem Own.taken (h : Own vs s R) {z y : Name} {r v w : Nat} (hS : S.arr = upd R.arr l (some [w])) :
    Own ((y, .word r) :: (z, .cell l) :: vs) ((y, .word v) :: (z, .cell l) :: s) S := by
  intro a ws ha
  rw [hS] at ha
  by_cases he : a = l
  · subst he
    rw [upd, if_pos rfl] at ha
    cases ha
    exact ⟨((z, .cell a), (z, .cell a)), by
      rw [List.zip_cons_cons, List.zip_cons_cons]; exact List.mem_cons_of_mem _ List.mem_cons_self,
        .inr ⟨rfl, rfl, rfl⟩⟩
  · rw [upd, if_neg he] at ha
    exact (h.cons _ _).cons _ _ a ws ha

/-- A lock that is given back leaves the arrays of the others. -/
theorem Own.given {z y : Name} {r : Nat} {a c : Name × Val} (h : Own ((y, .word r) :: (z, .cell l) :: vs) (a :: c :: t)
    S)
    (hl : T.arr l = none) (hT : ∀ b, b ≠ l → T.arr b = S.arr b) : Own vs t T := by
  intro b ws hb
  have hne : b ≠ l := fun he => by rw [he, hl] at hb; cases hb
  obtain ⟨v, hv, ho⟩ := h b ws ((hT b hne).symm.trans hb)
  rw [List.zip_cons_cons, List.zip_cons_cons] at hv
  rcases List.mem_cons.mp hv with rfl | hv
  · rcases ho with ⟨_, _, h1, _⟩ | ⟨h1, _⟩ <;> cases h1
  · rcases List.mem_cons.mp hv with rfl | hv
    · rcases ho with ⟨_, _, h1, _⟩ | ⟨h1, _⟩
      · cases h1
      · cases h1
        exact absurd rfl hne
    · exact ⟨v, hv, ho⟩

theorem fine_shares (hr : R.num n ≠ me) : ∀ {ls : List Nat}, Fine (InHand M me) (fun S => S = R) R (shareAll n ls)
  | [] => fine_done rfl
  | _ :: _ => fine_atom hr fun ev S hd => by
    cases hd with
    | more hd => cases hd; exact fine_shares hr

/-- The lines of a start, with or without places for the new context. -/
theorem fine_begin {k : KCode} {hs : (Extra.spawn (n + 1) n 0).on = true} (hk : Keys num vs R)
    (ht : num.At me) (hr : R.num n = c) (hv : num.gifts c = [] ∨ vs.cells = [])
      (h : ∀ st : Bool, Fine (InHand M me) E (R.set (n + 1) (bit st)) k) :
    Fine (InHand M me) E R (spawnLines num c n hs k) := by
  cases he : num.gifts c with
  | nil =>
    rw [spawnLines, he]
    refine fine_atom rfl fun ev S hd => ?_
    cases hd with
    | more hd =>
      cases hd with
      | started => exact h true
      | notStarted => exact h false
  | cons l ls =>
    rw [spawnLines, he]
    dsimp only
    rw [he] at hv
    have hm : R.mine 0 = none := by
      rw [hk.mine, if_neg (by rw [hv.resolve_left nofun]; exact List.not_mem_nil)]
    refine fine_atom ⟨fun h => absurd (hk.gate.symm.trans h) nofun, .inr (.inr rfl)⟩ fun ev S hd => ?_
    cases hd with
    | more hd =>
    cases hd with
    | @lock _ _ w _ _ hw =>
    cases w with
    | some w => exact absurd (hw.1.trans hk.gate) nofun
    | none =>
    have rest : ∀ st : Bool, Fine (InHand M me) E ((R.took 0 0 none).set (n + 1) (bit st)) (.cond (n + 1)
        (shareAll n (l :: ls).reverse) (.atom (.more (.unlock 0) rfl) k)) := fun st => by
      refine fine_cond (E' := fun S => S = (R.took 0 0 none).set (n + 1) (bit st)) ?_ ?_
      · split
        · exact fine_done rfl
        · exact fine_shares (by
            rw [set_num_ne _ _ (Nat.ne_of_lt (Nat.lt_succ_self n))]
            exact fun h => ht.gifts c (by rw [he]; exact nofun) (hr.symm.trans h))
      · rintro _ rfl
        refine fine_atom (.inr (.inr rfl)) fun ev S hd => ?_
        cases hd with
        | more hd =>
        cases hd with
        | @unlock _ w _ hw =>
        cases w with
        | none => rw [gate_back hm]; exact h st
        | some w => exact absurd (hw.1.symm.trans hk.gate) nofun
    refine fine_atom rfl fun ev S hd => ?_
    cases hd with
    | more hd =>
      cases hd with
      | started => exact rest true
      | notStarted => exact rest false

theorem owned_more (hd : d.Fits num) (hn : num.Small) (hs : num.At me)
    (ihb : Owned d num me b) (ihh : Owned d num me h) (ih : Owned d num me k) :
    Owned d num me (.more f on xs es b h k) := by
  intro p ps s ms vs n R hc ⟨σ, hp⟩ hf ho
  cases more_ok hc with
  | @start j w b _ _ he h0 h5 hk =>
    obtain ⟨R1, hR1⟩ : ∃ R1, R1 = R.set n (num j) := ⟨_, rfl⟩
    have e1 : R1.num n = num j := by rw [hR1]; exact set_val _ (hn.word j)
    have hf1 : ∀ st z, Fit num vs (n + 3) s ((R1.set (n + 1) st).set (n + 2) z) := fun st z => by
      rw [hR1]
      exact ((hf.word (w := num j) (Nat.le_refl n)).word (Nat.le_refl _)).word (Nat.le_refl _)
    have ho1 : ∀ st z, Own vs s ((R1.set (n + 1) st).set (n + 2) z) := fun st z => ho.same (by rw [hR1]; rfl)
    have h1 : ∀ st z r, r < n + 1 → ((R1.set (n + 1) st).set (n + 2) z).num r = R1.num r := fun st z r hr =>
      (set_num_ne _ _ (Nat.ne_of_lt (Nat.lt_succ_of_lt hr))).trans (set_num_ne _ _ (Nat.ne_of_lt hr))
    have h2 : ∀ st z r, r < n → ((R1.set (n + 1) st).set (n + 2) z).num r = R.num r := fun st z r hr => by
      rw [h1 st z r (Nat.lt_succ_of_lt hr), hR1]
      exact set_num_ne R _ (Nat.ne_of_lt hr)
    have hlow := low_le num h vs (n + 3)
    have hv : vs.cells = [] := hf.hold.cells.symm.trans (hp.vars.cells.trans (List.isEmpty_iff.mp h0))
    refine fine_set ?_
    rw [show (KExpr.lit (num j)).val R = num j from Nat.mod_eq_of_lt (hn.word j), ← hR1]
    refine fine_begin (vs := vs) (by rw [hR1]; exact hf.keys.set _ _) hs e1 (.inr hv) fun st => ?_
    cases st with
    | true =>
      refine fine_set ?_
      rw [show (KExpr.reg (n + 1)).isZero.val (R1.set (n + 1) (bit true)) = 0 from
        isZero_reg (w := 1) (set_val _ one_lt_word)]
      refine fine_cond (E' := fun T => T = (R1.set (n + 1) (bit true)).set (n + 2) 0)
        (by rw [if_pos (set_val _ word_pos)]; exact fine_done rfl) ?_
      rintro _ rfl
      have hg := (hf1 (bit true) 0).consFrom hf.below hf.low (x := j) (v := .ctx (num j)) (o := .ctx n)
        (m := (h.low num vs (n + 3)).2)
        ((h1 _ _ _ (Nat.lt_succ_self n)).trans e1) hlow fun c hc => by
          rw [List.mem_singleton.mp hc]
          exact ⟨Nat.le_refl n, Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos 2)) hlow⟩
      refine (ih hk ⟨σ, hp.cons (l := ⟨j, .ctx, .const 0⟩) (v := .ctx (num j)) ⟨rfl, hp.base, (zero_word hp.sat).2,
          trivial⟩
        (newName_ok h5) (by
          rw [held_cons, show held [⟨j, .ctx, .const 0⟩] = 0 from rfl, Nat.zero_add]
          exact hp.room)⟩ hg ((ho1 _ _).cons _ _)).mono fun T h => ?_
      exact h.tail (fun _ _ hr => ⟨_, .started hr⟩) (Nat.le_trans (Nat.le_add_right n 3) hlow)
        (fun c hc => Nat.le_of_eq (congrArg Prod.snd (List.mem_singleton.mp hc)).symm) fun r hr _ => h2 _ _ r hr
    | false =>
      refine fine_set ?_
      rw [show (KExpr.reg (n + 1)).isZero.val (R1.set (n + 1) (bit false)) = 1 from
        isZero_reg (w := 0) (set_val _ word_pos)]
      refine fine_cond (E' := fun _ => False) ?_ fun _ h => h.elim
      rw [if_neg (by rw [set_val _ one_lt_word]; exact Nat.one_ne_zero)]
      refine (ihh he ⟨σ, hp⟩ (hf1 (bit false) 1) (ho1 _ _)).mono fun T h => ?_
      obtain ⟨_, _, _, hr, _⟩ := h
      obtain ⟨q, hq, _⟩ := (good_all hd _ he ⟨σ, hp⟩ hr).2 _ rfl
      cases hq
  | @wait j _ _ b _ _ hs h0 hk =>
    have hj : ∃ c, s.context j = some c := by
      obtain ⟨v, hv, hi⟩ := hp.vars.find hs
      have hi := hi.fits
      cases v with
      | ctx c => exact ⟨c, by rw [Vals.context, hv]⟩
      | _ => exact hi.elim
    obtain ⟨c, hj⟩ := hj
    obtain ⟨hx, _⟩ := hf.hold.context hj
    have hf' := hf.put (S := R) (v := .gone) hx trivial (fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩) hf.words hf.keys
    have hv : vs.cells = [] := hf.hold.cells.symm.trans (hp.vars.cells.trans (List.isEmpty_iff.mp h0))
    refine fine_atom (fun l => by rw [hf.keys.mine, hv, if_neg List.not_mem_nil]) fun ev S hd => ?_
    cases hd with
    | more hd =>
    cases hd
    refine (ih hk ⟨σ, hp.gone⟩ hf' ?_).mono fun T h => ?_
    · refine ho.put hf.hold hx (fun _ _ => rfl) fun b m us hb _ => ?_
      cases hb
    · exact h.weaken (fun _ _ hr => ⟨_, .waited hj hr⟩) (Nat.le_refl n) fun r _ _ => rfl
  | @lock z x _ l b us r w m _ hl h1 h2 h3 hb hu hg hk =>
    obtain ⟨rfl, hl⟩ := hd.locks hl
    have hw0 : num x ∉ vs.cells := fun h => Nat.lt_irrefl _ (h1 _ (by rw [← hp.vars.cells, hf.hold.cells]; exact h))
    refine fine_atom ⟨fun _ => ho.roomLock hf.keys (Nat.le_trans hp.vars.held hp.room) hl hw0,
      .inl (hf.keys.key _ hl)⟩ fun ev S hd' => ?_
    cases hd' with
    | more hd' =>
    cases hd' with
    | @lock _ _ v _ _ hv =>
    cases v with
    | none => exact absurd (hv.1.trans (hf.keys.key _ hl)) nofun
    | some v =>
    obtain ⟨hf', hT⟩ := hf.taken z hl hw0 (hv.2 v rfl)
    let l := num x
    let vs' : Homes := (guarded z, .word (n + 1)) :: (z, .cell l) :: vs
    have hm : n + 2 ≤ (b.low num vs' (n + 2)).2 := low_le num b vs' (n + 2)
    refine fine_set ?_
    rw [show (KExpr.lit 0).val (R.took l l (some v)) = 0 from Nat.zero_mod _]
    refine fine_load (R := (R.took l l (some v)).set n 0) (w := v) (ws := [v]) (if_pos rfl) (by
      rw [set_val n word_pos]; rfl) trivial ?_
    refine fine_app (ihb hb (locked_in hp h2 h3 (hv.2 v rfl)) hf' (ho.taken rfl)) ?_
    rintro U ⟨tr, us', s', h4, h5, h6, h7⟩
    obtain ⟨y, c, w', hr1, hw', hy, hm2, hk2, hfk, hkeep⟩ := hf.given hl hw0 hT h5 hm
    have hgood := (good_all hd b hb (locked_in hp h2 h3 (hv.2 v rfl)) h4).2 _ rfl
    have ho2 : Own vs' (s'.leave (s.length + 2)) U := by
      obtain ⟨u, hu', h8⟩ := hgood
      obtain ⟨_, _, h9⟩ := mapM_there hu u hu'
      obtain ⟨q, h9, _⟩ := bind_ok h9
      have he : p.vars.length + 2 = vs'.length := congrArg (· + 2) (hp.vars.length.trans hf.hold.length)
      rw [he] at h9
      rw [show s.length + 2 = vs'.length from congrArg (· + 2) hf.hold.length]
      exact h6.leave h7 h8 h9
    rw [hr1] at ho2
    have hbk := locked_out hgood hu (by rw [hp.vars.length]; exact hr1)
    generalize (b.low num vs' (n + 2)).2 = m' at hm hfk hkeep ⊢
    have e0 : (U.set m' 0).num m' = 0 := set_val _ word_pos
    have e1 : (U.set m' 0).num (n + 1) = y := (set_num_ne _ _ (by omega)).trans hy
    refine fine_set ?_
    rw [show (KExpr.lit 0).val U = 0 from Nat.zero_mod _]
    refine fine_atom trivial fun ev S hd' => ?_
    cases hd' with
    | store h8 _ =>
    cases (show (U.set m' 0).arr l = some [w'] from hw').symm.trans h8
    rw [e0, e1, show [w'].set 0 y = [y] from rfl]
    refine fine_atom (.inl hk2) fun ev S hd' => ?_
    cases hd' with
    | more hd' =>
    cases hd' with
    | @unlock _ v' _ hv' =>
    cases v' with
    | none => exact absurd (hk2.symm.trans hv') nofun
    | some v' =>
    cases (show ((U.set m' 0).setArr l (some [y])).arr l = some [y] from if_pos rfl).symm.trans hv'.2
    refine (owned_after (ws := w :: r) ih hk (fun q hq h => merge_sound hg (List.mem_cons.mp hq) h) hbk hfk
      (ho2.given (if_pos rfl) fun b hb => (if_neg hb).trans (if_neg hb))).mono fun T h => ?_
    exact h.weaken (fun _ _ hr => ⟨_, .locked (hv.2 v rfl) h4 hr1 hr⟩) (by omega) hkeep

end Gabbro.Core.Lang.M0a
