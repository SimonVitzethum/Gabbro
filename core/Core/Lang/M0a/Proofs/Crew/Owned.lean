module

public import Core.Lang.M0a.Proofs.B.Blocks
public import Core.Lang.M0a.Proofs.Decls.More

/-
  The arrays in the lines of a start and of a wait have their owners: neither touches one.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

variable {d : Decls} {num : Name → Nat} {f : Form} {on : f.on = true} {xs : List Name} {es : List Num} {b h k : Body}

theorem owned_more (hn : ∀ x, num x < wordBound) (ihh : Owned d num h) (ih : Owned d num k) :
    Owned d num (.more f on xs es b h k) := by
  intro p ps s ms vs n R hc ⟨σ, hp⟩ hf ho
  cases more_ok hc with
  | @start j w b _ _ he h5 hk =>
    obtain ⟨R1, hR1⟩ : ∃ R1, R1 = R.set n (num j) := ⟨_, rfl⟩
    have e1 : R1.num n = num j := by rw [hR1]; exact set_val _ (hn j)
    have hf1 : ∀ st z, Fit vs (n + 3) s ((R1.set (n + 1) st).set (n + 2) z) := fun st z => by
      rw [hR1]
      exact ((hf.word (w := num j) (Nat.le_refl n)).word (Nat.le_refl _)).word (Nat.le_refl _)
    have ho1 : ∀ st z, Own vs s ((R1.set (n + 1) st).set (n + 2) z) := fun st z => ho.same (by rw [hR1]; rfl)
    have h1 : ∀ st z r, r < n + 1 → ((R1.set (n + 1) st).set (n + 2) z).num r = R1.num r := fun st z r hr =>
      (set_num_ne _ _ (Nat.ne_of_lt (Nat.lt_succ_of_lt hr))).trans (set_num_ne _ _ (Nat.ne_of_lt hr))
    have h2 : ∀ st z r, r < n → ((R1.set (n + 1) st).set (n + 2) z).num r = R.num r := fun st z r hr => by
      rw [h1 st z r (Nat.lt_succ_of_lt hr), hR1]
      exact set_num_ne R _ (Nat.ne_of_lt hr)
    have hlow := low_le num h vs (n + 3)
    refine fine_set ?_
    rw [show (KExpr.lit (num j)).val R = num j from Nat.mod_eq_of_lt (hn j), ← hR1]
    refine fine_atom rfl fun ev S hd => ?_
    cases hd with
    | more hd =>
    cases hd with
    | started =>
      refine fine_set ?_
      rw [show (KExpr.reg (n + 1)).isZero.val (R1.set (n + 1) 1) = 0 from isZero_reg (w := 1) (set_val _ one_lt_word)]
      refine fine_cond (E' := fun T => T = (R1.set (n + 1) 1).set (n + 2) 0)
        (by rw [if_pos (set_val _ word_pos)]; exact fine_done rfl) ?_
      rintro _ rfl
      have hg := (hf1 1 0).consFrom hf.below (x := j) (v := .ctx (num j)) (o := .ctx n) (m := (h.low num vs (n + 3)).2)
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
    | notStarted =>
      refine fine_set ?_
      rw [show (KExpr.reg (n + 1)).isZero.val (R1.set (n + 1) 0) = 1 from isZero_reg (w := 0) (set_val _ word_pos)]
      refine fine_cond (E' := fun _ => False) ?_ fun _ h => h.elim
      rw [if_neg (by rw [set_val _ one_lt_word]; exact Nat.one_ne_zero)]
      refine (ihh he ⟨σ, hp⟩ (hf1 0 1) (ho1 _ _)).mono fun T h => ?_
      obtain ⟨_, _, _, hr, _⟩ := h
      obtain ⟨q, hq, _⟩ := (good_all _ he ⟨σ, hp⟩ hr).2 _ rfl
      cases hq
  | @wait j _ _ b _ _ hs hk =>
    have hj : ∃ c, s.context j = some c := by
      obtain ⟨v, hv, hi⟩ := hp.vars.find hs
      have hi := hi.fits
      cases v with
      | ctx c => exact ⟨c, by rw [Vals.context, hv]⟩
      | _ => exact hi.elim
    obtain ⟨c, hj⟩ := hj
    obtain ⟨hx, _⟩ := hf.hold.context hj
    have hf' := hf.put (S := R) (v := .gone) hx trivial (fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩) hf.words
    refine fine_atom trivial fun ev S hd => ?_
    cases hd with
    | more hd =>
    cases hd
    refine (ih hk ⟨σ, hp.gone⟩ hf' ?_).mono fun T h => ?_
    · refine ho.put hf.hold hx (fun _ _ => rfl) fun b m us hb _ => ?_
      cases hb
    · exact h.weaken (fun _ _ hr => ⟨_, .waited hj hr⟩) (Nat.le_refl n) fun r _ _ => rfl

end Gabbro.Core.Lang.M0a
