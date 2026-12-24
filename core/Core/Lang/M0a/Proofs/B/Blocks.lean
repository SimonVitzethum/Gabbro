module

public import Core.Lang.M0a.Proofs.B.Forms
public import Core.Lang.M0a.Proofs.B.Soft
public import Core.Lang.M0a.Proofs.Flow.Body

/-
  The arrays in the lines of an allocation, a look for an answer, a clause and the two forms of an `if`.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {num : Numbers} {d : Decls} {b h k t e : Body}

theorem Own.empty {vs : Homes} {s : Vals} {R : Regs} {n a : Nat} (h : Own vs s R) (hf : Fit num vs n s R) (ha : n ≤ a) :
    R.arr a = none := by
  cases hr : R.arr a with
  | none => rfl
  | some ws =>
    refine absurd ha (Nat.not_le.mpr ?_)
    obtain ⟨v, hm, ⟨m, l, h1, _⟩ | ⟨h1, _⟩⟩ := h a ws hr <;>
      have hm := (List.of_mem_zip (a := v.1) (b := v.2) hm).1
    · exact hf.below v.1 hm (true, a) (by rw [h1]; exact List.mem_cons_self)
    · exact hf.low a (hf.keys.own a (Homes.mem_cells hm h1))

theorem owned_alloc (hd : d.Fits num) {a : Name} {mu : Bool} {e : Num} (ihh : Owned d num me h)
    (ih : Owned d num me k) :
    Owned d num me (.alloc a mu e h k) := by
  intro p ps s ms vs n R hc ⟨σ, hp⟩ hf ho
  rw [Body.check] at hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨_, h1, hc⟩ := bind_ok hc
  obtain ⟨⟨y, f⟩, h2, hc⟩ := bind_ok hc
  obtain ⟨_, hm, hc⟩ := bind_ok hc
  obtain ⟨ws, h3, hc⟩ := bind_ok hc
  obtain ⟨_, h4, hc⟩ := bind_ok hc
  obtain ⟨_, h5, hc⟩ := bind_ok hc
  obtain ⟨τ, w, hv⟩ := e.eval_sound hp.sat hp.base hp.vars (asked_named hp.vars h1) h2
  have hp' := hp.grows hv.grows
  have hws : ws = [] := List.isEmpty_iff.mp (need_ok h4)
  have hm := need_ok hm
  rw [hv.grows.sat.ok, Bool.false_or, decide_eq_true_eq] at hm
  have hhigh := hv.grows.sat.high y
  rw [hv.den] at hhigh
  have hcap : max 1 w ≤ max 1 (f.high y).toNat := Nat.max_le.mpr ⟨Nat.le_max_left _ _,
    Nat.le_trans (Int.toNat_natCast w ▸ Int.toNat_le_toNat hhigh) (Nat.le_max_right _ _)⟩
  obtain ⟨hw, hb⟩ := num_val hf.hold hf.words e hv.runs
  obtain ⟨R1, hR1⟩ : ∃ R1, R1 = (R.set n w).set (n + 1) (max 1 w) := ⟨_, rfl⟩
  have hmw : max 1 w < wordBound := Nat.max_lt.mpr ⟨one_lt_word, hb⟩
  have hf1 : Fit num vs (n + 2) s R1 := by
    rw [hR1]
    exact (hf.word (w := w) (Nat.le_refl n)).word (Nat.le_refl (n + 1))
  have e1 : R1.num (n + 1) = max 1 w := by rw [hR1]; exact set_val _ hmw
  have e0 : R1.num n = w := by
    rw [hR1]
    exact (set_num_ne _ _ (Nat.ne_of_lt (Nat.lt_succ_self n))).trans (set_val n hb)
  have hk1 : ∀ r, r < n → R1.num r = R.num r := fun r hr => by
    rw [hR1]
    exact (set_num_ne _ _ (fresh_ne hr (Nat.le_succ n))).trans (set_num_ne R w (Nat.ne_of_lt hr))
  have ho1 : Own vs s R1 := ho.same (by rw [hR1]; rfl)
  have hfa : ∀ (us : Option (List Nat)) (st : Nat), (∀ l, us = some l → ∀ w ∈ l, w < wordBound) → ∀ z,
      Fit num vs (n + 5) s (((R1.setArr (n + 2) us).set (n + 3) st).set (n + 4) z) := by
    intro us st hu z
    have h1 : Fit num vs (n + 3) s (R1.setArr (n + 2) us) :=
      ⟨hf1.hold.same fun v hv c hc => ⟨fun _ => rfl, fun _ => if_neg (Nat.ne_of_lt (hf1.below v hv c hc))⟩,
        arr_words hf1.words hu, hf1.below.mono (Nat.le_succ _), hf1.apart,
        hf1.keys.setArr (fun hl => absurd (hf1.low _ hl) (Nat.lt_irrefl _)) _,
        fun l hl => Nat.lt_succ_of_lt (hf1.low l hl)⟩
    exact (h1.word (Nat.le_refl _)).word (Nat.le_refl _)
  have hk : ∀ us st z r, r < n + 3 → (((R1.setArr (n + 2) us).set (n + 3) st).set (n + 4) z).num r = R1.num r :=
    fun us st z r hr => (set_num_ne _ _ (fresh_ne hr (Nat.le_succ _))).trans (set_num_ne _ _ (Nat.ne_of_lt hr))
  have hlow := low_le num h vs (n + 5)
  refine fine_set ?_
  rw [hw]
  refine fine_set ?_
  rw [size_val (R := R.set n w) (set_val n hb) hb, ← hR1]
  refine fine_atom ⟨⟨ho1.empty hf1 (Nat.le_refl _), ho1.room hf1.keys ?_⟩, Bool.eq_false_iff.mpr fun hk2 =>
    absurd (hf.low _ (hf1.keys.only _ hk2)) (Nat.not_lt.mpr (Nat.le_add_right n 2))⟩ fun ev S hd => ?_
  · rw [e1]
    exact Nat.le_trans (Nat.add_le_add hp.vars.held (wholePages_mono hcap)) hm
  cases hd with
  | granted =>
    rw [e1]
    refine fine_set ?_
    rw [show (KExpr.reg (n + 3)).isZero.val ((R1.setArr (n + 2) (some (List.replicate (max 1 w) 0))).set (n + 3) 1) = 0
      from isZero_reg (w := 1) (set_val _ one_lt_word)]
    refine fine_cond (E' := fun T => T = ((R1.setArr (n + 2) (some (List.replicate (max 1 w) 0))).set (n + 3) 1).set
      (n + 4) 0) (by rw [if_pos (set_val _ word_pos)]; exact fine_done rfl) ?_
    rintro _ rfl
    have hg := hfa (some (List.replicate (max 1 w) 0)) 1 (fun l hl x hx => by
      cases hl
      rw [List.eq_of_mem_replicate hx]
      exact word_pos) 0
    have hgc := hg.consFrom hf.below hf.low (x := a) (v := .arr (List.replicate w 0)) (o := .arr (n + 2) n)
      (m := (h.low num vs (n + 5)).2)
      ⟨by rw [hk _ _ _ _ (Nat.lt_add_of_pos_right (Nat.succ_pos 2)), e0, List.length_replicate],
        List.replicate (max 1 w - w) 0, by
          rw [← List.replicate_add, Nat.add_sub_cancel' (Nat.le_max_right 1 w)]
          exact setArr_arr _ _ _⟩ hlow fun c hc => by
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ⟨Nat.le_add_right n 2, Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_add_left 2 (Nat.lt_succ_self
            2)) n)
            hlow⟩
        · rw [List.mem_singleton.mp hc]
          exact ⟨Nat.le_refl n, Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos 4)) hlow⟩
    obtain ⟨υ, h6, h7, h8⟩ := copy_sound hv.grows.sat (Nat.lt_of_lt_of_le hp.base hv.grows.size) hv.den hv.known hv.word
    refine (ih hc ⟨υ, (hp'.grows h6).cons (l := ⟨a, .arr mu (max 1 (f.high y).toNat), (f.copy y).1⟩) ⟨rfl, h8, ?_, ?_⟩
      (newName_ok h5) ?_⟩ hgc (ho1.new a (by rw [List.length_replicate, List.length_replicate]) rfl)).mono fun T h => ?_
    · rw [h7]
      exact word_le hv.word
    · refine ⟨by rw [h7, List.length_replicate], by rw [List.length_replicate]; exact hcap, fun w hw => ?_⟩
      rw [List.eq_of_mem_replicate hw]
      exact word_pos
    · rw [held_cons, Nat.add_comm]
      exact hm
    · exact h.tail (fun _ _ hr => ⟨_, .granted hv.runs hr⟩) (Nat.le_trans (Nat.le_add_right n 5) hlow) (fun c hc => by
        rcases List.mem_cons.mp hc with rfl | hc
        · exact Nat.le_add_right n 2
        · exact Nat.le_of_eq (congrArg Prod.snd (List.mem_singleton.mp hc)).symm) fun r hr _ =>
          (hk _ _ _ r (Nat.lt_of_lt_of_le hr (Nat.le_add_right n 3))).trans (hk1 r hr)
  | refused =>
    refine fine_set ?_
    rw [show (KExpr.reg (n + 3)).isZero.val ((R1.setArr (n + 2) none).set (n + 3) 0) = 1
      from isZero_reg (w := 0) (set_val _ word_pos)]
    refine fine_cond (E' := fun _ => False) ?_ fun _ h => h.elim
    rw [if_neg (by rw [set_val _ one_lt_word]; exact Nat.one_ne_zero)]
    refine (ihh h3 ⟨τ, hp'⟩ (hfa none 0 (fun l hl => by cases hl) 1) (ho1.same ?_)).mono fun T h => ?_
    · funext b
      by_cases hb : b = n + 2
      · subst hb
        exact (setArr_arr _ _ _).trans (ho1.empty hf1 (Nat.le_refl _)).symm
      · exact if_neg hb
    · obtain ⟨_, _, _, hr, _⟩ := h
      obtain ⟨q, hq, _⟩ := (good_all hd h h3 ⟨τ, hp'⟩ hr).2 _ rfl
      rw [hws] at hq
      cases hq

theorem owned_poll (hd : d.Fits num) {x a : Name} {mu : Bool} {i : Nat} (ihh : Owned d num me h)
    (ih : Owned d num me k) :
    Owned d num me (.poll x mu a i h k) := by
  intro p ps s ms vs n R hc ⟨σ, hp⟩ hf ho
  rw [Body.check] at hc
  split at hc
  · rename_i hfs
    have hq : ∃ q, s.quest a = some q := by
      obtain ⟨v, hv, hi⟩ := hp.vars.find hfs
      have hi := hi.fits
      cases v with
      | ans q => exact ⟨q, by rw [Vals.quest, hv]⟩
      | _ => exact hi.elim
    obtain ⟨q, hq⟩ := hq
    obtain ⟨_, h1, hc⟩ := bind_ok hc
    obtain ⟨_, h2, hc⟩ := bind_ok hc
    obtain ⟨ws, h3, hc⟩ := bind_ok hc
    obtain ⟨_, h4, hc⟩ := bind_ok hc
    obtain ⟨_, h5, hc⟩ := bind_ok hc
    have hws : ws = [] := List.isEmpty_iff.mp (need_ok h4)
    have hg := hp.gone (x := a)
    obtain ⟨hx, hqr⟩ := hf.hold.quest hq
    have hf1 : Fit num vs n (s.put a .gone) R := hf.put hx (v := .gone)
      trivial (fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩)
      hf.words hf.keys
    have ho1 : Own vs (s.put a .gone) R := ho.put hf.hold hx (fun _ _ => rfl) nofun
    have hlow := low_le num h vs (n + 5)
    refine fine_looks fun S hS => ?_
    refine fine_set ?_
    have hS' := hS.trans (past_set S ((KExpr.reg (n + 1)).isZero.val S) (Nat.le_add_right n 4))
    generalize S.set (n + 4) ((KExpr.reg (n + 1)).isZero.val S) = S' at hS'
    have hf2 : ∀ m, n ≤ m → Fit num vs m (s.put a .gone) S' := fun m hm => hf1.past hS' hm
    have ho2 := ho1.same hS'.arr
    refine fine_cond (E' := fun T => T = S') ?_ ?_
    · split
      · exact fine_done rfl
      · refine (ihh h3 ⟨σ, hg⟩ (hf2 _ (Nat.le_add_right n 5)) ho2).mono fun T h => ?_
        obtain ⟨_, _, _, hr, _⟩ := h
        obtain ⟨q, hq, _⟩ := (good_all hd h h3 ⟨σ, hg⟩ hr).2 _ rfl
        rw [hws] at hq
        cases hq
    · intro U hU
      rw [hU]
      refine fine_atom trivial fun ev T hd => ?_
      cases hd
      have hw : (S'.msg (n + 3)).getD 0 < wordBound := by
        cases hm : S'.msg (n + 3) with
        | none => exact word_pos
        | some w => exact (hS'.words hf.words).msg _ _ hm
      generalize (S'.msg (n + 3)).getD 0 = w at hw
      have hn5 : n ≤ (h.low num vs (n + 5)).2 := Nat.le_trans (Nat.le_add_right n 5) hlow
      have hp3 := past_set S' w hn5
      have hf3 := ((hf2 _ hn5).past (past_set S' w (Nat.le_refl _)) (Nat.le_refl _)).cons (x := x) (v := .word w)
        (o := .word (h.low num vs (n + 5)).2) (m := (h.low num vs (n + 5)).2 + 1) (set_val _ hw) (Nat.le_succ _)
        fun c hc => by rw [List.mem_singleton.mp hc]; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
      obtain ⟨υ, h6, h7, h8⟩ := sat_fresh hg.sat hg.base (word_le hw)
      refine (ih hc ⟨υ, (hg.grows h6).newWord ?_ h7 h8 hw⟩ hf3 ((ho2.same (S := S'.set _ w) rfl).cons _ _)).mono
        fun U h => ?_
      · show x ∉ (goneSlot p.vars a).map Slot.name
        rw [goneSlot, updateSlot_names (u := fun s => { s with shape := .gone, term := .const 0 }) fun _ => rfl]
        exact newName_ok h5
      · have hi : 0 < i := Nat.pos_of_ne_zero (bne_iff_ne.mp (need_ok h1))
        exact h.tail (fun _ _ hr => ⟨_, .answered hq hi hw hr⟩) (Nat.le_succ_of_le hn5)
          (fun c hc => by rw [List.mem_singleton.mp hc]; exact hn5) fun r hr _ =>
            (hp3.num r hr).trans (hS'.num r hr)
  · cases hc
  · cases hc

theorem owned_assert {c : Cond} (ih : Owned d num me k) : Owned d num me (.assert c k) := by
  intro p ps s ms vs n R hc ⟨σ, hp⟩ hf ho
  rw [Body.check] at hc
  obtain ⟨_, h1, hc⟩ := bind_ok hc
  obtain ⟨f, h2, hc⟩ := bind_ok hc
  obtain ⟨b, h3, h4, h5⟩ := assumeAll_sound hp.sat hp.base hp.vars (cond_named hp.vars h1) h2
  obtain rfl := h4 nofun
  obtain ⟨τ, h6⟩ := h5 rfl
  have hf' := hf.word (w := bit true) (Nat.le_refl n)
  refine fine_test hf.hold hf.words hf.below h3 ?_
  refine fine_atom trivial fun ev S hd => ?_
  cases hd
  refine (ih hc ⟨τ, hp.grows h6⟩ hf' (ho.same rfl)).mono fun T h => ?_
  exact h.weaken (fun _ _ hr => ⟨_, .assert h3 hr⟩) (Nat.le_succ n) fun r hr _ => set_num_ne R _ (Nat.ne_of_lt hr)

/-- What holds behind a block of an `if`: one of the places after it describes the values, and the arrays are those of
    the variables from before it. -/
def Behind (d : Decls) (num : Numbers) (B : Body) (ws : List Place) (vs : Homes) (n m : Nat) (R : Regs) (s : Vals)
    (ms : List Int) (S : Regs) : Prop :=
  ∃ tr s', Run num s B tr (.fin s') ∧ (∃ q ∈ ws, q.Of d.memory num (s'.leave s.length) ms) ∧
    Fit num vs m (s'.leave s.length) S ∧ Own vs (s'.leave s.length) S ∧ ∀ r, r < n → vs.Free r → S.num r = R.num r

variable {vs : Homes} {n m l : Nat} {s : Vals} {R S : Regs} {ms : List Int}

/-- Behind a block that is left. -/
theorem owned_leave (hd : d.Fits num) {ws ws' : List Place} {q : Place} (hc : t.check d q = .ok ws)
    (hq : q.Of d.memory num s ms)
    (hl : ws.mapM (Place.leave s.length) = .ok ws') (hf : Fit num vs l s S) (hn : n ≤ l) (hm : l ≤ m)
    (hr : ∀ r, r < n → vs.Free r → S.num r = R.num r) {T : Regs} (h : Ending num t vs l S s T) :
    Behind d num t ws' vs n m R s ms T := by
  obtain ⟨tr, us, s', h1, h2, h3, h4⟩ := h
  have hsl := hf.hold.length
  obtain ⟨w, hw, h5⟩ := (good_all hd t hc hq h1).2 _ rfl
  obtain ⟨w', hw', h6⟩ := mapM_there hl w hw
  refine ⟨tr, s', h1, ⟨w', hw', leave_sound h5 h6⟩, ?_, ?_, fun r hlt hfr =>
    (h2.keep r (Nat.lt_of_lt_of_le hlt hn) hfr).trans (hr r hlt hfr)⟩
  · rw [hsl]
    exact h2.fit hf hm
  · rw [hsl] at h6 ⊢
    exact h3.leave h4 h5 h6

/-- The statements after a block, from one of the ways to them. -/
theorem owned_after {ws ps : List Place} {w : Place} (ih : Owned d num me k)
    (hc : (if k.isDone then .ok ws else k.check d w : Res (List Place)) = .ok ps)
    (hm : ∀ {s}, ∀ q ∈ ws, q.Of d.memory num s ms → w.Of d.memory num s ms) (hq : ∃ q ∈ ws, q.Of d.memory num s ms)
    (hf : Fit num vs m s S) (ho : Own vs s S) :
    Fine (InHand (roomWith d.memory num) me) (Ending num k vs m S s) S (k.low num vs m).1 := by
  obtain ⟨q, hq, h2⟩ := hq
  split at hc
  · rename_i hd
    cases hc
    obtain rfl := isDone_eq hd
    exact owned_done (d := d) (p := q) rfl h2 hf ho
  · exact ih hc (hm q hq h2) hf ho

/-- What follows an `if`. -/
theorem owned_ways {ws ps : List Place} {w : Place} {B B' : Body} (ih : Owned d num me k)
    (hc : (if k.isDone then .ok ws else k.check d w : Res (List Place)) = .ok ps)
    (hm : ∀ {s}, ∀ q ∈ ws, q.Of d.memory num s ms → w.Of d.memory num s ms) (hn : n ≤ m)
    (hB : ∀ {tr s' tr' s''}, Run num s B tr (.fin s') → Run num (s'.leave s.length) k tr' (.fin s'') →
      ∃ tr, Run num s B' tr (.fin s''))
    (h : Behind d num B ws vs n m R s ms S) :
    Fine (InHand (roomWith d.memory num) me) (Ending num B' vs n R s) S (k.low num vs m).1 := by
  obtain ⟨tr, s', h1, h2, h3, h4, h5⟩ := h
  exact (owned_after ih hc hm h2 h3 h4).mono fun T h => h.weaken (fun _ _ hr => hB h1 hr) hn h5

/-- The block a test selects. -/
theorem set_taken {b : Bool} (x y : KCode) : (if (R.set n (bit b)).num n = 0 then y else x) = if b then x else y := by
  rw [set_val n (bit_lt b)]
  cases b <;> rfl

theorem owned_ite (hd : d.Fits num) {c : Cond} (iht : Owned d num me t) (ih : Owned d num me k) :
    Owned d num me (.ite c t k) :=
    by
  intro p ps s ms vs n R hc hof hf ho
  have hlen := hof.length
  obtain ⟨σ, hp⟩ := hof
  rw [Body.check, hlen] at hc
  obtain ⟨_, h1, hc⟩ := bind_ok hc
  obtain ⟨f, h2, hc⟩ := bind_ok hc
  obtain ⟨ws, h3, hc⟩ := bind_ok hc
  obtain ⟨ws', h4, hc⟩ := bind_ok hc
  obtain ⟨f', h5, hc⟩ := bind_ok hc
  obtain ⟨m, h6, hc⟩ := bind_ok hc
  have hn := cond_named hp.vars h1
  obtain ⟨b, h7, _, h8⟩ := assumeAll_sound hp.sat hp.base hp.vars hn h2
  have hf' := hf.word (w := bit b) (Nat.le_refl n)
  have ho' : Own vs s (R.set n (bit b)) := ho.same rfl
  have hk : ∀ r, r < n → vs.Free r → (R.set n (bit b)).num r = R.num r := fun r hr _ => set_num_ne R _ (Nat.ne_of_lt hr)
  have hlow := low_le num t vs (n + 1)
  refine fine_test hf.hold hf.words hf.below h7 ?_
  refine fine_cond (E' := Behind d num (if b then t else .done) ({ p with facts := f' } :: ws') vs n
    (t.low num vs (n + 1)).2 R s ms) ?_ fun S hS => ?_
  · rw [set_taken]
    cases b with
    | true =>
      obtain ⟨τ, h9⟩ := h8 rfl
      refine (iht h3 ⟨τ, hp.grows h9⟩ hf' ho').mono fun T h => ?_
      obtain ⟨tr, s', h10, ⟨q, hq, h11⟩, h12⟩ := owned_leave hd h3 ⟨τ, hp.grows h9⟩ h4 hf' (Nat.le_succ n) hlow hk h
      exact ⟨tr, s', h10, ⟨q, List.mem_cons_of_mem _ hq, h11⟩, h12⟩
    | false =>
      obtain ⟨τ, h9⟩ := unless_sound hp.sat hp.base hp.vars hn h7 h5
      refine fine_done ⟨[], s, .done s, ⟨_, List.mem_cons_self, τ, ?_⟩, ?_, ?_, hk⟩ <;> rw [leave_self]
      · exact hp.grows h9
      · exact hf'.past (.refl _ _) hlow
      · exact ho'
  · exact owned_ways ih (ws := { p with facts := f' } :: ws') hc
      (fun q hq hs => merge_sound h6 (List.mem_cons.mp hq) hs) (Nat.le_trans (Nat.le_succ n) hlow)
      (fun hr hr' => ⟨_, .ite h7 hr hr'⟩) hS

theorem owned_alt (hd : d.Fits num) {c : Cond} (iht : Owned d num me t) (ihe : Owned d num me e)
    (ih : Owned d num me k) :
    Owned d num me (.alt c t e k) := by
  intro p ps s ms vs n R hc hof hf ho
  have hlen := hof.length
  obtain ⟨σ, hp⟩ := hof
  rw [Body.check, hlen] at hc
  obtain ⟨_, h1, hc⟩ := bind_ok hc
  obtain ⟨f, h2, hc⟩ := bind_ok hc
  obtain ⟨ws, h3, hc⟩ := bind_ok hc
  obtain ⟨ws', h4, hc⟩ := bind_ok hc
  obtain ⟨f', h5, hc⟩ := bind_ok hc
  obtain ⟨us, h6, hc⟩ := bind_ok hc
  obtain ⟨us', h7, hc⟩ := bind_ok hc
  have hn := cond_named hp.vars h1
  obtain ⟨b, h8, _, h9⟩ := assumeAll_sound hp.sat hp.base hp.vars hn h2
  have hf' := hf.word (w := bit b) (Nat.le_refl n)
  have ho' : Own vs s (R.set n (bit b)) := ho.same rfl
  have hk : ∀ r, r < n → vs.Free r → (R.set n (bit b)).num r = R.num r := fun r hr _ => set_num_ne R _ (Nat.ne_of_lt hr)
  have hl1 := low_le num t vs (n + 1)
  have hl2 := low_le num e vs (t.low num vs (n + 1)).2
  have hn1 := Nat.le_trans (Nat.le_succ n) hl1
  refine fine_test hf.hold hf.words hf.below h8 ?_
  refine fine_alt (E' := Behind d num (if b then t else e) (ws' ++ us') vs n (e.low num vs (t.low num vs (n + 1)).2).2 R
    s ms) ?_ fun S hS => ?_
  · rw [set_taken]
    cases b with
    | true =>
      obtain ⟨τ, h10⟩ := h9 rfl
      refine (iht h3 ⟨τ, hp.grows h10⟩ hf' ho').mono fun T h => ?_
      obtain ⟨tr, s', h10, ⟨q, hq, h11⟩, h12⟩ := owned_leave hd h3 ⟨τ, hp.grows h10⟩ h4 hf' (Nat.le_succ n)
        (Nat.le_trans hl1 hl2) hk h
      exact ⟨tr, s', h10, ⟨q, List.mem_append_left _ hq, h11⟩, h12⟩
    | false =>
      obtain ⟨τ, h10⟩ := unless_sound hp.sat hp.base hp.vars hn h8 h5
      have hf'' := hf'.past (.refl _ _) hl1
      refine (ihe h6 ⟨τ, hp.grows h10⟩ hf'' ho').mono fun T h => ?_
      obtain ⟨tr, s', h10, ⟨q, hq, h11⟩, h12⟩ := owned_leave hd h6 ⟨τ, hp.grows h10⟩ h7 hf'' hn1 hl2 hk h
      exact ⟨tr, s', h10, ⟨q, List.mem_append_right _ hq, h11⟩, h12⟩
  · split at hc
    · rename_i hnil
      obtain ⟨_, _, _, ⟨w, hw, _⟩, _⟩ := hS
      rw [hnil] at hw
      cases hw
    · rename_i w r hcons
      obtain ⟨m, h10, hc⟩ := bind_ok hc
      rw [hcons] at hS
      exact owned_ways ih (ws := w :: r) hc (fun q hq hs => merge_sound h10 (List.mem_cons.mp hq) hs)
        (Nat.le_trans hn1 hl2) (fun hr hr' => ⟨_, .alt h8 hr hr'⟩) hS

end Gabbro.Core.Lang.M0a
