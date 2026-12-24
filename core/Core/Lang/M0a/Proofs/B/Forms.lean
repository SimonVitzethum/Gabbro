module

public import Core.Lang.M0a.Proofs.B.Lock.Own

/-
  The arrays in the lines of the statements without blocks.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {num : Numbers} {d : Decls} {b h k : Body}

theorem owned_done : Owned d num me .done := by
  intro p ps s ms vs n R _ hp hf ho
  exact fine_done ⟨[], [], s, .done s, hf.after, ho, by rw [hf.hold.length, List.length_nil, Nat.zero_add]⟩

theorem owned_letNum {x : Name} {mu : Bool} {t : Option Ty} {e : Num} (ih : Owned d num me k) :
    Owned d num me (.letNum x mu t e k) := by
  intro p ps s ms vs n R hc ⟨σ, hp⟩ hf ho
  rw [Body.check] at hc
  obtain ⟨u, h1, hc⟩ := bind_ok hc
  obtain ⟨⟨y, f⟩, h2, hc⟩ := bind_ok hc
  obtain ⟨_, h3, hc⟩ := bind_ok hc
  have hn : e.Named s := by
    cases t with
    | some t => obtain ⟨_, h1, _⟩ := bind_ok h1; exact asked_named hp.vars h1
    | none => obtain ⟨_, h1, _⟩ := bind_ok h1; exact ty_named hp.vars e h1
  obtain ⟨τ, w, hv⟩ := e.eval_sound hp.sat hp.base hp.vars hn h2
  obtain ⟨υ, h4, h5, h6⟩ := copy_sound hv.grows.sat (Nat.lt_of_lt_of_le hp.base hv.grows.size) hv.den hv.known hv.word
  obtain ⟨hw, hb⟩ := num_val hf.hold hf.words e hv.runs
  have hq := past_set R w (Nat.le_refl n)
  have hf' := (hf.past hq (Nat.le_refl n)).cons (x := x) (v := .word w) (o := .word n) (m := n + 1) (set_val n hb)
    (Nat.le_succ n) fun c hc => by rw [List.mem_singleton.mp hc]; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
  refine fine_set ?_
  rw [hw]
  refine (ih hc ⟨υ, (hp.grows (hv.grows.trans h4)).newWord (newName_ok h3) h5 h6 hv.word⟩ hf'
    ((ho.same (S := R.set n w) rfl).cons _ _)).mono fun T h => ?_
  exact h.tail (fun _ _ hr => ⟨_, .letNum hv.runs hr⟩) (Nat.le_succ n)
    (fun c hc => by rw [List.mem_singleton.mp hc]) fun r hr _ => hq.num r hr

/-- A word that gets a new value has no part in the arrays. -/
theorem Own.word {vs : Homes} {s : Vals} {R S : Regs} (h : Own vs s R) (hh : vs.Hold s R) {x : Name} {r w : Nat}
    (hx : vs.find x = some (.word r)) (hs : S.arr = R.arr) : Own vs (s.put x (.word w)) S :=
  h.put hh hx (fun a _ => congrFun hs a) nofun

theorem owned_setNum {x : Name} {e : Num} (ih : Owned d num me k) : Owned d num me (.setNum x e k) := by
  intro p ps s ms vs n R hc ⟨σ, hp⟩ hf ho
  rw [Body.check] at hc
  obtain ⟨u, h1, hc⟩ := bind_ok hc
  obtain ⟨_, h3, hc⟩ := bind_ok hc
  obtain ⟨⟨y, f⟩, h2, hc⟩ := bind_ok hc
  obtain ⟨hx, hl⟩ := hp.isWord h1
  obtain ⟨τ, w, hv⟩ := e.eval_sound hp.sat hp.base hp.vars (asked_named hp.vars h3) h2
  obtain ⟨υ, h4, h5, h6⟩ := copy_sound hv.grows.sat (Nat.lt_of_lt_of_le hp.base hv.grows.size) hv.den hv.known hv.word
  obtain ⟨hw, hb⟩ := num_val hf.hold hf.words e hv.runs
  obtain ⟨v, hv'⟩ := of_none hx
  have hx := (hf.hold.word hv').1
  have hf' := hf.put (S := R.set (vs.word x) w) (v := .word w) hx (set_val _ hb) (same_set R _ w) (hf.words.set _ w)
    (hf.keys.set _ w)
  refine fine_set ?_
  rw [hw]
  refine (ih hc ⟨υ, (hp.grows (hv.grows.trans h4)).setWord hl h5 h6 hv.word⟩ hf' (ho.word hf.hold hx rfl)).mono
    fun T h => ?_
  refine h.weaken (fun _ _ hr => ⟨_, .setNum hv' hv.runs hr⟩) (Nat.le_refl n) fun r _ hr => set_num_ne R w fun he => ?_
  obtain ⟨u, hu, hc⟩ := find_mem hx
  exact hr u hu (by rw [hc, he]; exact List.mem_cons_self)

/-- A load inside an array has one outcome. -/
theorem fine_load {G : Atom → Regs → Prop} {E : Regs → Prop} {R : Regs} {x a i w : Nat} {ws : List Nat} {k : KCode}
    (h : R.arr a = some ws) (hw : ws[R.num i]? = some w) (hg : G (.load x a i) R) (hk : Fine G E (R.set x w) k) :
    Fine G E R (.atom (.load x a i) k) := by
  refine fine_atom hg fun ev S hd => ?_
  cases hd with
  | load h1 h2 =>
    rw [h] at h1
    cases h1
    rw [hw] at h2
    cases h2
    exact hk

theorem owned_letLoad {x a : Name} {mu : Bool} {e : Num} (ih : Owned d num me k) :
    Owned d num me (.letLoad x mu a e k) := by
  intro p ps s ms vs n R hc ⟨σ, hp⟩ hf ho
  rw [Body.check] at hc
  obtain ⟨⟨_, len⟩, h1, hc⟩ := bind_ok hc
  obtain ⟨f, h2, hc⟩ := bind_ok hc
  obtain ⟨_, h3, hc⟩ := bind_ok hc
  obtain ⟨ws, i, τ, ha, hi, hl, h7, h8⟩ := index_sound hp h1 h2
  have hg := List.getElem?_eq_getElem hl
  have hbw : ws[i] < wordBound := h7 _ (List.getElem_mem hl)
  obtain ⟨υ, h9, h10, h11⟩ := sat_fresh h8.sat (Nat.lt_of_lt_of_le hp.base h8.size) (word_le hbw)
  obtain ⟨hw, hb⟩ := num_val hf.hold hf.words e hi
  obtain ⟨_, _, rest, har⟩ := hf.hold.array ha
  have hq := (past_set R i (Nat.le_refl n)).trans (past_set (R.set n i) ws[i] (Nat.le_succ n))
  have hf' := (hf.past hq (Nat.le_refl n)).cons (x := x) (v := .word ws[i]) (o := .word (n + 1)) (m := n + 2)
    (set_val _ hbw) (Nat.le_add_right n 2) fun c hc => by
      rw [List.mem_singleton.mp hc]; exact ⟨Nat.le_succ n, Nat.lt_succ_self _⟩
  refine fine_set ?_
  rw [hw]
  refine fine_load (R := R.set n i) (w := ws[i]) har (by
    rw [set_val n hb, List.getElem?_append_left hl, hg]) trivial ?_
  refine (ih hc ⟨υ, (hp.grows (h8.trans h9)).newWord (newName_ok h3) h10 h11 hbw⟩ hf'
    ((ho.same (S := (R.set n i).set (n + 1) ws[i]) rfl).cons _ _)).mono fun T h => ?_
  exact h.tail (fun _ _ hr => ⟨_, .letLoad ha hi hg hr⟩) (Nat.le_add_right n 2)
    (fun c hc => by rw [List.mem_singleton.mp hc]; exact Nat.le_succ n) fun r hr _ => hq.num r hr

theorem owned_setLoad {x a : Name} {e : Num} (ih : Owned d num me k) : Owned d num me (.setLoad x a e k) := by
  intro p ps s ms vs n R hc ⟨σ, hp⟩ hf ho
  rw [Body.check] at hc
  obtain ⟨u, h1, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨⟨_, len⟩, h2, hc⟩ := bind_ok hc
  obtain ⟨f, h3, hc⟩ := bind_ok hc
  obtain ⟨hx, hsl⟩ := hp.isWord h1
  obtain ⟨ws, i, τ, ha, hi, hl, h7, h8⟩ := index_sound hp h2 h3
  have hg := List.getElem?_eq_getElem hl
  have hbw : ws[i] < wordBound := h7 _ (List.getElem_mem hl)
  obtain ⟨υ, h9, h10, h11⟩ := sat_fresh h8.sat (Nat.lt_of_lt_of_le hp.base h8.size) (word_le hbw)
  obtain ⟨hw, hb⟩ := num_val hf.hold hf.words e hi
  obtain ⟨_, _, rest, har⟩ := hf.hold.array ha
  obtain ⟨v, hv'⟩ := of_none hx
  have hx := (hf.hold.word hv').1
  have hf1 := hf.word (w := i) (Nat.le_refl n)
  have hf' := hf1.put (S := (R.set n i).set (vs.word x) ws[i]) (v := .word ws[i]) hx (set_val _ hbw)
    (same_set _ _ _) (hf1.words.set _ _) (hf1.keys.set _ _)
  refine fine_set ?_
  rw [hw]
  refine fine_load (R := R.set n i) (w := ws[i]) har (by
    rw [set_val n hb, List.getElem?_append_left hl, hg]) trivial ?_
  refine (ih hc ⟨υ, (hp.grows (h8.trans h9)).setWord hsl h10 h11 hbw⟩ hf' (ho.word hf.hold hx rfl)).mono fun T h => ?_
  refine h.weaken (fun _ _ hr => ⟨_, .setLoad hv' ha hi hg hr⟩) (Nat.le_succ n) fun r hr hfr =>
    (set_num_ne _ _ fun he => ?_).trans (set_num_ne R i (Nat.ne_of_lt hr))
  obtain ⟨u, hu, hc⟩ := find_mem hx
  exact hfr u hu (by rw [hc, he]; exact List.mem_cons_self)

theorem owned_store {a : Name} {e v : Num} (ih : Owned d num me k) : Owned d num me (.store a e v k) := by
  intro p ps s ms vs n R hc ⟨σ, hp⟩ hf ho
  rw [Body.check] at hc
  obtain ⟨⟨mu, len⟩, h1, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨f, h2, hc⟩ := bind_ok hc
  obtain ⟨_, h3, hc⟩ := bind_ok hc
  obtain ⟨⟨y, f'⟩, h9, hc⟩ := bind_ok hc
  obtain ⟨ws, i, τ, ha, hi, hl, h7, h8⟩ := index_sound hp h1 h2
  have hp' := hp.grows h8
  obtain ⟨υ, w, hv⟩ := v.eval_sound hp'.sat hp'.base hp'.vars (asked_named hp.vars h3) h9
  obtain ⟨hw, hb⟩ := num_val hf.hold hf.words e hi
  have hf1 := hf.word (w := i) (Nat.le_refl n)
  obtain ⟨hw1, hb1⟩ := num_val hf1.hold hf1.words v hv.runs
  have hf2 := hf1.word (w := w) (Nat.le_refl (n + 1))
  obtain ⟨hx, hln, rest, har⟩ := hf.hold.array ha
  have e1 : ((R.set n i).set (n + 1) w).num n = i :=
    (set_num_ne _ w (Nat.ne_of_lt (Nat.lt_succ_self n))).trans (set_val n hb)
  have e2 : ((R.set n i).set (n + 1) w).num (n + 1) = w := set_val _ hb1
  have hln' : ((R.set n i).set (n + 1) w).num (vs.len a) = ws.length := (hf2.hold.array ha).2.1
  have hwr : ∀ y ∈ ws.set i w ++ rest, y < wordBound := fun y hy => by
    rcases List.mem_append.mp hy with hy | hy
    · rcases List.mem_or_eq_of_mem_set hy with hy | rfl
      · exact hf.words.arr _ _ har y (List.mem_append_left _ hy)
      · exact hb1
    · exact hf.words.arr _ _ har y (List.mem_append_right _ hy)
  have hf' := hf2.put (S := ((R.set n i).set (n + 1) w).setArr (vs.handle a) (some (ws.set i w ++ rest)))
    (v := .arr (ws.set i w)) hx ⟨by rw [List.length_set]; exact hln', rest, setArr_arr _ _ _⟩ (same_setArr _ _ _ _)
    (arr_words hf2.words fun l hl => by cases hl; exact hwr) (hf2.keys.setArr (hf.array hx) _)
  have hsz := ho.size hf hx ha har
  refine fine_set ?_
  rw [hw]
  refine fine_set ?_
  rw [hw1]
  refine fine_atom trivial fun ev S hd => ?_
  cases hd with
  | store h' _ =>
    cases har.symm.trans h'
    rw [e1, e2, List.set_append_left _ _ hl]
    refine (ih hc ⟨υ, (hp'.grows hv.grows).setArray (d := d) h1 ha hv.word⟩ hf' ?_).mono fun T h => ?_
    · refine ho.put hf.hold hx (fun b hb => if_neg fun he => hb (vs.len a) (by rw [he])) fun b m us hb hus => ?_
      cases hb
      cases (setArr_arr _ _ _).symm.trans hus
      refine ⟨_, rfl, ?_⟩
      rw [List.length_append] at hsz ⊢
      rw [List.length_set]
      exact hsz
    · exact h.weaken (fun _ _ hr => ⟨_, .store ha hi hl hv.runs hr⟩) (Nat.le_add_right n 2) fun r hr _ =>
        (set_num_ne _ w (fresh_ne hr (Nat.le_succ n))).trans (set_num_ne R i (Nat.ne_of_lt hr))

theorem owned_free {a : Name} (ih : Owned d num me k) : Owned d num me (.free a k) := by
  intro p ps s ms vs n R hc ⟨σ, hp⟩ hf ho
  rw [Body.check] at hc
  obtain ⟨⟨mu, t⟩, h1, hc⟩ := bind_ok hc
  obtain ⟨ws, ha, _⟩ := hp.array h1
  obtain ⟨hx, _, rest, har⟩ := hf.hold.array ha
  have hf' := hf.put (S := R.setArr (vs.handle a) none) (v := .gone) hx trivial (same_setArr _ _ _ _)
    (arr_words hf.words fun l hl => by cases hl) (hf.keys.setArr (hf.array hx) _)
  refine fine_atom (fun hk => absurd (hf.keys.only _ hk) (hf.array hx)) fun ev S hd => ?_
  cases hd
  refine (ih hc ⟨σ, hp.gone⟩ hf' ?_).mono fun T h => ?_
  · refine ho.put hf.hold hx (fun b hb => if_neg fun he => hb (vs.len a) (by rw [he])) fun b m us hb hus => ?_
    cases hb
    cases (setArr_arr _ _ _).symm.trans hus
  · exact h.weaken (fun _ _ hr => ⟨_, .free ha hr⟩) (Nat.le_refl n) fun r _ _ => rfl

theorem owned_send (hn : ∀ x, num x < wordBound) {c : Name} {e : Num} (ih : Owned d num me k) :
    Owned d num me (.send c e k) := by
  intro p ps s ms vs n R hc ⟨σ, hp⟩ hf ho
  rw [Body.check] at hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨_, h1, hc⟩ := bind_ok hc
  obtain ⟨⟨y, f⟩, h2, hc⟩ := bind_ok hc
  obtain ⟨τ, w, hv⟩ := e.eval_sound hp.sat hp.base hp.vars (asked_named hp.vars h1) h2
  obtain ⟨hw, hb⟩ := num_val hf.hold hf.words e hv.runs
  have hf' := (hf.word (w := w) (Nat.le_refl n)).word (w := num c) (Nat.le_refl (n + 1))
  refine fine_set ?_
  rw [hw]
  refine fine_set ?_
  rw [show (KExpr.lit (num c)).val (R.set n w) = num c from Nat.mod_eq_of_lt (hn c)]
  refine fine_atom trivial fun ev S hd => ?_
  cases hd
  refine (ih hc ⟨τ, hp.grows hv.grows⟩ hf' (ho.same rfl)).mono fun T h => ?_
  exact h.weaken (fun _ _ hr => ⟨_, .send hv.runs hr⟩) (Nat.le_add_right n 2) fun r hr _ =>
    (set_num_ne _ _ (fresh_ne hr (Nat.le_succ n))).trans (set_num_ne R w (Nat.ne_of_lt hr))

theorem owned_ask (hn : ∀ x, num x < wordBound) {x c : Name} {e : Num} (ih : Owned d num me k) :
    Owned d num me (.ask x c e k) := by
  intro p ps s ms vs n R hc ⟨σ, hp⟩ hf ho
  rw [Body.check] at hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨_, h1, hc⟩ := bind_ok hc
  obtain ⟨⟨y, f⟩, h2, hc⟩ := bind_ok hc
  obtain ⟨_, h3, hc⟩ := bind_ok hc
  obtain ⟨τ, w, hv⟩ := e.eval_sound hp.sat hp.base hp.vars (asked_named hp.vars h1) h2
  have hp' := hp.grows hv.grows
  obtain ⟨hw, hb⟩ := num_val hf.hold hf.words e hv.runs
  have hf1 := (hf.word (w := w) (Nat.le_refl n)).word (w := num c) (Nat.le_refl (n + 1))
  have hf' := hf1.consFrom hf.below hf.low (x := x) (v := .ans (num c)) (o := .ans (n + 1)) (m := n + 2)
    (set_val _ (hn c))
    (Nat.le_refl _) fun c hc => by rw [List.mem_singleton.mp hc]; exact ⟨Nat.le_succ n, Nat.lt_succ_self _⟩
  refine fine_set ?_
  rw [hw]
  refine fine_set ?_
  rw [show (KExpr.lit (num c)).val (R.set n w) = num c from Nat.mod_eq_of_lt (hn c)]
  refine fine_atom trivial fun ev S hd => ?_
  cases hd
  refine fine_atom trivial fun ev S hd => ?_
  cases hd
  refine (ih hc ⟨τ, hp'.cons (l := ⟨x, .ans c, .const 0⟩) (v := .ans (num c))
      ⟨rfl, hp'.base, (zero_word hp'.sat).2, (rfl : num c = num c)⟩ (newName_ok h3) (by
        rw [held_cons, show held [⟨x, .ans c, .const 0⟩] = 0 from rfl, Nat.zero_add]
        exact hp'.room)⟩ hf' ((ho.same (S := (R.set n w).set (n + 1) (num c)) rfl).cons _ _)).mono fun T h => ?_
  exact h.tail (fun _ _ hr => ⟨_, .ask hv.runs hr⟩) (Nat.le_add_right n 2)
    (fun c hc => by rw [List.mem_singleton.mp hc]; exact Nat.le_succ n) fun r hr _ =>
      (set_num_ne _ _ (fresh_ne hr (Nat.le_succ n))).trans (set_num_ne R w (Nat.ne_of_lt hr))

end Gabbro.Core.Lang.M0a
