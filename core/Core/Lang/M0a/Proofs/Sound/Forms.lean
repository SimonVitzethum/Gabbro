module

public import Core.Lang.M0a.Proofs.Sound.Frame
public import Core.Lang.M0a.Proofs.Sound.Place
public import Core.Lang.M0a.Proofs.Decls.More

/-
  A checked block never goes wrong, form by form: every statement but the loop and the blocks of an `if`.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

/-- What the checker promises of a block: from values its place describes no run goes wrong, and one that comes to the
    end of the block comes to values that a place of the result describes. -/
def Good (d : Decls) (num : Name → Nat) (b : Body) : Prop :=
  ∀ {p : Place} {ps : List Place} {s : Vals} {ms : List Int} {tr : List Exchange} {o : Outcome}, b.check d p = .ok ps →
    p.Of d.memory num s ms → Run num s b tr o → o.Fine d.memory ∧ ∀ s', o = .fin s' → ∃ q ∈ ps, q.Of d.memory num s' ms

variable {num : Name → Nat} {f g : Facts} {σ τ : Nat → Int} {vars : List Slot} {s : Vals} {ms : List Int} {p q : Place}
  {d : Decls} {b h k : Body} {ps : List Place} {tr : List Exchange} {o : Outcome}

theorem changeable_slot {x : Name} {t : Ty} (h : changeable d vars x = .ok t) :
    ∃ n u, findSlot vars x = some ⟨n, .word true t, u⟩ := by
  rw [changeable] at h
  split at h
  · rename_i hs
    cases h
    exact ⟨_, _, hs⟩
  · cases h
  · cases h

/-- A changeable word is one of the run. -/
theorem Place.At.isWord {x : Name} {t : Ty} (h : p.At d.memory num s ms σ) (hc : changeable d p.vars x = .ok t) :
    s.word x ≠ none ∧ ∀ l, findSlot p.vars x = some l → l.name = x ∧ l.shape = .word true t := by
  obtain ⟨n, u, hl⟩ := changeable_slot hc
  obtain ⟨v, hv, hi⟩ := h.vars.find hl
  refine ⟨?_, fun l hl' => ?_⟩
  · have hf := hi.fits
    rw [Vals.word, hv]
    cases v with
    | word => exact nofun
    | _ => exact hf.elim
  · rw [hl] at hl'
    cases hl'
    exact ⟨findSlot_name (vars := p.vars) hl, rfl⟩

/-- The word `x` gets the value of a new term. -/
theorem Place.At.setWord {x : Name} {t : Ty} {y : Term} {w : Nat} (h : p.At d.memory num s ms σ)
    (hl : ∀ l, findSlot p.vars x = some l → l.name = x ∧ l.shape = .word true t) (hy : y.den σ = w)
    (hv : y.v < p.facts.tab.size) (hw : w < wordBound) :
    ({ p with vars := updateSlot p.vars x fun s => { s with term := y } } : Place).At d.memory num (s.put x (.word w)) ms σ :=
  h.update (fun _ => rfl) (fun l hf => by
    obtain ⟨h1, h2⟩ := hl l hf
    refine ⟨h1, hv, by show 0 ≤ y.den σ ∧ y.den σ ≤ maxWord; rw [hy]; exact word_le hw, ?_⟩
    show l.shape.Fits num (.word w) (y.den σ)
    rw [h2, hy]
    exact rfl) fun _ => Nat.le_refl _

/-- A new word. -/
theorem Place.At.newWord {x : Name} {mu : Bool} {t : Ty} {y : Term} {w : Nat} (h : p.At d.memory num s ms σ)
    (hn : x ∉ p.vars.map Slot.name) (hy : y.den σ = w) (hv : y.v < p.facts.tab.size) (hw : w < wordBound) :
    ({ p with vars := ⟨x, .word mu t, y⟩ :: p.vars } : Place).At d.memory num ((x, .word w) :: s) ms σ :=
  h.cons (l := ⟨x, .word mu t, y⟩) ⟨rfl, hv, by rw [hy]; exact word_le hw, hy⟩ hn (by
    rw [held_cons, show held [⟨x, .word mu t, y⟩] = 0 from rfl, Nat.zero_add]
    exact h.room)

theorem Place.At.array {a : Name} {mu : Bool} {t : Term} (h : p.At d.memory num s ms σ)
    (ha : livingArray d p.vars a = .ok (mu, t)) : ∃ ws, s.array a = some ws ∧ t.den σ = ws.length ∧
      t.v < p.facts.tab.size ∧ ∀ w ∈ ws, w < wordBound := by
  obtain ⟨n, m, hl⟩ := livingArray_ok ha
  obtain ⟨v, hv, hi⟩ := h.vars.find hl
  have hf := hi.fits
  cases v with
  | arr ws =>
    have hw : s.array a = some ws := by rw [Vals.array, hv]
    obtain ⟨h1, h2, _, h3⟩ := h.vars.array_den hl hw
    exact ⟨ws, hw, h1, h2, h3⟩
  | _ => exact hf.elim

theorem index_sound {a : Name} {mu : Bool} {t : Term} {e : Num} (h : p.At d.memory num s ms σ)
    (ha : livingArray d p.vars a = .ok (mu, t)) (hi : indexOk d p.vars t e p.facts = .ok g) :
    ∃ ws i τ, s.array a = some ws ∧ e.run s = some i ∧ i < ws.length ∧ (∀ w ∈ ws, w < wordBound) ∧
      Grows p.facts σ g τ := by
  obtain ⟨ws, h1, h2, h3, h4⟩ := h.array ha
  obtain ⟨_, h5, hi⟩ := bind_ok hi
  obtain ⟨⟨r, f⟩, h6, hi⟩ := bind_ok hi
  obtain ⟨_, h7, hi⟩ := bind_ok hi
  cases hi
  obtain ⟨τ, i, h8⟩ := e.eval_sound h.sat h.base h.vars (ty_named h.vars e h5) h6
  have h9 := h8.grows.sat.follows (need_ok h7)
  rw [h8.den, h8.grows.agree.den h3, h2] at h9
  exact ⟨ws, i, τ, h1, h8.runs, by omega, h4, h8.grows⟩

theorem good_done : Good d num .done := by
  intro p ps s ms tr o hc hp hr
  cases hc
  cases hr with
  | cut => exact ⟨hp.elim fun _ hp => hp.fine, nofun⟩
  | wrong hb => exact hb.elim
  | done => exact ⟨trivial, fun s' he => by cases he; exact ⟨p, List.mem_cons_self, hp⟩⟩

theorem good_ret : Good d num .ret := by
  intro p ps s ms tr o hc hp hr
  cases hr with
  | cut => exact ⟨hp.elim fun _ hp => hp.fine, nofun⟩
  | ret => exact ⟨trivial, nofun⟩
  | wrong hb => exact hb.elim

theorem good_letNum {x : Name} {mu : Bool} {t : Option Ty} {e : Num} (ih : Good d num k) :
    Good d num (.letNum x mu t e k) := by
  intro p ps s ms tr o hc ⟨σ, hp⟩ hr
  rw [Body.check] at hc
  obtain ⟨u, h1, hc⟩ := bind_ok hc
  obtain ⟨⟨y, f⟩, h2, hc⟩ := bind_ok hc
  obtain ⟨_, h3, hc⟩ := bind_ok hc
  have hn : e.Named s := by
    cases t with
    | some t => obtain ⟨_, h1, _⟩ := bind_ok h1; exact asked_named hp.vars h1
    | none => obtain ⟨_, h1, _⟩ := bind_ok h1; exact ty_named hp.vars e h1
  obtain ⟨τ, w, hv⟩ := e.eval_sound hp.sat hp.base hp.vars hn h2
  cases hr with
  | cut => exact ⟨hp.fine, nofun⟩
  | wrong hb => exact absurd (hv.runs.symm.trans hb) nofun
  | letNum he hk =>
    cases he.symm.trans hv.runs
    obtain ⟨υ, h4, h5, h6⟩ := copy_sound hv.grows.sat (Nat.lt_of_lt_of_le hp.base hv.grows.size) hv.den hv.known hv.word
    exact ih hc ⟨υ, (hp.grows (hv.grows.trans h4)).newWord (newName_ok h3) h5 h6 hv.word⟩ hk

theorem good_setNum {x : Name} {e : Num} (ih : Good d num k) : Good d num (.setNum x e k) := by
  intro p ps s ms tr o hc ⟨σ, hp⟩ hr
  rw [Body.check] at hc
  obtain ⟨u, h1, hc⟩ := bind_ok hc
  obtain ⟨_, h3, hc⟩ := bind_ok hc
  obtain ⟨⟨y, f⟩, h2, hc⟩ := bind_ok hc
  obtain ⟨hx, hl⟩ := hp.isWord h1
  obtain ⟨τ, w, hv⟩ := e.eval_sound hp.sat hp.base hp.vars (asked_named hp.vars h3) h2
  cases hr with
  | cut => exact ⟨hp.fine, nofun⟩
  | wrong hb =>
    rcases hb with hb | hb
    · exact absurd (hv.runs.symm.trans hb) nofun
    · exact absurd hb hx
  | setNum _ he hk =>
    cases he.symm.trans hv.runs
    obtain ⟨υ, h4, h5, h6⟩ := copy_sound hv.grows.sat (Nat.lt_of_lt_of_le hp.base hv.grows.size) hv.den hv.known hv.word
    exact ih hc ⟨υ, (hp.grows (hv.grows.trans h4)).setWord hl h5 h6 hv.word⟩ hk

theorem good_letLoad {x a : Name} {mu : Bool} {e : Num} (ih : Good d num k) : Good d num (.letLoad x mu a e k) := by
  intro p ps s ms tr o hc ⟨σ, hp⟩ hr
  rw [Body.check] at hc
  obtain ⟨⟨_, len⟩, h1, hc⟩ := bind_ok hc
  obtain ⟨f, h2, hc⟩ := bind_ok hc
  obtain ⟨_, h3, hc⟩ := bind_ok hc
  obtain ⟨ws, i, τ, h4, h5, h6, h7, h8⟩ := index_sound hp h1 h2
  cases hr with
  | cut => exact ⟨hp.fine, nofun⟩
  | wrong hb => exact absurd (hb ws i h4 h5) (Nat.not_le.mpr h6)
  | letLoad ha _ hw hk =>
    cases ha.symm.trans h4
    have hw := h7 _ (List.mem_of_getElem? hw)
    obtain ⟨υ, h9, h10, h11⟩ := sat_fresh h8.sat (Nat.lt_of_lt_of_le hp.base h8.size) (word_le hw)
    exact ih hc ⟨υ, (hp.grows (h8.trans h9)).newWord (newName_ok h3) h10 h11 hw⟩ hk

theorem good_setLoad {x a : Name} {e : Num} (ih : Good d num k) : Good d num (.setLoad x a e k) := by
  intro p ps s ms tr o hc ⟨σ, hp⟩ hr
  rw [Body.check] at hc
  obtain ⟨u, h1, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨⟨_, len⟩, h2, hc⟩ := bind_ok hc
  obtain ⟨f, h3, hc⟩ := bind_ok hc
  obtain ⟨hx, hl⟩ := hp.isWord h1
  obtain ⟨ws, i, τ, h4, h5, h6, h7, h8⟩ := index_sound hp h2 h3
  cases hr with
  | cut => exact ⟨hp.fine, nofun⟩
  | wrong hb =>
    rcases hb with hb | hb
    · exact absurd hb hx
    · exact absurd (hb ws i h4 h5) (Nat.not_le.mpr h6)
  | setLoad _ ha _ hw hk =>
    cases ha.symm.trans h4
    have hw := h7 _ (List.mem_of_getElem? hw)
    obtain ⟨υ, h9, h10, h11⟩ := sat_fresh h8.sat (Nat.lt_of_lt_of_le hp.base h8.size) (word_le hw)
    exact ih hc ⟨υ, (hp.grows (h8.trans h9)).setWord hl h10 h11 hw⟩ hk

/-- An array keeps its slot when a word of it changes. -/
theorem Place.At.setArray {a : Name} {mu : Bool} {t : Term} {ws : List Nat} {i w : Nat} (h : p.At d.memory num s ms σ)
    (ha : livingArray d p.vars a = .ok (mu, t)) (hw : s.array a = some ws) (hv : w < wordBound) :
    p.At d.memory num (s.put a (.arr (ws.set i w))) ms σ := by
  have h1 := h.update (x := a) (u := id) (v := .arr (ws.set i w)) (fun _ => rfl) (fun l hl => by
    obtain ⟨n, m, hl'⟩ := livingArray_ok ha
    rw [hl'] at hl
    cases hl
    obtain ⟨v, hf, hi⟩ := h.vars.find hl'
    have hw' : v = .arr ws := by
      rw [find_array hw] at hf
      exact (Option.some.inj hf).symm
    subst hw'
    obtain ⟨h2, h3, h4⟩ := hi.fits
    refine ⟨hi.name, hi.known, hi.word, ?_⟩
    show _ ∧ _ ∧ _
    rw [List.length_set]
    refine ⟨h2, h3, fun y hy => ?_⟩
    rcases List.mem_or_eq_of_mem_set hy with hy | hy
    · exact h4 y hy
    · exact hy ▸ hv) fun _ => Nat.le_refl _
  have h2 : updateSlot p.vars a id = p.vars := by
    rw [updateSlot]
    refine (List.map_congr_left fun l _ => ?_).trans (List.map_id _)
    split <;> rfl
  rw [h2] at h1
  exact h1

theorem good_store {a : Name} {e v : Num} (ih : Good d num k) : Good d num (.store a e v k) := by
  intro p ps s ms tr o hc ⟨σ, hp⟩ hr
  rw [Body.check] at hc
  obtain ⟨⟨mu, len⟩, h1, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨f, h2, hc⟩ := bind_ok hc
  obtain ⟨_, h3, hc⟩ := bind_ok hc
  obtain ⟨⟨y, f'⟩, h9, hc⟩ := bind_ok hc
  obtain ⟨ws, i, τ, h4, h5, h6, h7, h8⟩ := index_sound hp h1 h2
  have hp' := hp.grows h8
  obtain ⟨υ, w, hv⟩ := v.eval_sound hp'.sat hp'.base hp'.vars (asked_named hp.vars h3) h9
  cases hr with
  | cut => exact ⟨hp.fine, nofun⟩
  | wrong hb =>
    rcases hb with hb | hb
    · exact absurd (hv.runs.symm.trans hb) nofun
    · exact absurd (hb ws i h4 h5) (Nat.not_le.mpr h6)
  | store ha hi _ he hk =>
    cases ha.symm.trans h4
    cases he.symm.trans hv.runs
    exact ih hc ⟨υ, (hp'.grows hv.grows).setArray (d := d) h1 h4 hv.word⟩ hk

theorem good_alloc {a : Name} {mu : Bool} {e : Num} (ihh : Good d num h) (ih : Good d num k) :
    Good d num (.alloc a mu e h k) := by
  intro p ps s ms tr o hc ⟨σ, hp⟩ hr
  rw [Body.check] at hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨_, h1, hc⟩ := bind_ok hc
  obtain ⟨⟨y, f⟩, h2, hc⟩ := bind_ok hc
  obtain ⟨_, hm, hc⟩ := bind_ok hc
  obtain ⟨ws, h3, hc⟩ := bind_ok hc
  obtain ⟨_, h4, hc⟩ := bind_ok hc
  obtain ⟨_, h5, hc⟩ := bind_ok hc
  obtain ⟨τ, n, hv⟩ := e.eval_sound hp.sat hp.base hp.vars (asked_named hp.vars h1) h2
  have hp' := hp.grows hv.grows
  have hws : ws = [] := List.isEmpty_iff.mp (need_ok h4)
  cases hr with
  | cut => exact ⟨hp.fine, nofun⟩
  | wrong hb => exact absurd (hv.runs.symm.trans hb) nofun
  | granted he hk =>
    cases he.symm.trans hv.runs
    obtain ⟨υ, h6, h7, h8⟩ := copy_sound hv.grows.sat (Nat.lt_of_lt_of_le hp.base hv.grows.size) hv.den hv.known hv.word
    have hhigh := hv.grows.sat.high y
    rw [hv.den] at hhigh
    refine ih hc ⟨υ, (hp'.grows h6).cons (l := ⟨a, .arr mu (max 1 (f.high y).toNat), (f.copy y).1⟩) ⟨rfl, h8, ?_, ?_⟩
      (newName_ok h5) ?_⟩ hk
    · rw [h7]
      exact word_le hv.word
    · refine ⟨by rw [h7, List.length_replicate], ?_, fun w hw => ?_⟩
      · rw [List.length_replicate]
        exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,
          Nat.le_trans (Int.toNat_natCast n ▸ Int.toNat_le_toNat hhigh) (Nat.le_max_right _ _)⟩
      · rw [List.eq_of_mem_replicate hw]
        exact Nat.lt_of_le_of_lt (Nat.zero_le _) hv.word
    · have hm := need_ok hm
      rw [hv.grows.sat.ok, Bool.false_or, decide_eq_true_eq] at hm
      rw [held_cons, Nat.add_comm]
      exact hm
  | refused _ hk ho =>
    refine ⟨(ihh h3 ⟨τ, hp'⟩ hk).1, fun s' he => ?_⟩
    rw [he] at ho
    exact ho.elim
  | refusedOn _ hk =>
    obtain ⟨q, hq, _⟩ := (ihh h3 ⟨τ, hp'⟩ hk).2 _ rfl
    rw [hws] at hq
    cases hq

theorem good_free {a : Name} (ih : Good d num k) : Good d num (.free a k) := by
  intro p ps s ms tr o hc ⟨σ, hp⟩ hr
  rw [Body.check] at hc
  obtain ⟨⟨mu, t⟩, h1, hc⟩ := bind_ok hc
  obtain ⟨ws, h2, _⟩ := hp.array h1
  cases hr with
  | cut => exact ⟨hp.fine, nofun⟩
  | wrong hb => exact absurd (h2.symm.trans hb) nofun
  | free _ hk => exact ih hc ⟨σ, hp.gone⟩ hk

theorem good_send {c : Name} {e : Num} (ih : Good d num k) : Good d num (.send c e k) := by
  intro p ps s ms tr o hc ⟨σ, hp⟩ hr
  rw [Body.check] at hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨_, h1, hc⟩ := bind_ok hc
  obtain ⟨⟨y, f⟩, h2, hc⟩ := bind_ok hc
  obtain ⟨τ, n, hv⟩ := e.eval_sound hp.sat hp.base hp.vars (asked_named hp.vars h1) h2
  cases hr with
  | cut => exact ⟨hp.fine, nofun⟩
  | wrong hb => exact absurd (hv.runs.symm.trans hb) nofun
  | send _ hk => exact ih hc ⟨τ, hp.grows hv.grows⟩ hk

theorem good_ask {x c : Name} {e : Num} (ih : Good d num k) : Good d num (.ask x c e k) := by
  intro p ps s ms tr o hc ⟨σ, hp⟩ hr
  rw [Body.check] at hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨_, h1, hc⟩ := bind_ok hc
  obtain ⟨⟨y, f⟩, h2, hc⟩ := bind_ok hc
  obtain ⟨_, h3, hc⟩ := bind_ok hc
  obtain ⟨τ, n, hv⟩ := e.eval_sound hp.sat hp.base hp.vars (asked_named hp.vars h1) h2
  have hp' := hp.grows hv.grows
  cases hr with
  | cut | askSent => exact ⟨hp.fine, nofun⟩
  | wrong hb => exact absurd (hv.runs.symm.trans hb) nofun
  | ask _ hk =>
    exact ih hc ⟨τ, hp'.cons (l := ⟨x, .ans c, .const 0⟩) (v := .ans (num c))
      ⟨rfl, hp'.base, (zero_word hp'.sat).2, (rfl : num c = num c)⟩ (newName_ok h3) (by
        rw [held_cons, show held [⟨x, .ans c, .const 0⟩] = 0 from rfl, Nat.zero_add]
        exact hp'.room)⟩ hk

theorem good_poll {x a : Name} {mu : Bool} {n : Nat} (ihh : Good d num h) (ih : Good d num k) :
    Good d num (.poll x mu a n h k) := by
  intro p ps s ms tr o hc ⟨σ, hp⟩ hr
  rw [Body.check] at hc
  split at hc
  · rename_i hf
    have hq : ∃ q, s.quest a = some q := by
      obtain ⟨v, hv, hi⟩ := hp.vars.find hf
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
    cases hr with
    | cut | looking => exact ⟨hp.fine, nofun⟩
    | wrong hb =>
      rcases hb with hb | hb | hb
      · exact absurd (hq.symm.trans hb) nofun
      · exact absurd hb (bne_iff_ne.mp (need_ok h1))
      · exact absurd hb (Nat.not_le.mpr (decide_eq_true_eq.mp (need_ok h2)))
    | answered _ _ hw hk =>
      obtain ⟨υ, h6, h7, h8⟩ := sat_fresh hg.sat hg.base (word_le hw)
      refine ih hc ⟨υ, (hg.grows h6).newWord ?_ h7 h8 hw⟩ hk
      show x ∉ (goneSlot p.vars a).map Slot.name
      rw [goneSlot, updateSlot_names (u := fun s => { s with shape := .gone, term := .const 0 }) fun _ => rfl]
      exact newName_ok h5
    | late _ hk ho =>
      refine ⟨(ihh h3 ⟨σ, hg⟩ hk).1, fun s' he => ?_⟩
      rw [he] at ho
      exact ho.elim
    | lateOn _ hk =>
      obtain ⟨q, hq, _⟩ := (ihh h3 ⟨σ, hg⟩ hk).2 _ rfl
      rw [hws] at hq
      cases hq
  · cases hc
  · cases hc

theorem good_more {f : Form} {on : f.on = true} {xs : List Name} {es : List Num} {b e : Body} (ihe : Good d num e)
    (ih : Good d num k) : Good d num (.more f on xs es b e k) := by
  intro p ps s ms tr o hc ⟨σ, hp⟩ hr
  cases more_ok hc with
  | start _ _ he h5 hc' =>
    cases hr with
    | cut => exact ⟨hp.fine, nofun⟩
    | wrong hb => exact hb.elim
    | started hk =>
      exact ih hc' ⟨σ, hp.cons (l := ⟨_, .ctx, .const 0⟩) (v := .ctx (num _)) ⟨rfl, hp.base, (zero_word hp.sat).2,
          trivial⟩
        (newName_ok h5) (by
          rw [held_cons, show held [⟨_, .ctx, .const 0⟩] = 0 from rfl, Nat.zero_add]
          exact hp.room)⟩ hk
    | startRefused hk ho =>
      refine ⟨(ihe he ⟨σ, hp⟩ hk).1, fun s' he => ?_⟩
      rw [he] at ho
      exact ho.elim
    | startRefusedOn hk =>
      obtain ⟨q, hq, _⟩ := (ihe he ⟨σ, hp⟩ hk).2 _ rfl
      cases hq
  | wait _ _ hf hc' =>
    cases hr with
    | cut => exact ⟨hp.fine, nofun⟩
    | wrong hb =>
      obtain ⟨v, hv, hi⟩ := hp.vars.find hf
      have hi := hi.fits
      cases v with
      | ctx c =>
        have hb : s.context _ = none := hb
        rw [Vals.context, hv] at hb
        cases hb
      | _ => exact hi.elim
    | waited _ hk => exact ih hc' ⟨σ, hp.gone⟩ hk

theorem good_assert {c : Cond} (ih : Good d num k) : Good d num (.assert c k) := by
  intro p ps s ms tr o hc ⟨σ, hp⟩ hr
  rw [Body.check] at hc
  obtain ⟨_, h1, hc⟩ := bind_ok hc
  obtain ⟨f, h2, hc⟩ := bind_ok hc
  obtain ⟨b, h3, h4, h5⟩ := assumeAll_sound hp.sat hp.base hp.vars (cond_named hp.vars h1) h2
  have hb := h4 nofun
  cases hr with
  | cut => exact ⟨hp.fine, nofun⟩
  | wrong hs => exact absurd (h3.trans (congrArg some hb)) hs
  | assert _ hk =>
    obtain ⟨τ, h6⟩ := h5 hb
    exact ih hc ⟨τ, hp.grows h6⟩ hk

end Gabbro.Core.Lang.M0a
