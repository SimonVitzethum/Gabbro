module

public import Core.Lang.M0a.Proofs.Run.Expr
public import Core.Lang.M0a.Proofs.Run.Store

/-
  What machine A does at the instruction of each line is what the line means, with the same exchange, or the line breaks
  a guarantee.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {R : Regs} {u v : CSys}
  {tr : List Exchange}

/-- After the line the state holds what the line leaves, at the next address. -/
def Took (decl : Decl) (hw : Hw) (ρ : Nat → Reg) (W : List Nat) (R : Regs) (a : Atom) (u : CSys) (tr : List Exchange)
    (v : CSys) : Prop :=
  (∃ S, a.Does R tr S ∧ Carries decl hw ρ W S v ∧ (v.ctl 0).pc = (u.ctl 0).pc + 1) ∨ a.Breaks R

/-- An access in the memory of the program changes no cell. -/
theorem access_world {pw d : Nat} {s : State} {via : Cap} {ev : Event} {o : Option Msg} (h : World decl pw s) :
    World decl pw (Step.apply s (.access 0 via ev o d)) :=
  h.same rfl rfl rfl rfl (fun c cap => h.held c cap) (fun e => h.cache e) h.words

theorem did_load {x a i : Nat} (hn : Names ρ t W) (hx : x ∈ W) (ha : a ∈ W) (hi : i ∈ W)
    (hu : Carries decl hw ρ W R u) (h : Acts code hw u (Atom.instr ρ (.load x a i)) tr v) :
    Took decl hw ρ W R (.load x a i) u tr v := by
  by_cases hb : (Atom.load x a i).Breaks R
  · exact .inr hb
  obtain ⟨ws, hb⟩ := Classical.not_forall.mp hb
  obtain ⟨hws, hb⟩ := Classical.not_imp.mp hb
  have hlt := Nat.not_le.mp hb
  have hf := hu.arr a ha ws hws
  have hadd := hf.addr hu.world hlt
  obtain ⟨c, _, _, hword⟩ := hf
  obtain ⟨d, tl, r, rd, h1, h2, h3⟩ := h
  generalize hl : v.ctl 0 = l at h1
  cases h1
  have hw' := access_world (d := d) (via := (u.ctl 0).cap (ρ a)) (o := none) (ev := ⟨0, .read, ((u.ctl 0).atJoin code).addr
    (ρ a) (ρ i), .na, u.ref.word (((u.ctl 0).atJoin code).addr (ρ a) (ρ i)), readsFrom u.ref
    (((u.ctl 0).atJoin code).addr (ρ a) (ρ i)), 1, 0, 0⟩) hu.world
  obtain ⟨h5, h6, h7⟩ := near_set hw' (Kept.same rfl rfl rfl) (.same rfl rfl rfl) rfl h2 hl
  have h8 : u.ref.word (((u.ctl 0).atJoin code).addr (ρ a) (ρ i)) = ws[R.num i] := by
    rw [show ((u.ctl 0).atJoin code).addr (ρ a) (ρ i) = wrapLoc (((u.ctl 0).cap (ρ a)).loc + (u.ctl 0).reg (ρ i)) from rfl,
      hu.num i hi, hadd]
    exact hword _ _ (List.getElem?_eq_getElem hlt)
  rw [h8] at h7
  rw [h3]
  exact .inl ⟨_, .load hws (List.getElem?_eq_getElem hlt), hu.set hn h5 hx (fun q => .inl) h7, h6⟩

theorem did_store {a i w : Nat} (hn : Names ρ t W) (ha : a ∈ W) (hi : i ∈ W) (hw' : w ∈ W)
    (hu : Carries decl hw ρ W R u) (h : Acts code hw u (Atom.instr ρ (.store a i w)) tr v) :
    Took decl hw ρ W R (.store a i w) u tr v := by
  by_cases hb : (Atom.store a i w).Breaks R
  · exact .inr hb
  obtain ⟨ws, hb⟩ := Classical.not_forall.mp hb
  obtain ⟨hws, hb⟩ := Classical.not_imp.mp hb
  have hlt := Nat.not_le.mp hb
  have hf := hu.arr a ha ws hws
  have hadd := hf.addr hu.world hlt
  obtain ⟨d, tl, r, rd, h1, h2, h3⟩ := h
  generalize hl : v.ctl 0 = l at h1
  cases h1
  have h4 : ((u.ctl 0).atJoin code).addr (ρ a) (ρ i) = ((u.ctl 0).cap (ρ a)).loc + R.num i := by
    rw [show ((u.ctl 0).atJoin code).addr (ρ a) (ρ i) = wrapLoc (((u.ctl 0).cap (ρ a)).loc + (u.ctl 0).reg (ρ i)) from rfl,
      hu.num i hi, hadd]
  rw [show ((u.ctl 0).atJoin code).reg (ρ w) = R.num w from hu.num w hw', h4] at h2
  rw [h3]
  refine .inl ⟨_, .store hws hlt, hu.arrays (d := d) (rd := rd) (N := R.num) rfl (access_world (d := d) (o := none)
    hu.world) h2 rfl (by rw [hl]; rfl) (by rw [hl]; exact hu.num) hu.word
    (fun b _ _ => by rw [hl]; rfl) (fun b hb hba l hl' => ?_) (fun l hl' => ?_) (fun _ b hb hba l hl' => ?_)
    (fun b hb _ hr => Firm.grip (s := u.ref) (.same rfl rfl rfl) (hu.grip b hb hr)) (fun _ => ?_), by rw [hl]; rfl⟩
  · exact hf.other hu.world (hu.arr b hb l hl') (hu.apart b hb a ha hba (by rw [hl']; exact nofun)
      (by rw [hws]; exact nofun)) hlt rfl rfl rfl
  · cases hl'
    rw [hl]
    exact hf.set rfl rfl rfl
  · rw [hl]
    exact hu.apart b hb a ha hba (by rw [hl']; exact nofun) (by rw [hws]; exact nofun)
  · rw [hl]
    exact Firm.grip (s := u.ref) (.same rfl rfl rfl) (hu.grip a ha (by rw [hws]; exact nofun))

theorem did_free {a : Nat} (hc : Calm decl hw) (ha : a ∈ W) (hu : Carries decl hw ρ W R u)
    (h : Acts code hw u (Atom.instr ρ (.free a)) tr v) : Took decl hw ρ W R (.free a) u tr v := by
  by_cases hb : (Atom.free a).Breaks R
  · exact .inr hb
  obtain ⟨ws, hws⟩ := Option.ne_none_iff_exists'.mp hb
  obtain ⟨x, hm, _⟩ := hu.arr a ha ws hws
  obtain ⟨d, tl, r, rd, h1, h2, h3⟩ := h
  generalize hl : v.ctl 0 = l at h1
  cases h1
  obtain ⟨h4, h5⟩ := free_world (d := d) (sh := joinLabel (joinLabel (cellLabel u.ref ((u.ctl 0).cap (ρ a)))
    ((u.ctl 0).capLab (ρ a))) ((u.ctl 0).atJoin code).ctlLab) hu.world hc.main hm
  rw [h3]
  exact .inl ⟨_, .free hws, hu.arrays (N := R.num) rfl h4 h2 rfl (by rw [hl]; rfl) (by rw [hl]; exact hu.num)
    hu.word (fun b _ _ => by rw [hl]; rfl)
    (fun b hb hba l hl' => h5 _ l (hu.apart b hb a ha hba (by rw [hl']; exact nofun) (by rw [hws]; exact nofun))
      (hu.arr b hb l hl')) (fun _ h => by cases h) (fun h => absurd rfl h)
    (fun b hb hba hr => free_grip (hu.grip b hb hr) (hu.apart b hb a ha hba hr (by rw [hws]; exact nofun)))
    (fun h => absurd rfl h), by rw [hl]; rfl⟩

theorem did_alloc {a s w : Nat} (hc : Calm decl hw) (hn : Names ρ t W) (ha : a ∈ W) (hs : s ∈ W) (hw' : w ∈ W)
    (hu : Carries decl hw ρ W R u) (h : Acts code hw u (Atom.instr ρ (.allocS a s w)) tr v) :
    Took decl hw ρ W R (.allocS a s w) u tr v := by
  by_cases hb : (Atom.allocS a s w).Breaks R
  · exact .inr hb
  have hreg : ((u.ctl 0).atJoin code).reg (ρ w) = R.num w := hu.num w hw'
  obtain ⟨d, tl, r, rd, h1, h2, h3⟩ := h
  have hnum : ∀ n, n < wordBound → (v.ctl 0).reg = upd (u.ctl 0).reg (ρ s) n →
      (∀ r ∈ W, (v.ctl 0).reg (ρ r) = upd R.num s (n % wordBound) r) ∧
        ∀ r, upd R.num s (n % wordBound) r < wordBound := by
    intro n hlt hr
    rw [Nat.mod_eq_of_lt hlt]
    refine ⟨fun r hrw => ?_, fun r => ?_⟩
    · rw [hr, upd, upd]
      by_cases he : r = s
      · rw [if_pos he, if_pos (congrArg ρ he)]
      · rw [if_neg he, if_neg fun h => he (hn.inj r hrw s hs h)]
        exact hu.num r hrw
    · rw [upd]
      split
      · exact hlt
      · exact hu.word r
  generalize hl : v.ctl 0 = l at h1
  cases h1 with
  | allocS _ _ _ _ _ _ _ _ base g1 g2 g3 g4 g5 g6 =>
    rw [hreg] at h2 g1 g3 g5
    obtain ⟨h4, h5⟩ := alloc_world (c := 0) (lb := 0) (kd := kindOf 0) (pu := 0) (d := d)
      (ly := fun _ => some (0, 1)) (ex := false) (sh := joinLabel ((u.ctl 0).lab (ρ w)) ((u.ctl 0).atJoin code).ctlLab)
      hu.world g3 g4 g5 fun h => by rw [hc.main] at h; cases h
    rw [h3]
    show Took decl hw ρ W R _ u [.room (((u.ctl 0)).reg (ρ w)) true] v
    rw [hu.num w hw']
    refine .inl ⟨_, .granted hb, hu.arrays (N := upd R.num s (1 % wordBound)) (d := d) (rd := rd) rfl h4 h2 rfl ?_
      (hnum 1 one_lt_word (by rw [hl]; rfl)).1 (hnum 1 one_lt_word (by rw [hl]; rfl)).2 ?_ ?_ ?_ ?_ ?_ ?_,
      by rw [hl]; rfl⟩
    · rw [hl]; rfl
    · intro b hb hba
      rw [hl]
      exact if_neg fun h => hba (hn.inj b hb a ha h)
    · exact fun b hb _ l hl' => h5.filled (hu.arr b hb l hl')
    · intro l hl'
      cases hl'
      rw [hl, show Ctl.cap _ (ρ a) = _ from if_pos rfl]
      exact alloc_filled hu.world.durable
    · intro _ b hb hba l hl' he
      rw [hl, show Ctl.cap _ (ρ a) = _ from if_pos rfl] at he
      obtain ⟨x, h6, _⟩ := hu.arr b hb l hl'
      exact h6.live (g4 x ((congrArg u.ref.cells he).symm.trans h6.1))
    · intro b hb _ hr
      obtain ⟨l, hl'⟩ := Option.ne_none_iff_exists'.mp hr
      obtain ⟨x, h6, _⟩ := hu.arr b hb l hl'
      exact alloc_grip (hu.grip b hb hr) fun he => h6.live (g4 x ((congrArg u.ref.cells he).symm.trans h6.1))
    · intro _
      rw [hl, show Ctl.cap _ (ρ a) = _ from if_pos rfl]
      exact new_grip
  | allocSFail =>
    rw [h3]
    show Took decl hw ρ W R _ u [.room (((u.ctl 0)).reg (ρ w)) false] v
    rw [hu.num w hw']
    refine .inl ⟨_, .refused hb, hu.arrays (N := upd R.num s (0 % wordBound)) (s := u.ref) (d := d) (rd := rd) rfl
      hu.world h2 rfl ?_ (hnum 0 word_pos (by rw [hl]; rfl)).1 (hnum 0 word_pos (by rw [hl]; rfl)).2 ?_ ?_ ?_ ?_
      (fun b hb _ hr => hu.grip b hb hr) (fun h => absurd rfl h),
      by rw [hl]; rfl⟩
    · rw [hl]; rfl
    · intro b hb hba
      rw [hl]
      exact if_neg fun h => hba (hn.inj b hb a ha h)
    · exact fun b hb _ l hl' => hu.arr b hb l hl'
    · exact fun l hl' => by cases hl'
    · exact fun h => absurd rfl h
  | allocSFresh =>
    have hz : hw.zeroesFresh = false := by assumption
    rw [hc.zeroes] at hz
    cases hz

/-- What a line does that writes no register and leaves the arrays alone. -/
theorem Near.took {a : Atom} (hn : Names ρ t W) (hu : Carries decl hw ρ W R u) (h : Near decl hw (fun _ => False) u v)
    (hp : (v.ctl 0).pc = (u.ctl 0).pc + 1) (hd : a.Does R tr R) : Took decl hw ρ W R a u tr v :=
  .inl ⟨R, hd, hu.near hn h fun _ => False.elim, hp⟩

theorem did_send {z x c : Nat} (hn : Names ρ t W) (hz : z ∈ W) (hx : x ∈ W) (hu : Carries decl hw ρ W R u)
    (h : Acts code hw u (Atom.instr ρ (.send z x c)) tr v) : Took decl hw ρ W R (.send z x c) u tr v := by
  by_cases hb : (Atom.send z x c).Breaks R
  · exact .inr hb
  obtain ⟨d, tl, r, rd, h1, h2, h3⟩ := h
  generalize hl : v.ctl 0 = l at h1
  cases h1
  rw [h3]
  show Took decl hw ρ W R _ u [.send c ((u.ctl 0).reg (ρ x))] v
  rw [hu.num x hx]
  exact (near_next hu.world (Kept.refl _) (.refl _) rfl h2 (by rw [hl]; rfl) (by rw [hl]; rfl) (by rw [hl]; rfl)).took hn hu
    (by rw [hl]; rfl) (.send (Decidable.not_not.mp hb))

theorem did_ask {z : Nat} (hn : Names ρ t W) (hz : z ∈ W) (hu : Carries decl hw ρ W R u)
    (h : Acts code hw u (Atom.instr ρ (.ask z)) tr v) : Took decl hw ρ W R (.ask z) u tr v := by
  obtain ⟨d, tl, r, rd, h1, h2, h3⟩ := h
  generalize hl : v.ctl 0 = l at h1
  cases h1
  rw [h3]
  show Took decl hw ρ W R _ u [.ask ((u.ctl 0).reg (ρ z))] v
  rw [hu.num z hz]
  exact (near_next (s := Step.apply u.ref (.ask 0 ((u.ctl 0).reg (ρ z)))) (hu.world.same rfl rfl rfl rfl
    (fun c cap => hu.world.held c cap) (fun e => hu.world.cache e) hu.world.words) (Kept.same rfl rfl rfl) (.same rfl rfl rfl) rfl h2 (by rw [hl]; rfl)
    (by rw [hl]; rfl) (by rw [hl]; rfl)).took hn hu
    (by rw [hl]; rfl) .ask

theorem did_assert {r : Nat} (hn : Names ρ t W) (hu : Carries decl hw ρ W R u)
    (h : Acts code hw u (Atom.instr ρ (.assert r)) tr v) : Took decl hw ρ W R (.assert r) u tr v := by
  by_cases hb : (Atom.assert r).Breaks R
  · exact .inr hb
  obtain ⟨d, tl, r, rd, h1, h2, h3⟩ := h
  generalize hl : v.ctl 0 = l at h1
  cases h1
  rw [h3]
  exact (near_next hu.world (Kept.refl _) (.refl _) rfl h2 (by rw [hl]; rfl) (by rw [hl]; rfl) (by rw [hl]; rfl)).took hn hu
    (by rw [hl]; rfl) (.assert hb)

theorem newest_word {pw q : Nat} {s : State} {m : Msg} (h : World decl pw s) (hm : newestReceived s 0 q = some m) :
    m.payload < wordBound := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hm
  exact h.words p (List.mem_filter.mp (List.mem_of_getLast? hp)).1

theorem did_take {m p : Nat} (hn : Names ρ t W) (hm : m ∈ W) (hp : p ∈ W) (hu : Carries decl hw ρ W R u)
    (h : Acts code hw u (Atom.instr ρ (.take m p)) tr v) : Took decl hw ρ W R (.take m p) u tr v := by
  obtain ⟨d, tl, r, rd, h1, h2, h3⟩ := h
  generalize hl : v.ctl 0 = l at h1
  cases h1
  rw [h3]
  show Took decl hw ρ W R _ u [.look ((u.ctl 0).reg (ρ p)) ((newestReceived u.ref 0 ((u.ctl 0).reg (ρ p))).map
    Msg.payload)] v
  obtain ⟨h4, h5⟩ := tick_world (d := d) (rd := rd) hu.world
  replace h2 : v.ref = Step.apply u.ref (.tick 0 d rd) := h2
  rw [← h2] at h4 h5
  rw [hu.num p hp]
  refine .inl ⟨_, .take fun x hx => ?_, ⟨h4, by rw [h2]; exact hu.ended, by rw [hl]; exact hu.num, hu.word,
    fun r hr => ?_, fun a ha ws he => ?_, by rw [hl]; exact hu.apart,
    fun a ha hr => by rw [hl]; exact (Firm.of_tick h2).grip (hu.grip a ha hr)⟩, by rw [hl]; rfl⟩
  · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
    exact newest_word hu.world hy
  · rw [hl]
    show Option.map _ (upd (u.ctl 0).msg (ρ m) _ (ρ r)) = upd R.msg m _ r
    rw [upd, upd]
    by_cases he : r = m
    · rw [if_pos he, if_pos (congrArg ρ he)]
      exact congrArg (fun q => (newestReceived u.ref 0 q).map Msg.payload) (hu.num p hp)
    · rw [if_neg he, if_neg fun h => he (hn.inj r hr m hm h)]
      exact hu.msg r hr
  · rw [hl]
    exact h5.filled (hu.arr a ha ws he)

theorem did_present {h m : Nat} (hn : Names ρ t W) (hh : h ∈ W) (hm : m ∈ W) (hu : Carries decl hw ρ W R u)
    (ha : Acts code hw u (Atom.instr ρ (.present h m)) tr v) : Took decl hw ρ W R (.present h m) u tr v := by
  obtain ⟨d, tl, r, rd, h1, h2, h3⟩ := ha
  generalize hl : v.ctl 0 = l at h1
  cases h1
  obtain ⟨h5, h6, h7⟩ := near_set hu.world (Kept.refl _) (.refl _) rfl h2 hl
  rw [h3]
  refine .inl ⟨_, .present, hu.set hn h5 hh (fun q => .inl) (h7.trans ?_), h6⟩
  rw [← hu.msg m hm, Option.isSome_map]
  rfl

theorem did_payload {x m : Nat} (hn : Names ρ t W) (hx : x ∈ W) (hm : m ∈ W) (hu : Carries decl hw ρ W R u)
    (ha : Acts code hw u (Atom.instr ρ (.payload x m)) tr v) : Took decl hw ρ W R (.payload x m) u tr v := by
  obtain ⟨d, tl, r, rd, h1, h2, h3⟩ := ha
  generalize hl : v.ctl 0 = l at h1
  cases h1
  obtain ⟨h5, h6, h7⟩ := near_set hu.world (Kept.refl _) (.refl _) rfl h2 hl
  rw [h3]
  refine .inl ⟨_, .payload, hu.set hn h5 hx (fun q => .inl) (h7.trans ?_), h6⟩
  rw [← hu.msg m hm]
  show ((u.ctl 0).msg (ρ m)).elim 0 Msg.payload % _ = _
  cases (u.ctl 0).msg (ρ m) <;> rfl

/-- Machine A at the instruction of a line but `stop` does what the line means, or the line breaks a guarantee. -/
theorem did {a : Atom} (hc : Calm decl hw) (hn : Names ρ t W) (hs : a ≠ .stop) (hr : ∀ r ∈ a.writes ++ a.reads, r ∈ W)
    (hu : Carries decl hw ρ W R u) (h : Acts code hw u (a.instr ρ) tr v) : Took decl hw ρ W R a u tr v := by
  cases a with
  | load x a i => exact did_load hn (hr _ (.head _)) (hr _ (.tail _ (.head _))) (hr _ (.tail _ (.tail _ (.head _)))) hu h
  | store a i w => exact did_store hn (hr _ (.head _)) (hr _ (.tail _ (.head _))) (hr _ (.tail _ (.tail _ (.head _)))) hu h
  | allocS a s w =>
    exact did_alloc hc hn (hr _ (.head _)) (hr _ (.tail _ (.head _))) (hr _ (.tail _ (.tail _ (.head _)))) hu h
  | free a => exact did_free hc (hr _ (.head _)) hu h
  | send z v c => exact did_send hn (hr _ (.head _)) (hr _ (.tail _ (.head _))) hu h
  | ask z => exact did_ask hn (hr _ (.head _)) hu h
  | take m p => exact did_take hn (hr _ (.head _)) (hr _ (.tail _ (.head _))) hu h
  | present h' m => exact did_present hn (hr _ (.head _)) (hr _ (.tail _ (.head _))) hu h
  | payload x m => exact did_payload hn (hr _ (.head _)) (hr _ (.tail _ (.head _))) hu h
  | more x on => exact (x.off on).elim
  | assert r => exact did_assert hn hu h
  | stop => exact absurd rfl hs

end Gabbro.Core.Lang.M0a
