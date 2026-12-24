module

public import Core.Trusted.Proofs.Shown
public import Core.Lang.M0a.Proofs.Run.Expr
public import Core.Lang.M0a.Proofs.Run.Lock.Hand

/-
  What machine A does at the instruction of each line is what the line means, with the same exchange, or the line breaks
  a guarantee.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {R : Regs} {u v : CSys}
  {tr : List Exchange}
  {me : Ctx} {mo : Crowd}

/-- After the line the state holds what the line leaves, at the next address. -/
def Took (decl : Decl) (hw : Hw) (ρ : Nat → Reg) (W : List Nat) (R : Regs) (a : Atom) (u : CSys) (tr : List Exchange)
    (v : CSys) (me : Ctx := 0) (mo : Crowd := .alone) : Prop :=
  (∃ S, a.Does R tr S ∧ Carries decl hw ρ W S v me mo ∧ (v.ctl me).pc = (u.ctl me).pc + 1) ∨ a.Breaks R

/-- An access in the memory of the program changes no cell. -/
theorem access_world {pw d : Nat} {s : State} {via : Cap} {ev : Event} {o : Option Msg} (h : World decl pw s mo)
    (hv : ev.kind.writes = true → ev.value < wordBound) : World decl pw (Step.apply s (.access me via ev o d)) mo := by
  refine h.wrote rfl rfl rfl rfl (fun c cap => h.held c cap) (fun e => h.cache e) h.words fun l b x hx => ?_
  show (if ev.kind.writes then upd s.word ev.loc ev.value else s.word) b < wordBound
  split
  · rw [upd]
    split
    · exact hv ‹_›
    · exact (h.small l b x hx).2
  · exact (h.small l b x hx).2

theorem did_load {x a i : Nat} (hn : Names ρ t W) (hx : x ∈ W) (ha : a ∈ W) (hi : i ∈ W)
    (hu : Carries decl hw ρ W R u me mo) (h : Acts code hw u (Atom.instr ρ (.load x a i)) tr v me) :
    Took decl hw ρ W R (.load x a i) u tr v me mo := by
  by_cases hb : (Atom.load x a i).Breaks R
  · exact .inr hb
  obtain ⟨ws, hb⟩ := Classical.not_forall.mp hb
  obtain ⟨hws, hb⟩ := Classical.not_imp.mp hb
  have hlt := Nat.not_le.mp hb
  have hf := hu.arr a ha ws hws
  have hadd := hf.addr hu.world hlt
  obtain ⟨c, _, _, hword⟩ := hf
  obtain ⟨d, tl, r, rd, h1, h2, h3, hnw⟩ := h
  generalize hl : v.ctl me = l at h1
  cases h1
  have hw' := access_world (me := me) (d := d) (via := (u.ctl me).cap (ρ a)) (o := none)
      (ev := ⟨me, .read, ((u.ctl me).atJoin code).addr
    (ρ a) (ρ i), .na, u.ref.word (((u.ctl me).atJoin code).addr (ρ a) (ρ i)), readsFrom u.ref
    (((u.ctl me).atJoin code).addr (ρ a) (ρ i)), 1, 0, 0, {}, none, none⟩) hu.world nofun
  obtain ⟨h5, h6, h7⟩ := near_set hw' (Kept.same rfl rfl rfl) (.same rfl rfl rfl) rfl h2 hl
  have h8 : u.ref.word (((u.ctl me).atJoin code).addr (ρ a) (ρ i)) = ws[R.num i] := by
    rw [show ((u.ctl me).atJoin code).addr (ρ a) (ρ i) = wrapLoc (((u.ctl me).cap (ρ a)).loc + (u.ctl me).reg (ρ i))
        from rfl,
      hu.num i hi, hadd]
    exact hword _ _ (List.getElem?_eq_getElem hlt)
  rw [h8] at h7
  rw [h3]
  exact .inl ⟨_, .load hws (List.getElem?_eq_getElem hlt), hu.set hn h5 hx (fun q => .inl) h7, h6⟩

theorem did_store {a i w : Nat} (hn : Names ρ t W) (ha : a ∈ W) (hi : i ∈ W) (hw' : w ∈ W)
    (hu : Carries decl hw ρ W R u me mo) (h : Acts code hw u (Atom.instr ρ (.store a i w)) tr v me) :
    Took decl hw ρ W R (.store a i w) u tr v me mo := by
  by_cases hb : (Atom.store a i w).Breaks R
  · exact .inr hb
  obtain ⟨ws, hb⟩ := Classical.not_forall.mp hb
  obtain ⟨hws, hb⟩ := Classical.not_imp.mp hb
  have hlt := Nat.not_le.mp hb
  have hf := hu.arr a ha ws hws
  have hadd := hf.addr hu.world hlt
  obtain ⟨d, tl, r, rd, h1, h2, h3, hnw⟩ := h
  generalize hl : v.ctl me = l at h1
  cases h1
  have h4 : ((u.ctl me).atJoin code).addr (ρ a) (ρ i) = ((u.ctl me).cap (ρ a)).loc + R.num i := by
    rw [show ((u.ctl me).atJoin code).addr (ρ a) (ρ i) = wrapLoc (((u.ctl me).cap (ρ a)).loc + (u.ctl me).reg (ρ i))
        from rfl,
      hu.num i hi, hadd]
  rw [show ((u.ctl me).atJoin code).reg (ρ w) = R.num w from hu.num w hw', h4] at h2
  rw [h3]
  refine .inl ⟨_, .store hws hlt, hu.arrays (d := d) (rd := rd) (N := R.num) rfl
      (access_world (me := me) (d := d) (o := none)
    hu.world fun _ => hu.word w) h2 rfl (by rw [hl]; rfl) (by rw [hl]; exact hu.num) hu.word
    (fun b _ _ => by rw [hl]; rfl) (fun b hb hba l hl' => ?_) (fun l hl' => ?_) (fun _ b hb hba l hl' => ?_)
    (fun b hb _ hr => Firm.grip (s := u.ref) (.same rfl rfl rfl) (hu.grip b hb hr)) (fun _ => ?_)
    (fun hm => by
      rw [hl]
      refine (hu.locks hm).same rfl rfl rfl rfl rfl rfl rfl rfl fun b hb => ?_
      by_cases hba : b = a
      · rw [hba, hws]
        exact nofun
      · exact fun h => hb ((if_neg hba).trans h)), by rw [hl]; rfl⟩
  · exact hf.other hu.world (hu.arr b hb l hl') (hu.apart b hb a ha hba (by rw [hl']; exact nofun)
      (by rw [hws]; exact nofun)) hlt rfl rfl rfl
  · cases hl'
    rw [hl]
    exact hf.set rfl rfl rfl
  · rw [hl]
    exact hu.apart b hb a ha hba (by rw [hl']; exact nofun) (by rw [hws]; exact nofun)
  · rw [hl]
    exact Firm.grip (s := u.ref) (.same rfl rfl rfl) (hu.grip a ha (by rw [hws]; exact nofun))

theorem did_free {a : Nat} (hf : mo = .many → R.key a = true → me = 0) (hc : Calm decl hw) (ha : a ∈ W)
    (hu : Carries decl hw ρ W R u me mo)
    (h : Acts code hw u (Atom.instr ρ (.free a)) tr v me)
    (hme : decl.outside me = false := by first | assumption | exact Calm.main (by assumption)) :
    Took decl hw ρ W R (.free a) u tr v me mo := by
  by_cases hb : (Atom.free a).Breaks R
  · exact .inr hb
  obtain ⟨ws, hws⟩ := Option.ne_none_iff_exists'.mp hb
  obtain ⟨x, hm, _⟩ := hu.arr a ha ws hws
  obtain ⟨d, tl, r, rd, h1, h2, h3, hnw⟩ := h
  generalize hl : v.ctl me = l at h1
  cases h1
  obtain ⟨h4, h5⟩ := free_world (d := d) (sh := joinLabel (joinLabel (cellLabel u.ref ((u.ctl me).cap (ρ a)))
    ((u.ctl me).capLab (ρ a))) ((u.ctl me).atJoin code).ctlLab) hu.world hme hm
  rw [h3]
  exact .inl ⟨_, .free hws, hu.arrays (N := R.num) rfl h4 h2 rfl (by rw [hl]; rfl) (by rw [hl]; exact hu.num)
    hu.word (fun b _ _ => by rw [hl]; rfl)
    (fun b hb hba l hl' => h5 _ l (hu.apart b hb a ha hba (by rw [hl']; exact nofun) (by rw [hws]; exact nofun))
      (hu.arr b hb l hl')) (fun _ h => by cases h) (fun h => absurd rfl h)
    (fun b hb hba hr => free_grip (hu.grip b hb hr) (hu.apart b hb a ha hba hr (by rw [hws]; exact nofun)))
    (fun h => absurd rfl h) (K := (R.setArr a none).key) (fun hmo => by
      rw [hl]
      exact (hu.locks hmo).freed hu.world ha (by rw [hws]; exact nofun) hm
        (hu.grip a ha (by rw [hws]; exact nofun)) (hf hmo)), by rw [hl]; rfl⟩

theorem did_alloc {a s w : Nat} (hc : Calm decl hw) (hn : Names ρ t W) (ha : a ∈ W) (hs : s ∈ W) (hw' : w ∈ W)
    (hu : Carries decl hw ρ W R u me mo) (h : Acts code hw u (Atom.instr ρ (.allocS a s w)) tr v me)
    (hk : mo = .many → R.key a = false)
    (hme : decl.outside me = false := by first | assumption | exact Calm.main (by assumption)) :
    Took decl hw ρ W R (.allocS a s w) u tr v me mo := by
  by_cases hb : (Atom.allocS a s w).Breaks R
  · exact .inr hb
  rcases room_step hc hn ha hs hw' hu hme hk (.inl rfl) h with ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, h3⟩ <;> rw [h1]
  · exact .inl ⟨_, .granted hb, h2, h3⟩
  · exact .inl ⟨_, .refused hb, h2, h3⟩

/-- What a line does that writes no register and leaves the arrays alone. -/
theorem Near.took {a : Atom} (hn : Names ρ t W) (hu : Carries decl hw ρ W R u me mo)
    (h : Near decl hw (fun _ => False) u v me mo)
    (hp : (v.ctl me).pc = (u.ctl me).pc + 1) (hd : a.Does R tr R) : Took decl hw ρ W R a u tr v me mo :=
  .inl ⟨R, hd, hu.near hn h fun _ => False.elim, hp⟩

theorem did_send {z x c : Nat} (hn : Names ρ t W) (hz : z ∈ W) (hx : x ∈ W) (hu : Carries decl hw ρ W R u me mo)
    (h : Acts code hw u (Atom.instr ρ (.send z x c)) tr v me) : Took decl hw ρ W R (.send z x c) u tr v me mo := by
  by_cases hb : (Atom.send z x c).Breaks R
  · exact .inr hb
  obtain ⟨d, tl, r, rd, h1, h2, h3, hnw⟩ := h
  generalize hl : v.ctl me = l at h1
  cases h1
  rw [h3]
  show Took decl hw ρ W R _ u [.send c ((u.ctl me).reg (ρ x))] v me mo
  rw [hu.num x hx]
  exact (near_next hu.world (Kept.refl _) (.refl _) rfl h2 (by rw [hl]; rfl) (by rw [hl]; rfl) (by rw [hl]; rfl)).took
      hn hu
    (by rw [hl]; rfl) (.send (Decidable.not_not.mp hb))

theorem did_ask {z : Nat} (hn : Names ρ t W) (hz : z ∈ W) (hu : Carries decl hw ρ W R u me mo)
    (h : Acts code hw u (Atom.instr ρ (.ask z)) tr v me) : Took decl hw ρ W R (.ask z) u tr v me mo := by
  obtain ⟨d, tl, r, rd, h1, h2, h3, hnw⟩ := h
  generalize hl : v.ctl me = l at h1
  cases h1
  rw [h3]
  show Took decl hw ρ W R _ u [.ask ((u.ctl me).reg (ρ z))] v me mo
  rw [hu.num z hz]
  exact (near_next (s := Step.apply u.ref (.ask me ((u.ctl me).reg (ρ z)))) (hu.world.same rfl rfl rfl rfl
    (fun c cap => hu.world.held c cap) (fun e => hu.world.cache e) hu.world.words) (Kept.same rfl rfl rfl)
        (.same rfl rfl rfl) rfl h2 (by rw [hl]; rfl)
    (by rw [hl]; rfl) (by rw [hl]; rfl)).took hn hu
    (by rw [hl]; rfl) .ask

theorem did_assert {r : Nat} (hn : Names ρ t W) (hu : Carries decl hw ρ W R u me mo)
    (h : Acts code hw u (Atom.instr ρ (.assert r)) tr v me) : Took decl hw ρ W R (.assert r) u tr v me mo := by
  by_cases hb : (Atom.assert r).Breaks R
  · exact .inr hb
  obtain ⟨d, tl, r, rd, h1, h2, h3, hnw⟩ := h
  generalize hl : v.ctl me = l at h1
  cases h1
  rw [h3]
  exact (near_next hu.world (Kept.refl _) (.refl _) rfl h2 (by rw [hl]; rfl) (by rw [hl]; rfl) (by rw [hl]; rfl)).took
      hn hu
    (by rw [hl]; rfl) (.assert hb)

theorem newest_word {pw q : Nat} {s : State} {m : Msg} (h : World decl pw s mo) (hm : shownAnswer s me q = some m) :
    m.payload < wordBound := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp (newest_of_shown hm).2
  exact h.words p (List.mem_filter.mp (List.mem_of_getLast? hp)).1

theorem did_take {m p : Nat} (hn : Names ρ t W) (hm : m ∈ W) (hp : p ∈ W) (hu : Carries decl hw ρ W R u me mo)
    (h : Acts code hw u (Atom.instr ρ (.take m p)) tr v me) : Took decl hw ρ W R (.take m p) u tr v me mo := by
  obtain ⟨d, tl, r, rd, h1, h2, h3, hnw⟩ := h
  generalize hl : v.ctl me = l at h1
  cases h1
  rw [h3]
  show Took decl hw ρ W R _ u [.look ((u.ctl me).reg (ρ p)) ((shownAnswer u.ref me ((u.ctl me).reg (ρ p))).map
    Msg.payload)] v me mo
  obtain ⟨h4, h5⟩ := tick_world (d := d) (rd := rd) hu.world
  replace h2 : v.ref = Step.apply u.ref (.tick me d rd) := h2
  rw [← h2] at h4 h5
  rw [hu.num p hp]
  refine .inl ⟨_, .take fun x hx => ?_, ⟨h4, by rw [h2]; exact hu.ended, by rw [hl]; exact hu.num, hu.word,
    fun r hr => ?_, fun a ha ws he => ?_, by rw [hl]; exact hu.apart,
    fun a ha hr => by rw [hl]; exact (Firm.of_tick h2).grip (hu.grip a ha hr),
    fun hm => by rw [hl]; exact (hu.locks hm).firm (Firm.of_tick h2) h5 hu.ended rfl hu.owned⟩, by rw [hl]; rfl⟩
  · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
    exact newest_word hu.world hy
  · rw [hl]
    show Option.map _ (upd (u.ctl me).msg (ρ m) _ (ρ r)) = upd R.msg m _ r
    rw [upd, upd]
    by_cases he : r = m
    · rw [if_pos he, if_pos (congrArg ρ he)]
      exact congrArg (fun q => (shownAnswer u.ref me q).map Msg.payload) (hu.num p hp)
    · rw [if_neg he, if_neg fun h => he (hn.inj r hr m hm h)]
      exact hu.msg r hr
  · rw [hl]
    exact h5.filled (hu.arr a ha ws he)

theorem did_present {h m : Nat} (hn : Names ρ t W) (hh : h ∈ W) (hm : m ∈ W) (hu : Carries decl hw ρ W R u me mo)
    (ha : Acts code hw u (Atom.instr ρ (.present h m)) tr v me) : Took decl hw ρ W R (.present h m) u tr v me mo := by
  obtain ⟨d, tl, r, rd, h1, h2, h3, _⟩ := ha
  generalize hl : v.ctl me = l at h1
  cases h1
  obtain ⟨h5, h6, h7⟩ := near_set hu.world (Kept.refl _) (.refl _) rfl h2 hl
  rw [h3]
  refine .inl ⟨_, .present, hu.set hn h5 hh (fun q => .inl) (h7.trans ?_), h6⟩
  rw [← hu.msg m hm, Option.isSome_map]
  rfl

theorem did_payload {x m : Nat} (hn : Names ρ t W) (hx : x ∈ W) (hm : m ∈ W) (hu : Carries decl hw ρ W R u me mo)
    (ha : Acts code hw u (Atom.instr ρ (.payload x m)) tr v me) : Took decl hw ρ W R (.payload x m) u tr v me mo := by
  obtain ⟨d, tl, r, rd, h1, h2, h3, _⟩ := ha
  generalize hl : v.ctl me = l at h1
  cases h1
  obtain ⟨h5, h6, h7⟩ := near_set hu.world (Kept.refl _) (.refl _) rfl h2 hl
  rw [h3]
  refine .inl ⟨_, .payload, hu.set hn h5 hx (fun q => .inl) (h7.trans ?_), h6⟩
  rw [← hu.msg m hm]
  show ((u.ctl me).msg (ρ m)).elim 0 Msg.payload % _ = _
  cases (u.ctl me).msg (ρ m) <;> rfl

/-- What a line of a thin form needs of the crowd: only a context of the program is started, and only where the crowd
    is one of many. There a context takes a lock with a place only where it names the place, and context 0 makes the
    places. -/
def Extra.Fit (decl : Decl) (mo : Crowd) (me : Ctx) (R : Regs) : Extra → Prop
  | .spawn _ c _ => mo = .many ∧ decl.outside (R.num c) = false
  | .lock l _ | .unlock l => mo = .many ∧ (R.key l = true ∨ me = 0 ∨ l = 0)
  | .allocL .. => mo = .many ∧ me = 0
  | .share _ c => mo = .many ∧ decl.outside (R.num c) = false ∧ R.num c ≠ me
  | .pick .. => mo = .many
  | .grant _ c => mo = .many ∧ R.num c = 0 ∧ me ≠ 0
  | _ => True

/-- What a line needs of the crowd: the register of a place of a lock is not used for another array, and context 0 ends
    the places. -/
def Atom.Fit (decl : Decl) (mo : Crowd) (me : Ctx) (R : Regs) : Atom → Prop
  | .more x _ => x.Fit decl mo me R
  | .allocS a _ _ => mo = .many → R.key a = false
  | .free a => mo = .many → R.key a = true → me = 0
  | _ => True

theorem Atom.Fit.off {a : Atom} (h : a.Plain) : a.Fit decl .alone me R := by
  cases a with
  | more x on => exact h.elim
  | allocS | free => exact nofun
  | _ => exact trivial

theorem upd_on {f : Nat → Bool} {a b : Nat} (h : f b = true) : upd f a true b = true := by
  rw [upd]
  split
  · rfl
  · exact h

/-- A context of the program is started. -/
theorem spawn_world {pw : Nat} {s : State} {c d : Nat} (h : World decl pw s .many) (hc : decl.outside c = false) :
    World decl pw (Step.apply s (.spawn me c d)) .many := by
  refine ⟨h.main, fun e => ?_, h.durable, h.apart, h.inside, h.held, h.cache, h.words, h.guard, h.single, h.small⟩
  show upd s.started c true e = (upd s.started c true e && !decl.outside e)
  rw [upd]
  split
  · rename_i he
    rw [he, hc]
    rfl
  · exact h.started e

theorem did_more {x : Extra} {on : x.on = true} (hc : Calm decl hw) (hn : Names ρ t W)
    (hr : ∀ r ∈ x.writes ++ x.reads, r ∈ W)
    (hf : x.Fit decl mo me R) (hu : Carries decl hw ρ W R u me mo) (h : Acts code hw u (x.instr ρ) tr v me)
    (hb0 : (∀ b, R.arr b = none) → ∀ b x, ¬ Mine u.ref b x me)
    (hme : decl.outside me = false) : Took decl hw ρ W R (.more x on) u tr v me mo := by
  by_cases hb : x.Breaks R
  · exact .inr hb
  cases x with
  | lock l n =>
    obtain ⟨rfl, hf⟩ := hf
    obtain ⟨g1, g2⟩ := not_or.mp hb
    obtain ⟨w, rfl, h1, h2, h3⟩ := lock_step hn hu hme hf h
    exact .inl ⟨_, .more (.lock (Decidable.not_not.mp g1) (Classical.not_not.mp g2) h1), h2, h3⟩
  | unlock l =>
    obtain ⟨rfl, hf⟩ := hf
    obtain ⟨g1, g2⟩ := not_or.mp hb
    obtain ⟨w, rfl, h1, h2, h3⟩ := unlock_step hn hu hf g1 ((Classical.not_forall.mp g2).imp fun _ =>
      Classical.not_not.mp) h
    exact .inl ⟨_, .more (.unlock g1 h1), h2, h3⟩
  | allocL a s w b k p =>
    obtain ⟨rfl, rfl⟩ := hf
    obtain ⟨g1, g2⟩ := not_or.mp hb
    obtain ⟨g2, g3⟩ := not_or.mp g2
    obtain ⟨g3, g4⟩ := not_or.mp g3
    obtain ⟨g4, g5⟩ := not_or.mp g4
    obtain ⟨g5, g6⟩ := not_or.mp g5
    obtain ⟨g6, g7⟩ := not_or.mp g6
    cases Decidable.not_not.mp g1
    cases Decidable.not_not.mp g2
    cases Decidable.not_not.mp g3
    have g5 := Decidable.not_not.mp g5
    have g7 := Bool.eq_false_iff.mpr g7
    have hkeys : keysAfter R a a = upd R.key a true := if_neg g4
    rcases room_step hc hn (hr _ (.head _)) (hr _ (.tail _ (.head _))) (hr _ (.tail _ (.tail _ (.head _)))) hu hme
      (fun _ => g7) (.inr ⟨rfl, rfl, g4, rfl, g5, g6⟩) h with ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, h3⟩ <;> rw [h1, g5]
    · rw [g5, hkeys] at h2
      exact .inl ⟨_, .more (.placed g4 g5 g6 g7), h2, h3⟩
    · exact .inl ⟨_, .more (.notPlaced g4 g5 g6 g7), h2, h3⟩
  | share l c =>
    obtain ⟨rfl, h1, h2⟩ := hf
    obtain ⟨h3, h4, h5⟩ := share_step hn (hr _ (.tail _ (.head _))) hu (Bool.not_eq_false _ ▸ hb) h1 h2 h
    exact .inl ⟨_, h3 ▸ .more (.share (Bool.not_eq_false _ ▸ hb)), h4, h5⟩
  | pick l i =>
    cases hf
    obtain ⟨g1, g2⟩ := not_or.mp hb
    obtain ⟨g2, g3⟩ := not_or.mp g2
    have g3 : ∀ b, R.arr b = none := fun b => Classical.byContradiction fun h => g3 ⟨b, h⟩
    obtain ⟨h3, h4, h5⟩ := pick_step hn (hr _ (.head _)) (hr _ (.tail _ (.tail _ (.head _)))) hu
      (Decidable.not_not.mp g1) g3 (hb0 g3) h
    exact .inl ⟨_, h3 ▸ .more (.pick (Decidable.not_not.mp g1) (Bool.eq_false_iff.mpr g2) g3), h4, h5⟩
  | grant l c =>
    obtain ⟨rfl, h1, h2⟩ := hf
    obtain ⟨g1, g2⟩ := not_or.mp hb
    obtain ⟨g2, g3⟩ := not_or.mp g2
    have g1 := Bool.not_eq_false _ ▸ g1
    have g2 := Decidable.not_not.mp g2
    have g3 := Decidable.not_not.mp g3
    obtain ⟨h3, h4, h5⟩ := give_step hn (hr _ (.tail _ (.head _))) hu g1 g3 h1 h2 hme h
    exact .inl ⟨_, h3 ▸ .more (.give g1 g2 g3), h4, h5⟩
  | spawn s c d' =>
    obtain ⟨d, tl, r, rd, h1, h2, h3, hnw⟩ := h
    generalize hl : v.ctl me = l at h1
    have hs : s ∈ W := hr s (.head _)
    have hreg : (u.ctl me).reg (ρ c) = R.num c := hu.num c (hr c (.tail _ (.head _)))
    obtain ⟨rfl, hf⟩ := hf
    cases h1 with
    | spawn =>
      obtain ⟨h5, h6, h7⟩ := near_set (spawn_world (me := me) (d := d') hu.world (hreg ▸ hf)) (Kept.same rfl rfl rfl)
        (.same rfl rfl rfl rfl rfl upd_on) rfl h2 hl
      rw [h3]
      show Took decl hw ρ W R _ u [.start ((u.ctl me).reg (ρ c)) true] v me .many
      rw [hreg]
      exact .inl ⟨_, .more .started, hu.set hn h5 hs (fun q => .inl) h7, h6⟩
    | spawnFail =>
      obtain ⟨h5, h6, h7⟩ := near_set hu.world (Kept.refl _) (.refl _) rfl h2 hl
      rw [h3]
      show Took decl hw ρ W R _ u [.start ((u.ctl me).reg (ρ c)) false] v me .many
      rw [hreg]
      exact .inl ⟨_, .more .notStarted, hu.set hn h5 hs (fun q => .inl) h7, h6⟩
  | join c =>
    obtain ⟨d, tl, r, rd, h1, h2, h3, hnw⟩ := h
    generalize hl : v.ctl me = l at h1
    have hreg : (u.ctl me).reg (ρ c) = R.num c := hu.num c (hr c (.head _))
    cases h1
    rw [h3]
    show Took decl hw ρ W R _ u [.wait ((u.ctl me).reg (ρ c))] v me mo
    rw [hreg]
    exact (near_next hu.world (Kept.refl _) (.refl _) rfl h2 (by rw [hl]; rfl) (by rw [hl]; rfl)
      (by rw [hl]; rfl)).took hn hu (by rw [hl]; rfl) (.more .join)
  | mark n =>
    obtain ⟨d, tl, r, rd, h1, h2, h3, hnw⟩ := h
    generalize hl : v.ctl me = l at h1
    cases h1
    rw [h3]
    exact (near_next (s := Step.apply u.ref (.mark me n)) (hu.world.same rfl rfl rfl rfl hu.world.held hu.world.cache
      hu.world.words) (Kept.same rfl rfl rfl) (.same rfl rfl rfl) rfl h2 (by rw [hl]; rfl) (by rw [hl]; rfl)
      (by rw [hl]; rfl)).took hn hu (by rw [hl]; rfl) (.more .mark)
  | require n =>
    obtain ⟨d, tl, r, rd, h1, h2, h3, hnw⟩ := h
    generalize hl : v.ctl me = l at h1
    cases h1
    rw [h3]
    exact (near_next hu.world (Kept.refl _) (.refl _) rfl h2 (by rw [hl]; rfl) (by rw [hl]; rfl)
      (by rw [hl]; rfl)).took hn hu (by rw [hl]; rfl) (.more .require)
  | _ => exact .inr trivial

/-- Machine A at the instruction of a line but `stop` does what the line means, or the line breaks a guarantee. -/
theorem did {a : Atom} (hc : Calm decl hw) (hn : Names ρ t W) (hs : a ≠ .stop) (hr : ∀ r ∈ a.writes ++ a.reads, r ∈ W)
    (hu : Carries decl hw ρ W R u me mo) (h : Acts code hw u (a.instr ρ) tr v me)
    (hme : decl.outside me = false := by first | assumption | exact Calm.main (by assumption))
    (hf : a.Fit decl mo me R)
    (hb0 : ¬ a.Plain → (∀ b, R.arr b = none) → ∀ b x, ¬ Mine u.ref b x me) :
    Took decl hw ρ W R a u tr v me mo := by
  cases a with
  | load x a i =>
    exact did_load hn (hr _ (.head _)) (hr _ (.tail _ (.head _))) (hr _ (.tail _ (.tail _ (.head _)))) hu h
  | store a i w =>
    exact did_store hn (hr _ (.head _)) (hr _ (.tail _ (.head _))) (hr _ (.tail _ (.tail _ (.head _)))) hu h
  | allocS a s w =>
    exact did_alloc hc hn (hr _ (.head _)) (hr _ (.tail _ (.head _))) (hr _ (.tail _ (.tail _ (.head _)))) hu h hf
  | free a => exact did_free hf hc (hr _ (.head _)) hu h
  | send z v c => exact did_send hn (hr _ (.head _)) (hr _ (.tail _ (.head _))) hu h
  | ask z => exact did_ask hn (hr _ (.head _)) hu h
  | take m p => exact did_take hn (hr _ (.head _)) (hr _ (.tail _ (.head _))) hu h
  | present h' m => exact did_present hn (hr _ (.head _)) (hr _ (.tail _ (.head _))) hu h
  | payload x m => exact did_payload hn (hr _ (.head _)) (hr _ (.tail _ (.head _))) hu h
  | more x on => exact did_more hc hn hr hf hu h (hb0 id) hme
  | assert r => exact did_assert hn hu h
  | stop => exact absurd rfl hs

end Gabbro.Core.Lang.M0a
