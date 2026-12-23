module

public import Core.Lang.M0a.Proofs.Run.Back

/-
  An instruction of one context of the program leaves every other one alone: its cells with their words, its handles,
  and whether it has ended.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {R : Regs} {u v : CSys}
  {tr : List Exchange} {M : Nat} {c d : Ctx} {mo : Crowd}

/-- From `s` to `t` nothing of context `c` changed. -/
structure Aside (s t : State) (c : Ctx) : Prop where
  ended : t.ended c = s.ended c
  kept : Kept s t c
  firm : Firm s t c

theorem Aside.trans {s t u : State} (h : Aside s t c) (h' : Aside t u c) : Aside s u c :=
  ⟨h'.ended.trans h.ended, h.kept.trans h'.kept, h.firm.trans h'.firm⟩

/-- A step that touches no cell, and only the handles and the end of another context. -/
theorem Aside.same {s t : State} (h0 : t.ended c = s.ended c) (h1 : t.cells = s.cells) (h2 : t.creator = s.creator)
    (h3 : t.word = s.word) (h4 : t.held c = s.held c) : Aside s t c :=
  ⟨h0, Kept.same h1 h2 h3, fun b x hm => by rw [Mine, ← h1, ← h2]; exact hm, fun cap hx => by rw [h4]; exact hx⟩

theorem Aside.tick {s t : State} {e : Nat} {rd : Bool} (h : t = Step.apply s (.tick d e rd)) : Aside s t c := by
  rw [h]
  exact .same rfl rfl rfl rfl rfl

/-- Two contexts have no cell in common. -/
theorem Mine.ne {s : State} {b e : Loc} {x y : Ref.Cell} (h : Mine s b x c) (h' : Mine s e y d)
    (hn : c ≠ d) : b ≠ e := by
  rintro rfl
  have hx := h.1.symm.trans h'.1
  cases hx
  exact hn (h.2.2.symm.trans h'.2.2)

/-- A store of one context into a cell of its own. -/
theorem store_aside {pw l w : Nat} {s t : State} {b : Loc} {x : Ref.Cell} (hw : World decl pw s mo) (hn : c ≠ d)
    (hm : Mine s b x d) (hl : b ≤ l ∧ l < b + x.size) (h0 : t.ended = s.ended) (h1 : t.cells = s.cells)
    (h2 : t.creator = s.creator) (h3 : t.word = upd s.word l w) (h4 : t.held = s.held) : Aside s t c := by
  refine ⟨congrFun h0 c, fun e y hy => ⟨by rw [Mine, h1, h2]; exact hy, fun i hi => ?_⟩, .same h1 h2 h4⟩
  rw [h3]
  refine if_neg fun he => ?_
  rw [← he] at hl
  rcases hw.apart e b y x hy.1 hm.1 hy.live hm.live (hy.ne hm hn) with h | h
  · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi e) (Nat.le_trans h hl.1))
  · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hl.2 (Nat.le_trans h (Nat.le_add_right e i)))

/-- A new cell of one context. -/
theorem alloc_aside {b n lb pu e : Nat} {kd : Kind} {ly : Nat → Option (Nat × Nat)} {ex : Bool} {sh : Label} {s : State}
    (hw' : World decl hw.pageWords s mo) (hn : c ≠ d) (hd : decl.outside d = false)
    (h1 : ∀ e cell, s.cells e = some cell → cell.state ≠ .freed → e + cell.size ≤ b ∨ b + n ≤ e)
    (h2 : ∀ cell, s.cells b = some cell → cell.state = .freed) (h3 : b + n ≤ 2 ^ 64) :
    Aside s (Step.apply s (.alloc d b n lb kd pu e ly ex sh)) c := by
  refine ⟨rfl, (alloc_world hw' h1 h2 h3 fun h => by rw [hd] at h; cases h).2, fun e x hx => ?_, fun cap hx => ?_⟩
  · by_cases he : e = b
    · have h4 := (if_pos he).symm.trans hx.1
      cases h4
      exact absurd ((if_pos ⟨he, rfl⟩).symm.trans hx.2.2).symm hn
    · exact ⟨(if_neg he).symm.trans hx.1, hx.2.1, (if_neg fun h => he h.1).symm.trans hx.2.2⟩
  · show cap ∈ upd s.held d _ c
    rw [upd, if_neg hn]
    exact hx

/-- The end of a cell of one context. -/
theorem free_aside {e : Nat} {sh : Label} {cap : Cap} {x : Ref.Cell} {s : State} (hn : c ≠ d)
    (hm : Mine s cap.loc x d) : Aside s (Step.apply s (.free d cap e sh)) c := by
  have hcell : ∀ b, b ≠ cap.loc → (Step.apply s (.free d cap e sh)).cells b = s.cells b := fun b hb => if_neg hb
  refine ⟨rfl, fun b y hy => ⟨⟨(hcell b (hy.ne hm hn)).trans hy.1, hy.2⟩, fun _ _ => rfl⟩, fun b y hy => ?_,
      fun g hg => ?_⟩
  · by_cases hb : b = cap.loc
    · have h1 := (if_pos hb).symm.trans hy.1
      obtain ⟨z, _, rfl⟩ := Option.map_eq_some_iff.mp h1
      exact absurd hy.2.1 nofun
    · exact ⟨(hcell b hb).symm.trans hy.1, hy.2⟩
  · show g ∈ upd s.held d _ c
    rw [upd, if_neg hn]
    exact hg

/-- An instruction that computes leaves the other contexts alone. -/
theorem silent_aside {i : Instr} (hq : Silent i) (h : Acts code hw u i tr v d) : Aside u.ref v.ref c := by
  obtain ⟨e, tl, r, rd, h1, h2, _⟩ := h
  generalize v.ctl d = l at h1
  have h0 : r = none := by
    cases h1 <;> first | rfl | exact hq.elim
  subst h0
  exact .tick h2

/-- The instruction of a line that breaks no guarantee leaves the other contexts alone. -/
theorem line_aside {a : Atom} (hn : c ≠ d) (hd : decl.outside d = false) (hc : Calm decl hw)
    (hr : ∀ r ∈ a.writes ++ a.reads, r ∈ W) (hu : Carries decl hw ρ W R u d mo) (hb : ¬ a.Breaks R)
    (h : Acts code hw u (a.instr ρ) tr v d) : Aside u.ref v.ref c := by
  obtain ⟨e, tl, r, rd, h1, h2, _⟩ := h
  refine Aside.trans (t := applyOpt u.ref r) ?_ (.tick h2)
  generalize v.ctl d = l at h1
  cases a with
  | load x a i =>
    cases h1
    exact .same rfl rfl rfl rfl rfl
  | store a i w =>
    obtain ⟨ws, hb⟩ := Classical.not_forall.mp hb
    obtain ⟨hws, hb⟩ := Classical.not_imp.mp hb
    have hlt := Nat.not_le.mp hb
    have hf := hu.arr a (hr _ (.head _)) ws hws
    have hadd := hf.addr hu.world hlt
    obtain ⟨x, hm, hsize, _⟩ := hf
    have h4 : ((u.ctl d).atJoin code).addr (ρ a) (ρ i) = ((u.ctl d).cap (ρ a)).loc + R.num i := by
      rw [show ((u.ctl d).atJoin code).addr (ρ a) (ρ i) = wrapLoc (((u.ctl d).cap (ρ a)).loc + (u.ctl d).reg (ρ i))
        from rfl, hu.num i (hr _ (.tail _ (.head _))), hadd]
    cases h1
    exact store_aside hu.world hn hm (l := ((u.ctl d).atJoin code).addr (ρ a) (ρ i))
      (by rw [h4]; exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (hsize ▸ hlt) _⟩) rfl rfl rfl rfl rfl
  | allocS a s w =>
    cases h1 with
    | allocS _ _ _ _ _ _ _ _ base g1 g2 g3 g4 g5 g6 => exact alloc_aside (e := e) hu.world hn hd g3 g4 g5
    | allocSFail => exact .same rfl rfl rfl rfl rfl
    | allocSFresh =>
      have hz : hw.zeroesFresh = false := by assumption
      rw [hc.zeroes] at hz
      cases hz
  | free a =>
    obtain ⟨ws, hws⟩ := Option.ne_none_iff_exists'.mp hb
    obtain ⟨x, hm, _⟩ := hu.arr a (hr _ (.head _)) ws hws
    cases h1
    exact free_aside (e := e) hn hm
  | send | ask | take | present | payload | assert =>
    cases h1
    exact .same rfl rfl rfl rfl rfl
  | stop =>
    cases h1
    exact .same (if_neg hn) rfl rfl rfl (if_neg hn)
  | more x on =>
    cases x with
    | spawn => cases h1 <;> exact .same rfl rfl rfl rfl rfl
    | join | mark | require =>
      cases h1
      exact .same rfl rfl rfl rfl rfl
    | _ => exact absurd trivial hb

/-- What leaves a context alone, in a world that stays in order, is a step as that context sees it. -/
theorem Aside.near (h : Aside u.ref v.ref c) (hw' : World decl hw.pageWords v.ref mo) (hc : v.ctl c = u.ctl c) :
    Near decl hw (fun _ => False) u v c mo ∧ (v.ctl c).pc = (u.ctl c).pc :=
  ⟨⟨hw', h.ended, h.kept, h.firm, by rw [hc], by rw [hc], fun _ _ => by rw [hc]⟩, by rw [hc]⟩

end Gabbro.Core.Lang.M0a
