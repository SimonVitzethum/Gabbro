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

/-- From `s` to `t` nothing of context `c` changed; whether the places of the locks are still there is left open. -/
structure Adrift (s t : State) (c : Ctx) : Prop where
  ended : t.ended c = s.ended c
  mine : ∀ b x, Mine t b x c → Mine s b x c
  hand : Grew s t c
  none : c = 0 → ∀ l b x, LockPlace t l b x → LockPlace s l b x
  locks : ∀ l r, t.locks l = some (c, r) ↔ s.locks l = some (c, r)

theorem Aside.adrift {s t : State} (h : Aside s t c) : Adrift s t c :=
  ⟨h.ended, h.firm.mine, h.firm.hand, h.firm.none, h.firm.locks⟩

theorem Aside.trans {s t u : State} (h : Aside s t c) (h' : Aside t u c) : Aside s u c :=
  ⟨h'.ended.trans h.ended, h.kept.trans h'.kept, h.firm.trans h'.firm⟩

/-- A step that touches no cell, and only the handles and the end of another context. -/
theorem Aside.same {s t : State} (h0 : t.ended c = s.ended c) (h1 : t.cells = s.cells) (h2 : t.creator = s.creator)
    (h3 : t.word = s.word) (h4 : t.held c = s.held c) (h5 : t.locks = s.locks := by rfl)
    (h6 : s.started c = true → t.started c = true := by exact id) : Aside s t c :=
  ⟨h0, Kept.same h1 h2 h3 h5, fun b x hm => (mine_same h1 h2 h5).mp hm, .app ⟨[], by rw [h4, List.append_nil]⟩, h0,
    fun _ _ _ _ _ => (place_same h1 h2).mpr, fun _ _ _ _ => (place_same h1 h2).mp, fun l r => by rw [h5], h6⟩

theorem Aside.tick {s t : State} {e : Nat} {rd : Bool} (h : t = Step.apply s (.tick d e rd)) : Aside s t c := by
  rw [h]
  exact .same rfl rfl rfl rfl rfl

/-- A store of one context into a cell of its own. -/
theorem store_aside {pw l w : Nat} {s t : State} {b : Loc} {x : Ref.Cell} (hw : World decl pw s mo) (hn : c ≠ d)
    (hm : Mine s b x d) (hl : b ≤ l ∧ l < b + x.size) (h0 : t.ended = s.ended) (h1 : t.cells = s.cells)
    (h2 : t.creator = s.creator) (h3 : t.word = upd s.word l w) (h4 : t.held = s.held)
    (h5 : t.locks = s.locks := by rfl) (h6 : t.started = s.started := by rfl) : Aside s t c := by
  refine ⟨congrFun h0 c, fun e y hy => ⟨(mine_same h1 h2 h5).mpr hy, fun i hi => ?_,
    lockOf_eq (congrFun (congrFun h2 e) y.gen)⟩,
    .same h1 h2 h4 h5 h0 fun h => by rw [h6]; exact h⟩
  rw [h3]
  refine if_neg fun he => ?_
  rw [← he] at hl
  rcases hw.apart e b y x hy.1 hm.1 hy.live hm.live (hy.ne hm (ctx_ne hn)) with h | h
  · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi e) (Nat.le_trans h hl.1))
  · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hl.2 (Nat.le_trans h (Nat.le_add_right e i)))

/-- A new cell of one context. -/
theorem alloc_aside {b n lb pu e : Nat} {kd : Kind} {ly : Nat → Option (Nat × Nat)} {ex : Bool} {sh : Label} {s : State}
    (hw' : World decl hw.pageWords s mo) (hn : c ≠ d) (hd : decl.outside d = false)
    (h1 : ∀ e cell, s.cells e = some cell → cell.state ≠ .freed → e + cell.size ≤ b ∨ b + n ≤ e)
    (h2 : ∀ cell, s.cells b = some cell → cell.state = .freed) (h3 : b + n ≤ 2 ^ 64) (hp : Grants s d pu)
    (hpl : d = 0 → pu ≠ 0 → n = 1 ∧ ∀ e x, ¬ LockPlace s pu e x) :
    Aside s (Step.apply s (.alloc d b n lb kd pu e ly ex sh)) c := by
  refine ⟨rfl, (alloc_world hw' h1 h2 h3 (fun h => by rw [hd] at h; cases h) hpl).2, fun e x hx => ?_,
    .app ⟨[], ?_⟩, rfl, fun _ _ _ _ _ => place_old h2, fun h0 l e x hx => ?_, fun _ _ => Iff.rfl, id⟩
  · by_cases he : e = b
    · subst he
      exact absurd (Owner.ctx.inj ((owner_got hp hx.1).symm.trans hx.2.2)).symm hn
    · exact ⟨(if_neg he).symm.trans hx.1, hx.2.1, (owner_new he).symm.trans hx.2.2⟩
  · show upd s.held d _ c = s.held c ++ []
    rw [upd, if_neg hn, List.append_nil]
  · exact (place_new hx).elim (fun h => absurd (h0.trans h.2.1.symm) hn) And.right

/-- The end of a cell of one context. That of the place of a lock comes when the other contexts have ended. -/
theorem free_aside {e : Nat} {sh : Label} {cap : Cap} {x : Ref.Cell} {s : State} (hn : c ≠ d)
    (hm : Mine s cap.loc x d) (hl : lockOf s cap.loc x ≠ none → s.started c = true → s.ended c = true) :
      Aside s (Step.apply s (.free d cap e sh)) c := by
  have hcell : ∀ b, b ≠ cap.loc → (Step.apply s (.free d cap e sh)).cells b = s.cells b := fun b hb => if_neg hb
  refine ⟨rfl, fun b y hy => ⟨⟨(hcell b (hy.ne hm (ctx_ne hn))).trans hy.1, hy.2⟩, fun _ _ => rfl, rfl⟩, fun b y hy =>
    ?_,
      .app ⟨[], ?_⟩, rfl, fun hs he l b y hy => ?_, fun _ _ _ _ hy => (place_freed hy).2, fun _ _ => Iff.rfl, id⟩
  · by_cases hb : b = cap.loc
    · have h1 := (if_pos hb).symm.trans hy.1
      obtain ⟨z, _, rfl⟩ := Option.map_eq_some_iff.mp h1
      exact absurd hy.2.1 nofun
    · exact ⟨(hcell b hb).symm.trans hy.1, hy.2⟩
  · show upd s.held d _ c = s.held c ++ []
    rw [upd, if_neg hn, List.append_nil]
  · refine ⟨(hcell b fun hb => ?_).trans hy.1, hy.2⟩
    subst hb
    have := hy.1.symm.trans hm.1
    cases this
    rw [hl (by rw [hy.2.2]; exact nofun) hs] at he
    cases he

/-- An instruction that computes leaves the other contexts alone. -/
theorem silent_aside {i : Instr} (hq : Silent i) (h : Acts code hw u i tr v d) : Aside u.ref v.ref c := by
  obtain ⟨e, tl, r, rd, h1, h2, _⟩ := h
  generalize v.ctl d = l at h1
  have h0 : r = none := by
    cases h1 <;> first | rfl | exact hq.elim
  subst h0
  exact .tick h2

/-- The instruction of a line that breaks no guarantee leaves the other contexts alone. A place of a lock ends only when
    the other contexts have ended. -/
theorem line_aside {a : Atom} (hn : c ≠ d) (hd : decl.outside d = false) (hc : Calm decl hw)
    (hr : ∀ r ∈ a.writes ++ a.reads, r ∈ W) (hu : Carries decl hw ρ W R u d .many) (hb : ¬ a.Breaks R)
    (h : Acts code hw u (a.instr ρ) tr v d) (hf : a.Fit decl .many d R)
    (hlast : ∀ b, a = .free b → R.key b = true → u.ref.started c = true → u.ref.ended c = true)
    (hto : ∀ l, .hand l c ∉ tr) :
      Aside u.ref v.ref c := by
  obtain ⟨e, tl, r, rd, h1, h2, h3', hnw⟩ := h
  subst h3'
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
    | allocS _ _ _ _ _ _ _ _ base g1 g2 g3 g4 g5 g6 =>
      exact alloc_aside (e := e) hu.world hn hd g3 g4 g5 (.inl rfl) fun _ h => absurd rfl h
    | allocSFail => exact .same rfl rfl rfl rfl rfl
    | allocSFresh =>
      have hz : hw.zeroesFresh = false := by assumption
      rw [hc.zeroes] at hz
      cases hz
  | free a =>
    obtain ⟨ws, hws⟩ := Option.ne_none_iff_exists'.mp hb
    obtain ⟨x, hm, _⟩ := hu.arr a (hr _ (.head _)) ws hws
    cases h1
    refine free_aside (e := e) hn hm fun hl => ?_
    obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp hl
    exact hlast a rfl ((hu.locks rfl).tied a (hr _ (.head _)) hb l x ⟨hm.1, hm.2.1, hl⟩).2
  | send | ask | take | present | payload | assert =>
    cases h1
    exact .same rfl rfl rfl rfl rfl
  | stop =>
    cases h1
    exact .same (if_neg hn) rfl rfl rfl (if_neg hn)
  | more x on =>
    cases x with
    | spawn =>
      cases h1 with
      | spawn st r dom => exact .same rfl rfl rfl rfl rfl rfl upd_on
      | spawnFail => exact .same rfl rfl rfl rfl rfl
    | join | mark | require =>
      cases h1
      exact .same rfl rfl rfl rfl rfl
    | lock l n =>
      cases h1 with
      | lockWait => exact absurd trivial hnw
      | lock _ _ g1 g2 =>
        have hr := relocked_take (s := u.ref) (l := l) (c := d) (n := n)
        have h3 : ∀ r, u.ref.locks l ≠ some (c, r) := fun r h => by rw [g1] at h; cases h
        exact ⟨rfl, hr.kept h3, hr.firm h3 fun r h => hn (by rw [take_locks] at h; cases h; rfl)⟩
    | unlock l =>
      cases h1
      obtain ⟨n, h0⟩ := Option.ne_none_iff_exists'.mp fun h => hb (.inl h)
      have hloc := ((hu.locks rfl).mine l n).mpr h0
      have hr := relocked_give (s := u.ref) (l := l) (c := d)
      have h3 : ∀ r, u.ref.locks l ≠ some (c, r) := fun r h => hn (by rw [hloc] at h; cases h; rfl)
      exact ⟨rfl, hr.kept h3, hr.firm h3 fun r h => by rw [give_locks hloc] at h; cases h⟩
    | allocL b s w l k p =>
      obtain ⟨_, rfl⟩ := hf
      obtain ⟨g1, k⟩ := not_or.mp hb
      obtain ⟨g2, k⟩ := not_or.mp k
      obtain ⟨g3, k⟩ := not_or.mp k
      obtain ⟨g4, k⟩ := not_or.mp k
      obtain ⟨g5, k⟩ := not_or.mp k
      obtain ⟨g6, g7⟩ := not_or.mp k
      cases Decidable.not_not.mp g1
      cases Decidable.not_not.mp g2
      cases Decidable.not_not.mp g3
      obtain ⟨n, h0⟩ := Option.ne_none_iff_exists'.mp g6
      have hL := hu.locks rfl
      have hreg : (u.ctl 0).reg (ρ w) = 1 := (hu.num w (hr _ (.tail _ (.tail _ (.head _))))).trans
        (Decidable.not_not.mp g5)
      cases h1 with
      | allocS _ _ _ _ _ _ _ _ base k1 k2 k3 k4 k5 k6 =>
        exact alloc_aside (e := e) hu.world hn hd k3 k4 k5 (.inr ⟨rfl, n, (hL.mine b n).mpr h0⟩) fun _ _ =>
          ⟨hreg, hL.none rfl b (Bool.eq_false_iff.mpr g7)⟩
      | allocSFail => exact .same rfl rfl rfl rfl rfl
      | allocSFresh =>
        have hz : hw.zeroesFresh = false := by assumption
        rw [hc.zeroes] at hz
        cases hz
    | share l x =>
      cases h1
      refine .same rfl rfl rfl rfl ?_
      show upd u.ref.held _ _ c = _
      refine if_neg fun he => hto (lockAt u.ref ((u.ctl d).cap (ρ l))) ?_
      rw [he]
      exact .head _
    | pick l i =>
      cases h1
      exact .same rfl rfl rfl rfl rfl
    | grant l x =>
      obtain ⟨_, h0, _⟩ := hf
      cases h1
      have hx : (u.ctl d).reg (ρ x) = 0 := (hu.num x (hr _ (.tail _ (.head _)))).trans h0
      have hheld : ∀ s' : State, s' = applyOpt u.ref (some (.grant d ((u.ctl d).reg (ρ x)) ((u.ctl d).cap (ρ l)) none
          (joinLabel (joinLabel (cellLabel u.ref ((u.ctl d).cap (ρ l))) ((u.ctl d).capLab (ρ l)))
            ((u.ctl d).atJoin code).ctlLab))) → (c = 0 → ∃ cap, s'.held c = cap :: u.ref.held c ∨
              s'.held c = u.ref.held c ++ [cap]) ∧ (c ≠ 0 → s'.held c = u.ref.held c) := by
        rintro _ rfl
        refine ⟨fun hc0 => ⟨(u.ctl d).cap (ρ l), ?_⟩, fun hc0 => ?_⟩
        · show upd (upd u.ref.held d _) ((u.ctl d).reg (ρ x)) (State.given ..) c = _ ∨
            upd (upd u.ref.held d _) ((u.ctl d).reg (ρ x)) (State.given ..) c = _
          rw [hx, hc0, upd, if_pos rfl, State.given]
          split
          · exact .inl rfl
          · exact .inr rfl
        · show upd (upd u.ref.held d _) ((u.ctl d).reg (ρ x)) (State.given ..) c = _
          rw [hx, upd, if_neg hc0, upd, if_neg hn]
      obtain ⟨g1, g2⟩ := hheld _ rfl
      refine ⟨rfl, Kept.same rfl rfl rfl, fun _ _ => id, ⟨fun cap hm => ?_, fun h => ⟨[], ?_⟩⟩, rfl, fun _ _ _ _ _ =>
        id,
        fun _ _ _ _ => id, fun _ _ => Iff.rfl, id⟩
      · by_cases hc0 : c = 0
        · obtain ⟨cap', g1 | g1⟩ := g1 hc0
          · exact g1.symm ▸ .tail _ hm
          · exact g1.symm ▸ List.mem_append_left _ hm
        · exact (g2 hc0).symm ▸ hm
      · exact (g2 h).trans (List.append_nil _).symm
    | _ => exact absurd trivial hb

/-- The places of the locks are still there after a line that ends none. -/
theorem line_stay {a : Atom} (hc : Calm decl hw) (hr : ∀ r ∈ a.writes ++ a.reads, r ∈ W)
    (hu : Carries decl hw ρ W R u d .many) (hb : ¬ a.Breaks R) (h : Acts code hw u (a.instr ρ) tr v d)
    (hlast : ∀ b, a = .free b → R.key b = false) {l b : Nat} {x : Ref.Cell} (hp : LockPlace u.ref l b x) :
    LockPlace v.ref l b x := by
  obtain ⟨e, tl, r, rd, h1, h2, _, _⟩ := h
  have hz := hc.zeroes
  suffices hs : LockPlace (applyOpt u.ref r) l b x by
    rw [h2]
    exact (place_same rfl rfl).mpr hs
  generalize v.ctl d = m at h1
  cases a with
  | free a =>
    obtain ⟨ws, hws⟩ := Option.ne_none_iff_exists'.mp hb
    obtain ⟨y, hm, _⟩ := hu.arr a (hr _ (.head _)) ws hws
    cases h1
    refine ⟨(if_neg fun hl => ?_).trans hp.1, hp.2⟩
    have := ((hu.locks rfl).tied a (hr _ (.head _)) hb l x (hl ▸ hp)).2
    rw [hlast a rfl] at this
    cases this
  | allocS =>
    cases h1 with
    | allocS _ _ _ _ _ _ _ _ _ _ _ _ g4 => exact place_old (e := e) g4 hp
    | allocSFail => exact hp
    | allocSFresh => exact absurd hz (by rw [‹hw.zeroesFresh = false›]; exact nofun)
  | more x on =>
    cases x with
    | allocL =>
      cases h1 with
      | allocS _ _ _ _ _ _ _ _ _ _ _ _ g4 => exact place_old (e := e) g4 hp
      | allocSFail => exact hp
      | allocSFresh => exact absurd hz (by rw [‹hw.zeroesFresh = false›]; exact nofun)
    | spawn | join | mark | require | lock | unlock | share | pick | grant =>
      cases h1 <;> exact (place_same rfl rfl).mpr hp
    | _ => exact absurd trivial hb
  | _ => cases h1 <;> exact (place_same rfl rfl).mpr hp

/-- The end of a cell of one context is nothing to another one, but for the place of a lock. -/
theorem free_adrift {e : Nat} {sh : Label} {cap : Cap} {x : Ref.Cell} {s : State} (hn : c ≠ d)
    (hm : Mine s cap.loc x d) : Adrift s (Step.apply s (.free d cap e sh)) c := by
  refine ⟨rfl, fun b y hy => ?_, .app ⟨[], ?_⟩, fun _ _ _ _ hy => (place_freed hy).2, fun _ _ => Iff.rfl⟩
  · by_cases hb : b = cap.loc
    · have h1 := (if_pos hb).symm.trans hy.1
      obtain ⟨z, _, rfl⟩ := Option.map_eq_some_iff.mp h1
      exact absurd hy.2.1 nofun
    · exact ⟨(if_neg hb).symm.trans hy.1, hy.2⟩
  · show upd s.held d _ c = s.held c ++ []
    rw [upd, if_neg hn, List.append_nil]

/-- What leaves a context alone, in a world that stays in order, is a step as that context sees it. -/
theorem Aside.near (h : Aside u.ref v.ref c) (hw' : World decl hw.pageWords v.ref mo) (hc : v.ctl c = u.ctl c) :
    Near decl hw (fun _ => False) u v c mo ∧ (v.ctl c).pc = (u.ctl c).pc :=
  ⟨⟨hw', h.ended, h.kept, h.firm, by rw [hc], by rw [hc], fun _ _ => by rw [hc]⟩, by rw [hc]⟩

end Gabbro.Core.Lang.M0a
