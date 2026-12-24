module

public import Core.Lang.M0a.Proofs.Run.Store

/-
  What a context finds in the place of a lock it takes, and what it leaves there. To take the lock makes the place the
  context's own, with the word that lies there; to give the lock back takes it from the context again. No other context
  notices either.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {R S : Regs} {u v : CSys} {s s' : State}
  {me c : Ctx} {mo : Crowd} {l b : Nat} {x : Ref.Cell} {pw : Nat}

/-- From `s` to `s'` only who holds lock `l` changes. -/
structure Relocked (s s' : State) (l : Lock) : Prop where
  cells : s'.cells = s.cells
  creator : s'.creator = s.creator
  word : s'.word = s.word
  held : s'.held = s.held
  ended : s'.ended = s.ended
  started : s'.started = s.started
  locks : ∀ k, k ≠ l → s'.locks k = s.locks k

theorem Relocked.owner (h : Relocked s s' l) (hl : lockOf s b x ≠ some l) : owner s' b x = owner s b x := by
  rw [M0a.owner, M0a.owner, lockOf_eq (congrFun (congrFun h.creator b) x.gen), h.creator]
  cases hk : lockOf s b x with
  | none => rfl
  | some k =>
    dsimp only
    rw [h.locks k fun he => hl (hk.trans (congrArg some he))]

theorem Relocked.mine (h : Relocked s s' l) (hl : lockOf s b x ≠ some l) {o : Owner} :
    Mine s' b x o ↔ Mine s b x o := by
  rw [Mine, Mine, h.cells, h.owner hl]

theorem Relocked.lockOf (h : Relocked s s' l) : lockOf s' b x = lockOf s b x :=
  lockOf_eq (congrFun (congrFun h.creator b) x.gen)

theorem Relocked.place (h : Relocked s s' l) {k : Lock} : LockPlace s' k b x ↔ LockPlace s k b x :=
    place_same h.cells h.creator

/-- Who does not hold the lock does not use its place. -/
theorem Mine.unlocked (h : Mine s b x c) (hs : ∀ r, s.locks l ≠ some (c, r)) : M0a.lockOf s b x ≠ some l := by
  intro hl
  rcases owner_ctx h.2.2 with ⟨h1, _⟩ | ⟨k, r, h1, h2⟩
  · rw [hl] at h1
    cases h1
  · rw [hl] at h1
    cases h1
    exact hs r h2

/-- A change of who holds a lock, to and from others, is nothing to context `c`. -/
theorem Relocked.kept (h : Relocked s s' l) (h1 : ∀ r, s.locks l ≠ some (c, r)) : Kept s s' c := fun b x hx =>
  ⟨(h.mine (hx.unlocked h1)).mpr hx, fun i _ => by rw [h.word], h.lockOf⟩

theorem Relocked.firm (h : Relocked s s' l) (h1 : ∀ r, s.locks l ≠ some (c, r)) (h2 : ∀ r, s'.locks l ≠ some (c, r)) :
    Firm s s' c := by
  refine ⟨fun b x hx => (h.mine ?_).mp hx, .app ⟨[], by rw [h.held, List.append_nil]⟩, congrFun h.ended c,
    fun _ _ _ _ _ => h.place.mpr, fun _ _ _ _ => h.place.mp, fun k r => ?_, ?_⟩
  · rw [← h.lockOf]
    exact hx.unlocked h2
  · by_cases hk : k = l
    · rw [hk]
      exact ⟨fun h => (h2 r h).elim, fun h => (h1 r h).elim⟩
    · rw [h.locks k hk]
  · rw [h.started]
    exact id

/-- To take lock `l`. -/
theorem relocked_take {c : Ctx} {n : Nat} : Relocked s (Step.apply s (.lockAcquire c l n)) l :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ hk => if_neg hk⟩

/-- To give it back. -/
theorem relocked_give {c : Ctx} : Relocked s (Step.apply s (.lockRelease c l)) l :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ hk => if_neg fun h => hk h.1⟩

theorem take_locks {c : Ctx} {n : Nat} : (Step.apply s (.lockAcquire c l n)).locks l = some (c, n) := if_pos rfl

theorem give_locks {c : Ctx} {n : Nat} (h : s.locks l = some (c, n)) : (Step.apply s (.lockRelease c l)).locks l =
    none := if_pos ⟨rfl, by rw [h]; rfl⟩

theorem take_world {n : Nat} (h : World decl pw s mo) (hme : decl.outside me = false) :
    World decl pw (Step.apply s (.lockAcquire me l n)) mo := by
  refine ⟨h.main, h.started, h.durable, h.apart, h.inside, h.held, h.cache, h.words, fun k o hk => ?_, h.single,
    h.small⟩
  replace hk : upd s.locks l (some (me, n)) k = some o := hk
  rw [upd] at hk
  split at hk
  · cases hk
    exact hme
  · exact h.guard k o hk

theorem give_world (h : World decl pw s mo) : World decl pw (Step.apply s (.lockRelease me l)) mo := by
  refine ⟨h.main, h.started, h.durable, h.apart, h.inside, h.held, h.cache, h.words, fun k o hk => ?_, h.single,
    h.small⟩
  replace hk : (if k = l ∧ (s.locks l).map Prod.fst = some me then none else s.locks k) = some o := hk
  split at hk
  · cases hk
  · exact h.guard k o hk

/-- By a handle of the place of a lock the context sees the word there: a lock has one place. -/
theorem placeWord_some {cap : Cap} (h : World decl pw s mo) (hc : cap ∈ s.held me) (hp : LockPlace s l cap.loc x) :
    placeWord s me l = some (s.word cap.loc) := by
  have hf : ∀ (c : Cap) w, ((s.cells c.loc).bind fun x => if x.state = .live ∧ M0a.lockOf s c.loc x = some l then
      some (s.word c.loc) else none) = some w → w = s.word cap.loc := fun c w hw => by
    obtain ⟨y, h1, h2⟩ := Option.bind_eq_some_iff.mp hw
    split at h2
    · rename_i h3
      cases h2
      rw [h.single l _ _ y x ⟨h1, h3⟩ hp]
    · cases h2
  cases hw : placeWord s me l with
  | none =>
    have := List.findSome?_eq_none_iff.mp hw cap hc
    rw [hp.1, Option.bind_some, if_pos hp.2] at this
    cases this
  | some w =>
    obtain ⟨c, _, h1⟩ := List.exists_of_findSome?_eq_some hw
    exact congrArg some (hf c w h1)

/-- A context without a handle of the place of a lock sees nothing there, whatever was left in it. -/
theorem placeWord_unheld (h : ∀ cap ∈ s.held me, ∀ x, ¬ LockPlace s l cap.loc x) : placeWord s me l = none := by
  refine List.findSome?_eq_none_iff.mpr fun c hm => ?_
  cases hc : s.cells c.loc with
  | none => rfl
  | some y =>
    rw [Option.bind_some, if_neg fun h' => h c hm y ⟨hc, h'⟩]

theorem placeWord_none (h : ∀ b x, ¬ LockPlace s l b x) : placeWord s me l = none := by
  refine List.findSome?_eq_none_iff.mpr fun c _ => ?_
  cases hc : s.cells c.loc with
  | none => rfl
  | some y =>
    rw [Option.bind_some, if_neg fun h' => h _ y ⟨hc, h'⟩]

/-- What the context finds in the place of a lock is a word, where a register names the place, and else nothing. -/
theorem Latched.finds {cap : Reg → Cap} (h : Latched ρ W R s cap me) (hw' : World decl pw s mo)
    (hf : R.key l = true ∨ me = 0 ∨ l = 0) :
    R.key l = true ∧ placeWord s me l = some (s.word (cap (ρ l)).loc) ∧ s.word (cap (ρ l)).loc < wordBound ∨
      R.key l = false ∧ placeWord s me l = .none ∧ ∀ b x, ¬ LockPlace s l b x := by
  cases hk : R.key l with
  | true =>
    obtain ⟨_, h1, _, x, h2, _⟩ := h.key l hk
    exact .inl ⟨rfl, placeWord_some hw' h1 h2, (hw'.small _ _ _ h2).2⟩
  | false =>
    have hn : ∀ b x, ¬ LockPlace s l b x := by
      rcases hf with h1 | h1 | h1
      · rw [hk] at h1
        cases h1
      · exact h.none h1 l hk
      · exact fun b x hx => (lockOf_some hx.2.2).2.1 h1
    exact .inr ⟨rfl, placeWord_none hn, hn⟩

/-- After context `me` took or gave back lock `l`, its registers hold what `S` says: the place is behind register `l`
    as long as the context holds the lock. -/
theorem Carries.relock (hu : Carries decl hw ρ W R u me .many) (hr : Relocked u.ref s' l)
    (hw' : World decl hw.pageWords s' .many) (hv : (v.ctl me).cap = (u.ctl me).cap ∧ (v.ctl me).msg = (u.ctl me).msg ∧
      (v.ctl me).reg = (u.ctl me).reg) (hS : S.num = R.num ∧ S.msg = R.msg ∧ S.key = R.key ∧ S.given = R.given)
    (hm : ∀ k r, s'.locks k = some (me, r) ↔ S.mine k = some r)
    (ha : ∀ a ∈ W, S.arr a ≠ none → S.arr a = R.arr a ∧ (a = l → R.key a = false) ∨ a = l ∧ R.key l = true ∧
      S.arr a = some [u.ref.word ((u.ctl me).cap (ρ l)).loc] ∧ ∃ r, s'.locks l = some (me, r)) :
    Carries decl hw ρ W S ⟨s', v.ctl, v.uarch, v.timeline⟩ me .many := by
  obtain ⟨hc, hg, hrg⟩ := hv
  obtain ⟨hS1, hS2, hS3, hS4⟩ := hS
  have hL := hu.locks rfl
  -- the cell behind a register is the place of the lock exactly where the register names it
  have hcell : ∀ a ∈ W, S.arr a ≠ none → ∃ x, Mine s' ((u.ctl me).cap (ρ a)).loc x me ∧
    Grip u.ref ((u.ctl me).cap (ρ a)) me ∧
      ((u.ctl me).cap (ρ a)).gen = x.gen ∧ (S.arr a = R.arr a ∧ Mine u.ref ((u.ctl me).cap (ρ a)).loc x me ∧
        lockOf u.ref ((u.ctl me).cap (ρ a)).loc x ≠ some l ∨ a = l ∧ R.key l = true ∧
        S.arr a = some [u.ref.word ((u.ctl me).cap (ρ l)).loc] ∧ LockPlace u.ref l ((u.ctl me).cap (ρ a)).loc x) := by
    intro a haw hra
    rcases ha a haw hra with ⟨h1, h2⟩ | ⟨rfl, h1, h2, r, h3⟩
    · obtain ⟨x, hx⟩ := hu.owned a haw (h1 ▸ hra)
      have hl : lockOf u.ref ((u.ctl me).cap (ρ a)).loc x ≠ some l := fun hl => by
        obtain ⟨h3, h4⟩ := hL.tied a haw (h1 ▸ hra) l x ⟨hx.1, hx.2.1, hl⟩
        rw [h2 h3.symm] at h4
        cases h4
      have hgr := hu.grip a haw (h1 ▸ hra)
      exact ⟨x, (hr.mine hl).mpr hx, hgr, hgr.gen x hx, .inl ⟨h1, hx, hl⟩⟩
    · obtain ⟨_, h4, h5, x, h6, h7⟩ := hL.key a h1
      refine ⟨x, (hr.place.mpr h6).held h3, ⟨h4, h5, fun y hy => ?_⟩, h7, .inr ⟨rfl, h1, h2, h6⟩⟩
      have := h6.1.symm.trans hy.1
      cases this
      exact h7
  refine ⟨hw', (congrFun hr.ended me).trans hu.ended, fun r hrw => ?_, fun r => ?_, fun r hrw => ?_, fun a haw ws hs =>
    ?_,
    fun a haw b hbw hab h1 h2 => ?_, fun a haw h1 => ?_, fun _ => ⟨fun k hk => ?_, fun h0 k hk b x hx => ?_, hm,
      fun a haw h1 k x hx => ?_, by rw [hr.started]; exact hL.on, fun hne => by
        rw [hS4] at hne ⊢
        exact (hL.gifts hne).imp_right fun h' => h'.same hr.cells hr.creator (congrFun hr.held me)⟩⟩
  · show (v.ctl me).reg (ρ r) = S.num r
    rw [hrg, hS1]
    exact hu.num r hrw
  · rw [hS1]
    exact hu.word r
  · show ((v.ctl me).msg (ρ r)).map Msg.payload = S.msg r
    rw [hg, hS2]
    exact hu.msg r hrw
  · show Filled s' ((v.ctl me).cap (ρ a)).loc ws me
    rw [hc]
    obtain ⟨x, h1, _, _, ⟨h2, h3, _⟩ | ⟨rfl, _, h2, h3⟩⟩ := hcell a haw (by rw [hs]; exact nofun)
    · obtain ⟨y, h4, h5, h6⟩ := hu.arr a haw ws (h2.symm.trans hs)
      have := h3.1.symm.trans h4.1
      cases this
      exact ⟨x, h1, h5, fun i w hw => by rw [hr.word]; exact h6 i w hw⟩
    · rw [hs] at h2
      cases h2
      refine ⟨x, h1, (hu.world.small _ _ _ h3).1, fun i w hw => ?_⟩
      cases i with
      | zero =>
        cases hw
        rw [hr.word, Nat.add_zero]
      | succ i => cases hw
  · show ((v.ctl me).cap (ρ a)).loc ≠ ((v.ctl me).cap (ρ b)).loc
    rw [hc]
    intro he
    obtain ⟨x, g1, _, _, g2⟩ := hcell a haw h1
    obtain ⟨y, g3, _, _, g4⟩ := hcell b hbw h2
    rw [he] at g1 g2
    have := g1.1.symm.trans g3.1
    cases this
    rcases g2 with ⟨g2, _, g5⟩ | ⟨rfl, _, _, g5⟩ <;> rcases g4 with ⟨g4, _, g6⟩ | ⟨rfl, _, _, g6⟩
    · exact hu.apart a haw b hbw hab (g2 ▸ h1) (g4 ▸ h2) he
    · exact g5 g6.2.2
    · exact g6 g5.2.2
    · exact hab rfl
  · show Grip s' ((v.ctl me).cap (ρ a)) me
    rw [hc]
    obtain ⟨x, g1, g2, g3, _⟩ := hcell a haw h1
    refine ⟨by rw [hr.held]; exact g2.held, g2.write, fun y hy => ?_⟩
    have := g1.1.symm.trans hy.1
    cases this
    exact g3
  · obtain ⟨h1, h2, h3, x, h4, h5⟩ := hL.key k (hS3 ▸ hk)
    show k ∈ W ∧ (v.ctl me).cap (ρ k) ∈ s'.held me ∧ ((v.ctl me).cap (ρ k)).write = true ∧ ∃ x,
      LockPlace s' k ((v.ctl me).cap (ρ k)).loc x ∧ ((v.ctl me).cap (ρ k)).gen = x.gen
    rw [hc, hr.held]
    exact ⟨h1, h2, h3, x, hr.place.mpr h4, h5⟩
  · exact hL.none h0 k (hS3 ▸ hk) b x (hr.place.mp hx)
  · replace hx : LockPlace s' k ((v.ctl me).cap (ρ a)).loc x := hx
    rw [hc] at hx
    obtain ⟨y, g1, _, _, ⟨g2, g3, _⟩ | ⟨rfl, g2, _, g3⟩⟩ := hcell a haw h1
    · rw [hS3]
      exact hL.tied a haw (g2 ▸ h1) k x (hr.place.mp hx)
    · have := g1.1.symm.trans hx.1
      cases this
      have := g3.2.2.symm.trans (hr.place.mp hx).2.2
      cases this
      rw [hS3]
      exact ⟨rfl, g2⟩

/-- Time passes after a step. -/
theorem Carries.ticked (hn : Names ρ t W) {d : Nat} {rd : Bool} (h :
    Carries decl hw ρ W S ⟨s, v.ctl, v.uarch, v.timeline⟩ me mo)
    (hv : v.ref = Step.apply s (.tick me d rd)) : Carries decl hw ρ W S v me mo := by
  obtain ⟨h1, h2⟩ := tick_world (d := d) (rd := rd) h.world
  rw [← hv] at h1 h2
  exact h.near hn (D := fun _ => False) ⟨h1, by rw [hv]; rfl, h2, .of_tick hv, rfl, rfl, fun _ _ => rfl⟩ fun _ =>
    False.elim

end Gabbro.Core.Lang.M0a
