module

public import Core.Trusted.Proofs.Axiomatic.Thread
public import Core.Lang.M0a.Proofs.Port.Runs
public import Core.Lang.M0a.Proofs.Port.World

/-
  An instruction of the stage in an execution of B and in the same one at another time: it reads the same words, cells
  and answers, and makes the same event at the other duration.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.Port

open Gabbro.Core.Ref Gabbro.Core.Axiomatic

/-- The event at the duration `d`, a read naming its source at its new place. -/
def timed (f : Nat → Nat) (d : Nat) : Ev → Ev
  | .alloc c b s g o l k p _ ly shp => .alloc c b s g o l k p d ly shp
  | .allocFail c s l k p _ ly ex o shp => .allocFail c s l k p d ly ex o shp
  | .free c h _ shp => .free c h d shp
  | .access h e a _ => .access h { e with rf := e.rf.map f } a d
  | .tick c _ rd => .tick c d rd
  | e => e

theorem told_timed (f : Nat → Nat) (d : Nat) {e : Ev} (hs : Simple e) (hg : gone e = false) :
    Told f e (timed f d e) := by
  cases e with
  | access h e a d₀ => obtain ⟨rfl, -⟩ := hs; exact .access h e d₀ d
  | send c m ch r a => cases (hs : a = none); exact .send c m ch r
  | grant c d₀ h a shp => cases (hs : a = none); exact .grant c d₀ h shp
  | noise => cases hg
  | clockJump => cases hg
  | alloc => exact .alloc ..
  | allocFail => exact .allocFail ..
  | free => exact .free ..
  | recv => exact .recv ..
  | ask => exact .ask ..
  | clause => exact .clause ..
  | endCtx => exact .endCtx ..
  | crash => exact .crash
  | tick => exact .tick ..
  | touch => exact .touch ..
  | spec => exact .spec ..
  | writeBack => exact .writeBack ..
  | share => exact .share ..
  | flushDev => exact .flushDev ..
  | spawn => exact .spawn ..
  | spawnFail => exact .spawnFail ..
  | join => exact .join ..
  | lockWait => exact .lockWait ..
  | lockAcquire => exact .lockAcquire ..
  | lockRelease => exact .lockRelease ..
  | mark => exact .mark ..
  | require => exact .require ..
  | _ => exact False.elim hs

/-- The control in the second execution: answers stand at their new places, and `o` is owed. -/
def moved (f : Nat → Nat) (o : Option Pending) (t : TCtl) : TCtl :=
  { t with msg := fun r => (t.msg r).map fun p => (f p.1, p.2), owed := o }

theorem moved_fresh {f : Nat → Nat} {t : TCtl} (hm : ∀ r, t.msg r = none) (ho : t.owed = none) :
    moved f none t = t := by
  obtain ⟨pc, reg, cap, msg, lab, capLab, msgLab, ctl, rel, owed⟩ := t
  cases (funext hm : msg = fun _ => none)
  cases (ho : owed = none)
  rfl

section
variable {x y : Execution} {f g : Nat → Nat} (P : Ported x y f g)
include P

omit P in
/-- A context of the stage stays in the domain it starts in. -/
theorem domainAt_simple {z : Execution} (hs : ∀ k e, z.event k = some e → Simple e) {c : Ctx} {i d : Nat} :
    z.DomainAt c i d ↔ z.StartDomainAt c i d := by
  constructor
  · rintro (⟨_, _, _, h, _⟩ | ⟨-, h⟩)
    · exact (hs _ _ h).elim
    · exact h
  · exact fun h => .inr ⟨fun _ _ _ _ h1 => (hs _ _ h1).elim, h⟩

theorem Ported.startDomain {c : Ctx} {j d : Nat} (h : x.StartDomainAt c (g j) d) : y.StartDomainAt c j d := by
  rcases h with ⟨s, c0, h1, h2, h3⟩ | ⟨h1, h2⟩
  · obtain ⟨k1, k2⟩ := P.same_to h1 rfl
    exact .inl ⟨f s, c0, k1, P.hb_iff.mpr (by rwa [k2]), fun t c1 d' k3 k4 k5 =>
      h3 (g t) c1 d' (P.same_of k3 rfl) (by have := P.hb_of k4; rwa [k2] at this) (P.hb_of k5)⟩
  · exact .inr ⟨fun s c0 d' k1 k2 => h1 (g s) c0 d' (P.same_of k1 rfl) (P.hb_of k2), by rw [P.dom]; exact h2⟩

theorem Ported.domainAt {c : Ctx} {j d : Nat} (h : x.DomainAt c (g j) d) : y.DomainAt c j d :=
  (domainAt_simple P.simple').mpr (P.startDomain ((domainAt_simple P.simple).mp h))

theorem Ported.cellLabel {i lb : Nat} {h : Handle} (H : x.CellLabel (g i) h lb) : y.CellLabel i h lb := by
  rcases H with ⟨a, s, o, k, p, st, h1, h2, h3, h4⟩ | ⟨h1, h2⟩
  · obtain ⟨h5, h6⟩ := P.created_to h2
    exact .inl ⟨f a, s, o, k, p, st, (P.lt_left h6).mpr h1, h5, by rw [P.cells]; exact h3, h4⟩
  · refine .inr ⟨fun a s o l k p st ⟨h3, h4, h5, h6⟩ => h1 (g a) s o l k p st ⟨(P.mono _ _).mpr h3, P.created_of h4, ?_,
      h6⟩, h2⟩
    rw [P.cells] at h5
    exact h5

omit P in
theorem wordLabel_simple {z : Execution} (hs : ∀ k e, z.event k = some e → Simple e) (i l lb : Nat) :
    z.wordLabel i l lb = lb :=
  if_neg fun ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, _⟩, _⟩ => (hs _ _ h).elim

omit P in
theorem atJoin_moved (f : Nat → Nat) (o : Option Pending) (j : Nat → Option Nat) (t : TCtl) :
    (moved f o t).atJoin j = moved f o (t.atJoin j) := rfl

/-- What an instruction of the stage shows the hardware. -/
theorem Ported.view {ins : Instr} (hi : TeamForm ins) (o : Option Pending) (t : TCtl) (i : Nat) :
    (moved f o t).view y i ins = t.view x (g i) ins := by
  have h1 : (moved f o t).cellBases y i ins = t.cellBases x (g i) ins := by
    cases ins with
    | free k => simp only [TCtl.cellBases, P.cells, moved]
    | grant k d a => simp only [TCtl.cellBases, P.cells, moved]
    | share k d => simp only [TCtl.cellBases, P.cells, moved]
    | _ => first | rfl | exact hi.elim
  have h2 : (moved f o t).touchAddr ins = t.touchAddr ins := by cases ins <;> rfl
  rw [TCtl.view, TCtl.view, h1, h2]
  rfl

theorem Ported.touchOf {ins : Instr} (hi : TeamForm ins) (o : Option Pending) (t t' : TCtl) (i : Nat) :
    (moved f o t).touchOf y i (moved f none t') ins = t.touchOf x (g i) t' ins := by
  have h1 : (moved f o t).cellBases y i ins = t.cellBases x (g i) ins := congrArg View.bases (P.view hi o t i)
  have h2 : (moved f o t).touchAddr ins = t.touchAddr ins := by cases ins <;> rfl
  have h3 : (moved f none t').takenPayload ins = t'.takenPayload ins := by
    cases ins with
    | take m q =>
      show (((t'.msg m).map _).map _).getD 0 = _
      rw [Option.map_map]
      rfl
    | _ => rfl
  rw [TCtl.touchOf, TCtl.touchOf, h1, h2, h3]
  rfl

/-- An instruction without an event. -/
theorem Ported.silent {h h' : Nat → Nat → Nat} {c : Ctx} {n : Nat} {t t' : TCtl} {ins : Instr} (hi : TeamForm ins)
    (H : Silent x h c (g n) t ins t') : Silent y h' c n (moved f none t) ins (moved f none t') := by
  have calm : AtTick x c (g n) → AtTick y c n := fun H m h => H m (P.recv_of h)
  cases H with
  | const r v => exact .const r v
  | arith o r a b => exact .arith o r a b
  | jump k => exact .jump k
  | branchTaken r k h => exact .branchTaken r k h
  | branchNext r k h => exact .branchNext r k h
  | take m q j msg h1 h2 h3 h4 h5 h6 h7 =>
    have hj := P.back h1 rfl
    have key := Silent.take (hashf := h') (t := moved f none t) m q (f j) msg (P.recv_to h1) h2
      (P.hb_iff.mpr (by rw [hj]; exact h3)) (fun h => h4 (by have := P.crashBetween.mp h; rwa [hj] at this))
      (fun j' msg' k1 k2 k3 k4 => (h5 _ _ (P.recv_of k1) k2 (P.hb_of k3) fun h => k4 (P.crashBetween.mpr h)).imp
        (fun h => by rw [← h, P.fg]) fun h => P.hb_iff.mpr (by rw [hj]; exact h))
        (fun h => h6 (P.openAsk.mp h)) (calm h7)
    refine cast (congrArg (Silent y h' c n (moved f none t) (.take m q)) ?_) key
    refine congrArg (fun ms : Reg → Option (Nat × Message) => ({ moved f none t with
      msg := ms, msgLab := fun r => if r = m then joinLabel (t.lab q) t.ctlLab else t.msgLab r,
      pc := t.pc + 1 } : TCtl)) (funext fun r => ?_)
    by_cases hr : r = m
    · rw [if_pos hr]
      exact (congrArg (Option.map fun p : Nat × Message => (f p.1, p.2))
        (if_pos hr : (if r = m then some (j, msg) else t.msg r) = _)).symm
    · rw [if_neg hr]; exact (congrArg (Option.map _) (if_neg hr)).symm
  | takeNone m q h1 h2 =>
    have key := Silent.takeNone (hashf := h') (t := moved f none t) m q
      (h1.imp P.openAsk.mpr fun h1 j msg k1 k2 k3 => P.crashBetween.mpr (h1 _ _ (P.recv_of k1) k2 (P.hb_of k3)))
      (calm h2)
    refine cast (congrArg (Silent y h' c n (moved f none t) (.take m q)) ?_) key
    refine congrArg (fun ms : Reg → Option (Nat × Message) => ({ moved f none t with
      msg := ms, msgLab := fun r => if r = m then joinLabel (t.lab q) t.ctlLab else t.msgLab r,
      pc := t.pc + 1 } : TCtl)) (funext fun r => ?_)
    by_cases hr : r = m
    · rw [if_pos hr]
      exact (congrArg (Option.map fun p : Nat × Message => (f p.1, p.2))
        (if_pos hr : (if r = m then none else t.msg r) = _)).symm
    · rw [if_neg hr]; exact (congrArg (Option.map _) (if_neg hr)).symm
  | hash => exact hi.elim
  | msgPresent r m =>
    have h1 : (((t.msg m).map fun p => (f p.1, p.2)).isSome) = (t.msg m).isSome := Option.isSome_map
    have key := Silent.msgPresent (x := y) (hashf := h') (c := c) (n := n) (t := moved f none t) r m
    refine cast (congrArg (Silent y h' c n (moved f none t) (.msgPresent r m)) ?_) key
    exact congrArg (fun b : Bool =>
      ((moved f none t).put r (if b then 1 else 0) (joinLabel (t.msgLab m) t.ctlLab)).next) h1
  | msgPayload r m =>
    have h1 : ∀ {α : Type} (a : α) (k : Message → α), (((t.msg m).map fun p => (f p.1, p.2)).elim a fun p => k p.2) =
        (t.msg m).elim a fun p => k p.2 := fun a k => by cases t.msg m <;> rfl
    have key := Silent.msgPayload (x := y) (hashf := h') (c := c) (n := n) (t := moved f none t) r m
    refine cast (congrArg (Silent y h' c n (moved f none t) (.msgPayload r m)) ?_) key
    exact congrArg₂ (fun v l => ((moved f none t).put r v (joinLabel (joinLabel l (t.msgLab m)) t.ctlLab)).next)
      (h1 0 Message.payload) (h1 0 Message.label)
  | pick k r h1 =>
    rw [← P.heldList, ← P.shape]
    exact .pick k r (calm h1)
  | flushTiming => exact hi.elim

/-- An instruction with an event. -/
theorem Ported.emits {hw hw' : Hw} (W : SameWorld hw hw') {dur dur' : Instr → Nat} {c : Ctx} {i : Nat} {t t' : TCtl}
    {ins : Instr} {e : Ev} (hi : TeamForm ins) (H : Emits x hw dur c (g i) t ins e t') :
    Emits y hw' dur' c i (moved f none t) ins (timed f (dur' ins) e) (moved f none t') := by
  have hd : ∀ b n, y.durRegion = some (b, n) → False := fun b n h => nomatch h.symm.trans P.dury
  cases H with
  | free k lb h => exact .free k lb (P.cellLabel h)
  | load r k off order ty width rf v lb h1 h2 h3 =>
    have h4 : ∀ w, rf.map f = some w → w < i := fun w hw => by
      obtain ⟨u, rfl, rfl⟩ := Option.map_eq_some_iff.mp hw
      exact (P.lt_left (P.updateValue h1).2).mpr (h2 u rfl)
    have key := Emits.load (hw := hw') (dur := dur') (c := c) (t := moved f none t) r k off order ty width _ v lb
      (P.readValue h1) h4 (P.cellLabel h3)
    rw [wordLabel_simple P.simple'] at key
    rw [wordLabel_simple P.simple]
    exact key
  | store k off v order ty width auth ai b old h h1 =>
    obtain ⟨-, -, rfl, rfl⟩ := hi
    cases (h : ai = none)
    obtain rfl : b = none := (if_pos rfl).mp h1
    exact .store k off v order ty 1 none none none old rfl ((if_pos rfl).mpr rfl)
  | send q p label channel released auth ai h =>
    obtain ⟨-, -, rfl⟩ := hi
    cases (h : ai = none)
    exact .send q p label channel released none none rfl
  | ask q => exact .ask q
  | assert r => exact .assert r
  | allocS k st size label kind purpose layout exec base gen owner h1 h2 h3 h4 h5 h6 h7 =>
    rw [W.page] at h3
    rw [Execution.roomAt_none W.here.pool, ← P.shape, ← Execution.roomAt_none W.there.pool]
    exact .allocS k st size label kind purpose layout exec base gen owner (P.domainAt h1) h2 h3 h4
      (fun b n h => (hd b n h).elim) (Hw.inPool_none W.there.pool) (by rw [P.cells]; exact h7)
  | allocSFail k st size label kind purpose layout exec owner h1 h2 =>
    rw [Execution.roomAt_none W.here.pool, ← P.shape, ← Execution.roomAt_none W.there.pool]
    exact .allocSFail k st size label kind purpose layout exec owner (P.domainAt h1)
      (Hw.refuses_none W.there.pool)
  | allocSFresh _ _ _ _ _ _ _ _ _ _ _ _ h => exact nomatch h.symm.trans W.here.zeroes
  | spawn st r d => rw [← P.shape]; exact .spawn st r d
  | spawnFail st r d => rw [← P.shape]; exact .spawnFail st r d
  | join r => exact .join r
  | lock l rank => exact .lock l rank
  | lockWait l rank => exact .lockWait l rank
  | unlock l => exact .unlock l
  | mark p => exact .mark p
  | require p => exact .require p
  | share k d => rw [← P.createdLabel]; exact .share k d
  | grant k d a ai h =>
    obtain rfl : a = none := hi
    cases (h : ai = none)
    rw [← P.createdLabel]
    exact .grant k d none none rfl
  | _ => exact hi.elim

theorem Ported.restarts {code : Code} {c : Ctx} {i : Nat} {t : TCtl} (h : RestartTCtlOk code c t) :
    y.RestartsAt code c i t := ⟨h, fun _ h => nomatch h.symm.trans (P.free i)⟩

end

theorem moved_restart {code : Code} {f : Nat → Nat} {c : Ctx} {t : TCtl} (h : RestartTCtlOk code c t) :
    moved f none t = t := by
  rcases h with ⟨-, h1, -, h2⟩ | rfl
  · exact moved_fresh (fun r => (h1 r).2.2.2.2.1) h2
  · exact moved_fresh (fun _ => rfl) rfl

end Gabbro.Core.Lang.M0a.Port
