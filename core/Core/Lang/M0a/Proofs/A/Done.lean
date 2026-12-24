module

public import Core.Lang.M0a.Proofs.A.Blank
public import Core.Lang.M0a.Proofs.A.Mild
public import Core.Lang.M0a.Proofs.Run.Back
public import Core.Trusted.Proofs.Code.Faithful

/-
  Every step of the program is one of the stage.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {W : List Nat} {S : Regs} {u : CSys} {M : Nat}
  {me : Ctx} {mo : Crowd} {cs qs : List Nat} {r : Step} {l : Ctl} {d : Nat} {tl : List (Ctx × Nat)}

/-- No lock is held or waited for, and none has a place. -/
def Unlocked (s : State) : Prop :=
  (∀ l, s.locks l = none) ∧ (∀ c l, s.ticket c l = none) ∧ ∀ l b x, ¬ LockPlace s l b x

/-- The step neither takes a lock nor waits for one. -/
def _root_.Gabbro.Core.Ref.Step.Lockless : Step → Prop
  | .lockAcquire .. | .lockWait .. => False
  | _ => True

/-- Where no lock is held no place of a lock is made. -/
theorem Unlocked.step {outside : Ctx → Bool} {s : State} (h : Unlocked s) (hm : Mild outside cs qs s r)
    (hr : r.Lockless) : Unlocked (r.apply s) := by
  obtain ⟨h1, h2, h3⟩ := h
  have same : ∀ {t : State}, t.cells = s.cells → t.creator = s.creator → t.locks = s.locks → t.ticket = s.ticket →
      Unlocked t := fun g1 g2 g3 g4 =>
    ⟨by rw [g3]; exact h1, by rw [g4]; exact h2, fun l b x hx => h3 l b x ((place_same g1 g2).mp hx)⟩
  cases r with
  | alloc c a n lb kd pu k ly ex sh =>
    refine ⟨h1, h2, fun l b x hx => ?_⟩
    by_cases hb : b = a
    · subst hb
      cases (if_pos rfl).symm.trans hx.1
      obtain ⟨g1, g2, g3⟩ := lockOf_some hx.2.2
      have g3 : c = 0 := (if_pos ⟨rfl, rfl⟩).symm.trans g3
      obtain ⟨r, g4⟩ := hm.2.2.2.2.2.2.2.2.2.2 g3 fun h : pu = 0 => g2 (g1.symm.trans h)
      rw [h1] at g4
      cases g4
    · have hc : (Step.apply s (.alloc c a n lb kd pu k ly ex sh)).creator b x.gen = s.creator b x.gen :=
        if_neg fun h => hb h.1
      exact h3 l b x ⟨(if_neg hb).symm.trans hx.1, hx.2.1, (lockOf_eq hc).symm.trans hx.2.2⟩
  | free c via k sh =>
    refine ⟨h1, h2, fun l b x hx => ?_⟩
    by_cases hb : b = via.loc
    · subst hb
      obtain ⟨y, _, rfl⟩ := Option.map_eq_some_iff.mp ((if_pos rfl).symm.trans hx.1)
      cases hx.2.1
    · exact h3 l b x ⟨(if_neg hb).symm.trans hx.1, hx.2⟩
  | crash =>
    refine ⟨fun _ => rfl, fun _ _ => rfl, fun l b x hx => ?_⟩
    obtain ⟨y, _, rfl⟩ := Option.map_eq_some_iff.mp hx.1
    cases hx.2.1
  | lockRelease c l => obtain ⟨_, _, g⟩ := hm; rw [h1] at g; cases g
  | lockAcquire | lockWait => exact hr.elim
  | access | send | ask | grant | share | endCtx | clause | recv | allocFail | tick | touch | flushDev | writeBack |
    spec
  | noise | clockJump | spawn | spawnFail | join | mark | require => exact same rfl rfl rfl rfl
  | _ => exact hm.elim

/-- A handle with an array names a live cell the context owns. -/
theorem Carries.usable (h : Carries decl hw ρ W S u me mo) {a : Nat} (ha : a ∈ W) {ws : List Nat}
    (hs : S.arr a = some ws) :
    ∃ x, Mine u.ref ((u.ctl me).cap (ρ a)).loc x me ∧ x.size = ws.length ∧ Usable u.ref me ((u.ctl me).cap (ρ a)) ∧
      ((u.ctl me).cap (ρ a)).write = true ∧
      ∀ y, u.ref.cells ((u.ctl me).cap (ρ a)).loc = some y → owner u.ref ((u.ctl me).cap (ρ a)).loc y = .ctx me := by
  obtain ⟨x, h1, h2, _⟩ := h.arr a ha ws hs
  have hg := h.grip a ha (by rw [hs]; exact nofun)
  exact ⟨x, h1, h2, ⟨hg.held, x, h1.1, h1.2.1, hg.gen x h1⟩, hg.write, fun y hy => by
    rw [h1.1] at hy
    cases hy
    exact h1.2.2⟩

theorem usable_label {outside : Ctx → Bool} {s : State} {c : Ctx} {cap : Cap} (ht : Tidy outside s)
    (h : Usable s c cap) :
    cellLabel s cap = 0 := by
  obtain ⟨_, x, h1, h2, h3⟩ := h
  rw [cellLabel, h1]
  exact (if_pos ⟨h3.symm, live_ne h2⟩).trans (ht.cell _ _ h1).label

theorem slot_in {b i n : Nat} (h : i < n) : b ≤ b + i ∧ b + i < b + n := ⟨Nat.le_add_right _ _, Nat.add_lt_add_left h _⟩

/-- What a line of a thin form needs of the run around the context: what it starts did not start yet,
  what it requires is
    marked, a lock has one rank, and who is handed the place of a lock runs. -/
def Extra.Apt (outside : Ctx → Bool) (s : State) (me : Ctx) (S : Regs) : Extra → Prop
  | .spawn _ x d => s.started (S.num x) = false ∧ outside (S.num x) = false ∧ d = s.dom (S.num x)
  | .require p => p ∈ s.marked
  | .lock l n => ∀ r, s.lockRank l = some r → r = n
  | .share _ c => me = 0 ∧ s.started (S.num c) = true ∧ s.ended (S.num c) = false
  | _ => True

/-- What a line needs of the run around the context: the links and questions are declared, a question is new, and who
    stops holds no lock, waits for none, and has no handle of a cell another context has to end. -/
def Atom.Apt (outside : Ctx → Bool) (cs qs : List Nat) (s : State) (me : Ctx) (S : Regs) : Atom → Prop
  | .send _ _ c => c ∈ cs
  | .ask z => S.num z ∈ qs ∧ (me, S.num z) ∉ s.askedBy
  | .stop => (∀ l r, s.locks l ≠ some (me, r)) ∧ (∀ l, s.ticket me l = none) ∧
      (me = 0 → ∀ l b x, ¬ LockPlace s l b x) ∧
      ∀ cap ∈ s.held me, s.creator cap.loc cap.gen = me ∨ outside (s.creator cap.loc cap.gen) = true
  | .more x _ => x.Apt outside s me S
  | _ => True

/-- What the program does at the instruction of a line that breaks nothing. -/
theorem did_mild {a : Atom} (hc : Calm decl hw) (hr : ∀ r ∈ a.writes ++ a.reads, r ∈ W)
    (hu : Whole decl hw ρ W M S u me mo)
    (hb : ¬ a.Breaks S) (hi : InHand M me a S) (ht : Tidy decl.outside u.ref) (hl : Seen code (u.ctl me) (a.instr ρ))
    (hf : a.Fit decl mo me S) (hlk : mo = .many ∨ Unlocked u.ref) (hq : a.Apt decl.outside cs qs u.ref me S)
    (hme : decl.outside me = false) (hs : u.ref.started me = true)
    (h : Exec hw u.ref me ((u.ctl me).atJoin code) d tl (a.instr ρ) (some r) l) : Mild decl.outside cs qs u.ref r := by
  obtain ⟨hu, hv⟩ := hu
  obtain ⟨o1, o2, o3⟩ := hl
  have arr : ∀ {a i : Nat}, ¬ (∀ ws, S.arr a = some ws → ws.length ≤ S.num i) → ∃ ws, S.arr a = some ws ∧
    S.num i < ws.length :=
    fun h => by
      obtain ⟨ws, h⟩ := Classical.not_forall.mp h
      obtain ⟨h1, h⟩ := Classical.not_imp.mp h
      exact ⟨ws, h1, Nat.not_le.mp h⟩
  cases a with
  | more x on =>
    cases x with
    | spawn st x d =>
      obtain ⟨h1, h2, h3⟩ := hq
      have h4 := hu.num x (hr x (.tail _ (.head _)))
      cases h with
      | spawn => rw [← h4] at h1 h2 h3; exact ⟨h1, h2, h3⟩
      | spawnFail => trivial
    | join x =>
      cases h with
      | join _ h1 => exact h1
    | mark p => cases h; trivial
    | require p => cases h; exact hq
    | lock k n =>
      have hL := hu.locks hf.1
      obtain ⟨h1, h2⟩ := not_or.mp hb
      cases h with
      | lock _ _ h3 h4 => exact ⟨hme, fun l r hlr => Classical.not_not.mp h2 l r ((hL.mine l r).mp hlr), h3, hq, h4⟩
      | lockWait _ _ h3 => exact ⟨hme, h3⟩
    | unlock k =>
      have hL := hu.locks hf.1
      obtain ⟨n, h1⟩ := Option.ne_none_iff_exists'.mp (not_or.mp hb).1
      cases h
      exact ⟨hme, n, (hL.mine k n).mpr h1⟩
    | share k c =>
      have hL := hu.locks hf.1
      obtain ⟨_, h1, h2, x, h3, h4⟩ := hL.key k (Bool.not_eq_false _ ▸ hb)
      have hz := hu.num c (hr c (.tail _ (.head _)))
      obtain ⟨h5, h6, h7⟩ := hq
      cases h
      have hus : Usable u.ref me ((u.ctl me).cap (ρ k)) := ⟨h1, x, h3.1, h3.2.1, h4⟩
      refine ⟨hus, join_zero (join_zero (usable_label ht hus) (o2 _ (.head _))) o3, .inr ⟨h5, ?_, ?_, ?_, ?_⟩⟩
      · show decl.outside ((u.ctl me).reg (ρ c)) = false
        rw [hz]
        exact hf.2.1
      · show u.ref.started ((u.ctl me).reg (ρ c)) = true
        rw [hz]
        exact h6
      · show u.ref.ended ((u.ctl me).reg (ρ c)) = false
        rw [hz]
        exact h7
      · show u.ref.creator ((u.ctl me).cap (ρ k)).loc ((u.ctl me).cap (ρ k)).gen = 0
        rw [h4]
        exact (lockOf_some h3.2.2).2.2
    | grant k c =>
      have hL := hu.locks hf.1
      obtain ⟨_, h1, h2, x, h3, h4⟩ := hL.key k (Bool.not_eq_false _ ▸ (not_or.mp hb).1)
      have hz := hu.num c (hr c (.tail _ (.head _)))
      cases h
      have hus : Usable u.ref me ((u.ctl me).cap (ρ k)) := ⟨h1, x, h3.1, h3.2.1, h4⟩
      refine ⟨hus, rfl, join_zero (join_zero (usable_label ht hus) (o2 _ (.head _))) o3,
        .inr ⟨hme, hf.2.2, hz.trans hf.2.1, h2, ?_⟩⟩
      show u.ref.creator ((u.ctl me).cap (ρ k)).loc ((u.ctl me).cap (ρ k)).gen = 0
      rw [h4]
      exact (lockOf_some h3.2.2).2.2
    | pick => cases h
    | allocL k st w l kd pu =>
      have hL := hu.locks hf.1
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ : l = 0 ∧ kd = 0 ∧ pu = k ∧ k ≠ 0 ∧ S.num w = 1 ∧ S.mine k ≠ none ∧
          S.key k = false := by
        simp only [Atom.Breaks, Extra.Breaks, not_or, Decidable.not_not, Bool.not_eq_true] at hb
        exact hb
      subst h1 h2 h3
      cases h with
      | allocS _ _ _ _ _ _ _ _ base g1 g2 g3 g4 g5 g6 =>
        refine ⟨g3, g4, g1, g5, rfl, .inl rfl, rfl, fun _ _ => rfl, .inl ⟨hs, hu.ended⟩,
          join_zero (o1 _ (.head _)) o3, fun h0 _ => ?_⟩
        obtain ⟨n, h1⟩ := Option.ne_none_iff_exists'.mp h6
        exact ⟨n, h0 ▸ (hL.mine _ n).mpr h1⟩
      | allocSFail => trivial
      | allocSFresh =>
        have hz : hw.zeroesFresh = false := by assumption
        rw [hc.zeroes] at hz
        cases hz
    | _ => exact (hb trivial).elim
  | load x a i =>
    obtain ⟨ws, h1, h2⟩ := arr hb
    have ha := hr a (.tail _ (.head _))
    obtain ⟨y, h3, h4, h5, h6, h7⟩ := hu.usable ha h1
    have h8 : ((u.ctl me).atJoin code).addr (ρ a) (ρ i) = ((u.ctl me).cap (ρ a)).loc + S.num i := by
      rw [show ((u.ctl me).atJoin code).addr (ρ a) (ρ i) =
        wrapLoc (((u.ctl me).cap (ρ a)).loc + (u.ctl me).reg (ρ i)) from rfl,
        hu.num i (hr i (.tail _ (.tail _ (.head _)))), (hu.arr a ha ws h1).addr hu.world h2]
    cases h
    refine ⟨h5, ⟨y, h3.1, ?_⟩, fun _ => h6, rfl, rfl, rfl, rfl, ⟨rfl, fun i hi => ?_, fun _ _ => rfl, nofun⟩, ⟨rfl,
        fun _ => nofun, rfl⟩, .inl ⟨hme, h7⟩⟩
    · show _ ≤ ((u.ctl me).atJoin code).addr (ρ a) (ρ i) ∧ ((u.ctl me).atJoin code).addr (ρ a) (ρ i) < _
      rw [h8]
      exact slot_in (h4.symm ▸ h2)
    · obtain ⟨w, h9, h10, h11, h12⟩ := readsFrom_spec hi
      exact ⟨w, h9, h10, h11, h12.1, fun _ => h12.2, fun _ => h12.2.symm, readsFrom_max hi⟩
  | store a i w =>
    obtain ⟨ws, h1, h2⟩ := arr hb
    have ha := hr a (.head _)
    obtain ⟨y, h3, h4, h5, h6, h7⟩ := hu.usable ha h1
    have h8 : ((u.ctl me).atJoin code).addr (ρ a) (ρ i) = ((u.ctl me).cap (ρ a)).loc + S.num i := by
      rw [show ((u.ctl me).atJoin code).addr (ρ a) (ρ i) =
        wrapLoc (((u.ctl me).cap (ρ a)).loc + (u.ctl me).reg (ρ i)) from rfl,
        hu.num i (hr i (.tail _ (.head _))), (hu.arr a ha ws h1).addr hu.world h2]
    cases h
    refine ⟨h5, ⟨y, h3.1, ?_⟩, fun _ => h6, rfl, rfl, ?_, rfl, ⟨rfl, nofun, nofun, fun _ => Bytes.set_whole _ _⟩,
      ⟨rfl, fun _ => nofun, rfl⟩, .inl ⟨hme, h7⟩⟩
    · show _ ≤ ((u.ctl me).atJoin code).addr (ρ a) (ρ i) ∧ ((u.ctl me).atJoin code).addr (ρ a) (ρ i) < _
      rw [h8]
      exact slot_in (h4.symm ▸ h2)
    · exact join_zero (join_zero (o1 _ (.tail _ (.head _))) (o1 _ (.head _))) (join_zero (o2 _ (.head _)) o3)
  | allocS a s w =>
    cases h with
    | allocS _ _ _ _ _ _ _ _ base g1 g2 g3 g4 g5 g6 =>
      exact ⟨g3, g4, g1, g5, rfl, .inl rfl, rfl, fun _ _ => rfl, .inl ⟨hs, hu.ended⟩, join_zero (o1 _ (.head _)) o3,
        fun _ h => absurd rfl h⟩
    | allocSFail => trivial
    | allocSFresh =>
      have hz : hw.zeroesFresh = false := by assumption
      rw [hc.zeroes] at hz
      cases hz
  | free a =>
    obtain ⟨ws, h1⟩ := Option.ne_none_iff_exists'.mp hb
    obtain ⟨y, h3, h4, h5, h6, h7⟩ := hu.usable (hr a (.head _)) h1
    have h8 : u.ref.creator ((u.ctl me).cap (ρ a)).loc ((u.ctl me).cap (ρ a)).gen = me := by
      rw [(hu.grip a (hr a (.head _)) hb).gen y h3]
      rcases owner_ctx h3.2.2 with ⟨_, h⟩ | ⟨l, r, g1, g2⟩
      · exact h
      · rw [(lockOf_some g1).2.2]
        rcases hlk with rfl | hlk
        · exact (hf rfl ((hu.locks rfl).tied a (hr a (.head _)) hb l y ⟨h3.1, h3.2.1, g1⟩).2).symm
        · rw [hlk.1] at g2
          cases g2
    cases h
    exact ⟨hme, h5, h6, h8, join_zero (join_zero (usable_label ht h5) (o2 _ (.head _))) o3, h7⟩
  | send z x c =>
    cases h
    exact ⟨hme, join_zero (join_zero (join_zero rfl (o1 _ (.head _))) (o1 _ (.tail _ (.head _)))) o3, rfl, rfl,
      hq⟩
  | ask z =>
    obtain ⟨h1, h2⟩ := hq
    cases h
    rw [← hu.num z (hr z (.head _))] at h1 h2
    exact ⟨hme, h1, h2⟩
  | assert x =>
    cases h
    refine decide_eq_true fun h => hb ?_
    show S.num x = 0
    rw [← hu.num x (hr x (.head _))]
    exact h
  | stop =>
    cases h
    obtain ⟨h4, h5, h6, h7⟩ := hq
    refine ⟨hme, fun b x h1 h2 h3 => ?_, o3, h4, h5, h7⟩
    cases hl : lockOf u.ref b x with
    | none =>
      refine hv.bare hi.1 b x ⟨h1, h2, ?_⟩
      rw [owner, hl, h3]
    | some l => exact h6 (h3.symm.trans (lockOf_some hl).2.2) l b x ⟨h1, h2, hl⟩
  | take | present | payload => cases h

/-- An instruction of a text of one context takes no lock. -/
theorem exec_lockless {i : Instr} {s : State} {k : Ctl} (hi : CrewForm i) (h : Exec hw s me k d tl i (some r) l) :
    r.Lockless := by
  cases h <;> first | trivial | exact hi.elim

/-- What the program computes takes no step in memory. -/
theorem silent_none {i : Instr} {s : State} {k : Ctl} {o : Option Step} (hq : Silent i)
    (h : Exec hw s me k d tl i o l) : o = none := by
  cases h <;> first | rfl | exact hq.elim

end Gabbro.Core.Lang.M0a
