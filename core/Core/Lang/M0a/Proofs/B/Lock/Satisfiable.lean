module

public import Core.Lang.M0a.Proofs.B.Lock.Under
public import Core.Lang.M0a.Proofs.A.Legs

/-
  What a word under a lock on machine B asks for holds together: context 0 takes lock 1, makes its place and reads it.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Axiomatic Gabbro.Core.AB

/-- Context 0 takes lock 1, makes the place of the lock and reads it. -/
def takesAndReads : Ref.Run :=
  [.lockWait 0 1, .lockAcquire 0 1 0, .alloc 0 0 1 0 .data 1 0 (fun _ => some (0, 1)) false 0,
    .access 0 ⟨0, 0, true⟩ ⟨0, .read, 0, .na, 0, none, 1, 0, 0, {}, none, none⟩ none 0]

theorem takesAndReads_mildly : Mildly trivialDecl.outside [] [] (State.empty (fun _ => 0) none) takesAndReads := by
  refine ⟨⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ _ _ h =>
      (by cases h), fun _ _ h => (by cases h), rfl, fun _ _ => rfl, ⟨_, rfl⟩, fun _ h => (by cases h), fun _ _ h =>
      (by cases h)⟩, (allSteps_cons ..).mpr ⟨⟨rfl, rfl⟩,
        (allSteps_cons ..).mpr ⟨⟨rfl, fun _ _ h => ?_, rfl, fun _ h => ?_,
      rfl⟩, (allSteps_cons ..).mpr ⟨⟨fun _ y h => ?_, fun y h => ?_, Nat.one_pos, Nat.one_le_two_pow, rfl, .inl rfl,
      rfl, fun _ _ => rfl, .inl ⟨rfl, rfl⟩, rfl, fun _ _ => ⟨0, rfl⟩⟩, (allSteps_cons ..).mpr ⟨⟨⟨?_, _, rfl, rfl, rfl⟩,
      ⟨_, rfl, Nat.le_refl 0, Nat.one_pos⟩, nofun, rfl, rfl, rfl, rfl,
        ⟨rfl, nofun, fun _ _ => (if_pos rfl).symm, nofun⟩,
      ⟨rfl, fun _ => nofun, rfl⟩, .inl ⟨rfl, fun y h => ?_⟩⟩, fun k _ h => by cases k <;> cases h⟩⟩⟩⟩⟩
  · cases h
  · cases h
  · cases h
  · cases h
  · exact List.mem_cons_self
  · cases h
    rfl

theorem trivialDecl_meek : Meek trivialDecl [] [] 1 :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ h => (by cases h), fun _ => rfl, fun _ h =>
    h.elim nofun nofun, fun _ _ h => (by cases h), fun _ => rfl⟩

/-- Where only the word 0 is a cell, one word is in use. -/
theorem live_one {s : State} {d : Domain} (h : ∀ b c, s.cells b = some c → b = 0 ∧ c.size = 1) : LiveWithin s d 1 := by
  intro bs hn hb
  match bs, hn, hb with
  | [], _, _ => exact Nat.zero_le 1
  | [b], _, hb =>
    obtain ⟨_, c, hc, _⟩ := hb b (.head _)
    show (s.cells b).elim 0 _ + 0 ≤ 1
    rw [hc]
    exact Nat.le_of_eq (h b c hc).2
  | b :: b' :: _, hn, hb =>
    obtain ⟨_, c, hc, _⟩ := hb b (.head _)
    obtain ⟨_, c', hc', _⟩ := hb b' (.tail _ (.head _))
    exact absurd ((h b c hc).1.trans (h b' c' hc').1.symm) (fun he => (List.nodup_cons.mp hn).1 (he ▸ .head _))

/-- An execution in which a read finds its word under a lock, with all that `LockedWord.shows` asks for. -/
theorem LockedWord_erfuellbar : ∃ (x : Execution) (h : Handle) (e : Ref.Event) (a : Option Nat) (d : Nat),
    x.WellFormed ∧ Runtime x ∧ LockedWord x 1 0 2 3 ∧ x.event 3 = some (.access h e a d) ∧ e.loc = 0 ∧ e.kind = .read ∧
      e.part = {} ∧ ¬ x.CrashBetween 2 3 := by
  have hm := takesAndReads_mildly
  have hg : RunGuarantees trivialDecl (State.empty (fun _ => 0) none) takesAndReads
      { hwZero with dmaCoherent := true } := by
    have made : ∀ (y : Ref.Cell), y.size = 1 → ∀ (b : Loc) (c : Ref.Cell), (if b = 0 then some y else none) = some c →
        b = 0 ∧ c.size = 1 := fun y hy b c h => by
      split at h
      · cases h
        exact ⟨‹_›, hy⟩
      · cases h
    refine hm.guarantees trivialDecl_meek ((allSteps_cons ..).mpr ⟨live_one fun _ _ h => (by cases h),
      (allSteps_cons ..).mpr ⟨live_one fun _ _ h => (by cases h), (allSteps_cons ..).mpr ⟨live_one (made _ rfl),
      (allSteps_cons ..).mpr ⟨live_one (made _ rfl), fun k _ h => by cases k <;> cases h⟩⟩⟩⟩)
      (hm.raceFree (fun _ _ h => by cases h) fun _ => rfl) fun i c p h => ?_
    match i, h with
    | 0, h => cases h
    | 1, h => cases h
    | 2, h => cases h
    | 3, h => cases h
    | _ + 4, h => cases h
  have hor : AllSteps (State.empty (fun _ => 0) none) takesAndReads (Origin trivialDecl
      { hwZero with dmaCoherent := true }) := by
    refine (allSteps_cons ..).mpr ⟨.inl ⟨0, rfl, rfl, rfl, rfl, rfl, nofun⟩, (allSteps_cons ..).mpr ⟨.inl ⟨0, rfl, rfl,
      rfl, rfl, rfl, nofun⟩, (allSteps_cons ..).mpr ⟨.inl ⟨0, rfl, rfl, rfl, rfl, trivial, nofun⟩,
        (allSteps_cons ..).mpr
      ⟨.inl ⟨0, rfl, rfl, rfl, rfl, fun _ => (if_pos rfl).symm, nofun⟩, fun k _ h => by cases k <;> cases h⟩⟩⟩⟩
  have hr := reading_runtime (dR := none) (ua := fun _ => 0) (dom := fun _ => 0) hor hg rfl
  have hw := reading_wf (dR := none) (ua := fun _ => 0) (fun _ => 0) hor rfl hg.confinement hg.outsideCleared
    (hg.faithful rfl)
  generalize hx : Execution.ofList (readRun (State.empty (fun _ => 0) none) [] takesAndReads) (fun _ => 0)
    none = x at hr hw
  have h0 : x.event 0 = some (.lockWait 0 1) := by rw [← hx]; rfl
  have h1 : x.event 1 = some (.lockAcquire 0 1 0) := by rw [← hx]; rfl
  obtain ⟨g, o, lb, k, d0, ly, shp, h2⟩ : ∃ g o lb k d ly shp,
      x.event 2 = some (.alloc 0 0 1 g o lb k 1 d ly shp) := by rw [← hx]; exact ⟨_, _, _, _, _, _, _, rfl⟩
  obtain ⟨h, e, a, d, h3, e1, e2, e3, e4, e5, e6, e7⟩ : ∃ h e a d, x.event 3 = some (.access h e a d) ∧ e.loc = 0 ∧
      e.kind = .read ∧ e.part = {} ∧ e.order = .na ∧ a = none ∧ e.base = none ∧ e.ctx = 0 := by
    rw [← hx]; exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hsz : ∀ i, 4 ≤ i → x.event i = none := fun i hi => by
    rw [← hx]
    exact List.getElem?_eq_none hi
  have hd : x.durRegion = none := by rw [← hx]; rfl
  have hP : ∀ i e, x.event i = some e → e.Shared := fun i e' he => by
    match i, he with
    | 0, he => cases h0.symm.trans he; trivial
    | 1, he => cases h1.symm.trans he; trivial
    | 2, he => cases h2.symm.trans he; trivial
    | 3, he => cases h3.symm.trans he; exact ⟨.inl e4, by rw [e2]; exact nofun, e5, e3, e6⟩
    | i + 4, he => cases (hsz _ (Nat.le_add_left 4 i)).symm.trans he
  have hc : ∀ a b, ¬ x.CrashBetween a b := fun a b ⟨k, hk, _⟩ => by
    refine hk.elim (fun hk => ?_) fun hk => (hP _ _ hk).elim
    match k, hk with
    | 0, hk => cases h0.symm.trans hk
    | 1, hk => cases h1.symm.trans hk
    | 2, hk => cases h2.symm.trans hk
    | 3, hk => cases h3.symm.trans hk
    | k + 4, hk => cases (hsz _ (Nat.le_add_left 4 k)).symm.trans hk
  have hpo : ∀ i j e e', i < j → x.event i = some e → x.event j = some e' → e.ctx = 0 → e'.ctx = 0 → e.ofHw = false →
      e'.ofHw = false → Hb x i j := fun i j e e' hij hi hj c1 c2 c3 c4 =>
    .po ((hw.poTotal i j e e' (Nat.ne_of_lt hij) hi hj (c1.trans c2.symm) c3 c4).resolve_right fun h =>
      Nat.lt_asymm hij (hw.hbForward _ _ (.po h)))
  have hu : ∀ i e', 1 < i → x.event i = some e' → e'.ctx = 0 → e'.ofHw = false → UnderLock x 1 i :=
    fun i e' hi he c1 c2 =>
    ⟨0, e', 1, 0, he, c1, c2, h1, hpo 1 i _ _ hi h1 he rfl c1 rfl c2, hc _ _, fun t ht => by
      match t, ht with
      | 0, ht => cases h0.symm.trans ht
      | 1, ht => cases h1.symm.trans ht
      | 2, ht => cases h2.symm.trans ht
      | 3, ht => cases h3.symm.trans ht
      | t + 4, ht => cases (hsz _ (Nat.le_add_left 4 t)).symm.trans ht⟩
  have hz : x.Zeroes 2 0 := .inl ⟨_, _, _, _, _, _, _, _, _, _, _, h2, Nat.le_refl 0, Nat.one_pos,
    fun ⟨_, _, _, _, _, _, _, _, _, _, _, h, _⟩ => by rw [hd] at h; cases h⟩
  have hup : ∀ u, x.Updates u 0 → u = 2 := fun u hu => by
    rcases updates_plain hP hu with ⟨_, _, _, _, k1, k2, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, k1, _⟩
    · match u, k1 with
      | 0, k1 => cases h0.symm.trans k1
      | 1, k1 => cases h1.symm.trans k1
      | 2, _ => rfl
      | 3, k1 => cases h3.symm.trans k1; rw [e2] at k2; cases k2
      | u + 4, k1 => cases (hsz _ (Nat.le_add_left 4 u)).symm.trans k1
    · match u, k1 with
      | 0, k1 => cases h0.symm.trans k1
      | 1, k1 => cases h1.symm.trans k1
      | 2, _ => rfl
      | 3, k1 => cases h3.symm.trans k1
      | u + 4, k1 => cases (hsz _ (Nat.le_add_left 4 u)).symm.trans k1
  have u2 := hu 2 _ (Nat.lt_succ_self 1) h2 rfl rfl
  refine ⟨x, h, e, a, d, hw, hr, ⟨⟨.inr (.inl hz), u2⟩, hpo 2 3 _ _ (Nat.lt_succ_self 2) h2 h3 rfl e7 rfl rfl,
    hu 3 _ (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) h3 e7 rfl, fun u h => ?_, fun u h => ?_, fun u h => (hP _ _ h).elim,
    fun u _ _ _ _ _ _ _ _ _ _ _ _ h => (hP _ _ h).elim⟩, h3, e1, e2, e3, hc _ _⟩
  · rw [hup u h]
    exact .inr (.inr u2)
  · rw [hup u h]
    exact .inr hz

end Gabbro.Core.Lang.M0a
