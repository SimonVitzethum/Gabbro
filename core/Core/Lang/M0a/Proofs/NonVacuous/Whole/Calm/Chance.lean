module

public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Script
public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Calm.Secret

/-
  A run as an adversary that plays it. Two runs whose steps look the same to an observer are two adversaries it cannot
  tell apart, so what it is likely to see must be the same: the runs in which the secret answer is `1` and `0` look the
  same step by step, and one of them sends a `1`.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

section replay

variable {img : S.SImage} {os : S.Os} {hw : S.SHw} {tr tr' : S.STrace} {s s' s₀ : S.SState}

/-- The state before step `n` of a run that ends in `s`. -/
def stateAt (tr : S.STrace) (s : S.SState) (n : Nat) : S.SState := (tr[n]?.map Prod.fst).getD s

/-- The run step by step, and pauses behind it. -/
def replay (tr : S.STrace) (s : S.SState) (n : Nat) : S.SChoice := (tr[n]?.map Prod.snd, stateAt tr s (n + 1))

theorem state_first (h : S.SRun img os hw s₀ tr s) : stateAt tr s 0 = s₀ := by
  cases h <;> rfl

theorem state_step (h : S.SRun img os hw s₀ tr s) : ∀ (n : Nat) (e : S.SEv), tr[n]?.map Prod.snd = some e →
    S.SStep img.code os hw (stateAt tr s n) e (stateAt tr s (n + 1)) := by
  induction h with
  | nil => exact fun _ _ h => nomatch h
  | cons h h' ih =>
    intro n e hn
    match n with
    | 0 =>
      cases hn
      rw [show stateAt (_ :: _) _ (0 + 1) = stateAt _ _ 0 from rfl, state_first h']
      exact h
    | n + 1 => exact ih n e hn

theorem replay_last (h : S.SRun img os hw (S.SState.start os) tr s) (n : Nat) :
    S.lastS os (played₁ (replay tr s) n) = stateAt tr s n := by
  cases n with
  | zero => exact (state_first h).symm
  | succ n => exact last_played n

theorem replay_scripted (h : S.SRun img os hw (S.SState.start os) tr s) (hd : ∀ q, img.decl.random q = []) :
    Scripted img os hw (replay tr s) := by
  refine ⟨fun n => ?_, fun n => ?_⟩
  · unfold S.drawSF
    split
    · unfold S.drawS
      split
      · split
        · rw [if_pos (hd _)]
        · rfl
      · rfl
    · rfl
  · rw [replay_last h]
    cases hn : tr[n]?.map Prod.snd with
    | some e => exact .inr ⟨e, hn, state_step h n e hn⟩
    | none =>
      have h1 : tr[n]? = none := Option.map_eq_none_iff.mp hn
      have h2 : tr[n + 1]? = none := List.getElem?_eq_none_iff.mpr (Nat.le_succ_of_le (List.getElem?_eq_none_iff.mp h1))
      refine .inl ⟨hn, ?_⟩
      show stateAt tr s (n + 1) = stateAt tr s n
      unfold stateAt
      rw [h1, h2]

/-- The history of the whole run has its trace. -/
theorem replay_trace (h : S.SRun img os hw (S.SState.start os) tr s) :
    S.traceOf os (played₁ (replay tr s) tr.length) = tr := by
  refine Eq.trans ?_ ((OnS.range_filterMap (fun o => o) tr).trans (List.filterMap_some))
  unfold S.traceOf
  rw [played_length]
  refine List.filterMap_congr fun j hj => ?_
  have hj := List.mem_range.mp hj
  have h1 : (played₁ (replay tr s) tr.length)[j]? = some (replay tr s j) := by
    unfold played₁
    rw [List.getElem?_map, List.getElem?_range hj]
    rfl
  have h2 : (played₁ (replay tr s) tr.length).take j = played₁ (replay tr s) j := by
    unfold played₁
    rw [← List.map_take, List.take_range, Nat.min_eq_left (Nat.le_of_lt hj)]
  rw [h1, h2, replay_last h]
  unfold replay stateAt
  rw [List.getElem?_eq_getElem hj]
  rfl

/-- Two runs of plain events that look the same step by step to an observer of a text with a secret, of which one shows
    what the other does not, are two adversaries that break the leg. -/
theorem replays_break {ℓ : Nat} (h : S.SRun img os hw (S.SState.start os) tr s)
    (h' : S.SRun img os hw (S.SState.start os) tr' s') (hp : ∀ q ∈ tr, plainEv q.2 = true)
    (hp' : ∀ q ∈ tr', plainEv q.2 = true) (hd : ∀ q, img.decl.random q = [])
    (hr : ∀ rip e, img.reveals rip e = false) (ha : ¬ S.AllPublicS img ℓ)
    (hv : ∀ n : Nat, S.viewS img ℓ (tr[n]?.map Prod.snd) = S.viewS img ℓ (tr'[n]?.map Prod.snd))
    (hl : tr'.length = tr.length) {P : List S.SObs → Prop} (h1 : P (S.observe img hw ℓ tr))
    (h2 : ¬ P (S.observe img hw ℓ tr')) : ¬ S.ProbSecure img os hw ℓ := by
  intro H
  have keeps : ∀ {tr : S.STrace} {s : S.SState}, (∀ q ∈ tr, plainEv q.2 = true) → ∀ n,
      S.OutsideKeeps (S.traceOf os (played₁ (replay tr s) n)) img hw hw.confined := fun hp n => by
    refine ⟨fun i s q a w hi => ?_, fun i s q a hi => ?_⟩ <;>
    · obtain ⟨j, hj⟩ := trace_played (List.mem_of_getElem? hi)
      obtain ⟨q, h3, h4⟩ := Option.map_eq_some_iff.mp hj
      have h5 := hp _ (List.mem_of_getElem? h3)
      rw [h4] at h5
      cases h5
  have F := replay_scripted h hd
  have F' := replay_scripted h' hd
  have len : ∀ {h h' : List S.SChoice}, (h.map fun ch => S.viewS img ℓ ch.1) = (h'.map fun ch => S.viewS img ℓ ch.1) →
      h.length = h'.length := fun he => by
    have := congrArg List.length he
    rwa [List.length_map, List.length_map] at this
  have same : ∀ {tr : S.STrace} {s : S.SState},
      S.BlindSF img os hw ℓ (scriptOf (replay tr s)) (scriptOf (replay tr s)) :=
    fun h h' _ _ he _ _ => by
      unfold scriptOf
      rw [len he]
      exact ⟨rfl, fun h => absurd h ha⟩
  have h3 := H.2 _ _ (F.valid (keeps hp)) (F'.valid (keeps hp')) F.once F'.once same same
    (fun h h' _ _ he _ _ => by
      unfold scriptOf
      rw [len he]
      exact ⟨hv _, fun h => absurd h ha⟩)
    (fun h h' _ _ _ _ _ x hx => by
      unfold S.toldS S.tolds at hx
      obtain ⟨i, -, hx⟩ := List.mem_filterMap.mp hx
      obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.mp hx
      unfold S.STrace.reveals at hy
      split at hy
      · split at hy
        · rw [hr] at hy
          cases hy
        · cases hy
      · cases hy) tr.length fun o => P o.1
  rw [F.sure (by rw [replay_trace h]; exact h1), F'.never (by rw [← hl, replay_trace h']; exact h2)] at h3
  exact one_ne_zero h3

end replay

/-- A step without what an observer does not see of it: where it is, what is sent, stored or answered. -/
def dull : S.SEv → S.SEv
  | .exec k _ => .exec k 0
  | .drain k _ => .drain k ⟨0, []⟩
  | .call k n args r ps => if n = 1 then .call k 1 [] r ps else
      if n = 9 ∧ args.getD 0 0 = 0 ∧ args.getD 2 0 = 1 ∧ ps = [] then .call k 9 [0, 0, 1] 0 [] else .call k n args r ps
  | e => e

/-- The steps of the first thread of the image of the tree `k` where each answer is `v`. -/
def stepsOf (k : KCode) (n v : Nat) : Option (Bool × List Foot) :=
  (walkC v (KCode.whole.image k) n blankM begun).map fun w => (w.2.2.2, w.2.2.1)

section chance

variable {k : KCode} {p : String}

theorem Leads.steps (T : Leads k p) {n v : Nat} (hv : v < 2 ^ 64) {x : List Foot} (h : stepsOf k n v = some (true, x)) :
    ∃ tr s u m, Trodden (stage.simage p) tr x ∧ Stance p tr s m u := by
  obtain ⟨⟨u, m, x', b⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
  cases h2
  obtain ⟨tr, s, h5, h6⟩ := (stance_start p).walk T hv n h1
  exact ⟨tr, s, u, m, h5, h6⟩

/-- What the observer sees of the steps of the text. -/
def leakLook : List S.SEv :=
  List.replicate 21 (.exec 0 0) ++ .call 0 9 [0, 0, 1] 0 [] :: List.replicate 8 (.exec 0 0) ++ [.call 0 1 [] 0 []]

/-- The steps with the secret answers `1` and `0` differ only in what the observer does not see. -/
theorem look_one : ((stepsOf leakTree 31 1).map fun x => (x.1, x.2.map fun y => dull y.1)) =
    some (true, leakLook) := rfl

theorem look_zero : ((stepsOf leakTree 31 0).map fun x => (x.1, x.2.map fun y => dull y.1)) =
    some (true, leakLook) := rfl

theorem leak_one : ((stepsOf leakTree 31 1).map fun x => (x.1, x.2[30]?)) =
    some (true, some (.call 0 1 [0, 0, 1, 0, 0, 0] 0 [], none)) := rfl

/-- The step sends no `1`. -/
def sendsNone : S.SEv → Bool
  | .call _ n args _ _ => n != 1 || args.getD 2 0 != 1
  | _ => true

theorem leak_none : ((stepsOf leakTree 31 0).map fun x => x.2.all fun y => sendsNone y.1) = some true := rfl

end chance

section leaks

variable {p : String} (T : Speaks leakDecls leakTree p)

include T

/-- What the observer sees of a step it sees of the dull one. -/
theorem view_dull {e : S.SEv} (hp : plainEv e = true) :
    S.viewS (stage.simage p) 0 (some e) = S.viewS (stage.simage p) 0 (some (dull e)) := by
  cases e with
  | exec k a => rfl
  | drain k a => rfl
  | call k n args r ps =>
    have h1 : ∀ a, (stage.simage p).io.input 1 a = none := fun a => by rw [image_takes]; rfl
    by_cases h : n = 1
    · subst h
      show _ = S.viewS _ _ (some (if 1 = 1 then _ else _))
      rw [if_pos rfl]
      unfold S.viewS
      dsimp only
      rw [h1, h1]
    · show _ = S.viewS _ _ (some (if n = 1 then _ else _))
      rw [if_neg h]
      by_cases h : n = 9 ∧ args.getD 0 0 = 0 ∧ args.getD 2 0 = 1 ∧ ps = []
      · obtain ⟨rfl, h2, h3, rfl⟩ := h
        have h4 : ∀ a : List Nat, a.getD 0 0 = 0 → a.getD 2 0 = 1 → (stage.simage p).io.input 9 a = some 0 :=
          fun a h2 h3 => by
            rw [image_takes]
            show (if 9 = 9 ∧ a.getD 2 0 ≠ 0 then some (a.getD 0 0) else none) = _
            refine (if_pos ⟨rfl, ?_⟩).trans (congrArg some h2)
            rw [h3]
            exact Nat.one_ne_zero
        have h5 : decide ((stage.simage p).decl.qlabel 0 &&& 0 = (stage.simage p).decl.qlabel 0) = false := by
          rw [leak_label T]
          rfl
        rw [if_pos ⟨rfl, h2, h3, rfl⟩]
        unfold S.viewS
        dsimp only
        rw [h4 args h2 h3, h4 _ rfl rfl]
        dsimp only
        simp only [h5]
        rfl
      · rw [if_neg h]
  | _ => cases hp

theorem leak_out {hw : S.SHw} {tr : S.STrace} {x : List Foot} (M : Trodden (stage.simage p) tr x)
    (h : x[30]? = some (.call 0 1 [0, 0, 1, 0, 0, 0] 0 [], none)) :
    ∃ b n, S.SObs.out 0 0 1 b n ∈ S.observe (stage.simage p) hw 0 tr := by
  obtain ⟨s₁, _, h3, -⟩ := M.at h
  refine Exists.imp (fun b => Exists.imp fun n => out_observed) (out_seen h3 ?_ ?_ ?_)
  · rw [image_says]
    rfl
  · rw [leak_channel T]
    rfl
  · rw [M.op, h]
    nofun

/-- A run without a call that sends a `1` shows none. -/
theorem leak_mute {hw : S.SHw} {tr : S.STrace} {x : List Foot} (M : Trodden (stage.simage p) tr x)
    (h : (x.all fun y => sendsNone y.1) = true) :
    ¬ ∃ b n, S.SObs.out 0 0 1 b n ∈ S.observe (stage.simage p) hw 0 tr := by
  rintro ⟨b, n, hb⟩
  obtain ⟨s₂, k, n, args, r, ps, h1, h2⟩ := out_call (List.mem_filter.mp hb).1 Nat.one_ne_zero
  have h4 : sendsNone (.call k n args r ps) = true := by
    have h5 : _ ∈ tr.map fun q => (q.2, S.STrace.op [q] (stage.simage p) 0) := List.mem_map.mpr ⟨_, h1, rfl⟩
    rw [M.marks] at h5
    exact List.all_eq_true.mp h _ h5
  rw [image_says] at h2
  have h2 : (if n = 1 then some (args.getD 0 0, args.getD 1 0, args.getD 2 0) else none) = some (0, 0, 1) := h2
  split at h2
  · rename_i hn
    subst hn
    have h6 : args.getD 2 0 = 1 := (Prod.mk.inj (Prod.mk.inj (Option.some.inj h2)).2).2
    unfold sendsNone at h4
    dsimp only at h4
    rw [h6] at h4
    cases h4
  · cases h2

theorem leak_chance : ¬ S.ProbSecure (stage.simage p) (textHost p) (calmHw p false) 0 := by
  have A := T.leakTame
  obtain ⟨⟨b, x⟩, e1, e2⟩ := Option.map_eq_some_iff.mp look_one
  obtain ⟨⟨b', x'⟩, e1', e2'⟩ := Option.map_eq_some_iff.mp look_zero
  obtain ⟨rfl, e3⟩ := Prod.mk.inj e2
  obtain ⟨rfl, e3'⟩ := Prod.mk.inj e2'
  have e4 := leak_one
  have e5 := leak_none
  rw [e1] at e4
  rw [e1'] at e5
  have e4 : x[30]? = _ := (Prod.mk.inj (Option.some.inj e4)).2
  have e5 : (x'.all fun y => sendsNone y.1) = true := Option.some.inj e5
  have L : Leads leakTree p := fun _ _ _ => T.at_line
  obtain ⟨tr, s, u, m, M, H⟩ := L.steps (small_word (Nat.le_of_ble_eq_true rfl)) e1
  obtain ⟨tr', s', u', m', M', H'⟩ := L.steps (Nat.two_pow_pos 64) e1'
  have hk := T.keyless A.alone leak_keyless
  obtain ⟨s₁, _, h3, -⟩ := M.at e4
  have look : ∀ {tr : S.STrace} {x : List Foot}, Trodden (stage.simage p) tr x → x.map (fun y => dull y.1) = leakLook →
      tr.map (fun q => dull q.2) = leakLook := fun M e => by
    rw [← e, ← M.marks, List.map_map]
    rfl
  have l1 := look M e3
  have l2 := look M' e3'
  have view : ∀ {tr : S.STrace} {x : List Foot}, Trodden (stage.simage p) tr x →
      tr.map (fun q => dull q.2) = leakLook → ∀ n : Nat, S.viewS (stage.simage p) 0 (tr[n]?.map Prod.snd) =
        S.viewS (stage.simage p) 0 leakLook[n]? := fun {tr _} M l n => by
    rw [← l, List.getElem?_map]
    cases h : tr[n]? with
    | none => rfl
    | some q => exact view_dull T (M.plain q (List.mem_of_getElem? h))
  refine replays_break (P := fun o => ∃ b n, S.SObs.out 0 0 1 b n ∈ o)
    (run_carry (calm_steps p false) hk H.run M.plain) (run_carry (calm_steps p false) hk H'.run M'.plain)
    M.plain M'.plain (fun q => ?_) (fun rip e => ?_) (fun h => ?_) (fun n => (view M l1 n).trans (view M' l2 n).symm)
    ?_ ?_ ?_
  · show (Decl.ofText p).random q = []
    unfold Decl.ofText
    dsimp only
    rw [T.lines]
    rfl
  · exact (T.follows A).silent rip e
  · have h := h.question 0
    rw [leak_label T] at h
    cases h
  · have h := congrArg List.length (l1.trans l2.symm)
    rw [List.length_map, List.length_map] at h
    exact h.symm
  · exact leak_out T M e4
  · exact leak_mute T M' e5

end leaks

theorem chance_calm : Broken 2 := by
  have T := named_speaks leak_named
  refine leak_broken T fun h => leak_chance T ?_
  have h := h 0
  rwa [(T.follows T.leakTame).told_same (calm_quiet _)] at h

end Gabbro.Core.Lang.M0a
