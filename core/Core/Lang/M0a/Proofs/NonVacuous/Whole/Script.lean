module

public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Leak

/-
  Adversaries with a script: step `n` is fixed whatever happened before, and no answer is drawn (`Scripted`). Such an
  adversary has one history of each length. One takes a step of the program although the text says it expects none; two
  that write different secrets look the same to an observer who may know none, and show a reader different bytes.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

/-- The history of the first `n` steps of a script. -/
def played₁ (f : Nat → S.SChoice) (n : Nat) : List S.SChoice := (List.range n).map f

/-- The adversary that plays it. -/
def scriptOf (f : Nat → S.SChoice) : S.SAdversary := fun h => f h.length

section script

variable {img : S.SImage} {os : S.Os} {hw : S.SHw} {f : Nat → S.SChoice}

/-- Every step is one of S or a pause, and none is an answer to a random question. -/
structure Scripted (img : S.SImage) (os : S.Os) (hw : S.SHw) (f : Nat → S.SChoice) : Prop where
  undrawn : ∀ n, S.drawSF img os (f n) = none
  steps : ∀ n, ((f n).1 = none ∧ (f n).2 = S.lastS os (played₁ f n)) ∨
    ∃ e, (f n).1 = some e ∧ S.SStep img.code os hw (S.lastS os (played₁ f n)) e (f n).2

/-- A step that is no call draws nothing. -/
theorem mute_undrawn {ch : S.SChoice} (h : ∀ k m args r ps, ch.1 ≠ some (.call k m args r ps)) :
    S.drawSF img os ch = none := by
  unfold S.drawSF
  split
  · unfold S.drawS
    split
    · exact (h _ _ _ _ _ (by assumption)).elim
    · rfl
  · rfl

theorem played_succ (n : Nat) : played₁ f (n + 1) = played₁ f n ++ [f n] := by
  unfold played₁
  rw [List.range_succ, List.map_append]
  rfl

theorem played_length (n : Nat) : (played₁ f n).length = n := by
  unfold played₁
  rw [List.length_map, List.length_range]

theorem last_played (n : Nat) : S.lastS os (played₁ f (n + 1)) = (f n).2 := by
  rw [played_succ, S.lastS, List.getLast?_concat]
  rfl

/-- What the trace of a history holds are events of the script. -/
theorem trace_played {n : Nat} {q : S.SState × S.SEv} (h : q ∈ S.traceOf os (played₁ f n)) :
    ∃ j, (f j).1 = some q.2 := by
  obtain ⟨j, hj, h⟩ := List.mem_filterMap.mp h
  obtain ⟨ch, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e, h3, rfl⟩ := Option.map_eq_some_iff.mp h2
  unfold played₁ at h1
  rw [List.getElem?_map] at h1
  obtain ⟨j', h4, rfl⟩ := Option.map_eq_some_iff.mp h1
  exact ⟨j', h3⟩

namespace Scripted

variable (F : Scripted img os hw f)

include F

theorem picks (h : List S.SChoice) (d : Nat) : S.pickSF img os hw (scriptOf f) h d = f h.length := by
  unfold S.pickSF scriptOf
  rw [F.undrawn]

theorem reached {h : List S.SChoice} (hr : S.ReachedSF img os hw (scriptOf f) h) : h = played₁ f h.length := by
  induction hr with
  | nil => rfl
  | @step h d _ _ ih =>
    rw [show S.drawSF img os (scriptOf f h) = none from F.undrawn _]
    rw [List.length_append]
    exact (congrArg (· ++ [f h.length]) ih).trans (played_succ _).symm

/-- Every beginning of the script is reached. -/
theorem reaches : ∀ n, S.ReachedSF img os hw (scriptOf f) (played₁ f n)
  | 0 => .nil
  | n + 1 => by
    have h1 : S.drawSF img os (scriptOf f (played₁ f n)) = none := F.undrawn _
    have h2 : S.ReachedSF img os hw (scriptOf f) _ := ReachedG.step 0 (fun ws h => nomatch h1.symm.trans h) (reaches n)
    rw [h1] at h2
    rw [played_succ]
    have h3 : scriptOf f (played₁ f n) = f n := congrArg f (played_length n)
    rwa [h3] at h2

theorem valid (ho : ∀ n, S.OutsideKeeps (S.traceOf os (played₁ f n)) img hw hw.confined) :
    S.ValidSF img os hw (scriptOf f) := by
  refine ⟨fun h hr => ?_, fun h d hr _ => ?_⟩
  · rw [F.reached hr]
    exact ho _
  · rw [F.picks]
    have e := F.reached hr
    have h1 := F.steps h.length
    rw [← e] at h1
    exact h1

theorem once : S.OnceS img os hw (scriptOf f) := by
  intro h d hr _ k n args r ps hc
  rw [F.picks] at hc
  have h1 := F.steps h.length
  rw [← F.reached hr] at h1
  rcases h1 with h1 | ⟨e, h1, h2⟩
  · cases h1.1.symm.trans hc
  · cases h1.symm.trans hc
    generalize (f h.length).2 = u at h2
    cases h2 with
    | call h3 _ h4 => exact ⟨_, h3, h4, rfl, rfl⟩

theorem exp (g : List S.SChoice → ℚ) (m : Nat) : ∀ n,
    expOfG (fun _ ch => S.drawSF img os ch) (S.fillSF os hw) (scriptOf f) g m (played₁ f n) =
      g (played₁ f (n + m)) := by
  induction m with
  | zero => exact fun _ => rfl
  | succ m ih =>
    intro n
    rw [expOfG, show S.drawSF img os (scriptOf f (played₁ f n)) = none from F.undrawn _]
    have h1 : played₁ f n ++ [scriptOf f (played₁ f n)] = played₁ f (n + 1) := by
      rw [played_succ, scriptOf, played_length]
    dsimp only
    rw [h1, ih, Nat.add_right_comm, Nat.add_assoc]

theorem sure {P : List S.SChoice → Prop} {n : Nat} (h : P (played₁ f n)) : S.probSF img os hw (scriptOf f) P n = 1 := by
  classical
  refine (F.exp _ n 0).trans ?_
  rw [Nat.zero_add]
  exact if_pos h

theorem never {P : List S.SChoice → Prop} {n : Nat} (h : ¬ P (played₁ f n)) :
    S.probSF img os hw (scriptOf f) P n = 0 := by
  classical
  refine (F.exp _ n 0).trans ?_
  rw [Nat.zero_add]
  exact if_neg h

end Scripted

/-- The instruction changes only the thread that executes it. -/
def lean₁ : S.SInstr → Bool
  | .movRI .. | .movRR .. | .load .. | .cmp .. | .jmp .. | .jcc .. => true
  | _ => false

/-- The first thread executes an instruction that changes only the thread. -/
theorem On.ran {s : S.SState} {t t' : S.Thread} {a : Nat} (U : On s t a) (hl : hw.bufLimit = some 7) {i : S.SInstr}
    (hc : img.code a = some i) (he : i.encodable = true) (hx : S.Exec hw s.starts s.mem t i t' s.mem)
    (hb : t'.buf = t.buf) (hp : lean₁ i = true) : S.SStep img.code os hw s (.exec 0 a) (putT s t') := by
  obtain rfl := U.place
  have h1 := S.SStep.exec (os := os) U.first U.runs U.awake hc he hx
    (fun _ => room_fits (hb ▸ Nat.le_succ_of_le U.room) hl) (fun h => by rw [h] at hp; cases hp)
    (fun _ _ _ h => by rw [h] at hp; cases hp) U.calm
  cases i <;> first | exact h1 | cases hp

theorem unfaulted {tr : S.STrace} (h : ∀ q ∈ tr, ∀ a v, q.2 ≠ .fault a v) : S.faultsIn tr = 0 := by
  unfold S.faultsIn
  rw [List.filterMap_eq_nil_iff.mpr]
  · rfl
  · intro q hq
    split
    · exact (h q hq _ _ (by assumption)).elim
    · rfl

theorem untold {tr : S.STrace} (h : ∀ q ∈ tr, ∀ k a, q.2 ≠ .exec k a) : S.tolds img tr = [] := by
  refine List.filterMap_eq_nil_iff.mpr fun i _ => ?_
  have h1 : tr.reveals img i = none := by
    unfold S.STrace.reveals
    split
    · exact (h _ (List.mem_of_getElem? (by assumption)) _ _ rfl).elim
    · rfl
  rw [h1]
  rfl

end script

/-- The program steps once. -/
def once₁ (s : S.SState) : Nat → S.SChoice
  | 0 => (some (.exec 0 0), s)
  | _ + 1 => (none, s)

/-- The first party writes the byte, then the second reads it. -/
def spill (p : String) (v : Nat) : Nat → S.SChoice
  | 0 => (some (.outside 1 0 v), wrote p v)
  | 1 => (some (.outsideRead 2 0), wrote p v)
  | _ + 2 => (none, wrote p v)

namespace Spins

section bound

variable {ds : List DeclLine} {p : String} (T : Spins ds p)

include T

/-- The text expects no step and takes one. -/
theorem bound_broken {hw : S.SHw} (hl : hw.bufLimit = some 7) (he : (stage.simage p).decl.expected 0 = some 0) :
    ¬ S.ProbGuaranteesS (stage.simage p) (textHost p) hw := by
  intro h
  have h0 := (T.at_line (a := 0) rfl).1
  have hs := (on_start (textHost p)).ran (os := textHost p) (hw := hw) hl h0 rfl
    (.movRI _ _) rfl rfl
  generalize putT _ _ = s at hs
  have F : Scripted (stage.simage p) (textHost p) hw (once₁ s) := by
    refine ⟨fun n => mute_undrawn fun k m args r ps h => ?_, fun n => ?_⟩
    · match n with
      | 0 | _ + 1 => cases h
    · match n with
      | 0 => exact .inr ⟨_, rfl, hs⟩
      | n + 1 =>
        refine .inl ⟨rfl, ?_⟩
        rw [last_played]
        cases n <;> rfl
  have ev : ∀ {n : Nat} {q : S.SState × S.SEv}, q ∈ S.traceOf (textHost p) (played₁ (once₁ s) n) → q.2 = .exec 0 0 :=
    fun h => by
      obtain ⟨j, hj⟩ := trace_played h
      match j with
      | 0 => exact (Option.some.inj hj).symm
      | _ + 1 => cases hj
  have h1 := (h.2 _ (F.valid fun n =>
      ⟨fun _ _ _ _ _ h => (nomatch ev (List.mem_of_getElem? h)),
      fun _ _ _ _ h => (nomatch ev (List.mem_of_getElem? h))⟩)
    F.once fun h hr k pt _ => by
      rw [F.reached hr, unfaulted fun q hq a v e => by rw [ev hq] at e; cases e]
      exact Nat.zero_le _).2.2.1 0 0 he 1
  have h2 := F.exp (fun h => (S.stepsOfS (stage.simage p) (textHost p) 0 (S.beforeHwS h) : ℚ)) 1 0
  have h3 : S.stepsOfS (stage.simage p) (textHost p) 0 (S.beforeHwS (played₁ (once₁ s) (0 + 1))) = 1 := by
    show ([0].filter fun _ => (stage.simage p).decl.ctxOf (0, 0) == some 0).length = 1
    rw [T.starts]
    rfl
  rw [h3] at h2
  exact absurd (Nat.cast_le.mp (h2.symm.le.trans h1)) (Nat.not_le.mpr Nat.one_pos)

end bound

variable {p : String} (T : Spins spinDecls p)

include T

theorem no_bound : WRefuted 3 := T.refuted false false false false false nofun (T.bound_broken rfl T.expected)

/-- What the parties do in the script. -/
theorem spill_event {n : Nat} {v : Nat} {e : S.SEv} (h : (spill p v n).1 = some e) :
    e = .outside 1 0 v ∨ e = .outsideRead 2 0 := by
  match n with
  | 0 => exact .inl (Option.some.inj h).symm
  | 1 => exact .inr (Option.some.inj h).symm
  | _ + 2 => cases h

theorem spills {hw : S.SHw} {v : Nat} (hv : v < 256) : Scripted (stage.simage p) (textHost p) hw (spill p v) := by
  refine ⟨fun n => mute_undrawn fun k m args r ps h => ?_, fun n => ?_⟩
  · rcases T.spill_event h with h | h <;> cases h
  · match n with
    | 0 => exact .inr ⟨_, rfl, .outside hv⟩
    | 1 => exact .inr ⟨_, rfl, .outsideRead⟩
    | n + 2 =>
      refine .inl ⟨rfl, ?_⟩
      rw [last_played]
      cases n <;> rfl

theorem spill_keeps {hw : S.SHw} (hc : hw.confined = fun _ => false) (v n : Nat) :
    S.OutsideKeeps (S.traceOf (textHost p) (played₁ (spill p v) n)) (stage.simage p) hw hw.confined := by
  refine ⟨fun i s q a w hi => ?_, fun i s q a hi => ?_⟩ <;>
    obtain ⟨j, hj⟩ := trace_played (List.mem_of_getElem? hi) <;> rcases T.spill_event hj with h | h <;> cases h
  · exact ⟨.inl T.party_one.1, fun h => by rw [hc] at h; cases h⟩
  · exact ⟨.inl T.party_two.1, fun h => by rw [hc] at h; cases h⟩

/-- An observer who may know no secret sees the two scripts alike. -/
theorem spill_blind {hw : S.SHw} {v w : Nat} (hv : v < 256) (hw' : w < 256) :
    S.BlindSF (stage.simage p) (textHost p) hw 0 (scriptOf (spill p v)) (scriptOf (spill p w)) := by
  intro h h' hr hr' he _ _
  have hl : h.length = h'.length := by
    have := congrArg List.length he
    rwa [List.length_map, List.length_map] at this
  unfold scriptOf
  rw [← hl]
  generalize h.length = n
  constructor
  · match n with
    | 0 =>
      show (if (stage.simage p).decl.partyLabel 1 &&& 0 = (stage.simage p).decl.partyLabel 1 then _ else _) =
        if (stage.simage p).decl.partyLabel 1 &&& 0 = (stage.simage p).decl.partyLabel 1 then _ else _
      rw [T.party_one.2]
      rfl
    | 1 | _ + 2 => rfl
  · refine fun _ => ⟨fun i a b h1 => ?_, fun k k' sc sc' o o' h1 => ?_⟩
    · match n with
      | 0 | 1 | _ + 2 => cases h1
    · rcases T.spill_event h1 with h | h <;> cases h

theorem spill_told {hw : S.SHw} {v w : Nat} :
    S.ToldAlikeS (stage.simage p) (textHost p) hw 0 (scriptOf (spill p v)) (scriptOf (spill p w)) := by
  intro h h' _ _ _ _ _ x hx
  unfold S.toldS at hx
  rw [untold] at hx
  · cases hx
  · intro q hq k a e
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨e', h1, rfl⟩ := List.mem_map.mp hq
      rcases T.spill_event (Option.mem_toList.mp h1) with h | h <;> · rw [h] at e; cases e
    · rw [List.mem_singleton.mp hq] at e
      cases e

/-- What the reader is likely to see tells the secret. -/
theorem no_lottery {hw : S.SHw} (hc : hw.confined = fun _ => false) {v : Nat} (hv : v < 256) (h0 : v ≠ 0) :
    ¬ S.ProbSecure (stage.simage p) (textHost p) hw 0 := by
  intro h
  have hz : 0 < 256 := Nat.lt_of_le_of_lt (Nat.zero_le v) hv
  have F := T.spills (hw := hw) hv
  have F' := T.spills (hw := hw) hz
  have h1 := h.2 _ _ (F.valid (T.spill_keeps hc v)) (F'.valid (T.spill_keeps hc 0)) F.once F'.once
    (T.spill_blind hv hv) (T.spill_blind hz hz) (T.spill_blind hv hz) T.spill_told 2
    fun o => ∃ n, S.SObs.partyLoad 2 0 v n ∈ o.1
  have h3 : ∃ n, S.SObs.partyLoad 2 0 v n ∈ S.observe (stage.simage p) hw 0 (leak p v) := by
    obtain ⟨n, hn⟩ := T.leak_seen (hw := hw) hv
    exact ⟨n, party_observed hn⟩
  have h4 : ¬ ∃ n, S.SObs.partyLoad 2 0 v n ∈ S.observe (stage.simage p) hw 0 (leak p 0) := by
    rintro ⟨n, hn⟩
    obtain ⟨i, s, h5, h6⟩ := party_read (List.mem_filter.mp hn).1
    match i with
    | 0 => cases h5
    | 1 =>
      cases h5
      exact h0 (h6.trans (T.wrote_mem hz))
    | _ + 2 => cases h5
  rw [F.sure h3, F'.never h4] at h1
  exact one_ne_zero h1

theorem no_chance : WRefuted 2 :=
  T.refuted false false false false false (fun _ => rfl) fun h =>
    T.no_lottery rfl (v := 5) (Nat.le_of_ble_eq_true rfl) nofun (h 0)

end Spins

end Gabbro.Core.Lang.M0a
