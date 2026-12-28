module

public import Core.Lang.M0a.Proofs.Image.Compare.Kept
public import Core.Lang.M0a.Proofs.NonVacuous.Tidy.Calls
public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Calm.Carry
public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Calm.Shown

/-
  A small text looks for the answer to a question whose label is above the observer and sends what came on a channel the
  observer reads. The run that shows the same with the secret zero is a story of the same lines, and a story sends only
  zeros and answers. So the two legs that keep a secret from the observer fail for it, with every row selected.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

section modest

variable {ds : List DeclLine} {k : KCode} {p : String}

/-- The header names no party outside, no device and no durable memory. -/
def aloneIn (ds : List DeclLine) : Bool := ds.all fun d => match d with
  | .outside .. | .device .. | .durable .. => false
  | _ => true

/-- The lines are those of one context with `n` registers in memory, and each instruction has an encoding. -/
def modestOk (ds : List DeclLine) (k : KCode) (n : Nat) : Bool :=
  aloneIn ds && k.whole.alone && k.whole.slots.beq n && k.whole.fullImage.all fun x => x.1.encodable

theorem Speaks.modest (T : Speaks ds k p) {n : Nat} (h : modestOk ds k n = true) (hn : n ≤ 512)
    (hl : n ≠ 0 → (8 * OnS.ownWord, 4096) ∈ stage.loaded p) : Modest stage k p := by
  have h1 := Bool.and_eq_true_iff.mp h
  have h2 := Bool.and_eq_true_iff.mp h1.1
  have h3 := Bool.and_eq_true_iff.mp h2.1
  have h4 : ∀ d ∈ ds, _ := List.all_eq_true.mp h3.1
  have h5 : k.whole.slots = n := Nat.eq_of_beq_eq_true h2.2
  refine ⟨h3.2, List.all_eq_true.mp h1.2, by rw [h5]; exact Nat.le_trans hn (Nat.le_of_ble_eq_true rfl),
    fun h => ?_, fun c => ?_, fun c => ?_, ?_⟩
  · rw [h5] at h ⊢
    exact ⟨4096, Nat.mul_le_mul_left 8 hn, hl h⟩
  · refine Bool.eq_false_iff.mpr fun h => ?_
    have h := (Bool.and_eq_true_iff.mp (show ((Decl.ofText p).outside c && _) = true from h)).1
    have h : (declLines p).any _ = true := h
    rw [T.lines] at h
    obtain ⟨d, hd, h⟩ := List.any_eq_true.mp h
    have h6 := h4 d hd
    cases d <;> first | cases h | cases h6
  · have h : devicesOfText p = [] := by
      unfold devicesOfText
      rw [T.lines, List.filterMap_eq_nil_iff.mpr fun d hd => ?_]
      · rfl
      · have h6 := h4 d hd
        cases d <;> first | rfl | cases h6
    show (devicesOfText p).any _ = false
    rw [h]
    rfl
  · unfold durableOfText
    rw [T.lines]
    refine List.foldlRecOn (motive := fun o => o = none) ds _ rfl fun o ho d hd => ?_
    have h6 := h4 d hd
    cases d <;> first | exact ho | cases h6

/-- The program computes with no key and no hash. -/
theorem Speaks.keyless (T : Speaks ds k p) (ha : k.whole.alone = true)
    (h : (k.whole.fullImage.all fun x => keylessI x.1) = true) (a : Nat) (i : S.SInstr)
    (hc : (stage.simage p).code a = some i) : keylessI i = true := by
  rw [(image_of (T.code.trans (if_pos ha)) a).1] at hc
  obtain ⟨x, h1, rfl⟩ := Option.map_eq_some_iff.mp hc
  exact List.all_eq_true.mp h x (List.mem_of_getElem? h1)

end modest

section exchange

variable {img : S.SImage} {s : S.SState}

/-- A call that sends shows it. -/
theorem call_shown {k n r ch q v : Nat} {args : List Nat} {ps : List S.Pending}
    (h : n ≠ 8 ∧ (s.threads k).bind (fun t => img.decl.ctxOf t.entry) = some 0)
    (ho : S.genericContract.io.output n args = some (ch, q, v)) :
    OnS.shownBy (openOf img) (s, .call k n args r ps) =
      some (0, true, ch, q, v, S.sentBytes (openOf img) s k n args) := by
  have h1 : (s.threads k).bind (fun t => (openOf img).decl.ctxOf t.entry) = some 0 := h.2
  have h2 : (openOf img).io.output n args = some (ch, q, v) := ho
  have h3 : (openOf img).io.stops n = false := decide_eq_false h.1
  unfold OnS.shownBy
  dsimp only
  rw [h1]
  dsimp only
  rw [if_neg fun h => Bool.false_ne_true (h3.symm.trans h.1), h2]

/-- An answer the run shows is that of a call. -/
theorem answer_shown {e : S.SEv} {q v : Nat} {b : List Nat}
    (h : OnS.shownBy (openOf img) (s, e) = some (0, false, 0, q, v, b)) :
    ∃ k n args r ps, e = .call k n args r ps ∧ S.genericContract.io.input n args = some q ∧ S.word r = v := by
  unfold OnS.shownBy at h
  split at h
  · rename_i s' k n args r ps he
    obtain ⟨-, rfl⟩ := Prod.mk.inj he
    split at h
    · split at h
      · obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.mp h
        cases h
      · split at h
        · cases h
        · rename_i hi
          cases h
          exact ⟨_, _, _, _, _, rfl, hi, rfl⟩
        · cases h
    · cases h
  · cases h
  · cases h
  · cases h
  · cases h

end exchange

/-- What the text declares: the answers to question `0` are above the lowest level. -/
def leakDecls : List DeclLine := fullHead [.label 0 1]

def sendOnly : KCode := .atom (.send 0 3 0) .done
def readAnswer : KCode := .atom (.payload 3 1) sendOnly
def seeAnswer : KCode := .atom (.present 2 1) readAnswer

/-- It looks for an answer and sends what came. -/
def leakTree : KCode := .atom (.take 1 0) seeAnswer

theorem leak_named : namedOk leakDecls leakTree = true := rfl

theorem leak_rows : rowsOk leakDecls = true := rfl

theorem leak_modest : modestOk leakDecls leakTree 0 = true := rfl

/-- The roles of its registers. -/
def leakRole (r : Nat) : OnS.Role := if r = 1 then .msg else .num

theorem leak_ruled : Ruled leakTree.whole 0 leakRole := by
  refine ⟨?_, fun r => ?_, ?_, ?_⟩
  · exact ⟨_, .inl ⟨rfl, rfl, rfl, rfl⟩, _, .inl ⟨rfl, rfl, rfl⟩, _, .inl ⟨rfl, rfl, rfl, rfl⟩, _, ⟨rfl, rfl, rfl, rfl⟩,
      _, ⟨rfl, rfl⟩, rfl⟩
  · unfold leakRole
    split <;> nofun
  · exact .inr (.inr (.inr (.inr (.inl rfl))))
  · refine fine_atom ⟨id, trivial, fun _ => trivial⟩ fun ev S h => ?_
    cases h
    refine fine_atom ⟨id, trivial, fun _ => trivial⟩ fun ev S h => ?_
    cases h
    refine fine_atom ⟨id, trivial, fun _ => trivial⟩ fun ev S h => ?_
    cases h
    refine fine_atom ⟨fun h => h rfl, trivial, fun _ => trivial⟩ fun ev S h => ?_
    cases h
    exact fine_atom ⟨id, fun _ => rfl, fun _ => trivial⟩ fun ev S h => nomatch h

/-- The value is zero, or an answer to question `0` the story heard. -/
def Told0 (l : List (Option OnS.Deed)) (v : Nat) : Prop := v = 0 ∨ some (OnS.Deed.look 0 (some v)) ∈ l

theorem Told0.more {l : List (Option OnS.Deed)} {v : Nat} (h : Told0 l v) (l' : List (Option OnS.Deed)) :
    Told0 (l ++ l') v := h.imp id (List.mem_append_left _)

/-- Where the story stands, and what its registers hold there. -/
inductive LeakAt (l : List (Option OnS.Deed)) : OnS.Mid → Prop where
  | take : LeakAt l (.first leakTree.whole)
  | see {R B} : (∀ v ∈ R.msg 1, v < wordBound ∧ Told0 l v) → LeakAt l ⟨R, B, [], seeAnswer.whole, [], false⟩
  | read {R B} : (∀ v ∈ R.msg 1, v < wordBound ∧ Told0 l v) → LeakAt l ⟨R, B, [], readAnswer.whole, [], false⟩
  | send {R B} : Told0 l (R.num 3) → LeakAt l ⟨R, B, [], sendOnly.whole, [], false⟩
  | stop {R B} : LeakAt l ⟨R, B, [], KCode.done.whole, [], false⟩
  | over {R B} : LeakAt l ⟨R, B, [], .done, [], true⟩

/-- The story sends only zeros and answers. -/
theorem leak_story {l : List (Option OnS.Deed)} {u : OnS.Mid} (h : OnS.Story (.first leakTree.whole) l u) :
    LeakAt l u ∧ ∀ c v, some (OnS.Deed.send c v) ∈ l → Told0 l v := by
  induction h with
  | nil => exact ⟨.take, fun _ _ h => nomatch h⟩
  | @step l u v _ h ih =>
    refine ⟨?_, ih.2⟩
    cases ih.1 with
    | take => cases h
    | see h1 => cases h; exact .read h1
    | @read R B h1 =>
      cases h
      refine .send ?_
      show Told0 _ (upd R.num 3 ((R.msg 1).getD 0 % wordBound) 3)
      rw [upd, if_pos rfl]
      match hm : R.msg 1 with
      | none => exact .inl (Nat.zero_mod _)
      | some v =>
        obtain ⟨h2, h3⟩ := h1 v hm
        rw [Option.getD_some, Nat.mod_eq_of_lt h2]
        exact h3
    | send => cases h
    | stop => cases h; exact .over
    | over => cases h
  | @deed l u v e _ h ih =>
    have more : ∀ {d : OnS.Deed}, (∀ c v, d = .send c v → Told0 l v) → ∀ c v, some (OnS.Deed.send c v) ∈ l ++ [some d] →
        Told0 (l ++ [some d]) v := fun h1 c v h => (List.mem_append.mp h).elim (fun h => (ih.2 c v h).more _)
          fun h => (h1 c v (Option.some.inj (List.mem_singleton.mp h)).symm).more _
    cases ih.1 with
    | take =>
      cases h with
      | take h =>
        refine ⟨.see fun v hv => ?_, more nofun⟩
        have hv : upd (fun _ => none) 1 _ 1 = some v := hv
        rw [upd, if_pos rfl] at hv
        subst hv
        exact ⟨h v rfl, .inr (List.mem_append_right _ (.head _))⟩
    | see h1 => cases h
    | read h1 => cases h
    | send h1 =>
      cases h with
      | send h =>
        exact ⟨.stop, more fun c v h => by cases h; exact h1⟩
    | stop => cases h
    | over => cases h
  | crash _ ih =>
    refine ⟨.take, fun c v h => (List.mem_append.mp h).elim (fun h => (ih.2 c v h).more _) fun h => ?_⟩
    cases List.mem_singleton.mp h

/-- What the story shows on a channel is zero or an answer it shows too. -/
theorem leak_shown {X : List OnS.Shown} {N : List (Nat × Nat)} {u : OnS.Mid}
    (h : OnS.Told (.first leakTree.whole) X N u) {ch q v : Nat} {b : List Nat} (hx : (0, true, ch, q, v, b) ∈ X) :
    v = 0 ∨ (0, false, 0, 0, v, []) ∈ X := by
  obtain ⟨l, h1, rfl, -⟩ := h
  obtain ⟨d, h2, h3⟩ := List.mem_filterMap.mp hx
  match d, h3 with
  | none, h3 => cases h3
  | some (.look _ (some _)), h3 => cases h3
  | some (.send c w), h3 =>
    cases h3
    exact ((leak_story h1).2 _ _ h2).imp id fun h => List.mem_filterMap.mpr ⟨_, h, rfl⟩

theorem leak_walk : Sees leakTree 31 (fun _ ms => ms[30]?) (some (.call 0 1 [0, 0, 1, 0, 0, 0] 0 [], none)) := rfl

theorem leak_keyless : (leakTree.whole.fullImage.all fun x => keylessI x.1) = true := rfl

section leaks

variable {p : String} (T : Speaks leakDecls leakTree p)

include T

omit T in
theorem Speaks.leakTame (T : Speaks leakDecls leakTree p) : Modest stage leakTree p :=
  T.modest leak_modest (Nat.zero_le _) (absurd rfl)

theorem leak_label : (stage.simage p).decl.qlabel 0 = 1 := by
  show labelOfText p 0 = 1
  unfold labelOfText channelOfText
  rw [T.lines]
  rfl

theorem leak_channel : (stage.simage p).decl.channelLevel 0 = 0 := by
  show ((channelOfText p 0).elim 0 Prod.snd) = 0
  unfold channelOfText
  rw [T.lines]
  rfl

/-- What a run shows on a channel is zero, or a secret it was given is not zero. -/
theorem leak_run {hw : S.SHw} (Q : QuietHw hw) {tr : S.STrace}
    (hr : S.Runs (stage.simage p) (textHost p) hw tr) {ch q v n : Nat} {b : List Nat}
    (h : S.SObs.out ch q v b n ∈ S.observations (stage.simage p) hw 0 tr) (hv : v ≠ 0) :
    ∃ r ps, (0, r, ps) ∈ S.inputs (stage.simage p) false 0 tr ∧ r ≠ 0 := by
  have R := (T.follows (T.leakTame)).recounted leak_ruled Q hr
  obtain ⟨s, k, m, args, r, ps, h1, h2⟩ := out_call h hv
  rw [image_says] at h2
  obtain ⟨N, u, h3⟩ := R.told
  have h4 := (leak_shown h3 (List.mem_filterMap.mpr
    ⟨_, h1, call_shown (R.own _ h1 k m args r ps rfl) h2⟩)).resolve_left hv
  obtain ⟨⟨s', e⟩, h5, h6⟩ := List.mem_filterMap.mp h4
  obtain ⟨k', m', args', r', ps', rfl, h7, h8⟩ := answer_shown h6
  obtain ⟨i, hi⟩ := List.getElem?_of_mem h5
  refine ⟨r', ps', List.mem_filterMap.mpr ⟨i, List.mem_range.mpr (List.getElem?_eq_some_iff.mp hi).1, ?_⟩, ?_⟩
  · rw [hi]
    dsimp only
    rw [image_takes, h7]
    dsimp only
    rw [leak_label T]
    rfl
  · rintro rfl
    exact hv (h8.symm.trans rfl)

/-- A run in which the answer is `1`. -/
theorem leak_sees : ∃ tr, S.Runs (stage.simage p) (textHost p) (calmHw p false) tr ∧
    ∃ b n, S.SObs.out 0 0 1 b n ∈ S.observations (stage.simage p) (calmHw p false) 0 tr := by
  obtain ⟨tr, s, u, m, ms, M, H, h2⟩ := T.sees leak_walk
  obtain ⟨s₁, _, h3, -⟩ := M.at h2
  refine ⟨tr, H.calm M.plain (T.keyless (T.leakTame).alone leak_keyless) false, out_seen h3 ?_ ?_ ?_⟩
  · rw [image_says]
    rfl
  · rw [leak_channel T]
    rfl
  · rw [M.op, h2]
    nofun

/-- The host of the text lets nothing depend on an answer it gave. -/
theorem host_hides (ℓ : Nat) : S.Hides (stage.simage p) (textHost p) ℓ := fun h h' ha =>
  (S.hides_genericOs (img := stage.simage p) (image_takes _) h h' ha)

theorem leak_breaks (timed : Bool) : ¬ S.Secure (stage.simage p) (textHost p) (calmHw p false) 0 timed := by
  intro h
  obtain ⟨tr, h1, b, n, h2⟩ := leak_sees T
  obtain ⟨tr', h3, -, -, h4, -, -, -, -, h5⟩ := h tr h1
  rw [(T.follows (T.leakTame)).told_same (calm_quiet p), S.Hides.holding (host_hides T 0)] at h3
  obtain ⟨n', h6⟩ := out_alike h5 h2
  obtain ⟨r, ps, h7, h8⟩ := leak_run T (calm_quiet p) h3 h6 Nat.one_ne_zero
  exact h8 (h4 _ h7).1

theorem leak_broken {j : Nat} (hn : ¬ (sImageList (stage.simage p) (textHost p) (calmHw p false)).getD j True) :
    Broken j := by
  refine .of_not (f := false) T.well (T.head rfl) leak_rows ?_ nofun hn
  rw [show stage.srules.code _ = _ from T.code]
  exact Nat.le_of_ble_eq_true rfl

end leaks

theorem secret_calm : Broken 0 :=
  leak_broken (named_speaks leak_named) fun h => leak_breaks (named_speaks leak_named) false (h 0)

theorem timed_calm : Broken 1 :=
  leak_broken (named_speaks leak_named) fun h => leak_breaks (named_speaks leak_named) true (h 0)

end Gabbro.Core.Lang.M0a
