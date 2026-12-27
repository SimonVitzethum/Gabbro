module

public import Core.Trusted.Platform.S.Prob
public import Core.Trusted.Proofs.Code.ProbSecureRefutable
public import Core.Trusted.Proofs.Axiomatic.ProbSecureRefutableB

/-
  The premises of the privacy clauses are satisfiable: two adversaries that decide alike from their views but for
  one answer to a private question exist over A, B and S, and really differ in that answer; an adversary that
  decides from its view only decides like itself under every exception. A read of the same word from an older
  write is another choice over B, and the same read is the same choice.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- An exception only weakens the relation: adversaries that decide alike without one decide alike with any. -/
theorem alikeF_of_none {fresh : Bool} {code : Code} {decl : Decl} {hw : Hw} {u₀ : CSys} {ℓ : Nat}
    {A A' : Adversary} (h : A.AlikeF fresh code decl hw u₀ ℓ none A') (free : Option (Nat × Nat)) :
    A.AlikeF fresh code decl hw u₀ ℓ free A' := by
  intro hh hh' hr hr' hv he
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h hh hh' hr hr' hv he
  refine ⟨h1, h2, h3, h4, Or.inl ?_, h6⟩
  rcases h5 with h5 | ⟨q, k, c, m, hf, -⟩
  · exact h5
  · cases hf

/-- The outside lets one private answer `v` arrive at the start and waits from then on. -/
def onceSecret (v : Nat) : Adversary
  | [] => (some (.env (.recv 0 (secretMsg v))),
      ⟨(Step.recv 0 (secretMsg v)).apply emptyStart.ref,
        afterOutside emptyCode (.recv 0 (secretMsg v)) emptyStart.ctl, emptyStart.uarch, emptyStart.timeline⟩)
  | ch :: h => (none, lastState emptyStart (ch :: h))

theorem onceSecret_draw (v : Nat) (h : List Choice) : randomDraw privacyDecl (onceSecret v h).1 = none := by
  cases h <;> rfl

theorem onceSecret_valid (v : Nat) (hv : v < 2 ^ 64) (fresh : Bool) :
    (onceSecret v).ValidF fresh emptyCode privacyDecl plainHw emptyStart := by
  intro h d _ _
  have hw : withDrawF fresh privacyDecl (lastState emptyStart h) (onceSecret v h) d = onceSecret v h := by
    cases fresh with
    | false => rfl
    | true =>
      simp only [withDrawF]
      unfold withDraw
      rw [onceSecret_draw]
  rw [hw]
  cases h with
  | nil => exact Or.inl (CStep.env ⟨rfl, rfl, hv, fun hr _ => (hr rfl).elim⟩ ⟨(fun h => nomatch h), fun _ => rfl⟩)
  | cons ch h => exact Or.inr ⟨rfl, rfl⟩

/-- Two such adversaries decide alike, but for the first answer to question `0` where their answers differ. -/
theorem onceSecret_alike (v w : Nat) (fresh : Bool) (free : Option (Nat × Nat)) (hfree : v = w ∨ free = some (0, 0)) :
    (onceSecret v).AlikeF fresh emptyCode privacyDecl plainHw emptyStart 0 free (onceSecret w) := by
  intro h h' _ _ hview _
  have hlen : h.length = h'.length := by
    have h1 := congrArg (fun p => p.1.length) hview
    simp only [advView, List.length_map] at h1
    exact h1
  cases h with
  | nil =>
    cases h' with
    | nil =>
      refine ⟨rfl, fun x y hx => (by cases hx), rfl, fun _ _ => rfl, ?_, fun x y hx => (by cases hx), rfl,
        fun x y hx => (by cases hx)⟩
      rcases hfree with rfl | hf
      · exact Or.inl rfl
      · exact Or.inr ⟨0, 0, 0, secretMsg v, hf, rfl, rfl, rfl⟩
    | cons ch' h' => cases hlen
  | cons ch h =>
    cases h' with
    | nil => cases hlen
    | cons ch' h' =>
      exact ⟨rfl, fun x y hx => (by cases hx), rfl, fun _ _ => rfl, Or.inl rfl, fun x y hx => (by cases hx), rfl,
        fun x y hx => (by cases hx)⟩

/-- Satisfiable: the premises of the privacy clause over A hold of two adversaries that differ in the first
    answer to a private question. -/
theorem alikeF_pair_erfuellbar :
    ∃ (q : Nat) (A A' : Adversary), (privacyDecl.privacy q).isSome ∧ privacyDecl.random q = [] ∧
      (∀ fresh, A.ValidF fresh emptyCode privacyDecl plainHw emptyStart ∧
        A'.ValidF fresh emptyCode privacyDecl plainHw emptyStart ∧
        A.OncePerAskF fresh privacyDecl emptyStart ∧ A'.OncePerAskF fresh privacyDecl emptyStart ∧
        A.BlindF fresh emptyCode privacyDecl plainHw emptyStart 0 ∧
        A'.BlindF fresh emptyCode privacyDecl plainHw emptyStart 0 ∧
        ∃ k, A.AlikeF fresh emptyCode privacyDecl plainHw emptyStart 0 (some (q, k)) A') ∧ A [] ≠ A' [] := by
  have honce : ∀ v fresh, (onceSecret v).OncePerAskF fresh privacyDecl emptyStart := by
    intro v fresh h c m ws _ hd
    rw [onceSecret_draw] at hd
    cases hd
  refine ⟨0, onceSecret 0, onceSecret 1, rfl, rfl, fun fresh => ⟨onceSecret_valid 0 (Nat.two_pow_pos 64) fresh,
    onceSecret_valid 1 (Nat.one_lt_two_pow (by decide)) fresh, honce 0 fresh, honce 1 fresh,
    onceSecret_alike 0 0 fresh none (Or.inl rfl), onceSecret_alike 1 1 fresh none (Or.inl rfl), 0,
    onceSecret_alike 0 1 fresh _ (Or.inr rfl)⟩, fun h => ?_⟩
  have hp := congrArg (fun ch => answerAt 0 0 (answered [ch])) h
  change (some 0 : Option Nat) = some 1 at hp
  cases hp

end Gabbro.Core.Ref

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- An exception only weakens the relation, as over A. -/
theorem alikeBF_of_none {fresh : Bool} {E : Execution → Prop} {decl : Decl} {shared : Nat → Bool}
    {wall : List (Ctx × Nat) → Nat} {isolated : Nat → Bool} {ℓ : Nat} {dom0 : Ctx → Nat} {A A' : AdversaryB}
    (h : A.AlikeF fresh E decl shared wall isolated ℓ dom0 none A') (free : Option (Nat × Nat)) :
    A.AlikeF fresh E decl shared wall isolated ℓ dom0 free A' := by
  intro hh hh' hr hr' hv he
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h hh hh' hr hr' hv he
  refine ⟨h1, h2, h3, h4, h5, Or.inl ?_, h7, h8, h9⟩
  rcases h6 with h6 | ⟨q, k, c, m, hf, -⟩
  · exact h6
  · cases hf

/-- Two values of one option are equal. -/
theorem eq_of_some {α : Type} {o : Option α} : ∀ p q, o = some p → o = some q → p = q :=
  fun _ _ hp hq => Option.some.inj (hp.symm.trans hq)

/-- Every added event is the same choice as itself, however stale the write it reads from. -/
theorem pickMatchB_self (decl : Decl) (ℓ : Nat) (x : Execution) (a : Option Ev) : PickMatchB decl ℓ x x a a :=
  ⟨rfl, eq_of_some, eq_of_some, rfl, fun _ _ => rfl, eq_of_some,
    fun _ p q hp hq _ => congrArg Prod.snd (eq_of_some p q hp hq), rfl, eq_of_some⟩

/-- Two writes of the word `0` and a read of it from the write at `w`. -/
def staleExec (w : Nat) : Execution :=
  Execution.ofList [shiftWrite, shiftWrite, .access ⟨0, 0, false⟩ ⟨0, .read, 0, .rlx, 7, some w, 0, 0, 0, {}, none,
      none⟩
      none 0]
    (fun _ => 0)

/-- The read of `staleExec`. -/
def staleRead (w : Nat) : Ev := .access ⟨0, 0, false⟩ ⟨0, .read, 0, .rlx, 7, some w, 0, 0, 0, {}, none, none⟩ none 0

/-- Satisfiable and sharp: a read from the newest write is the same choice as itself, a read of the same word from
    the write before it is another choice. -/
theorem pickMatchB_stale_erfuellbar :
    PickMatchB (probDecl []) 0 (staleExec 1) (staleExec 1) (some (staleRead 1)) (some (staleRead 1)) ∧
      ¬ PickMatchB (probDecl []) 0 (staleExec 1) (staleExec 0) (some (staleRead 1)) (some (staleRead 0)) := by
  refine ⟨pickMatchB_self _ _ _ _, fun h => ?_⟩
  have hr : AccessKind.read = .read ∧ (probDecl []).outside 0 = false := ⟨rfl, rfl⟩
  have h1 : staleB (probDecl []) (staleExec 1) (staleRead 1) = [((0, {}), 0)] :=
    staleB_newest hr rfl (Nat.le_refl 2)
  have hu : (staleExec 0).Updates 1 0 := Or.inl (Or.inl ⟨_, _, _, _, rfl, rfl, rfl⟩)
  have hs : (staleExec 0).Survives 1 0 2 := by
    intro k hk
    match k, hk with
    | 0, hk | 1, hk | 2, hk => rcases hk with hk | hk <;> cases hk
    | k + 3, hk => rcases hk with hk | hk <;> cases hk
  obtain ⟨n, h0⟩ : ∃ n, staleB (probDecl []) (staleExec 0) (staleRead 0) = [((0, {}), n + 1)] :=
    staleB_older hr rfl hu (fun _ _ _ _ h => by cases h; rfl) hs Nat.zero_lt_one (Nat.lt_succ_self 1)
  exact absurd (h.2.2.2.2.2.2.1 0 ((0, {}), 0) ((0, {}), n + 1)
    (congrArg (fun L : List ((Nat × Bytes) × Nat) => L[0]?) h1)
    (congrArg (fun L : List ((Nat × Bytes) × Nat) => L[0]?) h0) rfl)
    (Nat.succ_ne_zero n).symm

/-- The answers of `onceExec`: the first carries `v`, every later one `0`. -/
def onceMsg (v i : Nat) : Message := ⟨0, 1, if i = 0 then v else 0⟩

/-- The execution of `n` private answers arriving at context `0`, the first with payload `v`. -/
def onceExec (n v : Nat) : Execution where
  size := n
  event i := if i < n then some (.recv 0 (onceMsg v i)) else none
  po i j := i < j ∧ j < n
  handoff _ _ := False
  domain0 _ := 0
  free i := if i < n then some idleFree else none

/-- The outside lets one more answer arrive, the first with payload `v`. -/
def onceB (v : Nat) : AdversaryB := fun h => onceExec (h.length + 1) v

/-- The execution `x` holds `n` answers of `onceExec` as far as a chain extending it can tell. -/
def OnceShape (v : Nat) (x : Execution) (n : Nat) : Prop :=
  x.size = n ∧ x.domain0 = (fun _ => 0) ∧ (∀ i, i < n → x.event i = some (.recv 0 (onceMsg v i))) ∧
    ∀ i j, i < n → j < n → (x.po i j ↔ i < j) ∧ (x.handoff i j ↔ False)

theorem rndBF_privacy_none (fresh : Bool) (dom0 : Ctx → Nat) (h : List Execution) (x : Execution) :
    rndBF fresh privacyDecl dom0 h x = none := by
  cases fresh with
  | false => rfl
  | true =>
    simp only [rndBF]
    unfold rndB
    split <;> rfl

theorem onceB_reached (v : Nat) (fresh : Bool) {h : List Execution}
    (hr : ReachedBF fresh privacyDecl (fun _ => 0) (onceB v) h) :
    OnceShape v (lastExec (fun _ => 0) h) h.length := by
  induction hr with
  | nil => exact ⟨rfl, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ hi _ => absurd hi (Nat.not_lt_zero _)⟩
  | @step h d _ _ _ =>
    simp only [rndBF_privacy_none, lastExec_snoc, List.length_append, List.length_singleton]
    exact ⟨rfl, rfl, fun _ hi => if_pos hi, fun _ _ _ hj => ⟨⟨fun h => h.1, fun h => ⟨h, hj⟩⟩, Iff.rfl⟩⟩

theorem onceB_free (v : Nat) (fresh : Bool) {h : List Execution}
    (hr : ReachedBF fresh privacyDecl (fun _ => 0) (onceB v) h) :
    ∀ i, i < (lastExec (fun _ => 0) h).size → (lastExec (fun _ => 0) h).free i = some idleFree := by
  cases hr with
  | nil => exact fun i hi => absurd hi (Nat.not_lt_zero _)
  | step d _ _ =>
    simp only [rndBF_privacy_none, lastExec_snoc]
    exact fun _ hi => if_pos hi

theorem onceB_new (v : Nat) (fresh : Bool) {h : List Execution}
    (hr : ReachedBF fresh privacyDecl (fun _ => 0) (onceB v) h) :
    newEvent (fun _ => 0) h (onceB v h) = some (.recv 0 (onceMsg v h.length)) := by
  unfold newEvent
  rw [(onceB_reached v fresh hr).1, if_pos (show h.length < (onceB v h).size from Nat.lt_succ_self _)]
  exact if_pos (Nat.lt_succ_self _)

/-- What each event records: nothing that a chain could tell. -/
theorem onceB_freeLast (v : Nat) (h : List Execution) : (onceB v h).free ((onceB v h).size - 1) = some idleFree :=
  if_pos (Nat.lt_succ_self h.length)

/-- Two such adversaries decide alike, but for the first answer to question `0` where their answers differ. -/
theorem onceB_alike (v w : Nat) (fresh : Bool) (free : Option (Nat × Nat)) (hfree : v = w ∨ free = some (0, 0)) :
    (onceB v).AlikeF fresh (fun _ => True) privacyDecl (fun _ => false) (fun _ => 0) (fun _ => false) 0 (fun _ => 0)
      free (onceB w) := by
  intro h h' hr hr' hview _
  have hlen : h.length = h'.length := by
    have h1 := congrArg List.length hview
    rw [List.length_map, List.length_map] at h1
    exact h1
  have ha := onceB_new v fresh hr
  have hb := onceB_new w fresh hr'
  rw [← hlen] at hb
  dsimp only
  rw [ha, hb]
  refine ⟨rfl, fun p q hp => (by cases hp), fun p q hp => (by cases hp), rfl, fun _ _ => rfl, ?_,
    fun p q hp => (by cases hp), fun i p q hp => no_stale hp,
    (onceB_freeLast v h).trans (onceB_freeLast w h').symm, fun p q hp => (by cases hp)⟩
  rcases hfree with rfl | hf
  · exact Or.inl rfl
  · cases h with
    | nil => exact Or.inr ⟨0, 0, 0, _, hf, rfl, rfl, rfl⟩
    | cons y h => exact Or.inl rfl

theorem onceB_valid (v : Nat) (fresh : Bool) :
    (onceB v).ValidF fresh (fun _ => True) privacyDecl (fun _ => 0) := by
  intro h d hr _
  have hp := onceB_reached v fresh hr
  have hext : ∀ x : Execution, x.size = h.length + 1 → x.domain0 = (fun _ => 0) → x.durRegion = none →
      (∀ i, i < h.length → x.event i = some (.recv 0 (onceMsg v i))) → (∀ i j, x.po i j ↔ i < j ∧ j < h.length + 1) →
      (∀ i j, x.handoff i j ↔ False) → (∀ i, x.free i = if i < h.length + 1 then some idleFree else none) →
      (lastExec (fun _ => 0) h).Extends x ∧ x.size = (lastExec (fun _ => 0) h).size + 1 ∧ True ∧
        (x.free (x.size - 1)).isSome = true ∧ (∀ i, i < (lastExec (fun _ => 0) h).size →
          x.free i = (lastExec (fun _ => 0) h).free i) ∧ ∀ i, x.size ≤ i → x.free i = none := by
    intro x hs hd _ hev hpo hho hfr
    refine ⟨⟨by rw [hp.1, hs]; exact Nat.le_succ _, by rw [hp.2.1, hd], fun i hi => ?_, fun i j hi hj => ?_⟩,
      by rw [hp.1, hs], trivial, by rw [hfr, if_pos (by omega)]; rfl, fun i hi => ?_,
      fun i hi => by rw [hfr, if_neg (by omega)]⟩
    · rw [hp.1] at hi
      rw [hp.2.2.1 i hi, hev i hi]
    · rw [hp.1] at hi hj
      rw [(hp.2.2.2 i j hi hj).1, (hp.2.2.2 i j hi hj).2, hpo, hho]
      exact ⟨⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩, Iff.rfl⟩
    · rw [onceB_free v fresh hr i hi, hfr]
      rw [hp.1] at hi
      exact if_pos (Nat.lt_succ_of_lt hi)
  simp only [pickBF, rndBF_privacy_none]
  exact hext _ rfl rfl rfl (fun i hi => if_pos (Nat.lt_succ_of_lt hi)) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    fun _ => rfl

/-- Satisfiable: the premises of the privacy clause over B hold of two adversaries that differ in the first
    answer to a private question. -/
theorem alikeBF_pair_erfuellbar :
    ∃ (q : Nat) (A A' : AdversaryB), (privacyDecl.privacy q).isSome ∧ privacyDecl.random q = [] ∧
      (∀ fresh, A.ValidF fresh (fun _ => True) privacyDecl (fun _ => 0) ∧
        A'.ValidF fresh (fun _ => True) privacyDecl (fun _ => 0) ∧
        A.OncePerAskF fresh privacyDecl (fun _ => 0) ∧ A'.OncePerAskF fresh privacyDecl (fun _ => 0) ∧
        A.BlindF fresh (fun _ => True) privacyDecl (fun _ => false) (fun _ => 0) (fun _ => false) 0 (fun _ => 0) ∧
        A'.BlindF fresh (fun _ => True) privacyDecl (fun _ => false) (fun _ => 0) (fun _ => false) 0 (fun _ => 0) ∧
        ∃ k, A.AlikeF fresh (fun _ => True) privacyDecl (fun _ => false) (fun _ => 0) (fun _ => false) 0 (fun _ => 0)
          (some (q, k)) A') ∧ A [] ≠ A' [] := by
  have honce : ∀ v fresh, (onceB v).OncePerAskF fresh privacyDecl (fun _ => 0) :=
    fun v fresh _ c m _ _ hrand => (hrand rfl).elim
  refine ⟨0, onceB 0, onceB 1, rfl, rfl, fun fresh => ⟨onceB_valid 0 fresh, onceB_valid 1 fresh, honce 0 fresh,
    honce 1 fresh, onceB_alike 0 0 fresh none (Or.inl rfl), onceB_alike 1 1 fresh none (Or.inl rfl), 0,
    onceB_alike 0 1 fresh _ (Or.inr rfl)⟩, fun h => ?_⟩
  have hp := congrArg (fun x => Gabbro.Core.Ref.answerAt 0 0 x.answered) h
  change (some 0 : Option Nat) = some 1 at hp
  cases hp

end Gabbro.Core.Axiomatic

namespace Gabbro.Core.S

/-- An exception only weakens the relation, as over A. -/
theorem alikeSF_of_none {img : SImage} {os : Os} {hw : SHw} {ℓ : Nat} {A A' : SAdversary}
    (h : AlikeSF img os hw ℓ none A A') (free : Option (Nat × Nat)) : AlikeSF img os hw ℓ free A A' := by
  intro hh hh' hr hr' hv ho hs he
  obtain ⟨h1, hu, h2⟩ := h hh hh' hr hr' hv ho hs he
  refine ⟨h1, hu, Or.inl ?_⟩
  rcases h2 with h2 | ⟨q, j, k, n, args, r, ps, hf, -⟩
  · exact h2
  · cases hf

/-- A step that leaves nothing undefined and is no transient run agrees with every other there. -/
theorem sameUndef_nil {img : SImage} {a b : SChoice} (h : undefS img a = [])
    (hs : ∀ k sc o, a.1 ≠ some (.spec k sc o)) : SameUndef img a b := by
  refine ⟨fun i p q h1 => ?_, fun k _ sc _ o _ h1 _ => (hs k sc o h1).elim⟩
  rw [h, List.getElem?_nil] at h1
  cases h1

/-- The host answers the first call with `r` and waits from then on. -/
def onceS (os : Os) (n : Nat) (args : List Nat) (r : Nat) : SAdversary
  | [] => (some (.call 0 n args r []), SState.start os)
  | ch :: h => (none, lastS os (ch :: h))

/-- Satisfiable: where a call asks a private question whose label does not flow to `ℓ`, two adversaries that differ
    in the first answer to it decide alike but for that answer, and each decides alike with itself. -/
theorem alikeSF_pair_erfuellbar (img : SImage) (os : Os) (hw : SHw) (ℓ q n : Nat) (args : List Nat)
    (hin : img.io.input n args = some q) (hlab : ¬ img.decl.qlabel q &&& ℓ = img.decl.qlabel q) :
    ∃ A A' : SAdversary, AlikeSF img os hw ℓ none A A ∧ AlikeSF img os hw ℓ none A' A' ∧
      (∃ j, AlikeSF img os hw ℓ (some (q, j)) A A') ∧ A [] ≠ A' [] := by
  have hview : ∀ r, viewS img ℓ (some (.call 0 n args r [])) = some (.call 0 0 [q] 0 []) := by
    intro r
    simp only [viewS, hin, hlab, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, decide_false,
      Option.toList_some, List.map_nil]
  have hall : ∀ r r' (free : Option (Nat × Nat)), r = r' ∨ free = some (q, 0) →
      AlikeSF img os hw ℓ free (onceS os n args r) (onceS os n args r') := by
    intro r r' free hfree h h' _ _ hv _ _ _
    have hlen : h.length = h'.length := by
      have h1 := congrArg List.length hv
      rw [List.length_map, List.length_map] at h1
      exact h1
    cases h with
    | nil =>
      cases h' with
      | nil =>
        refine ⟨(hview r).trans (hview r').symm, fun _ => sameUndef_nil rfl (fun _ _ _ h => by cases h), ?_⟩
        rcases hfree with rfl | hf
        · exact Or.inl rfl
        · exact Or.inr ⟨q, 0, 0, n, args, r, [], hf, rfl, rfl, hin⟩
      | cons ch' h' => cases hlen
    | cons ch h =>
      cases h' with
      | nil => cases hlen
      | cons ch' h' => exact ⟨rfl, fun _ => sameUndef_nil rfl (fun _ _ _ h => by cases h), Or.inl rfl⟩
  refine ⟨onceS os n args 0, onceS os n args 1, hall 0 0 _ (Or.inl rfl), hall 1 1 _ (Or.inl rfl),
    ⟨0, hall 0 1 _ (Or.inr rfl)⟩, fun h => ?_⟩
  have h1 : some (SEv.call 0 n args 0 []) = some (SEv.call 0 n args 1 []) := congrArg Prod.fst h
  injection h1 with h1
  injection h1 with _ _ _ h1
  cases h1

end Gabbro.Core.S
