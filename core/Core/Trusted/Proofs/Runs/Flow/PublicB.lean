module

public import Core.Trusted.Proofs.Runs.Flow.SameChoiceB
public import Core.Trusted.Goal.Legs2

/-
  Where all data is public, two valid adversaries of B that show the same choices make the same steps, so they give
  every observation the same probability (`probNoninterferentB_public`, and `CodeModel.probSecureB_public` for the
  executions and the observer of the goal), as on A and S.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {E : Execution → Prop} {code : Code} {hw : Hw} {decl : Decl} {device : Ctx → Bool} {clearance : Ctx → Nat}
  {dom0 : Ctx → Nat} {t0 : Ctx → TCtl} {img ua0 : Nat → Nat} {dur : Option (Nat × Nat)} {ℓ : Nat} {fresh : Bool}

/-- `E` holds executions of one program from one start, in none of which a context is started twice in one start. -/
structure ProgramB (E : Execution → Prop) (code : Code) (hw : Hw) (decl : Decl) (device : Ctx → Bool)
    (clearance : Ctx → Nat) (dom0 : Ctx → Nat) (t0 : Ctx → TCtl) (img ua0 : Nat → Nat) (dur : Option (Nat × Nat)) :
    Prop where
  exec : ∀ x, E x → ExecutionOfFrom code hw decl.outside device clearance dom0 t0 img ua0 x
  region : ∀ x, E x → x.durRegion = dur
  spawns : ∀ x, E x → x.SpawnsOnce

/-- All data is public at `ℓ` in the executions `E`: what each adds last is (`Ev.PublicAt`). -/
def AllPublicB (E : Execution → Prop) (decl : Decl) (ℓ : Nat) : Prop :=
  ∀ x, E x → ∀ e, x.event (x.size - 1) = some e → e.PublicAt decl ℓ x

theorem lastExec_append (h : List Execution) (x : Execution) : lastExec dom0 (h ++ [x]) = x := by
  simp only [lastExec, List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.getD_some]

/-- A draw changes the last event only. -/
theorem pickBF_fields (A : AdversaryB) (h : List Execution) (d : Nat) :
    (pickBF fresh decl dom0 A h d).size = (A h).size ∧ (pickBF fresh decl dom0 A h d).free = (A h).free := by
  unfold pickBF
  split
  · cases fresh with
    | false => exact ⟨rfl, rfl⟩
    | true =>
      show (fillB dom0 h (A h) d).size = _ ∧ (fillB dom0 h (A h) d).free = _
      unfold fillB
      split <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem AdversaryB.ValidF.recorded {A : AdversaryB} (hA : A.ValidF fresh E decl dom0) {h : List Execution}
    (hr : ReachedBF fresh decl dom0 A h) :
    ∀ k, k < (lastExec dom0 h).size → ((lastExec dom0 h).free k).isSome = true := by
  induction hr with
  | nil => exact fun k hk => (Nat.not_lt_zero k hk).elim
  | @step h d hd hr ih =>
    obtain ⟨-, h1, -, h2, h3, -⟩ := hA h d hr hd
    intro k hk
    rw [lastExec_append] at hk ⊢
    change k < (pickBF fresh decl dom0 A h d).size at hk
    change ((pickBF fresh decl dom0 A h d).free k).isSome = true
    rw [h1] at hk
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk | rfl
    · rw [h3 k hk]; exact ih k hk
    · rw [h1] at h2; exact h2

/-- The executions two valid adversaries go on to from one chain, where they record the same. -/
theorem ProgramB.split (P : ProgramB E code hw decl device clearance dom0 t0 img ua0 dur) {A A' : AdversaryB}
    (hA : A.ValidF fresh E decl dom0) (hA' : A'.ValidF fresh E decl dom0) {h : List Execution}
    (hr : ReachedBF fresh decl dom0 A h) (hr' : ReachedBF fresh decl dom0 A' h)
    (hf : (A h).free ((A h).size - 1) = (A' h).free ((A' h).size - 1)) {d d' : Nat}
    (hd : Drawable (rndBF fresh decl dom0 h (A h)) d) (hd' : Drawable (rndBF fresh decl dom0 h (A' h)) d') :
    Split code hw decl device clearance dom0 t0 img ua0 (lastExec dom0 h) (pickBF fresh decl dom0 A h d)
      (pickBF fresh decl dom0 A' h d') ∧
      ∀ k, (pickBF fresh decl dom0 A' h d').free k = (pickBF fresh decl dom0 A h d).free k := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hA h d hr hd
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hA' h d' hr' hd'
  have hn : (pickBF fresh decl dom0 A' h d').free (lastExec dom0 h).size =
      (pickBF fresh decl dom0 A h d).free (lastExec dom0 h).size := by
    have k1 : (A h).size - 1 = (lastExec dom0 h).size := by
      rw [← (pickBF_fields A h d).1, a2]; rfl
    have k2 : (A' h).size - 1 = (lastExec dom0 h).size := by
      rw [← (pickBF_fields A' h d').1, b2]; rfl
    rw [(pickBF_fields A h d).2, (pickBF_fields A' h d').2]
    rw [k1, k2] at hf
    exact hf.symm
  have hle : ∀ k, k ≤ (lastExec dom0 h).size → (pickBF fresh decl dom0 A' h d').free k =
      (pickBF fresh decl dom0 A h d).free k := fun k hk => by
    rcases Nat.lt_or_eq_of_le hk with hk | rfl
    · rw [a5 k hk, b5 k hk]
    · exact hn
  refine ⟨⟨P.exec _ a3, P.exec _ b3, (P.region _ b3).trans (P.region _ a3).symm, a1, b1, a2, b2, P.spawns _ a3,
    P.spawns _ b3, hle, fun k hk => ?_⟩, fun k => ?_⟩
  · rcases Nat.lt_or_eq_of_le hk with hk | rfl
    · rw [a5 k hk]; exact hA.recorded hr k hk
    · rw [a2] at a4; exact a4
  · rcases Nat.lt_or_ge (lastExec dom0 h).size k with hk | hk
    · rw [a6 k (by rw [a2]; exact hk), b6 k (by rw [b2]; exact hk)]
    · exact hle k hk

/-- What is drawn is an answer to a random question. -/
theorem rndBF_some {h : List Execution} {x : Execution} {ws : List Nat} (hw : rndBF fresh decl dom0 h x = some ws) :
    fresh = true ∧ ∃ c m, newEvent dom0 h x = some (.recv c m) ∧ decl.random m.qid ≠ [] ∧ ws = decl.random m.qid := by
  cases fresh with
  | false => cases hw
  | true =>
    refine ⟨rfl, ?_⟩
    simp only [rndBF] at hw
    unfold rndB at hw
    split at hw
    · rename_i c m hm
      split at hw
      · cases hw
      · cases hw; exact ⟨c, m, hm, ‹_›, rfl⟩
    · cases hw

/-- An answer one side brings is one of the same context, question and label on the other. -/
theorem recv_of_match {x y : Execution} {b : Option Ev} {c : Ctx} {m : Message}
    (h : PickMatchB decl ℓ x y (some (.recv c m)) b) :
    ∃ m', b = some (.recv c m') ∧ ∀ d, { m with payload := d } = { m' with payload := d } := by
  obtain ⟨h1, -, -, -, h5, -⟩ := h
  have hn : progCtx decl (.recv c m) = none := by
    rw [progCtx, programEv]
    show (if (!decl.outside c && false) = true then _ else _) = _
    rw [Bool.and_false]
    rfl
  have h5 := h5 hn rfl
  have hp : ∃ p, pickB decl ℓ x (.recv c m) = .recv c { m with payload := p } := by
    by_cases hf : Flows m.label ℓ
    · exact ⟨m.payload, if_pos hf⟩
    · exact ⟨0, if_neg hf⟩
  obtain ⟨p, hp⟩ := hp
  cases b with
  | none => cases h5
  | some e =>
    obtain ⟨m', rfl, h6⟩ := pickB_recv (e := e) (y := y) (ℓ := ℓ) (h1.symm.trans hn)
      ((Option.some.inj h5).symm.trans hp)
    exact ⟨m', rfl, h6⟩

theorem PickMatchB.symm {x y : Execution} {a b : Option Ev} (h : PickMatchB decl ℓ x y a b) :
    PickMatchB decl ℓ y x b a := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨h1.symm, fun p q hp hq => (h2 q p hq hp).symm, fun p q hp hq => (h3 q p hq hp).symm, h4.symm,
    fun k1 k2 => (h5 (h1.trans k1) (h4.trans k2)).symm, fun p q hp hq => (h6 q p hq hp).symm,
    fun i p q hp hq hpq => (h7 i q p hq hp hpq.symm).symm, h8.symm, fun p q hp hq => (h9 q p hq hp).symm⟩

/-- Two valid adversaries that make the same picks at `ℓ` on a chain, all of whose data is public there, take the same
    step. -/
theorem AdversaryB.sameStep (P : ProgramB E code hw decl device clearance dom0 t0 img ua0 dur)
    (hst : hw.stableHw = true) (hz : hw.zeroesFresh = true) (hpub : AllPublicB E decl ℓ) {A A' : AdversaryB}
    (hA : A.ValidF fresh E decl dom0) (hA' : A'.ValidF fresh E decl dom0) {h : List Execution}
    (hr : ReachedBF fresh decl dom0 A h) (hr' : ReachedBF fresh decl dom0 A' h)
    (hp : PickMatchB decl ℓ (A h) (A' h) (newEvent dom0 h (A h)) (newEvent dom0 h (A' h)))
    (ht : ∀ p q, (newEvent dom0 h (A h)).bind Ev.told = some p → (newEvent dom0 h (A' h)).bind Ev.told = some q → p =
        q) :
    SameStepG (rndBF fresh decl dom0) (fillBF fresh dom0) A A' h := by
  have hf := hp.2.2.2.2.2.2.2.1
  have other : ∀ {B B' : AdversaryB} {ws}, PickMatchB decl ℓ (B h) (B' h) (newEvent dom0 h (B h))
      (newEvent dom0 h (B' h)) → rndBF fresh decl dom0 h (B h) = some ws →
      rndBF fresh decl dom0 h (B' h) = some ws ∧ fresh = true ∧ ∃ c m m', newEvent dom0 h (B h) = some (.recv c m) ∧
        newEvent dom0 h (B' h) = some (.recv c m') ∧ ∀ d, { m with payload := d } = { m' with payload := d } := by
    intro B B' ws hp hw
    obtain ⟨rfl, c, m, h1, h2, rfl⟩ := rndBF_some hw
    rw [h1] at hp
    obtain ⟨m', h3, h4⟩ := recv_of_match hp
    refine ⟨?_, rfl, c, m, m', h1, h3, h4⟩
    have hq : m.qid = m'.qid := (congrArg Message.qid (h4 0) :)
    simp only [rndBF]
    unfold rndB
    rw [h3]
    show (if decl.random m'.qid = [] then none else some (decl.random m'.qid)) = _
    rw [← hq]
    exact if_neg h2
  cases hw₀ : rndBF fresh decl dom0 h (A h) with
  | some ws =>
    obtain ⟨hw₁, rfl, c, m, m', h1, h2, h3⟩ := other hp hw₀
    refine ⟨hw₀.trans hw₁.symm, fun h => (by cases hw₀.symm.trans h), fun d hd _ => ?_⟩
    have hd' : Drawable (rndBF true decl dom0 h (A' h)) d := by rw [hw₁, ← hw₀]; exact hd
    obtain ⟨S, hfr⟩ := P.split hA hA' hr hr' hf hd hd'
    have k1 : pickBF true decl dom0 A h d = fillBF true dom0 h (A h) d := by unfold pickBF; rw [hw₀]
    have k2 : pickBF true decl dom0 A' h d = fillBF true dom0 h (A' h) d := by unfold pickBF; rw [hw₁]
    rw [← k1, ← k2]
    refine S.forks.same S.sx S.sy ?_ hfr
    have ev : ∀ {B : AdversaryB} {m}, pickBF true decl dom0 B h d = fillBF true dom0 h (B h) d →
        (pickBF true decl dom0 B h d).size = (lastExec dom0 h).size + 1 → newEvent dom0 h (B h) = some (.recv c m) →
        (pickBF true decl dom0 B h d).event (lastExec dom0 h).size = some (.recv c { m with payload := d }) := by
      intro B m k hs hn
      have hs' : (lastExec dom0 h).size = (B h).size - 1 := by
        rw [← (pickBF_fields (fresh := true) (decl := decl) (dom0 := dom0) B h d).1, hs]; rfl
      rw [k]
      show (fillB dom0 h (B h) d).event _ = _
      unfold fillB
      rw [hn]
      exact if_pos hs'
    rw [ev k1 S.sx h1, ev k2 S.sy h2, h3 d]
  | none =>
    have hw₁ : rndBF fresh decl dom0 h (A' h) = none := by
      cases hw₁ : rndBF fresh decl dom0 h (A' h) with
      | none => rfl
      | some ws => cases hw₀.symm.trans (other hp.symm hw₁).1
    refine ⟨hw₀.trans hw₁.symm, fun _ => ?_, fun d _ h => (h hw₀).elim⟩
    have hd : Drawable (rndBF fresh decl dom0 h (A h)) 0 := by rw [hw₀]; exact nofun
    have hd' : Drawable (rndBF fresh decl dom0 h (A' h)) 0 := by rw [hw₁]; exact nofun
    obtain ⟨S, hfr⟩ := P.split hA hA' hr hr' hf hd hd'
    have x3 := (hA h 0 hr hd).2.2.1
    have y3 := (hA' h 0 hr' hd').2.2.1
    have k1 : pickBF fresh decl dom0 A h 0 = A h := by unfold pickBF; rw [hw₀]
    have k2 : pickBF fresh decl dom0 A' h 0 = A' h := by unfold pickBF; rw [hw₁]
    rw [k1] at S hfr x3
    rw [k2] at S hfr y3
    obtain ⟨e, he⟩ := S.event_last
    obtain ⟨e', he'⟩ := S.symm.event_last
    have nw : ∀ {x : Execution} {e : Ev}, x.size = (lastExec dom0 h).size + 1 → x.event (lastExec dom0 h).size = some
        e →
        newEvent dom0 h x = some e ∧ x.event (x.size - 1) = some e := by
      intro x e hs he
      have hs' : x.size - 1 = (lastExec dom0 h).size := by rw [hs]; rfl
      refine ⟨?_, by rw [hs']; exact he⟩
      unfold newEvent
      rw [if_pos (by rw [hs]; exact Nat.lt_succ_self _), hs']
      exact he
    obtain ⟨n1, l1⟩ := nw S.sx he
    obtain ⟨n2, l2⟩ := nw S.sy he'
    rw [n1, n2] at hp ht
    have := S.last hst hz he he' hp ht (hpub _ x3 _ l1) (hpub _ y3 _ l2)
    exact S.forks.same S.sx S.sy (by rw [he, he', this]) hfr

/-- An event looks like itself. -/
theorem PickMatchB.same {ℓ : Nat} (x : Execution) (a : Option Ev) : PickMatchB decl ℓ x x a a :=
  ⟨rfl, fun _ _ h h' => Option.some.inj (h.symm.trans h'), fun _ _ h h' => Option.some.inj (h.symm.trans h'), rfl,
    fun _ _ => rfl, fun _ _ h h' => Option.some.inj (h.symm.trans h'),
    fun _ _ _ h h' _ => congrArg Prod.snd (Option.some.inj (h.symm.trans h')), rfl,
    fun _ _ h h' => Option.some.inj (h.symm.trans h')⟩

theorem SamePicksB.same {ℓ : Nat} (h : List Execution) : SamePicksB decl dom0 ℓ h h :=
  ⟨rfl, fun k x x' h1 h2 => by cases h1.symm.trans h2; exact PickMatchB.same x _⟩

/-- Where all data is public at `ℓ`, no two adversaries of B that make the same choices there tell anything apart,
    whatever is observed: every choice that is not a secret payload is shown, so the two take the same steps. -/
theorem probNoninterferentB_public {Obs : Type} (P : ProgramB E code hw decl device clearance dom0 t0 img ua0 dur)
    (hst : hw.stableHw = true) (hz : hw.zeroesFresh = true) (hpub : AllPublicB E decl ℓ)
    (hpos : ∀ q ws, decl.random q = ws → ws ≠ [] → 0 < ws.sum) (obs : List Execution → Obs) (fresh : Bool) :
    ProbNoninterferentB E decl dom0 ℓ obs fresh := by
  refine ⟨hpos, fun A A' hA hA' _ _ _ _ hs k T => ?_⟩
  refine expOfG_same (fun h hr hr' => ?_) _ k .nil
  obtain ⟨h1, h2⟩ := hs h h hr hr' rfl (SamePicksB.same h)
  exact AdversaryB.sameStep P hst hz hpub hA hA' hr hr' h1 h2

/-- The premise is satisfiable: every answer has the label zero and no context is of the outside. -/
theorem allPublicB_erfuellbar (ℓ : Nat) (hq : ∀ x, E x → ∀ i c m, x.event i = some (.recv c m) → m.label = 0)
    (ho : ∀ c, decl.outside c = false) : AllPublicB E decl ℓ := by
  refine fun x hx e he => ⟨fun c m h => ?_, fun h v a d _ h => nomatch (ho _).symm.trans h⟩
  subst h
  rw [hq x hx _ _ _ he]
  exact Nat.zero_and _

end Gabbro.Core.Axiomatic

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref Gabbro.Core.Axiomatic

variable {t0 : Ctx → TCtl} {img ua0 : Nat → Nat} {ℓ : Nat}

/-- The executions of program `p` from a start are ones of one program, where no context is started twice in one
    start. -/
theorem CodeModel.programB (M : CodeModel) {p : String} {h : Hw}
    (hs : ∀ x, M.execsBFrom p h t0 img ua0 x → x.SpawnsOnce) :
    ProgramB (M.execsBFrom p h t0 img ua0) (M.code p) h (M.decl p) (M.decl p).device (M.decl p).clearance (M.initDom p)
      t0 img ua0 (durableOfText p) where
  exec _ hx := hx.1
  region _ hx := hx.2.1
  spawns := hs

/-- The secrecy leg in probability of the goal over B, from any start, where all data of the program is public at `ℓ`:
    its executions and its observer. -/
theorem CodeModel.probSecureB_public (M : CodeModel) {p : String} {h : Hw} (hst : h.stableHw = true)
    (hz : h.zeroesFresh = true) (hs : ∀ x, M.execsBFrom p h t0 img ua0 x → x.SpawnsOnce)
    (hpub : AllPublicB (M.execsBFrom p h t0 img ua0) (M.decl p) ℓ)
    (hpos : ∀ q ws, (M.decl p).random q = ws → ws ≠ [] → 0 < ws.sum) :
    ProbNoninterferentB (M.execsBFrom p h t0 img ua0) (M.decl p) (M.initDom p) ℓ
      (M.lowObsBFrom p h ℓ (M.execsBFrom p h t0 img ua0)) h.freshRandom :=
  probNoninterferentB_public (M.programB hs) hst hz hpub hpos _ _

end Gabbro.Core.Goal
