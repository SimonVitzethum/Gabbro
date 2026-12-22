module

public import Core.Trusted.Proofs.Code.ComposeNonVacuous

/-
  The clean cuts of a link on A (`CleanCut`) and the complete sessions (`SessionDone`): without any crash the session
  clause of `SystemKept` speaks of the whole trace of every link; clean cuts exist after crashes of both ends and a
  complete session occurs; a cut across which an end was spoken with after its crash, and a session that stands in the
  middle, are none.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The start of a system run is a clean cut of every link. -/
theorem cleanCut_start (l : Link) {state : Nat → (Nat → CSys) × Buffer} (label : Nat → Nat → Option CEv)
    (h : (state 0).2 = []) : CleanCut l state label 0 := by
  intro e _
  refine ⟨fun x hx => ?_, 0, Nat.le_refl 0, Or.inl rfl, fun s' _ h0 => absurd h0 (Nat.not_lt_zero s')⟩
  rw [h] at hx
  cases hx

/-- As long as no end of an authentic link crashes, the messages of the whole run up to there walk its session. -/
theorem systemKept_noCrash {codes : Nat → Code} {decls : Nat → Decl} {hws : Nat → Hw} {n : Nat} {w : Wiring}
    {u₀ : Nat → CSys} (h : SystemKept codes decls hws n w u₀) {state : Nat → (Nat → CSys) × Buffer}
    {label : Nat → Nat → Option CEv} (h0 : state 0 = (u₀, []))
    (hs : ∀ t, SysStep codes decls hws n w (state t) (label t) (state (t + 1))) {l : Link} (hl : l ∈ w)
    (ha : (hws l.a).authenticLink = true) (hb : (hws l.b).authenticLink = true) {q : Nat}
    {ts : List (Nat × Bool × Nat × Nat)} (hse : (decls l.a).session l.ch₁ = some (q, false, ts)) {t : Nat}
    (hc : ∀ s, s < t → ¬ CrashLabel (label s l.a) ∧ ¬ CrashLabel (label s l.b)) :
    (walksSession ts 0 (linkTrace l label t)).isSome :=
  (h state label h0 hs).2.1 l hl ha hb q ts 0 t hse (Nat.zero_le t) (cleanCut_start l label (by rw [h0]))
    fun s _ hst => hc s hst

/-- The link of the examples: channel, question and context `0` at both ends. -/
def cutLink : Link := ⟨0, 1, 0, 0, 0, 0, 0, 0⟩

/-- A send of question `0` on channel `0`. -/
def cutSend : Option CEv := some (.act 0 (some (.send 0 ⟨0, 0, 0⟩ 0 false none)) true 0 0 0 false)

/-- Both ends crash, then program `0` asks and program `1` answers. -/
def roundLabel (t k : Nat) : Option CEv :=
  if t = 0 ∧ k = 0 then some (.env .crash) else if t = 1 ∧ k = 1 then some (.env .crash)
  else if t = 2 ∧ k = 0 then cutSend else if t = 3 ∧ k = 1 then cutSend else none

/-- Declarations of the endless session "ask, answer" on channel `0`. -/
def loopDecl (side : Bool) : Decl :=
  { probDecl [] with session := fun ch => if ch = 0 then some (0, side, [(0, false, 0, 1), (1, true, 0, 0)]) else none }

theorem roundLabel_late {t : Nat} (ht : 4 ≤ t) (k : Nat) : roundLabel t k = none := by
  unfold roundLabel
  rw [if_neg (fun h => by omega), if_neg (fun h => by omega), if_neg (fun h => by omega), if_neg (fun h => by omega)]

theorem roundTrace_late (n : Nat) : linkTrace cutLink roundLabel (4 + n) = [(false, 0), (true, 0)] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change linkTrace cutLink roundLabel (4 + n) ++ linkStep cutLink (roundLabel (4 + n)) = _
    rw [ih, show roundLabel (4 + n) = fun _ => none from funext (roundLabel_late (by omega))]
    rfl

/-- Satisfiable: a point after crashes of both ends, with nothing sent or received since, is a clean cut. -/
theorem cleanCut_bothCrash_erfuellbar (u : Nat → CSys) : CleanCut cutLink (fun _ => (u, [])) roundLabel 2 := by
  intro e he
  refine ⟨fun x hx => absurd hx List.not_mem_nil, ?_⟩
  simp only [cutLink, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl
  · refine ⟨0, by omega, Or.inl rfl, fun s' _ hs' => ?_⟩
    have h01 : s' = 0 ∨ s' = 1 := by omega
    rcases h01 with rfl | rfl
    · exact ⟨rfl, fun m hm => by cases hm⟩
    · exact ⟨rfl, fun m hm => by cases hm⟩
  · refine ⟨1, by omega, Or.inr (Or.inl rfl), fun s' h1 hs' => ?_⟩
    obtain rfl : s' = 1 := by omega
    exact ⟨rfl, fun m hm => by cases hm⟩

/-- Satisfiable: after the crashes of both ends one round of the session is made, and it is complete. -/
theorem sessionDone_erfuellbar (u : Nat → CSys) :
    SessionDone (fun k => loopDecl (k == 1)) cutLink (fun _ => (u, [])) roundLabel := by
  refine ⟨0, [(0, false, 0, 1), (1, true, 0, 0)], 4, rfl, fun t ht => ⟨2, by omega, cleanCut_bothCrash_erfuellbar u,
    fun t' h2 _ hcut => ?_, ?_⟩⟩
  · obtain ⟨-, s, -, hs, hq⟩ := hcut (0, 0, 0) List.mem_cons_self
    have h0 : s = 0 := by
      rcases hs with hs | hs | hs
      · exact hs
      · by_contra h0
        change roundLabel s 0 = some (.env .crash) at hs
        unfold roundLabel at hs
        rw [if_neg (fun h => h0 h.1), if_neg (fun h => absurd h.2 (by decide))] at hs
        split at hs
        · cases hs
        · rw [if_neg (fun h => absurd h.2 (by decide))] at hs
          cases hs
      · by_contra h0
        change roundLabel s 0 = some (.env .crashWarm) at hs
        unfold roundLabel at hs
        rw [if_neg (fun h => h0 h.1), if_neg (fun h => absurd h.2 (by decide))] at hs
        split at hs
        · cases hs
        · rw [if_neg (fun h => absurd h.2 (by decide))] at hs
          cases hs
    have h2' := (hq 2 (by omega) h2).1
    cases (show [(false, 0)] = ([] : List (Bool × Nat)) from h2')
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
    unfold linkStretch
    rw [roundTrace_late]
    rfl

/-- Program `1` crashes, the old program `0` sends to it, the message arrives, and program `0` crashes. -/
def staleLabel (t k : Nat) : Option CEv :=
  if t = 0 ∧ k = 1 then some (.env .crash) else if t = 1 ∧ k = 0 then cutSend
  else if t = 2 ∧ k = 1 then some (.env (.recv 0 ⟨0, 0, 0⟩)) else if t = 3 ∧ k = 0 then some (.env .crash) else none

/-- A point after crashes of both ends is no clean cut when an end was spoken with since its own crash, and the answer
    program `1` owes there would not walk the session from its start. -/
theorem cleanCut_stale_refutable (u : Nat → CSys) : ¬ CleanCut cutLink (fun _ => (u, [])) staleLabel 4 ∧
    walksSession [(0, false, 0, 1), (1, true, 0, 0)] 0 [(true, 0)] = none := by
  refine ⟨fun hcut => ?_, rfl⟩
  obtain ⟨-, s, -, hs, hq⟩ := hcut (1, 0, 0) (List.mem_cons_of_mem _ List.mem_cons_self)
  have h2 : s ≤ 2 := by
    rcases hs with hs | hs
    · omega
    · by_contra h2
      have hne : staleLabel s 1 = none := by
        unfold staleLabel
        rw [if_neg (fun h => by omega), if_neg (fun h => by omega), if_neg (fun h => by omega),
          if_neg (fun h => absurd h.2 (by decide))]
      change CrashLabel (staleLabel s 1) at hs
      rw [hne] at hs
      rcases hs with hs | hs <;> cases hs
  exact (hq 2 h2 (by omega)).2 ⟨0, 0, 0⟩ rfl rfl

/-- Program `0` asks once and nothing else happens. -/
def askedLabel (t k : Nat) : Option CEv := if t = 0 ∧ k = 0 then cutSend else none

theorem askedTrace (n : Nat) : linkTrace cutLink askedLabel (n + 1) = [(false, 0)] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change linkTrace cutLink askedLabel (n + 1) ++ linkStep cutLink (askedLabel (n + 1)) = _
    have h : askedLabel (n + 1) = fun _ => none := funext fun k => if_neg fun h => by omega
    rw [ih, h]
    rfl

/-- A session whose question was never answered is not complete: waiting for ever in its middle is not excused. -/
theorem sessionDone_midway_refutable (u : Nat → CSys) :
    ¬ SessionDone (fun k => loopDecl (k == 1)) cutLink (fun _ => (u, [])) askedLabel := by
  rintro ⟨q, ts, t₁, hse, h⟩
  have hts : ts = [(0, false, 0, 1), (1, true, 0, 0)] := by
    change some (0, false, [(0, false, 0, 1), (1, true, 0, 0)]) = some (q, false, ts) at hse
    cases hse
    rfl
  subst hts
  obtain ⟨t0, -, hcut, -, hw⟩ := h (t₁ + 1) (Nat.le_succ t₁)
  obtain ⟨-, s, -, hs, hq⟩ := hcut (0, 0, 0) List.mem_cons_self
  have h0 : s = 0 := by
    rcases hs with hs | hs
    · exact hs
    · by_contra h0
      have hne : askedLabel s 0 = none := if_neg fun h => h0 h.1
      change CrashLabel (askedLabel s 0) at hs
      rw [hne] at hs
      rcases hs with hs | hs <;> cases hs
  have ht0 : t0 = 0 := by
    by_contra ht0
    have h1 := (hq 0 (by omega) (by omega)).1
    cases (show [(false, 0)] = ([] : List (Bool × Nat)) from h1)
  subst ht0
  unfold linkStretch at hw
  rw [askedTrace] at hw
  cases (show some 1 = some 0 from hw)

end Gabbro.Core.Ref
