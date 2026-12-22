module

public import Core.Trusted.Platform.S.System
public import Core.Trusted.Proofs.Platform.S.SatisfiableSteps

/-
  The clean cuts of a link on S (`CleanCut`) and the complete sessions (`SessionDone`): without any crash the session
  clause of `SystemKept` speaks of everything each end sees; a complete session occurs; a cut a delivered message
  crosses is none.
-/

@[expose] public section

namespace Gabbro.Core.S

/-- The two starts are a clean cut of every link: nothing lies before them. -/
theorem cleanCut_zero (imgs : Nat → SImage) (trs : Nat → STrace) (dlv : Nat → Nat → Option Nat)
    (e : Nat × Nat × Nat × Nat) : CleanCut imgs trs dlv e 0 0 :=
  ⟨Or.inl rfl, Or.inl rfl, fun i' j' _ =>
    ⟨fun h => absurd h (Nat.not_lt_zero i'), fun h => absurd h (Nat.not_lt_zero j')⟩⟩

/-- Where neither end of an authentic link crashes, everything an end sees on it up to any step walks its session. -/
theorem systemKept_noCrash {imgs : Nat → SImage} {oss : Nat → Os} {hws : Nat → SHw} {n : Nat} {w : List SLink}
    (h : SystemKept imgs oss hws n w) (hd : ∀ l ∈ w, DualLink imgs l) (hu : SourceUnique w) {trs : Nat → STrace}
    {dlv : Nat → Nat → Option Nat} (hr : SysRun imgs oss hws n w trs dlv) {l : SLink} (hl : l ∈ w)
    (ha : (hws l.a).authenticLink = true) (hb : (hws l.b).authenticLink = true) {e : Nat × Nat × Nat × Nat}
    (he : e ∈ l.ends) {q : Nat} {side : Bool} {ts : List (Nat × Bool × Nat × Nat)}
    (hse : (imgs e.1).decl.session e.2.1 = some (q, side, ts)) (h1 : ∀ i, crashAt (trs e.1) i = false)
    (h2 : ∀ i, crashAt (trs e.2.2.1) i = false) (m : Nat) :
    ∃ z, SessionWalks ts 0 (endStretch imgs trs dlv e side 0 m) z :=
  (h.1 ⟨hd, hu⟩ trs dlv hr).1 l hl ha hb e he q side ts hse 0 0 m (cleanCut_zero imgs trs dlv e)
    fun m' _ => ⟨fun _ => h1 m', fun _ c _ _ _ _ => h2 c⟩

/-- An image whose call `1` sends on channel `7` and whose call `2` asks on it, with the session "ask, answer". -/
def askImg (side : Bool) : SImage :=
  { witImg with
    decl := { witImg.decl with
      session := fun ch => if ch = 7 then some (7, side, [(0, false, 0, 1), (1, true, 0, 0)]) else none }
    io := { witImg.io with
      output := fun n _ => if n = 1 then some (7, 0, 0) else none,
      input := fun n _ => if n = 2 then some 7 else none } }

/-- Program `0` sends and receives, program `1` receives and answers. -/
def askTrace (k : Nat) : STrace :=
  if k = 0 then [(witState 0, .call 0 1 [] 0 []), (witState 0, .call 0 2 [] 0 [])]
  else [(witState 0, .call 0 2 [] 0 []), (witState 0, .call 0 1 [] 0 [])]

/-- Satisfiable: one round of the session is complete as its first end sees it. -/
theorem sessionDone_erfuellbar : SessionDone (fun k => askImg (k == 1)) askTrace
    (fun k i => if k = i then some i else none) (0, 7, 1, 7) := by
  refine ⟨7, false, [(0, false, 0, 1), (1, true, 0, 0)], 0, 0, rfl, cleanCut_zero _ _ _ _, fun i' j' h => ?_, ?_⟩
  · rcases h.1 with h0 | h0
    · exact Nat.le_of_eq h0
    · match i', h0 with
      | 0, _ => exact Nat.le_refl 0
      | 1, h0 => cases h0
      | i + 2, h0 =>
        have hn : crashAt (askTrace 0) (i + 2) = false := by
          unfold crashAt
          rw [show (askTrace 0)[i + 2]? = none from rfl]
        rw [show crashAt (askTrace (0, 7, 1, 7).1) (i + 2) = false from hn] at h0
        cases h0
  · change SessionWalks _ 0 [(false, 0), (true, 0)] 0
    exact .step List.mem_cons_self (.step (List.mem_cons_of_mem _ List.mem_cons_self) (.nil 0))

/-- The crashes of both ends are no clean cut when a message sent before the one arrived after the other. -/
theorem cleanCut_stale_refutable :
    ¬ CleanCut (fun k => askImg (k == 1))
      (fun k => if k = 0 then [(witState 0, .call 0 1 [] 0 []), (witState 0, .crash)]
        else [(witState 0, .crash), (witState 0, .call 0 2 [] 0 [])])
      (fun k i => if k = 0 ∧ i = 0 then some 1 else none) (0, 7, 1, 7) 1 0 := by
  intro h
  exact absurd ((h.2.2 0 1 (Or.inl ⟨rfl, rfl⟩)).1 Nat.zero_lt_one) (Nat.not_lt_zero 1)

end Gabbro.Core.S
