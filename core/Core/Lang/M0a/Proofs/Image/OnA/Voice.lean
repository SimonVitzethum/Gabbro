module

public import Core.Lang.M0a.Proofs.Image.OnA.Path
public import Core.Lang.M0a.Proofs.Run.There
public import Core.Trusted.Runs.OnS

/-
  A run of A that shows given deeds: the exchanges, the marks and the questions of its steps are theirs, and nothing in
  it is a fault.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

/-- The number of times context 0 asked a question since the last crash, one step on. -/
def askStep (q n : Nat) : Step → Nat
  | .crash | .crashWarm => 0
  | .ask c' q' => if c' = 0 ∧ q' = q then n + 1 else n
  | _ => n

/-- A fault of memory. -/
def isFault : Step → Bool
  | .fault .. => true
  | .clause _ b => !b
  | _ => false

/-- A fault of a register, or a handle an outside party passes on. -/
def isGlitch : Option CEv → Bool
  | some (.glitch ..) | some (.glitchPc ..) => true
  | some (.env (.grant ..)) | some (.env (.share ..)) => true
  | _ => false

/-- The steps show the deeds. -/
structure Says (r : Ref.Run) (l : List (Option Deed)) : Prop where
  ex : aExchangesAll r = l.filterMap Deed.shown
  marks : aMarksOf r 0 = l.filterMap Deed.mark
  other : ∀ c, c ≠ 0 → aMarksOf r c = []
  asks : ∀ q n, r.foldl (askStep q) n = l.foldl (askNum q) n
  sound : ∀ x ∈ r, isFault x = false

variable {r r' : Ref.Run} {l l' : List (Option Deed)} {es es' : List (Option CEv)}

theorem Says.nil : Says [] [] := ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, nofun⟩

theorem Says.append (h : Says r l) (h' : Says r' l') : Says (r ++ r') (l ++ l') where
  ex := by
    rw [List.filterMap_append, ← h.ex, ← h'.ex]
    exact List.filterMap_append
  marks := by
    rw [List.filterMap_append, ← h.marks, ← h'.marks]
    exact List.flatMap_append
  other c hc := by
    have : aMarksOf (r ++ r') c = aMarksOf r c ++ aMarksOf r' c := List.flatMap_append
    rw [this, h.other c hc, h'.other c hc]
    rfl
  asks q n := by rw [List.foldl_append, List.foldl_append, h.asks, h'.asks]
  sound x hx := (List.mem_append.mp hx).elim (h.sound x) (h'.sound x)

/-- The run of A shows the deeds. -/
structure Voice (es : List (Option CEv)) (l : List (Option Deed)) : Prop where
  shows : Says (emitted CEv.emit es) l
  sound : ∀ e ∈ es, isGlitch e = false

theorem Voice.nil : Voice [] [] :=
  ⟨by rw [show emitted CEv.emit [] = [] from List.flatMap_nil]; exact Says.nil, fun _ h => absurd h List.not_mem_nil⟩

/-- The last event of a run. -/
theorem reaches_snoc {Sys Ev : Type} {step : Sys → Option Ev → Sys → Prop} {u v : Sys} {e : Option Ev} :
    ∀ {es : List (Option Ev)}, ReachesBy step u (es ++ [e]) v → ∃ w, ReachesBy step u es w ∧ step w e v := by
  intro es
  induction es generalizing u with
  | nil =>
    intro h
    cases h with
    | cons _ h1 h2 =>
      cases h2
      exact ⟨u, .refl u, h1⟩
  | cons e' es ih =>
    intro h
    cases h with
    | cons _ h1 h2 =>
      obtain ⟨w, h3, h4⟩ := ih h2
      exact ⟨w, .cons _ h1 h3, h4⟩

theorem emitted_append : emitted CEv.emit (es ++ es') = emitted CEv.emit es ++ emitted CEv.emit es' :=
  List.flatMap_append

theorem Voice.append (h : Voice es l) (h' : Voice es' l') : Voice (es ++ es') (l ++ l') :=
  ⟨by rw [emitted_append]; exact h.shows.append h'.shows,
    fun e he => (List.mem_append.mp he).elim (h.sound e) (h'.sound e)⟩

/-- No step of the list belongs to another context. -/
theorem marks_other {c : Ctx} (h : ∀ x ∈ r, x.ctx = 0) (hc : c ≠ 0) : aMarksOf r c = [] :=
  List.flatMap_eq_nil_iff.mpr fun x hx => if_neg fun he => hc (he.1.symm.trans (h x hx))

/-- One step of the program: what its reference step shows. -/
theorem voice_act {x : Option Step} {v : Bool} {d cell w : Nat} {rd : Bool}
    (h : Says x.toList l) : Voice [some (.act 0 x v d cell w rd)] l := by
  have h1 : Says [Step.tick 0 d rd, .touch 0 cell w] [] :=
    ⟨rfl, rfl, fun c hc => marks_other (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · rw [List.mem_singleton.mp hx]
        rfl) hc, fun _ _ => rfl, fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · rw [List.mem_singleton.mp hx]
        rfl⟩
  refine ⟨?_, fun e he => by rw [List.mem_singleton.mp he]; rfl⟩
  have h2 := h.append h1
  rw [List.append_nil] at h2
  show Says ((x.toList ++ [Step.tick 0 d rd, .touch 0 cell w]) ++ []) l
  rw [List.append_nil]
  exact h2

theorem voice_env {x : Step} (h : Says [x] l) (h' : isGlitch (some (.env x)) = false := by rfl) :
    Voice [some (.env x)] l :=
  ⟨h, fun e he => by rw [List.mem_singleton.mp he]; exact h'⟩

theorem says_one {x : Step} {d : Option Deed} (h1 : aExchangesAll [x] = [d].filterMap Deed.shown)
    (h2 : aMarksOf [x] 0 = [d].filterMap Deed.mark) (h3 : x.ctx = 0) (h4 : ∀ q n, askStep q n x = askNum q n d)
    (h5 : isFault x = false) : Says [x] [d] :=
  ⟨h1, h2, fun _ hc => marks_other (fun y hy => by rw [List.mem_singleton.mp hy]; exact h3) hc, h4, fun y hy => by
    rw [List.mem_singleton.mp hy]; exact h5⟩

/-- A step that shows nothing. -/
theorem says_still {x : Step} (h1 : aExchangesAll [x] = []) (h2 : aMarksOf [x] 0 = []) (h3 : x.ctx = 0)
    (h4 : ∀ q n, askStep q n x = n) (h5 : isFault x = false) : Says [x] [] :=
  ⟨h1, h2, fun _ hc => marks_other (fun y hy => by rw [List.mem_singleton.mp hy]; exact h3) hc, h4, fun y hy => by
    rw [List.mem_singleton.mp hy]; exact h5⟩

theorem says_room {b n d : Nat} {sh : Label} :
    Says [Step.alloc 0 b n 0 (kindOf 0) 0 d (fun _ => some (0, 1)) false sh] [some (.room b n)] := by
  refine says_one rfl ?_ rfl (fun _ _ => rfl) rfl
  have h : (List.range n).map (fun _ => true) = List.replicate n true := by
    rw [List.map_const', List.length_range]
  show [((0 : Nat), Nat.pair 0 (Nat.pair 0 (Nat.pair n (Nat.pair 0 (slotCode
    ((List.range n).map fun _ => true))))))] = _
  rw [h]
  rfl

theorem says_crash : Says [Step.crash] [none] := says_one rfl rfl rfl (fun _ _ => rfl) rfl

theorem says_heard {q w lb : Nat} : Says [Step.recv 0 ⟨q, lb, w⟩] [some (.look q (some w))] :=
  says_one rfl rfl rfl (fun _ _ => rfl) rfl

/-- Runs one after the other. -/
theorem reaches_trans {Sys Ev : Type} {step : Sys → Option Ev → Sys → Prop} {u v w : Sys} {es es' : List (Option Ev)}
    (h : ReachesBy step u es v) (h' : ReachesBy step v es' w) : ReachesBy step u (es ++ es') w := by
  induction h with
  | refl => exact h'
  | cons e hs _ ih => exact .cons e hs (ih h')

/-- The contexts ask in a run as the goal counts it. -/
theorem asksOpen_eq (r : Ref.Run) (q : Nat) : asksOpen r 0 q = r.foldl (askStep q) 0 := by
  have h : ∀ (r : Ref.Run) n, r.foldl (fun n st => match st with
      | .crash | .crashWarm => 0
      | .ask c' q' => if c' = 0 ∧ q' = q then n + 1 else n
      | _ => n) n = r.foldl (askStep q) n := by
    intro r
    induction r with
    | nil => exact fun _ => rfl
    | cons x r ih =>
      intro n
      rw [List.foldl_cons, List.foldl_cons, ih]
      cases x <;> rfl
  exact h r 0

end Gabbro.Core.Lang.M0a.OnS
