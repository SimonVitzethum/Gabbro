module

public import Core.Lang.M0a.Proofs.Image.OnA.Path
public import Core.Lang.M0a.Proofs.Image.OnA.Voice

/-
  What one context of several shows in a stretch of a run of A (`Tells`), and that a context that runs does the
  instruction it is at (`act_run`): the others stay where they are.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.ByA

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

/-- The number of times context `c` asked a question since the last crash, one step on. -/
def askAt (c q n : Nat) : Step → Nat
  | .crash | .crashWarm => 0
  | .ask c' q' => if c' = c ∧ q' = q then n + 1 else n
  | _ => n

/-- The contexts ask in a run as the goal counts it. -/
theorem asksOpen_at (r : Ref.Run) (c q : Nat) : asksOpen r c q = r.foldl (askAt c q) 0 := by
  have h : ∀ (r : Ref.Run) n, r.foldl (fun n st => match st with
      | .crash | .crashWarm => 0
      | .ask c' q' => if c' = c ∧ q' = q then n + 1 else n
      | _ => n) n = r.foldl (askAt c q) n := by
    intro r
    induction r with
    | nil => exact fun _ => rfl
    | cons x r ih =>
      intro n
      rw [List.foldl_cons, List.foldl_cons, ih]
      cases x <;> rfl
  exact h r 0

/-- In the steps `r` context `c` exchanges `ex` with the outside, does the marked operations `mk` and asks `as`; no
    other context shows anything, and nothing is a fault. -/
structure Told (r : Ref.Run) (c : Ctx) (ex : List Shown) (mk : List (Nat × Nat)) (as : List Nat) : Prop where
  ex : aExchangesAll r = ex
  marks : ∀ d, aMarksOf r d = if d = c then mk else []
  asks : ∀ d q n, r.foldl (askAt d q) n = if d = c then n + as.count q else n
  sound : ∀ x ∈ r, isFault x = false

variable {r r' : Ref.Run} {c : Ctx} {ex ex' : List Shown} {mk mk' : List (Nat × Nat)} {as as' : List Nat}
  {es es' : List (Option CEv)}

theorem Told.nil : Told [] c [] [] [] := ⟨rfl, fun _ => (ite_self _).symm, fun _ _ _ => (ite_self _).symm, nofun⟩

theorem Told.append (h : Told r c ex mk as) (h' : Told r' c ex' mk' as') :
    Told (r ++ r') c (ex ++ ex') (mk ++ mk') (as ++ as') where
  ex := by
    rw [← h.ex, ← h'.ex]
    exact List.filterMap_append
  marks d := by
    have : aMarksOf (r ++ r') d = aMarksOf r d ++ aMarksOf r' d := List.flatMap_append
    rw [this, h.marks, h'.marks]
    split <;> rfl
  asks d q n := by
    rw [List.foldl_append, h.asks, h'.asks]
    split
    · rw [List.count_append, Nat.add_assoc]
    · rfl
  sound x hx := (List.mem_append.mp hx).elim (h.sound x) (h'.sound x)

/-- One step of context `c`. -/
theorem Told.one {x : Step} (h1 : aExchangesAll [x] = ex) (h2 : x.ctx = c) (h3 : x.ofHw = false) (h4 : aMarkList x = mk)
    (h5 : ∀ d q n, askAt d q n x = if d = c then n + as.count q else n) (h6 : isFault x = false) :
    Told [x] c ex mk as where
  ex := h1
  marks d := by
    show (if x.ctx = d ∧ x.ofHw = false then aMarkList x else []) ++ [] = _
    rw [List.append_nil, h2, h3, h4]
    by_cases hd : d = c
    · rw [if_pos hd, if_pos ⟨hd.symm, rfl⟩]
    · rw [if_neg hd, if_neg fun h => hd h.1.symm]
  asks d q n := h5 d q n
  sound y hy := by rw [List.mem_singleton.mp hy]; exact h6

/-- One step that asks nothing. -/
theorem Told.plain {x : Step} (h1 : aExchangesAll [x] = ex) (h2 : x.ctx = c) (h3 : x.ofHw = false)
    (h4 : aMarkList x = mk) (h5 : ∀ d q n, askAt d q n x = n) (h6 : isFault x = false) : Told [x] c ex mk [] :=
  .one h1 h2 h3 h4 (fun d q n => by rw [h5]; exact (ite_self _).symm) h6

/-- What a stretch of a run of A tells of context `c`. -/
structure Tells (es : List (Option CEv)) (c : Ctx) (ex : List Shown) (mk : List (Nat × Nat)) (as : List Nat) :
    Prop where
  told : Told (emitted CEv.emit es) c ex mk as
  clean : ∀ e ∈ es, isGlitch e = false

theorem Tells.nil : Tells [] c [] [] [] :=
  ⟨by rw [show emitted CEv.emit [] = [] from List.flatMap_nil]; exact .nil, fun _ h => absurd h List.not_mem_nil⟩

theorem Tells.append (h : Tells es c ex mk as) (h' : Tells es' c ex' mk' as') :
    Tells (es ++ es') c (ex ++ ex') (mk ++ mk') (as ++ as') :=
  ⟨by rw [emitted_append]; exact h.told.append h'.told,
    fun e he => (List.mem_append.mp he).elim (h.clean e) (h'.clean e)⟩

/-- One step of the program: what its reference step tells. -/
theorem Tells.act {x : Option Step} {v : Bool} {d cell w : Nat} {rd : Bool} (h : Told x.toList c ex mk as) :
    Tells [some (.act c x v d cell w rd)] c ex mk as := by
  have h1 : Told [Step.tick c d rd] c [] [] [] := .plain rfl rfl rfl rfl (fun _ _ _ => rfl) rfl
  have h2 : Told [Step.touch c cell w] c [] [] [] := .plain rfl rfl rfl rfl (fun _ _ _ => rfl) rfl
  have h3 := h.append (h1.append h2)
  simp only [List.append_nil] at h3
  refine ⟨?_, fun e he => by rw [List.mem_singleton.mp he]; rfl⟩
  show Told ((x.toList ++ [Step.tick c d rd, .touch c cell w]) ++ []) c ex mk as
  rw [List.append_nil]
  exact h3

theorem Tells.env {x : Step} (h : Told [x] c ex mk as) (h' : isGlitch (some (.env x)) = false := by rfl) :
    Tells [some (.env x)] c ex mk as :=
  ⟨h, fun e he => by rw [List.mem_singleton.mp he]; exact h'⟩

/-- Where nothing is told, it is told of any context. -/
theorem Tells.any (h : Tells es c [] [] []) (d : Ctx) : Tells es d [] [] [] :=
  ⟨⟨h.told.ex, fun e => (h.told.marks e).trans ((ite_self _).trans (ite_self _).symm),
    fun e q n => (h.told.asks e q n).trans ((ite_self _).trans (ite_self _).symm), h.told.sound⟩, h.clean⟩

/-- Context `c` of the program can do its next instruction in `u`. -/
structure Awake (decl : Decl) (hw : Hw) (u : CSys) (c : Ctx) : Prop where
  world : World decl hw.pageWords u.ref .many
  ours : decl.outside c = false
  started : u.ref.started c = true
  ended : u.ref.ended c = false

variable {code : Code} {decl : Decl} {hw : Hw} {u v : CSys}

/-- A context executes an instruction whose meaning allows it, or starts to wait for a lock. -/
theorem act_any {i : Instr} {r : Nat → Option Step} {l : Ctl} (h : Awake decl hw u c)
    (hi : code.instr (u.ctl c).pc = some i)
    (h1 : ∀ d tl, Exec hw u.ref c ((u.ctl c).atJoin code) d tl i (r d) l) :
    ∃ d b cell w rd v, CStep code decl hw u (some (.act c (r d) b d cell w rd)) v ∧
      (¬ Waits (r d) → Acts code hw u i (shown u.ref (u.ctl c) (r d) i c) v c) ∧
      v.ref = Step.apply (applyOpt u.ref (r d)) (.tick c d rd) ∧ v.ctl c = l ∧ ∀ e, e ≠ c → v.ctl e = u.ctl e := by
  have hs := CStep.act (decl := decl) (fun hf => by
    have := hf c h.started h.ours
    rw [h.ended] at this
    cases this) h.ours h.started h.ended hi (h1 _ _)
  have hl : upd u.ctl c l c = l := upd_self ..
  exact ⟨_, _, _, _, _, _, hs, fun hnw => ⟨_, (u.ref.clockTicks hw.isolated c), _, i.readsArrival,
    exec_eq (h1 _ _) (by show upd u.ctl c l c = l; exact hl), rfl, rfl, hnw⟩, rfl, hl, fun e he => if_neg he⟩

end Gabbro.Core.Lang.M0a.OnS.ByA
