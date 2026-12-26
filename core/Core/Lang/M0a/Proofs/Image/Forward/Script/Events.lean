module

public import Core.Lang.M0a.Proofs.Crew.Step
public import Core.Lang.M0a.Proofs.Image.Forward.Events
public import Core.Lang.M0a.Proofs.Image.Forward.Crew.Script
public import Core.Lang.M0a.Proofs.Image.Cast.OnA.Act

/-
  One event of machine A with several contexts: one that no context notices, an answer that arrives, or an instruction
  of one context (`turned`), and what it shows.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Script

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal Forward

/-- The steps `r` exchange `ex` with the outside; context `d` marks `mk` in them, and no other context of the program
    marks anything. -/
structure Speaks (decl : Decl) (r : Ref.Run) (d : Ctx) (ex : List Shown) (mk : List (Nat × Nat)) : Prop where
  ex : aExchangesAll r = ex
  marks : ∀ c, decl.outside c = false → aMarksOf r c = if c = d then mk else []

variable {code : Code} {decl : Decl} {hw : Hw} {r r' : Ref.Run} {c d : Ctx} {ex ex' : List Shown}
  {mk mk' : List (Nat × Nat)} {as : List Nat} {u v : CSys} {e : Option CEv}

theorem Speaks.append (h : Speaks decl r d ex mk) (h' : Speaks decl r' d ex' mk') :
    Speaks decl (r ++ r') d (ex ++ ex') (mk ++ mk') where
  ex := by
    rw [← h.ex, ← h'.ex]
    exact List.filterMap_append
  marks c hc := by
    have : aMarksOf (r ++ r') c = aMarksOf r c ++ aMarksOf r' c := List.flatMap_append
    rw [this, h.marks c hc, h'.marks c hc]
    split <;> rfl

theorem Speaks.of (h : ByA.Told r d ex mk as) : Speaks decl r d ex mk := ⟨h.ex, fun c _ => h.marks c⟩

/-- A step that no context of the program marks. -/
theorem speaks_tells (h : Forward.Tells decl r []) (d : Ctx) : Speaks decl r d [] [] := by
  refine ⟨h.ex, fun c hc => ?_⟩
  rw [ite_self]
  by_cases h0 : c = 0
  · rw [h0]; exact h.marks
  · exact h.other c hc h0

/-- An instruction shows what its reference step shows. -/
theorem Speaks.act {x : Option Step} {b : Bool} {n cell y : Nat} {rd : Bool} (h : Speaks decl x.toList d ex mk) :
    Speaks decl (CEv.emit (some (.act d x b n cell y rd))) d ex mk := by
  have h1 : ByA.Told [Step.tick d n rd, .touch d cell y] d [] [] [] :=
    (ByA.Told.plain (x := .tick d n rd) rfl rfl rfl rfl (fun _ _ _ => rfl) rfl).append
      (.plain (x := .touch d cell y) rfl rfl rfl rfl (fun _ _ _ => rfl) rfl)
  have h2 := h.append (.of h1)
  rw [List.append_nil, List.append_nil] at h2
  exact h2

/-- Every context of the program is where it was, and so are the places of the locks. -/
structure Rests (decl : Decl) (hw : Hw) (u v : CSys) : Prop where
  near : ∀ me mo, decl.outside me = false → World decl hw.pageWords u.ref mo →
    Near decl hw (fun _ => False) u v me mo
  pc : ∀ c, (v.ctl c).pc = (u.ctl c).pc
  started : v.ref.started = u.ref.started
  askedBy : v.ref.askedBy = u.ref.askedBy
  places : ∀ l b x, LockPlace u.ref l b x → LockPlace v.ref l b x ∧ v.ref.word b = u.ref.word b

/-- An event is one that no context notices, an answer that arrives, or an instruction of a context `d` that runs. -/
inductive Turned (code : Code) (decl : Decl) (hw : Hw) (u : CSys) (e : Option CEv) (v : CSys) : Prop where
  | still : Rests decl hw u v → v.ref.received = u.ref.received → (∀ d, Speaks decl (CEv.emit e) d [] []) →
      (∀ c q, Step.ask c q ∉ CEv.emit e) → Turned code decl hw u e v
  | hears {c : Ctx} {m : Msg} : e = some (.env (.recv c m)) → Rests decl hw u v → m.payload < wordBound →
      v.ref.received = u.ref.received ++ [(c, m)] → Turned code decl hw u e v
  | does {d : Ctx} {i : Instr} {x : Option Step} : Forward.Did code hw u i x e v d → ¬ Waits x →
      decl.outside d = false →
      u.ref.started d = true → (∀ c, c ≠ d → v.ctl c = u.ctl c) → Turned code decl hw u e v

theorem turned (hc : Calm decl hw) (hu : World decl hw.pageWords u.ref .many) (h : CStep code decl hw u e v)
    (hn : ¬ Crash e) : Turned code decl hw u e v := by
  have ff : ∀ {b : Bool}, b = true → b = false → False := fun h h' => by rw [h] at h'; cases h'
  have rest := fun hd => (step_split hc h hn).resolve_right hd
  have rests : ¬ (∃ me i r a d cell x rd, e = some (.act me r a d cell x rd) ∧ decl.outside me = false ∧
      u.ref.started me = true ∧ u.ref.ended me = false ∧ code.instr (u.ctl me).pc = some i ∧
        Acts code hw u i (shown u.ref (u.ctl me) r i me) v me ∧ (∀ c, c ≠ me → v.ctl c = u.ctl c) ∧
          (∃ d' tl, Exec hw u.ref me ((u.ctl me).atJoin code) d' tl i r (v.ctl me)) ∧
            v.ref = Step.apply (applyOpt u.ref r) (.tick me d rd)) → Rests decl hw u v := fun hd =>
    let ⟨h1, h2, _, h3, h4, _, h5⟩ := rest hd
    ⟨h1, fun c => (h2 c).elim (congrArg Ctl.pc) And.left, h3, h4, h5 hu⟩
  have quiet : ∀ {x : Step}, aExchangesAll [x] = [] → aMarkList x = [] → ∀ d, Speaks decl [x] d [] [] :=
    fun h1 h2 => speaks_tells (tells_none hc.main h1 (.inr (.inr h2)))
  have none_ : ∀ {x : Step}, (∀ c q, x ≠ .ask c q) → ∀ c q, Step.ask c q ∉ [x] :=
    fun h c q hm => h c q (List.mem_singleton.mp hm).symm
  cases h with
  | @act c i x l h1 h2 h3 h4 h5 h6 =>
    by_cases hx : Waits x
    · refine .still (rests ?_) ?_ (fun d => ?_) fun d q hm => ?_
      · rintro ⟨_, _, _, _, _, _, _, _, he, _, _, _, h7, ⟨_, _, r, _, g1, _, _, g3⟩, _⟩
        cases he
        cases h5.symm.trans h7
        obtain ⟨k, m, rfl, h8⟩ : ∃ k m, i = .lock k m ∧ l.pc = (u.ctl c).pc := by
          cases h6 <;> first | exact hx.elim | exact ⟨_, _, rfl, rfl⟩
        replace g1 := exec_eq g1 (show upd u.ctl c l c = l from upd_self ..).symm
        cases g1 with
        | lock => exact Nat.succ_ne_self _ h8
        | lockWait => exact g3 trivial
      · cases x with
        | none => exact hx.elim
        | some x => cases x <;> first | exact hx.elim | rfl
      · cases x with
        | none => exact hx.elim
        | some x =>
          cases x <;> first | exact hx.elim | skip
          exact speaks_tells ((tells_none (x := .lockWait _ _) hc.main rfl (.inr (.inr rfl))).append
            ((tells_none (x := .tick _ _ _) hc.main rfl (.inr (.inr rfl))).append
              (tells_none (x := .touch _ _ _) hc.main rfl (.inr (.inr rfl))))) d
      · cases x with
        | none => exact hx.elim
        | some x =>
          cases x <;> first | exact hx.elim | skip
          rcases List.mem_cons.mp hm with hm | hm
          · cases hm
          · rcases List.mem_cons.mp hm with hm | hm
            · cases hm
            · cases List.mem_singleton.mp hm
    · have h7 := exec_eq h6 (show upd u.ctl c l c = l from upd_self ..)
      exact .does ⟨h4, h5, _, _, i.readsArrival, h7, rfl, _, _, _, rfl⟩ hx h2 h3 fun e he => if_neg he
  | @env x ctl' h1 h2 =>
    have h3 : x ≠ .crash := fun h => hn (.inl (by rw [h]))
    have h4 : x ≠ .crashWarm := fun h => hn (.inr (by rw [h]))
    have h5 := rests fun ⟨_, _, _, _, _, _, _, _, he, _⟩ => by cases he
    by_cases hr : ∃ c m, x = .recv c m
    · obtain ⟨c, m, rfl⟩ := hr
      exact .hears rfl h5 h1.2.2.1 rfl
    · obtain ⟨g1, g2, _, g3⟩ := outside_tells hc hu h1 h3 h4 fun c m h => hr ⟨c, m, h⟩
      exact .still h5 g2 (speaks_tells g1) (none_ g3)
  | spec =>
    exact .still (rests fun ⟨_, _, _, _, _, _, _, _, he, _⟩ => by cases he) rfl (quiet rfl rfl) (none_ nofun)
  | noise | clockJump =>
    exact .still (rests fun ⟨_, _, _, _, _, _, _, _, he, _⟩ => by cases he) rfl (quiet rfl rfl) (none_ nofun)
  | undRegRead h | physObsCF h => first | exact (ff hc.undeclared h).elim | exact (ff hc.physical h).elim
  | glitch _ h | glitchPc _ h =>
    rcases h with h | h
    · exact (ff h hc.cpuFaults).elim
    · exact (ff hc.stable h).elim
  | undSet _ h => exact (ff hc.undeclared h).elim
  | restore h => exact (ff hc.restore h).elim

end Gabbro.Core.Lang.M0a.OnS.Script
