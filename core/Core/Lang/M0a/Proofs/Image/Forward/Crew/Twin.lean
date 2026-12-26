module

public import Core.Lang.M0a.Proofs.Image.Forward.Twin
public import Core.Lang.M0a.Proofs.Crew.Beside

/-
  Two runs of several contexts on machine A with the same events: each context stands at the same instruction in both,
  and the registers it wrote since its start hold the same (`Twins`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Forward

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

/-- Two states that differ, for each context, only in registers it wrote not since the last start. -/
structure Twins (code : Code) (u v : CSys) : Prop where
  ref : v.ref = u.ref
  regs : ∀ c, ∃ D K, code.Unwritten D K (u.ctl c).pc ∧ Agrees D K (u.ctl c) (v.ctl c)

variable {code : Code} {decl : Decl} {hw : Hw} {u v u' v' : CSys} {e : Option CEv}

theorem fresh_ctl {c : Ctx} {l : Ctl} (h : AdmissibleCtlOne code c l ∨ l = Ctl.init code c) :
    l.pc = code.entry c ∧ l.msg = fun _ => none := by
  rcases h with h | rfl
  · exact ⟨h.1, funext fun r => (h.2.1 r).2.2.2.2.1⟩
  · exact ⟨rfl, rfl⟩

theorem twins_start (h : RestartCtlOk code u.ctl) (h' : RestartCtlOk code v.ctl) (hr : v.ref = u.ref) :
    Twins code u v := ⟨hr, fun c => by
  obtain ⟨h1, h2⟩ := fresh_ctl (h c)
  obtain ⟨h3, h4⟩ := fresh_ctl (h' c)
  exact ⟨_, _, by rw [h1]; exact .entry c, h3.trans h1.symm, h4.trans h2.symm, fun _ h => absurd trivial h,
    fun _ h => absurd trivial h⟩⟩

/-- **The same event keeps them so.** -/
theorem Twins.step (hc : Calm decl hw) (hf : ∀ pc i, code.instr pc = some i → TeamForm i) (hw' : code.WritesFirst)
    (h : Twins code u u') (hs : CStep code decl hw u e v) (hs' : CStep code decl hw u' e v') : Twins code v v' := by
  obtain ⟨hr, h⟩ := h
  have ff : ∀ {b : Bool} {P : Prop}, b = true → b = false → P := fun h h' => by rw [h] at h'; cases h'
  have keep : v'.ref = v.ref → v.ctl = u.ctl → v'.ctl = u'.ctl → Twins code v v' := fun h1 h2 h3 =>
    ⟨h1, by rw [h2, h3]; exact h⟩
  cases hs with
  | @act c i x l h1 h2 h3 h4 h5 h6 =>
    generalize hd : hw.dur i _ _ = d at h6 hs'
    generalize htl : u.ref.clockTicks hw.isolated c = tl at h6
    obtain ⟨d', tl', i', l', rd, g5, g6, g7, g8⟩ : ∃ d' tl' i' l' rd, code.instr (u'.ctl c).pc = some i' ∧
        Exec hw u'.ref c ((u'.ctl c).atJoin code) d' tl' i' x l' ∧
        v'.ref = Step.apply (applyOpt u'.ref x) (.tick c d rd) ∧ v'.ctl = upd u'.ctl c l' ∧ rd = i.readsArrival := by
      generalize he : some (CEv.act c x _ d _ _ _) = e at hs'
      cases hs' with
      | act g1 g2 g3 g4 g5 g6 =>
        injection he with he
        injection he with e1 e2 e3 e4 e5 e6 e7
        subst e1 e2
        exact ⟨_, _, _, _, _, g5, g6, by rw [e4], rfl, e7.symm⟩
      | _ => cases he
    obtain ⟨D, K, hun, ha⟩ := h c
    have hi : i' = i := by
      rw [ha.pc, h5] at g5
      exact (Option.some.inj g5).symm
    subst hi
    rw [hr] at g6 g7
    obtain ⟨g8, rfl⟩ := g8
    refine ⟨g7, fun b => ?_⟩
    show ∃ D K, code.Unwritten D K (upd u.ctl c l b).pc ∧ Agrees D K (upd u.ctl c l b) (v'.ctl b)
    rw [g8, upd, upd]
    split
    · rcases exec_twin hc.zeroes (hf _ _ h5) (hw' _ _ _ _ hun h5).1 h6 g6 rfl ha with ⟨j1, j2⟩ | ⟨j1, j2⟩
      · exact ⟨_, _, .next hun h5 j2, j1⟩
      · exact ⟨D, K, by rw [j2]; exact hun, j1⟩
    · exact h b
  | @env r ctl' h1 h2 =>
    cases hs' with
    | @env _ ctl'' g1 g2 =>
      by_cases hcr : r = .crash ∨ r = .crashWarm
      · exact twins_start (h2.1 hcr) (g2.1 hcr) (by show r.apply _ = r.apply _; rw [hr])
      · obtain ⟨k1, k2⟩ := not_or.mp hcr
        have hd : ∀ d, r ≠ .resetDev d := fun d hd => by
          rw [hd] at h1
          exact ff hc.reset h1.1
        exact keep (by show r.apply _ = r.apply _; rw [hr]) ((h2.2 ⟨k1, k2⟩).trans (afterOutside_main k1 k2 hd))
          ((g2.2 ⟨k1, k2⟩).trans (afterOutside_main k1 k2 hd))
  | @spec c pc n w ds sc =>
    generalize hcell : hw.timingCell (u.ref.dom c) = cell at hs'
    obtain ⟨k1, k2⟩ : v'.ref = (Step.spec c pc n cell w sc ds).apply u'.ref ∧ v'.ctl = u'.ctl := by
      generalize he : some (CEv.spec c pc n cell w sc ds) = e at hs'
      cases hs' with
      | spec =>
        injection he with he
        injection he with e1 e2 e3 e4 e5 e6 e7
        subst e1 e2 e3 e5 e6 e7
        exact ⟨by rw [e4], rfl⟩
      | _ => cases he
    subst hcell
    exact keep (k1.trans (congrArg (Step.apply · _) hr)) rfl k2
  | noise => cases hs'; exact keep hr rfl rfl
  | clockJump => cases hs'; exact keep hr rfl rfl
  | undRegRead h | physObsCF h => first | exact ff hc.undeclared h | exact ff hc.physical h
  | glitch _ h | glitchPc _ h =>
    rcases h with h | h
    · exact ff h hc.cpuFaults
    · exact ff hc.stable h
  | undSet _ h => exact ff hc.undeclared h
  | restore h => exact ff hc.restore h

/-- Two runs with the same events. -/
theorem twins_run (hc : Calm decl hw) (hf : ∀ pc i, code.instr pc = some i → TeamForm i) (hw' : code.WritesFirst)
    {es : List (Option CEv)} (h : ReachesBy (CStep code decl hw) u es v) : ∀ {u' v'}, Twins code u u' →
      ReachesBy (CStep code decl hw) u' es v' → Twins code v v' := by
  induction h with
  | refl => intro _ _ h h'; cases h'; exact h
  | cons e hs _ ih =>
    intro _ _ h h'
    cases h' with
    | cons _ hs' h' => exact ih (h.step hc hf hw' hs hs') h'

end Gabbro.Core.Lang.M0a.OnS.Forward
