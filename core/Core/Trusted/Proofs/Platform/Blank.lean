module

public import Core.Trusted.Platform.Devices
public import Core.Trusted.Proofs.AB.Inv.Held
public import Core.Trusted.Proofs.AB.Run.InductFold
public import Core.Trusted.Proofs.Code.Time

/-
  A declared device of A before its first memory access. The program may pass it a handle only once it is started
  (`outsideClearAt`), and it may be started and run on before the program passes anything. So every accepted text that
  starts a device has a run in which the device holds nothing, and a device that goes straight from its entry to a
  memory access (`opens`) then breaks memory safety (`device_unsafe`). No device of `LibAB` waits for its handle:
  `opens_program` lists those whose way to the first access has no branch.
-/

@[expose] public section

namespace Gabbro.Core.Ref

open Gabbro.Core.AB (NewHeld held_sub upd_other upd_self)

variable {code : Code} {decl : Decl} {hw : Hw} {d : Ctx}

/-- The run `run` from `s` has a step that breaks outside clearance or memory safety. -/
def Breaks (decl : Decl) (hw : Hw) (s : State) (run : Run) : Prop :=
  ∃ k st, run[k]? = some st ∧
    ¬ (outsideClearAt decl hw (s.after (run.take k)) st ∧ memorySafeAt (s.after (run.take k)) st)

theorem Breaks.not_both {s : State} {run : Run} (h : Breaks decl hw s run) :
    ¬ (OutsideCleared decl hw s run ∧ MemorySafe s run) :=
  let ⟨k, st, h1, h2⟩ := h
  fun h3 => h2 ⟨h3.1 k st h1, h3.2 k st h1⟩

theorem Breaks.head {s : State} {r : Step} {rs : Run} (h : ¬ (outsideClearAt decl hw s r ∧ memorySafeAt s r)) :
    Breaks decl hw s (r :: rs) := ⟨0, r, rfl, h⟩

theorem Breaks.tail {s : State} {run rest : Run} (h : Breaks decl hw (s.after run) rest) :
    Breaks decl hw s (run ++ rest) := by
  obtain ⟨k, st, h1, h2⟩ := h
  refine ⟨run.length + k, st, ?_, ?_⟩
  · rw [List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]
    exact h1
  · have h3 : s.after ((run ++ rest).take (run.length + k)) = (s.after run).after (rest.take k) := by
      rw [List.take_length_add_append]
      exact List.foldl_append ..
    rw [h3]
    exact h2

/-- Context `d` is at its entry, holds nothing and has not ended. -/
structure Blank (code : Code) (d : Ctx) (u : CSys) : Prop where
  held : u.ref.held d = []
  ended : u.ref.ended d = false
  pc : (u.ctl d).pc = code.entry d

/-- What gives `d` nothing and does not end it leaves it without handles and unended. -/
theorem blank_apply {s : State} {r : Step} (h : s.held d = []) (he : s.ended d = false)
    (h1 : ∀ snap : Snap, r ≠ .restore snap) (h2 : ∀ cap, ¬ NewHeld s d cap r) (h3 : ∀ shp, r ≠ .endCtx d shp)
    (h4 : ∀ c shp, r ≠ .preempt c d shp) : (r.apply s).held d = [] ∧ (r.apply s).ended d = false := by
  constructor
  · refine List.eq_nil_iff_forall_not_mem.mpr fun cap hm => ?_
    rcases held_sub s r h1 d cap hm with h5 | h5
    · rw [h] at h5
      cases h5
    · exact h2 cap h5
  · cases r with
    | endCtx c shp =>
      have h5 : d ≠ c := fun h5 => h3 shp (by rw [h5])
      show upd s.ended c true d = false
      rw [upd_other _ _ h5]
      exact he
    | preempt c c' shp =>
      have h5 : d ≠ c' := fun h5 => h4 c shp (by rw [h5])
      show upd s.ended c' true d = false
      rw [upd_other _ _ h5]
      exact he
    | restore snap => exact absurd rfl (h1 snap)
    | _ => first | exact he | rfl

/-- A step of a context that is not `d`, or of the outside, gives `d` nothing where it clears `d` only once started. -/
theorem blank_other {s : State} {r : Step} (hd : decl.device d = true) (ho : decl.outside d = false)
    (h : s.held d = []) (he : s.ended d = false) (hs : s.started d = false) (hc : r.ctx ≠ d)
    (h1 : ∀ snap : Snap, r ≠ .restore snap) (h4 : ∀ c shp, r ≠ .preempt c d shp)
    (h5 : ∀ c cap a shp, r = .grant c d cap a shp ∨ r = .share c d cap shp → s.started d = true) :
    (r.apply s).held d = [] ∧ (r.apply s).ended d = false := by
  refine blank_apply h he h1 (fun cap hn => ?_) (fun shp e => hc (by rw [e]; rfl)) h4
  cases r with
  | alloc c => exact hc hn.1
  | allocFresh c => exact hc hn.1
  | protect c => exact hc hn.1
  | preempt c c' shp => exact hc hn.1
  | grant c d' cap' a shp =>
    obtain ⟨rfl, _⟩ := hn
    rw [h5 c cap' a shp (.inl rfl)] at hs
    cases hs
  | share c d' cap' shp =>
    obtain ⟨rfl, _⟩ := hn
    rw [h5 c cap' none shp (.inr rfl)] at hs
    cases hs
  | _ => exact hn

/-- One step before `d` is started breaks a guarantee or leaves `d` as it is. -/
theorem blank_step (hd : decl.device d = true) (ho : decl.outside d = false) (hb : decl.outside (busSide d) = true)
    (hr : hw.noRestore = true) {u v : CSys} {e : Option CEv} (hu : Blank code d u) (hs : u.ref.started d = false)
    (h : CStep code decl hw u e v) :
    Breaks decl hw u.ref (CEv.emit e) ∨ (Blank code d v ∧ v.ref = u.ref.after (CEv.emit e)) := by
  cases h with
  | @act c i r l _ ho' hst _ _ hx =>
    have hcd : c ≠ d := fun h => by rw [h, hs] at hst; cases hst
    have hpc : ∀ t, (upd u.ctl c l d).pc = t ↔ (u.ctl d).pc = t := fun t => by rw [upd_other _ _ hcd.symm]
    cases r with
    | none => exact .inr ⟨⟨hu.held, hu.ended, (hpc _).mpr hu.pc⟩, rfl⟩
    | some r =>
      by_cases hg : outsideClearAt decl hw u.ref r ∧ memorySafeAt u.ref r
      · obtain ⟨h1, _⟩ := exec_ctx hx
        obtain ⟨h2, h3⟩ := blank_other hd ho hu.held hu.ended hs (by rw [h1]; exact hcd)
          (fun snap e => by rw [e] at hx; cases hx)
          (fun c' shp e => by
            have h2 := hg.1
            rw [e] at h1 h2
            have h3 : c = busSide d := h1.symm.trans (h2.2.1.mp hd)
            rw [h3, hb] at ho'
            cases ho')
          (fun c' cap a shp e => by
            have h2 := hg.1
            rcases e with e | e <;>
            · rw [e] at h1 h2
              exact ((h2 (by rw [show c' = c from h1]; exact ho')).2 ho).1)
        exact .inr ⟨⟨h2, h3, (hpc _).mpr hu.pc⟩, rfl⟩
      · exact .inl (.head hg)
  | @env r ctl' ho' hc =>
    have hx : ∀ snap : Snap, r ≠ .restore snap := fun snap e => by
      rw [e] at ho'
      exact ho'
    have hpc : (ctl' d).pc = code.entry d := by
      by_cases hcr : r = .crash ∨ r = .crashWarm
      · rcases hc.1 hcr d with h | h
        · exact h.1
        · rw [h]
          rfl
      · rw [hc.2 ⟨fun e => hcr (.inl e), fun e => hcr (.inr e)⟩]
        cases r with
        | crash => exact absurd (.inl rfl) hcr
        | crashWarm => exact absurd (.inr rfl) hcr
        | resetDev d' =>
          show (upd u.ctl d' (Ctl.init code d') d).pc = _
          by_cases h : d = d'
          · subst h
            rw [upd_self]
            rfl
          · rw [upd_other _ _ h]
            exact hu.pc
        | _ => exact hu.pc
    have hk : (r.apply u.ref).held d = [] ∧ (r.apply u.ref).ended d = false := by
      refine blank_apply hu.held hu.ended hx (fun cap hn => ?_) (fun shp e => ?_) (fun c shp e => ?_)
      · cases r with
        | alloc c =>
          rw [hn.1] at ho'
          rw [ho'.1] at ho
          cases ho
        | allocFresh c =>
          rw [hn.1] at ho'
          rw [ho'.1] at ho
          cases ho
        | preempt c c' shp =>
          rw [hn.1] at ho'
          rw [ho'.1] at ho
          cases ho
        | grant c d' cap' a shp =>
          rw [hn.1] at ho'
          rw [ho'.2.1] at hd
          cases hd
        | share c d' cap' shp =>
          rw [hn.1] at ho'
          rw [ho'.2.1] at hd
          cases hd
        | protect c => exact ho'
        | _ => exact hn
      · rw [e] at ho'
        exact ho'
      · rw [e] at ho'
        rw [ho'.2.2.1] at hs
        cases hs
    exact .inr ⟨⟨hk.1, hk.2, hpc⟩, rfl⟩
  | spec => exact .inr ⟨⟨hu.held, hu.ended, hu.pc⟩, rfl⟩
  | noise => exact .inr ⟨⟨hu.held, hu.ended, hu.pc⟩, rfl⟩
  | clockJump => exact .inr ⟨⟨hu.held, hu.ended, hu.pc⟩, rfl⟩
  | undRegRead => exact .inr ⟨hu, rfl⟩
  | physObsCF => exact .inr ⟨hu, rfl⟩
  | restore h => rw [h] at hr; cases hr
  | @glitch c r w cap _ _ _ h2 _ =>
    have hcd : d ≠ c := fun h => by rw [← h, hs] at h2; cases h2
    exact .inr ⟨⟨hu.held, hu.ended, by
      show (upd u.ctl c _ d).pc = _
      rw [upd_other _ _ hcd]
      exact hu.pc⟩, rfl⟩
  | @undSet c r w cap npc _ _ _ h2 _ _ _ =>
    have hcd : d ≠ c := fun h => by rw [← h, hs] at h2; cases h2
    exact .inr ⟨⟨hu.held, hu.ended, by
      show (upd u.ctl c _ d).pc = _
      rw [upd_other _ _ hcd]
      exact hu.pc⟩, rfl⟩
  | @glitchPc c r w cap npc _ _ _ h2 _ _ =>
    have hcd : d ≠ c := fun h => by rw [← h, hs] at h2; cases h2
    exact .inr ⟨⟨hu.held, hu.ended, by
      show (upd u.ctl c _ d).pc = _
      rw [upd_other _ _ hcd]
      exact hu.pc⟩, rfl⟩

end Gabbro.Core.Ref
