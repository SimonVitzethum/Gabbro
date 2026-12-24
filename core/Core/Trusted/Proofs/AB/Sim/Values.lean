module

public import Core.Trusted.Proofs.AB.Sim.Silent
public import Core.Trusted.Proofs.AB.Runtime.Seen
public import Core.Trusted.Proofs.AB.Sim.ValuesAuth
public import Core.Trusted.Proofs.AB.Sim.ValuesAuth2

/- The authority-index facts at a point of an A run (`authIdx_take` on), split out of `AB.Sim.Values`
   so that file stays below the size guard; the facts before them stand in `ValuesAuth`. -/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- The answer index the reading gives the authority an effect of A takes at `τ` is the one B's effect takes,
    when the effect cites a real newest answer. -/
theorem authIdx_take {s : State} {c : Ctx} {evs pre : List Ev} {domB : Ctx → Nat} {τ : Nat} {l : Ctl} {t : TCtl}
    {e : Ev} (hrel : CtlRel evs c τ l t) (E : EmitCtx s c evs pre domB dR ua τ) (hτ : evs[τ]? = some e)
    (hctx : e.ctx = c) (hhw : e.ofHw = false) (a : Option Reg)
    (hreal : ∀ q, a = some q → ∃ m, newestReceived s c (l.reg q) = some m) :
    AuthIdx (Execution.ofList evs domB dR (ua0 := ua)) c τ t a
      ((authMsg s c l a).bind (answerIndex pre c)) := by
  cases a with
  | none => rfl
  | some q =>
    obtain ⟨m0, hn⟩ := hreal q rfl
    obtain ⟨hsome, _⟩ := E.take (l.reg q)
    have ham : authMsg s c l (some q) = some m0 := by
      simp only [authMsg, hn, Option.getD_some]
    unfold AuthIdx
    dsimp only
    rw [ham, Option.bind_some]
    obtain ⟨j, hj, hev, hq, hnc, hb, hncb, hmax⟩ := hsome m0 hn
    have hjp : pre[j]? = some (.recv c (toMessage m0)) := by rw [E.hpre j hj]; exact hev
    obtain ⟨k, hk, hkp, hjk⟩ := answerIndex_some hjp
    have hkl : k < τ := by
      have := (List.getElem?_eq_some_iff.mp hkp).1
      rw [E.hlen] at this
      exact this
    have hke : evs[k]? = some (.recv c (toMessage m0)) := by rw [← E.hpre k hkl]; exact hkp
    have hkj : k = j := by
      rcases Nat.eq_or_lt_of_le hjk with h | h
      · exact h.symm
      · exfalso
        have hbk : Hb (Execution.ofList evs domB dR (ua0 := ua)) k τ := Hb.po ⟨hkl, _, _, hke, hτ, hctx.symm, rfl, hhw⟩
        have hnck : ¬ (Execution.ofList evs domB dR (ua0 := ua)).CrashBetween k τ := by
          rintro ⟨m, hm, h1, h2⟩
          rcases hm with hm | hm
          · exact hnc m (by have := E.hb k m h1; omega) (E.hb m τ h2) hm
          · exact hncb ⟨m, Or.inr hm, Hb.trans (Hb.po ⟨h, _, _, hev, hke, rfl, rfl, rfl⟩) h1, h2⟩
        rcases hmax k (toMessage m0) hke hq hbk hnck with h' | h'
        · omega
        · have := E.hb k j h'
          omega
    subst hkj
    refine Or.inl ⟨k, toMessage m0, hk, hev, by rw [← hrel.reg]; exact hq, hb, hncb,
      fun k' msg' he' hq' hb' hnc' => hmax k' msg' he' (by rw [hrel.reg]; exact hq') hb' hnc'⟩

/-- The answer index B's effect takes for an authority `a` at a point of A: the reading's index of the
    newest answer, or the phantom index past the citing event when there is none. -/
def authIdxB (s : State) (c : Ctx) (l : Ctl) (pre : List Ev) : Option Reg → Option Nat
  | none => none
  | some q => match newestReceived s c (l.reg q) with
    | some m => answerIndex pre c m
    | none => some (pre.length + 1)

/-- The event `e` with its cited answer index replaced by `j`. -/
def withAi (j : Option Nat) : Ev → Ev
  | .access h e _ d => .access h e j d
  | .send c m ch r _ => .send c m ch r j
  | .grant c d h _ shp => .grant c d h j shp
  | .crypto c k n p _ du nf => .crypto c k n p j du nf
  | e => e

theorem withAi_stores (j : Option Nat) (e : Ev) : (withAi j e).stores = e.stores := by
  cases e <;> rfl

theorem withAi_refused (j : Option Nat) (e : Ev) : (withAi j e).refused = e.refused := by
  cases e <;> rfl

/-- The reading of a step says as much of a refusal as the step. -/
theorem readStep_refused (s : State) (pre : List Ev) (r : Step) : (readStep s pre r).refused = r.refused := by
  cases r <;> rfl

theorem withAi_readsFrom (j : Option Nat) (e : Ev) (w : Nat) :
    (withAi j e).ReadsFrom w = e.ReadsFrom w := by
  cases e <;> rfl

theorem withAi_rfVisible (j : Option Nat) (e : Ev) (du : Option (Nat × Nat)) (pre' : List Ev) :
    (withAi j e).RfVisible du pre' = e.RfVisible du pre' := by
  cases e <;> rfl

/-- The answer index B's effect takes at `τ` for an authority of A, transient or not. -/
theorem authIdx_take_transient {s : State} {c : Ctx} {evs pre : List Ev} {domB : Ctx → Nat} {τ : Nat}
    {l : Ctl} {t : TCtl} {e : Ev} (hrel : CtlRel evs c τ l t) (E : EmitCtx s c evs pre domB dR ua τ)
    (hτ : evs[τ]? = some e) (hctx : e.ctx = c) (hhw : e.ofHw = false) (a : Option Reg) :
    AuthIdx (Execution.ofList evs domB dR (ua0 := ua)) c τ t a
      (authIdxB s c l pre a) := by
  cases a with
  | none => rfl
  | some q =>
    obtain ⟨hsome, hnone⟩ := E.take (l.reg q)
    unfold AuthIdx
    cases hn : newestReceived s c (l.reg q) with
    | none =>
      refine Or.inr ⟨by simp only [authIdxB, hn, E.hlen], fun k msg hk hq hb =>
        hnone hn k msg hk (by rw [hrel.reg]; exact hq) hb⟩
    | some m0 =>
      obtain ⟨j, hj, hev, hq, hnc, hb, hncb, hmax⟩ := hsome m0 hn
      have hjp : pre[j]? = some (.recv c (toMessage m0)) := by rw [E.hpre j hj]; exact hev
      obtain ⟨k, hk, hkp, hjk⟩ := answerIndex_some hjp
      have hkl : k < τ := by
        have := (List.getElem?_eq_some_iff.mp hkp).1
        rw [E.hlen] at this
        exact this
      have hke : evs[k]? = some (.recv c (toMessage m0)) := by rw [← E.hpre k hkl]; exact hkp
      have hkj : k = j := by
        rcases Nat.eq_or_lt_of_le hjk with h | h
        · exact h.symm
        · exfalso
          have hbk : Hb (Execution.ofList evs domB dR (ua0 := ua)) k τ := Hb.po ⟨hkl, _, _, hke, hτ, hctx.symm, rfl, hhw⟩
          have hnck : ¬ (Execution.ofList evs domB dR (ua0 := ua)).CrashBetween k τ := by
            rintro ⟨m, hm, h1, h2⟩
            rcases hm with hm | hm
            · exact hnc m (by have := E.hb k m h1; omega) (E.hb m τ h2) hm
            · exact hncb ⟨m, Or.inr hm, Hb.trans (Hb.po ⟨h, _, _, hev, hke, rfl, rfl, rfl⟩) h1, h2⟩
          rcases hmax k (toMessage m0) hke hq hbk hnck with h' | h'
          · omega
          · have := E.hb k j h'
            omega
      subst hkj
      refine Or.inl ⟨k, toMessage m0, by simp only [authIdxB, hn, hk], hev,
        by rw [← hrel.reg]; exact hq, hb, hncb,
        fun k' msg' he' hq' hb' hnc' => hmax k' msg' he' (by rw [hrel.reg]; exact hq') hb' hnc'⟩

end Gabbro.Core.AB
