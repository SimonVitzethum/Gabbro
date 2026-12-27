module

public import Core.Lang.M0a.Proofs.NonVacuous.Secret.Zero

/-
  A program that writes no word reads zero on machine B too, where the outside writes zeros: a read names the update it
  reads from, or none, and every update there can be left a zero.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.Axiomatic

/-- An event a program that writes no word may have: its accesses are reads, its new memory is zero. -/
def readsOnly : Ev → Bool
  | .access _ e _ _ => e.kind == .read
  | .allocFresh .. => false
  | _ => true

theorem emits_reads {x : Execution} {hw : Hw} {dur : Instr → Nat} {c : Ctx} {i : Nat} {t t' : TCtl} {ins : Instr}
    {e : Ev} (hf : hw.zeroesFresh = true) (hi : writesNone ins = true) (h : Emits x hw dur c i t ins e t') :
    readsOnly e = true := by
  cases h <;> first
    | rfl
    | cases hi; done
    | rename hw.zeroesFresh = false => h1
      rw [hf] at h1
      cases h1

/-- Every event of its threads is one. -/
theorem thread_reads {x : Execution} {code : Code} {hw : Hw} {c : Ctx} {t : TCtl} {evs : List (Nat × Ev)}
    (hc : ∀ pc i, code.instr pc = some i → writesNone i = true) (hf : hw.zeroesFresh = true)
    (h : Thread x code hw c t evs) : ∀ q ∈ evs, readsOnly q.2 = true := by
  have head : ∀ {i e} {evs : List (Nat × Ev)}, readsOnly e = true → (∀ q ∈ evs, readsOnly q.2 = true) →
      ∀ q ∈ (i, e) :: evs, readsOnly q.2 = true := fun h h' q hq => by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h
    · exact h' q hq
  have tail : ∀ {dm i t} {evs : List (Nat × Ev)}, Ended x hw c dm i t evs → ∀ q ∈ evs, readsOnly q.2 = true :=
    fun h q hq => by rcases h.1 q hq with ⟨m, h1⟩ | h1 | h1 <;> rw [h1] <;> rfl
  induction h with
  | done => exact fun q hq => by cases hq
  | silent _ _ _ _ _ _ _ _ _ ih => exact ih
  | emit _ _ _ h1 h _ _ _ ih => exact head (emits_reads hf (hc _ _ h1) h) ih
  | tick _ _ _ ih | touch _ _ _ ih | spec _ _ _ _ _ _ _ ih | answer _ ih | crash _ _ ih | resetDev _ ih
  | crashWarm _ _ ih | glitch _ _ _ ih | undSet _ _ _ ih | glitchPc _ _ _ _ ih => exact head rfl ih
  | stop _ _ _ _ h => exact head rfl (tail h)
  | stopCrash _ _ _ _ h _ _ ih | stopCrashWarm _ _ _ _ h _ _ ih | stopResetDev _ _ _ _ h _ ih =>
    refine head rfl fun q hq => ?_
    rcases List.mem_append.mp hq with hq | hq
    · exact tail h q hq
    · exact head rfl ih q hq

variable {code : Code} {hw : Hw} {outside device : Ctx → Bool} {clearance dom : Ctx → Nat} {t₀ : Ctx → TCtl}
  {ua : Nat → Nat} {x : Execution}

/-- In every execution in which the outside writes zeros, the accesses of the program have the value zero. -/
theorem execution_zero (hc : ∀ pc i, code.instr pc = some i → writesNone i = true) (H : Shut hw)
    (hx : ExecutionOfFrom code hw outside device clearance dom t₀ (fun _ => 0) ua x)
    (hz : ∀ i h e a d, x.event i = some (.access h e a d) → outside e.ctx = true → e.kind.writes = true → e.value = 0)
    {i : Nat} {h : Handle} {e : Event} {a : Option Nat} {d : Nat} (he : x.event i = some (.access h e a d))
    (ho : outside e.ctx = false) : e.value = 0 := by
  have hx' := hx
  obtain ⟨hi, -, -, -, hr, hfa, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hd1, hd2, -, ht, -⟩ := hx'
  have reads : ∀ {j h e a d}, x.event j = some (.access h e a d) → outside e.ctx = false →
      e.kind = .read ∧ ∃ v, ReadValue x e.loc e.rf v ∧ e.value = e.part.keep v := fun {j h e a d} he ho => by
    obtain ⟨evs, h1, h2, -⟩ := ht e.ctx
    have hm := h1.1 j _ he (.inl ⟨rfl, rfl⟩)
    have hk : e.kind = .read := eq_of_beq (thread_reads hc H.fresh (h2 ho).1 _ hm)
    exact ⟨hk, thread_access_readValue (h2 ho).1 _ hm _ _ _ _ rfl hk⟩
  obtain ⟨hk, v, h1, h2⟩ := reads he ho
  cases hrf : e.rf with
  | none =>
    rw [hrf] at h1
    have h3 : v = 0 := h1.trans (by
      unfold Execution.seedVal
      rw [hi]
      split
      · exact ite_self 0
      · rfl)
    rw [h2, h3]
    exact Bytes.keep_zero _
  | some w =>
    rcases hr.readsFrom i h e a d w he hrf with ⟨h', e', a', d', h3, h4, -, -, -, -, h5⟩ | ⟨-, -, -, h5⟩ |
      ⟨v, h3, -⟩ | ⟨_, _, _, _, h3, -⟩ | ⟨_, _, _, _, h3, -⟩ |
      ⟨c, base, size, gen, owner, label, kind, purpose, dd, ly, shp, content, h3, -⟩ | ⟨-, -, -, h5⟩
    · rw [h5 hk]
      cases ho' : outside e'.ctx with
      | true =>
        rw [hz w _ _ _ _ h3 ho' h4]
        exact Bytes.keep_zero _
      | false =>
        rw [(reads h3 ho').1] at h4
        cases h4
    · exact h5 hk
    · exact (hfa _ _ _ h3).elim (fun h => absurd (H.faults.symm.trans h) nofun)
        fun h => absurd (H.steady.symm.trans h) nofun
    · exact absurd (H.coherent.symm.trans (hd1 _ _ h3).1) nofun
    · exact absurd (H.coherent.symm.trans (hd2 _ _ _ _ h3).1) nofun
    · obtain ⟨evs, h4, h5, h6⟩ := ht c
      have hm := h4.1 w _ h3 (.inl ⟨rfl, rfl⟩)
      cases ho' : outside c with
      | false => cases thread_reads hc H.fresh (h5 ho').1 _ hm
      | true =>
        rcases h6 ho' _ hm with ⟨_, h7⟩ | ⟨_, _, h7, -⟩ | ⟨_, _, h7, -⟩ | h7 | h7 | ⟨_, _, _, _, _, _, _, -, h7, -⟩ |
          ⟨_, _, _, _, _, _, _, _, -, -, h7, -⟩ | ⟨_, _, _, h7, -⟩ | ⟨_, _, _, h7, -⟩ | ⟨_, _, _, h7, -⟩ | ⟨_, _, h7⟩ |
          ⟨_, h7⟩ <;> first
          | cases h7; done
          | exact absurd (H.fresh.symm.trans h7) nofun
    · exact h5 hk

end Gabbro.Core.Lang.M0a
