module

public import Core.Trusted.Proofs.AB.Sim.Silent
public import Core.Trusted.Proofs.AB.Runtime.Seen
public import Core.Trusted.Proofs.AB.Inv.ValuesAuthBase
public import Core.Trusted.Proofs.AB.Runtime.Seen.ReadsAtIn

/-
  The facts at a point of an A run that the simulation of an event-producing step uses (`EmitCtx`), and the
  two value facts B demands: the value A reads is the value of the update the reading names, or zero
  (`ReadValue`), and a word A reads
  besides an access shows the update the reading names, the latest surviving one, or zero, as B's coherence
  demands (`ReadsAt`).
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}


/-- The value A holds in a word is the value of the update the events `pre` name, or zero when they name none. -/
theorem readValue_vis {s : State} {evs pre : List Ev} {domB : Ctx → Nat} {τ : Nat} (hvis : VisInv s pre)
    (hpre : ∀ k, k < τ → pre[k]? = evs[k]?) (hlen : pre.length = τ)
    (huw : ∀ (l v i : Nat), pre[i]? ≠ some (Ev.undWrite l v)) (addr : Loc) :
    ReadValue (Execution.ofList evs domB dR (ua0 := ua)) addr (visibleUpdate s.durRegion pre addr) (s.word addr) := by
  rw [hvis.word addr]
  exact readValue_in hpre hlen huw addr

/-- The update a word shows is an update among the events read so far, and A's word holds its value. -/
theorem shown_update {s : State} {c : Ctx} {evs pre : List Ev} {domB : Ctx → Nat} {τ : Nat}
    (E : EmitCtx s c evs pre domB dR ua τ) {addr : Loc} {i : Nat} (hv : visibleUpdate s.durRegion pre addr = some i) :
    i < τ ∧ ((∃ h e a d, evs[i]? = some (.access h e a d) ∧ e.kind.writes = true ∧ e.loc = addr ∧
        e.value = s.word addr) ∨
      (((∃ c base size gen owner label kind purpose dur ly shp,
          evs[i]? = some (.alloc c base size gen owner label kind purpose dur ly shp)) ∨
        (∃ c h, evs[i]? = some (.erase c h))) ∧ s.word addr = 0) ∨
      (∃ l' w h e, evs[i]? = some (.drainDev l') ∧ l' = addr ∧ evs[w]? = some (.devWrite h e) ∧
        e.kind.writes = true ∧ e.loc = addr ∧ e.value = s.word addr ∧ w < i ∧
        (∀ w' h' e', w < w' → w' < i → evs[w']? = some (.devWrite h' e') →
          e'.kind.writes = true → e'.loc ≠ addr ∨
            ∃ k, w' < k ∧ k < i ∧ (evs[k]? = some (.drainDev addr) ∨ evs[k]? = some .crash ∨
              (∃ d, evs[k]? = some (.resetDev d)) ∨
              (∃ v, evs[k]? = some (.drainDevTo h' e' v) ∧ identAlive (fun j => evs[j]?) addr h' e' w' (k + 1) = false)))) ∨
      (∃ h e v w, evs[i]? = some (.drainDevTo h e v) ∧ e.loc = addr ∧ evs[w]? = some (.devWrite h e) ∧
        e.kind.writes = true ∧ e.loc = addr ∧ v = s.word addr ∧ w < i) ∨
      (∃ c base size gen owner label kind purpose dur ly shp content,
          evs[i]? = some (.allocFresh c base size gen owner label kind purpose dur ly shp content) ∧
            base ≤ addr ∧ addr < base + size ∧ content addr = s.word addr) ∨
      (∃ l, (Execution.ofList evs domB dR (ua0 := ua)).ResetsAt i l ∧ s.word addr = 0) ∨
      evs[i]? = some (.fault addr (s.word addr))) := by
  obtain ⟨hlt, hdisj⟩ := shownUpdate_vis (domB := domB) (dR := dR) E.vis E.hpre E.hlen E.noUnd hv
  refine ⟨hlt, ?_⟩
  rcases hdisj with h | h | ⟨l', w, hh, ee, he1, hl'eq, he2, hw2, hl2, hval, hlt2, hlast, -, -, -, -⟩ |
    ⟨hh, ee, vv, ww, he1, hloc1, he2, hw2t, hl2, hval, hlt, -⟩ |
    ⟨c, base, size, gen, owner, label, kind, purpose, dur, ly, shp, content, hev, hb1, hb2, hval⟩ |
    ⟨l, hres, h0⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨l', w, hh, ee, he1, hl'eq, he2, hw2, hl2, hval, hlt2, hlast⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hh, ee, vv, ww, he1, hloc1, he2, hw2t, hl2, hval, hlt⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, base, size, gen, owner, label, kind, purpose, dur, ly, shp,
      content, hev, hb1, hb2, hval⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, hres, h0⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

/-- The value A reads is the value of the update the reading names, or zero when it names none. -/
theorem readValue_of {s : State} {c : Ctx} {evs pre : List Ev} {domB : Ctx → Nat} {τ : Nat}
    (E : EmitCtx s c evs pre domB dR ua τ) (addr : Loc) :
    ReadValue (Execution.ofList evs domB dR (ua0 := ua)) addr (visibleUpdate s.durRegion pre addr) (s.word addr) :=
  readValue_vis E.vis E.hpre E.hlen E.noUnd addr

end Gabbro.Core.AB
