module

public import Core.Trusted.Proofs.AB.Several.Next.Adds
public import Core.Trusted.Proofs.AB.Several.Next.Carried

/-
  A context whose last event is a plain load of a whole word may find any word there that machine B lets a load find:
  what it did before is the same (`Thread.other_word`). A contended word can so be read as it was before another context
  wrote it, which no order of the accesses explains.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x y : Execution} {code : Code} {hw : Hw} {c : Ctx} {n : Nat}

/-- An event of a context that goes on by itself: no end, no loss of control, no transient run. -/
def Ev.goesOn : Ev → Bool
  | .endCtx .. | .crash | .crashWarm | .resetDev .. | .glitch .. | .glitchPc .. | .undSet .. | .spec .. => false
  | _ => true

/-- The last load of a context finds the word `v` of the update `rf` where it found another one. -/
theorem Thread.other_word (T : Peers x y n) (hf : ∀ k, y.free k = none)
    (hr : ∀ pc op r k off v o ty w, code.instr pc ≠ some (.rmw op r k off v o ty w))
    {k : Handle} {ev : Event} {d v : Nat} {rf : Option Nat} (hk : ev.kind = .read) (hp : ev.part = {})
    (hv : ReadValue y ev.loc rf v) (hw' : ∀ w, rf = some w → w < n) {t : TCtl} {pre post : List (Nat × Ev)}
    (hn : ∀ p ∈ pre, p.1 < n ∧ p.2.goesOn = true)
    (h : Thread x code hw c t (pre ++ (n, .access k ev none d) :: post)) :
    Thread y code hw c t (pre ++ [(n, .access k { ev with value := v, rf := rf } none d)]) := by
  have L := T.carried hf
  generalize hl : pre ++ (n, Ev.access k ev none d) :: post = l at h
  induction h generalizing pre with
  | done t => cases pre <;> cases hl
  | silent dm w h1 h2 h3 h4 h5 _ h6 ih =>
    subst hl
    cases pre with
    | nil => cases h6 with
      | silent _ _ h7 => cases h7
      | emit _ _ h7 => cases h7
    | cons p pre =>
      have hi := (hn p List.mem_cons_self).1
      have h7 := ih hn rfl
      rw [show nextIndex x (p :: pre ++ (n, Ev.access k ev none d) :: post) = p.1 from rfl] at h3 h4 h5 h7
      rw [← L.view _ (Nat.le_of_lt hi), ← L.touchOf _ _ (Nat.le_of_lt hi)] at h7
      exact .silent dm w h1 h2 (L.silent hi h3) (L.domainAt hi h4) ((L.uarchAt (Nat.le_of_lt hi) _).trans h5)
        (L.lateAt _) h7
  | @emit u _ _ _ _ _ dm w h1 h2 h3 h4 h5 _ ih =>
    subst h5
    cases pre with
    | nil =>
      cases hl
      simp only [← L.view _ (Nat.le_refl n), ← L.uarchAt (Nat.le_refl n)] at h3
      cases h3 with
      | load r k' off order ty width rf' v' lb h6 h7 h8 =>
        obtain ⟨lb', h9⟩ := cellLabel_exists y n ((u.atJoin code.joinAt).cap k')
        have h10 := Emits.load (hw := hw) (dur := fun ins' => hw.dur ins' (y.uarchAt n (hw.timingCell dm))
          (u.view y n ins')) (c := c) r k' off order ty width rf v lb' hv hw' h9
        have hb : width.bytes (u.atJoin code.joinAt).reg = {} := hp
        rw [hb] at h10 ⊢
        exact .emit dm _ h1 h2 h10 (T.domainAt h4) rfl (.done _)
      | store => cases hk
      | rmw => cases hk
      | rmwFail => exact absurd h2 (hr _ _ _ _ _ _ _ _ _)
    | cons p pre =>
      cases hl
      have hi := (hn _ List.mem_cons_self).1
      have h7 := ih (fun q hq => hn q (List.mem_cons_of_mem _ hq)) rfl
      simp only [← L.view _ (Nat.le_of_lt hi), ← L.touchOf _ _ (Nat.le_of_lt hi)] at h3 h7
      exact .emit dm _ h1 h2 (L.emits hi h3) (L.domainAt hi h4) (L.uarchAt (Nat.le_of_lt hi) _) h7
  | tick h1 h2 _ ih =>
    cases pre with
    | nil => cases hl
    | cons p pre =>
      cases hl
      exact .tick h1 h2 (ih (fun q hq => hn q (List.mem_cons_of_mem _ hq)) rfl)
  | touch h1 h2 _ ih =>
    cases pre with
    | nil => cases hl
    | cons p pre =>
      cases hl
      rw [← L.uarchAt (Nat.le_of_lt (hn _ List.mem_cons_self).1)]
      exact .touch h1 h2 (ih (fun q hq => hn q (List.mem_cons_of_mem _ hq)) rfl)
  | answer _ ih =>
    cases pre with
    | nil => cases hl
    | cons p pre =>
      cases hl
      exact .answer (ih (fun q hq => hn q (List.mem_cons_of_mem _ hq)) rfl)
  | _ =>
    cases pre with
    | nil => cases (List.cons.inj hl).1
    | cons p pre =>
      have h8 := (hn _ List.mem_cons_self).2
      rw [(List.cons.inj hl).1] at h8
      cases h8

end Gabbro.Core.Axiomatic
