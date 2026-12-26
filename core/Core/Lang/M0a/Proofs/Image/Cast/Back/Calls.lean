module

public import Core.Lang.M0a.Proofs.Image.Cast.Back.Turn
public import Core.Lang.M0a.Proofs.Image.Cast.Runs
public import Core.Lang.M0a.Proofs.Image.Several.Text.History

/-
  The history of a run of a program of several contexts (`Cast.history`), and the first thing read off it: every call to
  the host is one its declarations name (`Cast.named`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (How Sites Sight Book Annals Tales)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {s s' : S.SState} {e : S.SEv}
  {γ γ' : Nat → Tale} {j k n r : Nat} {args : List Nat} {ps : List S.Pending} {o : How} {μ ν : Sight} {t t' : S.Thread}
  {tr : S.STrace}

/-- **Every run of a program of several contexts has one history**: the books, what its threads told, and the states. -/
theorem Cast.history (O : Z.Ok img os hw Q) (h0 : Z.entry 0 = 0) (hF : S.Ledger.Firm img os hw)
    (hr : S.SRun img os hw (S.SState.start os) tr s') (hout : S.OutsideKeeps tr img hw hw.confined)
    (hmap : ∀ n args r, os.maps n args r = img.io.maps n args r)
    (hun : ∀ n args, os.unmaps n args = img.io.unmaps n args) (hdis : S.Ledger.Apart os) :
    ∃ γ K S, Annals (Z.trail img os Q) tr img os hw Q (Z.start 0) tr.length γ K S ∧ S tr.length = s' ∧
      s'.stopping = [] ∧ ∃ D, Tales (Z.trail img os Q).shut tr img os hw Q (γ tr.length) D tr.length (K tr.length) s' :=
  S.Ledger.From.history hF (fun l b h2 h3 => (O.latched.of h2).elim
    (fun ⟨x, h4, h5⟩ => have h6 := O.latched.still h4 O.main h5; O.covered h6.1 h6.2.1)
    fun h4 => absurd h3 (Nat.not_lt_of_le h4.2))
    (fun r fl σ hσ => Cast.Can.shut O (Cast.first O h0 σ hσ)) hr hout hmap hun hdis

/-- The declarations of the image name the call `n`. -/
def Declares (img : S.SImage) (os : S.Os) (n : Nat) (args : List Nat) : Prop :=
  (img.io.output n args).isSome ∨ (img.io.input n args).isSome ∨ img.io.mapsKind n args ∨
    (img.io.grants n args).isSome ∨ (img.io.revokes n args).isSome ∨ img.io.spawns n = true ∨ os.exits n = true ∨
    img.io.stops n = true ∨ (img.io.unmaps n args).isSome ∨ (img.io.awaits n args).isSome ∨
    (img.io.commits n args).isSome

/-- A call of a thread is one the declarations name. -/
theorem Cast.Turn.named (O : Z.Ok img os hw Q) (h : Z.Turn img os hw Q s (.call j n args r ps) s' γ γ' k o μ ν t t') :
    Declares img os n args := by
  have he := h.stepped.tame
  cases (show ps = [] from he)
  obtain ⟨u, h2, _, h4, h5, h6, _⟩ := S.Ledger.step_call h.stepped.step
  have h3 : ∃ u, s.threads j = some u ∧ img.code u.rip = some .syscall := by
    have h8 := h.stepped.step
    cases h8 with
    | call h9 _ h10 => exact ⟨_, h9, h10⟩
  obtain ⟨u', h8, h3⟩ := h3
  cases h8.symm.trans h2
  have h7 := h.stepped.how
  cases congrArg Prod.fst (Option.some.inj h7)
  cases h2.symm.trans h.stepped.before
  have hreg : μ.t.reg = t.reg := by rw [h.sees]; rfl
  have hrip : μ.t.rip = t.rip := by rw [h.sees]; rfl
  subst h4
  have num : ∀ {m n a}, Asks img μ m n a → t.reg .rax = n := fun h => (congrFun hreg _).symm.trans h.num
  have code : img.code μ.t.rip = some .syscall := by rw [hrip]; exact h3
  have looks : ∀ {q}, μ.t.reg .rdx = 1 → Asks img μ none 9 q → Declares img os (t.reg .rax) args := fun h1 h2 => by
    rw [num h2, Declares, O.host.io]
    refine .inr (.inl ?_)
    have h8 : args.getD 2 0 = 1 := by
      rw [h5, ← h1, hreg]
      rfl
    show (if 9 = 0 then some (args.getD 0 0) else if 9 = 9 ∧ args.getD 2 0 ≠ 0 then some (args.getD 0 0)
      else none).isSome = true
    rw [if_neg (Nat.succ_ne_zero 8), if_pos ⟨rfl, by rw [h8]; exact Nat.one_ne_zero⟩]
    rfl
  rcases h.tale with ⟨v, _, ha⟩ | ⟨h1, _⟩
  · generalize ({ γ j with line := v } : Tale) = g at ha
    generalize γ' j = g' at ha
    cases ha with
    | held h1 | drop h1 | given h1 | enter h1 | leave h1 | lent h1 | noted h1 | lock _ h1 | unlock _ h1 =>
      exact absurd code h1.code
    | look h1 h2 | miss h1 h2 => exact looks h2 h1
    | send h1 =>
      rw [num h1, Declares, O.host.io]
      exact .inl rfl
    | wait h1 | intr h1 =>
      rw [num h1, Declares, O.host.io]
      exact .inr (.inl rfl)
    | map h1 | noRoom h1 =>
      rw [num h1, Declares, O.host.io]
      exact .inr (.inr (.inl (.inl rfl)))
    | started _ _ _ h1 | refused _ _ _ h1 =>
      rw [num h1, Declares, O.host.io]
      exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
    | exit h1 =>
      rw [num h1, Declares, O.host.io]
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ((O.host.exits 4).mpr rfl)))))))
    | unmap h1 =>
      rw [num h1, Declares, O.host.io]
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
    | joined _ _ _ h1 =>
      rw [num h1, Declares, O.host.io]
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
    | asked h1 | denied h1 =>
      rw [num h1, Declares, O.host.io]
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))
  · exact absurd code h1.1.2

/-- **Every call of a run is one the declarations name.** -/
theorem Cast.named {γ : Nat → Nat → Tale} {K : Nat → Book} {S : Nat → S.SState} {g : Tale} {i : Nat}
    (O : Z.Ok img os hw Q) (h : Annals (Z.trail img os Q) tr img os hw Q g tr.length γ K S)
    (hi : tr[i]? = some (s, .call j n args r ps)) : Declares img os n args := by
  obtain ⟨rfl, h1⟩ := h.passed i (List.getElem?_eq_some_iff.mp hi).1 _ _ hi
  rcases h1.goes with ⟨h2, _⟩ | ⟨h2, _, _, h3⟩
  · cases h2
  · rcases Cast.turn h3 h1.step h2 with ⟨h4, _⟩ | ⟨k, o, μ, ν, t, t', h4, _⟩
    · cases h4
    · exact h4.named O

end Gabbro.Core.Lang.M0a.OnS
