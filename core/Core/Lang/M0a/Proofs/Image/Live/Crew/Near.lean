module

public import Mathlib.SetTheory.Ordinal.Family
public import Core.Lang.M0a.Proofs.Image.Several.Text.Kind

/-
  The threads that come to their end whatever they are told (`Ends`), if those they wait for do: each has a rank
  (`Near`), and every instruction leads to a thread of smaller rank, but in the loop of a lock, where a thread keeps its
  rank until it is served.
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

variable {Γ : Type}

/-- The thread `k`, which sees `σ`, has the rank `r`: its next instruction leads only to threads of smaller rank, or it
    is in the loop `L` of a lock, and has a smaller rank once it is served. -/
inductive Near (img : SImage) (os : Os) (hw : SHw) (W : Sites) (G : Trail Γ) :
    Ordinal.{0} → Option Lap → Walk Γ → Sight → Prop
  | goes {r : Ordinal.{0}} {P : Walk Γ → Sight → Prop} {k : Walk Γ} {σ : Sight} (rk : Walk Γ → Sight → Ordinal.{0})
      (fm : Walk Γ → Sight → Option Lap) : Goes img os hw W G P k σ → (∀ j τ, P j τ → rk j τ < r) →
      (∀ j τ, P j τ → Near img os hw W G (rk j τ) (fm j τ) j τ) → Near img os hw W G r none k σ
  | loop {r : Ordinal.{0}} {P : Walk Γ → Sight → Prop} {k : Walk Γ} {σ : Sight} {L : Lap}
      (rk : Walk Γ → Sight → Ordinal.{0}) (fm : Walk Γ → Sight → Option Lap) : L.Good img W P k → L.Here σ →
      (∀ j τ, P j τ → rk j τ < r) → (∀ j τ, P j τ → Near img os hw W G (rk j τ) (fm j τ) j τ) →
      Near img os hw W G r (some L) k σ

section

variable (img : SImage) (os : Os) (hw : SHw) (W : Sites) (G : Trail Γ)

/-- The threads of a rank below `r`. -/
def Below (r : Ordinal.{0}) (k : Walk Γ) (σ : Sight) : Prop := ∃ r' < r, ∃ f, Near img os hw W G r' f k σ

/-- The threads that have a rank. -/
def Ends (k : Walk Γ) (σ : Sight) : Prop := ∃ r f, Near img os hw W G r f k σ

end

variable {img : SImage} {os : Os} {hw : SHw} {W : Sites} {G : Trail Γ} {k : Walk Γ} {σ : Sight} {L : Lap}
  {r : Ordinal.{0}}

theorem Near.next (h : Near img os hw W G r none k σ) : Goes img os hw W G (Below img os hw W G r) k σ := by
  cases h with
  | goes rk fm h1 h2 h3 => exact h1.mono fun j τ h => ⟨rk j τ, h2 j τ h, fm j τ, h3 j τ h⟩

theorem Near.lap (h : Near img os hw W G r (some L) k σ) : L.Good img W (Below img os hw W G r) k ∧ L.Here σ := by
  cases h with
  | loop rk fm h1 h0 h2 h3 => exact ⟨h1.mono fun j τ h => ⟨rk j τ, h2 j τ h, fm j τ, h3 j τ h⟩, h0⟩

theorem Near.of_loop (h : L.Good img W (Below img os hw W G r) k) (h0 : L.Here σ) :
    Near img os hw W G r (some L) k σ := by
  classical
  have key : ∀ (j : Walk Γ) (τ : Sight), ∃ q : Ordinal.{0} × Option Lap, Below img os hw W G r j τ →
      q.1 < r ∧ Near img os hw W G q.1 q.2 j τ := fun j τ => by
    by_cases h : Below img os hw W G r j τ
    · obtain ⟨r', h1, f, h2⟩ := h
      exact ⟨(r', f), fun _ => ⟨h1, h2⟩⟩
    · exact ⟨(0, none), fun h1 => absurd h1 h⟩
  choose q hq using key
  exact .loop (fun j τ => (q j τ).1) (fun j τ => (q j τ).2) h h0 (fun j τ h => (hq j τ h).1) fun j τ h => (hq j τ h).2

/-- One rank is above those of all threads that have one. -/
theorem ranks (img : SImage) (os : Os) (hw : SHw) (W : Sites) (G : Trail Γ) : ∃ (r : Ordinal.{0})
    (rk : Walk Γ → Sight → Ordinal.{0}) (fm : Walk Γ → Sight → Option Lap), ∀ j τ, Ends img os hw W G j τ →
      rk j τ < r ∧ Near img os hw W G (rk j τ) (fm j τ) j τ := by
  classical
  have key : ∀ (j : Walk Γ) (τ : Sight), ∃ q : Ordinal.{0} × Option Lap, Ends img os hw W G j τ →
      Near img os hw W G q.1 q.2 j τ := fun j τ => by
    by_cases h : Ends img os hw W G j τ
    · obtain ⟨r', f, h2⟩ := h
      exact ⟨(r', f), fun _ => h2⟩
    · exact ⟨(0, none), fun h1 => absurd h1 h⟩
  choose q hq using key
  refine ⟨⨆ x : Walk Γ × Sight, Order.succ (q x.1 x.2).1, fun j τ => (q j τ).1, fun j τ => (q j τ).2, fun j τ h =>
    ⟨(Order.lt_succ _).trans_le ?_, hq j τ h⟩⟩
  exact Ordinal.le_iSup (fun x : Walk Γ × Sight => Order.succ (q x.1 x.2).1) (j, τ)

/-- **The threads that come to their end** are a set a text can be followed with. -/
theorem Ends.kind : Kind img os hw W G (Ends img os hw W G) where
  of h :=
    let ⟨r, rk, fm, h1⟩ := ranks img os hw W G
    ⟨r, none, .goes rk fm h (fun j τ h => (h1 j τ h).1) fun j τ h => (h1 j τ h).2⟩
  loop h :=
    let ⟨r, rk, fm, h1⟩ := ranks img os hw W G
    let ⟨L, h2, h3⟩ := h
    ⟨r, some L, .loop rk fm h2 h3 (fun j τ h => (h1 j τ h).1) fun j τ h => (h1 j τ h).2⟩

end Gabbro.Core.S.Ledger
