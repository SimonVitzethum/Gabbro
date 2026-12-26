module

public import Core.Lang.M0a.Proofs.Image.Live.Crew.Able

/-
  A chosen thread is ripe: in the loop of a lock at which no other thread stands it is the first in the queue
  (`Rated.led`), and where it waits for another thread, that one has ended.
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

variable {Γ : Type} {tr : STrace} {img : SImage} {os : Os} {hw : SHw} {W : Sites} {G : Trail Γ} {tag : Γ → Nat}
  {R : Rates Γ} {S : Nat → Sight} {D : Nat → Deal} {B : Book} {s : SState} {k : Nat} {t : Thread} {σ : Sight} {L : Lap}

/-- **A thread at the lock no other one stands at** is served. -/
theorem Rated.led (h : Rated tr img os hw W G tag R S D B s) (hk : Up s k) (hl : R.lap k = some L)
    (hq : ∀ j, Up s j → j ≠ k → (S j).stand L.l = .out) : Ripe img os W R s S k := by
  obtain ⟨tr', hon⟩ := Onward.some_ (s := s) (s' := s) (e := .crash) h.kept.cold nofun
  have hw' := h.kept.world _ hon.back.1
  have ho := h.kept.ordered _ hon.back.1
  have sees := h.kept.sees _ hon.back.1
  refine ⟨hk, ?_⟩
  rw [hl]
  obtain ⟨u, g6, g7⟩ := id hk
  obtain ⟨g8, g9⟩ := (hl ▸ h.near k hk).lap
  have g10 := (sees k u g6 g7).stand L.l
  rw [g9.stand, g8.stand] at g10
  obtain ⟨_, n₁, n₂, g11, g12⟩ := g10
  have g13 : n₁ = [] := by
    cases n₁ with
    | nil => rfl
    | cons x n₁ =>
      have g14 := (ho.ring L.l).one
      have g15 : x ∈ (B.ring L.l).line := by rw [g11]; exact List.mem_cons_self
      rw [g11] at g14
      have g16 : x ≠ k := fun he => by
        subst he
        exact absurd (List.mem_append_right n₁ List.mem_cons_self) (List.nodup_cons.mp g14).1
      have g17 : Up s x := (hw'.runs x).mp ((ho.ring L.l).live x g15)
      obtain ⟨u', g3, g4⟩ := id g17
      have g5 := (sees x u' g3 g4).stand L.l
      rw [hq x g17 g16] at g5
      exact absurd g15 g5
  show wordOf s.mem (W.turn L.l) = L.v
  rw [(hw'.words L.l).turn, g12, g13]
  rfl

end Gabbro.Core.S.Ledger
