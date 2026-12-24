module

public import Core.Lang.M0a.Proofs.Image.Cast.Ends
public import Core.Lang.M0a.Proofs.Image.Several.Text.Again

/-
  The runs of a program of several contexts from the start of the machine: at the first start and at each one after a
  crash the first thread is at the start of context 0 (`Cast.first`), and so no run has a race, at whatever a context
  leaves or takes over (`Cast.legs`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref
open Gabbro.Core.S.Ledger (Sites Sight InWord)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {W : Sites} {tr : S.STrace} {s' : S.SState} {f : Nat}
    {r : S.GReg → Nat} {fl : S.Flags}

/-- The bytes the image was loaded with are those of the program. -/
theorem Cast.Ok.covered (O : Z.Ok img os hw W) {b : Nat} (h1 : 8 * ownWord ≤ b) (h2 : b < 8 * Z.top) :
    S.Ledger.Covered os.loaded b := by
  obtain ⟨n, h3, h4⟩ := O.loaded
  exact ⟨_, h4, h1, Nat.lt_of_lt_of_le h2 h3⟩

/-- **The machine starts at the start of context 0**, whatever the registers hold then. -/
theorem Cast.first (O : Z.Ok img os hw W) (h0 : Z.entry 0 = 0) :
    S.Ledger.From img os hw W (Z.At os) 0 (S.Ledger.Place.begin os f r fl) := fun σ hσ => by
  have hown : ∀ b, 8 * ownWord ≤ b → b < 8 * Z.top → σ.own b := fun b h1 h2 => (hσ.own b).mpr (O.covered h1 h2)
  have hval : ∀ b, σ.own b → σ.val b = 0 := fun b h1 => hσ.val b ((hσ.own b).mp h1)
  obtain ⟨d, h1, h2⟩ := O.begins 0 O.main ⟨0, fun q => S.word (r q), σ.t.flags, fun _ => 0, os.loaded⟩
      h0.symm
    (fun h => absurd rfl h) (fun _ => rfl) rfl
  have h3 : d.rooms [] = [] := by
    cases d with
    | gone b n => exact absurd rfl (h1 b n)
    | _ => rfl
  have hu := O.under 0 O.main
  refine Cast.Way.there (J := []) h2 (fun _ => ⟨[], rfl, fun hl => hl, fun _ => trivial⟩) O.main
    ⟨hσ.buf, hσ.rip, hσ.reg, rfl, fun _ => S.Ledger.word_lt _, hval,
      fun b hb => hown b (Nat.le_trans (Nat.mul_le_mul_left 8 hu.1) hb.1) (O.lands O.main hb), ?_, ?_, ?_⟩
    fun _ => ⟨fun e h4 h5 b h6 => ?_, fun e h4 h5 _ b h6 => ?_, nofun⟩
  · show ∃ r, _ ∧ Rooms _ _ _ (d.rooms []) r
    rw [h3]
    exact ⟨[], rfl, nofun, nofun, nofun, .nil, nofun, nofun, .nil⟩
  · rw [hσ.stand]
    exact fun _ => .inr ⟨f, rfl⟩
  · rw [hσ.deal]
    exact fun _ _ => trivial
  · refine hown b ?_ (O.sheds h4 h5 (.inl h6)).2
    exact Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.le_trans hu.1 (Nat.le_add_right _ _))) (O.sheds h4 h5 (.inl h6)).1
  · have h7 := hown b (Nat.le_trans (Nat.mul_le_mul_left 8 (O.under e h4).1) h6.1) (O.lands h4 h6)
    exact ⟨h7, hval b h7⟩

/-- **No run of a program of several contexts has a race**, whatever its lines are, the host answers and the parties do,
    and however often the machine crashes. -/
theorem Cast.legs (O : Z.Ok img os hw W) (h0 : Z.entry 0 = 0) (hF : S.Ledger.Firm img os hw)
    (hr : S.SRun img os hw (S.SState.start os) tr s')
    (hout : S.OutsideKeeps tr img hw hw.confined)
    (hmap : ∀ n args r, os.maps n args r = img.io.maps n args r)
    (hun : ∀ n args, os.unmaps n args = img.io.unmaps n args) (hdis : S.Ledger.Apart os) :
    S.RaceFree tr img ∧ S.LockExclusive tr img ∧ S.LockDiscipline tr img := by
  have h1 : ∀ r fl, S.Ledger.From img os hw W S.Ledger.Never 0 (S.Ledger.Place.begin os 0 r fl) := fun r fl σ hσ =>
    S.Ledger.Safe.closed (fun _ _ h _ => h.case O) (Cast.first O h0 σ hσ)
  obtain ⟨_, h2⟩ := S.Ledger.From.runs hF h1 hr hout hmap hun hdis
  exact ⟨h2.raceFree, h2.lockExclusive, h2.lockDiscipline⟩

end Gabbro.Core.Lang.M0a.OnS
