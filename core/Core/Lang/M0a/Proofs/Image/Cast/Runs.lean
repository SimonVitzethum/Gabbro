module

public import Core.Lang.M0a.Proofs.Image.Cast.Ends
public import Core.Lang.M0a.Proofs.Image.Several.Text.Again

/-
  The runs of a program of several contexts from the start of the machine: at the first start and at each one after a
  crash the first thread is at the start of context 0 (`Cast.first`), and so no run has a race,
  no lock is held by two threads, and each is taken and left in its order (`Cast.legs`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref
open Gabbro.Core.S.Ledger (Sites Sight InWord)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {W : Sites} {tr : S.STrace} {s' : S.SState} {k : Nat}
    {r : S.GReg → Nat} {fl : S.Flags}

/-- The bytes the image was loaded with are those of the program. -/
theorem Cast.Ok.covered (O : Z.Ok img os hw W) {b : Nat} (h1 : 8 * ownWord ≤ b) (h2 : b < 8 * Z.top) :
    S.Ledger.Covered os.loaded b := by
  obtain ⟨n, h3, h4⟩ := O.loaded
  exact ⟨_, h4, h1, Nat.lt_of_lt_of_le h2 h3⟩

/-- **The machine starts at the start of context 0**, whatever the registers hold then: the first thread is one of `S'`
    if those at the first line of context 0 are. -/
theorem Cast.begins {S' : S.Ledger.Walk Tale → Sight → Prop} (O : Z.Ok img os hw W) (h0 : Z.entry 0 = 0)
    (hS : ∀ {p}, Z.Way 0 (Mid.first (Z.tree 0) (Z.regs 0)) (.first (Z.img 0).marked) p →
      Z.Fed os W S' 0 (Mid.first (Z.tree 0) (Z.regs 0)) (.first (Z.img 0).marked) p) :
    S.Ledger.Into S' ⟨Z.start 0, 0⟩ (S.Ledger.Place.begin os W r fl) := by
  have A := O.latched
  have own : ∀ b, 8 * ownWord ≤ b → b < 8 * Z.top → (∀ x, Z.Has x → ¬ InWord (Z.latch x) b) →
      (S.Ledger.Place.begin os W r fl).own b := fun b h1 h2 h3 => ⟨O.covered h1 h2, fun l h4 =>
    (A.of h4).elim (fun ⟨x, h5, h6⟩ => h3 x h5 h6) fun h5 => Nat.not_lt_of_le h5.1 h2⟩
  refine O.enters O.main hS ⟨fun h1 => absurd rfl h1, fun _ => S.Ledger.word_lt _, fun b hb => ?_, fun _ _ => rfl,
    fun _ => rfl, fun _ _ => trivial, fun _ d h2 h3 b hb => ⟨?_, rfl⟩⟩ h0.symm
  · exact own b (Nat.le_trans (Nat.mul_le_mul_left 8 (O.under 0 O.main).1) hb.1) (O.lands O.main hb)
      fun x hx h1 => word_lands (A.lands x hx 0 O.main) h1 hb
  · have h5 := O.sheds h2 h3 hb
    exact own b h5.1 h5.2.1 fun x hx h6 => hb.elim (fun h7 => A.kid x hx d h2 h3 (S.Ledger.word_same h6 h7))
      (word_lands (A.lands x hx d h2) h6)

theorem Cast.first (O : Z.Ok img os hw W) (h0 : Z.entry 0 = 0) :
    S.Ledger.From img os hw W (Z.trail img os W) ⟨Z.start 0, 0⟩ (S.Ledger.Place.begin os W r fl) :=
  Cast.begins O h0 Cast.Way.there

/-- **No run of a program of several contexts has a race**, whatever its lines are, the host answers and the parties do,
    and however often the machine crashes. -/
theorem Cast.legs (O : Z.Ok img os hw W) (h0 : Z.entry 0 = 0) (hF : S.Ledger.Firm img os hw)
    (hr : S.SRun img os hw (S.SState.start os) tr s')
    (hout : S.OutsideKeeps tr img hw hw.confined)
    (hmap : ∀ n args r, os.maps n args r = img.io.maps n args r)
    (hun : ∀ n args, os.unmaps n args = img.io.unmaps n args) (hdis : S.Ledger.Apart os) :
    S.RaceFree tr img ∧ S.LockExclusive tr img ∧ S.LockDiscipline tr img := by
  have h1 : ∀ r fl, S.Ledger.From img os hw W (Z.trail img os W).shut ⟨Z.start 0, 0⟩
    (S.Ledger.Place.begin os W r fl) := fun r fl σ hσ => Cast.Can.shut O (Cast.first O h0 σ hσ)
  obtain ⟨_, h2⟩ := S.Ledger.From.runs hF (fun l b h2 h3 => (O.latched.of h2).elim
    (fun ⟨x, h4, h5⟩ => have h6 := O.latched.still h4 O.main h5; O.covered h6.1 h6.2.1)
    fun h4 => absurd h3 (Nat.not_lt_of_le h4.2)) h1 hr hout hmap hun hdis
  exact ⟨h2.raceFree, h2.lockExclusive, h2.lockDiscipline⟩

end Gabbro.Core.Lang.M0a.OnS
