module

public import Core.Lang.M0a.Proofs.Image.Cast.Ends
public import Core.Lang.M0a.Proofs.Image.Several.Text.Again

/-
  The runs of a program of several contexts from the start of the machine: at the first start and at each one after a
  crash the first thread is at the start of context 0, which opens the locks (`Cast.first`), and so no run has a race,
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

/-- The bytes that all contexts share once the locks are open. -/
def Cast.Shared (Z : Cast) (b : Nat) : Prop := ∃ x, Z.Has x ∧ x.whose = none ∧ InWord (Z.latch x) b

/-- They are those of the locks. -/
theorem Cast.Ok.shared (O : Z.Ok img os hw W) {b : Nat} :
    S.Ledger.OfLocks W (· ∈ Z.locks) (fun l => Z.latch (.free l)) b ↔ Z.Shared b := by
  constructor
  · rintro ⟨l, hl, h | h | h⟩
    · exact ⟨.tail l, hl, rfl, (O.latched.tail l hl).1 ▸ h⟩
    · exact ⟨.free l, hl, rfl, h⟩
    · exact ⟨.cell l, hl, rfl, ((O.latched.keeps l b).mp h).2⟩
  · rintro ⟨x, hx, h1, h2⟩
    cases x with
    | tail l => exact ⟨l, hx, .inl ((O.latched.tail l hx).1 ▸ h2)⟩
    | free l => exact ⟨l, hx, .inr (.inl h2)⟩
    | cell l => exact ⟨l, hx, .inr (.inr ((O.latched.keeps l b).mpr ⟨hx, h2⟩))⟩
    | node | before | first => cases h1

/-- **The machine starts at the start of context 0**, whatever the registers hold then: the first thread opens the locks
    and begins. -/
theorem Cast.first (O : Z.Ok img os hw W) (h0 : Z.entry 0 = 0) :
    S.Ledger.From img os hw W (Z.At W os) 0 (S.Ledger.Place.begin os (fun l => Z.latch (.free l)) r fl) := by
  have A := O.latched
  have hopen : Z.opens 0 = opensI (Z.yard 0) (fun l => Z.latch (.free l)) Z.locks := if_pos rfl
  have hold : S.Ledger.Holds img 0 (opensI (Z.yard 0) (fun l => Z.latch (.free l)) Z.locks) := by
    have h1 := O.opens
    rw [h0, hopen] at h1
    exact h1
  refine S.Ledger.From.opens (y := Z.yard 0) ⟨A.once, fun l hl => ?_, fun l hl => ?_⟩ hold trivial (fun _ _ => rfl)
    (fun b hb => ?_) fun q q1 _ q3 q4 q5 q6 q7 q8 => ?_
  · have h1 := A.tail l hl
    exact ⟨h1.2, h1.1 ▸ (A.under (.tail l) hl).2.2⟩
  · exact ⟨(A.nodes l hl _).mpr (.inl rfl), (A.under (.free l) hl).2.2⟩
  · obtain ⟨x, hx, _, h2⟩ := O.shared.mp hb
    have h3 := A.still hx O.main h2
    exact O.covered h3.1 h3.2.1
  have own : ∀ b, 8 * ownWord ≤ b → b < 8 * Z.top → ¬ Z.Shared b → q.own b ∧ q.val b = 0 := fun b h1 h2 h3 => by
    refine ⟨(q3 b).mpr ⟨fun h4 => h3 (O.shared.mp h4), O.covered h1 h2⟩, q4 b fun l hl => ⟨fun h4 => ?_, fun h4 => ?_⟩⟩
    · exact h3 (O.shared.mp ⟨l, hl, .inl h4⟩)
    · exact h3 (O.shared.mp ⟨l, hl, .inr (.inl h4)⟩)
  have apart : ∀ x, Z.Has x → x.whose ≠ none → ∀ b, InWord (Z.latch x) b → ¬ Z.Shared b := fun x hx h2 b h3 h4 => by
    obtain ⟨y, hy, h5, h6⟩ := h4
    exact h2 (A.single x y hx hy (S.Ledger.word_same h3 h6) ▸ h5)
  have lands : ∀ c, Z.mem c → ∀ b, Z.Lands c b → q.own b ∧ q.val b = 0 := fun c hc b hb =>
    own b (Nat.le_trans (Nat.mul_le_mul_left 8 (O.under c hc).1) hb.1) (O.lands hc hb) fun ⟨x, hx, _, h2⟩ =>
      word_lands (A.lands x hx c hc) h2 hb
  refine O.enters O.main ⟨fun h0 => absurd rfl h0, q8 fun _ => S.Ledger.word_lt _, fun b hb => ?_,
    fun b hb => (lands 0 O.main b hb).2, fun l => ?_, fun _ _ => q7 ▸ trivial, fun _ d h2 h3 b hb => ?_⟩ ?_
  · rcases hb with hb | ⟨x, h2, h3, h4⟩
    · exact (lands 0 O.main b hb).1
    · have h5 := A.still h3 O.main h4
      exact (own b h5.1 h5.2.1 (apart x h3 (by rw [h2]; exact nofun) b h4)).1
  · rw [q5]
    by_cases hl : l ∈ Z.locks
    · exact .inl (S.Ledger.opened_at hl)
    · rw [S.Ledger.opened_not hl]
      exact .inr ⟨hl, _, rfl⟩
  · have h5 := O.sheds h2 h3 hb
    exact own b h5.1 h5.2.1 fun ⟨x, hx, h6, h7⟩ => O.sheds_latch hx (by rw [h6]; exact nofun) h2 h3 h7 hb
  · rw [q1, h0, hopen]
    rfl

/-- **No run of a program of several contexts has a race**, whatever its lines are, the host answers and the parties do,
    and however often the machine crashes. -/
theorem Cast.legs (O : Z.Ok img os hw W) (h0 : Z.entry 0 = 0) (hF : S.Ledger.Firm img os hw)
    (hr : S.SRun img os hw (S.SState.start os) tr s')
    (hout : S.OutsideKeeps tr img hw hw.confined)
    (hmap : ∀ n args r, os.maps n args r = img.io.maps n args r)
    (hun : ∀ n args, os.unmaps n args = img.io.unmaps n args) (hdis : S.Ledger.Apart os) :
    S.RaceFree tr img ∧ S.LockExclusive tr img ∧ S.LockDiscipline tr img := by
  have h1 : ∀ r fl, S.Ledger.From img os hw W S.Ledger.Never 0 
    (S.Ledger.Place.begin os (fun l => Z.latch (.free l)) r fl) := fun r fl σ hσ =>
    S.Ledger.Safe.closed (fun _ _ h _ => h.case O) (Cast.first O h0 σ hσ)
  obtain ⟨_, h2⟩ := S.Ledger.From.runs hF h1 hr hout hmap hun hdis
  exact ⟨h2.raceFree, h2.lockExclusive, h2.lockDiscipline⟩

end Gabbro.Core.Lang.M0a.OnS
