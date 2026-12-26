module

public import Core.Lang.M0a.Proofs.Image.Live.Crew.Able

/-
  A thread that waits for a lock takes it next (`Near.takes`): the lines of a text show nothing while a thread stands in
  the queue of a lock, and every way of a thread that comes to its end leads out of the queue.
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

variable {Γ : Type} {img : SImage} {os : Os} {hw : SHw} {W : Sites} {G : Trail Γ} {k : Nat} {σ τ : Sight}
  {l : Nat} {g : Γ}

/-- What a host can always do: give no memory, and start no thread. -/
structure Refusing (os : Os) : Prop where
  maps : ∀ n args, os.maps n args 0 = none
  spawn : ∀ n args, ∃ h v m r, os.answer h n args v m r [] ∧ os.spawn h n args = none

/-- An instruction that waits for no other thread has an outcome. -/
theorem Case.some_ {P : How → Nat → Sight → Prop} (O : Refusing os) (hb : σ.t.buf = [])
    (hj : img.code σ.t.rip = some .syscall → ∀ j, os.awaits (σ.t.reg .rax) σ.t.args ≠ some j)
    (h : Case img os hw W P k σ) : ∃ w τ, P w k τ ∧ τ.t.buf = [] := by
  have small : 0 < 2 ^ 64 := Nat.two_pow_pos 64
  have hc := h.calm.1
  cases h with
  | @step i h1 h2 h3 _ _ h4 =>
    obtain ⟨t₁, m₁, h5, _⟩ := exec_able (hw := hw) (n := 0) (m := σ.val) hb
      (fun h => absurd h h2.2.1) (fun o h => hc o (h ▸ h1)) h3.1
    exact ⟨_, _, h4 _ _ _ h5, rfl⟩
  | look h1 _ _ _ _ _ _ h2 => exact ⟨_, _, h2, hb⟩
  | enter h1 _ _ _ _ h2 => exact ⟨_, _, h2 0 σ.t.flags small, hb⟩
  | @take l i h1 h2 h3 _ _ _ _ h4 =>
    obtain ⟨t₁, m₁, h5, _⟩ := exec_able (hw := hw) (n := 0) (m := σ.val) hb
      (fun h => absurd h h2.2.1) (fun o h => hc o (h ▸ h1)) h3.1
    exact ⟨_, _, h4 _ _ _ σ.val h5 fun _ _ => rfl, rfl⟩
  | leave h1 _ _ _ _ _ h2 => exact ⟨_, _, h2 0 σ.t.flags small, hb⟩
  | call _ _ _ _ _ _ _ h2 => exact ⟨_, _, h2 0 small, hb⟩
  | exit _ _ _ _ _ _ _ _ _ _ h2 => exact ⟨_, _, h2, hb⟩
  | spawn _ _ _ _ _ _ _ _ _ h2 =>
    obtain ⟨h, v, m, r, h3, h4⟩ := O.spawn (σ.t.reg .rax) σ.t.args
    exact ⟨_, _, h2 r h v m h3 h4, hb⟩
  | join h1 _ _ _ _ _ _ h2 => exact absurd h2 (hj h1 _)
  | map _ _ _ _ _ _ _ _ _ h2 => exact ⟨_, _, h2 0 small (O.maps _ _), hb⟩
  | unmap _ _ _ _ _ _ _ _ _ _ _ _ h2 => exact ⟨_, _, h2, hb⟩

/-- The thread stands in the queue of the lock, and does not hold it. -/
def Queues (σ : Sight) (l : Nat) : Prop := σ.stand l = .turn ∨ ∃ v, σ.stand l = .waits v

theorem Lap.Good.queues {S : Walk Γ → Sight → Prop} {i : Walk Γ} {L : Lap} (h : L.Good img W S i) (h1 : L.Here σ)
    (h2 : Queues σ l) : l = L.l := by
  rw [Queues, h1.stand] at h2
  refine Classical.byContradiction fun h3 => ?_
  rcases h.others l h3 with h4 | ⟨h4, _⟩ <;> rcases h2 with h2 | ⟨_, h2⟩ <;> cases h4.symm.trans h2

/-- A place behind the loop of a lock is that of some thread. -/
theorem Lap.Here.served {L : Lap} (h : L.Here σ) : ∃ τ, Meets τ L.served ∧ τ.t.buf = [] ∧ τ.stand L.l = .turn := by
  have key : ∀ p : Place, Meets σ p → (∀ b, p.own b ↔ L.at_.own b) → (∀ b, p.val b = L.at_.val b) →
      p.alone = L.at_.alone → p.deal = L.at_.deal → ∃ τ, Meets τ L.served ∧ τ.t.buf = [] ∧ τ.stand L.l = .turn :=
    fun p h h1 h2 h3 h4 =>
      ⟨⟨{ σ.t with rip := L.a + 6, reg := put L.at_.reg .rax L.v, flags := cmpFlags L.v L.v }, σ.own, σ.val,
          Function.update L.at_.stand L.l .turn, True, σ.alone, σ.deal⟩,
        ⟨rfl, h.buf, rfl, rfl, fun b => (h.own b).trans (h1 b), fun b hb => (h.val b ((h1 b).mpr hb)).trans (h2 b), rfl,
          fun _ => trivial, fun ha => h.alone (h3 ▸ ha), h.deal.trans h4⟩, h.buf, Function.update_self ..⟩
  rcases h with ⟨_, h⟩ | h | ⟨_, _, _, h⟩ <;> exact key _ h (fun _ => Iff.rfl) (fun _ => rfl) rfl rfl

/-- **A thread in the queue of a lock takes it** before it shows anything else, where the tale lets it. -/
theorem Near.takes (O : Refusing os) (hq : ∀ {g σ w τ g'}, G.link g σ w τ g' → ∀ l, Queues σ l →
      ∃ r, img.ann σ.t.rip = some (.acquire l r))
    (hw' : ∀ {g σ}, G.waits g σ → ∀ l, σ.stand l = .out) {r : Ordinal.{0}} : ∀ {f : Option Lap} {σ : Sight},
      Near img os hw W G r f ⟨g, k⟩ σ → σ.t.buf = [] → Queues σ l →
      ∃ σ' w τ g' r, G.link g σ' w τ g' ∧ img.ann σ'.t.rip = some (.acquire l r) := by
  induction r using WellFoundedLT.induction with
  | _ r ih =>
    intro f σ h hb hl
    cases f with
    | some L =>
      obtain ⟨h1, h2⟩ := h.lap
      obtain rfl := h1.queues h2 hl
      obtain ⟨τ, h3, h4, h5⟩ := h2.served
      obtain ⟨r', h6, f', h7⟩ := h1.next τ h3
      exact ih r' h6 h7 h4 (.inl h5)
    | none =>
      have h1 := h.next
      have hj : img.code σ.t.rip = some .syscall → ∀ j, os.awaits (σ.t.reg .rax) σ.t.args ≠ some j := fun h2 j h3 => by
        have h4 := hw' (h1.waits h2 j h3) l
        rcases hl with hl | ⟨_, hl⟩ <;> cases h4.symm.trans hl
      obtain ⟨w, τ, ⟨⟨g', h2, h3⟩, h4, _⟩, h5⟩ := h1.case.shifts.some_ O hb hj
      rcases h3 with ⟨_, h3 | ⟨h3, rfl, rfl⟩⟩ | ⟨h3, _⟩
      · obtain ⟨r, h6⟩ := hq h3 l hl
        exact ⟨σ, w, τ, g', r, h3, h6⟩
      · obtain ⟨r', h6, f', h7⟩ := h2 nofun
        refine ih r' h6 h7 h5 ?_
        have hn := h3.1.1
        rcases h4 rfl l with ⟨a1, _⟩ | ⟨_, _, a2⟩ | ⟨_, a2⟩ | ⟨_, a2⟩
        · rw [Queues, a1]
          exact hl
        · cases hn.symm.trans a2
        · cases hn.symm.trans a2
        · rcases a2 with ⟨_, a3⟩ | ⟨_, a3⟩
          · exact .inr a3
          · exact .inl a3
      · exact absurd rfl h3

end Gabbro.Core.S.Ledger
