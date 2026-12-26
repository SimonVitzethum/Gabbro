module

public import Core.Lang.M0a.Proofs.Image.Cast.Back.Housed
public import Core.Lang.M0a.Proofs.Image.Cast.Back.Meet

/-
  How far machine A may be from what a thread of S told (`Cast.Behind`): behind it, or ahead of it at the look the
  thread waits at. Where a thread asks the outside, its lines come to a look for the same answer (`Cast.Acts.asks`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (How Sites Sight howOf norm)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {s s' : S.SState} {e : S.SEv}
  {k q c : Nat} {o : How} {μ ν : Sight} {u u' : S.Thread} {g g' : Tale} {m v : Mid}

/-- Machine A, which is at the line `m`, lags behind the thread `u` that told `g`, or is ahead of it at the look the
    thread waits at. -/
def Cast.Behind (img : S.SImage) (g : Tale) (u : S.Thread) (m : Mid) : Prop :=
  Lags g.due m g.line ∨ g.due = .no ∧ Relation.ReflTransGen Hush g.line m ∧ (∃ q, m.Looks q) ∧
    img.code u.rip = some .syscall ∧ u.reg .rax = 0

theorem Cast.Behind.rooms (h : Cast.Behind img g u m) : ∀ r ∈ m.rooms, r ∈ g.rooms := by
  rcases h with h | ⟨h1, h2, _⟩
  · exact h.rooms
  · intro r hr
    rw [Tale.rooms, h1]
    exact (hushes_rooms h2).symm ▸ hr

/-- Machine A holds the locks the thread told. -/
theorem Cast.Behind.mine (h : Cast.Behind img g u m) : g.line.regs.mine = m.regs.mine := by
  rcases h with h | ⟨_, h, _⟩
  · exact h.mine
  · exact (hushes_mine h).symm

theorem Cast.Behind.same (h : Cast.Behind img g u m) (h1 : norm u' = norm u) : Cast.Behind img g u' m := by
  have h2 : u'.rip = u.rip := show (norm u').rip = (norm u).rip from h1 ▸ rfl
  have h3 : u'.reg = u.reg := show (norm u').reg = (norm u).reg from h1 ▸ rfl
  rw [Cast.Behind, h2, h3]
  exact h

/-- **Where a thread asks the outside, its lines look for the answer.** -/
theorem Cast.Acts.asks (H : Hosted img os hw) (ha : Z.Acts img Q μ ν o g g') (hc : img.code μ.t.rip = some .syscall)
    (hq : img.io.input (μ.t.reg .rax) μ.t.args = some q) : g.due = .no ∧ ∃ x y, g.line.Step (some (.look q x)) y := by
  rw [H.io] at hq
  have off : ∀ {m n a}, Asks img μ m n a → S.genericContract.io.input n μ.t.args = none → False := fun h h' => by
    rw [h.num, h'] at hq
    cases hq
  have nine : ∀ {a}, Asks img μ none 9 a → μ.t.reg .rdx = 1 → a = q := fun {a} h h' => by
    rw [h.num] at hq
    have h6 : S.genericContract.io.input 9 μ.t.args = some (μ.t.reg .rdi) :=
      if_pos ⟨rfl, by show μ.t.reg .rdx ≠ 0; rw [h']; exact nofun⟩
    rw [h6, h.arg] at hq
    exact Option.some.inj hq
  have zero : ∀ {a}, Asks img μ none 0 a → a = q := fun {a} h => by
    rw [h.num, show S.genericContract.io.input 0 μ.t.args = some (μ.t.reg .rdi) from rfl, h.arg] at hq
    exact Option.some.inj hq
  cases ha with
  | held h1 | drop h1 | given h1 | enter h1 | leave h1 | lent h1 | noted h1 | lock _ h1 | unlock _ h1 =>
    exact absurd hc h1.code
  | map h1 | noRoom h1 | asked h1 | denied h1 | unmap h1 | send h1 | exit h1 => exact (off h1 rfl).elim
  | started _ _ _ h1 | refused _ _ _ h1 | joined _ _ _ h1 => exact (off h1 rfl).elim
  | look h1 h2 h3 | miss h1 h2 h3 => cases nine h1 h2; exact ⟨rfl, _, _, h3⟩
  | wait h1 h3 | intr h1 h3 => cases zero h1; exact ⟨rfl, _, _, h3⟩

/-- A step that shows something starts where machine A lags behind. -/
theorem Cast.Behind.near (H : Hosted img os hw) (h : Cast.Behind img g u m) (hσ : μ.t = norm u)
    (hv : Relation.ReflTransGen Hush g.line v) (ha : Z.Acts img Q μ ν o { g with line := v } g') : Lags g.due m v := by
  rcases h with h | ⟨h1, h2, ⟨q, h3⟩, h4, h5⟩
  · exact h.on hv
  · have hrip : μ.t.rip = u.rip := by rw [hσ]; rfl
    have hreg : μ.t.reg = u.reg := by rw [hσ]; rfl
    obtain ⟨_, x, y, h6⟩ := ha.asks (q := μ.t.reg .rdi) H (hrip ▸ h4) (by rw [hreg, h5, H.io, ← hreg]; rfl)
    cases hushes_look hv h2 h6.looks h3
    rw [h1]
    exact .refl

theorem Cast.Behind.silent (h : Cast.Behind img g u m) (hσ : μ.t = norm u) (hs : S.Ledger.Silent img μ) :
    Lags g.due m g.line := h.resolve_right fun h1 => hs.2 (by rw [hσ]; exact h1.2.2.2.1)

/-- An instruction without a mark shows nothing. -/
theorem silent_reveals (h : S.Ledger.Silent img μ) : Reveals img os hw μ ν .on c [] [] := by
  intro s e s' k t t' hs hσ _ hc
  obtain ⟨h1, h2, h3, h4, _⟩ := hs
  have hrip : μ.t.rip = t.rip := by rw [hσ]; rfl
  cases e with
  | exec k' rip =>
    cases h1
    obtain ⟨u, h5⟩ : ∃ u, s.threads k = some u ∧ u.rip = rip := by cases h3; exact ⟨_, by assumption, rfl⟩
    cases h4.symm.trans h5.1
    cases h5.2
    have h6 : S.STrace.op [(s, .exec k t.rip)] img 0 = none := by
      show (img.ann t.rip).bind (fun o => (s.threads k).map o.read) = _
      rw [← hrip, h.1]
      rfl
    refine ⟨rfl, fun d => ?_⟩
    rw [mark_by (k := k) rfl h6 h4 hc]
    rfl
  | call =>
    obtain ⟨u, h5, _⟩ : ∃ u, s.threads _ = some u ∧ img.code u.rip = some .syscall := by
      cases h3; exact ⟨_, by assumption, by assumption⟩
    cases (congrArg Prod.fst (Option.some.inj h1) : _ = k)
    cases h4.symm.trans h5
    exact absurd (hrip ▸ by assumption) h.2
  | _ => cases h1

/-- A thread that waits for an answer has lines that come to a look for it. -/
theorem Cast.asking (H : Hosted img os hw) (h : S.Ledger.Safe img os hw Q (Z.trail img os Q).shut ⟨g, k⟩ μ)
    (hd : μ.t.done = false) (hc : img.code μ.t.rip = some .syscall) (h0 : μ.t.reg .rax = 0) :
    ∃ v o ν g', Relation.ReflTransGen Hush g.line v ∧ Z.Acts img Q μ ν o { g with line := v } g' := by
  have past : ∀ {ν}, (Z.trail img os Q).shut.Past img (S.Ledger.Safe img os hw Q (Z.trail img os Q).shut) ⟨g, k⟩ μ .on k
      ν → ∃ v o ν g', Relation.ReflTransGen Hush g.line v ∧ Z.Acts img Q μ ν o { g with line := v } g' := by
    rintro ν ⟨g', _, ⟨_, ⟨v, h1, h2, _⟩ | h1⟩ | ⟨h1, _⟩⟩
    · exact ⟨v, _, ν, g', h1, h2⟩
    · exact absurd hc h1.1.1.2
    · exact absurd rfl h1
  have hin : img.io.input (μ.t.reg .rax) μ.t.args = some (μ.t.reg .rdi) := by rw [h0, H.io]; rfl
  cases h.goes hd with
  | step h1 h2 | take h1 h2 =>
    cases hc.symm.trans h1
    exact absurd rfl h2.2.1
  | look h1 | enter h1 | leave h1 => cases hc.symm.trans h1
  | call _ _ _ _ _ _ _ h1 => exact past (h1 0 (Nat.two_pow_pos 64))
  | exit _ h1 =>
    rw [h0] at h1
    cases (H.exits 0).mp h1
  | spawn _ _ _ _ _ _ _ _ _ _ _ _ h1 => cases hin.symm.trans h1
  | join _ _ _ _ _ _ _ h1 =>
    obtain ⟨c, hk, hio, _⟩ := H.keeps
    rw [h0, hk.awaitsAgree, hio] at h1
    cases h1
  | map _ _ _ _ _ _ _ _ _ h1 =>
    exact past (h1 0 (Nat.two_pow_pos 64) (by rw [h0]; exact H.maps_other (by decide) (by decide) _ _))
  | unmap _ _ _ _ h1 =>
    rw [h0, H.unmaps_other (by decide)] at h1
    cases h1

/-- Which thread asks where thread `k` steps. -/
theorem Stepped.asks {tr : S.STrace} {n : Nat} (h : Stepped img os hw s e s' k o u u') (hn : tr[n]? = some (s, e))
    (ha : sAsks img tr n c q) : img.decl.ctxOf u.entry = some c ∧ img.code u.rip = some .syscall ∧
      img.io.input (u.reg .rax) u.args = some q := by
  obtain ⟨s₁, e₁, k', t, h1, h2, h3, h4⟩ := ha
  cases hn.symm.trans h1
  have hk : k' = k := by
    rcases h4 with ⟨n, args, r, ps, rfl, _⟩ | ⟨rfl | rfl | rfl, _⟩
    · exact congrArg Prod.fst (Option.some.inj h.how)
    · exact congrArg Prod.fst (Option.some.inj h.how)
    · cases h.how
    · exact congrArg Prod.fst (Option.some.inj h.how)
  subst hk
  cases h2.symm.trans h.before
  refine ⟨h3, ?_⟩
  have hs := h.step
  rcases h4 with ⟨n, args, r, ps, rfl, h5⟩ | ⟨rfl | rfl | rfl, h5⟩
  · cases hs with
    | call hk _ hc => cases h2.symm.trans hk; exact ⟨hc, h5⟩
  · cases hs with
    | miss hk _ hc => cases h2.symm.trans hk; exact ⟨hc, h5⟩
  · cases h.how
  · cases hs with
    | intr hk _ _ hc => cases h2.symm.trans hk; exact ⟨hc, h5⟩

/-- An event of no thread shows nothing. -/
theorem idle_shown (he : S.Ledger.Tame e) (h : howOf os e = none) : shownBy img (s, e) = none ∧
    ∀ d, markBy img d (s, e) = none := by
  cases e <;> first
    | exact he.elim
    | (cases h; done)
    | exact ⟨rfl, fun _ => rfl⟩
    | (refine ⟨rfl, fun _ => ?_⟩
       unfold markBy
       split
       · split <;> rfl
       · rfl)

end Gabbro.Core.Lang.M0a.OnS
