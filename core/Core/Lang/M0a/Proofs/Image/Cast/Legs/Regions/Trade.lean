module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Regions.Plots

/-
  What an instruction of a thread does with the rooms from the host (`Cast.Turn.traded`): it keeps them, a call maps a
  new one, or a call gives the one back whose mark ended.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (How Sites Sight Few howOf norm)

/-- A step from `s` to `s'` takes a thread from the tale `g` to `g'`: what becomes of its rooms and of the ranges that
    are mapped. -/
inductive Traded (os : S.Os) (s : S.SState) (e : S.SEv) (s' : S.SState) (g g' : Tale) (k : Nat) : Prop where
  | kept : (∀ r, r ∈ g'.rooms ↔ r ∈ g.rooms) → (∀ x ∈ s.mapped, x ∈ s'.mapped) →
      (∀ j n args r ps, e = .call j n args r ps → os.unmaps n args = none) →
      (∀ b n, g'.due = .room b n → g.due = .room b n ∧ g'.line.rooms = g.line.rooms) → Traded os s e s' g g' k
  | map {b n r : Nat} {args : List Nat} : 0 < n → ownWord ≤ b → g'.due = .room b n → g'.rooms = (b, n) :: g.rooms →
      g'.line.rooms = (b, n) :: g.line.rooms → s'.mapped = (8 * b, 8 * n) :: s.mapped →
      (∀ x ∈ s.mapped, 8 * b + 8 * n ≤ x.1 ∨ x.1 + x.2 ≤ 8 * b) → e = .call k 2 args r [] →
      os.maps 2 args r = some (8 * b, 8 * n) → Traded os s e s' g g' k
  | unmap {b n r : Nat} {args : List Nat} : g.due = .gone b n → g'.due = .no → g.rooms = (b, n) :: g'.rooms →
      e = .call k 10 args r [] → os.unmaps 10 args = some (8 * b, 8 * n) → (r ≠ 0 → s'.mapped = s.mapped) →
      (∀ x ∈ s.mapped, x ≠ (8 * b, 8 * n) → x ∈ s'.mapped) → Traded os s e s' g g' k

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {s s' : S.SState} {e : S.SEv}
  {γ γ' : Nat → Tale} {k : Nat} {o : How} {μ ν : Sight} {t t' : S.Thread} {g g' : Tale}

/-- An instruction keeps the rooms of its thread, is the call that maps one, or the call that gives one back. -/
theorem Cast.Acts.trade (ha : Z.Acts img Q μ ν o g g') :
    ((∀ r, r ∈ g'.rooms ↔ r ∈ g.rooms) ∧ (μ.t.reg .rax ≠ 10 ∨ img.code μ.t.rip ≠ some .syscall) ∧
      ∀ b n, g'.due = .room b n → g.due = .room b n ∧ g'.line.rooms = g.line.rooms) ∨
    (∃ b n, g'.due = .room b n ∧ g'.rooms = (b, n) :: g.rooms ∧ g'.line.rooms = (b, n) :: g.line.rooms ∧
      Asks img μ none 2 (8 * n) ∧ ν.t.reg .rax = 8 * b ∧ 0 < n ∧ Maps b n ∧ o = .on) ∨
    ∃ b n, g.due = .gone b n ∧ g'.due = .no ∧ g.rooms = (b, n) :: g'.rooms ∧ Asks img μ none 10 (8 * b) ∧
      μ.t.reg .rsi = 8 * n ∧ o = .on := by
  have num : ∀ {m n a}, Asks img μ m n a → n ≠ 10 → μ.t.reg .rax ≠ 10 ∨ img.code μ.t.rip ≠ some .syscall :=
    fun h h' => .inl (h.num ▸ h')
  have same : ∀ {c J u v} {d : Due}, Mid.rooms v = u.rooms → d = .no →
      (μ.t.reg .rax ≠ 10 ∨ img.code μ.t.rip ≠ some .syscall) →
      (∀ r, r ∈ Tale.rooms ⟨c, J, v, .no⟩ ↔ r ∈ Tale.rooms ⟨c, J, u, d⟩) ∧
        (μ.t.reg .rax ≠ 10 ∨ img.code μ.t.rip ≠ some .syscall) ∧
          ∀ b n, Due.no = .room b n → d = .room b n ∧ v.rooms = u.rooms := fun h h' h1 => by
    subst h'
    refine ⟨fun r => ?_, h1, nofun⟩
    show r ∈ Mid.rooms _ ↔ r ∈ Mid.rooms _
    rw [h]
  cases ha with
  | held h1 _ hu => exact .inl (same hu.rooms_eq rfl (.inr h1.code))
  | @drop c J u v r b s h1 _ h2 hu =>
    refine .inl ⟨fun r => ?_, .inr h1.code, nofun⟩
    show r ∈ (b, s) :: v.rooms ↔ r ∈ u.rooms
    rw [show v.rooms = u.rooms.erase (b, s) from hu.rooms_eq]
    exact (List.perm_cons_erase h2).symm.mem_iff
  | given h1 | enter h1 | leave h1 => exact .inl ⟨fun _ => Iff.rfl, .inr h1.code, nofun⟩
  | lent h1 => exact .inl ⟨fun _ => Iff.rfl, .inr h1.code, fun _ _ h => ⟨h, rfl⟩⟩
  | @noted c J u v d p q h1 _ hu hd =>
    refine .inl ⟨fun r => ?_, .inr h1.code, nofun⟩
    show r ∈ v.rooms ↔ r ∈ d.rooms u.rooms
    rw [hd, dueAt_rooms, hu.keeps.2.2]
  | @map c J u v b n h1 h2 hu h3 =>
    refine .inr (.inl ⟨b, n, rfl, hu.rooms_eq, hu.rooms_eq, h1, h3, h2, ?_, rfl⟩)
    cases hu
    assumption
  | noRoom h1 _ hu => exact .inl (same hu.rooms_eq rfl (num h1 (by decide)))
  | @unmap c J u b n h1 h2 => exact .inr (.inr ⟨b, n, rfl, rfl, rfl, h1, h2, rfl⟩)
  | asked h1 => exact .inl ⟨fun _ => Iff.rfl, num h1 (by decide), nofun⟩
  | denied h1 _ hu => exact .inl (same hu.keeps.2.2.2 rfl (num h1 (by decide)))
  | send h1 _ _ _ _ hu => exact .inl (same hu.rooms_eq rfl (num h1 (by decide)))
  | look h1 _ hu | miss h1 _ hu => exact .inl (same hu.rooms_eq rfl (num h1 (by decide)))
  | wait h1 hu | intr h1 hu => exact .inl (same hu.rooms_eq rfl (num h1 (by decide)))
  | lock _ h1 | unlock _ h1 => exact .inl (same rfl rfl (.inr h1.code))
  | started _ _ _ h1 | refused _ _ _ h1 | joined _ _ _ h1 => exact .inl (same rfl rfl (num h1 (by decide)))
  | @exit c J u v d h1 h2 _ _ hu =>
    refine .inl ⟨fun r => ?_, num h1 (by decide), fun b n h => ⟨h, hu.rooms_eq⟩⟩
    show r ∈ d.rooms v.rooms ↔ r ∈ d.rooms u.rooms
    rw [show v.rooms = u.rooms from hu.rooms_eq]

/-- **What the step of a thread does with its rooms.** -/
theorem Cast.Turn.traded (O : Z.Ok img os hw Q) (hap : S.Ledger.Apart os)
    (T : Z.Turn img os hw Q s e s' γ γ' k o μ ν t t') : Traded os s e s' (γ k) (γ' k) k := by
  have H := O.host
  have hreg : μ.t.reg = t.reg := by rw [T.sees]; rfl
  have hrip : μ.t.rip = t.rip := by rw [T.sees]; rfl
  have calls : ∀ {j n args r ps}, e = .call j n args r ps → n = t.reg .rax ∧ args = t.args ∧
      img.code t.rip = some .syscall := fun he => by
    subst he
    have h1 := T.stepped.how
    cases congrArg Prod.fst (Option.some.inj h1)
    cases (show _ = [] from T.stepped.tame)
    obtain ⟨u, h3, h6⟩ := S.Ledger.step_code T.stepped.step
    cases h3.symm.trans T.stepped.before
    obtain ⟨u, h3, _, h4, h5, _⟩ := S.Ledger.step_call T.stepped.step
    cases h3.symm.trans T.stepped.before
    exact ⟨h4, h5, h6.1⟩
  have none : (μ.t.reg .rax ≠ 10 ∨ img.code μ.t.rip ≠ some .syscall) → (∀ x ∈ s.mapped, x ∈ s'.mapped) ∧
      ∀ j n args r ps, e = .call j n args r ps → os.unmaps n args = none := fun h => by
    rw [hreg, hrip] at h
    refine ⟨fun x => T.stepped.keeps H h, fun j n args r ps he => ?_⟩
    obtain ⟨h1, _, h2⟩ := calls he
    exact H.unmaps_other (h1 ▸ h.resolve_right fun h => h h2) _
  rcases T.tale with ⟨v, hv, ha⟩ | ⟨h1, _, h2⟩
  · have hr := hushes_rooms hv
    rcases ha.trade with ⟨h1, h2, h3⟩ | ⟨b, n, h1, h2, h3, h4, h5, h6, h7, rfl⟩ | ⟨b, n, h1, h2, h3, h4, h5, rfl⟩
    · rw [Tale.rooms_on hv] at h1
      obtain ⟨h4, h5⟩ := none h2
      refine .kept h1 h4 h5 fun b n h => ?_
      obtain ⟨h6, h7⟩ := h3 b n h
      exact ⟨h6, h7.trans hr⟩
    · rw [Tale.rooms_on hv] at h2
      obtain ⟨r, he, b1, b2, b3, b4, b5, b6⟩ := h4.answer T.stepped T.sees (T.saw nofun)
      have hr' : r = 8 * b := b1.symm.trans h5
      have hm : os.maps 2 t.args r = some (8 * b, 8 * n) := by
        rw [← hr']
        have h7' : t.args.getD 0 0 = 8 * n := b4
        rw [← h7']
        exact (H.maps_two t.args r).1 (by rw [h7', hr']; exact fits_maps.mpr h7)
      refine .map h6 h7.1 h1 h2 (h3.trans (congrArg _ hr)) (by rw [b5]; exact S.Ledger.call_added (b3 ▸ hm))
        (fun x hx => ?_) he hm
      rcases hap _ _ _ _ _ _ _ _ _ _ _ b6 hm hx with h | h
      · cases (H.not_fixed (n := 2) (by decide)).symm.trans h
      · exact h
    · rw [Tale.rooms_on hv] at h3
      obtain ⟨r, he, _, _, b3, b4, b5, _⟩ := h4.answer T.stepped T.sees (T.saw nofun)
      have hu : os.unmaps 10 t.args = some (8 * b, 8 * n) := by
        rw [H.unmaps_ten]
        show some (t.reg .rdi, t.reg .rsi) = _
        rw [b4, ← hreg, h5]
      have hm := H.maps_other (n := 10) (by decide) (by decide) t.args r
      refine .unmap h1 h2 h3 he hu (fun hr0 => ?_) fun x hx hn => ?_
      · rw [b5]
        exact S.Ledger.call_mapped (b3 ▸ hm) (.inr (.inl hr0))
      · rw [b5]
        by_cases hr0 : r = 0
        · exact S.Ledger.call_erased (b3 ▸ hm) (b3 ▸ hu) hx hn
        · rw [S.Ledger.call_mapped (b3 ▸ hm) (.inr (.inl hr0))]
          exact hx
  · obtain ⟨h4, h5⟩ := none (.inr h1.1.2)
    rw [h2]
    exact .kept (fun _ => Iff.rfl) h4 h5 fun _ _ h => ⟨h, rfl⟩

end Gabbro.Core.Lang.M0a.OnS
