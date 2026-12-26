module

public import Core.Lang.M0a.Proofs.Image.Cast.Back.Housed
public import Core.Lang.M0a.Proofs.Image.Several.Crew.Legs

/-
  What the host has given a program and not got back (`Filled`): it is what the program was loaded with, and the
  rooms the running threads tell, where the host takes back every room it is given back. So a range that is apart from these is
  free.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (How Sites Sight Few howOf norm)

/-- The mapped ranges are those the program was loaded with and the rooms of the running threads, each once. -/
structure Filled (os : S.Os) (γ : Nat → Tale) (s : S.SState) : Prop where
  once : s.mapped.Nodup
  room : ∀ q ∈ s.mapped, q ∈ os.loaded ∨ ∃ k u r, s.threads k = some u ∧ u.done = false ∧ r ∈ (γ k).rooms ∧
    q = (8 * r.1, 8 * r.2)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {s s' : S.SState} {e : S.SEv}
  {γ γ' : Nat → Tale} {k n a : Nat} {o : How} {μ ν : Sight} {t t' : S.Thread} {g g' : Tale}

/-- A call that maps nothing leaves no more mapped than there was. -/
theorem call_less {r : Nat} (h : os.maps (t.reg .rax) t.args r = none) :
    (S.callState os hw s k t r []).mapped.Sublist s.mapped := by
  rw [S.callState, h]
  show (((os.unmaps (t.reg .rax) t.args).filter fun _ =>
    decide (r = 0 ∧ os.leavesMapped (t.reg .rax) t.args = false)).elim s.mapped s.mapped.erase).Sublist _
  cases (os.unmaps (t.reg .rax) t.args).filter fun _ =>
      decide (r = 0 ∧ os.leavesMapped (t.reg .rax) t.args = false) with
  | none => exact .refl _
  | some q => exact List.erase_sublist

/-- Only a call for a room maps anything. -/
theorem Stepped.maps (H : Hosted img os hw) (h : Stepped img os hw s e s' k o t t')
    (h1 : img.code t.rip = some .syscall → t.reg .rax ≠ 2 ∧ t.reg .rax ≠ 5) : s'.mapped.Sublist s.mapped := by
  obtain ⟨h2, h3, h4, h5, _⟩ := h
  cases e with
  | call j nn args r ps =>
    cases (show ps = [] from h3)
    cases (congrArg Prod.fst (Option.some.inj h2) : j = k)
    obtain ⟨u, a1, a2, _⟩ := S.Ledger.step_code h4
    cases h5.symm.trans a1
    obtain ⟨u, a1, _, a3, _, rfl, _⟩ := S.Ledger.step_call h4
    cases h5.symm.trans a1
    exact call_less (H.maps_other (h1 a2).1 (h1 a2).2 _ _)
  | exec => cases h4; exact .refl _
  | miss => cases h4; exact .refl _
  | intr => cases h4; exact .refl _
  | _ => cases h2

/-- What an instruction does to the rooms of its thread, and what it asks the host for: the rooms stay, and the host is
    asked for none or gives none; or a new one comes; or one goes. -/
theorem Cast.Acts.trades (ha : Z.Acts img Q μ ν o g g') :
    ((∀ r ∈ g.rooms, r ∈ g'.rooms) ∧ (o = .gone → g.rooms = []) ∧
      ((img.code μ.t.rip = some .syscall → μ.t.reg .rax ≠ 2 ∧ μ.t.reg .rax ≠ 5) ∨
        o = .on ∧ ∃ n, Asks img μ none 2 (8 * n) ∧ ∀ b, ν.t.reg .rax = 8 * b → ¬ Maps b n)) ∨
    (∃ b n, g'.rooms = (b, n) :: g.rooms ∧ Asks img μ none 2 (8 * n) ∧ ν.t.reg .rax = 8 * b ∧ 0 < n ∧ Maps b n ∧
      o = .on) ∨
    ∃ b n, g.rooms = (b, n) :: g'.rooms ∧ Asks img μ none 10 (8 * b) ∧ μ.t.reg .rsi = 8 * n ∧ o = .on := by
  have same : g'.rooms = g.rooms → (o ≠ .gone) → (img.code μ.t.rip = some .syscall → μ.t.reg .rax ≠ 2 ∧
      μ.t.reg .rax ≠ 5) → (∀ r ∈ g.rooms, r ∈ g'.rooms) ∧ (o = .gone → g.rooms = []) ∧
        ((img.code μ.t.rip = some .syscall → μ.t.reg .rax ≠ 2 ∧ μ.t.reg .rax ≠ 5) ∨
          o = .on ∧ ∃ n, Asks img μ none 2 (8 * n) ∧ ∀ b, ν.t.reg .rax = 8 * b → ¬ Maps b n) := fun h h1 h2 =>
    ⟨fun r => by rw [h]; exact id, fun h => absurd h h1, .inl h2⟩
  have num : ∀ {m n a}, Asks img μ m n a → n ≠ 2 → n ≠ 5 → img.code μ.t.rip = some .syscall → μ.t.reg .rax ≠ 2 ∧
      μ.t.reg .rax ≠ 5 := fun h h1 h2 _ => ⟨h.num ▸ h1, h.num ▸ h2⟩
  have off : ∀ {m}, Bears img μ m → img.code μ.t.rip = some .syscall → μ.t.reg .rax ≠ 2 ∧ μ.t.reg .rax ≠ 5 :=
    fun h h1 => absurd h1 h.code
  cases ha with
  | held h1 _ hu => exact .inl (same hu.rooms_eq nofun (off h1))
  | @drop c J u v r b s h1 _ h2 hu =>
    have hp : ((b, s) :: v.rooms).Perm u.rooms := by
      rw [show v.rooms = u.rooms.erase (b, s) from hu.rooms_eq]
      exact (List.perm_cons_erase h2).symm
    exact .inl ⟨fun r hr => hp.symm.subset hr, nofun, .inl (off h1)⟩
  | given h1 | enter h1 | leave h1 | lent h1 => exact .inl (same rfl nofun (off h1))
  | noted h1 _ hu hd => exact .inl (same (hu.keeps.2.2.trans (hd ▸ dueAt_rooms _ _).symm) nofun (off h1))
  | @map c J u v b n h1 h2 hu h3 =>
    refine .inr (.inl ⟨b, n, hu.rooms_eq, h1, h3, h2, ?_, rfl⟩)
    cases hu; assumption
  | @noRoom c J u v n h1 _ hu h3 =>
    have h4 : v.rooms = u.rooms := hu.rooms_eq
    exact .inl ⟨fun r hr => show r ∈ v.rooms from h4.symm ▸ hr, nofun, .inr ⟨rfl, n, h1, h3⟩⟩
  | @unmap c J u b n h1 h2 => exact .inr (.inr ⟨b, n, rfl, h1, h2, rfl⟩)
  | asked h1 => exact .inl (same rfl nofun (num h1 (by decide) (by decide)))
  | denied h1 _ hu => exact .inl (same hu.keeps.2.2.2 nofun (num h1 (by decide) (by decide)))
  | send h1 _ _ _ _ hu => exact .inl (same hu.rooms_eq nofun (num h1 (by decide) (by decide)))
  | look h1 _ hu | miss h1 _ hu => exact .inl (same hu.rooms_eq nofun (num h1 (by decide) (by decide)))
  | wait h1 hu | intr h1 hu => exact .inl (same hu.rooms_eq nofun (num h1 (by decide) (by decide)))
  | lock _ h1 | unlock _ h1 => exact .inl (same rfl nofun (off h1))
  | started _ _ _ h1 | refused _ _ _ h1 | joined _ _ _ h1 =>
    exact .inl (same rfl nofun (num h1 (by decide) (by decide)))
  | @exit c J u v d h1 h2 h3 _ hu =>
    have h4 : v.rooms = u.rooms := hu.rooms_eq
    refine .inl ⟨fun r hr => show r ∈ d.rooms v.rooms from h4.symm ▸ hr, fun _ => ?_,
      .inl (num h1 (by decide) (by decide))⟩
    rcases h2 with rfl | ⟨rfl, _⟩ <;> exact h3

/-- **What is mapped, step by step**, where the host takes back what it is given. -/
theorem Filled.turn (O : Z.Ok img os hw Q) (hap : S.Ledger.Apart os) (h : Filled os γ s)
    (T : Z.Turn img os hw Q s e s' γ γ' k o μ ν t t')
    (hl : ∀ args, os.leavesMapped 10 args = false) (h0 : ∀ a, Asks img μ none 10 a → ν.t.reg .rax = 0) :
    Filled os γ' s' := by
  have H := O.host
  have hreg : μ.t.reg = t.reg := by rw [T.sees]; rfl
  have hrip : μ.t.rip = t.rip := by rw [T.sees]; rfl
  have old := T.stepped.before
  -- where nothing is mapped, and no room goes
  have less : s'.mapped.Sublist s.mapped → (∀ q ∈ s'.mapped, ∀ r ∈ (γ k).rooms, q = (8 * r.1, 8 * r.2) →
      o ≠ .gone ∧ r ∈ (γ' k).rooms) → Filled os γ' s' := fun h1 h2 => by
    refine ⟨h.once.sublist h1, fun q hq => ?_⟩
    rcases h.room q (h1.subset hq) with h3 | ⟨j, u, r, h3, h4, h5, h6⟩
    · exact .inl h3
    · by_cases hj : j = k
      · subst hj
        obtain ⟨h7, h8⟩ := h2 q hq r h5 h6
        exact .inr ⟨j, t', r, T.stepped.behind, Bool.eq_false_iff.mpr fun h => h7 (T.done.mp h), h8, h6⟩
      · obtain ⟨h7, h8⟩ := T.others j hj u h3
        exact .inr ⟨j, u, r, h7, h4, by rw [h8]; exact h5, h6⟩
  rcases T.tale with ⟨v, hv, ha⟩ | ⟨h1, rfl, h2⟩
  · rcases ha.trades with ⟨h1, h2, h3⟩ | ⟨b, n, h1, h2, h3, h4, h5, rfl⟩ | ⟨b, n, h1, h2, h3, rfl⟩
    · rw [Tale.rooms_on hv] at h1 h2
      refine less ?_ fun q _ r hr _ => ⟨fun ho => (by rw [h2 ho] at hr; cases hr), h1 r hr⟩
      rcases h3 with h3 | ⟨rfl, n, h3, h4⟩
      · rw [hreg, hrip] at h3
        exact T.stepped.maps H h3
      · obtain ⟨r, rfl, b1, b2, b3, b4, b5, b6⟩ := h3.answer T.stepped T.sees (T.saw nofun)
        rw [b5]
        refine call_less ?_
        rw [b3]
        have h7 : t.args.getD 0 0 = 8 * n := b4
        refine (H.maps_two t.args r).2 fun h8 => ?_
        rw [h7] at h8
        obtain ⟨b, rfl⟩ := fits_word h8
        exact h4 b b1 (fits_maps.mp h8)
    · rw [Tale.rooms_on hv] at h1
      obtain ⟨r, rfl, b1, b2, b3, b4, b5, b6⟩ := h2.answer T.stepped T.sees (T.saw nofun)
      have hr : r = 8 * b := b1.symm.trans h3
      have hm : os.maps (t.reg .rax) t.args r = some (8 * b, 8 * n) := by
        rw [b3, ← hr]
        have h7 : t.args.getD 0 0 = 8 * n := b4
        rw [← h7]
        exact (H.maps_two t.args r).1 (by rw [h7, hr]; exact fits_maps.mpr h5)
      have h8 : s'.mapped = (8 * b, 8 * n) :: s.mapped := by rw [b5]; exact S.Ledger.call_added hm
      have hd : t'.done = false := Bool.eq_false_iff.mpr fun h => nomatch T.done.mp h
      refine ⟨by
        rw [h8]
        refine List.nodup_cons.mpr ⟨fun hq => ?_, h.once⟩
        rcases hap _ _ _ _ _ _ _ _ _ _ _ b6 (b3 ▸ hm) hq with h | h
        · cases (H.not_fixed (n := 2) (by decide)).symm.trans h
        · have h9 := Nat.lt_add_of_pos_right (n := 8 * b) (Nat.mul_pos (Nat.succ_pos 7) h4)
          exact h.elim (Nat.not_le_of_lt h9) (Nat.not_le_of_lt h9), fun q hq => ?_⟩
      rw [h8] at hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact .inr ⟨k, t', (b, n), T.stepped.behind, hd, by rw [h1]; exact .head _, rfl⟩
      · rcases h.room q hq with h3 | ⟨j, u, r, h3, h4, h5, h6⟩
        · exact .inl h3
        · by_cases hj : j = k
          · subst hj
            exact .inr ⟨j, t', r, T.stepped.behind, hd, by rw [h1]; exact .tail _ h5, h6⟩
          · obtain ⟨h7, h8⟩ := T.others j hj u h3
            exact .inr ⟨j, u, r, h7, h4, by rw [h8]; exact h5, h6⟩
    · rw [Tale.rooms_on hv] at h1
      obtain ⟨r, rfl, b1, _, b3, b4, b5, _⟩ := h2.answer T.stepped T.sees (T.saw nofun)
      have hr : r = 0 := b1.symm.trans (h0 _ h2)
      subst hr
      have hu : os.unmaps (t.reg .rax) t.args = some (8 * b, 8 * n) := by
        rw [b3, H.unmaps_ten]
        show some (t.reg .rdi, t.reg .rsi) = _
        rw [b4, ← hreg, h3]
      have hm : os.maps (t.reg .rax) t.args 0 = none := H.maps_other (by rw [b3]; decide) (by rw [b3]; decide) _ _
      have hsub : s'.mapped.Sublist s.mapped := by rw [b5]; exact call_less hm
      refine less hsub fun q hq r hr hqr => ⟨nofun, ?_⟩
      rw [h1] at hr
      rcases List.mem_cons.mp hr with rfl | hr
      · -- the range is gone
        have h9 : s'.mapped = s.mapped.erase (8 * b, 8 * n) := by
          rw [b5, S.callState, hm]
          show (((os.unmaps (t.reg .rax) t.args).filter fun _ =>
            decide (0 = 0 ∧ os.leavesMapped (t.reg .rax) t.args = false)).elim s.mapped s.mapped.erase) = _
          rw [hu, Option.filter, if_pos (decide_eq_true ⟨rfl, by rw [b3]; exact hl _⟩)]
          rfl
        rw [h9, hqr] at hq
        exact absurd rfl (h.once.mem_erase_iff.mp hq).1
      · exact hr
  · refine less ?_ fun q _ r hr _ => ⟨nofun, by rw [h2]; exact hr⟩
    exact T.stepped.maps H (by rw [← hrip]; exact fun h => absurd h h1.1.2)

/-- An event of no thread changes neither. -/
theorem Filled.idle (h : Filled os γ s) (h0 : s'.mapped = s.mapped)
    (h1 : ∀ {j u}, s.threads j = some u → ∃ u', s'.threads j = some u' ∧ norm u' = norm u) : Filled os γ s' := by
  refine ⟨h0 ▸ h.once, fun q hq => ?_⟩
  rcases h.room q (h0 ▸ hq) with h2 | ⟨k, u, r, h2, h3, h4⟩
  · exact .inl h2
  · obtain ⟨u', h5, h6⟩ := h1 h2
    exact .inr ⟨k, u', r, h5, (congrArg S.Thread.done h6).trans h3, h4⟩

theorem Filled.start (h : s.mapped = os.loaded) (h0 : os.loaded.Nodup) : Filled os γ s :=
  ⟨h ▸ h0, fun _ hq => .inl (h ▸ hq)⟩

end Gabbro.Core.Lang.M0a.OnS
