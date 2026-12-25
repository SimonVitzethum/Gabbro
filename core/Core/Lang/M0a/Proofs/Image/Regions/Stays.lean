module

public import Core.Lang.M0a.Proofs.Image.Regions.Spaces

/-
  Private memory stays the image's own, no region outlives the thread that has it, and every access is one of a whole
  word of its region.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal Gabbro.Core.S

variable {I : Img} {T : Mid → Due → Pt → Prop} {o u u' v : Mid} {d d' d₀ : Due} {t t' : S.Thread} {s s' : S.SState}
  {img : S.SImage} {os : S.Os} {hw : S.SHw} {e : S.SEv} {tr : S.STrace} {fin : S.SState} {i j c c' : Nat}
  {f : Nat → Place} {a b b' l l' n n' k p r : Nat} {args : List Nat} {ps : List S.Pending}

namespace Traced

variable (K : Traced I T o d₀ img os hw tr fin f)

include K

/-- The last region made at an address that is private memory. -/
theorem private_at (h : PrivateAt tr img c b i) : b = 8 * ownWord ∧ I.own ≠ 0 := by
  obtain ⟨⟨n, l, p, ly, hx⟩, _⟩ := h
  obtain ⟨s, e, hq⟩ := of_op hx
  obtain ⟨b₁, n₁, h1, _, _, _, _, _, _, ⟨h2, _⟩ | ⟨_, h2, _, h3⟩⟩ := K.made hx hq
  · cases h2
  · exact ⟨h2 ▸ h1, h3⟩

/-- **Private memory stays its own.** -/
theorem privateKept (hb : Bare img.decl) : S.PrivateKept tr img := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ h => ?_, fun i b h => ?_, fun i c b h => ⟨fun _ _ _ hx => ?_, fun hx => ?_, fun hx => ?_,
    fun r hx => ?_⟩⟩
  · rw [hb.durable] at h
    cases h
  · obtain ⟨s, e, hq⟩ := of_op h
    obtain ⟨h1, h2, b₁, n₁, rfl, h3, h4⟩ := K.ended (.inr (.inr h)) hq
    have hb₁ : b₁ = ownWord ∧ I.own ≠ 0 := by
      rcases h4 with ⟨h4, _⟩ | ⟨_, h4⟩
      · rw [h] at h4; cases h4
      · exact h4
    obtain ⟨rfl, h0⟩ := hb₁
    have L := (K.at_ hq).2.1
    rw [h1] at L
    obtain ⟨m, h5, h6, _⟩ := L.made _ h3
    obtain ⟨k, p, ly, h7⟩ := id h5
    obtain ⟨s', e', hq'⟩ := of_op h7
    refine ⟨m, ?_, h6.lt, fun j n l h8 h9 h10 => K.once h5 j n l h10 (h6.earlier h8 (Nat.le_of_lt h9))⟩
    obtain ⟨b₂, _, h8, _, _, _, _, _, _, ⟨_, h9⟩ | ⟨rfl, _⟩⟩ := K.made h7 hq'
    · exact absurd (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) h8) (h9 (ownWord, I.own) (Img.mine_mem h0))
    · exact ⟨_, _, _, _, h7⟩
  · exact K.seen.not_op rfl hx
  · exact K.seen.not_op rfl hx
  · exact K.seen.not_op rfl hx
  · obtain ⟨rfl, h1⟩ := K.private_at h
    obtain ⟨s, e, hq⟩ := of_op hx
    obtain ⟨_, _, b₁, n₁, h2, _, ⟨_, h3⟩ | ⟨h3, _⟩⟩ := K.ended (.inl ⟨r, hx⟩) hq
    · exact h3 _ (Img.mine_mem h1) (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) h2)
    · rw [hx] at h3
      cases h3

/-- **Confinement.** -/
theorem confined (hb : Bare img.decl) : S.Confined tr img hw := by
  refine ⟨K.privateKept hb, fun _ _ _ _ _ _ _ hx => absurd hx (K.seen.not_op rfl),
    fun i s k n args r ps _ _ _ _ hq hg => ?_, fun _ _ _ _ => K.seen.no_window,
    fun _ _ _ _ _ _ _ hx => absurd hx (K.seen.not_op rfl), fun i j h => ?_⟩
  · rw [K.seen.no_grant (List.mem_of_getElem? hq) rfl] at hg
    cases hg
  · obtain ⟨s, k, n, args, r, ps, t, hq, h1, _⟩ := h
    have h2 := K.seen.calls _ (List.mem_of_getElem? hq) _ _ _ _ _ rfl
    rw [K.host.io] at h1
    have h1 : n = 8 := (decide_eq_true_iff (p := n = 8)).mp h1
    subst h1
    rcases h2 with h2 | h2 | h2 | h2 | h2 | h2
    · cases h2
    · cases h2
    · cases h2
    · cases h2.1
    · cases h2
    · cases h2

/-- The step that ends a thread is its exit, and it has no region then. -/
theorem exits (h : tr.ends i k ∨ tr.endsEnd fin i k) : k = 0 ∧ tr.thread i = some 0 ∧ hand I (f i).mid (f i).due = [] := by
  have key : ∀ {s k' n args r ps}, tr[i]? = some (s, .call k' n args r ps) → (s.threads k).map Thread.done = some false →
      ((stateAt tr fin (i + 1)).threads k).map Thread.done = some true →
      k = 0 ∧ tr.thread i = some 0 ∧ hand I (f i).mid (f i).due = [] := fun {s k' n args r ps} hq h1 h2 => by
    obtain ⟨ha, _, hd⟩ := K.at_ hq
    have hk : k = 0 := by
      cases ht : s.threads k with
      | none => rw [ht] at h1; cases h1
      | some t => exact (ha.unique ht).1
    subst hk
    refine ⟨rfl, K.seen.call_thread hq, ?_⟩
    have ha' := K.walk.alive (i + 1) (List.getElem?_eq_some_iff.mp hq).1
    rw [ha'.zero] at h2
    have h2 : (f (i + 1)).thr.done = true := Option.some.inj h2
    obtain ⟨_, rfl, rfl, _, _, h3, v, hv, hc⟩ := hd.called rfl
    rw [h3, K.host.exits] at h2
    generalize (f i).due = d at *
    generalize (f (i + 1)).mid = u' at *
    generalize (f (i + 1)).due = d' at *
    cases hc with
    | exit _ h4 h5 _ =>
      have h6 : (f i).mid.rooms = [] := hv ▸ h5
      rcases h4 with rfl | ⟨rfl, h4⟩
      · exact h6
      · show I.mine ++ (f i).mid.rooms = []
        rw [h6, Img.mine, if_pos h4]
        rfl
    | map h4 | noMap h4 | send h4 | look h4 | unmap h4 | wait h4 => rw [h4] at h2; cases h2
  rcases h with (⟨s, k', n, args, r, ps, hq, h1, h2⟩ | ⟨_, _, hq, _⟩ | ⟨_, _, hq, _⟩) |
    (⟨k', n, args, r, ps, s, hq, h1, h2, h3⟩ | ⟨_, _, hq, _⟩ | ⟨_, _, hq, _⟩)
  · refine key hq h1 ?_
    cases hq' : tr[i + 1]? with
    | none => rw [hq'] at h2; cases h2
    | some q =>
      rw [hq'] at h2
      rw [state_at (s := q.1) (e := q.2) hq']
      exact h2
  · exact (K.seen.own_at hq).elim
  · exact (K.seen.own_at hq).elim
  · refine key hq h1 ?_
    rw [h2, state_last]
    exact h3
  · exact (K.seen.own_at hq).elim
  · exact (K.seen.own_at hq).elim

/-- **No region outlives its thread.** -/
theorem noLeak : S.NoLeak tr img fin := by
  refine ⟨fun i k b h hh => ?_, fun i k _ l j rank hl => absurd hl.2.2.1 (K.seen.not_op rfl)⟩
  rcases h with ⟨h, _⟩ | ⟨_, _, hx⟩
  · obtain ⟨rfl, h1, h2⟩ := K.exits h
    obtain ⟨c, n, l, h3, h4⟩ := K.seen.held hh h1
    have hi := Nat.le_of_lt (thread_inside h1)
    obtain ⟨g, h5, _⟩ := (K.ledger i hi).only c b n l h3 h4
    rw [h2] at h5
    cases h5
  · exact absurd hx (K.seen.not_op rfl)

/-- **Typed memory.** -/
theorem typed : S.Typed tr img := by
  intro i x hx
  obtain ⟨m, g, z, _, h2, h3, h4, h5, h6, _⟩ := K.accessed hx
  obtain ⟨k, p, ly, h7⟩ := h5
  obtain ⟨s, e, hq⟩ := of_op h7
  obtain ⟨b₁, n₁, h8, h9, _, h10, _⟩ := K.made h7 hq
  refine .inl ⟨m, _, _, _, k, p, ly, h7, ?_, ?_, h6, ?_, ?_⟩
  · rw [h2]; exact Nat.mul_le_mul_left 8 h3
  · rw [h2]; exact up' h4
  · rw [h10, h2, ← h9]
    refine List.mem_map.mpr ⟨z - g.1, List.mem_range.mpr ?_, ?_⟩
    · rw [Nat.mul_div_cancel_left _ (Nat.succ_pos 7)]
      exact Nat.sub_lt_left_of_lt_add h3 h4
    · rw [Nat.mul_sub]
  · rw [h2]
    exact Nat.mul_mod_right 8 z

end Traced

end Gabbro.Core.Lang.M0a.OnS
