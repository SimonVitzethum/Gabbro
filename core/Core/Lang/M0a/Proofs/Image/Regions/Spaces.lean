module

public import Core.Lang.M0a.Proofs.Image.Regions.Traced

/-
  Disjoint regions and memory safety of a run of an image.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal Gabbro.Core.S

variable {I : Img} {T : Mid → Due → Pt → Prop} {o u u' v : Mid} {d d' d₀ : Due} {t t' : S.Thread} {s s' : S.SState}
  {img : S.SImage} {os : S.Os} {hw : S.SHw} {e : S.SEv} {tr : S.STrace} {fin : S.SState} {i j c c' : Nat}
  {f : Nat → Place} {a b b' l l' n n' k p r : Nat} {args : List Nat} {ps : List S.Pending}

theorem up {x y z : Nat} (h : x + y ≤ z) : 8 * x + 8 * y ≤ 8 * z := by
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left 8 h

theorem up' {x y z : Nat} (h : z < x + y) : 8 * z + 8 ≤ 8 * x + 8 * y := by
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left 8 h

/-- The range a mapping makes lies apart from every range mapped before. -/
theorem Calls.maps {mp : List (Nat × Nat)} (h : Calls I t mp r u d u' d') (H : Host I img os hw)
    (hm : os.maps (t.reg .rax) t.args r = some (a, n)) : ∀ q ∈ mp, a + n ≤ q.1 ∨ q.1 + q.2 ≤ a := by
  have other : t.reg .rax ≠ 2 → t.reg .rax ≠ 5 → False := fun h2 h5 => by
    rw [H.maps_other h2 h5] at hm
    cases hm
  cases h with
  | @map _ b₁ m h1 h2 h3 _ h5 h6 _ =>
    subst h3
    have hargs : t.args.getD 0 0 = 8 * m := h2
    rw [h1, (H.maps_two t.args _).1 (by rw [hargs]; exact fits_maps.mpr h5), hargs] at hm
    cases hm
    exact h6
  | @noMap _ m h1 h2 h3 =>
    have hargs : t.args.getD 0 0 = 8 * m := h2
    rw [h1, (H.maps_two t.args r).2 (by rw [hargs]; exact h3)] at hm
    cases hm
  | unmap h1 | send h1 | look h1 | exit h1 | wait h1 =>
    exact (other (by rw [h1]; exact nofun) (by rw [h1]; exact nofun)).elim

/-- No call of the thread reads memory or has it filled. -/
theorem Calls.reads {mp : List (Nat × Nat)} (h : Calls I t mp r u d u' d') (H : Host I img os hw)
    (hm : img.io.reads (t.reg .rax) t.args = some (a, n)) : n = 0 := by
  rw [H.io] at hm
  have other : t.reg .rax ≠ 1 → n = 0 := fun h1 => by
    rw [show S.genericContract.io.reads (t.reg .rax) t.args = none from if_neg h1] at hm
    cases hm
  cases h with
  | send h1 _ h3 =>
    rw [show S.genericContract.io.reads (t.reg .rax) t.args = some (t.reg .r10, t.reg .r8) from if_pos h1] at hm
    cases hm
    exact h3
  | map h1 | noMap h1 | unmap h1 | look h1 | exit h1 | wait h1 => exact other (by rw [h1]; exact nofun)

/-- A call marks nothing. -/
theorem Does.call_op (hd : Does I os o d₀ s t (.call k a args r ps) s' t' u d u' d') (H : Host I img os hw)
    (h : Alive I T u d t s) (hq : tr[i]? = some (s, .call k a args r ps)) : tr.op img i = none := by
  cases hd with
  | still hs => exact hs.elim
  | crash he | go he | mark he | miss he | intr _ he => cases he
  | call he _ _ hc =>
    cases he
    exact shown_called H h hq hc

namespace Traced

variable (K : Traced I T o d₀ img os hw tr fin f)

include K

theorem sized (h : Allocates tr img c b n l) : 0 < n ∧ n % 8 = 0 ∧ b % 8 = 0 := by
  obtain ⟨_, _, _, hx⟩ := h
  obtain ⟨s, e, hq⟩ := of_op hx
  obtain ⟨b₁, n₁, rfl, rfl, _, _, h1, _⟩ := K.made hx hq
  exact ⟨Nat.mul_pos (Nat.succ_pos 7) h1, Nat.mul_mod_right 8 _, Nat.mul_mod_right 8 _⟩

/-- A new region has no byte of an open one. -/
theorem apart (h : Allocates tr img c b n l) (h' : Allocates tr img c' b' n' l') (ho : Open tr img c b c') :
    b + n ≤ b' ∨ b' + n' ≤ b := by
  obtain ⟨_, _, _, hx⟩ := h'
  obtain ⟨s, e, hq⟩ := of_op hx
  obtain ⟨b₁, n₁, rfl, rfl, _, _, _, h1, _⟩ := K.made hx hq
  obtain ⟨g, h2, rfl, rfl⟩ := (K.at_ hq).2.1.only c b n l h ho
  rcases h1 g h2 with h3 | h3
  · exact .inr (up h3)
  · exact .inl (up h3)

theorem once (h : Allocates tr img c b n l) (m n' l' : Nat) (h' : Allocates tr img m b n' l') : ¬ Open tr img c b m := by
  intro ho
  rcases K.apart h h' ho with h1 | h1
  · exact absurd h1 (Nat.not_le_of_lt (Nat.lt_add_of_pos_right (K.sized h).1))
  · exact absurd h1 (Nat.not_le_of_lt (Nat.lt_add_of_pos_right (K.sized h').1))

/-- A region of this start is open or was given back. -/
theorem open_or (h : Allocates tr img c b n l) (h1 : c < i) (h2 : ¬ CrashBetween tr c i) :
    Open tr img c b i ∨ ∃ g, FreesFrom tr img c g b ∧ g < i := by
  by_cases ho : Open tr img c b i
  · exact .inl ho
  · exact .inr (K.seen.freed h h1 h2 (fun m n l _ h => K.once ‹_› m n l h) ho)

/-- Memory is used again only where its region was freed before. -/
theorem reused (h : Allocates tr img c b n l) (h' : Allocates tr img c' b' n' l') (h0 : c < c') (h1 : b < b' + n')
    (h2 : b' < b + n) : CrashBetween tr c c' ∨ ∃ g, FreesFrom tr img c g b ∧ SHb tr img g c' := by
  by_cases hc : CrashBetween tr c c'
  · exact .inl hc
  · rcases K.open_or h h0 hc with ho | ⟨g, h3, h4⟩
    · rcases K.apart h h' ho with h3 | h3
      · exact absurd h2 (Nat.not_lt_of_le h3)
      · exact absurd h1 (Nat.not_lt_of_le h3)
    · refine .inr ⟨g, h3, same_thread (k := 0) h4 ?_ (K.seen.made_thread h')⟩
      exact h3.2.1.elim K.seen.op_thread K.seen.op_thread

theorem live_one (h : Allocates tr img c b n l) (h' : Allocates tr img c' b' n' l') (hl : LiveAt tr img c i)
    (hl' : LiveAt tr img c' i) (h1 : b < b' + n') (h2 : b' < b + n) : ¬ c < c' := by
  intro h0
  obtain ⟨_, _, _, h3, h4, h5, h6⟩ := hl
  obtain ⟨_, _, _, _, h7, _⟩ := hl'
  obtain ⟨rfl, _, _⟩ := h.same h3
  have h7 := S.shb_lt h7
  rcases K.reused h h' h0 h1 h2 with h8 | ⟨g, h8, h9⟩
  · exact h5 (crash_wider h8 (Nat.le_refl c) (Nat.le_of_lt h7))
  · have h10 := Nat.lt_trans (S.shb_lt h9) h7
    rcases h6 g h8.1 (h8.2.1.elim (fun h => .inl ⟨_, h⟩) fun h => .inr (.inr h)) h8.2.2 with rfl | h11
    · exact Nat.lt_irrefl _ h10
    · exact Nat.lt_asymm h10 (S.shb_lt h11)

/-- Regions live at one step that overlap are one. -/
theorem live_same (h : Allocates tr img c b n l) (h' : Allocates tr img c' b' n' l') (hl : LiveAt tr img c i)
    (hl' : LiveAt tr img c' i) (h1 : b < b' + n') (h2 : b' < b + n) : c = c' := by
  rcases Nat.lt_trichotomy c c' with h0 | h0 | h0
  · exact absurd h0 (K.live_one h h' hl hl' h1 h2)
  · exact h0
  · exact absurd h0 (K.live_one h' h hl' hl h2 h1)

/-- **Regions are disjoint.** -/
theorem disjoint (h0 : img.decl.locks = []) : S.Disjoint tr img := by
  refine ⟨fun c b n l h => ⟨K.sized h, fun q hq => by rw [h0] at hq; cases hq⟩, fun c b n l k p ly h x hx => ?_,
    fun i c c' b n l b' n' l' hl hl' h h' h1 h2 => K.live_same h h' hl hl' h1 h2,
    fun c c' b n l b' n' l' h0 h h' h1 h2 => K.reused h h' h0 h1 h2⟩
  obtain ⟨s, e, hq⟩ := of_op h
  obtain ⟨b₁, n₁, _, _, _, rfl, _⟩ := K.made h hq
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
  rfl

/-- A region of the line is live, mapped and held. -/
theorem region (hq : tr[i]? = some (s, e)) (h1 : (f i).due = .no) (h2 : (f i).thr.done = false)
    (ht : tr.thread i = some 0) {g : Nat × Nat} (hg : g ∈ I.mine ++ (f i).mid.rooms) :
    ∃ m, Allocates tr img m (8 * g.1) (8 * g.2) 0 ∧ LiveAt tr img m i ∧ S.Mapped tr img m ∧
      ∀ w, HoldsWith tr img 0 (8 * g.1) i w := by
  have L := (K.at_ hq).2.1
  rw [h1] at L
  obtain ⟨m, h3, h4, h5⟩ := L.made g hg
  refine ⟨m, h3, K.seen.live h4 h3 ht, h5, fun w => K.seen.holds h4 h3 ht fun j h6 h7 => K.undone hq h2 h7 fun h8 => ?_⟩
  exact h4.calm (crash_wider h8 (Nat.le_of_lt h6) (Nat.le_refl i))

/-- An access lies in a region of the line. -/
theorem accessed {x : S.SAccess} (hx : tr.access img i = some x) : ∃ m, ∃ g : Nat × Nat, ∃ z, x.thread = 0 ∧ x.addr = 8 * z ∧ g.1 ≤ z ∧
    z < g.1 + g.2 ∧ Allocates tr img m (8 * g.1) (8 * g.2) 0 ∧ LiveAt tr img m i ∧ S.Mapped tr img m ∧
      ∀ w, HoldsWith tr img 0 (8 * g.1) i w := by
  cases hq : tr[i]? with
  | none => rw [S.STrace.access, hq] at hx; cases hx
  | some q =>
    obtain ⟨s, e⟩ := q
    obtain ⟨ha, _, hd⟩ := K.at_ hq
    obtain ⟨h1, h2, h3, z, h4, g, h5, h6, h7⟩ := hd.access K.host ha hq hx
    obtain ⟨m, h8, h9⟩ := K.region hq h3 h1 (K.seen.access_thread hx) h5
    exact ⟨m, g, z, h2, h4, h6, h7, h8, h9⟩

/-- What a call gives back is mapped, and no open region has a byte of it. -/
theorem unmapped {x : Nat × Nat} (hq : tr[i]? = some (s, .call k a args r ps)) (hm : img.io.unmaps a args = some x) :
    x ∈ s.mapped ∧ ∃ b₁ n₁, x = (8 * b₁, 8 * n₁) ∧ ∀ c b n l, Allocates tr img c b n l → Open tr img c b i →
      ∃ g : Nat × Nat, Off (b₁, n₁) g ∧ b = 8 * g.1 ∧ n = 8 * g.2 := by
  obtain ⟨_, L, hd⟩ := K.at_ hq
  obtain ⟨_, h1, h2, _, _, _, v, _, hc⟩ := hd.called rfl
  have hu : os.unmaps ((f i).thr.reg .rax) (f i).thr.args = some x := by rw [← h1, ← h2, ← K.host.img_unmaps]; exact hm
  have other : (f i).thr.reg .rax ≠ 10 → False := fun h3 => by rw [K.host.unmaps_other h3] at hu; cases hu
  generalize hdue : (f i).due = d at *
  generalize (f (i + 1)).mid = u' at *
  generalize (f (i + 1)).due = d' at *
  cases hc with
  | @unmap b₁ n₁ h3 h4 h5 =>
    rw [h3, K.host.unmaps_ten] at hu
    have h6 : x = (8 * b₁, 8 * n₁) := by rw [← h4, ← h5]; exact (Option.some.inj hu).symm
    obtain ⟨_, h7, h8⟩ := L.gone b₁ n₁ rfl
    refine ⟨h6 ▸ h7, b₁, n₁, h6, fun c b n l h9 ho => ?_⟩
    obtain ⟨g, h10, h11⟩ := L.only c b n l h9 ho
    exact ⟨g, h8 g h10, h11⟩
  | map h3 | noMap h3 | send h3 | look h3 | exit h3 | wait h3 =>
    exact (other (by rw [h3]; exact nofun)).elim

/-- A call marks nothing. -/
theorem call_op (hq : tr[i]? = some (s, .call k a args r ps)) : tr.op img i = none := by
  obtain ⟨ha, _, hd⟩ := K.at_ hq
  exact hd.call_op K.host ha hq

/-- **Memory safety.** -/
theorem memSafe (b : Bare img.decl) : S.MemSafe tr img := by
  have own : ∀ {i : Nat} {s : S.SState} {e : S.SEv}, tr[i]? = some (s, e) → Own e := fun hq => K.seen.own_at hq
  have dur : ∀ {x}, img.decl.durable ≠ some x := fun h => by rw [b.durable] at h; cases h
  have plain : ∀ {i : Nat} {s : S.SState} {e : S.SEv}, tr[i]? = some (s, e) → ∀ x : Nat × Nat × Nat, x ∉ s.aliases := fun hq x hx => by
    have h1 := K.plain _ (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hq).1)
    rw [state_at hq] at h1
    rw [h1] at hx
    cases hx
  refine ⟨fun c b n l s e k t h hq hk ht x h1 h2 _ _ => ?_, fun _ _ _ _ _ _ _ h => absurd h dur,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => absurd h dur, fun j s k n args r ps a m hq hm => ?_,
    fun j s k n args r ps a m hq hm => ⟨?_, fun _ _ h => absurd h dur, fun c b n' l h h1 h2 h3 h4 => ?_⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => absurd h dur, fun i x hx => ?_, fun i s k n args r ps a m hq w hw h0 => ?_,
    fun _ _ _ _ hq => (own hq).elim, fun g k b hk hg => .inr ?_, fun _ _ _ hq => own hq, fun _ _ _ _ _ hq => own hq,
    fun _ _ _ _ hq => own hq, fun _ _ _ _ _ hq => own hq, fun _ _ _ _ hq => own hq, fun _ _ _ _ hq => own hq,
    fun _ _ _ _ hq => own hq, fun _ _ _ _ _ hq => own hq, fun _ _ _ _ hq => own hq, fun _ _ _ _ hq => own hq,
    fun _ _ _ _ _ hq => own hq, fun _ _ _ _ _ hq => own hq, fun _ _ _ _ hq _ _ _ _ hx => absurd hx (plain hq _),
    fun _ _ _ _ hq _ _ _ _ hx => absurd hx (plain hq _), fun _ _ _ _ hq => own hq⟩
  · obtain ⟨_, _, _, hx⟩ := h
    obtain ⟨_, _, rfl, rfl, _, _, _, _, h3, _⟩ := K.made hx hq
    have ha := (K.at_ hq).1
    obtain ⟨_, rfl⟩ := ha.unique ht
    refine ⟨h3 x h1 h2, fun j t' hj => ?_⟩
    obtain ⟨_, rfl⟩ := ha.unique hj
    exact h3 x h1 h2
  · obtain ⟨_, rfl, rfl, _, _, _, v, _, hc⟩ := (K.at_ hq).2.2.called rfl
    exact hc.maps K.host ((K.host.img_maps _ _ _).symm.trans hm)
  · exact (K.unmapped hq hm).1
  · obtain ⟨b₁, n₁, h5, h6⟩ := (K.unmapped hq hm).2
    have hop : tr.op img j = none := K.call_op hq
    have hne : c ≠ j := fun he => by
      subst he
      obtain ⟨_, _, _, h⟩ := h
      rw [hop] at h
      cases h
    have h1 : c < j := Nat.lt_of_le_of_ne h1 hne
    cases h5
    rcases K.open_or h h1 h2 with ho | ⟨g, h7, h8⟩
    · obtain ⟨g, h7, rfl, rfl⟩ := h6 c b n' l h ho
      rcases h7 with h7 | h7
      · exact absurd h3 (Nat.not_lt_of_le (up h7))
      · exact absurd h4 (Nat.not_lt_of_le (up h7))
    · refine ⟨g, h7, same_thread (k := 0) h8 (h7.2.1.elim K.seen.op_thread K.seen.op_thread) (K.seen.call_thread hq)⟩
  · obtain ⟨m, g, z, h1, h2, h3, h4, h5, h6, h7, h8⟩ := K.accessed hx
    refine .inl ⟨m, _, _, _, h5, ?_, ?_, h6, h7, ?_⟩
    · rw [h2]; exact Nat.mul_le_mul_left 8 h3
    · rw [h2]; exact up' h4
    · rw [h1]; exact h8 _
  · obtain ⟨_, rfl, rfl, _, _, _, v, _, hc⟩ := (K.at_ hq).2.2.called rfl
    rcases hw with ⟨hw, _⟩ | ⟨hw, _⟩
    · rw [hc.reads K.host hw] at h0
      cases h0
    · rw [K.host.io] at hw
      cases hw
  · have h0 : k = 0 := K.seen.thread hk
    subst h0
    have : ∃ s e, tr[g]? = some (s, e) := by rcases hg with ⟨_, h⟩ | h | h <;> exact of_op h
    obtain ⟨s, e, hq⟩ := this
    obtain ⟨h1, h2, b₁, n₁, rfl, h3, _⟩ := K.ended hg hq
    obtain ⟨m, h4, h5, _, h6⟩ := K.region hq h1 h2 hk h3
    exact ⟨h6 _, fun _ => .inl (h6 _), m, _, _, h4, h5⟩

end Traced

end Gabbro.Core.Lang.M0a.OnS
