module

public import Core.Trusted.Proofs.Memory.Litmus.ForbidB
import Init.Omega

/-
  Store buffering and independent reads of independent writes with sequentially consistent accesses: machine B forbids
  both, because its order of these accesses extends happens-before and a read among them takes the last write.
-/

public section

namespace Gabbro.Core.Axiomatic.Litmus

open Gabbro.Core.Ref

variable {x : Execution}

/-- What the word `l` held before the sequentially consistent writes of it: the read names no update, or one of another
    order that happens before all of them, as the creation of the cell does. -/
@[expose] def Initial (x : Execution) (r : Event) : Prop :=
  r.rf = none ∨ ∃ u, r.rf = some u ∧ ¬ x.IsSc u ∧ ∀ v, x.IsSc v → x.WritesAt v r.loc → Hb x u v

/-- Among finitely many numbers with a property, one lies last in a strict order that is total on them. -/
theorem last_exists {S : Nat → Nat → Prop} {P : Nat → Prop} (irr : ∀ i, ¬ S i i) (tr : ∀ i j k, S i j → S j k → S i k)
    (tot : ∀ i j, P i → P j → i ≠ j → S i j ∨ S j i) (n : Nat) (hn : ∀ i, P i → i < n) (h0 : ∃ i, P i) :
    ∃ m, P m ∧ ∀ i, P i → ¬ S m i := by
  induction n generalizing P with
  | zero =>
    obtain ⟨i, hi⟩ := h0
    exact absurd (hn i hi) (Nat.not_lt_zero i)
  | succ n ih =>
    by_cases h1 : ∃ i, P i ∧ i < n
    · obtain ⟨m, ⟨hm, hmn⟩, h2⟩ := ih (P := fun i => P i ∧ i < n) (fun i j hi hj => tot i j hi.1 hj.1) (fun i hi =>
      hi.2) h1
      by_cases h3 : P n ∧ S m n
      · refine ⟨n, h3.1, fun i hi h4 => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp (hn i hi) with h5 | rfl
        · exact h2 i ⟨hi, h5⟩ (tr _ _ _ h3.2 h4)
        · exact irr i h4
      · refine ⟨m, hm, fun i hi h4 => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp (hn i hi) with h5 | rfl
        · exact h2 i ⟨hi, h5⟩ h4
        · exact h3 ⟨hi, h4⟩
    · obtain ⟨i, hi⟩ := h0
      refine ⟨i, hi, fun j hj h4 => ?_⟩
      have h5 : ∀ k, P k → k = n := fun k hk =>
        (Nat.lt_succ_iff_lt_or_eq.mp (hn k hk)).resolve_left fun h6 => h1 ⟨k, hk, h6⟩
      rw [h5 i hi, h5 j hj] at h4
      exact irr n h4

/-- **The order of the sequentially consistent accesses**: it is strict, extends happens-before, and a read among them
    that finds the initial word stands before every one of these writes of a byte it reads. -/
theorem scLine (W : x.WellFormed) (R : Runtime x) (hn : NoCrash x) : ∃ S : Nat → Nat → Prop, (∀ i, ¬ S i i) ∧
    (∀ i j k, S i j → S j k → S i k) ∧ (∀ i j, x.IsSc i → x.IsSc j → Hb x i j → S i j) ∧
    ∀ i j h h' w r, At x i h w → At x j h' r → w.kind.writes = true → w.order = .sc → r.kind = .read → r.order = .sc →
      w.loc = r.loc → w.part.meets r.part = true → Initial x r → S j i := by
  obtain ⟨S, irr, tr, tot, hb, hs, h0⟩ := R.scOrder
  refine ⟨S, irr, tr, hb, fun i j h h' w r hi hj hw ho hr ho' hl hm hr0 => ?_⟩
  have hwi : x.WritesAt i r.loc := by
    obtain ⟨a, d, hi⟩ := hi
    exact .inl ⟨h, w, a, d, hi, hw, hl⟩
  have hmi := hi.meets hm
  obtain ⟨a, d, hi⟩ := hi
  obtain ⟨a', d', hj⟩ := hj
  have si : x.IsSc i := ⟨h, w, a, d, hi, ho⟩
  have sj : x.IsSc j := ⟨h', r, a', d', hj, ho'⟩
  have hne : i ≠ j := fun he => by
    subst he
    cases hi.symm.trans hj
    rw [hr] at hw
    cases hw
  have hrk : r.kind ≠ .write := by rw [hr]; exact nofun
  have nc : ∀ v, ¬ x.CrashBetween v j := fun v ⟨k, hk, _⟩ => hn k hk
  refine (tot i j si sj hne).resolve_left fun hij => ?_
  rcases hr0 with hr0 | ⟨u, hu, hu1, hu2⟩
  · exact nc i (h0 j h' r a' d' i hj ho' hrk hr0 si hwi hmi hij)
  · obtain ⟨m, ⟨m1, m2, m3, m4⟩, m5⟩ := last_exists (S := S)
      (P := fun v => x.IsSc v ∧ x.WritesAt v r.loc ∧ x.Meets v r.part ∧ S v j) irr tr
      (fun a b ha hb => tot a b ha.1 hb.1) x.size
      (fun v ⟨⟨_, _, _, _, hv, _⟩, _⟩ => (W.domain v).mp (by rw [hv]; rfl)) ⟨i, si, hwi, hmi, hij⟩
    rcases hs j h' r a' d' u m hj ho' hrk hu
      ⟨m1, m2, m3, m4, nc m, fun v h1 h2 h3 h4 h5 => absurd h4 (m5 v ⟨h1, h2, h3, h5⟩)⟩ with h1 | ⟨-, h1⟩
    · exact hu1 (h1 ▸ m1)
    · exact h1 (hu2 m m1 m2)

theorem At.sc {i : Nat} {h : Handle} {e : Event} (hi : At x i h e) (ho : e.order = .sc) : x.IsSc i := by
  obtain ⟨a, d, hi⟩ := hi
  exact ⟨h, e, a, d, hi, ho⟩

/-- **Store buffering**, all four accesses sequentially consistent: two contexts that each write their word and then
    read the other's do not both find the initial word. -/
theorem storeBuffering (W : x.WellFormed) (R : Runtime x) (hn : NoCrash x) {i₁ i₂ j₁ j₂ : Nat}
    {h₁ h₂ h₃ h₄ : Handle} {w₁ r₁ w₂ r₂ : Event} (a1 : At x i₁ h₁ w₁) (a2 : At x i₂ h₂ r₁) (a3 : At x j₁ h₃ w₂)
    (a4 : At x j₂ h₄ r₂) (p1 : x.po i₁ i₂) (p2 : x.po j₁ j₂) (k1 : w₁.kind.writes = true) (k2 : r₁.kind = .read)
    (k3 : w₂.kind.writes = true) (k4 : r₂.kind = .read) (o1 : w₁.order = .sc) (o2 : r₁.order = .sc)
    (o3 : w₂.order = .sc) (o4 : r₂.order = .sc) (l1 : w₂.loc = r₁.loc) (l2 : w₁.loc = r₂.loc)
    (m1 : w₂.part.meets r₁.part = true) (m2 : w₁.part.meets r₂.part = true) : ¬ (Initial x r₁ ∧ Initial x r₂) := by
  rintro ⟨z1, z2⟩
  obtain ⟨S, irr, tr, hb, old⟩ := scLine W R hn
  have s1 := hb _ _ (a1.sc o1) (a2.sc o2) (.po p1)
  have s2 := old _ _ _ _ _ _ a3 a2 k3 o3 k2 o2 l1 m1 z1
  have s3 := hb _ _ (a3.sc o3) (a4.sc o4) (.po p2)
  have s4 := old _ _ _ _ _ _ a1 a4 k1 o1 k4 o4 l2 m2 z2
  exact irr _ (tr _ _ _ (tr _ _ _ s1 s2) (tr _ _ _ s3 s4))

/-- **Independent reads of independent writes**, all sequentially consistent: two readers do not see two writes of
    normal memory in different orders. -/
theorem independentReads (W : x.WellFormed) (R : Runtime x) (hn : NoCrash x) {i j a₁ a₂ b₁ b₂ : Nat}
    {hX hY h₁ h₂ h₃ h₄ : Handle} {v w r₁ r₂ r₃ r₄ : Event} (e1 : At x i hX v) (e2 : At x j hY w) (e3 : At x a₁ h₁ r₁)
    (e4 : At x a₂ h₂ r₂) (e5 : At x b₁ h₃ r₃) (e6 : At x b₂ h₄ r₄) (p1 : x.po a₁ a₂) (p2 : x.po b₁ b₂)
    (kv : v.kind.writes = true) (kw : w.kind.writes = true) (k2 : r₂.kind = .read) (k4 : r₄.kind = .read)
    (ov : v.order = .sc) (ow : w.order = .sc) (o1 : r₁.order = .sc) (o2 : r₂.order = .sc) (o3 : r₃.order = .sc)
    (o4 : r₄.order = .sc) (l1 : v.loc = r₁.loc) (l2 : w.loc = r₂.loc) (l3 : w.loc = r₃.loc) (l4 : v.loc = r₄.loc)
    (q1 : v.part = r₁.part) (q2 : w.part.meets r₂.part = true) (q3 : w.part = r₃.part)
    (q4 : v.part.meets r₄.part = true) (d1 : ¬ DeviceAt x.event i hX) (d2 : ¬ DeviceAt x.event j hY)
    (f1 : r₁.rf = some i) (f3 : r₃.rf = some j) : ¬ (Initial x r₂ ∧ Initial x r₄) := by
  rintro ⟨z2, z4⟩
  obtain ⟨S, irr, tr, hb, old⟩ := scLine W R hn
  have g1 := released e1 e3 kv (by rw [ov]; rfl) (by rw [o1]; rfl) f1 l1 q1 d1 (source_before R e3 f1).1
  have g3 := released e2 e5 kw (by rw [ow]; rfl) (by rw [o3]; rfl) f3 l3 q3 d2 (source_before R e5 f3).1
  have s1 := hb _ _ (e1.sc ov) (e4.sc o2) (.trans g1 (.po p1))
  have s2 := old _ _ _ _ _ _ e2 e4 kw ow k2 o2 l2 q2 z2
  have s3 := hb _ _ (e2.sc ow) (e6.sc o4) (.trans g3 (.po p2))
  have s4 := old _ _ _ _ _ _ e1 e6 kv ov k4 o4 l4 q4 z4
  exact irr _ (tr _ _ _ (tr _ _ _ s1 s2) (tr _ _ _ s3 s4))

end Gabbro.Core.Axiomatic.Litmus
