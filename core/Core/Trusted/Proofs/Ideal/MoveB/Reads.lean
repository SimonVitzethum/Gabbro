module

public import Core.Trusted.Proofs.Ideal.MoveB.Shape

/-
  The runtime of the language holds of an execution after the exchange of two neighbours (`Runtime`): what reads return,
  who holds a lock, the order of the sequentially consistent accesses.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x y : Execution} {f : Nat → Nat} {m o : Nat} {c : Ctx}

/-- An access before the exchange, with the access after it. -/
theorem Swapped.access (S : Swapped x y f m o c) {k : Nat} {h : Handle} {e : Event} {a : Option Nat} {d : Nat}
    (h1 : y.event k = some (.access h e a d)) : ∃ rf a', x.event (f k) = some (.access h { e with rf := rf } a' d) ∧
      e.rf = rf.map (cite f (f k)) ∧ a = a'.map (cite f (f k)) := by
  have h2 := S.ev (f k)
  rw [S.inv, h1] at h2
  cases h3 : x.event (f k) with
  | none => rw [h3] at h2; cases h2
  | some e' =>
      rw [h3] at h2
      cases e' with
      | access h' e' a' d' => cases h2; exact ⟨e'.rf, a', rfl, rfl, rfl⟩
      | _ => cases h2

namespace Exchanged

/-- The update an access reads from, before the exchange: before the access, by its place in `y` too. -/
theorem source (K : Exchanged x y f m o c) (hr : ReadsFromReal x) {j w : Nat} {h : Handle} {e : Event} {a : Option Nat}
    {d : Nat} (h1 : y.event j = some (.access h e a d)) (h2 : e.rf = some w) :
    ∃ a', x.event (f j) = some (.access h { e with rf := some (f w) } a' d) ∧ f w < f j ∧ w < j := by
  obtain ⟨rf, a', h3, h4, h5⟩ := K.access h1
  rw [h2] at h4
  obtain ⟨u, rfl, h7⟩ := map_named h4.symm
  have h8 : u < f j := by
    rcases hr _ _ _ _ _ _ h3 rfl with ⟨_, _, _, _, _, _, _, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, _, h, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ | ⟨_, h, _⟩ <;> exact h
  rw [Swapped.cite_lt f h8] at h7
  have h9 : f w = u := by rw [← h7, K.inv]
  refine ⟨a', by rw [h9]; exact h3, by rw [h9]; exact h8, ?_⟩
  rcases K.cites _ _ u h3 (Or.inl rfl) with ⟨-, h10⟩ | h10
  · rw [K.inv, h7] at h10; exact h10
  · omega

theorem readsFrom (K : Exchanged x y f m o c) (hr : ReadsFromReal x) : ReadsFromReal y := by
  have L := K.level
  intro j h e a d i h1 h2
  obtain ⟨a', h3, -, hij⟩ := K.source hr h1 h2
  have no : ¬ Hb x (f j) (f i) → ¬ Hb y j i := fun h h' => h (K.hb_bwd (by rw [K.inv, K.inv]; exact h'))
  have up : ∀ {k e}, x.event (f k) = some e → e.refers = false → y.event k = some e := fun h h' => by
    have := K.same h' h; rw [K.inv] at this; exact this
  rcases hr _ _ _ _ _ _ h3 rfl with ⟨h', e', b, d', h4, h5, h6, h7, h8, h9⟩ | ⟨h4, h7, h8, h9⟩ | ⟨v, h4, h7, h8, h9⟩ |
      ⟨l', w, h', e', h4, h5, k1, k2, k3, k4, h7, h8, k5, k6, k7, k8, h9⟩ | ⟨h', e', v, w, h4, h5, h6, k1, h7, h8, h9⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, ct, h4, h5, h6, h7, h8, h9⟩ | ⟨h4, h7, h8, h9⟩
  · have h10 := K.some_ h4
    rw [K.inv] at h10
    exact Or.inl ⟨h', _, _, d', h10, h5, h6, hij, no h8, h9⟩
  · have h10 := L.zeroes h4
    rw [K.inv] at h10
    exact Or.inr (Or.inl ⟨h10, hij, no h8, h9⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨v, up h4 rfl, hij, no h8, h9⟩))
  · have hw := L.ne k1 rfl
    have hi := L.ne h4 rfl
    have fi : f (f i) = i := K.inv i
    have lift : ∀ {k}, f w < k → k < i → f k ≠ m → w < f k ∧ f k < f i := fun {k} a1 a2 a3 =>
      K.between hw hi a3 a1 (by rw [fi]; exact a2)
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨l', f w, h', e', up h4 rfl, h5, K.same rfl k1, k2, k3, ?_, hij, no h8,
      fun w' h2' e2 a1 a2 a3 a4 => ?_, fun k a1 a2 a3 => ?_, fun k a1 a2 a3 => ?_, fun k a1 a2 h2' e2 v => ?_, h9⟩)))
    · have := (L.lt_iff hw hi).mpr k4; rw [fi] at this; exact this
    · obtain ⟨b1, b2⟩ := K.back a3 rfl rfl
      obtain ⟨b3, b4⟩ := lift a1 a2 b2
      refine (k5 _ _ _ b3 b4 b1 a4).imp id fun ⟨k, c1, c2, c3⟩ => ?_
      have hk : k ≠ m := by
        rcases c3 with c3 | c3 | ⟨_, c3⟩ | ⟨_, c3, -⟩ <;> exact L.ne c3 rfl
      have c4 := (L.lt_iff b2 hk).mpr c1
      have c5 := (L.lt_iff hk hi).mpr c2
      rw [K.inv] at c4 c5
      refine ⟨f k, c4, c5, c3.imp (K.same rfl) (Or.imp (K.same rfl) (Or.imp (fun ⟨d, c⟩ => ⟨d, K.same rfl c⟩)
        fun ⟨v, c, c'⟩ => ⟨v, K.same rfl c, ?_⟩))⟩
      have c6 := (L.queued l' h2' e2 b2 hk).2
      rw [K.inv] at c6
      exact c6.trans c'
    · obtain ⟨b1, b2⟩ := K.back a3 rfl rfl
      obtain ⟨b3, b4⟩ := lift a1 a2 b2
      exact k6 _ b3 b4 b1
    · obtain ⟨b1, b2⟩ := K.back a3 rfl rfl
      obtain ⟨b3, b4⟩ := lift a1 a2 b2
      exact k7 _ b3 b4 b1
    · by_cases a3 : y.event k = some (.drainDevTo h2' e2 v)
      · obtain ⟨b1, b2⟩ := K.back a3 rfl rfl
        obtain ⟨b3, b4⟩ := lift a1 a2 b2
        refine Or.inr ((k8 _ b3 b4 h2' e2 v).resolve_left (fun h => h b1) |>.imp id fun c => ?_)
        have c6 := (L.queued l' h' e' hw b2).2
        rw [K.inv] at c6
        exact c6.trans c
      · exact Or.inl a3
  · have hw := L.ne h6.1 rfl
    have hi := L.ne h4 rfl
    have h10 := K.pending hi h6
    have h11 := (L.lt_iff hw hi).mpr k1
    rw [K.inv] at h10 h11
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h', e', v, f w, up h4 rfl, h5, h10, h11, hij, no h8, h9⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨_, _, _, _, _, _, _, _, _, _, _, ct, up h4 rfl, h5, h6, hij, no h8, h9⟩)))))
  · have h10 := (L.resetsAt h4).1
    rw [K.inv] at h10
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h10, hij, no h8, h9⟩)))))

/-- What the accesses `P` have an order `S` for: an order that extends happens-before, in which a sequentially
    consistent read reads the last of them before it, or a write of none of them that does not happen before that one.
    -/
def Lined (x : Execution) (P : Nat → Prop) : Prop :=
  ∃ S : Nat → Nat → Prop, (∀ i, ¬ S i i) ∧ (∀ i j k, S i j → S j k → S i k) ∧
    (∀ i j, P i → P j → i ≠ j → S i j ∨ S j i) ∧ (∀ i j, P i → P j → Hb x i j → S i j) ∧
    (∀ j h e a d w v, x.event j = some (.access h e a d) → e.order = .sc → e.kind ≠ .write → e.rf = some w →
      x.LatestWriteIn P S e.loc j v → w = v ∨ (¬ P w ∧ ¬ Hb x w v)) ∧
    ∀ j h e a d v, x.event j = some (.access h e a d) → e.order = .sc → e.kind ≠ .write → e.rf = none →
      P v → x.WritesAt v e.loc → S v j → x.CrashBetween v j

theorem lined (K : Exchanged x y f m o c) (hr : ReadsFromReal x) {P Q : Nat → Prop} 
    (hp : ∀ k, Q k ↔ P (f k)) (h : Lined x P) : Lined y Q := by
  have L := K.level
  obtain ⟨S, h1, h2, h3, h4, h5, h6⟩ := h
  have sc : ∀ {j h e a d}, y.event j = some (.access h e a d) → e.order = .sc → f j ≠ m := fun {_ _ e _ _} h7 h8 h9 =>
      by
    obtain ⟨rf, a', h10, -⟩ := K.access h7
    have h11 := K.still_at h10 h9
    have h12 : (!e.order.atomic && a'.isNone) = true := h11
    rw [h8] at h12
    cases h12
  have crash : ∀ {a b}, f b ≠ m → x.CrashBetween (f a) (f b) → y.CrashBetween a b := fun h7 h8 => by
    have := L.crashBetween h7 h8; rw [K.inv, K.inv] at this; exact this
  have uncrash : ∀ {a b}, y.CrashBetween a b → x.CrashBetween (f a) (f b) := fun h7 =>
    K.crashBetween_back (by rw [K.inv, K.inv]; exact h7)
  have hb : ∀ {a b}, Hb y a b → Hb x (f a) (f b) := fun h7 => K.hb_bwd (by rw [K.inv, K.inv]; exact h7)
  have hf : ∀ {a b}, f b ≠ m → Hb x (f a) (f b) → Hb y a b := fun h7 h8 => by
    have := (L.hb _ _ h7).mpr h8; rw [K.inv, K.inv] at this; exact this
  refine ⟨fun a b => S (f a) (f b), fun i => h1 _, fun i j k => h2 _ _ _, fun i j h7 h8 h9 =>
    h3 _ _ ((hp i).mp h7) ((hp j).mp h8) fun h10 => h9 (K.inj h10), fun i j h7 h8 h9 =>
    h4 _ _ ((hp i).mp h7) ((hp j).mp h8) (hb h9), fun j h e a d w v h7 h8 h9 h10 h11 => ?_,
    fun j h e a d v h7 h8 h9 h10 h11 h12 h13 => ?_⟩
  · obtain ⟨a', k1, -, -⟩ := K.source hr h7 h10
    obtain ⟨k2, k3, k4, k5, k6⟩ := h11
    have hv := (hp v).mp k2
    have hj := sc h7 h8
    refine (h5 _ _ _ _ _ _ (f v) k1 h8 h9 rfl ⟨hv, L.symm.writesAt k3, k4, fun h => k5 (crash hj h),
      fun v' g1 g2 g3 g4 => ?_⟩).imp K.inj fun ⟨g1, g2⟩ => ⟨fun g3 => g1 ((hp w).mp g3), fun g3 => g2 (hb g3)⟩
    have g5 := uncrash (k6 (f v') ((hp _).mpr (by rw [K.inv]; exact g1)) (L.writesAt g2)
      (by show S _ (f (f v')); rw [K.inv]; exact g3) (by show S (f (f v')) _; rw [K.inv]; exact g4))
    rw [K.inv] at g5
    exact g5
  · obtain ⟨rf, a', k1, k2, -⟩ := K.access h7
    rw [h10] at k2
    have k3 : rf = none := Option.map_eq_none_iff.mp k2.symm
    subst k3
    exact crash (sc h7 h8) (h6 _ _ _ _ _ (f v) k1 h8 h9 rfl ((hp v).mp h11) (L.symm.writesAt h12) h13)

end Exchanged

end Gabbro.Core.Axiomatic
