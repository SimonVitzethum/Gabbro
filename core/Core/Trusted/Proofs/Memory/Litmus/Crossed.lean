module

public import Core.Trusted.Proofs.Memory.Litmus.Build
public import Core.Trusted.Proofs.Memory.Litmus.LastA

/-
  The order of the sequentially consistent accesses of machine B is not the order of its events. Two contexts store `1`
  and `2` to one word, one event after the other, and a third loads the word: B may order the second store before the
  first, and the load finds `1` (`crossed_memory`). A run of machine A that does the same in the order of the events
  finds `2` (`crossed_not_A`). So a run of A beside an execution with such accesses follows the order of these accesses,
  not that of the events.
-/

public section

namespace Gabbro.Core.Axiomatic.Litmus

open Gabbro.Core.Ref Gabbro.Core.AB

/-- Two stores and a load of the word `l`, each of its own context and sequentially consistent. -/
@[expose] def crossed (l : Loc) : List Ev :=
  [acc 1 .write l .sc 1 none, acc 2 .write l .sc 2 none, acc 3 .read l .sc 1 (some 0)]

/-- The place of each event in the order of the accesses: the second store comes first. -/
@[expose] def turn : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n + 2 => n + 2

variable {l : Loc} {dur : Option (Nat × Nat)} {img : Nat → Nat}

theorem crossed_at {i : Nat} {e : Ev} (h : (crossed l)[i]? = some e) :
    (i = 0 ∧ e = acc 1 .write l .sc 1 none) ∨ (i = 1 ∧ e = acc 2 .write l .sc 2 none) ∨
      (i = 2 ∧ e = acc 3 .read l .sc 1 (some 0)) := by
  match i, h with
  | 0, h => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  | 1, h => exact .inr (.inl ⟨rfl, (Option.some.inj h).symm⟩)
  | 2, h => exact .inr (.inr ⟨rfl, (Option.some.inj h).symm⟩)
  | n + 3, h => cases h

theorem crossed_small : Small (crossed l) := fun i e h => by
  rcases crossed_at h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact .inl ⟨_, _, _, _, _, _, rfl, fun _ => rfl⟩
  · exact .inl ⟨_, _, _, _, _, _, rfl, fun _ => rfl⟩
  · exact .inl ⟨_, _, _, _, _, _, rfl, nofun⟩

/-- The two stores are unordered. -/
theorem crossed_hb {i j : Nat} (h : Hb (run (crossed l) dur img) i j) : i < j ∧ ¬ (i = 0 ∧ j = 1) := by
  refine crossed_small.hb (P := fun i j => i < j ∧ ¬ (i = 0 ∧ j = 1))
    (fun i j k h1 h2 => ⟨Nat.lt_trans h1.1 h2.1, by have := h1.1; have := h2.1; omega⟩)
    (fun i j a b hl ha hb hc => ⟨hl, ?_⟩) (fun i j h => ?_) h
  · rintro ⟨rfl, rfl⟩
    cases ha
    cases hb
    cases hc
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, hl, -, hb, -⟩ := h
    refine ⟨hl, ?_⟩
    rintro ⟨rfl, rfl⟩
    cases hb

theorem turn_inj : ∀ {i j : Nat}, i ≠ j → turn i < turn j ∨ turn j < turn i := by
  intro i j h
  match i, j with
  | 0, 0 => exact (h rfl).elim
  | 1, 1 => exact (h rfl).elim
  | 0, 1 => exact .inr Nat.one_pos
  | 1, 0 => exact .inl Nat.one_pos
  | 0, n + 2 => exact .inl (Nat.succ_lt_succ (Nat.succ_pos n))
  | 1, n + 2 => exact .inl (Nat.succ_pos _)
  | n + 2, 0 => exact .inr (Nat.succ_lt_succ (Nat.succ_pos n))
  | n + 2, 1 => exact .inr (Nat.succ_pos _)
  | n + 2, m + 2 => exact Nat.lt_or_gt_of_ne h

theorem turn_forward {i j : Nat} (h : Hb (run (crossed l) dur img) i j) : turn i < turn j := by
  obtain ⟨h1, h2⟩ := crossed_hb h
  match i, j with
  | _, 0 => cases h1
  | 0, 1 => exact (h2 ⟨rfl, rfl⟩).elim
  | n + 1, 1 => exact absurd h1 (Nat.not_lt.mpr (Nat.succ_le_succ (Nat.zero_le n)))
  | 0, n + 2 => exact Nat.succ_lt_succ (Nat.succ_pos n)
  | 1, n + 2 => exact Nat.succ_pos _
  | m + 2, n + 2 => exact h1

/-- The load is the only event that reads. -/
theorem crossed_read {j d : Nat} {h : Handle} {e : Event} {a : Option Nat}
    (hj : (run (crossed l) dur img).event j = some (.access h e a d)) (hk : e.kind ≠ .write) :
    j = 2 ∧ e.loc = l ∧ e.rf = some 0 ∧ e.part = {} := by
  rcases crossed_at hj with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩
  · cases h; exact (hk rfl).elim
  · cases h; exact (hk rfl).elim
  · cases h; exact ⟨rfl, rfl, rfl, rfl⟩

/-- In the order of the accesses the first store is the last one before the load. -/
theorem crossed_last {P : Nat → Prop} (h0 : P 0) {v : Nat}
    (hv : (run (crossed l) dur img).LatestWriteIn P (fun i j => turn i < turn j) l 2 v) : 0 = v := by
  obtain ⟨-, h1, -, -, -, h2⟩ := hv
  obtain ⟨_, _, _, _, _, h3, h4⟩ := crossed_small.writesAt h1
  rcases crossed_at h3 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, h5⟩
  · rfl
  · refine (crossed_small.uncrashed (h2 0 h0 (.inl ⟨_, _, _, _, rfl, rfl, rfl⟩) (fun _ _ _ _ h => ?_) Nat.one_pos
      (Nat.succ_lt_succ Nat.one_pos))).elim
    cases h
    rfl
  · cases h5
    cases h4

theorem crossed_named : Named (crossed l) dur img := fun j c k m o v rf h hk => by
  rcases crossed_at h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩
  · cases h; exact (hk rfl).elim
  · cases h; exact (hk rfl).elim
  · cases h
    refine ⟨Nat.succ_pos _, ⟨_, _, _, _, _, rfl, rfl, fun _ => rfl⟩, fun u hu h1 _ => ?_⟩
    rcases hu with ⟨_, _, _, _, _, h3, h4⟩ | ⟨_, h3⟩
    · rcases crossed_at h3 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, h5⟩
      · exact Nat.lt_irrefl _ (crossed_hb h1).1
      · exact (crossed_hb h1).2 ⟨rfl, rfl⟩
      · cases h5
        cases h4
    · rcases crossed_at h3 with ⟨_, h5⟩ | ⟨_, h5⟩ | ⟨_, h5⟩ <;> cases h5

theorem crossed_runtime : Runtime (run (crossed l) dur img) := by
  have S : Small (crossed l) := crossed_small
  have hr : Named (crossed l) dur img := crossed_named
  have norm : ∀ {j h e a d}, (run (crossed l) dur img).event j = some (.access h e a d) → e.kind ≠ .rmw := by
    intro j h e a d hj hk
    obtain ⟨-, -, -, -⟩ := crossed_read hj (by rw [hk]; nofun)
    rcases crossed_at hj with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> · cases h; cases hk
  exact {
    disjoint := by
      refine ⟨fun a b s g o l k p h => ?_, fun a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 hne => ?_⟩
      · obtain ⟨-, rfl, h1⟩ := S.created h
        exact ⟨Nat.one_pos, h1⟩
      · exact (hne ((S.created h1).1.trans (S.created h2).1.symm)).elim
    freshGen := fun a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hne h1 h2 =>
      hne ((S.created (.inl ⟨_, _, _, _, h1⟩)).1.trans (S.created (.inl ⟨_, _, _, _, h2⟩)).1.symm)
    readsFrom := fun j h e a d i hj hw => .inl (S.readsFrom hr j h e a d i hj hw)
    coherent := S.coherent hr
    lockExclusive := fun _ _ _ _ _ _ _ h => (S.noR h rfl).elim
    fresh := S.fresh hr
    crashTotal := fun k _ hk => (S.noCrash k hk).elim
    waitsOrdered := fun _ _ _ _ _ h => (S.noR h rfl).elim
    lockFifo := fun _ _ _ _ _ _ _ h => (S.noR h rfl).elim
    scOrder := ⟨fun i j => turn i < turn j, fun _ => Nat.lt_irrefl _, fun _ _ _ => Nat.lt_trans,
      fun _ _ _ _ => turn_inj, fun _ _ _ _ => turn_forward,
      fun _ _ _ _ _ _ _ hj _ hk hw hv => by
        obtain ⟨rfl, h1, h2, h3⟩ := crossed_read hj hk
        rw [h1, h3] at hv
        cases hw.symm.trans h2
        exact .inl (crossed_last (P := (run (crossed l) dur img).IsSc) ⟨_, _, _, _, rfl, rfl⟩ hv),
      fun _ _ _ _ _ _ hj _ hk hn => by cases hn.symm.trans (crossed_read hj hk).2.2.1⟩
    rmwAtomic := fun _ _ _ _ _ _ _ _ _ _ hi _ k₁ => (norm hi k₁).elim
    joinEnded := fun _ _ _ h => (S.noR h rfl).elim
    waitBeforeAcquire := fun _ _ _ _ h => (S.noR h rfl).elim
    waitOnce := fun _ _ _ _ h => (S.noR h rfl).elim
    partsInLine := S.partsInLine
    leavesOne := fun k hk => (S.noCrash k hk).elim }

/-- **Machine B allows it: the load, the last of the three events, finds the first store.** -/
theorem crossed_memory : Memory (run (crossed l) dur img) := by
  have S : Small (crossed l) := crossed_small
  have hr : Named (crossed l) dur img := crossed_named
  refine ⟨list_wellFormed _ _, crossed_runtime, ⟨fun j h e a d hj hk hn => ?_, S.coherent hr, S.partsInLine⟩,
    fun outside => ⟨fun i j => turn i < turn j, fun _ => Nat.lt_irrefl _, fun _ _ _ => Nat.lt_trans,
      fun _ _ _ _ => turn_inj, fun _ _ _ _ => turn_forward, fun _ _ _ _ _ _ _ hj _ hk hw hv => ?_,
      fun _ _ _ _ _ _ hj _ hk hn => by cases hn.symm.trans (crossed_read hj hk).2.2.1⟩⟩
  · cases hn.symm.trans (crossed_read hj (by rw [hk]; nofun)).2.2.1
  · obtain ⟨rfl, h1, h2, h3⟩ := crossed_read hj hk
    rw [h1, h3] at hv
    cases hw.symm.trans h2
    exact .inl (crossed_last (.inl ⟨_, _, _, _, rfl, rfl⟩) hv)

/-- **No run of machine A does it in the order of the events**: where a context of the program stores `2` and the
    word is not written until another loads it, the load does not find `1`. -/
theorem crossed_not_A {code : Code} {decl : Decl} {hw : Hw} {u₀ u : CSys} {es : List (Option CEv)}
    (h : ReachesBy (CStep code decl hw) u₀ es u) (hinv : ForcedEnded u₀.ref)
    (hres : ∀ snap : Snap, .restore snap ∉ emitted CEv.emit es) {i j : Nat} (hij : i < j)
    {via via' : Cap} {e e' : Event} {au au' : Option Msg} {d d' : Nat} {a a' : Option Nat}
    (hi : (emitted CEv.emit es)[i]? = some (.access 2 via e au d))
    (hj : (emitted CEv.emit es)[j]? = some (.access 3 via' e' au' d'))
    (h1 : (crossed l)[1]? = some (.access (toHandle via) e a d))
    (h2 : (crossed l)[2]? = some (.access (toHandle via') { e' with rf := some 0 } a' d'))
    (quiet : ∀ (k : Nat) r, i < k → k < j → (emitted CEv.emit es)[k]? = some r → ¬ r.sets l)
    (hc : decl.outside 3 = false) : False := by
  have O := (reaches_origin h hinv hres).2
  injection h1 with h1
  injection h1 with _ h1
  injection h2 with h2
  injection h2 with _ h2
  subst h1
  have hk : e'.kind = .read := (congrArg Event.kind h2).symm
  have hl : e'.loc = l := (congrArg Event.loc h2).symm
  have hv : e'.value = 1 := (congrArg Event.value h2).symm
  have hp : e'.part = {} := (congrArg Event.part h2).symm
  have key : ∀ n, i + 1 + n ≤ j → (u₀.ref.after ((emitted CEv.emit es).take (i + 1 + n))).word l = 2 := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [Nat.add_zero, Gabbro.Core.Ref.Litmus.after_next hi]
      exact if_pos rfl
    | succ n ih =>
      intro hn
      obtain ⟨r, hr⟩ := List.getElem?_eq_some_iff.mpr
        ⟨Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hn) (List.getElem?_eq_some_iff.mp hj).1, rfl⟩
        |> fun h => (⟨_, h⟩ : ∃ r, (emitted CEv.emit es)[i + 1 + n]? = some r)
      rw [← Nat.add_assoc, Gabbro.Core.Ref.Litmus.after_next hr,
        Step.keeps_word (quiet _ r (by omega) (by omega) hr)]
      exact ih (by omega)
  obtain ⟨n, rfl⟩ : ∃ n, j = i + 1 + n := ⟨j - (i + 1), by omega⟩
  rcases O _ _ hj with ⟨_, _, _, _, _, p, _⟩ | p | ⟨p, _⟩
  · have := p hk
    rw [hv, hp, Bytes.keep_whole, hl, key n (Nat.le_refl _)] at this
    cases this
  · exact absurd (p.1.symm.trans hc) nofun
  · cases p

end Gabbro.Core.Axiomatic.Litmus
