module

public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Calm.Duel.Lore

/-
  The piece of straight code one of two contexts runs (`Lane`): it stores a word another context reads, then a word of
  its own, and then it reads the word the other one stores. A thread on its way through it (`Lane.At`) has sent the
  first store to memory once it is past the second one, if no two stores ever wait in its buffer at once.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

/-- The code of a context: what is known at its first instruction, which stands at `base`; the byte it sets for the
    other context and the one it finds the other's in; the places of the two stores, of the load, and of the call that
    ends the thread. -/
structure Lane where
  code : List S.SInstr
  lore : Lore
  base : Nat
  own : Nat
  aim : Nat
  hot : Nat
  dry : Nat
  look : Nat
  last : Nat

/-- What is known at instruction `a`. -/
def Lane.know (L : Lane) (a : Nat) : Option Lore := Lore.after (L.code.take a) L.lore

/-- The byte of the other's word that shows its store. -/
def Lane.far (L : Lane) : Nat := L.aim + 4

/-- The store sets the byte `b` to `2`. -/
def Lights (p : S.Pending) (b : Nat) : Prop := ∀ m, p.apply m b = 2

/-- A store of the lane sets its byte or lets it be, and never touches the word of the other context. -/
def Lane.Fair (L : Lane) (p : S.Pending) : Prop :=
  (Lights p L.own ∨ ¬ OnS.Covers p L.own) ∧ ∀ x, x < 8 → ¬ OnS.Covers p (L.aim + x)

theorem Lane.Fair.far {L : Lane} {p : S.Pending} (h : L.Fair p) : ¬ OnS.Covers p L.far := h.2 4 (by omega)

/-- The lane stands in the image, and it is what it says. -/
structure Lane.Fit (L : Lane) (img : S.SImage) : Prop where
  at_ : ∀ a i, L.code[a]? = some i → img.code (L.base + a) = some i
  known : ∀ a, a < L.last → ∃ i K K', L.code[a]? = some i ∧ L.know a = some K ∧ learn i K = some K'
  stores : ∀ a o r K, a < L.last → L.code[a]? = some (.store o r) → L.know a = some K → ∃ v w,
    regWord K.regs o.base = some v ∧ regWord K.regs r = some w ∧ L.Fair ⟨S.word (v + o.disp), S.bytesOf w⟩ ∧
      (a = L.hot → Lights ⟨S.word (v + o.disp), S.bytesOf w⟩ L.own)
  order : L.hot < L.dry ∧ L.dry < L.look ∧ L.look < L.last
  first : ∃ o r, L.code[L.hot]? = some (.store o r)
  second : ∃ o r, L.code[L.dry]? = some (.store o r)
  loads : ∀ a d o, L.code[a]? = some (.load d o) → a = L.look
  ends : L.code[L.last]? = some .syscall ∧ ∃ K, L.know L.last = some K ∧ regWord K.regs .rax = some 4
  real : L.aim ≠ 0

/-- The thread `t` stands at instruction `a` of the lane, over the memory `m`, or it has ended there. -/
structure Lane.Near (L : Lane) (t : S.Thread) (m : S.Bytes) (a : Nat) : Prop where
  le : a ≤ L.last
  runs : t.done = false → t.blocked = false ∧ t.rip = L.base + a ∧ ∃ K, L.know a = some K ∧ K.Of t
  own : ∀ p ∈ t.buf, L.Fair p
  sent : L.hot < a → m L.own = 2 ∨ ∃ p ∈ t.buf, Lights p L.own

/-- And the first store is in memory once the thread is past the second one. -/
structure Lane.At (L : Lane) (t : S.Thread) (m : S.Bytes) (a : Nat) : Prop extends L.Near t m a where
  past : L.dry < a → m L.own = 2

section lane

variable {L : Lane} {img : S.SImage} {t u : S.Thread} {m m' : S.Bytes} {a : Nat} {i : S.SInstr} {hw : S.SHw} {st : Nat}
  {p : S.Pending} {rest : List S.Pending}

/-- The instruction the thread stands at. -/
theorem Lane.Near.code (F : L.Fit img) (A : L.Near t m a) (hr : t.done = false) (hc : img.code t.rip = some i) :
    L.code[a]? = some i ∧ (a = L.last ∧ i = .syscall ∧ t.reg .rax = 4 ∨
      a < L.last ∧ ∃ K K', L.know a = some K ∧ K.Of t ∧ learn i K = some K') := by
  obtain ⟨-, h1, K, h2, h3⟩ := A.runs hr
  rw [h1] at hc
  rcases Nat.eq_or_lt_of_le A.le with rfl | h
  · obtain ⟨h4, K', h5, h6⟩ := F.ends
    have h7 := F.at_ _ _ h4
    rw [hc] at h7
    cases h7
    rw [h2] at h5
    cases h5
    exact ⟨h4, .inl ⟨rfl, rfl, h3.regs _ _ h6⟩⟩
  · obtain ⟨j, K', K'', h4, h5, h6⟩ := F.known a h
    have h7 := F.at_ _ _ h4
    rw [hc] at h7
    cases h7
    rw [h2] at h5
    cases h5
    exact ⟨h4, .inr ⟨h, K, K'', h2, h3, h6⟩⟩

theorem Lane.know_next {K K' : Lore} (h : L.code[a]? = some i) (h1 : L.know a = some K) (h2 : learn i K = some K') :
    L.know (a + 1) = some K' := by
  unfold Lane.know at h1 ⊢
  rw [Lore.after_take h, h1]
  exact h2

/-- The thread executes an instruction of the lane. -/
theorem Lane.Near.exec (F : L.Fit img) (A : L.Near t m a) (hr : t.done = false) (hc : img.code t.rip = some i)
    (hx : S.Exec hw st m t i u m') : L.Near u m (a + 1) ∧ Goes₁ t u i m m' := by
  obtain ⟨h1, ⟨-, rfl, -⟩ | ⟨h2, K, K', h3, h4, h5⟩⟩ := A.code F hr hc
  · cases hx
  obtain ⟨h6, G⟩ := h4.exec h5 hx
  obtain ⟨h7, h8, -⟩ := A.runs hr
  have at_store : ∀ o r, L.code[a]? = some (.store o r) → i = .store o r := fun o r h =>
    Option.some.inj (h1.symm.trans h)
  have sent : L.hot < a + 1 → m L.own = 2 ∨ ∃ p ∈ u.buf, Lights p L.own := fun h => by
    rw [G.buf]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
    · exact (A.sent h).imp_right fun ⟨p, h9, h10⟩ => ⟨p, List.mem_append_left _ h9, h10⟩
    · obtain ⟨o, r, h9⟩ := F.first
      rw [h] at h9
      obtain ⟨v, w, h10, h11, -, h12⟩ := F.stores a o r K h2 h9 h3
      refine .inr ⟨⟨S.word (v + o.disp), S.bytesOf w⟩, List.mem_append_right _ ?_, h12 h.symm⟩
      rw [at_store o r h9, ← h4.regs _ _ h10, ← h4.regs _ _ h11]
      exact List.mem_singleton.mpr rfl
  refine ⟨⟨h2, fun _ => ⟨G.blocked.trans h7, by rw [G.rip, h8]; rfl, K', Lane.know_next h1 h3 h5, h6⟩, fun p hp => ?_,
    sent⟩, G⟩
  · rw [G.buf] at hp
    rcases List.mem_append.mp hp with hp | hp
    · exact A.own p hp
    · cases i with
      | store o r =>
        obtain ⟨v, w, h10, h11, h12, -⟩ := F.stores a o r K h2 h1 h3
        rw [← h4.regs _ _ h10, ← h4.regs _ _ h11] at h12
        rw [List.mem_singleton.mp hp]
        exact h12
      | _ => cases hp

/-- No store waits when it stores. -/
theorem Lane.At.exec (F : L.Fit img) (A : L.At t m a) (hr : t.done = false) (hc : img.code t.rip = some i)
    (hx : S.Exec hw st m t i u m') (hd : ∀ o r, i = .store o r → t.buf = []) :
    L.At u m (a + 1) ∧ m' = m ∧ u.entry = t.entry := by
  obtain ⟨N, G⟩ := A.toNear.exec F hr hc hx
  refine ⟨⟨N, fun h => ?_⟩, G.mem, G.entry⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
  · exact A.past h
  · obtain ⟨o, r, h9⟩ := F.second
    rw [h, (A.code F hr hc).1] at h9
    have h10 := A.sent (by rw [← h]; exact F.order.1)
    rw [hd o r (Option.some.inj h9)] at h10
    exact h10.resolve_right fun ⟨_, h11, _⟩ => nomatch h11

/-- A store of the other context reaches memory. -/
theorem Lane.At.other (A : L.At t m a) (h : ¬ OnS.Covers p L.own) : L.At t (p.apply m) a := by
  have e : p.apply m L.own = m L.own := if_neg h
  exact ⟨⟨A.le, A.runs, A.own, fun h1 => by rw [e]; exact A.sent h1⟩, fun h1 => by rw [e]; exact A.past h1⟩

theorem Lane.Fair.keeps (h : L.Fair p) (h1 : m L.own = 2) : p.apply m L.own = 2 :=
  h.1.elim (fun h2 => h2 m) fun h2 => (if_neg h2).trans h1

/-- The oldest store of the thread reaches memory. -/
theorem Lane.Near.drain (A : L.Near t m a) (h : t.buf = p :: rest) : L.Near { t with buf := rest } (p.apply m) a := by
  have h0 := A.own p (by rw [h]; exact .head _)
  refine ⟨A.le, fun hr => ?_, fun q hq => A.own q (by rw [h]; exact .tail _ hq), fun h1 => ?_⟩
  · obtain ⟨h1, h2, K, h3, h4⟩ := A.runs hr
    exact ⟨h1, h2, K, h3, h4.regs, h4.flags⟩
  · rcases A.sent h1 with h2 | ⟨q, h2, h3⟩
    · exact .inl (h0.keeps h2)
    · rw [h] at h2
      rcases List.mem_cons.mp h2 with rfl | h2
      · exact .inl (h3 m)
      · exact .inr ⟨q, h2, h3⟩

theorem Lane.At.drain (A : L.At t m a) (h : t.buf = p :: rest) : L.At { t with buf := rest } (p.apply m) a :=
  ⟨A.toNear.drain h, fun h1 => (A.own p (by rw [h]; exact .head _)).keeps (A.past h1)⟩

/-- The thread ends. -/
theorem Lane.At.over (A : L.At t m a) (h : u.buf = t.buf) (hd : u.done = true) : L.At u m a :=
  ⟨⟨A.le, fun h1 => (by rw [hd] at h1; cases h1), (by rw [h]; exact A.own), by rw [h]; exact A.sent⟩, A.past⟩

/-- A byte of a word that is zero. -/
theorem byte_zero {x : Nat} (h : S.read64 m x = 0) : m (x + 4) % 256 = 0 := by
  have h1 := List.sum_eq_zero_iff.mp h (m (x + 4) % 256 * 256 ^ 4)
    (List.mem_map.mpr ⟨4, List.mem_of_getElem? (i := 4) rfl, rfl⟩)
  exact (Nat.mul_eq_zero.mp h1).resolve_right (Nat.ne_of_gt (Nat.pow_pos (Nat.succ_pos 255)))

/-- A thread that finds nothing in the word of the other context stands at its load, and the other's store has not
    reached memory. -/
theorem Lane.At.finds (F : L.Fit img) (A : L.At t m a) (hr : t.done = false) (hc : img.code t.rip = some i)
    (h : ∃ v, seenBy t m i = (L.aim, [], v, []) ∧ v = 0) : a = L.look ∧ m L.far ≠ 2 := by
  obtain ⟨h1, h2⟩ := A.code F hr hc
  obtain ⟨v, h, rfl⟩ := h
  cases i with
  | load d o =>
    refine ⟨F.loads a d o h1, fun h3 => ?_⟩
    have h4 : t.addr o = L.aim := congrArg Prod.fst h
    have h5 : S.read64 (t.view m) (t.addr o) = 0 := congrArg (fun r : Nat × List Nat × Nat × List Nat => r.2.2.1) h
    rw [h4] at h5
    have h6 := byte_zero h5
    rw [show t.view m (L.aim + 4) = m L.far from OnS.behind_out fun p hp => (A.own p hp).far, h3] at h6
    cases h6
  | locked l o r =>
    rcases h2 with ⟨-, h2, -⟩ | ⟨-, _, _, _, _, h2⟩
    · cases h2
    · cases h2
  | _ => exact (F.real (congrArg Prod.fst h).symm).elim

end lane

end Gabbro.Core.Lang.M0a
