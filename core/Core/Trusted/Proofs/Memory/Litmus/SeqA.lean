module

public import Core.Trusted.Properties2
public import Core.Trusted.Proofs.Memory.Bytes
import Init.Omega

/-
  Litmus shapes on machine A. A is sequentially consistent: a faithful read returns the current word, so every weak
  outcome machine B allows (`AllowB`, `ReadersB`) is forbidden here, at every order of the accesses. Each theorem speaks
  of every faithful run in which the words of the shape are changed by its writes alone; contexts, places, values and
  what else happens in the run are free.
-/

public section

namespace Gabbro.Core.Ref.Litmus

/-- Step `i` is the access `e` through the handle `v`. -/
@[expose] def At (run : Run) (i : Nat) (v : Cap) (e : Event) : Prop := ∃ c a d, run[i]? = some (.access c v e a d)

/-- No step but `i` changes the word `l`. -/
@[expose] def Only (init : State) (run : Run) (l : Loc) (i : Nat) : Prop :=
  ∀ (k : Nat) st, run[k]? = some st → k ≠ i →
    (Step.apply (init.after (run.take k)) st).word l = (init.after (run.take k)).word l

/-- The step `i` writes the whole word `l` with `v`, and nothing else in the run changes `l`. -/
@[expose] def Write (init : State) (run : Run) (i : Nat) (l v : Nat) : Prop :=
  Only init run l i ∧ ∃ h e, At run i h e ∧ e.kind.writes = true ∧ e.loc = l ∧ e.value = v

/-- The step `j` reads the whole word `l` and finds `v`. -/
@[expose] def Read (run : Run) (j : Nat) (l v : Nat) : Prop :=
  ∃ h e, At run j h e ∧ e.kind = .read ∧ e.part = {} ∧ e.loc = l ∧ e.value = v

variable {init : State} {run : Run}

/-- The state after one more step. -/
theorem after_next {k : Nat} {st : Step} (hk : run[k]? = some st) :
    init.after (run.take (k + 1)) = Step.apply (init.after (run.take k)) st := by
  rw [List.take_succ, hk]
  simp only [State.after, Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- A word no step of a stretch changes is at its end what it was at its start. -/
theorem word_kept {l i : Nat} (n : Nat) (h : ∀ (k : Nat) st, i ≤ k → k < i + n → run[k]? = some st →
      (Step.apply (init.after (run.take k)) st).word l = (init.after (run.take k)).word l) :
    (init.after (run.take (i + n))).word l = (init.after (run.take i)).word l := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine Eq.trans ?_ (ih fun k st h1 h2 => h k st h1 (by omega))
    cases hk : run[i + n]? with
    | none =>
      rw [← Nat.add_assoc, List.take_succ, hk]
      simp only [Option.toList_none, List.append_nil]
    | some st =>
      rw [← Nat.add_assoc, after_next hk]
      exact h _ st (by omega) (by omega) hk

/-- **A faithful read of a whole word returns the current one**, whatever its order and the write it names. -/
theorem read_current (F : Faithful init run) {j l v : Nat} (h : Read run j l v) :
    v = (init.after (run.take j)).word l := by
  obtain ⟨_, e, ⟨c, a, d, hj⟩, hk, hp, rfl, rfl⟩ := h
  obtain ⟨-, h1, h2, -⟩ := F j _ hj
  cases hr : e.rf with
  | none => rw [h2 hr hk, hp, Bytes.keep_whole]
  | some i =>
    obtain ⟨w, -, -, -, -, h3, h4, -⟩ := h1 i hr
    rw [h4 hk, h3 (by rw [hk]; nofun), hp, Bytes.keep_whole]

/-- **Reads and the only write of a word**: a read before it finds the word of the start, a read after it what it wrote.
    Every shape below rests on this alone. -/
theorem read_once (F : Faithful init run) {i j l v u : Nat} (hw : Write init run i l v) (hr : Read run j l u) :
    (j < i ∧ u = init.word l) ∨ (i < j ∧ u = v) := by
  have hu := read_current F hr
  obtain ⟨ho, h, e, ⟨c, a, d, hi⟩, hk, rfl, rfl⟩ := hw
  rcases Nat.lt_trichotomy j i with hj | rfl | hj
  · refine .inl ⟨hj, hu.trans ?_⟩
    have := word_kept (init := init) (run := run) (l := e.loc) (i := 0) j fun k st _ h2 h3 => ho k st h3 (by omega)
    rw [Nat.zero_add] at this
    exact this
  · obtain ⟨_, _, ⟨_, _, _, hj⟩, hk', -⟩ := hr
    cases hi.symm.trans hj
    rw [hk'] at hk
    cases hk
  · refine .inr ⟨hj, hu.trans ?_⟩
    obtain ⟨n, rfl⟩ : ∃ n, j = i + 1 + n := ⟨j - (i + 1), by omega⟩
    rw [word_kept n fun k st h1 _ h3 => ho k st h3 (by omega), after_next hi]
    simp only [Step.apply, hk, if_true, upd]

/-- **Store buffering is forbidden on A**, at every order: one of the two reads finds what the other context wrote. -/
theorem storeBuffering (F : Faithful init run) {i₁ i₂ j₁ j₂ X Y v w r₁ r₂ : Nat} (a1 : Write init run i₁ X v)
    (a2 : Read run i₂ Y r₁) (a3 : Write init run j₁ Y w) (a4 : Read run j₂ X r₂) (p1 : i₁ < i₂) (p2 : j₁ < j₂) :
    r₁ = w ∨ r₂ = v := by
  rcases read_once F a3 a2 with h1 | h1
  · rcases read_once F a1 a4 with h2 | h2
    · omega
    · exact .inr h2.2
  · exact .inl h1.2

/-- **Message passing with the old value is forbidden on A**, at every order and also where the flag is a word of a
    device: who sees the flag changed finds the new value. That the accesses are not ordered is a race all the same
    (`RaceA`). -/
theorem messagePassing (F : Faithful init run) {i₁ i₂ j₁ j₂ X f v w g r : Nat} (a1 : Write init run i₁ X v)
    (a2 : Write init run i₂ f w) (a3 : Read run j₁ f g) (a4 : Read run j₂ X r) (p1 : i₁ < i₂) (p2 : j₁ < j₂)
    (hg : g ≠ init.word f) : r = v := by
  rcases read_once F a2 a3 with h1 | h1
  · exact (hg h1.2).elim
  · rcases read_once F a1 a4 with h2 | h2
    · omega
    · exact h2.2

/-- **Load buffering is forbidden on A**: one of the two reads finds the word of the start. -/
theorem loadBuffering (F : Faithful init run) {i₁ i₂ j₁ j₂ X Y v w r₁ r₂ : Nat} (a1 : Read run i₁ X r₁)
    (a2 : Write init run i₂ Y w) (a3 : Read run j₁ Y r₂) (a4 : Write init run j₂ X v) (p1 : i₁ < i₂) (p2 : j₁ < j₂) :
    r₁ = init.word X ∨ r₂ = init.word Y := by
  rcases read_once F a4 a1 with h1 | h1
  · exact .inl h1.2
  · rcases read_once F a2 a3 with h2 | h2
    · exact .inr h2.2
    · omega

/-- **Independent reads of independent writes**: on A two readers never see two writes in different orders. -/
theorem independentReads (F : Faithful init run) {i j a₁ a₂ b₁ b₂ X Y v w r₁ r₂ r₃ r₄ : Nat} (e1 : Write init run i X v)
    (e2 : Write init run j Y w) (e3 : Read run a₁ X r₁) (e4 : Read run a₂ Y r₂) (e5 : Read run b₁ Y r₃)
    (e6 : Read run b₂ X r₄) (p1 : a₁ < a₂) (p2 : b₁ < b₂) (h1 : r₁ ≠ init.word X) (h3 : r₃ ≠ init.word Y) :
    r₂ = w ∨ r₄ = v := by
  rcases read_once F e1 e3 with q1 | q1
  · exact (h1 q1.2).elim
  · rcases read_once F e2 e5 with q3 | q3
    · exact (h3 q3.2).elim
    · rcases read_once F e2 e4 with q2 | q2
      · rcases read_once F e1 e6 with q4 | q4
        · omega
        · exact .inr q4.2
      · exact .inl q2.2

/-- **Two reads of one word** (CoRR) never go backwards on A, relaxed ones neither. -/
theorem coRR (F : Faithful init run) {i j₁ j₂ X v r₁ r₂ : Nat} (a1 : Write init run i X v) (a2 : Read run j₁ X r₁)
    (a3 : Read run j₂ X r₂) (p : j₁ < j₂) (h : r₁ ≠ init.word X) : r₂ = v := by
  rcases read_once F a1 a2 with h1 | h1
  · exact (h h1.2).elim
  · rcases read_once F a1 a3 with h2 | h2
    · omega
    · exact h2.2

/-- **What machine A forbids and machine B allows** (`AllowB`, `ReadersB`): relaxed store buffering, message
  passing with
    the old value, independent reads in different orders and two reads backwards. The two machines differ in exactly
    this; a leg whose meaning rests on a weak outcome has to speak of B. -/
theorem weak_outcomes_forbidden (F : Faithful init run) :
    (∀ {i₁ i₂ j₁ j₂ X Y v w r₁ r₂ : Nat}, Write init run i₁ X v → Read run i₂ Y r₁ → Write init run j₁ Y w →
      Read run j₂ X r₂ → i₁ < i₂ → j₁ < j₂ → ¬ (r₁ ≠ w ∧ r₂ ≠ v)) ∧
    (∀ {i₁ i₂ j₁ j₂ X f v w g r : Nat}, Write init run i₁ X v → Write init run i₂ f w → Read run j₁ f g →
      Read run j₂ X r → i₁ < i₂ → j₁ < j₂ → ¬ (g ≠ init.word f ∧ r ≠ v)) ∧
    (∀ {i j a₁ a₂ b₁ b₂ X Y v w r₁ r₂ r₃ r₄ : Nat}, Write init run i X v → Write init run j Y w → Read run a₁ X r₁ →
      Read run a₂ Y r₂ → Read run b₁ Y r₃ → Read run b₂ X r₄ → a₁ < a₂ → b₁ < b₂ →
        ¬ (r₁ ≠ init.word X ∧ r₃ ≠ init.word Y ∧ r₂ ≠ w ∧ r₄ ≠ v)) ∧
    (∀ {i j₁ j₂ X v r₁ r₂ : Nat}, Write init run i X v → Read run j₁ X r₁ → Read run j₂ X r₂ → j₁ < j₂ →
      ¬ (r₁ ≠ init.word X ∧ r₂ ≠ v)) :=
  ⟨fun a b c d p q h => (storeBuffering F a b c d p q).elim h.1 h.2,
    fun a b c d p q h => h.2 (messagePassing F a b c d p q h.1),
    fun a b c d e f p q h => (independentReads F a b c d e f p q h.1 h.2.1).elim h.2.2.1 h.2.2.2,
    fun a b c p h => h.2 (coRR F a b c p h.1)⟩

/-- **Coherence of one word on A**: a read finds what the last step that changed the word left. With a write of the own
    context there this is CoWR, with the second of two writes CoWW; and as the state is the one before the read, no
      later
    write is found (CoRW). -/
theorem coherence (F : Faithful init run) {i n l u : Nat} (hr : Read run (i + n) l u)
    (h : ∀ (k : Nat) st, i ≤ k → k < i + n → run[k]? = some st →
      (Step.apply (init.after (run.take k)) st).word l = (init.after (run.take k)).word l) :
    u = (init.after (run.take i)).word l :=
  (read_current F hr).trans (word_kept n h)

/-- **Two read-modify-writes on A**: the second one works on the word the first one left, so no increment is lost. -/
theorem twoRmw {i n : Nat} {h : Cap} {e : Event} (hi : At run i h e) (hk : e.kind = .rmw)
    (ho : ∀ (k : Nat) st, i + 1 ≤ k → k < i + 1 + n → run[k]? = some st →
      (Step.apply (init.after (run.take k)) st).word e.loc = (init.after (run.take k)).word e.loc) :
    (init.after (run.take (i + 1 + n))).word e.loc = e.value := by
  obtain ⟨c, a, d, hi⟩ := hi
  rw [word_kept n ho, after_next hi]
  simp only [Step.apply, hk, AccessKind.writes, if_true, upd]

/-- **One byte each on A**: a write of some bytes of a word leaves the bytes it does not meet as it finds them, so
  of two
    writes of different bytes, in whatever order, none is lost. -/
theorem oneByteEach (F : Faithful init run) {i : Nat} {h : Cap} {e : Event} {p : Bytes} (hi : At run i h e)
    (hk : e.kind.writes = true) (hp : e.part.Ok) (hm : e.part.meets p = false) :
    p.keep ((init.after (run.take (i + 1))).word e.loc) = p.keep ((init.after (run.take i)).word e.loc) := by
  obtain ⟨c, a, d, hi⟩ := hi
  have h1 := (F i _ hi).2.2.2 hk
  rw [after_next hi]
  simp only [Step.apply, hk, if_true, upd]
  rw [← h1, Bytes.keep_set_apart hp hm]

end Gabbro.Core.Ref.Litmus
