module

public import Core.Lang.M0a.Proofs.Image.Forward.Crew.Picks
public import Core.Lang.M0a.Proofs.Image.Forward.Crew.Goes

/-
  What a thread is answered where the answers of the host are picked (`Picks.answers`), and when a thread is calm: no
  mark and no room of it is due, and it stands in no queue (`Calm`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Forward

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (How Sites Sight Book Up howOf norm Shifts)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {s s' : S.SState} {e : S.SEv}
  {γ γ' : Nat → Tale} {V V' : Nat → Sight} {k c n q N b : Nat} {J : List Nat} {d : Due} {o : How} {σ τ μ ν : Sight}
  {t t' : S.Thread} {g g' : Tale} {R W : Regs} {B : Nat → Nat} {L : List (Nat × Nat)} {a : Atom} {kk : KCode}
  {K : List KCode} {ev : List Exchange} {m : Option S.SOp} {plan : Nat → Bool} {P₀ : Prop}

/-- How a thread goes on behind a call that neither waits for the outside nor ends it. -/
theorem _root_.Gabbro.Core.Lang.M0a.OnS.Asks.how (H : Hosted img os hw) (h : Asks img μ m n q)
    (hs : Stepped img os hw s e s' k o t t') (hσ : μ.t = norm t) (h0 : n ≠ 0) (h4 : n ≠ 4) :
    (∃ r, e = .call k n t.args r [] ∧ o = .on) ∨ e = .miss k ∧ o = .miss ∧ n = 9 := by
  obtain ⟨c, hc, hio, _⟩ := H.keeps
  have hn : t.reg .rax = n := by rw [← h.num, hσ]; rfl
  have hi : img.code t.rip = some .syscall := by rw [← h.code, hσ]; rfl
  obtain ⟨h2, h3, h5, h6, _⟩ := hs
  cases e with
  | call j nn args r ps =>
    cases (show ps = [] from h3)
    cases (congrArg Prod.fst (Option.some.inj h2) : j = k)
    obtain ⟨u, a1, _, rfl, rfl, _⟩ := S.Ledger.step_call h5
    cases h6.symm.trans a1
    have h7 : (if os.exits (t.reg .rax) then How.gone else .on) = o := congrArg Prod.snd (Option.some.inj h2)
    rw [hn, H.not_exits h4] at h7
    exact .inl ⟨r, by rw [hn], h7.symm⟩
  | exec j =>
    cases (congrArg Prod.fst (Option.some.inj h2) : j = k)
    cases h5 with
    | exec a1 _ _ a4 _ a6 =>
      cases h6.symm.trans a1
      cases hi.symm.trans a4
      cases a6
  | miss j =>
    cases h2
    cases h5 with
    | miss a1 _ _ a4 =>
      cases h6.symm.trans a1
      rw [(hc.looksAgree _ _).1, hio, hn] at a4
      exact .inr ⟨rfl, rfl, (decide_eq_true_iff.mp a4).1⟩
  | intr j =>
    cases (congrArg Prod.fst (Option.some.inj h2) : j = k)
    cases h5 with
    | intr a1 _ _ _ a5 =>
      cases h6.symm.trans a1
      rw [hc.blocksAgree, hio, hn] at a5
      exact absurd (beq_iff_eq.mp a5) h0
  | _ => cases h2

/-- The call a line is at is the one its exchanges say. -/
theorem _root_.Gabbro.Core.Lang.M0a.OnS.Cast.Acts.calls_at (hn : ¬ (Z.img c).waits)
    (ha : Z.Acts img Q σ τ o ⟨c, J, ⟨R, B, L, .atom a kk, K, false⟩, d⟩ g') (hd : a.Does R ev W) :
    (∀ n, Asks img σ none 2 (8 * n) → n ≤ mapWords → (∃ g, ev = [.room n g]) ∧ ∃ x y z, a = .allocS x y z) ∧
      (∀ x, Asks img σ none 3 x → ∃ c g, ev = [.start c g]) ∧
        ∀ q, Asks img σ none 9 q → σ.t.reg .rdx = 1 := by
  have bear : ∀ {o'}, Bears img σ o' →
      (∀ n, Asks img σ none 2 (8 * n) → n ≤ mapWords → (∃ g, ev = [.room n g]) ∧ ∃ x y z, a = .allocS x y z) ∧
      (∀ x, Asks img σ none 3 x → ∃ c g, ev = [.start c g]) ∧ ∀ q, Asks img σ none 9 q → σ.t.reg .rdx = 1 :=
    fun h => ⟨fun _ h' => (h'.not_bears h).elim, fun _ h' => (h'.not_bears h).elim, fun _ h' => (h'.not_bears h).elim⟩
  have ask : ∀ {m n x}, Asks img σ m n x → n ≠ 2 → n ≠ 3 → n ≠ 9 →
      (∀ n, Asks img σ none 2 (8 * n) → n ≤ mapWords → (∃ g, ev = [.room n g]) ∧ ∃ x y z, a = .allocS x y z) ∧
      (∀ x, Asks img σ none 3 x → ∃ c g, ev = [.start c g]) ∧ ∀ q, Asks img σ none 9 q → σ.t.reg .rdx = 1 :=
    fun h h2 h3 h9 => ⟨fun _ h' => absurd (h.number h') h2, fun _ h' => absurd (h.number h') h3,
      fun _ h' => absurd (h.number h') h9⟩
  have two : ∀ {n n'}, Asks img σ none 2 (8 * n) → Asks img σ none 2 (8 * n') → n = n' := fun h h' =>
    Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) (h.arg.symm.trans h'.arg)
  cases ha with
  | held h | drop h | given h | enter h | leave h | lent h | noted h | lock _ h | unlock _ h => exact bear h
  | unmap h | asked h | denied h | send h | joined _ _ _ h | exit h => exact ask h nofun nofun nofun
  | wait _ _ h | intr _ _ h => exact absurd h hn
  | look h h1 | miss h h1 =>
    exact ⟨fun _ h' => (nomatch h.number h'), fun _ h' => (nomatch h.number h'), fun _ _ => h1⟩
  | started _ _ _ h | refused _ _ _ h =>
    refine ⟨fun _ h' => (nomatch h.number h'), fun _ _ => ?_, fun _ h' => (nomatch h.number h')⟩
    cases hd with
    | more hd => cases hd <;> exact ⟨_, _, rfl⟩
  | map h _ h2 =>
    refine ⟨fun _ h' _ => ?_, fun _ h' => (nomatch h.number h'), fun _ h' => (nomatch h.number h')⟩
    cases two h h'
    cases h2
    cases hd <;> exact ⟨⟨_, rfl⟩, _, _, _, rfl⟩
  | noRoom h _ h2 =>
    refine ⟨fun _ h' _ => ?_, fun _ h' => (nomatch h.number h'), fun _ h' => (nomatch h.number h')⟩
    cases two h h'
    cases h2
    cases hd <;> exact ⟨⟨_, rfl⟩, _, _, _, rfl⟩

/-- Memory a thread gives back is taken, and the memory of a place is granted where the exchanges say so. -/
theorem Picks.calls (P : Picks plan N b P₀ ev e) (H : Hosted img os hw)
    (T : Z.Turn img os hw Q s e s' γ γ' k o μ ν t t') :
    (∀ a, Asks img μ none 10 a → ν.t.reg .rax = 0) ∧
      ∀ a, Asks img μ none commitCall a → (ν.t.reg .rax = committed ↔ grants ev = true) := by
  have key : ∀ {n a}, Asks img μ none n a → n ≠ 0 → n ≠ 4 → n ≠ 9 → ∃ args r, e = .call k n args r [] ∧
      ν.t.reg .rax = r := fun {n a} h h0 h4 h9 => by
    rcases h.how H T.stepped T.sees h0 h4 with ⟨_, _, rfl⟩ | ⟨_, _, h1⟩
    · obtain ⟨r, h1, h2, _⟩ := h.answer T.stepped T.sees (T.saw nofun)
      exact ⟨_, r, h1, h2⟩
    · exact absurd h1 h9
  refine ⟨fun a h => ?_, fun a h => ?_⟩
  · obtain ⟨args, r, h1, h2⟩ := key h nofun nofun nofun
    rw [h2]
    exact (P.2 _ _ _ _ h1).2.2.2.1 rfl
  · obtain ⟨args, r, h1, h2⟩ := key h nofun nofun nofun
    rw [h2]
    exact (P.2 _ _ _ _ h1).2.2.2.2 rfl

/-- **At the line that exchanges `ev`** the thread is answered as these say. -/
theorem Picks.answers (P : Picks plan N b (∃ x y z, a = .allocS x y z) ev e) (H : Hosted img os hw)
    (hn : ¬ (Z.img c).waits)
    (T : Z.Turn img os hw Q s e s' γ γ' k o μ ν t t')
    (ha : Z.Acts img Q μ ν o ⟨c, J, ⟨R, B, L, .atom a kk, K, false⟩, d⟩ g') (hd : a.Does R ev W)
    (hp : ∀ x, tried ev = [x] → plan N = x) : Answers img b ev μ ν o := by
  obtain ⟨c1, c2, c3⟩ := ha.calls_at hn hd
  have key : ∀ {n a}, Asks img μ none n a → n ≠ 0 → n ≠ 4 → n ≠ 9 → ∃ r, e = .call k n t.args r [] ∧
      ν.t.reg .rax = r := fun {n a} h h0 h4 h9 => by
    rcases h.how H T.stepped T.sees h0 h4 with ⟨_, _, rfl⟩ | ⟨_, _, h1⟩
    · obtain ⟨r, h1, h2, _⟩ := h.answer T.stepped T.sees (T.saw nofun)
      exact ⟨r, h1, h2⟩
    · exact absurd h1 h9
  have hreg : ∀ r, μ.t.reg r = t.reg r := fun r => by rw [T.sees]; rfl
  refine ⟨fun {n} h h1 => ?_, fun {a} h => (P.calls H T).2 a h, fun {q p} h h1 => ?_, fun {q p w} h h1 => ?_,
    fun {a} h => ?_⟩
  · obtain ⟨⟨g, h2⟩, h7⟩ := c1 n h h1
    obtain ⟨r, h3, h4⟩ := key h nofun nofun nofun
    rw [h4]
    obtain ⟨h5, h6⟩ := (P.2 _ _ _ _ h3).1 rfl
    cases g with
    | true =>
      rw [if_pos (by rw [h2]; rfl)]
      exact h5 h7 n h2 ((hreg _).symm.trans h.arg)
    | false =>
      rw [if_neg (by rw [h2]; exact nofun)]
      exact h6 (by rw [h2]; rfl)
  · rcases h.how H T.stepped T.sees nofun nofun with ⟨r, h2, _⟩ | ⟨_, h2, _⟩
    · have h3 : t.args.getD 2 0 = 1 := (hreg _).symm.trans (c3 q h)
      exact absurd h1 (((P.2 _ _ _ _ h2).2.2.1 rfl (by rw [h3]; exact nofun)).2 p)
    · exact h2
  · rcases h.how H T.stepped T.sees nofun nofun with ⟨_, _, rfl⟩ | ⟨h2, _, _⟩
    · obtain ⟨r, h2, h4, _⟩ := h.answer T.stepped T.sees (T.saw nofun)
      have h3 : t.args.getD 2 0 = 1 := (hreg _).symm.trans (c3 q h)
      exact ⟨rfl, h4.trans (((P.2 _ _ _ _ h2).2.2.1 rfl (by rw [h3]; exact nofun)).1 p w h1)⟩
    · obtain ⟨p', h3⟩ := P.1 k h2
      cases h1.symm.trans h3
  · obtain ⟨c', g, h2⟩ := c2 a h
    obtain ⟨r, h3, h4⟩ := key h nofun nofun nofun
    rw [h4, (P.2 _ _ _ _ h3).2.1 rfl, hp g (by rw [h2]; rfl), h2]
    exact Iff.rfl

/-- Neither a mark nor a room is due. -/
def Eased (d : Due) : Prop := d = .no ∨ d = .before ∨ d = .left

theorem Eased.owes (h : Eased d) : owe d = [] := by rcases h with rfl | rfl | rfl <;> rfl

theorem Eased.rooms (h : Eased d) (L : List (Nat × Nat)) : d.rooms L = L := by rcases h with rfl | rfl | rfl <;> rfl

theorem eased_first (n : Nat) : Eased (Due.first n) := by
  unfold Due.first
  split
  · exact .inl rfl
  · exact .inr (.inl rfl)

/-- Thread `j` has nothing due, and stands in no queue. -/
def Calm (γ : Nat → Tale) (V : Nat → Sight) (s : S.SState) (j : Nat) : Prop := ∀ u, s.threads j = some u →
  Eased (γ j).due ∧ (u.done = false → ∀ l, (V j).stand l = .out ∨ (V j).stand l = .holds)

/-- An event of no thread leaves a thread calm. -/
theorem Calm.idle {j : Nat} (h : Calm γ V s j) (hV : ∀ j, Up s' j → V' j = V j)
    (hb : ∀ {j u'}, s'.threads j = some u' → ∃ u, s.threads j = some u ∧ norm u' = norm u) : Calm γ V' s' j :=
  fun u' hj => by
    obtain ⟨u, h1, h2⟩ := hb hj
    obtain ⟨h3, h4⟩ := h u h1
    refine ⟨h3, fun hd l => ?_⟩
    rw [hV j ⟨u', hj, hd⟩]
    exact h4 ((congrArg S.Thread.done h2).symm.trans hd) l

/-- And so does the step of another one, which a new thread is after it. -/
theorem Calm.others (T : Z.Turn img os hw Q s e s' γ γ' k o μ ν t t') (hV1 : ∀ j, j ≠ k → Up s j → V' j = V j)
    (hV2 : ∀ j, j ≠ k → s.threads j = none → Up s' j → ∀ l, (V' j).stand l = .out) {j : Nat} (hj : j ≠ k)
    (h : Calm γ V s j) : Calm γ' V' s' j := fun u hu => by
  cases h1 : s.threads j with
  | none =>
    obtain ⟨h2, c, _, _, _, _, h3⟩ := T.born j u h1 hu
    rw [h3]
    exact ⟨eased_first _, fun hd l => .inl (hV2 j hj h1 ⟨u, hu, hd⟩ l)⟩
  | some u' =>
    obtain ⟨h2, h3⟩ := T.others j hj u' h1
    cases hu.symm.trans h2
    obtain ⟨h4, h5⟩ := h _ h1
    rw [h3]
    exact ⟨h4, fun hd l => by rw [hV1 j hj ⟨_, h1, hd⟩]; exact h5 hd l⟩

/-- The thread that steps is calm behind an instruction that shows something, where nothing is due then. -/
theorem Calm.here (T : Z.Turn img os hw Q s e s' γ γ' k o (V k) ν t t')
    (hV : o ≠ .gone → ν = V' k ∧ Shifts img (V k) ν) (ha : Z.Acts img Q (V k) ν o g (γ' k)) (hd : Eased (γ' k).due) :
    Calm γ' V' s' k := fun u hu => by
  refine ⟨hd, fun h l => ?_⟩
  cases hu.symm.trans T.stepped.behind
  obtain ⟨h1, h2⟩ := hV fun ho => by cases h.symm.trans (T.done.mpr ho)
  rw [← h1]
  exact ha.poised (T.poise.resolve_left fun h3 => (ha.holds l).2.2.2 h3.1) h2 l

end Gabbro.Core.Lang.M0a.OnS.Forward
