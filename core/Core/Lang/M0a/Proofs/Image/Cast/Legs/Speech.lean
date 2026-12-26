module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Points

/-
  What the threads of a program of several contexts say to others, along a history: they send on the channels, and look
  for the answers to the questions, that the lines name (`Cast.sent`, `Cast.looked`), give places of locks only to
  contexts of the program (`Cast.lends`), and start only these (`Cast.begins_member`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (How Sites Sight Book Annals howOf)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {s s' : S.SState} {e : S.SEv}
  {i j k n q r : Nat} {o : How} {μ ν : Sight} {t t' : S.Thread} {tr : S.STrace} {x : List Exchange}
  {γ γ' : Nat → Tale} {needs : Nat → List Nat} {args : List Nat} {ps : List S.Pending} {u v : Mid}

/-- What the lines of every context keep to: the channels `chs`, the questions `qs`, and the contexts `In`. -/
structure Cast.Speaks (Z : Cast) (chs qs : List Nat) (In : Nat → Prop) : Prop where
  send : ∀ {c t z v n S}, Z.mem c → Spot (Z.regs c) (Z.tree c) t (.send z v n) S → S.num z = n → n ∈ chs
  look : ∀ {c t m p S}, Z.mem c → Spot (Z.regs c) (Z.tree c) t (.take m p) S → S.num p ∈ qs
  share : ∀ {c t a x on S}, Z.mem c → Spot (Z.regs c) (Z.tree c) t (.more (.share a x) on) S → In (S.num x)
  grant : ∀ {c t a x on S}, Z.mem c → Spot (Z.regs c) (Z.tree c) t (.more (.grant a x) on) S → In (S.num x)

/-- The thread whose call it is, and what it holds in its registers. -/
theorem Cast.Turn.called (h : Z.Turn img os hw Q s (.call j n args r ps) s' γ γ' k o μ ν t t') :
    j = k ∧ μ.t.reg .rax = n ∧ args = t.args ∧ img.code μ.t.rip = some .syscall := by
  have h1 := h.stepped.how
  cases congrArg Prod.fst (Option.some.inj h1)
  have h2 := h.stepped.step
  cases (show ps = [] from h.stepped.tame)
  obtain ⟨u, h3, _, h4, h5, _⟩ := S.Ledger.step_call h2
  cases h3.symm.trans h.stepped.before
  refine ⟨rfl, by rw [h.sees]; exact h4.symm, h5, ?_⟩
  cases h2 with
  | call h6 _ h7 =>
    cases h6.symm.trans h3
    rw [h.sees]
    exact h7

/-- An output is a line that sends. -/
theorem Cast.Turn.sends (O : Z.Ok img os hw Q) (h : Z.Turn img os hw Q s (.call j n args r ps) s' γ γ' k o μ ν t t')
    {c a b : Nat} (hq : img.io.output n args = some (c, a, b)) :
    ∃ v w y, Relation.ReflTransGen Hush (γ k).line v ∧ v.Step (some (.send c y)) w := by
  obtain ⟨_, h1, h2, h3⟩ := h.called
  rw [O.host.io] at hq
  have hq : (if n = 1 then some (args.getD 0 0, args.getD 1 0, args.getD 2 0) else none) = some (c, a, b) := hq
  split at hq
  · next hn =>
    subst hn
    have hc : μ.t.reg .rdi = c := by
      have h4 := congrArg Prod.fst (Option.some.inj hq)
      rw [h2] at h4
      rw [h.sees]
      exact h4
    rcases h.tale with ⟨v, hv, ha⟩ | ⟨h7, _⟩
    · generalize hg : ({ γ k with line := v } : Tale) = g at ha
      rw [show v = g.line by rw [← hg]] at hv
      generalize γ' k = g' at ha
      cases ha with
      | held h1 | drop h1 | given h1 | enter h1 | leave h1 | lent h1 | noted h1 | lock _ h1 | unlock _ h1 =>
        exact absurd h3 h1.code
      | map h4 | noRoom h4 | asked h4 | denied h4 | unmap h4 | look h4 | miss h4 | wait h4 | intr h4
        | exit h4 | joined _ _ _ h4
        | started _ _ _ h4 | refused _ _ _ h4 => exact absurd (h1.symm.trans h4.num) (by decide)
      | send h4 _ _ _ _ h5 =>
        cases hc.symm.trans h4.arg
        exact ⟨_, _, _, hv, h5⟩
    · exact absurd h3 h7.1.2
  · cases hq

/-- A step that asks for an answer is a line that looks for it. -/
theorem Cast.Turn.looks (O : Z.Ok img os hw Q) (h : Z.Turn img os hw Q s e s' γ γ' k o μ ν t t')
    (hq : tr[i]? = some (s, e)) (h1 : (∃ l r, tr.input img i j q l r) ∨ tr.missed img i j q) :
    ∃ v w y, Relation.ReflTransGen Hush (γ k).line v ∧ v.Step (some (.look q y)) w := by
  have io : ∀ {n args}, img.io.input n args = some q → (n = 0 ∨ n = 9) ∧ args.getD 0 0 = q := fun {n args} h => by
    rw [O.host.io] at h
    have h : (if n = 0 then some (args.getD 0 0) else if n = 9 ∧ args.getD 2 0 ≠ 0 then some (args.getD 0 0)
      else none) = some q := h
    split at h
    · exact ⟨.inl ‹_›, Option.some.inj h⟩
    · split at h
      · next hn => exact ⟨.inr hn.1, Option.some.inj h⟩
      · cases h
  have called : ∀ {n args r' ps}, e = .call j n args r' ps → img.io.input n args = some q →
      ∃ v w y, Relation.ReflTransGen Hush (γ k).line v ∧ v.Step (some (.look q y)) w := fun {n args r' ps} he h4 => by
    subst he
    obtain ⟨_, b1, b2, b3⟩ := h.called
    obtain ⟨b4, b5⟩ := io h4
    have hc : μ.t.reg .rdi = q := by
      rw [h.sees, ← b5, b2]
      rfl
    rcases h.tale with ⟨v, hv, ha⟩ | ⟨h7, _⟩
    · generalize hg : ({ γ k with line := v } : Tale) = g at ha
      rw [show v = g.line by rw [← hg]] at hv
      generalize γ' k = g' at ha
      have no : ∀ {m a k'}, Asks img μ m k' a → k' ≠ 0 → k' ≠ 9 → False := fun h5 h6 h7 =>
        b4.elim (fun h8 => h6 (h5.num.symm.trans (b1.trans h8))) fun h8 => h7 (h5.num.symm.trans (b1.trans h8))
      cases ha with
      | held h1 | drop h1 | given h1 | enter h1 | leave h1 | lent h1 | noted h1 | lock _ h1 | unlock _ h1 =>
        exact absurd b3 h1.code
      | map h4 | noRoom h4 | asked h4 | denied h4 | unmap h4 | send h4 | exit h4 | joined _ _ _ h4
        | started _ _ _ h4 | refused _ _ _ h4 =>
        exact (no h4 (by decide) (by decide)).elim
      | look h4 _ h5 | miss h4 _ h5 | wait h4 h5 | intr h4 h5 =>
        cases hc.symm.trans h4.arg
        exact ⟨_, _, _, hv, h5⟩
    · exact absurd b3 h7.1.2
  have ended : ∀ {u : S.Thread}, o = .miss ∨ o = .intr → j = k → s.threads j = some u →
      img.io.input (u.reg .rax) u.args = some q →
      ∃ v w y, Relation.ReflTransGen Hush (γ k).line v ∧ v.Step (some (.look q y)) w := fun {u} ho hj h3 h4 => by
    subst hj
    cases h3.symm.trans h.stepped.before
    have hc : μ.t.reg .rdi = q := by
      rw [h.sees, ← (io h4).2]
      rfl
    rcases h.tale with ⟨v, hv, ha⟩ | ⟨_, h7, _⟩
    · generalize hg : ({ γ j with line := v } : Tale) = g at ha
      rw [show v = g.line by rw [← hg]] at hv
      generalize γ' j = g' at ha
      cases ha with
      | miss h4 _ h5 | intr h4 h5 =>
        cases hc.symm.trans h4.arg
        exact ⟨_, _, _, hv, h5⟩
      | _ => rcases ho with ho | ho <;> cases ho
    · rw [h7] at ho
      rcases ho with ho | ho <;> cases ho
  rcases h1 with ⟨_, _, ⟨_, n, args, r', ps, h2, _, h4, _⟩ | ⟨_, u, h2, h3, h4, _⟩⟩ | ⟨_, u, h2, h3, h4⟩
  · cases hq.symm.trans h2
    exact called rfl h4
  · cases hq.symm.trans h2
    cases h.stepped.how
    exact ended (.inr rfl) rfl h3 h4
  · cases hq.symm.trans h2
    cases h.stepped.how
    exact ended (.inl rfl) rfl h3 h4

/-- A mark that gives a place away is a line that shares it, or gives it back. -/
theorem Cast.Turn.lends (h : Z.Turn img os hw Q s e s' γ γ' k o μ ν t t') (hq : tr[i]? = some (s, e))
    {d b : Nat} {a w : Bool} (hop : tr.op img i = some (.give d b a w)) :
    ∃ v l x on m, Relation.ReflTransGen Hush (γ k).line v ∧ v.over = false ∧ v.regs.num x = d ∧
      (v.now = .atom (.more (.share l x) on) m ∨ v.now = .atom (.more (.grant l x) on) m) := by
  obtain ⟨g₁, g₂, h1, h2⟩ : ∃ g₁ g₂, img.ann μ.t.rip = some (.give g₁ g₂ a w) ∧ μ.t.reg g₁ = d := by
    rw [S.Ledger.op_read hq h.stepped.step h.stepped.before h.stepped.how] at hop
    rw [show μ.t.rip = t.rip by rw [h.sees]; rfl, show μ.t.reg = t.reg by rw [h.sees]; rfl]
    obtain ⟨o, h2, h3⟩ := Option.map_eq_some_iff.mp hop
    rw [h2]
    cases o <;> cases h3
    exact ⟨_, _, rfl, rfl⟩
  rcases h.tale with ⟨v, hv, ha⟩ | ⟨h7, _⟩
  · generalize hg : ({ γ k with line := v } : Tale) = g at ha
    rw [show v = g.line by rw [← hg]] at hv
    generalize γ' k = g' at ha
    cases ha with
    | held h2 | drop h2 | given h2 | enter h2 | leave h2 | lent h2 | lock _ h2 | unlock _ h2 =>
      cases h1.symm.trans h2.ann
    | map h2 | noRoom h2 | asked h2 | denied h2 | unmap h2 | send h2 | look h2 | miss h2 | wait h2 | intr h2
      | exit h2 | joined _ _ _ h2
      | started _ _ _ h2 | refused _ _ _ h2 => cases h1.symm.trans h2.ann
    | noted h3 h4 h5 =>
      cases h1.symm.trans h3.ann
      cases h5 with
      | more _ hx =>
        cases hx with
        | share _ _ h6 =>
          exact ⟨_, _, _, _, _, hv, rfl, by rw [← h6, h4, h2], .inl rfl⟩
        | grant _ _ h6 =>
          exact ⟨_, _, _, _, _, hv, rfl, by rw [← h6, h4, h2], .inr rfl⟩
  · cases h1.symm.trans h7.1.1

section run

variable {γ : Nat → Nat → Tale} {K : Nat → Book} {V : Nat → S.SState} {chs qs : List Nat} {In : Nat → Prop}
  (O : Z.Ok img os hw Q) (R : Z.Orders needs)
  (h : Annals (Z.trail img os Q) tr img os hw Q (Z.start 0) tr.length γ K V)

include O R h

/-- The lines of the thread that takes a step, which is no crash. -/
theorem Cast.at_turn (hq : tr[i]? = some (s, e)) (he : howOf os e ≠ none) : s = V i ∧ ∃ k o μ ν t t' x,
    Z.Turn img os hw Q (V i) e (V (i + 1)) (γ i) (γ (i + 1)) k o μ ν t t' ∧ Z.mem (γ i k).ctx ∧ Z.Tells (γ i k) x := by
  have hi : i < tr.length := (List.getElem?_eq_some_iff.mp hq).1
  obtain ⟨rfl, _, h1⟩ := Cast.went h hi hq
  refine ⟨rfl, ?_⟩
  rcases h1 with ⟨rfl, _⟩ | ⟨_, ⟨h2, _⟩ | ⟨k, o, μ, ν, t, t', h2⟩⟩
  · exact absurd rfl he
  · exact absurd h2 he
  · obtain ⟨h3, _, x, h5, _⟩ := Cast.pointed O R h i (Nat.le_of_lt hi) k t h2.stepped.before
    exact ⟨k, o, μ, ν, t, t', x, h2, h3, h5⟩

variable (P : Z.Speaks chs qs In)

include P

/-- **Messages go to the channels the lines name.** -/
theorem Cast.sent {c a b : Nat} (h1 : tr.output img i k c a b) : c ∈ chs := by
  obtain ⟨s, n, args, r, ps, hq, h1⟩ := h1
  obtain ⟨_, k, o, μ, ν, t, t', x, h2, h3, h4⟩ := Cast.at_turn O R h hq (fun h2 => by
    rw [howOf] at h2
    cases h2)
  obtain ⟨v, w, y, hv, hs⟩ := h2.sends O h1
  obtain ⟨z, _, h5⟩ := h4.hush hv
  cases hs with
  | send h6 => exact P.send h3 (h5 rfl).here h6

/-- **Looks are for the answers to the questions the lines name.** -/
theorem Cast.looked (h1 : (∃ l r, tr.input img i k q l r) ∨ tr.missed img i k q) : q ∈ qs := by
  obtain ⟨s, e, hq, he⟩ : ∃ s e, tr[i]? = some (s, e) ∧ howOf os e ≠ none := by
    rcases h1 with ⟨_, _, ⟨s, n, args, r', ps, h2, _⟩ | ⟨s, u, h2, _⟩⟩ | ⟨s, u, h2, _⟩
    all_goals exact ⟨_, _, h2, fun h3 => by rw [howOf] at h3; cases h3⟩
  obtain ⟨rfl, k, o, μ, ν, t, t', x, h2, h3, h4⟩ := Cast.at_turn O R h hq he
  obtain ⟨v, w, y, hv, hs⟩ := h2.looks O hq h1
  obtain ⟨z, _, h5⟩ := h4.hush hv
  cases hs with
  | take => exact P.look h3 (h5 rfl).here

/-- **The place of a lock goes only to a context of the program.** -/
theorem Cast.lends {d b : Nat} {a w : Bool} (hop : tr.op img i = some (.give d b a w)) : In d := by
  have hi := S.Ledger.op_lt hop
  obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[i]? = some q := ⟨_, List.getElem?_eq_getElem hi⟩
  obtain ⟨rfl, k, o, μ, ν, t, t', x, h2, h3, h4⟩ := Cast.at_turn O R h hq fun h2 => by
    cases (S.Ledger.op_idle hq h2).symm.trans hop
  obtain ⟨⟨V, B, L, now, rest, over⟩, l, y, on, m, hv, hov, hn, h6⟩ := h2.lends hq hop
  obtain ⟨z, _, h5⟩ := h4.hush hv
  cases hn
  rcases h6 with h6 | h6
  · cases h6
    exact P.share h3 (h5 hov).here
  · cases h6
    exact P.grant h3 (h5 hov).here

omit P in
/-- **Only contexts of the program are started.** -/
theorem Cast.begins_member (h1 : tr.starts i j) {c : Nat} (hc : tr.ctx img (i + 1) j = some c) : Z.mem c := by
  obtain ⟨s, k', n, args, r, ps, hq, h2, h3⟩ := h1
  obtain ⟨rfl, k, o, μ, ν, t, t', x, h4, _⟩ := Cast.at_turn O R h hq (fun h2 => by
    rw [howOf] at h2
    cases h2)
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h3
  obtain ⟨⟨s', e'⟩, hq', hu⟩ := Option.bind_eq_some_iff.mp hu
  have hu : s'.threads j = some u := hu
  cases (Cast.went h (List.getElem?_eq_some_iff.mp hq').1 hq').1
  obtain ⟨_, d, h5, h6, _, h7, _⟩ := h4.born j u (Option.isNone_iff_eq_none.mp h2) hu
  rw [S.STrace.ctx, S.STrace.threadAt, hq'] at hc
  change ((V (i + 1)).threads j).bind _ = _ at hc
  rw [hu] at hc
  change img.decl.ctxOf u.entry = _ at hc
  rw [h7, O.context d h5 h6] at hc
  cases hc
  exact h5

omit P in
/-- **Reach**, where every context declares the channels and the questions of the lines. -/
theorem Cast.reachKept (P : Z.Speaks chs qs fun c => img.decl.outside c = false ∧ img.decl.device c = false)
    (h1 : ∀ n ∈ chs, (img.decl.channel n).isSome = true) (h2 : qs ⊆ chs)
    (h3 : ∀ c r, img.decl.reach c = some r → r = (chs, qs)) (h4 : ∀ c, Z.mem c → img.decl.reach c = some (chs, qs)) :
    S.ReachKept tr img := by
  refine ⟨fun _ _ _ _ _ ho => h1 _ (Cast.sent O R h P ho), fun _ _ _ ho _ => h1 _ (h2 (Cast.looked O R h P ho)),
    fun _ _ c _ _ _ _ hr => ?_⟩
  cases h3 c _ hr
  exact ⟨fun _ _ _ ho => Cast.sent O R h P ho, fun _ ho => Cast.looked O R h P ho,
    fun _ _ _ _ ho => Cast.lends O R h P ho,
    fun _ c' ho hc => ⟨_, _, h4 c' (Cast.begins_member O R h ho hc), fun _ => id, fun _ => id⟩⟩

end run

end Gabbro.Core.Lang.M0a.OnS
