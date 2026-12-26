module

public import Core.Lang.M0a.Proofs.Image.Cast.Back.Shows
public import Core.Lang.M0a.Proofs.Image.Several.Text.Again

/-
  A step of a thread of a program, read off the machine and off the tales (`Cast.Turn`): how the thread goes on, that
  the others stay, and which thread is new. A thread is new exactly where context 0 starts a context (`Cast.Turn.kids`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (How Sites Sight Kin Few Retold howOf norm Book Sees)

/-- Thread `k` steps from `t` to `t'` in the way `o`, sees `μ` before and `ν` behind it, and the tales go on from `γ` to
    `γ'`. -/
structure Cast.Turn (Z : Cast) (img : S.SImage) (os : S.Os) (hw : S.SHw) (Q : Sites) (s : S.SState) (e : S.SEv)
    (s' : S.SState) (γ γ' : Nat → Tale) (k : Nat) (o : How) (μ ν : Sight) (t t' : S.Thread) : Prop where
  stepped : Stepped img os hw s e s' k o t t'
  runs : t.done = false
  sees : μ.t = norm t
  saw : o ≠ .gone → ν.t = norm t'
  kin : Kin s μ
  tale : (∃ v, Relation.ReflTransGen Hush (γ k).line v ∧ Z.Acts img Q μ ν o { γ k with line := v } (γ' k)) ∨
    (Z.trail img os Q).Rests img (γ k) μ ∧ o = .on ∧ γ' k = γ k
  poise : (Z.trail img os Q).Rests img (γ k) μ ∨ Unhurried img μ
  entry : t'.entry = t.entry
  done : t'.done = true ↔ o = .gone
  others : ∀ j, j ≠ k → ∀ u, s.threads j = some u → s'.threads j = some u ∧ γ' j = γ j
  born : ∀ j u, s.threads j = none → s'.threads j = some u → u.done = false ∧ ∃ e, Z.mem e ∧ e ≠ 0 ∧
    Asks img μ none 3 (Z.entry e) ∧ u.entry = (Z.entry e, 0) ∧ γ' j = Z.start e

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {s s' : S.SState} {e : S.SEv} {B B' : Book}
  {γ γ' : Nat → Tale} {k n a : Nat} {o : How} {μ ν : Sight} {t t' : S.Thread} {tr : S.STrace} {m : Option S.SOp}

/-- An event of no thread, and the step of a thread. -/
theorem Cast.turn (hR : Retold (Z.trail img os Q).shut tr img os hw Q n B s e B' s' γ γ')
    (hs : S.SStep img.code os hw s e s') (he : S.Ledger.Tame e) : (howOf os e = none ∧ (∀ k a, e ≠ .flush k a) ∧ γ' =
        γ) ∨
      ∃ k o μ ν t t', Z.Turn img os hw Q s e s' γ γ' k o μ ν t t' ∧ Sees tr img Q n B s k t μ ∧
        (o ≠ .gone → Sees tr img Q (n + 1) B' s' k t' ν) := by
  cases hR with
  | idle h1 h2 => exact .inl ⟨h1, h2, rfl⟩
  | @step _ k t μ o h1 h2 h3 h4 h5 _ h7 h8 h9 h10 =>
    refine .inr ?_
    have hev : S.Ledger.evOf e = some k := by
      cases e <;> first | (cases h1; rfl) | cases h1
    obtain ⟨t', a1, a2, a3⟩ := S.Ledger.calm_thread hs he.calm h2
    have others : ∀ j, j ≠ k → ∀ u, s.threads j = some u → s'.threads j = some u ∧ γ' j = γ j := fun j hj u hu =>
      ⟨S.Ledger.other_thread hs he.calm (S.Ledger.alone_else hev j hj) hu, h7 j hj (by rw [hu]; exact nofun)⟩
    have born : ∀ j u, s.threads j = none → s'.threads j = some u → u.done = false ∧ ∃ e, Z.mem e ∧ e ≠ 0 ∧
        Asks img μ none 3 (Z.entry e) ∧ u.entry = (Z.entry e, 0) ∧ γ' j = Z.start e := fun j u hj hu => by
      have hd : u.done = false := by
        obtain ⟨_, n, args, r, ps, rfl, _⟩ := S.Ledger.calm_none hs he.calm hj (by rw [hu]; exact nofun)
        cases (show ps = [] from he)
        obtain ⟨⟨u', b1, b2⟩, _⟩ := S.Ledger.step_new hs hj (by rw [hu]; exact nofun)
        cases hu.symm.trans b1
        exact b2
      have hjk : j ≠ k := fun hj' => by
        subst hj'
        cases hj.symm.trans h2
      obtain ⟨τ, b1, _, e', b2, b3, b4, b5, b6⟩ := h10 j u hjk hj hu hd
      exact ⟨hd, e', b2, b3, b4, by rw [← b5, b1.self]; rfl, b6⟩
    by_cases ho : o = .gone
    · subst ho
      obtain ⟨v, c1, c2, c3⟩ := h8 rfl
      exact ⟨k, .gone, μ, μ, t, t', ⟨⟨h1, he, hs, h2, a1⟩, h3, h4.self, fun h => absurd rfl h, h5, .inl ⟨v, c1, c2⟩,
        .inr c3, a2, ⟨fun _ => rfl, fun _ => S.Ledger.gone_done hs he h1 a1⟩, others, born⟩, h4, fun h => absurd rfl h⟩
    · have hd : t'.done = false := by
        rcases a3 with a3 | ⟨n, args, r, ps, rfl, a4, _⟩
        · exact a3.trans h3
        · refine absurd ?_ ho
          exact (congrArg Prod.snd (Option.some.inj h1)).symm.trans (if_pos a4)
      obtain ⟨τ, b1, _, b2⟩ := h9 ho t' a1 hd
      exact ⟨k, o, μ, τ, t, t', ⟨⟨h1, he, hs, h2, a1⟩, h3, h4.self, fun _ => b1.self, h5,
        b2.imp (fun ⟨v, c1, c2, _⟩ => ⟨v, c1, c2⟩) id, b2.elim (fun ⟨_, _, _, h⟩ => .inr h) fun h => .inl h.1, a2,
        ⟨fun h => (by cases hd.symm.trans h), fun h => absurd h ho⟩, others, born⟩, h4, fun _ => b1⟩

/-- What a thread sees of an answer. -/
theorem Asks.answer (h : Asks img μ m n a) (hs : Stepped img os hw s e s' k .on t t') (hσ : μ.t = norm t)
    (hτ : ν.t = norm t') : ∃ r, e = .call k n t.args r [] ∧ ν.t.reg .rax = r ∧ r < 2 ^ 64 ∧ t.reg .rax = n ∧
      t.reg .rdi = a ∧ s' = S.callState os hw s k t r [] ∧ os.answer s.hist n t.args (t.view s.mem) s.mapped r [] := by
  obtain ⟨r, h1, _, h2, h3, _, h4, h5, h6⟩ := h.called hs hσ
  refine ⟨r, h1, ?_, h4, h2, h3, h5, h6⟩
  subst h5
  have h7 := (if_pos rfl).symm.trans hs.behind
  rw [hτ, ← Option.some.inj h7]
  exact word_small h4

/-- Two contexts with one entry are one. -/
theorem Cast.Ok.entry_one (O : Z.Ok img os hw Q) {c d : Nat} (hc : Z.mem c) (hd : Z.mem d) (hc0 : c ≠ 0) (hd0 : d ≠ 0)
    (h : Z.entry c = Z.entry d) : c = d := by
  have h1 := O.context c hc hc0
  rw [h, O.context d hd hd0] at h1
  exact (Option.some.inj h1).symm

theorem Asks.not_bears {q : S.SOp} (h : Asks img μ m n a) (h' : Bears img μ q) : False := h'.code h.code

theorem Asks.number {m' : Option S.SOp} {n' a' : Nat} (h : Asks img μ m n a) (h' : Asks img μ m' n' a') : n = n' :=
  h.num.symm.trans h'.num

/-- A call that starts a thread gives it the first free number. -/
theorem spawn_there {r j : Nat} {x : Nat × Nat} (h : os.spawn s.hist (t.reg .rax) t.args = some x) (hj : j ≠ k)
    (h1 : s.threads j = none) (h2 : ∀ j' < j, (s.threads j').isSome = true) :
    ∃ u, (S.callState os hw s k t r []).threads j = some u := by
  have h3 : (S.callState os hw s k t r []).threads j = (match os.spawn s.hist (t.reg .rax) t.args with
      | some (entry, sp) => if (s.threads j).isNone ∧ (∀ j', j' < j → (s.threads j').isSome) then
          some ⟨entry, fun q => if q = .rsp then S.word sp else S.word (os.spawnRegs (t.reg .rax) t.args t.reg t.flags
              q),
            os.spawnFlags (t.reg .rax) t.args t.reg t.flags, [], false, (entry, t.args.getD 2 0), false⟩
        else s.threads j
      | none => s.threads j) := if_neg hj
  rw [h3, h]
  exact ⟨_, if_pos ⟨by rw [h1]; rfl, h2⟩⟩

/-- **A thread is new exactly where context 0 starts a context**, and it is that context's. -/
theorem Cast.Turn.kids (O : Z.Ok img os hw Q) (hf : Few s) (h : Z.Turn img os hw Q s e s' γ γ' k o μ ν t t') :
    ((γ' k).kids = (γ k).kids ∧ ∀ j, s.threads j = none → s'.threads j = none) ∨
      ∃ c j u, (γ' k).kids = (γ k).kids ++ [c] ∧ (γ k).ctx = 0 ∧ c ≠ 0 ∧ c ∉ (γ k).kids ∧ Z.mem c ∧ s.threads j = none ∧
        s'.threads j = some u ∧ u.done = false ∧ u.entry = (Z.entry c, 0) ∧ γ' j = Z.start c ∧
          ∀ j', j' ≠ j → s.threads j' = none → s'.threads j' = none := by
  have H := O.host
  have hS := H.serves
  -- without a start no thread is new
  have calm : (∀ a, ¬ Asks img μ none 3 a) → ∀ j, s.threads j = none → s'.threads j = none := fun h1 j hj => by
    cases h2 : s'.threads j with
    | none => rfl
    | some u =>
      obtain ⟨_, _, _, _, h3, _⟩ := h.born j u hj h2
      exact absurd h3 (h1 _)
  have other : ∀ {m n a}, Asks img μ m n a → n ≠ 3 → ∀ j, s.threads j = none → s'.threads j = none :=
    fun h1 h2 => calm fun _ h3 => h2 (h1.number h3)
  have mark : ∀ {q}, Bears img μ q → ∀ j, s.threads j = none → s'.threads j = none := fun h1 =>
    calm fun _ h3 => h3.not_bears h1
  rcases h.tale with ⟨v, _, ha⟩ | ⟨h1, _, h2⟩
  · generalize hg : ({ γ k with line := v } : Tale) = g at ha
    generalize hg' : γ' k = g' at ha
    have kids : (γ k).kids = g.kids := by rw [← hg]
    have hc : (γ k).ctx = g.ctx := by rw [← hg]
    rw [kids, hc]
    cases ha with
    | held h1 | drop h1 | given h1 | enter h1 | leave h1 | lent h1 | noted h1 | lock _ h1 | unlock _ h1 =>
      exact .inl ⟨rfl, mark h1⟩
    | map h1 | noRoom h1 | asked h1 | denied h1 | unmap h1 | send h1 | look h1 | miss h1 | wait h1 | intr h1
      | exit h1 =>
      exact .inl ⟨rfl, other h1 (by decide)⟩
    | joined _ _ _ h1 => exact .inl ⟨rfl, other h1 (by decide)⟩
    | @started J R B N s₁ x n ov k₁ K h1 h2 h3 h4 h5 =>
      obtain ⟨r, rfl, b1, b2, b3, b4, b5, b6⟩ := h4.answer h.stepped h.sees (h.saw nofun)
      have hsp : (os.spawn s.hist 3 t.args).isSome = true := by
        cases h6 : os.spawn s.hist 3 t.args with
        | some _ => rfl
        | none =>
          rw [b1, hS.fails _ _ _ _ _ h6 b6] at h5
          exact absurd h5 (Nat.lt_irrefl _)
      obtain ⟨j, c1, c2⟩ := hf.first
      obtain ⟨x', hx⟩ := Option.isSome_iff_exists.mp hsp
      have hjk : j ≠ k := fun hj => by
        subst hj
        cases c1.symm.trans h.stepped.before
      have c3 : ∃ u, s'.threads j = some u := by
        rw [b5]
        exact spawn_there (by rw [b3]; exact hx) hjk c1 c2
      obtain ⟨u, c3⟩ := c3
      obtain ⟨c4, e', c5, c6, c7, c8, c9⟩ := h.born j u c1 c3
      cases O.entry_one c5 h1 c6 h2 (c7.arg.symm.trans h4.arg)
      refine .inr ⟨R.num x, j, u, rfl, rfl, h2, h3, h1, c1, c3, c4, c8, c9, fun j' d1 d2 => ?_⟩
      cases d3 : s'.threads j' with
      | none => rfl
      | some u' =>
        have hs := h.stepped.step
        obtain ⟨_, d4⟩ := S.Ledger.step_new hs d2 (by rw [d3]; exact nofun)
        rcases Nat.lt_trichotomy j j' with d5 | d5 | d5
        · exact absurd c1 (d4 j d5)
        · exact absurd d5.symm d1
        · have := c2 j' d5
          rw [d2] at this
          cases this
    | @refused J R B N s₁ x n ov k₁ K _ _ _ h4 h5 =>
      refine .inl ⟨rfl, fun j hj => ?_⟩
      obtain ⟨r, rfl, b1, _⟩ := h4.answer h.stepped h.sees (h.saw nofun)
      cases h6 : s'.threads j with
      | none => rfl
      | some u =>
        have hs := h.stepped.step
        obtain ⟨_, _, _, _, _, h7, h8⟩ := S.Ledger.calm_none hs rfl hj (by rw [h6]; exact nofun)
        cases h7
        obtain ⟨_, d4⟩ := S.Ledger.step_new hs hj (by rw [h6]; exact nofun)
        have := (S.Ledger.step_number hs h8 hj fun j' d => Option.isSome_iff_ne_none.mpr (d4 j' d)).2
        rw [← b1, h5] at this
        exact absurd this (Nat.lt_irrefl _)
  · rw [h2]
    exact .inl ⟨rfl, calm fun _ h3 => h1.1.2 h3.code⟩

end Gabbro.Core.Lang.M0a.OnS
