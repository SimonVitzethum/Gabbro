module

public import Core.Lang.M0a.Proofs.Image.Forward.Crew.Wish
public import Core.Lang.M0a.Proofs.Image.Forward.Crew.Host
public import Core.Lang.M0a.Proofs.Image.Forward.Crew.Rife

/-
  The answers of the host a run on machine S is given on purpose (`Picks`): those that the exchanges of a line say. A
  thread that can step has such a step (`Plans.pick`), and at the line that exchanges these it is answered as machine A
  was (`Picks.answers`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Forward

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (How Sites Sight Deal Book Rates Rated Tagged Up Ripe Refusing Obliging howOf norm
  Trail bufOf)

/-- A host that may be asked for every answer the lines can get, and starts a thread or refuses it as the plan says. -/
structure Plans (os : S.Os) (plan : Nat → Bool) : Prop where
  maps : ∀ hist args view mapped b n, args.getD 0 0 = 8 * n → Maps b n →
    (∀ q ∈ mapped, 8 * b + 8 * n ≤ q.1 ∨ q.1 + q.2 ≤ 8 * b) → os.answer hist 2 args view mapped (8 * b) []
  empty : ∀ hist args view mapped, os.answer hist 2 args view mapped 0 []
  hears : ∀ hist args view mapped w, w < 2 ^ 64 → args.getD 2 0 ≠ 0 → os.answer hist 9 args view mapped w []
  looks : ∀ args, args.getD 2 0 ≠ 0 → os.looks 9 args = true
  gives : ∀ hist args view mapped, os.answer hist 10 args view mapped 0 []
  leaves : ∀ args, os.leavesMapped 10 args = false
  asked : ∀ hist args view mapped b, os.answer hist commitCall args view mapped (if b = true then committed else 1) []
  refuses : ∀ hist args view mapped, os.answer hist 3 args view mapped (2 ^ 64 - 1) []
  starts : ∀ hist args, (os.spawn hist 3 args).isSome = plan (begun hist)
  spawns : ∀ hist n args, n ≠ 3 → os.spawn hist n args = none

/-- The host of a plan is one. -/
theorem plans_planOs (c : S.OsContract) (plan : Nat → Bool) : Plans (planOs c plan) plan := by
  have W := planOs_willing (I := ⟨fun _ => none, 0, fun _ => 0, False, 0, 0, 0, none⟩) c plan False.elim
  exact {
    maps := W.maps
    empty := W.refuses
    hears := W.looks
    looks := fun args h => decide_eq_true ⟨rfl, h⟩
    gives := W.gives
    leaves := W.leaves
    asked := fun hist args view mapped b => planOs_asked hist args view mapped b
    refuses := planOs_refuses
    starts := fun hist args => planOs_spawn args
    spawns := fun hist n args h => by
      show (if plan (begun hist) = true then S.genericOs.spawn hist n args else none) = none
      split
      · exact if_neg h
      · rfl }

/-- And where it refuses some start, it can do what every host can. -/
theorem refusing_planOs {c : S.OsContract} {plan : Nat → Bool} (h : ∃ i, plan i = false) :
    Refusing (planOs c plan) where
  maps n args := if_neg fun h => absurd h.2.1 (Nat.not_le_of_lt (Nat.two_pow_pos 32))
  spawn n args := by
    obtain ⟨i, h⟩ := h
    have h0 : begun ((List.replicate i (0, 3, [], 0, [])) : S.HostHist) = i := by
      rw [begun, List.countP_replicate]
      exact if_pos rfl
    by_cases h3 : n = 3
    · subst h3
      refine ⟨List.replicate i (0, 3, [], 0, []), fun _ => 0, [], 2 ^ 64 - 1, planOs_refuses _ _ _ _, ?_⟩
      show (if plan (begun _) = true then _ else none) = none
      rw [h0, h]
      rfl
    · obtain ⟨r, ps, h4⟩ := S.osOk_genericOs.1.total [] n args (fun _ => 0) []
      have h5 : ps = [] := h4.1
      subst h5
      refine ⟨[], fun _ => 0, [], r, ⟨.inl h4, fun h => absurd h h3⟩, ?_⟩
      show (if plan (begun _) = true then S.genericOs.spawn _ n args else none) = none
      split
      · exact if_neg h3
      · rfl

/-- The event `e` is answered as the exchanges `ev` say: a new room lies at word `b`, where `P` says that it is one of
    its own, and the plan says of the `N`-th call for a thread whether it succeeds. -/
def Picks (plan : Nat → Bool) (N b : Nat) (P : Prop) (ev : List Exchange) (e : S.SEv) : Prop :=
  (∀ k, e = .miss k → ∃ p, ev = [.look p none]) ∧ ∀ k n args r, e = .call k n args r [] →
    (n = 2 → (P → ∀ m, ev = [.room m true] → args.getD 0 0 = 8 * m → r = 8 * b) ∧ (grants ev = false → r = 0)) ∧
    (n = 3 → (r = 2 ^ 64 - 1 ↔ plan N = false)) ∧
    (n = 9 → args.getD 2 0 ≠ 0 → (∀ p w, ev = [.look p (some w)] → r = w) ∧ ∀ p, ev ≠ [.look p none]) ∧
    (n = 10 → r = 0) ∧ (n = commitCall → (r = committed ↔ grants ev = true))

variable {Γ : Type} {img : S.SImage} {os : S.Os} {hw : S.SHw} {W : Sites} {G : Trail Γ} {tag : Γ → Nat}
  {tr : S.STrace} {R : Rates Γ} {V : Nat → Sight} {D : Nat → Deal} {B : Book} {s : S.SState} {k N b : Nat}
  {plan : Nat → Bool} {ev : List Exchange} {P₀ : Prop}

/-- **A thread that can step has a step the host answers like this.** -/
theorem Plans.pick (P : Plans os plan) (E : S.Ledger.Home img os hw W) (T : Tagged img os hw W G tag) (O : Obliging os)
    (h : Rated tr img os hw W G tag R V D B s) (hroom : ∃ j < 2 ^ 64 - 1, s.threads j = none)
    (hk : Ripe img os W R s V k) (hN : begun s.hist = N)
    (h1 : P₀ → ∀ m, ev = [.room m true] → Maps b m ∧ ∀ q ∈ s.mapped, 8 * b + 8 * m ≤ q.1 ∨ q.1 + q.2 ≤ 8 * b)
    (h2 : ∀ p w, ev = [.look p (some w)] → w < 2 ^ 64) : ∃ e s', S.SStep img.code os hw s e s' ∧ S.Ledger.Tame e ∧
      ((∃ p, e = .drain k p) ∨ ∃ w, howOf os e = some (k, w)) ∧ Picks plan N b P₀ ev e := by
  by_cases hb : bufOf s k = []
  · rcases h.may E T O hroom hk hb with ⟨_, i, s', h3⟩ | ⟨_, t, h4, _, h5, h6, h7, h8⟩
    · exact ⟨_, s', h3, trivial, .inr ⟨_, rfl⟩, ⟨nofun, nofun⟩⟩
    · have call : ∀ r s', S.SStep img.code os hw s (.call k (t.reg .rax) t.args r []) s' →
          Picks plan N b P₀ ev (.call k (t.reg .rax) t.args r []) →
          ∃ e s', S.SStep img.code os hw s e s' ∧ S.Ledger.Tame e ∧
            ((∃ p, e = .drain k p) ∨ ∃ w, howOf os e = some (k, w)) ∧ Picks plan N b P₀ ev e := fun r s' h9 h10 =>
        ⟨_, s', h9, rfl, .inr ⟨_, rfl⟩, h10⟩
      generalize hn : t.reg .rax = n at h6 h7 h8 call
      generalize ha : t.args = args at h6 h7 h8 call
      generalize t.view s.mem = view at h6
      by_cases n3 : n = 3
      · subst n3
        cases hp : (os.spawn s.hist 3 args).isSome with
        | true =>
          obtain ⟨j, s', a1, a2⟩ := h7 hp
          refine call j s' a2 ⟨nofun, fun k' n' args' r' he => ?_⟩
          cases he
          refine ⟨nofun, fun _ => ⟨fun a3 => absurd a3 (Nat.ne_of_lt a1), fun a3 => ?_⟩, nofun, nofun, nofun⟩
          rw [P.starts, hN, a3] at hp
          cases hp
        | false =>
          obtain ⟨s', a2⟩ := h6 _ (P.refuses _ _ _ _) hp
          refine call _ s' a2 ⟨nofun, fun k' n' args' r' he => ?_⟩
          cases he
          exact ⟨nofun, fun _ => ⟨fun _ => by rw [← hN, ← P.starts _ args, hp], fun _ => rfl⟩, nofun, nofun, nofun⟩
      · have h6 := fun r a => h6 r a (by rw [P.spawns _ _ _ n3]; rfl)
        by_cases n2 : n = 2
        · subst n2
          by_cases a1 : P₀ ∧ ∃ m, ev = [.room m true] ∧ args.getD 0 0 = 8 * m
          · obtain ⟨a0, m, a1, a2⟩ := a1
            obtain ⟨a3, a6⟩ := h1 a0 m a1
            obtain ⟨s', a4⟩ := h6 _ (P.maps s.hist args view s.mapped b m a2 a3 a6)
            refine call _ s' a4 ⟨nofun, fun k' n' args' r' he => ?_⟩
            cases he
            exact ⟨fun _ => ⟨fun _ _ _ _ => rfl, fun a5 => (by subst a1; cases a5)⟩, nofun, nofun, nofun, nofun⟩
          · obtain ⟨s', a4⟩ := h6 _ (P.empty s.hist args view s.mapped)
            refine call _ s' a4 ⟨nofun, fun k' n' args' r' he => ?_⟩
            cases he
            exact ⟨fun _ => ⟨fun a0 m a6 a7 => absurd ⟨a0, m, a6, a7⟩ a1, fun _ => rfl⟩, nofun, nofun, nofun, nofun⟩
        · by_cases n9 : n = 9
          · subst n9
            by_cases a0 : args.getD 2 0 = 0
            · obtain ⟨r, a1⟩ := O.total s.hist 9 args view s.mapped
              obtain ⟨s', a4⟩ := h6 _ a1
              refine call _ s' a4 ⟨nofun, fun k' n' args' r' he => ?_⟩
              cases he
              exact ⟨nofun, nofun, fun _ a5 => absurd a0 a5, nofun, nofun⟩
            · by_cases a1 : ∃ p, ev = [.look p none]
              · obtain ⟨s', a2⟩ := h8 (P.looks args a0)
                exact ⟨_, s', a2, trivial, .inr ⟨_, rfl⟩, ⟨fun _ _ => a1, nofun⟩⟩
              · by_cases a2 : ∃ p w, ev = [.look p (some w)]
                · obtain ⟨p, w, a2⟩ := a2
                  obtain ⟨s', a4⟩ := h6 _ (P.hears s.hist args view s.mapped w (h2 p w a2) a0)
                  refine call _ s' a4 ⟨nofun, fun k' n' args' r' he => ?_⟩
                  cases he
                  exact ⟨nofun, nofun, fun _ _ => ⟨fun p' w' a5 => by subst a2; cases a5; rfl, fun p a5 => a1 ⟨p, a5⟩⟩,
                    nofun, nofun⟩
                · obtain ⟨s', a4⟩ := h6 _ (P.hears s.hist args view s.mapped 0 (Nat.two_pow_pos 64) a0)
                  refine call _ s' a4 ⟨nofun, fun k' n' args' r' he => ?_⟩
                  cases he
                  exact ⟨nofun, nofun, fun _ _ => ⟨fun p' w' a5 => absurd ⟨p', w', a5⟩ a2, fun p a5 => a1 ⟨p, a5⟩⟩,
                    nofun, nofun⟩
          · by_cases n10 : n = 10
            · subst n10
              obtain ⟨s', a4⟩ := h6 _ (P.gives s.hist args view s.mapped)
              refine call _ s' a4 ⟨nofun, fun k' n' args' r' he => ?_⟩
              cases he
              exact ⟨nofun, nofun, nofun, fun _ => rfl, nofun⟩
            · by_cases n13 : n = commitCall
              · subst n13
                obtain ⟨s', a4⟩ := h6 _ (P.asked s.hist args view s.mapped (grants ev))
                refine call _ s' a4 ⟨nofun, fun k' n' args' r' he => ?_⟩
                cases he
                refine ⟨nofun, nofun, nofun, nofun, fun _ => ?_⟩
                cases grants ev with
                | true => exact iff_of_true rfl rfl
                | false => exact iff_of_false nofun nofun
              · obtain ⟨r, a1⟩ := O.total s.hist n args view s.mapped
                obtain ⟨s', a4⟩ := h6 _ a1
                refine call _ s' a4 ⟨nofun, fun k' n' args' r' he => ?_⟩
                cases he
                exact ⟨fun h => absurd h n2, fun h => absurd h n3, fun h => absurd h n9, fun h => absurd h n10,
                  fun h => absurd h n13⟩
  · obtain ⟨t, h3, _⟩ := hk.1
    rw [S.Ledger.bufOf_some h3] at hb
    obtain ⟨p, rest, h4⟩ := List.exists_cons_of_ne_nil hb
    exact ⟨_, _, .drain h3 h4, trivial, .inl ⟨p, rfl⟩, ⟨nofun, nofun⟩⟩

end Gabbro.Core.Lang.M0a.OnS.Forward
