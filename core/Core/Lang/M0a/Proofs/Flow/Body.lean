module

public import Core.Lang.M0a.Proofs.Flow.Homes

/-
  The translation of a block in order reads only written registers, one lemma a form; so an accepted text writes every
  register before it reads it.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {vs : Homes} {L : List Cell}

theorem testMore_fed {r : Nat} {k : KCode} (hr : (false, r) ∈ L) (hk : k.Fed L) : ∀ {cs : List Cmp},
    (∀ d ∈ cs, (d.low vs).Fed L) → (testMore vs r k cs).Fed L
  | [], _ => hk
  | c :: _, h => ⟨hr, ⟨h c List.mem_cons_self, trivial⟩,
      testMore_fed hr hk fun d hd => h d (List.mem_cons_of_mem _ hd)⟩

theorem test_fed {c : Cond} {n : Nat} {k : KCode} (hc : ∀ d ∈ c.all, (d.low vs).Fed L)
    (hk : k.Fed ((false, n) :: L)) : (c.test vs n k).Fed L :=
  ⟨hc _ List.mem_cons_self, testMore_fed List.mem_cons_self hk fun d hd =>
    (hc d (List.mem_cons_of_mem _ hd)).mono (List.subset_cons_self _ _)⟩

theorem assert_fed {n : Nat} {k : KCode} (hk : k.Fed ((false, n) :: L)) :
    (KCode.atom (.assert n) k).Fed ((false, n) :: L) :=
  ⟨List.cons_subset.mpr ⟨List.mem_cons_self, List.nil_subset _⟩, hk⟩

theorem assertAll_fed {k : KCode} (hk : k.Fed L) : ∀ {cs : List Cond} {n : Nat} {M : List Cell}, L ⊆ M →
    (∀ c ∈ cs, ∀ d ∈ c.all, (d.low vs).Fed L) → (assertAll vs n cs k).Fed M
  | [], _, _, hs, _ => hk.mono hs
  | c :: _, _, _, hs, h => test_fed (fun d hd => (h c List.mem_cons_self d hd).mono hs) (assert_fed
      (assertAll_fed hk (List.subset_cons_of_subset _ hs) fun c hc => h c (List.mem_cons_of_mem _ hc)))

theorem measureStart_fed {m : Num} {x : Nat} {k : KCode} (hm : (m.low vs).Fed L)
    (hk : ∀ M, L ⊆ M → (false, x) ∈ M → (m.measure.2.isSome → (false, x + 1) ∈ M) → k.Fed M) :
    (measureStart vs m x k).Fed L := by
  obtain ⟨h1, h2⟩ := measure_fed hm
  refine ⟨h1, ?_⟩
  cases hb : m.measure.2 with
  | none =>
    rw [hb] at hk
    exact hk _ (List.subset_cons_self _ _) List.mem_cons_self fun h => by cases h
  | some b =>
    exact ⟨(h2 b hb).mono (List.subset_cons_self _ _), hk _ (List.subset_cons_of_subset _ (List.subset_cons_self _ _))
      (List.mem_cons_of_mem _ List.mem_cons_self) fun _ => List.mem_cons_self⟩

theorem measureEnd_fed {m : Num} {x n : Nat} {k : KCode} (hm : (m.low vs).Fed L) (hx : (false, x) ∈ L)
    (hy : m.measure.2.isSome → (false, x + 1) ∈ L) (hk : k.Fed L) : (measureEnd vs m x n k).Fed L := by
  obtain ⟨h1, h2⟩ := measure_fed hm
  rw [measureEnd]
  cases hb : m.measure.2 with
  | none => exact ⟨h1.bin (.reg hx), assert_fed (hk.mono (List.subset_cons_self _ _))⟩
  | some b =>
    rw [hb] at hy
    have h2 := h2 b hb
    have hs := List.subset_cons_self (false, n) L
    exact ⟨(h1.bin h2).isZero, assert_fed ⟨((h1.bin h2).bin (KExpr.Fed.bin (.reg hx) (.reg (hy rfl)))).mono hs,
      assert_fed (hk.mono (List.subset_cons_of_subset _ hs))⟩⟩

theorem looks_fed {i p n : Nat} {k : KCode} (hp : (false, p) ∈ L)
    (hk : k.Fed ((false, n + 2) :: (false, n + 1) :: (false, n) :: L)) : (looks i p n k).Fed L := by
  refine ⟨KExpr.Fed.lit, KExpr.Fed.lit, KExpr.Fed.lit, List.mem_cons_self, ⟨?_, List.nil_subset _, ?_, ?_, trivial⟩, hk⟩
  · exact List.cons_subset.mpr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)),
      List.nil_subset _⟩
  · exact KExpr.Fed.bin (.reg (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self)))) .lit
  · exact KExpr.Fed.bin (KExpr.Fed.isZero (.reg (List.mem_cons_of_mem _ List.mem_cons_self)))
      (KExpr.Fed.bin .lit (.reg List.mem_cons_self))

/-- The registers of all variables are written, and the handles of the locks. -/
def Homes.Ready (num : Numbers) (vs : Homes) (L : List Cell) : Prop := vs.In L ∧ ∀ l ∈ num.locks, (true, l) ∈ L

theorem Homes.Ready.mono {num : Numbers} {M : List Cell} (h : vs.Ready num L) (hs : L ⊆ M) : vs.Ready num M :=
  ⟨h.1.mono hs, fun l hl => hs (h.2 l hl)⟩

theorem Homes.Ready.cons {num : Numbers} {v : Name × Home} (h : vs.Ready num L) (hv : v.2.cells ⊆ L) :
    Homes.Ready num (v :: vs) L := ⟨h.1.cons hv, h.2⟩

/-- What the check of a block gives for its lines: they are fed, and at every end the variables from before are left. -/
def Lowers (num : Numbers) (b : Body) (vs : Homes) (ws : List Place) : Prop :=
  (∀ n L, vs.Ready num L → (b.low num vs n).1.Fed L) ∧ ∀ w ∈ ws, ∃ us, Matches w.vars (us ++ vs)

theorem ends_cons {v : Name × Home} {ws : List Place} (h : ∀ w ∈ ws, ∃ us, Matches w.vars (us ++ v :: vs)) :
    ∀ w ∈ ws, ∃ us, Matches w.vars (us ++ vs) := fun w hw => by
  obtain ⟨us, h⟩ := h w hw
  exact ⟨us ++ [v], by rwa [List.append_assoc, List.singleton_append]⟩

theorem mapM_ok {α β : Type} {f : α → Res β} : ∀ {l : List α} {r : List β}, l.mapM f = .ok r →
    ∀ y ∈ r, ∃ x ∈ l, f x = .ok y
  | [], r, h, y, hy => by
    rw [List.mapM_nil] at h
    cases h
    cases hy
  | a :: l, r, h, y, hy => by
    rw [List.mapM_cons] at h
    obtain ⟨b, h1, h⟩ := bind_ok h
    obtain ⟨bs, h2, h⟩ := bind_ok h
    cases h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨a, List.mem_cons_self, h1⟩
    · obtain ⟨x, hx, he⟩ := mapM_ok h2 y hy
      exact ⟨x, List.mem_cons_of_mem _ hx, he⟩

/-- The ways out of a block, left. -/
theorem leave_all {ws ws' : List Place} {n : Nat} (hn : n = vs.length)
    (h : ∀ w ∈ ws, ∃ us, Matches w.vars (us ++ vs)) (hl : ws.mapM (Place.leave n) = .ok ws') :
    ∀ w ∈ ws', Matches w.vars vs := fun w hw => by
  obtain ⟨x, hx, he⟩ := mapM_ok hl w hw
  obtain ⟨us, h⟩ := h x hx
  exact h.leave hn he

theorem merge_ok {p m : Place} {ws : List Place} (hm : Matches p.vars vs) (h : merge p ws = .ok m) :
    Matches m.vars vs := by
  obtain ⟨_, _, h⟩ := bind_ok h
  cases h
  exact hm.renumber _

theorem none_left {ws : List Place} (h : ∀ w ∈ ws, Matches w.vars vs) : ∀ w ∈ ws, ∃ us, Matches w.vars (us ++ vs) :=
  fun w hw => ⟨[], h w hw⟩

theorem isDone_eq : ∀ {b : Body}, b.isDone = true → b = .done
  | .done, _ => rfl

end Gabbro.Core.Lang.M0a
