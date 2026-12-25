module

public import Core.Lang.M0a.Proofs.Image.Cast.Back.Goes
public import Core.Lang.M0a.Proofs.Image.Cast.Back.Turn

/-
  The run of machine A that goes with a run of machine S up to a step (`Meet`): what it exchanged, marked and asked, and
  that the contexts it started are those the threads of S run, each ended where its thread has. It may go ahead of S
  along
  lines no instruction shows (`Meet.ahead`), and it goes on where a thread steps (`Meet.turn`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (How Sites Sight Few)

/-- The threads that are new behind the step, for the contexts `st` that it starts. -/
theorem Cast.Turn.news {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {s s' : S.SState} {e : S.SEv}
    {γ γ' : Nat → Tale} {k : Nat} {o : How} {μ ν : Sight} {t t' : S.Thread} {st : List Nat} (O : Z.Ok img os hw Q)
    (hf : Few s) (h : Z.Turn img os hw Q s e s' γ γ' k o μ ν t t') (h1 : (γ' k).kids = (γ k).kids ++ st) :
    (st ≠ [] → (γ k).ctx = 0) ∧ (∀ c ∈ st, ∃ j u, s'.threads j = some u ∧ (γ' j).ctx = c) ∧
      ∀ j u, s.threads j = none → s'.threads j = some u → ∃ c, st = [c] ∧ c ≠ 0 ∧ c ∉ (γ k).kids ∧ (γ k).ctx = 0 ∧
        Z.mem c ∧ u.done = false ∧ u.entry = (Z.entry c, 0) ∧ γ' j = Z.start c ∧
          ∀ j' u', s.threads j' = none → s'.threads j' = some u' → j' = j := by
  rcases h.kids O hf with ⟨h2, h3⟩ | ⟨c, j, u, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  · cases List.append_right_eq_self.mp (h1.symm.trans h2)
    exact ⟨fun h => absurd rfl h, fun _ hc => absurd hc List.not_mem_nil, fun j u h4 h5 =>
      nomatch (h3 j h4).symm.trans h5⟩
  · cases List.append_cancel_left (h1.symm.trans h2)
    refine ⟨fun _ => h3, fun d hd => ?_, fun j' u' a1 a2 => ?_⟩
    · cases List.mem_singleton.mp hd
      exact ⟨j, u, h8, by rw [h11]; rfl⟩
    · have one : ∀ j' u', s.threads j' = none → s'.threads j' = some u' → j' = j := fun j' u' a1 a2 =>
        Classical.byContradiction fun hj => by cases (h12 j' hj a1).symm.trans a2
      cases one j' u' a1 a2
      cases h8.symm.trans a2
      exact ⟨c, rfl, h4, h5, h3, h6, h9, h10, h11, one⟩

namespace ByA

/-- The run of A along `es` to `a` goes with the run `tr` of S up to step `n`, whose state is `s`, and where the threads
    told `γ`; it came to where S asks before each ask before step `N`. -/
structure Meet (Z : Cast) (img : S.SImage) (G : Rig) (code : Code) (decl : Decl) (hw : Hw) (ρ : Nat → Reg) (t : Reg)
    (W : List Nat) (P : Nat → Nat) (a₀ : CSys) (tr : S.STrace) (n N : Nat) (γ : Nat → Tale) (s : S.SState) (w : CSys)
    (X : Ctx → List Exchange) (L : Ctx → Mid) (σ : Shelf) (es : List (Option CEv)) (a : CSys) : Prop where
  since : Since code decl hw a₀ X (S.exchangesAll img (tr.take n)) (sMarksOf img (tr.take n)) es a
  stage : Stage G code decl hw ρ t W P w X L σ a
  asks : ∀ i < N, ∀ c q, sAsks img tr i c q → ∃ es₁, es₁ <+: es ∧
    aExchangesAll (emitted CEv.emit es₁) = S.exchangesAll img (tr.take i) ∧
      answersIn (S.exchangesAll img (tr.take i)) c q < asksOpen (emitted CEv.emit es₁) c q
  mem : ∀ k u, s.threads k = some u → Z.mem (γ k).ctx ∧ img.decl.ctxOf u.entry = some (γ k).ctx
  begun : ∀ k u, s.threads k = some u → a.ref.started (γ k).ctx = true
  over : ∀ k u, s.threads k = some u → u.done = (L (γ k).ctx).over
  one : ∀ j k u v, s.threads j = some u → s.threads k = some v → (γ j).ctx = (γ k).ctx → j = k
  each : ∀ c, a.ref.started c = true → ∃ k u, s.threads k = some u ∧ (γ k).ctx = c
  kids : ∀ k u, s.threads k = some u → (γ k).ctx = 0 → ∀ c, a.ref.started c = true ↔ c = 0 ∨ c ∈ (γ k).kids

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hs : S.SHw} {Q : Sites} {G : Rig} {code : Code} {decl : Decl}
  {hw : Hw}
  {ρ : Nat → Reg} {t : Reg} {W : List Nat} {P : Nat → Nat} {w a a₀ b : CSys} {X : Ctx → List Exchange} {L : Ctx → Mid}
  {σ σ' : Shelf} {E : Shelf → Prop} {μ ν : Sight} {o : How} {γ γ' : Nat → Tale} {tr : S.STrace} {n N k c d : Nat}
  {s s' : S.SState}
  {es : List (Option CEv)} {v : Mid} {e : S.SEv} {T T' : S.Thread} {sh : List Shown} {mk : List (Nat × Nat)}
  {st : List Nat}
  {ev : List Exchange}

/-- The contexts started behind the exchanges `ev`. -/
theorem Stage.starts (h : Stage G code decl hw ρ t W P w X L σ a)
    (h' : Stage G code decl hw ρ t W P w (upd X d (X d ++ ev)) (upd L d v) σ' b)
    (c : Ctx) : b.ref.started c = true ↔ a.ref.started c = true ∨ c ∈ startsOf ev := by
  rw [h'.started, h.started, or_assoc]
  refine or_congr Iff.rfl ⟨fun ⟨x, hx⟩ => ?_, fun hx => ?_⟩
  · rw [upd] at hx
    split at hx
    · rw [startsOf_append] at hx
      exact (List.mem_append.mp hx).imp (fun h => ⟨d, h⟩) id
    · exact .inl ⟨x, hx⟩
  · rcases hx with hx | hx
    · exact starts_more hx
    · refine ⟨d, ?_⟩
      rw [upd_at, startsOf_append]
      exact List.mem_append_right _ hx

/-- **A goes ahead** along lines no instruction shows. -/
theorem Meet.ahead (hG : G.Ok code decl hw ρ t W) (hO : G.Once) (hP : Far W P) (hpw : hw.pageWords = 512)
    (M : Meet Z img G code decl hw ρ t W P a₀ tr n N γ s w X L σ es a) (hc : a.ref.started c = true)
    (hh : Relation.ReflTransGen Hush (L c) v) (hv : v.over = false) : ∃ X' σ' es' a', es <+: es' ∧
      σ'.left = σ.left ∧ Meet Z img G code decl hw ρ t W P a₀ tr n N γ s w X' (upd L c v) σ' es' a' := by
  obtain ⟨ev, h1, k1, h2⟩ := Stage.hushes hG hO hP hpw hh hv M.stage hc rfl
  obtain ⟨es', b, h3, h4, h5⟩ := M.since.comes h2 rfl fair_nil
  rw [List.append_nil, List.append_nil, upd_same] at h4
  have hst : ∀ c, b.ref.started c = true ↔ a.ref.started c = true := fun c => by
    rw [M.stage.starts h5, h1]
    exact or_iff_left List.not_mem_nil
  refine ⟨_, _, es', b, h3, k1.left, h4, h5, fun i hi c q h => ?_, M.mem, fun k u h => (hst _).mpr (M.begun k u h),
    fun k u h => ?_, M.one, fun c h => M.each c ((hst c).mp h), fun k u h h0 c => (hst c).trans (M.kids k u h h0 c)⟩
  · obtain ⟨es₁, h6, h7⟩ := M.asks i hi c q h
    exact ⟨es₁, h6.trans h3, h7⟩
  · rw [M.over k u h, upd]
    split
    · rename_i hk
      rw [hk, hv]
      exact hushes_over hh hv
    · rfl

/-- **A goes on where a thread steps**, as the lines of its context say; a context that is new is at its first line. -/
theorem Meet.turn (O : Z.Ok img os hs Q) (hG : G.Ok code decl hw ρ t W) (F : Z.Fits G)
    (M : Meet Z img G code decl hw ρ t W P a₀ tr n N γ s w X L σ es a) (hf : Few s)
    (hT : Z.Turn img os hs Q s e s' γ γ' k o μ ν T T')
    (h1 : S.exchangesAll img (tr.take (n + 1)) = S.exchangesAll img (tr.take n) ++ sh)
    (h2 : sMarksOf img (tr.take (n + 1)) =
      upd (sMarksOf img (tr.take n)) (γ k).ctx (sMarksOf img (tr.take n) (γ k).ctx ++ mk))
    (h3 : Follows G code decl hw ρ t W P w X L (γ k).ctx a sh mk st v E) (h4 : v.over = true ↔ o = .gone)
    (h5 : (γ' k).ctx = (γ k).ctx) (h6 : (γ' k).kids = (γ k).kids ++ st) : ∃ X' σ' es' a', es <+: es' ∧ E σ' ∧
      Meet Z img G code decl hw ρ t W P a₀ tr (n + 1) N γ' s' w X' (upd L (γ k).ctx v) σ' es' a' ∧
        ∀ j u, s.threads j = none → s'.threads j = some u → upd L (γ k).ctx v (γ' j).ctx = (γ' j).line ∧
          γ' j = Z.start (γ' j).ctx := by
  obtain ⟨ev, τ, a1, a2, a0, a3⟩ := h3
  obtain ⟨es', b, b1, b2, b3⟩ := M.since.comes a3 rfl a2
  obtain ⟨n1, n2, n3⟩ := hT.news O hf h6
  have old := hT.stepped.before
  have hst : ∀ c, b.ref.started c = true ↔ a.ref.started c = true ∨ c ∈ st := fun c => by
    rw [M.stage.starts b3, a1]
  -- a thread behind the step is an old one or a new one
  have which : ∀ {j u}, s'.threads j = some u → (∃ u', s.threads j = some u' ∧ u.entry = u'.entry ∧
      (γ' j).ctx = (γ j).ctx) ∨ s.threads j = none := fun {j u} h => by
    by_cases hj : j = k
    · subst hj
      cases h.symm.trans hT.stepped.behind
      exact .inl ⟨T, old, hT.entry, h5⟩
    · cases h' : s.threads j with
      | none => exact .inr rfl
      | some u' =>
        obtain ⟨h7, h8⟩ := hT.others j hj u' h'
        cases h.symm.trans h7
        exact .inl ⟨u, rfl, rfl, by rw [h8]⟩
  have fresh : ∀ {c}, c ≠ 0 → c ∉ (γ k).kids → (γ k).ctx = 0 → a.ref.started c = false := fun h7 h8 h9 =>
    Bool.eq_false_iff.mpr fun h => ((M.kids k T old h9 _).mp h).elim h7 h8
  have first : ∀ {j u}, s.threads j = none → s'.threads j = some u → ∃ c, γ' j = Z.start c ∧ c ≠ 0 ∧ c ∈ st ∧
      a.ref.started c = false ∧ upd L (γ k).ctx v c = Mid.first (Z.tree c) (Z.regs c) ∧ Z.mem c ∧ u.done = false ∧
        u.entry = (Z.entry c, 0) ∧ ∀ j' u', s.threads j' = none → s'.threads j' = some u' → j' = j := by
    intro j u h h'
    obtain ⟨c, rfl, c1, c2, c3, c4, c5, c6, c7, c8⟩ := n3 j u h h'
    refine ⟨c, c7, c1, .head _, fresh c1 c2 c3, ?_, c4, c5, c6, c8⟩
    rw [show upd L (γ k).ctx v c = L c from if_neg (c3 ▸ c1), M.stage.scene.first c (.inl (fresh c1 c2 c3)), F.tree,
        F.gifts]
  refine ⟨_, _, es', b, b1, a0, ⟨by rw [h1, h2]; exact b2, b3, fun i hi c q h => ?_, fun j u h => ?_, fun j u h => ?_,
    fun j u h => ?_, fun i j u u' h h' hc => ?_, fun c h => ?_, fun j u h h0 c => ?_⟩, fun j u h h' => ?_⟩
  · obtain ⟨es₁, h6, h7⟩ := M.asks i hi c q h
    exact ⟨es₁, h6.trans b1, h7⟩
  · rcases which h with ⟨u', c1, c2, c3⟩ | h'
    · rw [c2, c3]
      exact M.mem j u' c1
    · obtain ⟨c, c1, c2, _, _, _, c3, _, c4, _⟩ := first h' h
      rw [c1, c4]
      exact ⟨c3, O.context c c3 c2⟩
  · rw [hst]
    rcases which h with ⟨u', c1, c2, c3⟩ | h'
    · rw [c3]
      exact .inl (M.begun j u' c1)
    · obtain ⟨c, c1, _, c2, _⟩ := first h' h
      rw [c1]
      exact .inr c2
  · by_cases hj : j = k
    · subst hj
      cases h.symm.trans hT.stepped.behind
      rw [h5, upd_at]
      exact Bool.eq_iff_iff.mpr (hT.done.trans h4.symm)
    · cases h' : s.threads j with
      | some u' =>
        obtain ⟨h7, h8⟩ := hT.others j hj u' h'
        cases h.symm.trans h7
        rw [h8, upd, if_neg fun hc => hj (M.one j k u T h' old hc)]
        exact M.over j u h'
      | none =>
        obtain ⟨c, c1, _, _, _, c2, _, c3, _⟩ := first h' h
        rw [c1, c3]
        exact (congrArg Mid.over c2).symm
  · rcases which h with ⟨v₁, c1, _, c3⟩ | h1 <;> rcases which h' with ⟨v₂, d1, _, d3⟩ | h2
    · rw [c3, d3] at hc
      exact M.one i j v₁ v₂ c1 d1 hc
    · obtain ⟨c, d1, _, _, d2, _⟩ := first h2 h'
      rw [c3, d1] at hc
      have := M.begun i v₁ c1
      rw [hc] at this
      cases d2.symm.trans this
    · obtain ⟨c, c1, _, _, c2, _⟩ := first h1 h
      rw [d3, c1] at hc
      have := M.begun j v₂ d1
      rw [← hc] at this
      cases c2.symm.trans this
    · obtain ⟨_, _, _, _, _, _, _, _, _, c9⟩ := first h2 h'
      exact c9 i u h1 h
  · rcases (hst c).mp h with h | h
    · obtain ⟨j, u, c1, c2⟩ := M.each c h
      by_cases hj : j = k
      · subst hj
        exact ⟨j, T', hT.stepped.behind, h5.trans c2⟩
      · obtain ⟨c3, c4⟩ := hT.others j hj u c1
        exact ⟨j, u, c3, by rw [c4, c2]⟩
    · exact n2 c h
  · rw [hst]
    rcases which h with ⟨u', c1, _, c3⟩ | h'
    · rw [c3] at h0
      rw [M.kids j u' c1 h0 c, or_assoc]
      by_cases hj : j = k
      · subst hj
        rw [h6, List.mem_append]
      · have h7 : st = [] := Classical.byContradiction fun h7 => hj (M.one j k u' T c1 old (h0.trans (n1 h7).symm))
        rw [(hT.others j hj u' c1).2, h7]
        exact or_congr Iff.rfl (or_iff_left List.not_mem_nil)
    · obtain ⟨c, c1, c2, _⟩ := first h' h
      rw [c1] at h0
      exact absurd h0 c2
  · obtain ⟨c, c1, _, _, _, c2, _⟩ := first h h'
    rw [c1]
    exact ⟨c2, rfl⟩

end ByA

end Gabbro.Core.Lang.M0a.OnS
