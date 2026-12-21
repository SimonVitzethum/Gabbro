module

public import Core.Trusted.Proofs.AB.Runtime.Mca
public import Core.Trusted.Proofs.AB.Run.Between

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- A context holding a handle is among the contexts that ever held one: `capCtxs` grows by
    allocation, grant, share and forced exit, and no step removes from it. -/
theorem mem_capCtxs_of_held {dom : Ctx → Domain} {run : Run}
    (hres : ∀ snap : Snap, Step.restore snap ∉ run) :
    ∀ n, n ≤ run.length → ∀ (c : Ctx) (x : Cap),
      x ∈ ((State.empty dom dR).after (run.take n)).held c →
      c ∈ ((State.empty dom dR).after (run.take n)).capCtxs := by
  intro n
  induction n with
  | zero =>
    intro _ c x hx
    cases hx
  | succ n ih =>
    intro hn c x hx
    have hnl : n < run.length := by omega
    rw [after_succ _ run hnl] at hx ⊢
    revert hx
    generalize hgenx : run[n] = st
    intro hx
    cases st with
    | restore snap =>
      exact (hres snap (by rw [← hgenx]; exact List.getElem_mem hnl)).elim
    | alloc c₀ _ _ _ _ _ _ _ _ _ =>
      by_cases hc : c = c₀
      · subst hc
        exact List.Mem.head _
      · simp only [Step.apply, upd, if_neg hc] at hx ⊢
        exact List.Mem.tail _ (ih (by omega) c x hx)
    | grant c₀ d _ _ _ =>
      by_cases hd : c = d
      · subst hd
        exact List.Mem.head _
      · by_cases hc : c = c₀
        · subst hc
          exact List.Mem.tail _ (List.Mem.head _)
        · simp only [Step.apply, upd, if_neg hd, if_neg hc] at hx ⊢
          exact List.Mem.tail _ (List.Mem.tail _ (ih (by omega) c x hx))
    | share c₀ d _ _ =>
      by_cases hd : c = d
      · subst hd
        exact List.Mem.head _
      · by_cases hc : c = c₀
        · subst hc
          exact List.Mem.tail _ (List.Mem.head _)
        · simp only [Step.apply, upd, if_neg hd] at hx ⊢
          exact List.Mem.tail _ (List.Mem.tail _ (ih (by omega) c x hx))
    | preempt c₀ c' _ =>
      by_cases hc : c = c₀
      · subst hc
        exact List.Mem.head _
      · by_cases hc' : c = c'
        · subst hc'
          simp only [Step.apply, upd, ↓reduceIte] at hx
          cases hx
        · simp only [Step.apply, upd, if_neg hc, if_neg hc'] at hx ⊢
          exact List.Mem.tail _ (List.Mem.tail _ (ih (by omega) c x hx))
    | free c₀ _ _ _ | quarantine c₀ _ _ | revoke c₀ _ _ =>
      by_cases hc : c = c₀
      · subst hc
        simp only [Step.apply, upd, ↓reduceIte] at hx ⊢
        exact ih (by omega) c x (List.mem_filter.mp hx).1
      · simp only [Step.apply, upd, if_neg hc] at hx ⊢
        exact ih (by omega) c x hx
    | protect c₀ _ _ =>
      by_cases hc : c = c₀
      · subst hc
        simp only [Step.apply, upd, ↓reduceIte] at hx ⊢
        obtain ⟨y, hy, _⟩ := List.mem_map.mp hx
        exact ih (by omega) c y hy
      · simp only [Step.apply, upd, if_neg hc] at hx ⊢
        exact ih (by omega) c x hx
    | endCtx c₀ _ | switchDomain c₀ _ _ =>
      by_cases hc : c = c₀
      · subst hc
        simp only [Step.apply, upd, ↓reduceIte] at hx
        cases hx
      · simp only [Step.apply, upd, if_neg hc] at hx ⊢
        exact ih (by omega) c x hx
    | crash =>
      simp only [Step.apply] at hx
      cases hx
    | allocFresh c₀ _ _ _ _ _ _ _ _ _ _ =>
      by_cases hc : c = c₀
      · subst hc
        exact List.Mem.head _
      · simp only [Step.apply, upd, if_neg hc] at hx ⊢
        exact List.Mem.tail _ (ih (by omega) c x hx)
    | resetDev d =>
      by_cases hc : c = d
      · subst hc
        simp only [Step.apply, upd, ↓reduceIte] at hx
        cases hx
      · simp only [Step.apply, upd, if_neg hc] at hx ⊢
        exact ih (by omega) c x hx
    | crashWarm =>
      simp only [Step.apply] at hx
      cases hx
    | _ =>
      exact ih (by omega) c x hx

/-- A device translation cache entry still present after the first `n` steps was seeded by the
ending or losing step at its index (whose cell it names, for the context that held the handle),
and no flush of its window and no crash came since. -/
theorem devCache_mem_revoke {dom : Ctx → Domain} {run : Run}
    (hres : ∀ snap : Snap, Step.restore snap ∉ run) :
    ∀ n, n ≤ run.length → ∀ (c0 : Ctx) (l : Loc) (g sz : Nat),
      (c0, l, g, sz) ∈ ((State.empty dom dR).after (run.take n)).devCache →
      ∃ (r : Nat) (hrlen : r < run.length) (c' : Ctx) (via' : Cap) (cell : Cell), r < n ∧
        ((∃ shp, run[r] = .revoke c' via' shp) ∨ (∃ d shp, run[r] = .free c' via' d shp) ∨
          (∃ shp, run[r] = .quarantine c' via' shp) ∨ (∃ d a shp, run[r] = .grant c0 d via' a shp) ∨
          (∃ shp, run[r] = .endCtx c0 shp) ∨ (∃ d shp, run[r] = .switchDomain c0 d shp)) ∧
        via'.loc = l ∧ via'.gen = g ∧
        (((State.empty dom dR).after (run.take r)).cells l) = some cell ∧ cell.gen = g ∧
        cell.size = sz ∧ c0 ∈ ((State.empty dom dR).after (run.take r)).capCtxs ∧
        (∃ x ∈ ((State.empty dom dR).after (run.take r)).held c0, x.loc = via'.loc ∧ x.gen = via'.gen) ∧
        (∀ f, r < f → f < n → ∀ (hf : f < run.length), run[f] ≠ .flushDev c0 l g) ∧
        ∀ k, r < k → k < n → ∀ (hk : k < run.length), run[k] ≠ .crash := by
  intro n
  induction n with
  | zero =>
    intro _ c0 l g sz h
    cases h
  | succ n ih =>
    intro hn c0 l g sz h
    have hnl : n < run.length := by omega
    rw [after_succ _ run hnl] at h
    revert h
    generalize hgenx : run[n] = st
    intro h
    cases st with
    | revoke c' via' _shp | free c' via' _ _ | quarantine c' via' _shp =>
      cases hcell : ((State.empty dom dR).after (run.take n)).cells via'.loc with
      | none =>
        change (c0, l, g, sz) ∈ (match ((State.empty dom dR).after (run.take n)).cells via'.loc with
          | some cell => if cell.gen = via'.gen then
              ((State.empty dom dR).after (run.take n)).staleEntries via' cell.size ++
                ((State.empty dom dR).after (run.take n)).devCache
            else ((State.empty dom dR).after (run.take n)).devCache
          | none => ((State.empty dom dR).after (run.take n)).devCache) at h
        rw [hcell] at h
        obtain ⟨r, hrlen, ce, via0, cell0, hr, hstep, hloc, hgen0, hcell0, hgen00, hsz0, hcap0,
          hheld0, hfree, hnocr0⟩ := ih (by omega) c0 l g sz h
        refine ⟨r, hrlen, ce, via0, cell0, by omega, hstep, hloc, hgen0, hcell0, hgen00, hsz0, hcap0,
          hheld0, ?_, ?_⟩
        · intro f hf1 hf2 _ hcon
          by_cases hf3 : f < n
          · exact hfree f hf1 hf3 (by omega) hcon
          · have hfn : f = n := by omega
            subst hfn
            rw [hgenx] at hcon
            cases hcon
        · intro k hk1 hk2 _ hkcon
          by_cases hk3 : k < n
          · exact hnocr0 k hk1 hk3 (by omega) hkcon
          · have hkn : k = n := by omega
            subst hkn
            rw [hgenx] at hkcon
            cases hkcon
      | some cell =>
        by_cases hgen : cell.gen = via'.gen
        · change (c0, l, g, sz) ∈ (match ((State.empty dom dR).after (run.take n)).cells via'.loc with
            | some cell => if cell.gen = via'.gen then
                ((State.empty dom dR).after (run.take n)).staleEntries via' cell.size ++
                  ((State.empty dom dR).after (run.take n)).devCache
              else ((State.empty dom dR).after (run.take n)).devCache
            | none => ((State.empty dom dR).after (run.take n)).devCache) at h
          rw [hcell] at h
          simp only [hgen, ↓reduceIte] at h
          simp only [State.staleEntries] at h
          rcases List.mem_append.mp h with hhead | htail
          · obtain ⟨d, hdmem, hd⟩ := List.mem_filterMap.mp hhead
            by_cases hheld : (((State.empty dom dR).after (run.take n)).held d).any
                (fun x => x.loc == via'.loc && x.gen == via'.gen) = true
            · simp only [hheld, ↓reduceIte] at hd
              injection hd with hd'
              simp only [Prod.mk.injEq] at hd'
              obtain ⟨rfl, hloc', hgen', hsz'⟩ := hd'
              rw [hloc'] at hcell
              obtain ⟨x, hxmem, hx⟩ := List.any_eq_true.mp hheld
              refine ⟨n, by omega, c', via', cell, Nat.lt_succ_self n, ?_, hloc', hgen', hcell,
                hgen.trans hgen', hsz', hdmem,
                ⟨x, hxmem, beq_iff_eq.mp (Eq.mp (Bool.and_eq_true _ _) hx).1,
                  beq_iff_eq.mp (Eq.mp (Bool.and_eq_true _ _) hx).2⟩,
                fun f hf1 hf2 _ _ => by omega, fun k hk1 hk2 _ _ => by omega⟩
              first
                | exact Or.inl ⟨_, hgenx⟩
                | exact Or.inr (Or.inl ⟨_, _, hgenx⟩)
                | exact Or.inr (Or.inr (Or.inl ⟨_, hgenx⟩))
            · simp only [hheld, ↓reduceIte] at hd
              cases hd
          · obtain ⟨r, hrlen, ce, via0, cell0, hr, hstep, hloc, hgen0, hcell0, hgen00, hsz0, hcap0,
              hheld0, hfree, hnocr0⟩ := ih (by omega) c0 l g sz htail
            refine ⟨r, hrlen, ce, via0, cell0, by omega, hstep, hloc, hgen0, hcell0, hgen00, hsz0,
              hcap0, hheld0, ?_, ?_⟩
            · intro f hf1 hf2 _ hcon
              by_cases hf3 : f < n
              · exact hfree f hf1 hf3 (by omega) hcon
              · have hfn : f = n := by omega
                subst hfn
                rw [hgenx] at hcon
                cases hcon
            · intro k hk1 hk2 _ hkcon
              by_cases hk3 : k < n
              · exact hnocr0 k hk1 hk3 (by omega) hkcon
              · have hkn : k = n := by omega
                subst hkn
                rw [hgenx] at hkcon
                cases hkcon
        · change (c0, l, g, sz) ∈ (match ((State.empty dom dR).after (run.take n)).cells via'.loc with
            | some cell => if cell.gen = via'.gen then
                ((State.empty dom dR).after (run.take n)).staleEntries via' cell.size ++
                  ((State.empty dom dR).after (run.take n)).devCache
              else ((State.empty dom dR).after (run.take n)).devCache
            | none => ((State.empty dom dR).after (run.take n)).devCache) at h
          rw [hcell] at h
          simp only [hgen, ↓reduceIte] at h
          obtain ⟨r, hrlen, ce, via0, cell0, hr, hstep, hloc, hgen0, hcell0, hgen00, hsz0, hcap0,
            hheld0, hfree, hnocr0⟩ := ih (by omega) c0 l g sz h
          refine ⟨r, hrlen, ce, via0, cell0, by omega, hstep, hloc, hgen0, hcell0, hgen00, hsz0,
            hcap0, hheld0, ?_, ?_⟩
          · intro f hf1 hf2 _ hcon
            by_cases hf3 : f < n
            · exact hfree f hf1 hf3 (by omega) hcon
            · have hfn : f = n := by omega
              subst hfn
              rw [hgenx] at hcon
              cases hcon
          · intro k hk1 hk2 _ hkcon
            by_cases hk3 : k < n
            · exact hnocr0 k hk1 hk3 (by omega) hkcon
            · have hkn : k = n := by omega
              subst hkn
              rw [hgenx] at hkcon
              cases hkcon
    | flushDev cf' loc' gen' =>
      change (c0, l, g, sz) ∈ (((State.empty dom dR).after (run.take n)).devCache.filter
        (fun e => !(e.1 = cf' ∧ e.2.1 = loc' ∧ e.2.2.1 = gen'))) at h
      rw [List.mem_filter] at h
      obtain ⟨hmem, hne⟩ := h
      obtain ⟨r, hrlen, ce, via0, cell0, hr, hstep, hloc, hgen0, hcell0, hgen00, hsz0, hcap0,
        hheld0, hfree, hnocr0⟩ := ih (by omega) c0 l g sz hmem
      refine ⟨r, hrlen, ce, via0, cell0, by omega, hstep, hloc, hgen0, hcell0, hgen00, hsz0, hcap0,
        hheld0, ?_, ?_⟩
      · intro f hf1 hf2 _ hcon
        by_cases hf3 : f < n
        · exact hfree f hf1 hf3 (by omega) hcon
        · have hfn : f = n := by omega
          subst hfn
          rw [hgenx] at hcon
          cases hcon
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hne
          exact hne ⟨by trivial, by trivial, by trivial⟩
      · intro k hk1 hk2 _ hkcon
        by_cases hk3 : k < n
        · exact hnocr0 k hk1 hk3 (by omega) hkcon
        · have hkn : k = n := by omega
          subst hkn
          rw [hgenx] at hkcon
          cases hkcon
    | crash =>
      change (c0, l, g, sz) ∈ ([] : List (Ctx × Loc × Nat × Nat)) at h
      cases h
    | resetDev d =>
      exact ih (by omega) c x hx

/-- A device translation cache entry still present after the first `n` steps was seeded by the
ending or losing step at its index (whose cell it names, for the context that held the handle),
and no flush of its window and no crash came since. -/
theorem devCache_mem_revoke {dom : Ctx → Domain} {run : Run}
    (hres : ∀ snap : Snap, Step.restore snap ∉ run) :
    ∀ n, n ≤ run.length → ∀ (c0 : Ctx) (l : Loc) (g sz : Nat),
      (c0, l, g, sz) ∈ ((State.empty dom dR).after (run.take n)).devCache →
      ∃ (r : Nat) (hrlen : r < run.length) (c' : Ctx) (via' : Cap) (cell : Cell), r < n ∧
        ((∃ shp, run[r] = .revoke c' via' shp) ∨ (∃ d shp, run[r] = .free c' via' d shp) ∨
          (∃ shp, run[r] = .quarantine c' via' shp) ∨ (∃ d a shp, run[r] = .grant c0 d via' a shp) ∨
          (∃ shp, run[r] = .endCtx c0 shp) ∨ (∃ d shp, run[r] = .switchDomain c0 d shp)) ∧
        via'.loc = l ∧ via'.gen = g ∧
        (((State.empty dom dR).after (run.take r)).cells l) = some cell ∧ cell.gen = g ∧
        cell.size = sz ∧ c0 ∈ ((State.empty dom dR).after (run.take r)).capCtxs ∧
        (∃ x ∈ ((State.empty dom dR).after (run.take r)).held c0, x.loc = via'.loc ∧ x.gen = via'.gen) ∧
        (∀ f, r < f → f < n → ∀ (hf : f < run.length), run[f] ≠ .flushDev c0 l g) ∧
        ∀ k, r < k → k < n → ∀ (hk : k < run.length), run[k] ≠ .crash := by
  intro n
  induction n with
  | zero =>
    intro _ c0 l g sz h
    cases h
  | succ n ih =>
    intro hn c0 l g sz h
    have hnl : n < run.length := by omega
    rw [after_succ _ run hnl] at h
    revert h
    generalize hgenx : run[n] = st
    intro h
    cases st with
    | revoke c' via' _shp | free c' via' _ _ | quarantine c' via' _shp =>
      cases hcell : ((State.empty dom dR).after (run.take n)).cells via'.loc with
      | none =>
        change (c0, l, g, sz) ∈ (match ((State.empty dom dR).after (run.take n)).cells via'.loc with
          | some cell => if cell.gen = via'.gen then
              ((State.empty dom dR).after (run.take n)).staleEntries via' cell.size ++
                ((State.empty dom dR).after (run.take n)).devCache
            else ((State.empty dom dR).after (run.take n)).devCache
          | none => ((State.empty dom dR).after (run.take n)).devCache) at h
        rw [hcell] at h
        obtain ⟨r, hrlen, ce, via0, cell0, hr, hstep, hloc, hgen0, hcell0, hgen00, hsz0, hcap0,
          hheld0, hfree, hnocr0⟩ := ih (by omega) c0 l g sz h
        refine ⟨r, hrlen, ce, via0, cell0, by omega, hstep, hloc, hgen0, hcell0, hgen00, hsz0, hcap0,
          hheld0, ?_, ?_⟩
        · intro f hf1 hf2 _ hcon
          by_cases hf3 : f < n
          · exact hfree f hf1 hf3 (by omega) hcon
          · have hfn : f = n := by omega
            subst hfn
            rw [hgenx] at hcon
            cases hcon
        · intro k hk1 hk2 _ hkcon
          by_cases hk3 : k < n
          · exact hnocr0 k hk1 hk3 (by omega) hkcon
          · have hkn : k = n := by omega
            subst hkn
            rw [hgenx] at hkcon
            cases hkcon
      | some cell =>
        by_cases hgen : cell.gen = via'.gen
        · change (c0, l, g, sz) ∈ (match ((State.empty dom dR).after (run.take n)).cells via'.loc with
            | some cell => if cell.gen = via'.gen then
                ((State.empty dom dR).after (run.take n)).staleEntries via' cell.size ++
                  ((State.empty dom dR).after (run.take n)).devCache
              else ((State.empty dom dR).after (run.take n)).devCache
            | none => ((State.empty dom dR).after (run.take n)).devCache) at h
          rw [hcell] at h
          simp only [hgen, ↓reduceIte] at h
          simp only [State.staleEntries] at h
          rcases List.mem_append.mp h with hhead | htail
          · obtain ⟨d, hdmem, hd⟩ := List.mem_filterMap.mp hhead
            by_cases hheld : (((State.empty dom dR).after (run.take n)).held d).any
                (fun x => x.loc == via'.loc && x.gen == via'.gen) = true
            · simp only [hheld, ↓reduceIte] at hd
              injection hd with hd'
              simp only [Prod.mk.injEq] at hd'
              obtain ⟨rfl, hloc', hgen', hsz'⟩ := hd'
              rw [hloc'] at hcell
              obtain ⟨x, hxmem, hx⟩ := List.any_eq_true.mp hheld
              refine ⟨n, by omega, c', via', cell, Nat.lt_succ_self n, ?_, hloc', hgen', hcell,
                hgen.trans hgen', hsz', hdmem,
                ⟨x, hxmem, beq_iff_eq.mp (Eq.mp (Bool.and_eq_true _ _) hx).1,
                  beq_iff_eq.mp (Eq.mp (Bool.and_eq_true _ _) hx).2⟩,
                fun f hf1 hf2 _ _ => by omega, fun k hk1 hk2 _ _ => by omega⟩
              first
                | exact Or.inl ⟨_, hgenx⟩
                | exact Or.inr (Or.inl ⟨_, _, hgenx⟩)
                | exact Or.inr (Or.inr (Or.inl ⟨_, hgenx⟩))
            · simp only [hheld, ↓reduceIte] at hd
              cases hd
          · obtain ⟨r, hrlen, ce, via0, cell0, hr, hstep, hloc, hgen0, hcell0, hgen00, hsz0, hcap0,
              hheld0, hfree, hnocr0⟩ := ih (by omega) c0 l g sz htail
            refine ⟨r, hrlen, ce, via0, cell0, by omega, hstep, hloc, hgen0, hcell0, hgen00, hsz0,
              hcap0, hheld0, ?_, ?_⟩
            · intro f hf1 hf2 _ hcon
              by_cases hf3 : f < n
              · exact hfree f hf1 hf3 (by omega) hcon
              · have hfn : f = n := by omega
                subst hfn
                rw [hgenx] at hcon
                cases hcon
            · intro k hk1 hk2 _ hkcon
              by_cases hk3 : k < n
              · exact hnocr0 k hk1 hk3 (by omega) hkcon
              · have hkn : k = n := by omega
                subst hkn
                rw [hgenx] at hkcon
                cases hkcon
        · change (c0, l, g, sz) ∈ (match ((State.empty dom dR).after (run.take n)).cells via'.loc with
            | some cell => if cell.gen = via'.gen then
                ((State.empty dom dR).after (run.take n)).staleEntries via' cell.size ++
                  ((State.empty dom dR).after (run.take n)).devCache
              else ((State.empty dom dR).after (run.take n)).devCache
            | none => ((State.empty dom dR).after (run.take n)).devCache) at h
          rw [hcell] at h
          simp only [hgen, ↓reduceIte] at h
          obtain ⟨r, hrlen, ce, via0, cell0, hr, hstep, hloc, hgen0, hcell0, hgen00, hsz0, hcap0,
            hheld0, hfree, hnocr0⟩ := ih (by omega) c0 l g sz h
          refine ⟨r, hrlen, ce, via0, cell0, by omega, hstep, hloc, hgen0, hcell0, hgen00, hsz0,
            hcap0, hheld0, ?_, ?_⟩
          · intro f hf1 hf2 _ hcon
            by_cases hf3 : f < n
            · exact hfree f hf1 hf3 (by omega) hcon
            · have hfn : f = n := by omega
              subst hfn
              rw [hgenx] at hcon
              cases hcon
          · intro k hk1 hk2 _ hkcon
            by_cases hk3 : k < n
            · exact hnocr0 k hk1 hk3 (by omega) hkcon
            · have hkn : k = n := by omega
              subst hkn
              rw [hgenx] at hkcon
              cases hkcon
    | flushDev cf' loc' gen' =>
      change (c0, l, g, sz) ∈ (((State.empty dom dR).after (run.take n)).devCache.filter
        (fun e => !(e.1 = cf' ∧ e.2.1 = loc' ∧ e.2.2.1 = gen'))) at h
      rw [List.mem_filter] at h
      obtain ⟨hmem, hne⟩ := h
      obtain ⟨r, hrlen, ce, via0, cell0, hr, hstep, hloc, hgen0, hcell0, hgen00, hsz0, hcap0,
        hheld0, hfree, hnocr0⟩ := ih (by omega) c0 l g sz hmem
      refine ⟨r, hrlen, ce, via0, cell0, by omega, hstep, hloc, hgen0, hcell0, hgen00, hsz0, hcap0,
        hheld0, ?_, ?_⟩
      · intro f hf1 hf2 _ hcon
        by_cases hf3 : f < n
        · exact hfree f hf1 hf3 (by omega) hcon
        · have hfn : f = n := by omega
          subst hfn
          rw [hgenx] at hcon
          cases hcon
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hne
          exact hne ⟨by trivial, by trivial, by trivial⟩
      · intro k hk1 hk2 _ hkcon
        by_cases hk3 : k < n
        · exact hnocr0 k hk1 hk3 (by omega) hkcon
        · have hkn : k = n := by omega
          subst hkn
          rw [hgenx] at hkcon
          cases hkcon
    | crash =>
      change (c0, l, g, sz) ∈ ([] : List (Ctx × Loc × Nat × Nat)) at h
      cases h
    | resetDev d =>
      change (c0, l, g, sz) ∈ ([] : List (Ctx × Loc × Nat × Nat)) at h
      cases h
    | grant cf' df' cap' authBy' shp' =>
      change (c0, l, g, sz) ∈ (((State.empty dom dR).after (run.take n)).loseEntries cf' cap' ++
        ((State.empty dom dR).after (run.take n)).devCache) at h
      rw [List.mem_append] at h
      rcases h with hhead | htail
      · cases hcell : ((State.empty dom dR).after (run.take n)).cells cap'.loc with
        | none =>
          have h2 := hhead
          unfold State.loseEntries at h2
          rw [hcell] at h2
          cases h2
        | some cell =>
          by_cases hgen : cap'.gen = cell.gen ∧ (((State.empty dom dR).after (run.take n)).held cf').any
              (fun x => x.loc == cap'.loc && x.gen == cap'.gen) = true
          · have h2 := hhead
            unfold State.loseEntries at h2
            rw [hcell] at h2
            dsimp only [] at h2
            rw [if_pos hgen] at h2
            simp only [List.mem_singleton, Prod.mk.injEq] at h2
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h2
            obtain ⟨x, hxmem, hxeq⟩ := List.any_eq_true.mp hgen.2
            refine ⟨n, hnl, c0, cap', cell, by omega, ?_, rfl, rfl, hcell, hgen.1.symm, rfl, ?_, ?_,
              fun f hf1 _ _ => by omega, fun k hk1 _ _ => by omega⟩
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨df', authBy', shp', hgenx⟩)))
            · exact mem_capCtxs_of_held hres n (by omega) c0 x hxmem
            · exact ⟨x, hxmem, beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hxeq).1,
                beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hxeq).2⟩
          · have h2 := hhead
            unfold State.loseEntries at h2
            rw [hcell] at h2
            dsimp only [] at h2
            rw [if_neg hgen] at h2
            cases h2
      · obtain ⟨r, hrlen, ce, via0, cell0, hr, hstep, hloc, hgen0, hcell0, hgen00, hsz0, hcap0,
          hheld0, hfree, hnocr0⟩ := ih (by omega) c0 l g sz htail
        refine ⟨r, hrlen, ce, via0, cell0, by omega, hstep, hloc, hgen0, hcell0, hgen00, hsz0, hcap0,
          hheld0, ?_, ?_⟩
        · intro f hf1 hf2 _ hcon
          by_cases hf3 : f < n
          · exact hfree f hf1 hf3 (by omega) hcon
          · have hfn : f = n := by omega
            subst hfn
            rw [hgenx] at hcon
            cases hcon
        · intro k hk1 hk2 _ hkcon
          by_cases hk3 : k < n
          · exact hnocr0 k hk1 hk3 (by omega) hkcon
          · have hkn : k = n := by omega
            subst hkn
            rw [hgenx] at hkcon
            cases hkcon

    | endCtx cf' shp' =>
      change (c0, l, g, sz) ∈ (((State.empty dom dR).after (run.take n)).held cf').flatMap
          (((State.empty dom dR).after (run.take n)).loseEntries cf') ++
        ((State.empty dom dR).after (run.take n)).devCache at h
      rw [List.mem_append] at h
      rcases h with hhead | htail
      · obtain ⟨cap', hcapmem, hentry⟩ := List.mem_flatMap.mp hhead
        cases hcell : ((State.empty dom dR).after (run.take n)).cells cap'.loc with
        | none =>
          have h2 := hentry
          unfold State.loseEntries at h2
          rw [hcell] at h2
          cases h2
        | some cell =>
          by_cases hgen : cap'.gen = cell.gen ∧ (((State.empty dom dR).after (run.take n)).held cf').any
              (fun x => x.loc == cap'.loc && x.gen == cap'.gen) = true
          · have h2 := hentry
            unfold State.loseEntries at h2
            rw [hcell] at h2
            dsimp only [] at h2
            rw [if_pos hgen] at h2
            simp only [List.mem_singleton, Prod.mk.injEq] at h2
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h2
            refine ⟨n, hnl, c0, cap', cell, by omega, ?_, rfl, rfl, hcell, hgen.1.symm, rfl, ?_, ?_,
              fun f hf1 _ _ => by omega, fun k hk1 _ _ => by omega⟩
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨shp', hgenx⟩))))
            · exact mem_capCtxs_of_held hres n (by omega) c0 cap' hcapmem
            · exact ⟨cap', hcapmem, rfl, rfl⟩
          · have h2 := hentry
            unfold State.loseEntries at h2
            rw [hcell] at h2
            dsimp only [] at h2
            rw [if_neg hgen] at h2
            cases h2
      · obtain ⟨r, hrlen, ce, via0, cell0, hr, hstep, hloc, hgen0, hcell0, hgen00, hsz0, hcap0,
          hheld0, hfree, hnocr0⟩ := ih (by omega) c0 l g sz htail
        refine ⟨r, hrlen, ce, via0, cell0, by omega, hstep, hloc, hgen0, hcell0, hgen00, hsz0, hcap0,
          hheld0, ?_, ?_⟩
        · intro f hf1 hf2 _ hcon
          by_cases hf3 : f < n
          · exact hfree f hf1 hf3 (by omega) hcon
          · have hfn : f = n := by omega
            subst hfn
            rw [hgenx] at hcon
            cases hcon
        · intro k hk1 hk2 _ hkcon
          by_cases hk3 : k < n
          · exact hnocr0 k hk1 hk3 (by omega) hkcon
          · have hkn : k = n := by omega
            subst hkn
            rw [hgenx] at hkcon
            cases hkcon

    | switchDomain cf' df' shp' =>
      change (c0, l, g, sz) ∈ (((State.empty dom dR).after (run.take n)).held cf').flatMap
          (((State.empty dom dR).after (run.take n)).loseEntries cf') ++
        ((State.empty dom dR).after (run.take n)).devCache at h
      rw [List.mem_append] at h
      rcases h with hhead | htail
      · obtain ⟨cap', hcapmem, hentry⟩ := List.mem_flatMap.mp hhead
        cases hcell : ((State.empty dom dR).after (run.take n)).cells cap'.loc with
        | none =>
          have h2 := hentry
          unfold State.loseEntries at h2
          rw [hcell] at h2
          cases h2
        | some cell =>
          by_cases hgen : cap'.gen = cell.gen ∧ (((State.empty dom dR).after (run.take n)).held cf').any
              (fun x => x.loc == cap'.loc && x.gen == cap'.gen) = true
          · have h2 := hentry
            unfold State.loseEntries at h2
            rw [hcell] at h2
            dsimp only [] at h2
            rw [if_pos hgen] at h2
            simp only [List.mem_singleton, Prod.mk.injEq] at h2
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h2
            refine ⟨n, hnl, c0, cap', cell, by omega, ?_, rfl, rfl, hcell, hgen.1.symm, rfl, ?_, ?_,
              fun f hf1 _ _ => by omega, fun k hk1 _ _ => by omega⟩
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨df', shp', hgenx⟩))))
            · exact mem_capCtxs_of_held hres n (by omega) c0 cap' hcapmem
            · exact ⟨cap', hcapmem, rfl, rfl⟩
          · have h2 := hentry
            unfold State.loseEntries at h2
            rw [hcell] at h2
            dsimp only [] at h2
            rw [if_neg hgen] at h2
            cases h2
      · obtain ⟨r, hrlen, ce, via0, cell0, hr, hstep, hloc, hgen0, hcell0, hgen00, hsz0, hcap0,
          hheld0, hfree, hnocr0⟩ := ih (by omega) c0 l g sz htail
        refine ⟨r, hrlen, ce, via0, cell0, by omega, hstep, hloc, hgen0, hcell0, hgen00, hsz0, hcap0,
          hheld0, ?_, ?_⟩
        · intro f hf1 hf2 _ hcon
          by_cases hf3 : f < n
          · exact hfree f hf1 hf3 (by omega) hcon
          · have hfn : f = n := by omega
            subst hfn
            rw [hgenx] at hcon
            cases hcon
        · intro k hk1 hk2 _ hkcon
          by_cases hk3 : k < n
          · exact hnocr0 k hk1 hk3 (by omega) hkcon
          · have hkn : k = n := by omega
            subst hkn
            rw [hgenx] at hkcon
            cases hkcon

    | _ =>
      obtain ⟨r, hrlen, ce, via0, cell0, hr, hstep, hloc, hgen0, hcell0, hgen00, hsz0, hcap0,
        hheld0, hfree, hnocr0⟩ := ih (by omega) c0 l g sz h
      refine ⟨r, hrlen, ce, via0, cell0, by omega, hstep, hloc, hgen0, hcell0, hgen00, hsz0, hcap0,
        hheld0, ?_, ?_⟩
      · intro f hf1 hf2 _ hcon
        by_cases hf3 : f < n
        · exact hfree f hf1 hf3 (by omega) hcon
        · have hfn : f = n := by omega
          subst hfn
          rw [hgenx] at hcon
          cases hcon
      · intro k hk1 hk2 _ hkcon
        by_cases hk3 : k < n
        · exact hnocr0 k hk1 hk3 (by omega) hkcon
        · have hkn : k = n := by omega
          subst hkn
          rw [hgenx] at hkcon
          cases hkcon
    | grant cf' df' cap' authBy' shp' =>
      change (c0, l, g, sz) ∈ (((State.empty dom dR).after (run.take n)).loseEntries cf' cap' ++
        ((State.empty dom dR).after (run.take n)).devCache) at h
      rw [List.mem_append] at h
      rcases h with hhead | htail
      · cases hcell : ((State.empty dom dR).after (run.take n)).cells cap'.loc with
        | none =>
          have h2 := hhead
          unfold State.loseEntries at h2
          rw [hcell] at h2
          cases h2
        | some cell =>
          by_cases hgen : cap'.gen = cell.gen ∧ (((State.empty dom dR).after (run.take n)).held cf').any
              (fun x => x.loc == cap'.loc && x.gen == cap'.gen) = true
          · have h2 := hhead
            unfold State.loseEntries at h2
            rw [hcell] at h2
            dsimp only [] at h2
            rw [if_pos hgen] at h2
            simp only [List.mem_singleton, Prod.mk.injEq] at h2
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h2
            obtain ⟨x, hxmem, hxeq⟩ := List.any_eq_true.mp hgen.2
            refine ⟨n, hnl, c0, cap', cell, by omega, ?_, rfl, rfl, hcell, hgen.1.symm, rfl, ?_, ?_,
              fun f hf1 _ _ => by omega, fun k hk1 _ _ => by omega⟩
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨df', authBy', shp', hgenx⟩)))
            · exact mem_capCtxs_of_held hres n (by omega) c0 x hxmem
            · exact ⟨x, hxmem, beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hxeq).1,
                beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hxeq).2⟩
          · have h2 := hhead
            unfold State.loseEntries at h2
            rw [hcell] at h2
            dsimp only [] at h2
            rw [if_neg hgen] at h2
            cases h2
      · obtain ⟨r, hrlen, ce, via0, cell0, hr, hstep, hloc, hgen0, hcell0, hgen00, hsz0, hcap0,
          hheld0, hfree, hnocr0⟩ := ih (by omega) c0 l g sz htail
        refine ⟨r, hrlen, ce, via0, cell0, by omega, hstep, hloc, hgen0, hcell0, hgen00, hsz0, hcap0,
          hheld0, ?_, ?_⟩
        · intro f hf1 hf2 _ hcon
          by_cases hf3 : f < n
          · exact hfree f hf1 hf3 (by omega) hcon
          · have hfn : f = n := by omega
            subst hfn
            rw [hgenx] at hcon
            cases hcon
        · intro k hk1 hk2 _ hkcon
          by_cases hk3 : k < n
          · exact hnocr0 k hk1 hk3 (by omega) hkcon
          · have hkn : k = n := by omega
            subst hkn
            rw [hgenx] at hkcon
            cases hkcon

    | endCtx cf' shp' =>
      change (c0, l, g, sz) ∈ (((State.empty dom dR).after (run.take n)).held cf').flatMap
          (((State.empty dom dR).after (run.take n)).loseEntries cf') ++
        ((State.empty dom dR).after (run.take n)).devCache at h
      rw [List.mem_append] at h
      rcases h with hhead | htail
      · obtain ⟨cap', hcapmem, hentry⟩ := List.mem_flatMap.mp hhead
        cases hcell : ((State.empty dom dR).after (run.take n)).cells cap'.loc with
        | none =>
          have h2 := hentry
          unfold State.loseEntries at h2
          rw [hcell] at h2
          cases h2
        | some cell =>
          by_cases hgen : cap'.gen = cell.gen ∧ (((State.empty dom dR).after (run.take n)).held cf').any
              (fun x => x.loc == cap'.loc && x.gen == cap'.gen) = true
          · have h2 := hentry
            unfold State.loseEntries at h2
            rw [hcell] at h2
            dsimp only [] at h2
            rw [if_pos hgen] at h2
            simp only [List.mem_singleton, Prod.mk.injEq] at h2
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h2
            refine ⟨n, hnl, c0, cap', cell, by omega, ?_, rfl, rfl, hcell, hgen.1.symm, rfl, ?_, ?_,
              fun f hf1 _ _ => by omega, fun k hk1 _ _ => by omega⟩
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨shp', hgenx⟩))))
            · exact mem_capCtxs_of_held hres n (by omega) c0 cap' hcapmem
            · exact ⟨cap', hcapmem, rfl, rfl⟩
          · have h2 := hentry
            unfold State.loseEntries at h2
            rw [hcell] at h2
            dsimp only [] at h2
            rw [if_neg hgen] at h2
            cases h2
      · obtain ⟨r, hrlen, ce, via0, cell0, hr, hstep, hloc, hgen0, hcell0, hgen00, hsz0, hcap0,
          hheld0, hfree, hnocr0⟩ := ih (by omega) c0 l g sz htail
        refine ⟨r, hrlen, ce, via0, cell0, by omega, hstep, hloc, hgen0, hcell0, hgen00, hsz0, hcap0,
          hheld0, ?_, ?_⟩
        · intro f hf1 hf2 _ hcon
          by_cases hf3 : f < n
          · exact hfree f hf1 hf3 (by omega) hcon
          · have hfn : f = n := by omega
            subst hfn
            rw [hgenx] at hcon
            cases hcon
        · intro k hk1 hk2 _ hkcon
          by_cases hk3 : k < n
          · exact hnocr0 k hk1 hk3 (by omega) hkcon
          · have hkn : k = n := by omega
            subst hkn
            rw [hgenx] at hkcon
            cases hkcon

    | switchDomain cf' df' shp' =>
      change (c0, l, g, sz) ∈ (((State.empty dom dR).after (run.take n)).held cf').flatMap
          (((State.empty dom dR).after (run.take n)).loseEntries cf') ++
        ((State.empty dom dR).after (run.take n)).devCache at h
      rw [List.mem_append] at h
      rcases h with hhead | htail
      · obtain ⟨cap', hcapmem, hentry⟩ := List.mem_flatMap.mp hhead
        cases hcell : ((State.empty dom dR).after (run.take n)).cells cap'.loc with
        | none =>
          have h2 := hentry
          unfold State.loseEntries at h2
          rw [hcell] at h2
          cases h2
        | some cell =>
          by_cases hgen : cap'.gen = cell.gen ∧ (((State.empty dom dR).after (run.take n)).held cf').any
              (fun x => x.loc == cap'.loc && x.gen == cap'.gen) = true
          · have h2 := hentry
            unfold State.loseEntries at h2
            rw [hcell] at h2
            dsimp only [] at h2
            rw [if_pos hgen] at h2
            simp only [List.mem_singleton, Prod.mk.injEq] at h2
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h2
            refine ⟨n, hnl, c0, cap', cell, by omega, ?_, rfl, rfl, hcell, hgen.1.symm, rfl, ?_, ?_,
              fun f hf1 _ _ => by omega, fun k hk1 _ _ => by omega⟩
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨df', shp', hgenx⟩))))
            · exact mem_capCtxs_of_held hres n (by omega) c0 cap' hcapmem
            · exact ⟨cap', hcapmem, rfl, rfl⟩
          · have h2 := hentry
            unfold State.loseEntries at h2
            rw [hcell] at h2
            dsimp only [] at h2
            rw [if_neg hgen] at h2
            cases h2
      · obtain ⟨r, hrlen, ce, via0, cell0, hr, hstep, hloc, hgen0, hcell0, hgen00, hsz0, hcap0,
          hheld0, hfree, hnocr0⟩ := ih (by omega) c0 l g sz htail
        refine ⟨r, hrlen, ce, via0, cell0, by omega, hstep, hloc, hgen0, hcell0, hgen00, hsz0, hcap0,
          hheld0, ?_, ?_⟩
        · intro f hf1 hf2 _ hcon
          by_cases hf3 : f < n
          · exact hfree f hf1 hf3 (by omega) hcon
          · have hfn : f = n := by omega
            subst hfn
            rw [hgenx] at hcon
            cases hcon
        · intro k hk1 hk2 _ hkcon
          by_cases hk3 : k < n
          · exact hnocr0 k hk1 hk3 (by omega) hkcon
          · have hkn : k = n := by omega
            subst hkn
            rw [hgenx] at hkcon
            cases hkcon

    | _ =>
      obtain ⟨r, hrlen, ce, via0, cell0, hr, hstep, hloc, hgen0, hcell0, hgen00, hsz0, hcap0,
        hheld0, hfree, hnocr0⟩ := ih (by omega) c0 l g sz h
      refine ⟨r, hrlen, ce, via0, cell0, by omega, hstep, hloc, hgen0, hcell0, hgen00, hsz0, hcap0,
        hheld0, ?_, ?_⟩
      · intro f hf1 hf2 _ hcon
        by_cases hf3 : f < n
        · exact hfree f hf1 hf3 (by omega) hcon
        · have hfn : f = n := by omega
          subst hfn
          rw [hgenx] at hcon
          cases hcon
      · intro k hk1 hk2 _ hkcon
        by_cases hk3 : k < n
        · exact hnocr0 k hk1 hk3 (by omega) hkcon
        · have hkn : k = n := by omega
          subst hkn
          rw [hgenx] at hkcon
          cases hkcon

end Gabbro.Core.AB
