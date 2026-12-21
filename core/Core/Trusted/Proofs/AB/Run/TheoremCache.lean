module

public import Core.Trusted.Proofs.AB.Runtime.Mca
public import Core.Trusted.Proofs.AB.Run.Between

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- A device translation cache entry still present after the first `n` steps was seeded by the
ending step at its index (whose cell it names, for the context that held the handle), and no flush
of its window and no crash came since. -/
theorem devCache_mem_revoke {dom : Ctx → Domain} {run : Run} :
    ∀ n, n ≤ run.length → ∀ (c0 : Ctx) (l : Loc) (g sz : Nat),
      (c0, l, g, sz) ∈ ((State.empty dom dR).after (run.take n)).devCache →
      ∃ (r : Nat) (hrlen : r < run.length) (c' : Ctx) (via' : Cap) (cell : Cell), r < n ∧
        ((∃ shp, run[r] = .revoke c' via' shp) ∨ (∃ d shp, run[r] = .free c' via' d shp) ∨
          (∃ shp, run[r] = .quarantine c' via' shp)) ∧ via'.loc = l ∧ via'.gen = g ∧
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
                | exact Or.inr (Or.inr ⟨_, hgenx⟩)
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
