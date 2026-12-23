module

public import Core.Trusted.Proofs.AB.Agree.Erasure
public import Core.Trusted.Proofs.AB.Run.Read.BypassRead
public import Core.Trusted.Proofs.AB.NoLeakParts

/- A and B agree on updates: an update B reads is an update of the same step of A (a write, a
   zeroing creation or erasure, a fault, an unzeroed fresh creation, or a partial reset), an update
   of A is read as an update of B, a word-setting step of A is read as a zeroing, fresh creation,
   reset or fault of B and back, and the value B gives an update is the value of A's step. Split
   out of `Agree/Crash` for size. -/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

theorem run_erase_of {dom : Ctx → Domain} {run : Run} {k : Nat} {c : Ctx} {h : Handle}
    (he : (readX dom dR ua run).event k = some (.erase c h)) : ∃ via, run[k]? = some (.erase c via) ∧ toHandle via = h := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[k] = st
  intro hs
  cases st with
  | erase c' via => injection hs with h1 h2; subst h1; exact ⟨via, rfl, h2.symm⟩
  | _ => cases hs

theorem run_persist_of {dom : Ctx → Domain} {run : Run} {k : Nat} {c : Ctx} {h : Handle}
    (he : (readX dom dR ua run).event k = some (.persist c h)) : ∃ via, run[k]? = some (.persist c via) ∧ toHandle via = h := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[k] = st
  intro hs
  cases st with
  | persist c' via => injection hs with h1 h2; subst h1; exact ⟨via, rfl, h2.symm⟩
  | _ => cases hs

theorem run_fault_of {dom : Ctx → Domain} {run : Run} {k : Nat} {l v : Nat}
    (he : (readX dom dR ua run).event k = some (.fault l v)) : run[k]? = some (.fault l v) := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[k] = st
  intro hs
  cases st <;> cases hs
  rfl

theorem run_drainDev_of {dom : Ctx → Domain} {run : Run} {k l : Nat}
    (he : (readX dom dR ua run).event k = some (.drainDev l)) : run[k]? = some (.drainDev l) := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[k] = st
  intro hs
  cases st with
  | drainDev l' => injection hs with h1; rw [h1]
  | _ => cases hs

/-- A's cover of a word by the cell of a usable handle is B's. -/
theorem cover_iff {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {u : Nat} {r : Step} {via : Cap} (hr : run[u]? = some r) (hu : r.capUsed = some via) (l : Loc)
    (hnr : ¬ Reclaiming ((State.empty dom dR).after (run.take u)) r := by exact id) :
    (∃ cell, ((State.empty dom dR).after (run.take u)).cells via.loc = some cell ∧ via.loc ≤ l ∧ l < via.loc + cell.size) ↔
      (readX dom dR ua run).Covers (toHandle via) l := by
  have hul : u < run.length := (List.getElem?_eq_some_iff.mp hr).1
  obtain ⟨_, cell, hcell, _, hgen⟩ := usable_of_use hR hr hu hnr
  obtain ⟨n', c', du', shp', _, he'⟩ := cells_created_kind dom run (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) u (Nat.le_of_lt hul) via.loc cell hcell
  constructor
  · rintro ⟨cell', hc', h1, h2⟩
    rw [hcell] at hc'
    cases hc'
    rcases he' with he' | ⟨cv', he'⟩
    · have hn' : (readX dom dR ua run).event n' = some (.alloc c' via.loc cell.size via.gen cell.owner cell.label
          (toCellKind cell.kind cell.exec) cell.purpose du' cell.layout shp') := by
        show (readRun (State.empty dom dR) [] run)[n']? = _
        rw [he', hgen]
      exact ⟨n', cell.size, cell.owner, cell.label, toCellKind cell.kind cell.exec, cell.purpose,
        Or.inl ⟨c', du', cell.layout, shp', hn'⟩, h1, h2⟩
    · have hn' : (readX dom dR ua run).event n' = some (.allocFresh c' via.loc cell.size via.gen cell.owner cell.label
          (toCellKind cell.kind cell.exec) cell.purpose du' cell.layout shp' cv') := by
        show (readRun (State.empty dom dR) [] run)[n']? = _
        rw [he', hgen]
      exact ⟨n', cell.size, cell.owner, cell.label, toCellKind cell.kind cell.exec, cell.purpose,
        Or.inr ⟨c', du', cell.layout, shp', cv', hn'⟩, h1, h2⟩
  · rintro ⟨n, size, o, lb, kd, p, hcr, h1, h2⟩
    have hsz : size = cell.size := by
      rcases he' with he' | ⟨cv', he'⟩
      · have hn' : (readX dom dR ua run).event n' = some (.alloc c' via.loc cell.size via.gen cell.owner cell.label
            (toCellKind cell.kind cell.exec) cell.purpose du' cell.layout shp') := by
          show (readRun (State.empty dom dR) [] run)[n']? = _
          rw [he', hgen]
        rcases hcr with ⟨c'', du, ly, shp2, hn⟩ | ⟨c'', du, ly, shp2, cv, hn⟩
        · by_cases hnn : n = n'
          · subst hnn
            rw [hn'] at hn
            exact (Ev.alloc.inj (Option.some.inj hn)).2.2.1.symm
          · exact (reading_freshGen _ run dom (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) n n' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => 0) (fun _ => 0) hnn (Or.inl hn) (Or.inl hn')).elim
        · by_cases hnn : n = n'
          · subst hnn
            rw [hn'] at hn
            cases hn
          · have hn2 : (readX dom dR ua run).event n = some (.allocFresh c'' via.loc size via.gen
                o lb kd p du ly shp2 cv) := hn
            exact (reading_freshGen _ run dom (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) n n' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cv (fun _ => 0) hnn (Or.inr hn2) (Or.inl hn')).elim
      · have hn' : (readX dom dR ua run).event n' = some (.allocFresh c' via.loc cell.size via.gen cell.owner cell.label
            (toCellKind cell.kind cell.exec) cell.purpose du' cell.layout shp' cv') := by
          show (readRun (State.empty dom dR) [] run)[n']? = _
          rw [he', hgen]
        rcases hcr with ⟨c'', du, ly, shp2, hn⟩ | ⟨c'', du, ly, shp2, cv, hn⟩
        · by_cases hnn : n = n'
          · subst hnn
            rw [hn'] at hn
            cases hn
          · exact (reading_freshGen _ run dom (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) n n' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => 0) cv' hnn (Or.inl hn) (Or.inr hn')).elim
        · by_cases hnn : n = n'
          · subst hnn
            rw [hn'] at hn
            exact (Ev.allocFresh.inj (Option.some.inj hn)).2.2.1.symm
          · have hn2 : (readX dom dR ua run).event n = some (.allocFresh c'' via.loc size via.gen
                o lb kd p du ly shp2 cv) := hn
            exact (reading_freshGen _ run dom (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) n n' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cv cv' hnn (Or.inr hn2) (Or.inr hn')).elim
    exact ⟨cell, hcell, h1, by rw [← hsz]; exact h2⟩

end Gabbro.Core.AB
