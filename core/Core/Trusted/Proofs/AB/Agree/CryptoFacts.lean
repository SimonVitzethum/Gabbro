module
public import Core.Trusted.Proofs.AB.Agree.NoLeak
public import Core.Trusted.Proofs.AB.Agree.Temporal
/- A and B agree on cryptographic hygiene. The kind and purpose B finds for a cell are the ones A keeps for it, since the reading creates every cell once with A's kind and purpose; a nonce
  value A has seen with a key stays seen, so no two operations with one key use one value; a wrap writes into a cell whose handle its context holds, so the cell was created before the wrap and
  every end of it comes after.
-/
@[expose] public section
namespace Gabbro.Core.AB
open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}
/-- The cell of a handle B finds held at `i` was created before `i` in happens-before. -/
theorem created_hb_of_holds {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {c : Ctx} {h : Handle} {i : Nat} (hh : (readX dom dR ua run).Holds c h i) :
    ∃ a size o lb kd p, (readX dom dR ua run).Created a h.base size h.gen o lb kd p ∧ Hb (readX dom dR ua run) a i := by
  obtain ⟨s, hsi, hg, _⟩ := hh
  rcases hg with ⟨size, o, lb, kd, p, du, ly, shp, hes, _⟩ |
    ⟨size, o, lb, kd, p, du, ly, shp, content, hes, _⟩ | ⟨d, a, shp2, hes⟩ | ⟨d, shp2, hes⟩ |
    ⟨h0, _, hes, hb0, hg0, _⟩ | ⟨c3, hs3, _shp, hes, _, hm3⟩
  rotate_left 5
  · obtain ⟨hsl, hst⟩ := reading_at (hes : (readRun (State.empty dom dR) [] run)[s]? = _)
    obtain ⟨hrr, hhs⟩ := readStep_preempt_inv hst.symm
    rw [hhs] at hm3
    obtain ⟨cap0, hcap0, hch⟩ := List.mem_map.mp hm3
    obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := created_preempt hR s
      (fun k _ r cap hr hu => created_hb hR (k + 1) k (Nat.lt_succ_self k) r cap hr hu) s (Nat.le_refl s) _ c3 cap0 _
      (by rw [List.getElem?_eq_getElem hsl, hrr]) hcap0
    rw [show cap0.loc = h.base from congrArg Handle.base hch, show cap0.gen = h.gen from congrArg Handle.gen hch] at hcr
    exact ⟨a0, size, o, lb, kd, p, hcr, Hb.trans hb hsi⟩
  · exact ⟨s, size, o, lb, kd, p, Or.inl ⟨c, du, ly, shp, hes⟩, hsi⟩
  · exact ⟨s, size, o, lb, kd, p, Or.inr ⟨c, du, ly, shp, content, hes⟩, hsi⟩
  · obtain ⟨cap, a', _, hrs, hcap⟩ := run_grant_of hes
    obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := created_hb hR (s + 1) s (Nat.lt_succ_self s) _ cap hrs rfl id
    rw [show cap.loc = h.base from congrArg Handle.base hcap, show cap.gen = h.gen from congrArg Handle.gen hcap] at hcr
    exact ⟨a0, size, o, lb, kd, p, hcr, Hb.trans hb hsi⟩
  · obtain ⟨cap, _, hrs, hcap⟩ := run_share_of hes
    obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := created_hb hR (s + 1) s (Nat.lt_succ_self s) _ cap hrs rfl id
    rw [show cap.loc = h.base from congrArg Handle.base hcap, show cap.gen = h.gen from congrArg Handle.gen hcap] at hcr
    exact ⟨a0, size, o, lb, kd, p, hcr, Hb.trans hb hsi⟩
  · obtain ⟨via, hrs, hvia⟩ := run_protect_of hes
    obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := created_hb hR (s + 1) s (Nat.lt_succ_self s) _ via hrs rfl id
    rw [show via.loc = h.base from (congrArg Handle.base hvia).trans hb0,
      show via.gen = h.gen from (congrArg Handle.gen hvia).trans hg0] at hcr
    exact ⟨a0, size, o, lb, kd, p, hcr, Hb.trans hb hsi⟩
theorem toCellKind_key {k : Kind} {e : Bool} (h : toCellKind k e = .key) : k = .key := by
  cases e <;> cases k <;> first | rfl | cases h
/-- A cell A keeps at `τ` with a generation matching a creation B finds was created with A's kind. -/
theorem created_kind_purpose {dom : Ctx → Domain} {run : Run}
    (hres : ∀ snap : Snap, Step.restore snap ∉ run) {τ : Nat} (hτ : τ ≤ run.length) {base : Loc} {cell : Cell}
    (hc : ((State.empty dom dR).after (run.take τ)).cells base = some cell) {n size o lb : Nat} {k : CellKind} {p : Nat}
    (hcr : (readX dom dR ua run).Created n base size cell.gen o lb k p) :
    k = toCellKind cell.kind cell.exec ∧ p = cell.purpose := by
  obtain ⟨n', c', du', shp', hn', he'⟩ := cells_created_kind dom run hres τ hτ base cell hc
  rcases hcr with ⟨c'', du'', ly'', shp'', he⟩ | ⟨c'', du'', ly'', shp'', cv'', he⟩
  · by_cases hnn : n = n'
    · subst hnn
      rcases he' with he' | ⟨cv', he'⟩
      · have h2 : (readRun (State.empty dom dR) [] run)[n]? = _ := he
        rw [he'] at h2
        injection h2 with h
        injection h with _ _ _ _ _ _ hk hp
        exact ⟨hk.symm, hp.symm⟩
      · have h2 : (readRun (State.empty dom dR) [] run)[n]? = _ := he
        rw [he'] at h2
        cases h2
    · rcases he' with he' | ⟨cv', he'⟩
      · exact (reading_freshGen _ run dom hres n n' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => 0) (fun _ => 0) hnn (Or.inl he) (Or.inl he')).elim
      · exact (reading_freshGen _ run dom hres n n' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => 0) cv' hnn (Or.inl he) (Or.inr he')).elim
  · by_cases hnn : n = n'
    · subst hnn
      rcases he' with he' | ⟨cv', he'⟩
      · have h2 : (readRun (State.empty dom dR) [] run)[n]? = _ := he
        rw [he'] at h2
        cases h2
      · have h2 : (readRun (State.empty dom dR) [] run)[n]? = _ := he
        rw [he'] at h2
        injection h2 with h
        injection h with _ _ _ _ _ _ hk hp
        exact ⟨hk.symm, hp.symm⟩
    · rcases he' with he' | ⟨cv', he'⟩
      · exact (reading_freshGen _ run dom hres n n' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cv'' (fun _ => 0) hnn (Or.inr he) (Or.inl he')).elim
      · exact (reading_freshGen _ run dom hres n n' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cv'' cv' hnn (Or.inr he) (Or.inr he')).elim

/-- The kind of a cell is the kind its creation gave it. -/
theorem created_kind {dom : Ctx → Domain} {run : Run}
    (hres : ∀ snap : Snap, Step.restore snap ∉ run) {τ : Nat} (hτ : τ ≤ run.length) {base : Loc} {cell : Cell}
    (hc : ((State.empty dom dR).after (run.take τ)).cells base = some cell) {n size o lb : Nat} {k : CellKind} {p : Nat}
    (hcr : (readX dom dR ua run).Created n base size cell.gen o lb k p) : k = toCellKind cell.kind cell.exec :=
  (created_kind_purpose hres hτ hc hcr).1

theorem apply_nonces_mono {x : (Loc × Nat) × Nat} (s : State) (r : Step) (hr : ∀ snap : Snap, r ≠ .restore snap) (h : x ∈ s.noncesSeen) :
    x ∈ (Step.apply s r).noncesSeen := by
  cases r with
  | crypto c key nonce p a d =>
    cases nonce with
    | none => exact h
    | some n => exact List.mem_cons_of_mem _ h
  | restore snap => exact absurd rfl (hr snap)
  | _ => exact h
/-- A nonce value an operation of A used with a key stays seen. -/
theorem nonce_seen {dom : Ctx → Domain} {run : Run} {k : Nat} {c : Ctx} {key : Cap} {n : Loc} {p : Nat}
    {a : Option Msg} {d : Nat} (hk : run[k]? = some (.crypto c key (some n) p a d))
    (hres : ∀ snap : Snap, Step.restore snap ∉ run) :
    ∀ m, k + 1 + m ≤ run.length →
      ((key.loc, key.gen), ((State.empty dom dR).after (run.take k)).word n) ∈ ((State.empty dom dR).after (run.take (k + 1 + m))).noncesSeen := by
  have hkl : k < run.length := (List.getElem?_eq_some_iff.mp hk).1
  intro m
  induction m with
  | zero =>
    intro _
    rw [show k + 1 + 0 = k + 1 from rfl, after_succ _ run hkl]
    rw [List.getElem?_eq_getElem hkl] at hk
    rw [Option.some.inj hk]
    exact List.mem_cons_self ..
  | succ m ih =>
    intro hm
    rw [show k + 1 + (m + 1) = k + 1 + m + 1 from rfl, after_succ _ run (by omega)]
    exact apply_nonces_mono _ _ (fun snap heq => hres snap (heq ▸ List.getElem_mem (by omega))) (ih (by omega))
theorem apply_keysUsed_mono {x : Loc × Nat} (s : State) (r : Step) (hr : ∀ snap : Snap, r ≠ .restore snap) (h : x ∈ s.keysUsed) :
    x ∈ (Step.apply s r).keysUsed := by
  cases r with
  | crypto c key nonce p a d => exact List.mem_cons_of_mem _ h
  | restore snap => exact absurd rfl (hr snap)
  | _ => exact h
theorem apply_keysOnce_mono {x : Loc × Nat} (s : State) (r : Step) (hr : ∀ snap : Snap, r ≠ .restore snap) (h : x ∈ s.keysOnce) :
    x ∈ (Step.apply s r).keysOnce := by
  cases r with
  | crypto c key nonce p a d =>
    cases nonce with
    | none => exact List.mem_cons_of_mem _ h
    | some n => exact h
  | restore snap => exact absurd rfl (hr snap)
  | _ => exact h
/-- A key an operation of A used stays used. -/
theorem key_used {dom : Ctx → Domain} {run : Run} {k : Nat} {c : Ctx} {key : Cap} {nonce : Option Loc} {p : Nat}
    {a : Option Msg} {d : Nat} (hk : run[k]? = some (.crypto c key nonce p a d))
    (hres : ∀ snap : Snap, Step.restore snap ∉ run) :
    ∀ m, k + 1 + m ≤ run.length →
      (key.loc, key.gen) ∈ ((State.empty dom dR).after (run.take (k + 1 + m))).keysUsed := by
  have hkl : k < run.length := (List.getElem?_eq_some_iff.mp hk).1
  intro m
  induction m with
  | zero =>
    intro _
    rw [show k + 1 + 0 = k + 1 from rfl, after_succ _ run hkl]
    rw [List.getElem?_eq_getElem hkl] at hk
    rw [Option.some.inj hk]
    exact List.mem_cons_self ..
  | succ m ih =>
    intro hm
    rw [show k + 1 + (m + 1) = k + 1 + m + 1 from rfl, after_succ _ run (by omega)]
    exact apply_keysUsed_mono _ _ (fun snap heq => hres snap (heq ▸ List.getElem_mem (by omega))) (ih (by omega))
/-- A key an operation of A used without a nonce stays marked as such. -/
theorem key_once {dom : Ctx → Domain} {run : Run} {k : Nat} {c : Ctx} {key : Cap} {p : Nat}
    {a : Option Msg} {d : Nat} (hk : run[k]? = some (.crypto c key none p a d))
    (hres : ∀ snap : Snap, Step.restore snap ∉ run) :
    ∀ m, k + 1 + m ≤ run.length →
      (key.loc, key.gen) ∈ ((State.empty dom dR).after (run.take (k + 1 + m))).keysOnce := by
  have hkl : k < run.length := (List.getElem?_eq_some_iff.mp hk).1
  intro m
  induction m with
  | zero =>
    intro _
    rw [show k + 1 + 0 = k + 1 from rfl, after_succ _ run hkl]
    rw [List.getElem?_eq_getElem hkl] at hk
    rw [Option.some.inj hk]
    exact List.mem_cons_self ..
  | succ m ih =>
    intro hm
    rw [show k + 1 + (m + 1) = k + 1 + m + 1 from rfl, after_succ _ run (by omega)]
    exact apply_keysOnce_mono _ _ (fun snap heq => hres snap (heq ▸ List.getElem_mem (by omega))) (ih (by omega))
theorem run_crypto_of {dom : Ctx → Domain} {run : Run} {k : Nat} {c : Ctx} {key : Handle}
    {nonce : Option (Nat × Nat)} {p : Nat} {algo : Option Nat} {d : Nat} {nf : Option Nat}
    (he : (readX dom dR ua run).event k = some (.crypto c key nonce p algo d nf)) :
    ∃ key' nonce' algo', run[k]? = some (.crypto c key' nonce' p algo' d) ∧ toHandle key' = key ∧
      nonce = nonce'.map (fun n => (n, ((State.empty dom dR).after (run.take k)).word n)) ∧
      algo = algo'.bind (answerIndex (readRun (State.empty dom dR) [] (run.take k)) c) := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[k] = st
  intro hs
  cases st with
  | crypto c' key' nonce' p' algo' d' =>
    injection hs with h1 h2 h3 h4 h5 h6 h7
    subst h1 h4 h6
    exact ⟨key', nonce', algo', rfl, h2.symm, h3, h5⟩
  | _ => cases hs
theorem run_wrap_of {dom : Ctx → Domain} {run : Run} {k : Nat} {c : Ctx} {key : Handle} {dest : Nat}
    (he : (readX dom dR ua run).event k = some (.wrap c key dest)) :
    ∃ key', run[k]? = some (.wrap c key' dest) ∧ toHandle key' = key := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[k] = st
  intro hs
  cases st with
  | wrap c' key' dest' =>
    injection hs with h1 h2 h3
    subst h1 h3
    exact ⟨key', rfl, h2.symm⟩
  | _ => cases hs
/-- The cell of a key A finds of kind key was created in B with kind key and A's purpose. -/
theorem key_created {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {i : Nat} {r : Step} {key : Cap} (hr : run[i]? = some r) (hu : r.capUsed = some key) {cell : Cell}
    (hcell : ((State.empty dom dR).after (run.take i)).cells key.loc = some cell) (hkind : cell.kind = .key)
    (hpos : 0 < cell.size) (hnr : ¬ Reclaiming ((State.empty dom dR).after (run.take i)) r := by exact id) :
    ∃ n size owner label, (readX dom dR ua run).Created n (toHandle key).base size (toHandle key).gen owner label .key
      cell.purpose ∧ 0 < size := by
  have hil : i < run.length := (List.getElem?_eq_some_iff.mp hr).1
  obtain ⟨_, cell', hcell', _, hgen⟩ := usable_of_use hR hr hu hnr
  rw [hcell] at hcell'
  cases hcell'
  obtain ⟨n', c', du', shp', _, he'⟩ := cells_created_kind dom run (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) i (Nat.le_of_lt hil) key.loc cell hcell
  rw [hkind] at he'
  rcases he' with he' | ⟨cv', he'⟩
  · refine ⟨n', cell.size, cell.owner, cell.label, Or.inl ⟨c', du', cell.layout, shp', ?_⟩, hpos⟩
    show (readRun (State.empty dom dR) [] run)[n']? = _
    rw [he']
    show some (Ev.alloc c' key.loc cell.size cell.gen cell.owner cell.label .key cell.purpose du' cell.layout shp') =
      some (Ev.alloc c' key.loc cell.size key.gen cell.owner cell.label .key cell.purpose du' cell.layout shp')
    rw [hgen]
  · refine ⟨n', cell.size, cell.owner, cell.label, Or.inr ⟨c', du', cell.layout, shp', cv', ?_⟩, hpos⟩
    show (readRun (State.empty dom dR) [] run)[n']? = _
    rw [he']
    show some (Ev.allocFresh c' key.loc cell.size cell.gen cell.owner cell.label .key cell.purpose du' cell.layout shp' cv') =
      some (Ev.allocFresh c' key.loc cell.size key.gen cell.owner cell.label .key cell.purpose du' cell.layout shp' cv')
    rw [hgen]

/-- B reads an allocation of a run of A as the durable cell created again exactly when A keeps its
    contents. This is `keepsAt_run` of `Agree.Erasure`, stated here because the wrap clauses below
    precede that module. -/
theorem crypto_keepsAt_run {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {u : Nat} {c : Ctx} {base size lb : Nat} {kd : Kind} {p du : Nat} {ly : Nat → Option (Nat × Nat)} {ex : Bool}
    (hr : run[u]? = some (.alloc c base size lb kd p du ly ex shp)) :
    (readX dom dR ua run).KeepsAt u ↔ ((State.empty dom dR).after (run.take u)).keeps c base size lb kd ex = true := by
  have hu : u < run.length := (List.getElem?_eq_some_iff.mp hr).1
  have hru : run[u] = .alloc c base size lb kd p du ly ex shp := by
    rw [List.getElem?_eq_getElem hu] at hr
    exact Option.some.inj hr
  have hlen := readRun_take_length (State.empty dom dR) run (Nat.le_of_lt hu)
  have hlen1 := readRun_take_length (State.empty dom dR) run (Nat.succ_le_of_lt hu)
  have hpre : ∀ i, i < (readRun (State.empty dom dR) [] (run.take (u + 1))).length →
      (readRun (State.empty dom dR) [] run)[i]? = (readRun (State.empty dom dR) [] (run.take (u + 1)))[i]? :=
    fun i hi => reading_get_prefix _ run (by rw [hlen1] at hi; exact hi) (Nat.succ_le_of_lt hu)
  have hk := keepsAt_iff (ua := ua) (dom := dom) (dR := dR) hpre (u := u) (by rw [hlen1]; omega)
  rw [hk, take_succ_get hu, readRun_snoc, hru]
  have hv := (vis_run dom run hR.guar.memorySafe (hR.guar.faithful hR.coh) (not_mem_restore_of_cryptoHygienic
      hR.guar.cryptoHygienic) (not_mem_undWrite_of_memorySafe hR.guar.memorySafe) u (Nat.le_of_lt hu)).1
  have hd : ((State.empty dom dR).after (run.take u)).durRegion = dR := empty_after_durRegion _ _ _ (fun snap hmem => not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic snap (List.mem_of_mem_take hmem))
  have hkeep := keepsIn_alloc hv.labels c base size lb kd p du ly ex shp
  rw [hd, hlen] at hkeep
  rw [hkeep]

theorem crypto_keepsAt_run_fresh {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {u : Nat} {c : Ctx} {base size lb : Nat} {kd : Kind} {p du : Nat} {ly : Nat → Option (Nat × Nat)} {ex : Bool}
    {content : Loc → Nat}
    (hr : run[u]? = some (.allocFresh c base size lb kd p du ly ex shp content)) :
    (readX dom dR ua run).KeepsAt u ↔ ((State.empty dom dR).after (run.take u)).keeps c base size lb kd ex = true := by
  have hu : u < run.length := (List.getElem?_eq_some_iff.mp hr).1
  have hru : run[u] = .allocFresh c base size lb kd p du ly ex shp content := by
    rw [List.getElem?_eq_getElem hu] at hr
    exact Option.some.inj hr
  have hlen := readRun_take_length (State.empty dom dR) run (Nat.le_of_lt hu)
  have hlen1 := readRun_take_length (State.empty dom dR) run (Nat.succ_le_of_lt hu)
  have hpre : ∀ i, i < (readRun (State.empty dom dR) [] (run.take (u + 1))).length →
      (readRun (State.empty dom dR) [] run)[i]? = (readRun (State.empty dom dR) [] (run.take (u + 1)))[i]? :=
    fun i hi => reading_get_prefix _ run (by rw [hlen1] at hi; exact hi) (Nat.succ_le_of_lt hu)
  have hk := keepsAt_iff (ua := ua) (dom := dom) (dR := dR) hpre (u := u) (by rw [hlen1]; omega)
  rw [hk, take_succ_get hu, readRun_snoc, hru]
  have hv := (vis_run dom run hR.guar.memorySafe (hR.guar.faithful hR.coh) (not_mem_restore_of_cryptoHygienic
      hR.guar.cryptoHygienic) (not_mem_undWrite_of_memorySafe hR.guar.memorySafe) u (Nat.le_of_lt hu)).1
  have hd : ((State.empty dom dR).after (run.take u)).durRegion = dR := empty_after_durRegion _ _ _ (fun snap hmem => not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic snap (List.mem_of_mem_take hmem))
  have hkeep := keepsIn_allocFresh hv.labels c base size lb kd p du ly ex shp content
  rw [hd, hlen] at hkeep
  rw [hkeep]

/-- A's cover of a word by the cell of an erasure's handle is B's cover of that word. -/
theorem crypto_covers_of_erase {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {u : Nat} {c : Ctx} {via : Cap} {dest : Loc} (hr : run[u]? = some (.erase c via))
    (hc : ∃ cell, ((State.empty dom dR).after (run.take u)).cells via.loc = some cell ∧
      via.loc ≤ dest ∧ dest < via.loc + cell.size) :
    (readX dom dR ua run).Covers (toHandle via) dest := by
  have hul : u < run.length := (List.getElem?_eq_some_iff.mp hr).1
  obtain ⟨_, cell, hcell, _, hgen⟩ := usable_of_use hR hr rfl
  obtain ⟨n', c', du', shp', _, he'⟩ := cells_created_kind dom run (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) u (Nat.le_of_lt hul) via.loc cell hcell
  rcases he' with he' | ⟨cv', he'⟩
  · have hn' : (readX dom dR ua run).event n' = some (.alloc c' via.loc cell.size via.gen cell.owner cell.label
        (toCellKind cell.kind cell.exec) cell.purpose du' cell.layout shp') := by
      show (readRun (State.empty dom dR) [] run)[n']? = _
      rw [he', hgen]
    obtain ⟨cell', hc', h1, h2⟩ := hc
    rw [hcell] at hc'
    cases hc'
    exact ⟨n', cell.size, cell.owner, cell.label, toCellKind cell.kind cell.exec, cell.purpose,
      Or.inl ⟨c', du', cell.layout, shp', hn'⟩, h1, h2⟩
  · have hn' : (readX dom dR ua run).event n' = some (.allocFresh c' via.loc cell.size via.gen cell.owner cell.label
        (toCellKind cell.kind cell.exec) cell.purpose du' cell.layout shp' cv') := by
      show (readRun (State.empty dom dR) [] run)[n']? = _
      rw [he', hgen]
    obtain ⟨cell', hc', h1, h2⟩ := hc
    rw [hcell] at hc'
    cases hc'
    exact ⟨n', cell.size, cell.owner, cell.label, toCellKind cell.kind cell.exec, cell.purpose,
      Or.inr ⟨c', du', cell.layout, shp', cv', hn'⟩, h1, h2⟩

/-- A step of A that reconverges a word (`Step.writeConverges`) reconverges it in B's reading
    (`ConvergesAt`, the same set). -/
theorem crypto_convergesAt_of_writeConverges {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {k : Nat} {dest : Loc} {r : Step} (hr : run[k]? = some r)
    (hc : r.writeConverges ((State.empty dom dR).after (run.take k)) dest) :
    (readX dom dR ua run).ConvergesAt k dest := by
  cases r with
  | access c via ev a d =>
      simp only [Step.writeConverges] at hc
      exact Or.inl ⟨_, _, _, _, ev_of_run hr, hc.1, hc.2⟩
  | alloc c base size lb kd p du ly ex shp =>
      simp only [Step.writeConverges] at hc
      have hz : (readX dom dR ua run).Zeroes k dest :=
        Or.inl ⟨_, _, _, _, _, _, _, _, _, _, shp, ev_of_run hr, hc.2.1, hc.2.2,
          fun hk => absurd ((crypto_keepsAt_run hR hr).mp hk) (by rw [hc.1]; exact Bool.false_ne_true)⟩
      exact Or.inr (Or.inl hz)
  | allocFresh c base size lb kd p du ly ex shp content =>
      simp only [Step.writeConverges] at hc
      have hf : (readX dom dR ua run).FreshAt k dest :=
        ⟨_, _, _, _, _, _, _, _, _, _, shp, content, ev_of_run hr, hc.2.1, hc.2.2,
          fun hk => absurd ((crypto_keepsAt_run_fresh hR hr).mp hk) (by rw [hc.1]; exact Bool.false_ne_true)⟩
      exact Or.inr (Or.inr (Or.inl hf))
  | erase c via =>
      simp only [Step.writeConverges] at hc
      exact Or.inr (Or.inl (Or.inr ⟨c, toHandle via, ev_of_run hr, crypto_covers_of_erase hR hr hc⟩))
  | fault l' v =>
      simp only [Step.writeConverges] at hc
      subst hc
      exact Or.inr (Or.inr (Or.inr ⟨v, ev_of_run hr⟩))
  | _ => simp only [Step.writeConverges] at hc


end Gabbro.Core.AB
