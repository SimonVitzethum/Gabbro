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
variable {dR : Option (Nat × Nat)}
/-- The cell of a handle B finds held at `i` was created before `i` in happens-before. -/
theorem created_hb_of_holds {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {c : Ctx} {h : Handle} {i : Nat} (hh : (readX dom dR run).Holds c h i) :
    ∃ a size o lb kd p, (readX dom dR run).Created a h.base size h.gen o lb kd p ∧ Hb (readX dom dR run) a i := by
  obtain ⟨s, hsi, hg, _⟩ := hh
  rcases hg with ⟨size, o, lb, kd, p, du, ly, hes, _⟩ | ⟨d, a, hes⟩ | ⟨d, hes⟩ | ⟨h0, hes, hb0, hg0, _⟩ |
    ⟨c3, hs3, hes, _, hm3⟩
  rotate_left 4
  · obtain ⟨hsl, hst⟩ := reading_at (hes : (readRun (State.empty dom dR) [] run)[s]? = _)
    obtain ⟨hrr, hhs⟩ := readStep_preempt_inv hst.symm
    rw [hhs] at hm3
    obtain ⟨cap0, hcap0, hch⟩ := List.mem_map.mp hm3
    obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := created_preempt hR s
      (fun k _ r cap hr hu => created_hb hR (k + 1) k (Nat.lt_succ_self k) r cap hr hu) s (Nat.le_refl s) _ c3 cap0
      (by rw [List.getElem?_eq_getElem hsl, hrr]) hcap0
    rw [show cap0.loc = h.base from congrArg Handle.base hch, show cap0.gen = h.gen from congrArg Handle.gen hch] at hcr
    exact ⟨a0, size, o, lb, kd, p, hcr, Hb.trans hb hsi⟩
  · exact ⟨s, size, o, lb, kd, p, ⟨c, du, ly, hes⟩, hsi⟩
  · obtain ⟨cap, a', hrs, hcap⟩ := run_grant_of hes
    obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := created_hb hR (s + 1) s (Nat.lt_succ_self s) _ cap hrs rfl
    rw [show cap.loc = h.base from congrArg Handle.base hcap, show cap.gen = h.gen from congrArg Handle.gen hcap] at hcr
    exact ⟨a0, size, o, lb, kd, p, hcr, Hb.trans hb hsi⟩
  · obtain ⟨cap, hrs, hcap⟩ := run_share_of hes
    obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := created_hb hR (s + 1) s (Nat.lt_succ_self s) _ cap hrs rfl
    rw [show cap.loc = h.base from congrArg Handle.base hcap, show cap.gen = h.gen from congrArg Handle.gen hcap] at hcr
    exact ⟨a0, size, o, lb, kd, p, hcr, Hb.trans hb hsi⟩
  · obtain ⟨via, hrs, hvia⟩ := run_protect_of hes
    obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := created_hb hR (s + 1) s (Nat.lt_succ_self s) _ via hrs rfl
    rw [show via.loc = h.base from (congrArg Handle.base hvia).trans hb0,
      show via.gen = h.gen from (congrArg Handle.gen hvia).trans hg0] at hcr
    exact ⟨a0, size, o, lb, kd, p, hcr, Hb.trans hb hsi⟩
theorem toCellKind_key {k : Kind} {e : Bool} (h : toCellKind k e = .key) : k = .key := by
  cases e <;> cases k <;> first | rfl | cases h
/-- A cell A keeps at `τ` with a generation matching a creation B finds was created with A's kind. -/
theorem created_kind {dom : Ctx → Domain} {run : Run} {τ : Nat} (hτ : τ ≤ run.length) {base : Loc} {cell : Cell}
    (hc : ((State.empty dom dR).after (run.take τ)).cells base = some cell) {n size o lb : Nat} {k : CellKind} {p : Nat}
    (hcr : (readX dom dR run).Created n base size cell.gen o lb k p) : k = toCellKind cell.kind cell.exec := by
  obtain ⟨n', c', du', hn', he'⟩ := cells_created_kind dom run τ hτ base cell hc
  obtain ⟨c'', du'', ly'', he⟩ := hcr
  by_cases hnn : n = n'
  · subst hnn
    have : (readRun (State.empty dom dR) [] run)[n]? = _ := he
    rw [he'] at this
    injection this with h
    injection h with _ _ _ _ _ _ hk
    exact hk.symm
  · exact (reading_freshGen _ run dom n n' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hnn he he').elim
theorem apply_nonces_mono {x : (Loc × Nat) × Nat} (s : State) (r : Step) (h : x ∈ s.noncesSeen) :
    x ∈ (Step.apply s r).noncesSeen := by
  cases r with
  | crypto c key nonce p a d =>
    cases nonce with
    | none => exact h
    | some n => exact List.mem_cons_of_mem _ h
  | _ => exact h
/-- A nonce value an operation of A used with a key stays seen. -/
theorem nonce_seen {dom : Ctx → Domain} {run : Run} {k : Nat} {c : Ctx} {key : Cap} {n : Loc} {p : Nat}
    {a : Option Msg} {d : Nat} (hk : run[k]? = some (.crypto c key (some n) p a d)) :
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
    exact apply_nonces_mono _ _ (ih (by omega))
theorem apply_keysUsed_mono {x : Loc × Nat} (s : State) (r : Step) (h : x ∈ s.keysUsed) :
    x ∈ (Step.apply s r).keysUsed := by
  cases r with
  | crypto c key nonce p a d => exact List.mem_cons_of_mem _ h
  | _ => exact h
theorem apply_keysOnce_mono {x : Loc × Nat} (s : State) (r : Step) (h : x ∈ s.keysOnce) :
    x ∈ (Step.apply s r).keysOnce := by
  cases r with
  | crypto c key nonce p a d =>
    cases nonce with
    | none => exact List.mem_cons_of_mem _ h
    | some n => exact h
  | _ => exact h
/-- A key an operation of A used stays used. -/
theorem key_used {dom : Ctx → Domain} {run : Run} {k : Nat} {c : Ctx} {key : Cap} {nonce : Option Loc} {p : Nat}
    {a : Option Msg} {d : Nat} (hk : run[k]? = some (.crypto c key nonce p a d)) :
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
    exact apply_keysUsed_mono _ _ (ih (by omega))
/-- A key an operation of A used without a nonce stays marked as such. -/
theorem key_once {dom : Ctx → Domain} {run : Run} {k : Nat} {c : Ctx} {key : Cap} {p : Nat}
    {a : Option Msg} {d : Nat} (hk : run[k]? = some (.crypto c key none p a d)) :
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
    exact apply_keysOnce_mono _ _ (ih (by omega))
theorem run_crypto_of {dom : Ctx → Domain} {run : Run} {k : Nat} {c : Ctx} {key : Handle}
    {nonce : Option (Nat × Nat)} {p : Nat} {algo : Option Nat} {d : Nat} {nf : Option Nat}
    (he : (readX dom dR run).event k = some (.crypto c key nonce p algo d nf)) :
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
    (he : (readX dom dR run).event k = some (.wrap c key dest)) :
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
    (hpos : 0 < cell.size) :
    ∃ n size owner label, (readX dom dR run).Created n (toHandle key).base size (toHandle key).gen owner label .key
      cell.purpose ∧ 0 < size := by
  have hil : i < run.length := (List.getElem?_eq_some_iff.mp hr).1
  obtain ⟨_, cell', hcell', _, hgen⟩ := usable_of_use hR hr hu
  rw [hcell] at hcell'
  cases hcell'
  obtain ⟨n', c', du', _, he'⟩ := cells_created_kind dom run i (Nat.le_of_lt hil) key.loc cell hcell
  rw [hkind] at he'
  refine ⟨n', cell.size, cell.owner, cell.label, ⟨c', du', cell.layout, ?_⟩, hpos⟩
  show (readRun (State.empty dom dR) [] run)[n']? = _
  rw [he']
  show some (Ev.alloc c' key.loc cell.size cell.gen cell.owner cell.label .key cell.purpose du' cell.layout) =
    some (Ev.alloc c' key.loc cell.size key.gen cell.owner cell.label .key cell.purpose du' cell.layout)
  rw [hgen]
/-- The reading of a run of A keeps cryptographic hygiene. -/
/-- B reads an allocation of a run of A as the durable cell created again exactly when A keeps its
    contents. This is `keepsAt_run` of `Agree.Erasure`, stated here because the wrap clauses below
    precede that module. -/
theorem crypto_keepsAt_run {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {u : Nat} {c : Ctx} {base size lb : Nat} {kd : Kind} {p du : Nat} {ly : Nat → Option (Nat × Nat)} {ex : Bool}
    (hr : run[u]? = some (.alloc c base size lb kd p du ly ex)) :
    (readX dom dR run).KeepsAt u ↔ ((State.empty dom dR).after (run.take u)).keeps c base size lb kd ex = true := by
  have hu : u < run.length := (List.getElem?_eq_some_iff.mp hr).1
  have hru : run[u] = .alloc c base size lb kd p du ly ex := by
    rw [List.getElem?_eq_getElem hu] at hr
    exact Option.some.inj hr
  have hlen := readRun_take_length (State.empty dom dR) run (Nat.le_of_lt hu)
  have hlen1 := readRun_take_length (State.empty dom dR) run (Nat.succ_le_of_lt hu)
  have hpre : ∀ i, i < (readRun (State.empty dom dR) [] (run.take (u + 1))).length →
      (readRun (State.empty dom dR) [] run)[i]? = (readRun (State.empty dom dR) [] (run.take (u + 1)))[i]? :=
    fun i hi => reading_get_prefix _ run (by rw [hlen1] at hi; exact hi) (Nat.succ_le_of_lt hu)
  have hk := keepsAt_iff (dom := dom) (dR := dR) hpre (u := u) (by rw [hlen1]; omega)
  rw [hk, take_succ_get hu, readRun_snoc, hru]
  have hv := (vis_run dom run hR.guar.memorySafe u (Nat.le_of_lt hu)).1
  have hd : ((State.empty dom dR).after (run.take u)).durRegion = dR := empty_after_durRegion _ _ _
  have hkeep := keepsIn_alloc hv.labels c base size lb kd p du ly ex
  rw [hd, hlen] at hkeep
  rw [hkeep]

/-- A's cover of a word by the cell of an erasure's handle is B's cover of that word. -/
theorem crypto_covers_of_erase {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {u : Nat} {c : Ctx} {via : Cap} {dest : Loc} (hr : run[u]? = some (.erase c via))
    (hc : ∃ cell, ((State.empty dom dR).after (run.take u)).cells via.loc = some cell ∧
      via.loc ≤ dest ∧ dest < via.loc + cell.size) :
    (readX dom dR run).Covers (toHandle via) dest := by
  have hul : u < run.length := (List.getElem?_eq_some_iff.mp hr).1
  obtain ⟨_, cell, hcell, _, hgen⟩ := usable_of_use hR hr rfl
  obtain ⟨n', c', du', _, he'⟩ := cells_created_kind dom run u (Nat.le_of_lt hul) via.loc cell hcell
  have hn' : (readX dom dR run).event n' = some (.alloc c' via.loc cell.size via.gen cell.owner cell.label
      (toCellKind cell.kind cell.exec) cell.purpose du' cell.layout) := by
    show (readRun (State.empty dom dR) [] run)[n']? = _
    rw [he', hgen]
  obtain ⟨cell', hc', h1, h2⟩ := hc
  rw [hcell] at hc'
  cases hc'
  exact ⟨n', cell.size, cell.owner, cell.label, toCellKind cell.kind cell.exec, cell.purpose,
    ⟨c', du', cell.layout, hn'⟩, h1, h2⟩

/-- A step of A that settles a word and its durable contents (`Step.writeConverges`) is an update of
    that word in B's reading. -/
theorem crypto_updates_of_converges {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {k : Nat} {dest : Loc} {r : Step} (hr : run[k]? = some r)
    (hc : r.writeConverges ((State.empty dom dR).after (run.take k)) dest) :
    (readX dom dR run).Updates k dest := by
  cases r with
  | access c via ev a d =>
      simp only [Step.writeConverges] at hc
      exact Or.inl ⟨_, _, _, _, ev_of_run hr, hc.1, hc.2⟩
  | alloc c base size lb kd p du ly ex =>
      simp only [Step.writeConverges] at hc
      exact Or.inr (Or.inl (Or.inl ⟨_, _, _, _, _, _, _, _, _, _, ev_of_run hr, hc.2.1, hc.2.2,
        fun hk => absurd ((crypto_keepsAt_run hR hr).mp hk) (by rw [hc.1]; exact Bool.false_ne_true)⟩))
  | erase c via =>
      simp only [Step.writeConverges] at hc
      exact Or.inr (Or.inl (Or.inr ⟨c, toHandle via, ev_of_run hr, crypto_covers_of_erase hR hr hc⟩))
  | fault l' v =>
      simp only [Step.writeConverges] at hc
      subst hc
      exact Or.inr (Or.inr ⟨v, ev_of_run hr⟩)
  | _ => simp only [Step.writeConverges] at hc; cases hc

theorem agree_cryptoHygiene {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run) :
    CryptoHygiene (readX dom dR run) := by
  refine ⟨fun i h e a d he n size owner label purpose hcr => ?_, fun i c key nonce purpose algo d nf he => ?_,
    fun i c key dest he => ?_, fun i c a b dur fa fb he => ?_, fun i c key dest j h e a d he hj hb hloc hw => ?_,
    fun i c key dest j c' a b dur fa fb he hj hb hor => ?_,
    fun i c key dest j c' hh he hj hb hloc => ?_⟩
  · -- no access touches a key cell
    obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
    have hget : run[i]? = some run[i] := List.getElem?_eq_getElem hk
    have hcy := allSteps_at hR.guar.cryptoHygienic.1 hk
    have hms := allSteps_at hR.guar.memorySafe hk
    revert hs hcy hms hget
    generalize run[i] = st
    intro hs hget hcy hms
    cases st with
    | access c v ev a' d' =>
      injection hs with hh _ _ _
      obtain ⟨⟨_, cell, hcell, _, hgen⟩, _⟩ := hms
      rw [hh] at hcr
      have hcr' : (readX dom dR run).Created n v.loc size cell.gen owner label .key purpose := by
        rw [← hgen]; exact hcr
      exact hcy cell hcell (toCellKind_key (created_kind (Nat.le_of_lt hk) hcell hcr').symm)
    | _ => cases hs
  · obtain ⟨key', nonce', algo', hr, hkey, hn, ha⟩ := run_crypto_of he
    have hil : i < run.length := (List.getElem?_eq_some_iff.mp hr).1
    have hcy := allSteps_at hR.guar.cryptoHygienic.1 hil
    rw [List.getElem?_eq_getElem hil] at hr
    rw [Option.some.inj hr] at hcy
    rw [← List.getElem?_eq_getElem hil] at hr
    obtain ⟨⟨cell, hcell, hkind, hpurp, hkpos⟩, halgo, hnon, _, hused⟩ := hcy
    refine ⟨?_, by rw [ha, halgo]; rfl, ?_, fun nl v hnv => ?_⟩
    · rw [← hkey, ← hpurp]
      exact key_created hR hr rfl hcell hkind hkpos
    · intro hnone j c' key'' nonce'' purpose' algo'' d' nf'' hne hej
      rcases Classical.em (key''.base = key.base) with hkb | hkb
      · rcases Classical.em (key''.gen = key.gen) with hkg | hkg
        · exfalso
          have hn0 : nonce' = none := by
            cases nonce' with
            | none => rfl
            | some _ => rw [hn] at hnone; cases hnone
          subst hn0
          obtain ⟨K, NJ, AJ, hrj, hK, _, _⟩ := run_crypto_of hej
          have hjl : j < run.length := (List.getElem?_eq_some_iff.mp hrj).1
          have hKl : K.loc = key'.loc := by
            have := hkb
            rw [← hK, ← hkey] at this
            exact this
          have hKg : K.gen = key'.gen := by
            have := hkg
            rw [← hK, ← hkey] at this
            exact this
          rcases Nat.lt_or_gt_of_ne hne with hji | hij
          · have hs := key_used (dR := dR) (dom := dom) hrj (i - (j + 1)) (by omega)
            rw [show j + 1 + (i - (j + 1)) = i by omega, hKl, hKg] at hs
            exact hused rfl hs
          · have hcyj := allSteps_at hR.guar.cryptoHygienic.1 hjl
            rw [List.getElem?_eq_getElem hjl] at hrj
            rw [Option.some.inj hrj] at hcyj
            obtain ⟨_, _, _, honcej, _⟩ := hcyj
            have hs := key_once (dR := dR) (dom := dom) hr (j - (i + 1)) (by omega)
            rw [show i + 1 + (j - (i + 1)) = j by omega, ← hKl, ← hKg] at hs
            exact honcej hs
        · exact Or.inr hkg
      · exact Or.inl hkb
    · rw [hn] at hnv
      cases nonce' with
      | none => cases hnv
      | some nl0 =>
        have hnv' : (nl0, ((State.empty dom dR).after (run.take i)).word nl0) = (nl, v) := Option.some.inj hnv
        injection hnv' with hnl hv
        subst hnl hv
        obtain ⟨⟨ncell, hnc, hnk, hpos⟩, hnotseen⟩ := hnon nl0 rfl
        have hHolds : ∃ hn, (readX dom dR run).Holds c hn i ∧ hn.base = nl0 ∧
            (readX dom dR run).LiveAt i hn.base hn.gen ∧
            ∃ n size owner label p, (readX dom dR run).Created n nl0 size hn.gen owner label .nonce p ∧ 0 < size := by
          have hms := allSteps_at hR.guar.memorySafe hil
          rw [List.getElem?_eq_getElem hil] at hr
          rw [Option.some.inj hr] at hms
          rw [← List.getElem?_eq_getElem hil] at hr
          obtain ⟨ncap, hncU, hncl⟩ := hms.2 nl0 rfl
          obtain ⟨g, hg, hgive, hnone⟩ := held_inv dom run dom i (Nat.le_of_lt hil) c ncap hncU.1
            (notEnded_of_use hR hr (rfl : (Step.crypto c key' (some nl0) _ _ _).capUsed = some key'))
          have hholds := holds_of_given hR.sw (Nat.le_refl i) (ev_of_run hr) (Or.inl ⟨rfl, rfl⟩)
            (fun l _ h1 h2 _ => absurd h2 (by omega)) hg hgive hnone
          have hcrN : ∃ n size owner label p,
              (readX dom dR run).Created n nl0 size (toHandle ncap).gen owner label .nonce p ∧ 0 < size := by
            obtain ⟨_, cell, hcell, _, hgen⟩ := hncU
            rw [hncl, hnc] at hcell
            cases hcell
            obtain ⟨n', c'', du', _, he'⟩ := cells_created_kind dom run i (Nat.le_of_lt hil) nl0 ncell hnc
            rw [hnk] at he'
            exact ⟨n', ncell.size, ncell.owner, ncell.label, ncell.purpose,
              ⟨c'', du', ncell.layout, by rw [show (toHandle ncap).gen = ncell.gen from hgen]; exact he'⟩, hpos⟩
          refine ⟨toHandle ncap, hholds, hncl, ?_, hcrN⟩
          obtain ⟨a0, size, o, lb, kd, p0, hcr, hb0⟩ := created_hb_holds hR hholds
          obtain ⟨_, cell, hcell, hlive, hgen⟩ := hncU
          have hcr' := hcr
          rw [show (toHandle ncap).gen = cell.gen from hgen] at hcr'
          have hnc := noCrash_of_live hR (Nat.le_of_lt hil) hcell hlive hcr'
          refine ⟨a0, size, o, lb, kd, p0, hcr, hb0, hnc, fun f hf => ?_⟩
          rcases Nat.lt_trichotomy f i with hlt | heq | hgt
          · exact (noEnds dom run hR.guar.memorySafe (Nat.le_of_lt hil) hcell hgen.symm hlive f hlt hf).elim
          · exact Or.inl heq
          · right
            obtain ⟨hfl, c', via, hb', hg', hr'⟩ := ends_step hf
            have hend : (run[f]?).bind Step.capEnded = some via := by
              rw [List.getElem?_eq_getElem hfl]
              rcases hr' with ⟨d', hr'⟩ | hr' | hr' <;> rw [hr'] <;> rfl
            by_cases hkf : StepHb run i f
            · exact stepHb_read hR hkf
            · exact (hR.guar.raceFree.1 i f (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨_, _, _, _, _, _, via, hr, hend, hb'.trans hncl, hgt, hkf⟩))))))))).elim
        have hReads := cryptoNonce_reads hR (show (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).event i =
            some (.crypto c key (some (nl0, ((State.empty dom dR).after (run.take i)).word nl0)) purpose algo d nf) from by
          rw [← hn.trans hnv]
          exact he)
        refine ⟨hHolds, hReads, fun j c' key'' nonce'' purpose' algo'' d' nf'' hne hej hkb hkg nl' hn'' => ?_⟩
        · obtain ⟨K, NJ, AJ, hrj, hK, hNJ, _⟩ := run_crypto_of hej
          have hjl : j < run.length := (List.getElem?_eq_some_iff.mp hrj).1
          have hKl : K.loc = key'.loc := by
            have := hkb
            rw [← hK, ← hkey] at this
            exact this
          have hKg : K.gen = key'.gen := by
            have := hkg
            rw [← hK, ← hkey] at this
            exact this
          rw [hNJ] at hn''
          cases NJ with
          | none => cases hn''
          | some nlj =>
            have hn2 : (nlj, ((State.empty dom dR).after (run.take j)).word nlj) =
                (nl', ((State.empty dom dR).after (run.take i)).word nl0) := Option.some.inj hn''
            injection hn2 with _ hw
            rcases Nat.lt_or_gt_of_ne hne with hji | hij
            · have hs := nonce_seen (dR := dR) (dom := dom) hrj (i - (j + 1)) (by omega)
              rw [show j + 1 + (i - (j + 1)) = i by omega, hKl, hKg, hw] at hs
              exact hnotseen hs
            · have hcyj := allSteps_at hR.guar.cryptoHygienic.1 hjl
              rw [List.getElem?_eq_getElem hjl] at hrj
              rw [Option.some.inj hrj] at hcyj
              obtain ⟨_, _, hnj, _⟩ := hcyj
              obtain ⟨_, hnotj⟩ := hnj nlj rfl
              have hs := nonce_seen (dR := dR) (dom := dom) hr (j - (i + 1)) (by omega)
              rw [show i + 1 + (j - (i + 1)) = j by omega] at hs
              rw [hKl, hKg, hw] at hnotj
              exact hnotj hs
  · obtain ⟨key', hr, hkey⟩ := run_wrap_of he
    have hil : i < run.length := (List.getElem?_eq_some_iff.mp hr).1
    have hcy := allSteps_at hR.guar.cryptoHygienic.1 hil
    have hms := allSteps_at hR.guar.memorySafe hil
    rw [List.getElem?_eq_getElem hil] at hr
    rw [Option.some.inj hr] at hcy hms
    rw [← List.getElem?_eq_getElem hil] at hr
    obtain ⟨⟨cell, hcell, hkind, hkpos⟩, dcell2, hdc2, hdk, hdnd⟩ := hcy
    obtain ⟨_, dcell, hdc, hdl, hpos, hdex, dcap, hdU, hdloc, hdw⟩ := hms
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨n, size, owner, label, hc, hsz⟩ := key_created hR hr rfl hcell hkind hkpos
      rw [← hkey]
      exact ⟨n, size, owner, label, cell.purpose, hc, hsz⟩
    · obtain ⟨n', c'', du', _, he'⟩ := cells_created_kind dom run i (Nat.le_of_lt hil) dest dcell hdc
      -- the wrapping context holds a handle of the cell
      obtain ⟨g, hg, hgive, hnone⟩ := held_inv dom run dom i (Nat.le_of_lt hil) c dcap hdU.1
        (notEnded_of_use hR hr (rfl : (Step.wrap c key' dest).capUsed = some key'))
      have hholds := holds_of_given hR.sw (Nat.le_refl i) (ev_of_run hr) (Or.inl ⟨rfl, rfl⟩)
        (fun l _ h1 h2 _ => absurd h2 (by omega)) hg hgive hnone
      obtain ⟨_, cell'', hc'', _, hg''⟩ := hdU
      rw [hdloc, hdc] at hc''
      cases hc''
      refine ⟨dest, dcell.size, dcell.gen, dcell.owner, dcell.label, toCellKind dcell.kind dcell.exec, dcell.purpose, n',
        ⟨c'', du', dcell.layout, he'⟩, rfl, hpos, ?_, ?_,
        toHandle dcap, hholds, hdloc, hg'', hdw⟩
      rotate_left
      · have hk : dcell.kind = .data := by
          rw [hdc] at hdc2
          cases hdc2
          exact hdk
        rw [hdex, hk]
        rfl
      obtain ⟨a, size, o, lb, kd, p, hcr, hb⟩ := created_hb_of_holds hR hholds
      have hcr' : (readX dom dR run).Created a dest size dcell.gen o lb kd p := by
        rw [← hdloc, ← hg'']; exact hcr
      refine ⟨a, size, o, lb, kd, p, hcr', hb, noCrash_of_live hR (Nat.le_of_lt hil) hdc hdl hcr',
        fun f hf => ?_⟩
      rcases Nat.lt_trichotomy f i with hlt | heq | hgt
      · exact (noEnds dom run hR.guar.memorySafe (Nat.le_of_lt hil) hdc rfl hdl f hlt hf).elim
      · exact Or.inl heq
      · right
        obtain ⟨hfl, c', via, hvb, _, hrf⟩ := ends_step hf
        have hend : (run[f]?).bind Step.capEnded = some via := by
          rw [List.getElem?_eq_getElem hfl]
          rcases hrf with ⟨d, hrf⟩ | hrf | hrf <;> rw [hrf] <;> rfl
        by_cases hif : StepHb run i f
        · exact stepHb_read hR hif
        · exact (hR.guar.raceFree.1 i f (Or.inr (Or.inr (Or.inl ⟨c, key', dest, via, hr, hend, hvb, hgt, hif⟩)))).elim
    · show (match (readX dom dR run).durRegion with
        | some (b, n) => ¬ (b ≤ dest ∧ dest < b + n)
        | none => True)
      cases hdR : dR with
      | none => trivial
      | some bn =>
        obtain ⟨b, n⟩ := bn
        intro hcon
        have hreg : ((State.empty dom dR).after (run.take i)).durRegion = dR := by
          have hgen : ∀ (s : State) (steps : Run), (s.after steps).durRegion = s.durRegion := by
            intro s steps
            induction steps generalizing s with
            | nil => rfl
            | cons r rest ih =>
              show ((Step.apply s r).after rest).durRegion = s.durRegion
              rw [ih]
              cases r <;> rfl
          exact hgen _ _
        have key : (match ((State.empty dom dR).after (run.take i)).durRegion with
          | some (b, n) => decide (b ≤ dest ∧ dest < b + n)
          | none => false) = false := hdnd
        rw [hreg, hdR] at key
        simp only [decide_eq_false_iff_not] at key
        exact key hcon
  · constructor <;> intro n size owner label purpose hcr
    · obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
      have hget : run[i]? = some run[i] := List.getElem?_eq_getElem hk
      have hcy := allSteps_at hR.guar.cryptoHygienic.1 hk
      have hms := allSteps_at hR.guar.memorySafe hk
      revert hs hcy hms hget
      generalize run[i] = st
      intro hs hget hcy hms
      cases st with
      | ctEq c' A B du =>
        injection hs with _ ha _ _ _ _
        obtain ⟨⟨_, cell, hcell, _, hgen⟩, _⟩ := hms
        rw [ha] at hcr
        have hcr' : (readX dom dR run).Created n A.loc size cell.gen owner label .key purpose := by
          rw [← hgen]; exact hcr
        exact hcy.1 cell hcell (toCellKind_key (created_kind (Nat.le_of_lt hk) hcell hcr').symm)
      | _ => cases hs
    · obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
      have hget : run[i]? = some run[i] := List.getElem?_eq_getElem hk
      have hcy := allSteps_at hR.guar.cryptoHygienic.1 hk
      have hms := allSteps_at hR.guar.memorySafe hk
      revert hs hcy hms hget
      generalize run[i] = st
      intro hs hget hcy hms
      cases st with
      | ctEq c' A B du =>
        injection hs with _ _ hb _ _ _
        obtain ⟨_, ⟨_, cell, hcell, _, hgen⟩, _⟩ := hms
        rw [hb] at hcr
        have hcr' : (readX dom dR run).Created n B.loc size cell.gen owner label .key purpose := by
          rw [← hgen]; exact hcr
        exact hcy.2 cell hcell (toCellKind_key (created_kind (Nat.le_of_lt hk) hcell hcr').symm)
      | _ => cases hs
  · obtain ⟨key', hrw, _⟩ := run_wrap_of he
    obtain ⟨c₁, via₁, E, a₁, d₁, hra, hlocE, _, hkindE, _⟩ := run_access_of hj
    obtain ⟨k, r, hik, hkj, hrk, hconv⟩ :=
      hR.guar.cryptoHygienic.2.1 i j c key' dest c₁ via₁ E a₁ d₁ hrw hra (hR.hb i j hb)
        (by rw [← hlocE]; exact hloc) (by rw [← hkindE]; exact hw)
    exact ⟨k, crypto_updates_of_converges hR hrk hconv, hik, hkj⟩
  · obtain ⟨key', hrw, _⟩ := run_wrap_of he
    obtain ⟨hk, hs⟩ := reading_at (hj : (readRun (State.empty dom dR) [] run)[j]? = _)
    obtain ⟨a', b', hrj, ha, hb'⟩ := readStep_ctEq_inv hs.symm
    have hgetj : run[j]? = some (Step.ctEq c' a' b' dur) := by
      rw [List.getElem?_eq_getElem hk, hrj]
    have hor2 : ((a'.loc = dest ∧ b'.loc ≠ dest) ∨ (b'.loc = dest ∧ a'.loc ≠ dest)) := by
      have h1 : a'.loc = a.base := by rw [← ha]; rfl
      have h2 : b'.loc = b.base := by rw [← hb']; rfl
      rw [h1, h2]; exact hor
    obtain ⟨k, r, hik, hkj, hrk, hconv⟩ :=
      hR.guar.cryptoHygienic.2.2.1 i j c key' dest c' a' b' dur hrw hgetj (hR.hb i j hb) hor2
    exact ⟨k, crypto_updates_of_converges hR hrk hconv, hik, hkj⟩
  · obtain ⟨key', hrw, _⟩ := run_wrap_of he
    obtain ⟨hk, hs⟩ := reading_at (hj : (readRun (State.empty dom dR) [] run)[j]? = _)
    obtain ⟨via', hrj, hv⟩ := readStep_persist_inv hs.symm
    have hgetj : run[j]? = some (Step.persist c' via') := by
      rw [List.getElem?_eq_getElem hk, hrj]
    have hvia : via'.loc = dest := by
      subst hv
      exact hloc
    obtain ⟨k, r, hik, hkj, hrk, hconv⟩ :=
      hR.guar.cryptoHygienic.2.2.2 i j c key' dest c' via' hrw hgetj (hR.hb i j hb) hvia
    exact ⟨k, crypto_updates_of_converges hR hrk hconv, hik, hkj⟩
end Gabbro.Core.AB
