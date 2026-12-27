module
public import Core.Trusted.Proofs.AB.Agree.CryptoFacts
/- A and B agree on cryptographic hygiene: the facts of `CryptoFacts` carry each clause of B to its clause in A. -/
@[expose] public section
namespace Gabbro.Core.AB
open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- The reading of a run of A keeps cryptographic hygiene. -/
theorem agree_cryptoHygiene {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run) :
    CryptoHygiene (readX dom dR ua run) := by
  refine ⟨fun i h e a d he n size owner label purpose hcr => ?_, fun i c key nonce purpose algo d nf he => ?_,
    fun i c key dest he => ?_, fun i c a b dur fa fb told he => ?_, fun i c key dest j h e a d he hj hb hloc hw => ?_,
    fun i c key dest j c' a b dur fa fb told he hj hb hor => ?_,
    ⟨⟨fun i c key dest j c' hh he hj hb hloc => ?_, fun i he => ?_⟩, fun i he => ?_⟩⟩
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
      have hcr' : (readX dom dR ua run).Created n v.loc size cell.gen owner label .key purpose := by
        rw [← hgen]; exact hcr
      exact hcy cell hcell (toCellKind_key (created_kind
          (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (Nat.le_of_lt hk) hcell hcr').symm)
    | _ => cases hs
  · obtain ⟨key', nonce', algo', hr, hkey, hn, ha⟩ := run_crypto_of he
    have hil : i < run.length := (List.getElem?_eq_some_iff.mp hr).1
    have hcy := allSteps_at hR.guar.cryptoHygienic.1 hil
    rw [List.getElem?_eq_getElem hil] at hr
    rw [Option.some.inj hr] at hcy
    rw [← List.getElem?_eq_getElem hil] at hr
    obtain ⟨⟨cell, hcell, hkind, hpurp, hkpos⟩, halgo, hnon, htag, hcount⟩ := hcy
    refine ⟨?_, by rw [ha, halgo]; rfl, fun ht => by rw [hn, htag ht]; rfl, ?_, fun nl v hnv => ?_⟩
    · rw [← hkey, ← hpurp]
      exact key_created hR hr rfl hcell hkind hkpos
    · intro hnone hnt j c' key'' nonce'' purpose' algo'' d' nf'' hne hej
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
          · have hs := key_used (dR := dR) (dom := dom) hrj
              (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (i - (j + 1)) (by omega)
            rw [show j + 1 + (i - (j + 1)) = i by omega, hKl, hKg] at hs
            exact (hcount.resolve_left hnt).2 rfl hs
          · have hcyj := allSteps_at hR.guar.cryptoHygienic.1 hjl
            have hrj' := hrj
            rw [List.getElem?_eq_getElem hjl] at hrj
            rw [Option.some.inj hrj] at hcyj
            obtain ⟨⟨cellj, hcellj, hkj, hpj, hposj⟩, _, _, _, hcountj⟩ := hcyj
            have hpp : purpose' = purpose := by
              obtain ⟨n₁, size₁, o₁, l₁, hcr₁, _⟩ := key_created (ua := ua) hR hr rfl hcell hkind hkpos
              obtain ⟨_, cell₂, hcell₂, _, hg₂⟩ := usable_of_use hR hrj' rfl
              rw [hcellj] at hcell₂
              cases hcell₂
              have h2 := (created_kind_purpose (ua := ua) (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic)
                (Nat.le_of_lt hjl) hcellj (n := n₁) (size := size₁) (o := o₁) (lb := l₁) (p := cell.purpose)
                (by rw [← hg₂, hKl, hKg]; exact hcr₁)).2
              rw [← hpj, ← h2, hpurp]
            have honcej := (hcountj.resolve_left (fun h => hnt (hpp ▸ h))).1
            have hs := key_once (dR := dR) (dom := dom) hr
              (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (j - (i + 1)) (by omega)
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
        obtain ⟨⟨ncell, hnc, hnk, hpos⟩, _, hnotseen⟩ := hnon nl0 rfl
        have hHolds : ∃ hn, (readX dom dR ua run).Holds c hn i ∧ hn.base = nl0 ∧
            (readX dom dR ua run).LiveAt i hn.base hn.gen ∧
            ∃ n size owner label p, (readX dom dR ua run).Created n nl0 size hn.gen owner label .nonce p ∧ 0 < size := by
          have hms := allSteps_at hR.guar.memorySafe hil
          rw [List.getElem?_eq_getElem hil] at hr
          rw [Option.some.inj hr] at hms
          rw [← List.getElem?_eq_getElem hil] at hr
          obtain ⟨ncap, hncU, hncl⟩ := hms.2 nl0 rfl
          obtain ⟨g, hg, hgive, hnone⟩ := held_inv dom run dom (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) i (Nat.le_of_lt hil) c ncap hncU.1
            (notEnded_of_use hR hr (rfl : (Step.crypto c key' (some nl0) _ _ _).capUsed = some key'))
          have hholds := holds_of_given hR.sw (Nat.le_refl i) (ev_of_run hr) (Or.inl ⟨rfl, rfl⟩)
            (fun l _ h1 h2 _ => absurd h2 (by omega)) hg hgive hnone
          have hcrN : ∃ n size owner label p,
              (readX dom dR ua run).Created n nl0 size (toHandle ncap).gen owner label .nonce p ∧ 0 < size := by
            obtain ⟨_, cell, hcell, _, hgen⟩ := hncU
            rw [hncl, hnc] at hcell
            cases hcell
            obtain ⟨n', c', du', shp', _, he'⟩ := cells_created_kind dom run
              (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) i (Nat.le_of_lt hil) nl0 ncell hnc
            rw [hnk] at he'
            rcases he' with he' | ⟨cv', he'⟩
            · exact ⟨n', ncell.size, ncell.owner, ncell.label, ncell.purpose,
                Or.inl ⟨c', du', ncell.layout, shp', by rw [show (toHandle ncap).gen = ncell.gen from hgen]; exact he'⟩, hpos⟩
            · exact ⟨n', ncell.size, ncell.owner, ncell.label, ncell.purpose,
                Or.inr ⟨c', du', ncell.layout, shp', cv', by rw [show (toHandle ncap).gen = ncell.gen from hgen]; exact he'⟩, hpos⟩
          refine ⟨toHandle ncap, hholds, hncl, ?_, hcrN⟩
          obtain ⟨a0, size, o, lb, kd, p0, hcr, hb0⟩ := created_hb_holds hR hholds
          obtain ⟨_, cell, hcell, hlive, hgen⟩ := hncU
          have hcr' := hcr
          rw [show (toHandle ncap).gen = cell.gen from hgen] at hcr'
          have hnc := noCrash_of_live hR (Nat.le_of_lt hil) hcell hlive hcr'
          refine ⟨a0, size, o, lb, kd, p0, hcr, hb0, hnc, fun f hf => ?_⟩
          rcases Nat.lt_trichotomy f i with hlt | heq | hgt
          · exact (noEnds dom run hR.guar.memorySafe (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (Nat.le_of_lt hil) hcell hgen.symm hlive f hlt hf).elim
          · exact Or.inl heq
          · right
            obtain ⟨hfl, c', via, hb', hg', hr'⟩ := ends_step hf
            have hend : (run[f]?).bind Step.capEnded = some via := by
              rw [List.getElem?_eq_getElem hfl]
              rcases hr' with ⟨d', _shp, hr'⟩ | ⟨_shp, hr'⟩ | ⟨_shp, hr'⟩ <;> rw [hr'] <;> rfl
            by_cases hkf : StepHb run i f
            · exact stepHb_read hR hkf
            · exact (hR.guar.raceFree.1 i f (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨_, _, _, _, _, _, via, hr, hend, hb'.trans hncl, hgt, hkf⟩))))))))).elim
        have hReads := cryptoNonce_reads hR.fit (show (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event i =
            some (.crypto c key (some (nl0, ((State.empty dom dR).after (run.take i)).word nl0)) purpose algo d nf) from by
          rw [← hn.trans hnv]
          exact he)
        have hseed : (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).seedVal nl0 = 0 := by
          unfold Execution.seedVal
          split
          · split <;> rfl
          · rfl
        refine ⟨hHolds,
          hReads.imp id (fun h => ⟨h.1, h.2.1.trans hseed.symm, h.2.2⟩),
          fun j c' key'' nonce'' purpose' algo'' d' nf'' hne hej hkb hkg nl' hn'' => ?_⟩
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
            · have hs := nonce_seen (dR := dR) (dom := dom) hrj
                (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (i - (j + 1)) (by omega)
              rw [show j + 1 + (i - (j + 1)) = i by omega, hKl, hKg, hw] at hs
              exact hnotseen hs
            · have hcyj := allSteps_at hR.guar.cryptoHygienic.1 hjl
              rw [List.getElem?_eq_getElem hjl] at hrj
              rw [Option.some.inj hrj] at hcyj
              obtain ⟨_, _, hnj, _⟩ := hcyj
              obtain ⟨_, _, hnotj⟩ := hnj nlj rfl
              have hs := nonce_seen (dR := dR) (dom := dom) hr
                (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (j - (i + 1)) (by omega)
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
    obtain ⟨⟨cell, hcell, hkind, hkpos⟩, dcell2, hdc2, hdk, hdnd, _⟩ := hcy
    obtain ⟨_, dcell, hdc, hdl, hpos, hdex, dcap, hdU, hdloc, hdw⟩ := hms
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨n, size, owner, label, hc, hsz⟩ := key_created hR hr rfl hcell hkind hkpos
      rw [← hkey]
      exact ⟨n, size, owner, label, cell.purpose, hc, hsz⟩
    · obtain ⟨n', c', du', shp', _, he'⟩ := cells_created_kind dom run
              (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) i (Nat.le_of_lt hil) dest dcell hdc
      -- the wrapping context holds a handle of the cell
      obtain ⟨g, hg, hgive, hnone⟩ := held_inv dom run dom (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) i (Nat.le_of_lt hil) c dcap hdU.1
        (notEnded_of_use hR hr (rfl : (Step.wrap c key' dest).capUsed = some key'))
      have hholds := holds_of_given hR.sw (Nat.le_refl i) (ev_of_run hr) (Or.inl ⟨rfl, rfl⟩)
        (fun l _ h1 h2 _ => absurd h2 (by omega)) hg hgive hnone
      obtain ⟨_, cell'', hc'', _, hg''⟩ := hdU
      rw [hdloc, hdc] at hc''
      cases hc''
      rcases he' with he' | ⟨cv', he'⟩
      · refine ⟨dest, dcell.size, dcell.gen, dcell.owner, dcell.label, toCellKind dcell.kind dcell.exec, dcell.purpose, n',
          Or.inl ⟨c', du', dcell.layout, shp', he'⟩, rfl, hpos, ?_, ?_,
          toHandle dcap, hholds, hdloc, hg'', hdw⟩
        rotate_left
        · have hk : dcell.kind = .data := by
            rw [hdc] at hdc2
            cases hdc2
            exact hdk
          rw [hdex, hk]
          rfl
        obtain ⟨a, size, o, lb, kd, p, hcr, hb⟩ := created_hb_of_holds hR hholds
        have hcr' : (readX dom dR ua run).Created a dest size dcell.gen o lb kd p := by
          rw [← hdloc, ← hg'']; exact hcr
        refine ⟨a, size, o, lb, kd, p, hcr', hb, noCrash_of_live hR (Nat.le_of_lt hil) hdc hdl hcr',
          fun f hf => ?_⟩
        rcases Nat.lt_trichotomy f i with hlt | heq | hgt
        · exact (noEnds dom run hR.guar.memorySafe (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (Nat.le_of_lt hil) hdc rfl hdl f hlt hf).elim
        · exact Or.inl heq
        · right
          obtain ⟨hfl, c', via, hvb, _, hrf⟩ := ends_step hf
          have hend : (run[f]?).bind Step.capEnded = some via := by
            rw [List.getElem?_eq_getElem hfl]
            rcases hrf with ⟨d, _shp, hrf⟩ | ⟨_shp, hrf⟩ | ⟨_shp, hrf⟩ <;> rw [hrf] <;> rfl
          by_cases hif : StepHb run i f
          · exact stepHb_read hR hif
          · exact (hR.guar.raceFree.1 i f (Or.inr (Or.inr (Or.inl ⟨c, key', dest, via, hr, hend, hvb, hgt, hif⟩)))).elim
      · refine ⟨dest, dcell.size, dcell.gen, dcell.owner, dcell.label, toCellKind dcell.kind dcell.exec, dcell.purpose, n',
          Or.inr ⟨c', du', dcell.layout, shp', cv', he'⟩, rfl, hpos, ?_, ?_,
          toHandle dcap, hholds, hdloc, hg'', hdw⟩
        rotate_left
        · have hk : dcell.kind = .data := by
            rw [hdc] at hdc2
            cases hdc2
            exact hdk
          rw [hdex, hk]
          rfl
        obtain ⟨a, size, o, lb, kd, p, hcr, hb⟩ := created_hb_of_holds hR hholds
        have hcr' : (readX dom dR ua run).Created a dest size dcell.gen o lb kd p := by
          rw [← hdloc, ← hg'']; exact hcr
        refine ⟨a, size, o, lb, kd, p, hcr', hb, noCrash_of_live hR (Nat.le_of_lt hil) hdc hdl hcr',
          fun f hf => ?_⟩
        rcases Nat.lt_trichotomy f i with hlt | heq | hgt
        · exact (noEnds dom run hR.guar.memorySafe (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (Nat.le_of_lt hil) hdc rfl hdl f hlt hf).elim
        · exact Or.inl heq
        · right
          obtain ⟨hfl, c', via, hvb, _, hrf⟩ := ends_step hf
          have hend : (run[f]?).bind Step.capEnded = some via := by
            rw [List.getElem?_eq_getElem hfl]
            rcases hrf with ⟨d, _shp, hrf⟩ | ⟨_shp, hrf⟩ | ⟨_shp, hrf⟩ <;> rw [hrf] <;> rfl
          by_cases hif : StepHb run i f
          · exact stepHb_read hR hif
          · exact (hR.guar.raceFree.1 i f (Or.inr (Or.inr (Or.inl ⟨c, key', dest, via, hr, hend, hvb, hgt, hif⟩)))).elim
    · show (match (readX dom dR ua run).durRegion with
        | some (b, n) => ¬ (b ≤ dest ∧ dest < b + n)
        | none => True)
      cases hdR : dR with
      | none => trivial
      | some bn =>
        obtain ⟨b, n⟩ := bn
        intro hcon
        have hreg : ((State.empty dom dR).after (run.take i)).durRegion = dR :=
          empty_after_durRegion dom dR (run.take i)
            (fun snap hmem => not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic snap (List.mem_of_mem_take hmem))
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
      | ctEq c' A B du t =>
        injection hs with _ ha _ _ _ _
        obtain ⟨⟨_, cell, hcell, _, hgen⟩, _⟩ := hms
        rw [ha] at hcr
        have hcr' : (readX dom dR ua run).Created n A.loc size cell.gen owner label .key purpose := by
          rw [← hgen]; exact hcr
        exact hcy.1 cell hcell (toCellKind_key (created_kind
          (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (Nat.le_of_lt hk) hcell hcr').symm)
      | _ => cases hs
    · obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
      have hget : run[i]? = some run[i] := List.getElem?_eq_getElem hk
      have hcy := allSteps_at hR.guar.cryptoHygienic.1 hk
      have hms := allSteps_at hR.guar.memorySafe hk
      revert hs hcy hms hget
      generalize run[i] = st
      intro hs hget hcy hms
      cases st with
      | ctEq c' A B du t =>
        injection hs with _ _ hb _ _ _
        obtain ⟨_, ⟨_, cell, hcell, _, hgen⟩, _⟩ := hms
        rw [hb] at hcr
        have hcr' : (readX dom dR ua run).Created n B.loc size cell.gen owner label .key purpose := by
          rw [← hgen]; exact hcr
        exact hcy.2 cell hcell (toCellKind_key (created_kind
          (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (Nat.le_of_lt hk) hcell hcr').symm)
      | _ => cases hs
  · obtain ⟨key', hrw, _⟩ := run_wrap_of he
    obtain ⟨c₁, via₁, E, a₁, d₁, hra, hlocE, _, hkindE, _⟩ := run_access_of hj
    obtain ⟨k, r, hik, hkj, hrk, hconv⟩ :=
      hR.guar.cryptoHygienic.2.1 i j c key' dest c₁ via₁ E a₁ d₁ hrw hra hb
        (by rw [← hlocE]; exact hloc) (by rw [← hkindE]; exact hw)
    exact ⟨k, crypto_convergesAt_of_writeConverges hR hrk hconv, hik, hkj⟩
  · obtain ⟨key', hrw, _⟩ := run_wrap_of he
    obtain ⟨hk, hs⟩ := reading_at (hj : (readRun (State.empty dom dR) [] run)[j]? = _)
    obtain ⟨a', b', hrj, ha, hb'⟩ := readStep_ctEq_inv hs.symm
    have hgetj : run[j]? = some (Step.ctEq c' a' b' dur told) := by
      rw [List.getElem?_eq_getElem hk, hrj]
    have hor2 : ((a'.loc = dest ∧ b'.loc ≠ dest) ∨ (b'.loc = dest ∧ a'.loc ≠ dest)) := by
      have h1 : a'.loc = a.base := by rw [← ha]; rfl
      have h2 : b'.loc = b.base := by rw [← hb']; rfl
      rw [h1, h2]; exact hor
    obtain ⟨k, r, hik, hkj, hrk, hconv⟩ :=
      hR.guar.cryptoHygienic.2.2.1 i j c key' dest c' a' b' dur _ hrw hgetj hb hor2
    exact ⟨k, crypto_convergesAt_of_writeConverges hR hrk hconv, hik, hkj⟩
  · obtain ⟨key', hrw, _⟩ := run_wrap_of he
    obtain ⟨hk, hs⟩ := reading_at (hj : (readRun (State.empty dom dR) [] run)[j]? = _)
    obtain ⟨via', hrj, hv⟩ := readStep_persist_inv hs.symm
    have hgetj : run[j]? = some (Step.persist c' via') := by
      rw [List.getElem?_eq_getElem hk, hrj]
    have hvia : via'.loc = dest := by
      subst hv
      exact hloc
    obtain ⟨k, r, hik, hkj, hrk, hconv⟩ :=
      hR.guar.cryptoHygienic.2.2.2 i j c key' dest c' via' hrw hgetj hb hvia
    exact ⟨k, crypto_convergesAt_of_writeConverges hR hrk hconv, hik, hkj⟩
  · obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
    have hc := allSteps_at hR.guar.cryptoHygienic.1 hk
    revert hs hc
    generalize run[i] = st
    intro hs hc
    cases st with
    | restore snap => exact (hc : False).elim
    | _ => cases hs
  · obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
    have hc := allSteps_at hR.guar.cryptoHygienic.1 hk
    revert hs hc
    generalize run[i] = st
    intro hs hc
    cases st with
    | fork snap => exact (hc : False).elim
    | _ => cases hs
end Gabbro.Core.AB
