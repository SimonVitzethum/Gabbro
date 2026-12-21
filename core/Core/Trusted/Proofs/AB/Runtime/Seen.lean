module

public import Core.Trusted.Proofs.AB.Runtime.Cover

/-
  The read axioms of B's runtime hold for the reading of a code run of A that keeps A's guarantees, crashes
  included. A read names the latest update of its word that every crash since kept, and returns its value
  (`reading_readsFrom`): that update may still hold at the read, and no update that certainly holds after it
  lies between (`reading_coherent`); a read that names none sees no update that certainly holds
  (`reading_fresh`); and a crash is ordered with every event (`reading_crashTotal`).
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- A plain read of a code run returns the current word. -/
theorem read_value {decl : Decl} {hw : Hw} {s : State} {c : Ctx} {via : Cap} {ev : Event} {a : Option Msg}
    {d : Nat} (ho : Origin decl hw s (.access c via ev a d)) (hk : ev.kind = .read) : ev.value = s.word ev.loc := by
  rcases ho with ⟨_, _, _, _, _, hp, _⟩ | ho | ⟨hTk, _⟩
  · exact hp hk
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hval⟩ := ho
    exact hval hk
  · cases hTk

theorem after_durRegion (s : State) (run : Run)
    (hr : ∀ snap : Snap, .restore snap ∉ run) : (s.after run).durRegion = s.durRegion := by
  induction run generalizing s with
  | nil => rfl
  | cons r rest ih =>
    show ((Step.apply s r).after rest).durRegion = s.durRegion
    rw [ih (Step.apply s r) (fun snap hmem => hr snap (List.mem_cons_of_mem r hmem))]
    exact apply_durRegion (fun snap heq => hr snap (heq ▸ List.mem_cons_self))

theorem empty_after_durRegion (d : Ctx → Domain) (dur : Option (Nat × Nat)) (run : Run)
    (hr : ∀ snap : Snap, .restore snap ∉ run) :
    ((State.empty d dur).after run).durRegion = dur :=
  after_durRegion _ run hr

theorem isSome_of_lt {evs : List Ev} {i : Nat} (h : i < evs.length) : (evs[i]?).isSome = true := by
  rw [List.getElem?_eq_getElem h]
  rfl

variable {R evs : List Ev} {dom : Ctx → Nat}

/-- An update the reading finds surviving may still hold at a later event in B. -/
theorem survives_of_in (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?)
    (hfwd : ∀ i j, Hb (Execution.ofList R dom dR) i j → i < j) {w j : Nat} {l : Loc} (hj : j = evs.length)
    (hs : survivesIn evs l w = true) (hkw : keepsIn dR evs w = false) :
    (Execution.ofList R dom dR).Survives w l j := by
  intro k hk hwk hkj
  have hk1 := hfwd w k hwk
  have hk2 := hfwd k j hkj
  have hkl : k < evs.length := by omega
  have hkE : evs[k]? = some .crash ∨ evs[k]? = some .crashWarm := by
    rw [← hpre k hkl]; exact hk
  rcases survivesIn_iff.mp hs with hz | hs
  · unfold setsIn at hz
    rw [Bool.or_eq_true] at hz
    rcases hz with hz | hu
    · rw [Bool.or_eq_true] at hz
      rcases hz with hz | hf
      · cases hev : evs[w]? with
        | none =>
          unfold zeroesIn at hz
          rw [hev] at hz
          cases hz
        | some e =>
          cases e with
          | allocFresh c base size gen o lb k p du ly shp content =>
            unfold zeroesIn at hz
            rw [hev] at hz
            change (decide (base ≤ l) && decide (l < base + size)) = true at hz
            rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hz
            exact Or.inr (Or.inl ⟨c, base, size, gen, o, lb, k, p, du, ly, shp, content,
              (hpre w (by omega)).trans hev, hz.1, hz.2,
              fun hk' => by
                have htrue := (keepsAt_iff hpre (by omega)).mp hk'
                rw [htrue] at hkw
                cases hkw⟩)
          | resetDev d =>
            unfold zeroesIn at hz
            rw [hev] at hz
            obtain ⟨b, hbmem, hb⟩ := List.any_eq_true.mp hz
            have hb1 : b ≤ l := by
              have hmem := List.mem_range.mp hbmem
              omega
            cases hlast : lastCreationAt evs b w with
            | none =>
              rw [hlast] at hb
              cases hb
            | some p =>
              obtain ⟨c', sz'⟩ := p
              have hb' : decide (c' = d) && decide (l < b + sz') = true := by
                rw [hlast] at hb
                exact hb
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hb'
              obtain ⟨a, hau, _, hcreation, hno⟩ := lastCreationAt_spec hlast
              rcases hcreation with ⟨g', o', l', k', p', d', y', q', hea⟩ |
                ⟨g', o', l', k', p', d', y', q', cv', hea⟩
              · exact Or.inr (Or.inr (Or.inl ⟨d, a, c', b, sz', g', o', l', k', p',
                  (hpre w (by omega)).trans hev, hb'.1, hb1, hb'.2,
                  Or.inl ⟨d', y', q', (hpre a (by omega)).trans hea⟩, hau,
                  fun a' c'' s'' g'' o'' l'' k'' p'' d'' y'' q'' h1 h2 =>
                    ⟨fun hev' => (hno a' h1 h2 c'' s'' g'' o'' l'' k'' p'' d'' y'' q'').1
                        ((hpre a' (by omega)).symm.trans hev'),
                     fun content' hev' => (hno a' h1 h2 c'' s'' g'' o'' l'' k'' p'' d'' y'' q'').2
                        content' ((hpre a' (by omega)).symm.trans hev')⟩⟩))
              · exact Or.inr (Or.inr (Or.inl ⟨d, a, c', b, sz', g', o', l', k', p',
                  (hpre w (by omega)).trans hev, hb'.1, hb1, hb'.2,
                  Or.inr ⟨d', y', q', cv', (hpre a (by omega)).trans hea⟩, hau,
                  fun a' c'' s'' g'' o'' l'' k'' p'' d'' y'' q'' h1 h2 =>
                    ⟨fun hev' => (hno a' h1 h2 c'' s'' g'' o'' l'' k'' p'' d'' y'' q'').1
                        ((hpre a' (by omega)).symm.trans hev'),
                     fun content' hev' => (hno a' h1 h2 c'' s'' g'' o'' l'' k'' p'' d'' y'' q'').2
                        content' ((hpre a' (by omega)).symm.trans hev')⟩⟩))
          | _ =>
            exact Or.inl (zeroes_of_in hpre (by omega)
              (fun c base size gen o lb k p du ly shp content hcon => by rw [hev] at hcon; cases hcon)
              (fun d hcon => by rw [hev] at hcon; cases hcon) hz hkw)
      · exact Or.inr (Or.inr (Or.inr (Or.inl (faults_of_in hpre (by omega) hf))))
    · have hx : (Execution.ofList R dom dR).event w = evs[w]? := hpre w (by omega)
      cases he : evs[w]? with
      | none => simp only [undWritesIn, he] at hu
      | some e =>
        rw [he] at hx
        cases e with
        | undWrite l' v =>
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨l', v, hx, ?_⟩))))))
          simp only [undWritesIn, he] at hu
          exact decide_eq_true_iff.mp hu
        | _ => simp only [undWritesIn, he] at hu
  · have hcr : isCrash evs[k]? = true := by
      rcases hkE with hkE | hkE
      · simp only [hkE, isCrash]
      · simp only [hkE, isCrash]
    obtain ⟨p, hpk, hwp, hps, hno⟩ := survives_first hs k hkl hk1 hcr
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, persists_of_in hpre (by omega) hps, fun hb => by have := hfwd p w hb; omega,
      (by rcases hk with hk | hk
          · exact hb_to_crash hpk (by rw [hpre p (by omega)]; exact isSome_of_lt (by omega)) hk
          · exact hb_to_crashWarm hpk (by rw [hpre p (by omega)]; exact isSome_of_lt (by omega)) hk),
      fun k0 hk0 h1 h2 => ?_, hwp⟩))))
    have := hfwd w k0 h1
    have := hfwd k0 p h2
    have hk0l : k0 < evs.length := by omega
    have := hno k0 (by omega) (by omega)
    rw [← hpre k0 hk0l] at this
    rcases hk0 with hk0 | hk0
    · have hk0' : R[k0]? = some .crash := hk0
      rw [hk0'] at this
      cases this
    · have hk0' : R[k0]? = some .crashWarm := hk0
      rw [hk0'] at this
      cases this

/-- An update that certainly holds at a later event in B survives in the reading. -/
theorem survivesIn_of_surely (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?)
    (hfwd : ∀ i j, Hb (Execution.ofList R dom dR) i j → i < j) (hfresh : FreshGen (Execution.ofList R dom dR))
    (hcov : CovInv evs) {u : Nat} {l : Loc} (hu : u < evs.length) (hjR : (R[evs.length]?).isSome = true)
    (hs : (Execution.ofList R dom dR).SurelySurvives u l evs.length) : survivesIn evs l u = true := by
  by_cases hz : setsIn evs l u = true
  · exact survivesIn_iff.mpr (Or.inl hz)
  · apply survivesIn_iff.mpr
    right
    intro k hk huk hck
    have hke : R[k]? = some .crash ∨ R[k]? = some .crashWarm := by
      rw [hpre k hk]
      cases he : evs[k]? with
      | none => rw [he] at hck; cases hck
      | some e =>
        rw [he] at hck
        cases e with
        | crash => exact Or.inl rfl
        | crashWarm => exact Or.inr rfl
        | _ => cases hck
    obtain ⟨p, c, h, hpe, hcv, hup, hpk, -⟩ :=
      hs k hke (by rcases hke with hke | hke <;> [exact hb_to_crash huk (by rw [hpre u hu]; exact isSome_of_lt hu) hke; exact hb_to_crashWarm huk (by rw [hpre u hu]; exact isSome_of_lt hu) hke])
        (by rcases hke with hke | hke <;> [exact hb_from_crash hk hke hjR; exact hb_from_crashWarm hk hke hjR])
    have h1 := hfwd u p hup
    have h2 := hfwd p k hpk
    exact ⟨p, h2, h1, persists_to_in hpre hfresh hcov (by omega) (Or.inl ⟨c, h, hpe, hcv⟩)⟩

/-- The facts of the reading at an access `j` of a run of A: the events before it are those of the whole
    reading, and the update it names is the latest one that survives. -/
theorem prefix_get {dom' : Ctx → Domain} {run : Run} {j : Nat} (hj : j < run.length) :
    ∀ i, i < (readRun (State.empty dom' dR) [] (run.take j)).length →
      (readRun (State.empty dom' dR) [] run)[i]? = (readRun (State.empty dom' dR) [] (run.take j))[i]? := by
  intro i hi
  rw [readRun_take_length _ run (Nat.le_of_lt hj)] at hi
  exact reading_get_prefix _ run hi (Nat.le_of_lt hj)

/-- Reads of the reading name an update of their word that does not happen after them and return its value. -/
theorem reading_readsFrom {decl : Decl} {hw : Hw} {dom' : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom' dR) run (Origin decl hw)) (hms : MemorySafe (State.empty dom' dR) run)
    (hfwd : ∀ i j, Hb (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR) i j → i < j)
    (hres : ∀ snap : Snap, .restore snap ∉ run)
    (huw : ∀ l v, .undWrite l v ∉ run) :
    ReadsFromReal (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR) := by
  intro j h e a d i hj hrf
  obtain ⟨hk, he⟩ := reading_at (hj : (readRun (State.empty dom' dR) [] run)[j]? = _)
  obtain ⟨c, via, ev, authBy, hr, rfl⟩ := readStep_access_inv he.symm
  have hpre := prefix_get (dR := dR) (dom' := dom') hk
  have hlen := readRun_take_length (State.empty dom' dR) run (Nat.le_of_lt hk)
  have hrf' : (if ev.kind = .write then none else visibleUpdate ((State.empty dom' dR).after (run.take j)).durRegion (readRun (State.empty dom' dR) [] (run.take j)) ev.loc) =
      some i := hrf
  split at hrf'
  · cases hrf'
  · next hkw =>
    rw [visibleUpdate_eq] at hrf'
    obtain ⟨hil, hP, _⟩ := lastWhere_some hrf'
    rw [Bool.and_eq_true] at hP
    have hword := (vis_run dom' run hms hres huw j (Nat.le_of_lt hk)).1.word ev.loc
    rw [visibleUpdate_eq, hrf'] at hword
    obtain ⟨hE, _⟩ := hP
    rw [empty_after_durRegion _ _ _
      (fun snap h => hres snap (List.mem_of_mem_take h))] at hE
    unfold effIn at hE
    rw [Bool.and_eq_true, Bool.not_eq_true'] at hE
    have hval : ev.kind = .read → ev.value = valueIn ev.loc (readRun (State.empty dom' dR) [] (run.take j)) (some i) := by
      intro hrd
      have ho := allSteps_at horig hk
      rw [hr] at ho
      rw [read_value ho hrd, hword]
    have hnot : ¬ Hb (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR) j i :=
      fun hb => by have := hfwd j i hb; rw [hlen] at hil; omega
    have hij : i < j := by have h := hil; rw [hlen] at h; exact h
    have hx := hpre i hil
    have hk2 := hE.2
    have h1 := hE.1
    clear hE
    rw [Bool.or_eq_true] at h1
    rcases h1 with hup2 | hdrain
    · cases hev : (readRun (State.empty dom' dR) [] (run.take j))[i]? with
      | none =>
        simp only [updatesIn, hev, setsIn, zeroesIn, faultsIn, Bool.false_or, Bool.false_eq_true] at hup2
      | some x =>
        rw [hev] at hx
        cases x with
        | access h' e' a' d' =>
          left
          simp only [updatesIn, hev] at hup2
          have hU : (e'.kind.writes && decide (e'.loc = ev.loc)) = true := hup2
          rw [Bool.and_eq_true, decide_eq_true_eq] at hU
          refine ⟨h', e', a', d', hx, hU.1, hU.2, hij, hnot, fun hrd => ?_⟩
          rw [hval hrd]
          simp only [valueIn, hev]
        | fault l' v =>
          simp only [updatesIn, hev, setsIn, zeroesIn, faultsIn] at hup2
          have hl : l' = ev.loc := by
            have h1 := hup2
            change setsIn _ ev.loc (some (Ev.fault l' v)) = true at h1
            simp only [setsIn, faultsIn, undWritesIn, zeroesIn, Bool.false_or, Bool.or_false] at h1
            rw [decide_eq_true_eq] at h1
            exact h1
          subst hl
          refine Or.inr (Or.inr (Or.inl ⟨v, hx, hij, hnot, fun hrd => ?_⟩))
          rw [hval hrd]
          simp only [valueIn, hev]
        | devWrite _ _ =>
          simp only [updatesIn, hev] at hup2
          cases hup2
        | drainDev _ =>
          simp only [updatesIn, hev, setsIn, zeroesIn, faultsIn, Bool.false_or, Bool.false_eq_true] at hup2
        | flushDev _ _ _ =>
          simp only [updatesIn, hev, setsIn, zeroesIn, faultsIn, Bool.false_or, Bool.false_eq_true] at hup2
        | allocFresh c b size gen o lb k p du ly shp content =>
          have h1 := hup2
          simp only [updatesIn, hev, setsIn, zeroesIn, faultsIn, Bool.or_false] at h1
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, b, size, gen, o, lb, k, p, du, ly, shp, content, hx, h1.1, h1.2, hij, hnot, fun hrd => ?_⟩))))
          rw [hval hrd]
          simp only [valueIn, hev]
        | resetDev d =>
          have hz : zeroesIn (readRun (State.empty dom' dR) [] (run.take j)) ev.loc i = true := by
            simp only [updatesIn, hev, setsIn, faultsIn, Bool.or_false] at hup2
            exact hup2
          unfold zeroesIn at hz
          rw [hev] at hz
          obtain ⟨b, hbmem, hb⟩ := List.any_eq_true.mp hz
          have hb1 : b ≤ ev.loc := by
            have hmem := List.mem_range.mp hbmem
            omega
          cases hlast : lastCreationAt (readRun (State.empty dom' dR) [] (run.take j)) b i with
          | none =>
            rw [hlast] at hb
            cases hb
          | some p =>
            obtain ⟨c', sz'⟩ := p
            have hb' : decide (c' = d) && decide (ev.loc < b + sz') = true := by
              rw [hlast] at hb
              exact hb
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hb'
            obtain ⟨a, hau, _, hcreation, hno⟩ := lastCreationAt_spec hlast
            rcases hcreation with ⟨g', o', l', k', p', d', y', q', hea⟩ |
              ⟨g', o', l', k', p', d', y', q', cv', hea⟩ <;>
              refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨d, a, c', b, sz', g', o', l', k', p', hx, hb'.1, hb1, hb'.2, ?_, hau, ?_⟩, hij, hnot, fun hrd => ?_⟩))))
            · exact Or.inl ⟨d', y', q', (hpre a (by omega)).trans hea⟩
            · intro a' c'' s'' g'' o'' l'' k'' p'' d'' y'' q'' h1 h2
              exact ⟨fun hev' => (hno a' h1 h2 c'' s'' g'' o'' l'' k'' p'' d'' y'' q'').1
                  ((hpre a' (by omega)).symm.trans hev'),
                fun content' hev' => (hno a' h1 h2 c'' s'' g'' o'' l'' k'' p'' d'' y'' q'').2
                  content' ((hpre a' (by omega)).symm.trans hev')⟩
            · rw [hval hrd]
              simp only [valueIn, hev]
            · exact Or.inr ⟨d', y', q', cv', (hpre a (by omega)).trans hea⟩
            · intro a' c'' s'' g'' o'' l'' k'' p'' d'' y'' q'' h1 h2
              exact ⟨fun hev' => (hno a' h1 h2 c'' s'' g'' o'' l'' k'' p'' d'' y'' q'').1
                  ((hpre a' (by omega)).symm.trans hev'),
                fun content' hev' => (hno a' h1 h2 c'' s'' g'' o'' l'' k'' p'' d'' y'' q'').2
                  content' ((hpre a' (by omega)).symm.trans hev')⟩
            · rw [hval hrd]
              simp only [valueIn, hev]
        | undWrite l' v =>
          obtain ⟨hk, hread⟩ := reading_at hev
          have hmem : (run.take j)[i]'hk ∈ run :=
            List.mem_of_mem_take (List.getElem_mem hk)
          cases hst : (run.take j)[i]'hk with
          | undWrite l'' v'' =>
            rw [hst] at hread hmem
            dsimp only [readStep] at hread
            injection hread with h1 h2
            subst h1
            subst h2
            exact (huw l' v hmem).elim
          | _ =>
            rw [hst] at hread
            cases hread
        | _ =>
          have h1 := hup2
          simp only [updatesIn, hev, setsIn, faultsIn, undWritesIn, Bool.or_false] at h1
          refine Or.inr (Or.inl ⟨zeroes_of_in hpre hil (fun c base size gen o lb k p du ly shp content hcon => by rw [hev] at hcon; cases hcon) (fun d hcon => by rw [hev] at hcon; cases hcon) (by exact h1) hk2, hij, hnot, fun hrd => ?_⟩)
          rw [hval hrd]
          simp only [valueIn, hev]
    · cases hev : (readRun (State.empty dom' dR) [] (run.take j))[i]? with
      | none =>
        unfold drainedAt at hdrain
        rw [hev] at hdrain
        cases hdrain
      | some x =>
        rw [hev] at hx
        unfold drainedAt at hdrain
        rw [hev] at hdrain
        cases x with
        | drainDev l' =>
          change (decide (l' = ev.loc) && (List.range i).any (fun w =>
            match (readRun (State.empty dom' dR) [] (run.take j))[w]? with
            | some (.devWrite h e) =>
              e.kind.writes && decide (e.loc = ev.loc) &&
                ((List.range i).all fun w' =>
                  match (readRun (State.empty dom' dR) [] (run.take j))[w']? with
                  | some (.devWrite h e') => !(decide (w < w') && e'.kind.writes && decide (e'.loc = ev.loc))
                  | _ => true) &&
                ((List.range i).all fun k =>
                  !(decide (w < k) && consumesAt (readRun (State.empty dom' dR) [] (run.take j)) ev.loc k))
            | _ => false)) = true at hdrain
          rw [Bool.and_eq_true, decide_eq_true_eq] at hdrain
          obtain ⟨rfl, hdiag⟩ := hdrain
          have hex : ∃ w, lastWhere i (fun k => match (readRun (State.empty dom' dR) [] (run.take j))[k]? with
              | some (.devWrite h e) =>
                e.kind.writes && decide (e.loc = ev.loc) &&
                  ((List.range i).all fun w' =>
                    match (readRun (State.empty dom' dR) [] (run.take j))[w']? with
                    | some (.devWrite h e') => !(decide (k < w') && e'.kind.writes && decide (e'.loc = ev.loc))
                    | _ => true) &&
                  ((List.range i).all fun k2 =>
                    !(decide (k < k2) && consumesAt (readRun (State.empty dom' dR) [] (run.take j)) ev.loc k2))
              | _ => false) =
              some w := by
            cases hlw : lastWhere i (fun k => match (readRun (State.empty dom' dR) [] (run.take j))[k]? with
                | some (.devWrite h e) =>
                  e.kind.writes && decide (e.loc = ev.loc) &&
                    ((List.range i).all fun w' =>
                      match (readRun (State.empty dom' dR) [] (run.take j))[w']? with
                      | some (.devWrite h e') => !(decide (k < w') && e'.kind.writes && decide (e'.loc = ev.loc))
                      | _ => true) &&
                    ((List.range i).all fun k2 =>
                      !(decide (k < k2) && consumesAt (readRun (State.empty dom' dR) [] (run.take j)) ev.loc k2))
                | _ => false) with
            | none =>
              exfalso
              obtain ⟨w, hwmem, hpred⟩ := List.any_eq_true.mp hdiag
              have hlt : w < i := List.mem_range.mp hwmem
              have h2 := lastWhere_none hlw w hlt
              rw [h2] at hpred
              cases hpred
            | some w => exact ⟨w, rfl⟩
          obtain ⟨w, hlw⟩ := hex
          have hlt : w < i := (lastWhere_some hlw).1
          have hpred := (lastWhere_some hlw).2.1
          cases hw2 : (readRun (State.empty dom' dR) [] (run.take j))[w]? with
          | none => rw [hw2] at hpred; cases hpred
          | some e2 =>
            rw [hw2] at hpred
            cases e2 with
            | devWrite hh ee =>
              change (ee.kind.writes && decide (ee.loc = ev.loc) &&
                ((List.range i).all fun w' =>
                  match (readRun (State.empty dom' dR) [] (run.take j))[w']? with
                  | some (.devWrite h e') => !(decide (w < w') && e'.kind.writes && decide (e'.loc = ev.loc))
                  | _ => true) &&
                ((List.range i).all fun k =>
                  !(decide (w < k) && consumesAt (readRun (State.empty dom' dR) [] (run.take j)) ev.loc k))) = true at hpred
              simp only [Bool.and_eq_true] at hpred
              obtain ⟨⟨⟨hwrites, hlocl⟩, hall1⟩, hall2⟩ := hpred
              rw [decide_eq_true_eq] at hlocl
              have hlw2 : lastWhere i (fun k => match (readRun (State.empty dom' dR) [] (run.take j))[k]? with
                  | some (.devWrite _ e) => e.kind.writes && decide (e.loc = ev.loc) | _ => false) = some w := by
                apply lastWhere_of hlt
                · rw [hw2]
                  change (ee.kind.writes && decide (ee.loc = ev.loc)) = true
                  rw [hwrites, decide_eq_true hlocl, Bool.and_true]
                · intro v hwv hvi
                  have h1v := List.all_eq_true.mp hall1 v (List.mem_range.mpr hvi)
                  cases hv2 : (readRun (State.empty dom' dR) [] (run.take j))[v]? with
                  | none => rfl
                  | some e2 =>
                    cases e2 with
                    | devWrite hh' ee' =>
                      have h1v' : !(decide (w < v) && ee'.kind.writes && decide (ee'.loc = ev.loc)) = true := by
                        rw [hv2] at h1v; exact h1v
                      rw [decide_eq_true hwv, Bool.true_and, Bool.not_eq_true'] at h1v'
                      change (ee'.kind.writes && decide (ee'.loc = ev.loc)) = false
                      exact h1v'
                    | _ => rfl
              refine Or.inr (Or.inr (Or.inr (Or.inl ⟨ev.loc, w, hh, ee, hx, rfl,
                (hpre w (hlt.trans hil)).trans hw2, hwrites, hlocl, hlt, hij, hnot,
                fun w' hh' ee' hlt2 hlt3 hev' hw'w => by
                  intro hlocEq
                  have h1 := List.all_eq_true.mp hall1 w' (List.mem_range.mpr hlt3)
                  have hev2 : (readRun (State.empty dom' dR) [] (run.take j))[w']? =
                      some (Ev.devWrite hh' ee') := ((hpre w' (hlt3.trans hil)).symm.trans hev')
                  have h1' : !(decide (w < w') && ee'.kind.writes && decide (ee'.loc = ev.loc)) = true := by
                    rw [hev2] at h1
                    exact h1
                  rw [decide_eq_true hlt2, hw'w, decide_eq_true hlocEq] at h1'
                  exact absurd h1' (by decide),
                fun k hk1 hk2 hkEv => by
                  have h2 := List.all_eq_true.mp hall2 k (List.mem_range.mpr hk2)
                  unfold consumesAt at h2
                  have hev2 : (readRun (State.empty dom' dR) [] (run.take j))[k]? =
                      some (Ev.drainDev ev.loc) := ((hpre k (hk2.trans hil)).symm.trans hkEv)
                  have h2' : !(decide (w < k) && decide (ev.loc = ev.loc)) = true := by
                    rw [hev2] at h2
                    exact h2
                  rw [decide_eq_true hk1, decide_eq_true rfl] at h2'
                  exact absurd h2' (by decide),
                fun k hk1 hk2 hkEv => by
                  have h2 := List.all_eq_true.mp hall2 k (List.mem_range.mpr hk2)
                  have hev2 : (readRun (State.empty dom' dR) [] (run.take j))[k]? =
                      some Ev.crash := ((hpre k (hk2.trans hil)).symm.trans hkEv)
                  have h2' : !(decide (w < k) && true) = true := by
                    unfold consumesAt at h2
                    rw [hev2] at h2
                    exact h2
                  rw [decide_eq_true hk1] at h2'
                  exact absurd h2' (by decide),
                fun hrd => ?_⟩)))
              rw [hval hrd]
              simp only [valueIn, hev]
              show ((lastWhere i (fun k => match (readRun (State.empty dom' dR) [] (run.take j))[k]? with
                  | some (.devWrite hh ee) => ee.kind.writes && decide (ee.loc = ev.loc) | _ => false)).bind
                (fun k => match (readRun (State.empty dom' dR) [] (run.take j))[k]? with
                  | some (.devWrite hh ee) => some ee.value | _ => none)).getD 0 = ee.value
              rw [hlw2]
              simp only [Option.bind_some, hw2]
              rfl
            | _ => cases hpred
        | _ => cases hdrain

/-- The read a run of A makes at `j` names the latest surviving update of its word. -/
theorem access_rf {dom' : Ctx → Domain} {run : Run} {j : Nat} {h : Handle} {e : Event} {a : Option Nat} {d : Nat}
    (hj : (readRun (State.empty dom' dR) [] run)[j]? = some (.access h e a d)) :
    j < run.length ∧ e.rf = (if e.kind = .write then none else
      visibleUpdate ((State.empty dom' dR).after (run.take j)).durRegion (readRun (State.empty dom' dR) [] (run.take j)) e.loc) := by
  obtain ⟨hk, he⟩ := reading_at hj
  obtain ⟨c, via, ev, authBy, hr, rfl⟩ := readStep_access_inv he.symm
  exact ⟨hk, rfl⟩

/-- No update that certainly holds lies between the update a read names and the read, and the update it names
    may still hold there. -/
theorem reading_coherent {dom' : Ctx → Domain} {run : Run} (hms : MemorySafe (State.empty dom' dR) run)
    (hfwd : ∀ i j, Hb (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR) i j → i < j)
    (hfresh : FreshGen (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR))
    (hres : ∀ snap : Snap, .restore snap ∉ run)
    (huw : ∀ l v, .undWrite l v ∉ run) :
    ∀ j h e a d w, (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR).event j = some (.access h e a d) →
      e.rf = some w → (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR).Survives w e.loc j ∧
      ∀ u, (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR).Updates u e.loc →
        Hb (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR) w u →
        Hb (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR) u j →
        ¬ (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR).SurelySurvives u e.loc j := by
  intro j h e a d w hj hrf
  obtain ⟨hk, hrfe⟩ := access_rf hj
  have hpre := prefix_get (dR := dR) (dom' := dom') hk
  have hlen := readRun_take_length (State.empty dom' dR) run (Nat.le_of_lt hk)
  have hcov := (vis_run dom' run hms hres huw j (Nat.le_of_lt hk)).2
  rw [hrfe] at hrf
  split at hrf
  · cases hrf
  · rw [empty_after_durRegion _ _ _
      (fun snap h => hres snap (List.mem_of_mem_take h)), visibleUpdate_eq] at hrf
    obtain ⟨hwl, hP, hmax⟩ := lastWhere_some hrf
    rw [Bool.and_eq_true] at hP
    have hkw : keepsIn dR (readRun (State.empty dom' dR) [] (run.take j)) w = false := by
      have h1 := hP.1
      unfold effIn at h1
      rw [Bool.and_eq_true, Bool.not_eq_true'] at h1
      exact h1.2
    have hjR : ((readRun (State.empty dom' dR) [] run)[(readRun (State.empty dom' dR) [] (run.take j)).length]?).isSome = true := by
      have hj' : (readRun (State.empty dom' dR) [] run)[j]? = some (.access h e a d) := hj
      rw [hlen, hj']
      rfl
    refine ⟨survives_of_in hpre hfwd hlen.symm hP.2 hkw, fun u hu hwu huj hsure => ?_⟩
    have hwu' := hfwd w u hwu
    have huj' := hfwd u j huj
    have hul : u < (readRun (State.empty dom' dR) [] (run.take j)).length := by rw [hlen]; exact huj'
    rw [← hlen] at hsure
    have hsv := survivesIn_of_surely hpre hfwd hfresh hcov hul hjR hsure
    have hup := updates_to_in hpre hfresh hcov hul hu
    have := hmax u hwu' hul
    rw [hup, hsv] at this
    cases this

/-- A read that names no update sees none that certainly holds. -/
theorem reading_fresh {dom' : Ctx → Domain} {run : Run} (hms : MemorySafe (State.empty dom' dR) run)
    (hfwd : ∀ i j, Hb (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR) i j → i < j)
    (hfresh : FreshGen (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR))
    (hres : ∀ snap : Snap, .restore snap ∉ run)
    (huw : ∀ l v, .undWrite l v ∉ run) :
    ∀ j h e a d, (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR).event j = some (.access h e a d) →
      e.kind ≠ .write → e.rf = none →
      ∀ u, (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR).Updates u e.loc →
        Hb (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR) u j →
        ¬ (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR).SurelySurvives u e.loc j := by
  intro j h e a d hj hkw hrf u hu huj hsure
  obtain ⟨hk, hrfe⟩ := access_rf hj
  have hpre := prefix_get (dR := dR) (dom' := dom') hk
  have hlen := readRun_take_length (State.empty dom' dR) run (Nat.le_of_lt hk)
  have hcov := (vis_run dom' run hms hres huw j (Nat.le_of_lt hk)).2
  rw [hrfe, if_neg hkw, empty_after_durRegion _ _ _
    (fun snap h => hres snap (List.mem_of_mem_take h)), visibleUpdate_eq] at hrf
  have hnone := lastWhere_none hrf
  have hjR : ((readRun (State.empty dom' dR) [] run)[(readRun (State.empty dom' dR) [] (run.take j)).length]?).isSome = true := by
    have hj' : (readRun (State.empty dom' dR) [] run)[j]? = some (.access h e a d) := hj
    rw [hlen, hj']
    rfl
  have huj' := hfwd u j huj
  have hul : u < (readRun (State.empty dom' dR) [] (run.take j)).length := by rw [hlen]; exact huj'
  rw [← hlen] at hsure
  have hsv := survivesIn_of_surely hpre hfwd hfresh hcov hul hjR hsure
  have hup := updates_to_in hpre hfresh hcov hul hu
  have := hnone u hul
  rw [hup, hsv] at this
  cases this

/-- A crash of the reading is ordered with every other event. -/
theorem reading_crashTotal (R : List Ev) (dom : Ctx → Nat) :
    ∀ k i, (Execution.ofList R dom dR).event k = some .crash → i < (Execution.ofList R dom dR).size → i ≠ k →
      Hb (Execution.ofList R dom dR) i k ∨ Hb (Execution.ofList R dom dR) k i := by
  intro k i hk hi hik
  have hk' : R[k]? = some .crash := hk
  have hil : i < R.length := hi
  rcases Nat.lt_or_gt_of_ne hik with h | h
  · exact Or.inl (hb_to_crash h (isSome_of_lt hil) hk')
  · exact Or.inr (hb_from_crash h hk' (isSome_of_lt hil))

end Gabbro.Core.AB
