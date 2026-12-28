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

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- A plain read of a code run returns the current word. -/
theorem read_value {decl : Decl} {hw : Hw} {s : State} {c : Ctx} {via : Cap} {ev : Event} {a : Option Msg}
    {d : Nat} (ho : Origin decl hw s (.access c via ev a d)) (hk : ev.kind = .read)
    (hcoh : hw.dmaCoherent = true) : ev.value = ev.part.keep (s.word ev.loc) := by
  rcases ho with ⟨_, _, _, _, _, hp, _⟩ | ho | ⟨hTk, _⟩
  · exact hp hk
  · obtain ⟨_, _, _, _, _, _, _, _, hp, _, _, _, _, hval⟩ := ho
    rw [hp]
    exact (hval hk).1 hcoh
  · cases hTk

/-- An event that writes a byte the part covers does so in the events read. -/
theorem _root_.Gabbro.Core.Axiomatic.Execution.Meets.inEvents {x : Execution} {u : Nat} {p : Bytes} {o : Option Ev}
    (h : x.Meets u p) (he : x.event u = o) : meetsIn p o = true := by
  match o, he with
  | some (.access _ _ _ _), he => exact h _ _ _ _ he
  | none, _ => rfl
  | some e, _ => cases e <;> first | rfl | exact h _ _ _ _ ‹_›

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

/-- An update the reading finds surviving may be in the durable contents at every crash after it in B. -/
theorem mayPersist_of_in (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?)
    (hfwd : ∀ i j, Hb (Execution.ofList R dom dR (ua0 := ua)) i j → i < j) {w k : Nat} {l : Loc}
    (hk : (Execution.ofList R dom dR (ua0 := ua)).event k = some .crash ∨
      (Execution.ofList R dom dR (ua0 := ua)).event k = some .crashWarm) (hk1 : w < k) (hkl : k < evs.length)
    (hs : survivesIn evs l w = true) (hkw : keepsIn dR evs w = false) :
    (Execution.ofList R dom dR (ua0 := ua)).MayPersist w l k := by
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
    · have hx : (Execution.ofList R dom dR (ua0 := ua)).event w = evs[w]? := hpre w (by omega)
      cases he : evs[w]? with
      | none => simp only [undWritesIn, he, Bool.false_eq_true] at hu
      | some e =>
        rw [he] at hx
        cases e with
        | undWrite l' v =>
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨l', v, hx, ?_⟩))))))
          simp only [undWritesIn, he] at hu
          exact decide_eq_true_iff.mp hu
        | _ => simp only [undWritesIn, he, Bool.false_eq_true] at hu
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

/-- An update the reading finds surviving may still hold at a later event in B. -/
theorem survives_of_in (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?)
    (hfwd : ∀ i j, Hb (Execution.ofList R dom dR (ua0 := ua)) i j → i < j) {w j : Nat} {l : Loc} (hj : j = evs.length)
    (hs : survivesIn evs l w = true) (hkw : keepsIn dR evs w = false) :
    (Execution.ofList R dom dR (ua0 := ua)).Survives w l j := fun k hk hwk hkj =>
  mayPersist_of_in hpre hfwd hk (hfwd w k hwk) (hj ▸ hfwd k j hkj) hs hkw

/-- An update that certainly holds at a later event in B survives in the reading. -/
theorem survivesIn_of_surely (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?)
    (hfwd : ∀ i j, Hb (Execution.ofList R dom dR (ua0 := ua)) i j → i < j) (hfresh : FreshGen (Execution.ofList R dom dR (ua0 := ua)))
    (hcov : CovInv evs) {u : Nat} {l : Loc} (hu : u < evs.length) (hjR : (R[evs.length]?).isSome = true)
    (hs : (Execution.ofList R dom dR (ua0 := ua)).SurelySurvives u l evs.length) : survivesIn evs l u = true := by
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

end Gabbro.Core.AB
