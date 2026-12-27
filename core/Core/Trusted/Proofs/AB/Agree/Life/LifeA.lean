module

public import Core.Trusted.Proofs.AB.Agree.Step.StepHb
public import Core.Trusted.Proofs.AB.Agree.Step.StepHb2
public import Core.Trusted.Proofs.AB.Run.Spec
public import Core.Trusted.Proofs.AB.Run.Theorem

/-
  A and B agree on the life of cells. A step that uses a handle uses one its context holds, of a live cell:
  B finds the handle held, the cell created before the step in happens-before (the handle reached the
  context from the creation through grants, shares and protections, each of which the giver could make
  only holding the handle), and every end of the cell after the step in happens-before (A's race freedom
  orders every end of a cell after every earlier use of it, and a memory-safe run ends no cell before a
  use of it).
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- The context of a step that uses a handle has not ended. -/
theorem notEnded_of_use {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {k : Nat} {r : Step} {cap : Cap} (h : run[k]? = some r) (hu : r.capUsed = some cap) :
    ((State.empty dom dR).after (run.take k)).ended r.ctx = false := by
  obtain ⟨hk, hr⟩ := List.getElem?_eq_some_iff.mp h
  have ho := allSteps_at hR.origin hk
  rw [hr] at ho
  rcases ho with ⟨c0, _, hend, _, hc, _⟩ | ho | ⟨hT, _⟩
  · rw [hc]
    exact hend
  · cases r with
    | access c v ev a d => exact outside_not_ended hR.fit ho.1 k (Nat.le_of_lt hk)
    | grant c d cap' a => exact outside_not_ended hR.fit ho.1 k (Nat.le_of_lt hk)
    | share c d cap' => exact outside_not_ended hR.fit ho.1 k (Nat.le_of_lt hk)
    | devWrite c v ev => exact outside_not_ended hR.fit ho.1 k (Nat.le_of_lt hk)
    | _ => first | exact (ho : False).elim | (simp only [Step.capUsed, reduceCtorEq] at hu; done)
  · cases r <;> first | (simp only [Step.capUsed, reduceCtorEq] at hu; done) | cases hT

/-- The step gives back or erases the memory of a revoked cell: it uses no live cell. -/
def Reclaiming (s : State) : Step → Prop
  | .free _ via _ _ | .erase _ via => Reclaims s via
  | _ => False

/-- A step that uses a handle uses a usable one of its context, unless it gives back or
    erases a revoked cell. -/
theorem usable_of_use {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {k : Nat} {r : Step} {cap : Cap} (h : run[k]? = some r) (hu : r.capUsed = some cap)
    (hnr : ¬ Reclaiming ((State.empty dom dR).after (run.take k)) r := by exact id) :
    Usable ((State.empty dom dR).after (run.take k)) r.ctx cap := by
  obtain ⟨hk, hr⟩ := List.getElem?_eq_some_iff.mp h
  have hs := allSteps_at hR.guar.memorySafe hk
  have hc := allSteps_at hR.guar.confinement hk
  rw [hr] at hs hc
  cases r with
  | access c v ev a d => cases hu; exact hs.1
  | free c v d shp => cases hu; exact hs.elim (·.1) fun h => (hnr h).elim
  | quarantine c v => cases hu; exact hs
  | protect c v => cases hu; exact hs
  | crypto c key n p al d => cases hu; exact hs.1
  | wrap c key dest => cases hu; exact hs.1
  | erase c v => cases hu; exact hs.1.elim id fun h => (hnr h).elim
  | persist c v => cases hu; exact hs
  | revoke c v => cases hu; exact hs
  | grant c d cap' a => cases hu; exact hc
  | share c d cap' => cases hu; exact hc
  | devWrite c via ev => cases hu; exact hs.2.1
  | _ => cases hu

/-- The cell of a handle a step uses is there, with the handle's generation. -/
theorem cell_of_use {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {k : Nat} {r : Step} {cap : Cap} (h : run[k]? = some r) (hu : r.capUsed = some cap) :
    ∃ cell, ((State.empty dom dR).after (run.take k)).cells cap.loc = some cell ∧ cap.gen = cell.gen := by
  by_cases hrec : Reclaiming ((State.empty dom dR).after (run.take k)) r
  · cases r with
    | free c via d shp => cases hu; exact hrec.2.2.imp fun _ h => ⟨h.1, h.2.2⟩
    | erase c via => cases hu; exact hrec.2.2.imp fun _ h => ⟨h.1, h.2.2⟩
    | _ => exact hrec.elim
  · exact (usable_of_use hR h hu hrec).2.imp fun _ h => ⟨h.1, h.2.2⟩

/-- B finds the handle a step of A uses held by the step's context. -/
theorem holds_of_use {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {k : Nat} {r : Step} {cap : Cap} (h : run[k]? = some r) (hu : r.capUsed = some cap)
    (hnr : ¬ Reclaiming ((State.empty dom dR).after (run.take k)) r := by exact id) :
    (readX dom dR ua run).Holds r.ctx (toHandle cap) k := by
  have hk : k < run.length := (List.getElem?_eq_some_iff.mp h).1
  obtain ⟨g, hg, hgive, hnone⟩ := held_inv dom run dom (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) k (Nat.le_of_lt hk) r.ctx cap (usable_of_use hR h hu hnr).1
    (notEnded_of_use hR h hu)
  have hhw : (readStep ((State.empty dom dR).after (run.take k)) (readRun (State.empty dom dR) [] (run.take k)) r).ofHw =
      false := by
    rw [readStep_ofHw]
    cases r <;> first | rfl | cases hu
  exact holds_of_given hR.sw (Nat.le_refl k) (ev_of_run h) (Or.inl ⟨ctx_of_run hR h, hhw⟩)
    (fun l _ h1 h2 _ => absurd h2 (by omega)) hg hgive hnone

theorem run_grant_of {dom : Ctx → Domain} {run : Run} {k : Nat} {d c : Ctx} {h : Handle} {a : Option Nat}
    {shp : Nat} (he : (readX dom dR ua run).event k = some (.grant d c h a shp)) :
    ∃ cap a' shp', run[k]? = some (.grant d c cap a' shp') ∧ toHandle cap = h := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[k] = st
  intro hs
  cases st with
  | grant d' c' cap' a' shp' =>
    injection hs with h1 h2 h3 _ _
    subst h1 h2
    exact ⟨cap', a', shp', rfl, h3.symm⟩
  | _ => cases hs

theorem run_share_of {dom : Ctx → Domain} {run : Run} {k : Nat} {d c : Ctx} {h : Handle} {shp : Nat}
    (he : (readX dom dR ua run).event k = some (.share d c h shp)) :
    ∃ cap shp', run[k]? = some (.share d c cap shp') ∧ toHandle cap = h := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[k] = st
  intro hs
  cases st with
  | share d' c' cap' shp' =>
    injection hs with h1 h2 h3 _
    subst h1 h2
    exact ⟨cap', shp', rfl, h3.symm⟩
  | _ => cases hs

theorem run_protect_of {dom : Ctx → Domain} {run : Run} {k : Nat} {c : Ctx} {h : Handle}
    (he : (readX dom dR ua run).event k = some (.protect c h shp)) :
    ∃ via, run[k]? = some (.protect c via shp) ∧ toHandle via = h := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[k] = st
  intro hs
  cases st with
  | protect c' via shp' =>
    injection hs with h1 h2 h3
    subst h1
    subst h3
    exact ⟨via, rfl, h2.symm⟩
  | _ => cases hs

/-- The cell of a handle a context holds when another context forces it out was created before the forced exit
    in B's happens-before, when this holds for every use of a handle before `n`: the handle was given to the
    context by an event that synchronises with the exit. -/
theorem created_preempt {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    (n : Nat) (ihU : ∀ k, k < n → ∀ r cap, run[k]? = some r → r.capUsed = some cap →
      ¬ Reclaiming ((State.empty dom dR).after (run.take k)) r →
      ∃ a size o lb kd p, (readX dom dR ua run).Created a cap.loc size cap.gen o lb kd p ∧ Hb (readX dom dR ua run) a k) :
    ∀ s, s ≤ n → ∀ c₀ c'' cap shp, run[s]? = some (.preempt c₀ c'' shp) →
      cap ∈ ((State.empty dom dR).after (run.take s)).held c'' →
      ∃ a size o lb kd p, (readX dom dR ua run).Created a cap.loc size cap.gen o lb kd p ∧ Hb (readX dom dR ua run) a s := by
  intro s
  induction s using Nat.strongRecOn with
  | _ s ih =>
  intro hsn c₀ c'' cap _shp hrs hcap
  have hsl : s < run.length := (List.getElem?_eq_some_iff.mp hrs).1
  obtain ⟨g, hgs, hgive, hnone⟩ := held_inv' dom run dom (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) s (Nat.le_of_lt hsl) c'' cap hcap
  have hes := reading_at_step (s₀ := State.empty dom dR) hrs
  have hsw : ∀ e, (readX dom dR ua run).event g = some e → (e.ctx = c'' ∧ e.ofHw = false) →
      Hb (readX dom dR ua run) g s := fun e he hc =>
    Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hgs, Or.inl ⟨c₀, c'', _, e, _, hes, he, Or.inl hc⟩⟩)))))
  -- a grant or share to the context synchronises with its forced exit
  have hord : ∀ r, run[g]? = some r → ((∃ d h a shp, r = .grant d c'' h a shp) ∨ (∃ d h shp, r = .share d c'' h shp)) →
      Hb (readX dom dR ua run) g s := by
    intro r hr hw
    have hw : (∃ c₁ h a shp, r = .grant c₁ c'' h a shp) ∨ ∃ c₁ h shp, r = .share c₁ c'' h shp := hw
    refine stepHb_read hR (StepHb.sync ⟨hgs, ?_⟩)
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨c₀, c'', _, _, hrs, hr, Or.inr hw, ?_⟩)))))))))
    intro k h1 h2
    constructor
    · intro hk
      exact hnone k h1 h2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ((crash_reading (dR := dR) (dom := dom)).mp hk))))))))
    · intro hk
      exact hnone k h1 h2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ((crashWarm_reading (dR := dR) (dom := dom)).mp hk)))))))))
  rcases hgive with ⟨size, o, lb, kd, p, du, ly, shp, hge, _⟩ |
    ⟨size, o, lb, kd, p, du, ly, shp, content, hge, _⟩ | ⟨d, a, shp2, hge⟩ | ⟨d, shp2, hge⟩ |
    ⟨h0, _, hge, hb0, hg0, _⟩ | ⟨c3, hs3, _shp, hge, _, hm3⟩
  · exact ⟨g, size, o, lb, kd, p, Or.inl ⟨c'', du, ly, shp, hge⟩, hsw _ hge ⟨rfl, rfl⟩⟩
  · exact ⟨g, size, o, lb, kd, p, Or.inr ⟨c'', du, ly, shp, content, hge⟩, hsw _ hge ⟨rfl, rfl⟩⟩
  · obtain ⟨cap', a', _, hrg, hcap'⟩ := run_grant_of hge
    have hc' := toHandle_inj hcap'
    subst hc'
    obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := ihU g (by omega) _ cap' hrg rfl id
    exact ⟨a0, size, o, lb, kd, p, hcr, Hb.trans hb (hord _ hrg (Or.inl ⟨d, _, a', _, rfl⟩))⟩
  · obtain ⟨cap', _, hrg, hcap'⟩ := run_share_of hge
    have hc' := toHandle_inj hcap'
    subst hc'
    obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := ihU g (by omega) _ cap' hrg rfl id
    exact ⟨a0, size, o, lb, kd, p, hcr, Hb.trans hb (hord _ hrg (Or.inr ⟨d, _, _, rfl⟩))⟩
  · obtain ⟨via, hrg, hvia⟩ := run_protect_of hge
    obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := ihU g (by omega) _ via hrg rfl id
    have hl : via.loc = cap.loc := (congrArg Handle.base hvia).trans hb0
    have hg : via.gen = cap.gen := (congrArg Handle.gen hvia).trans hg0
    rw [hl, hg] at hcr
    exact ⟨a0, size, o, lb, kd, p, hcr, Hb.trans hb (hsw _ hge ⟨rfl, rfl⟩)⟩
  · obtain ⟨hgl, hst⟩ := reading_at (hge : (readRun (State.empty dom dR) [] run)[g]? = _)
    obtain ⟨hrr, hhs⟩ := readStep_preempt_inv hst.symm
    rw [hhs] at hm3
    obtain ⟨cap0, hcap0, hch⟩ := List.mem_map.mp hm3
    have hc0 := toHandle_inj hch
    subst hc0
    obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := ih g hgs (by omega) c'' c3 cap0 _
      (by rw [List.getElem?_eq_getElem hgl, hrr]) hcap0
    exact ⟨a0, size, o, lb, kd, p, hcr, Hb.trans hb (hsw _ hge ⟨rfl, rfl⟩)⟩

/-- The cell of a handle a step of A uses was created before the step in B's happens-before. -/
theorem created_hb {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run) :
    ∀ n k, k < n → ∀ r cap, run[k]? = some r → r.capUsed = some cap →
      ¬ Reclaiming ((State.empty dom dR).after (run.take k)) r →
      ∃ a size o lb kd p, (readX dom dR ua run).Created a cap.loc size cap.gen o lb kd p ∧ Hb (readX dom dR ua run) a k := by
  intro n
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk r cap hr hu hnr
    obtain ⟨s, hsk, hgives, _⟩ := holds_of_use hR hr hu hnr
    have hsk' := hR.hb s k hsk
    rcases hgives with ⟨size, o, lb, kd, p, du, ly, shp, hes, _⟩ |
      ⟨size, o, lb, kd, p, du, ly, shp, content, hes, _⟩ | ⟨d, a, shp2, hes⟩ | ⟨d, shp2, hes⟩ |
      ⟨h0, _, hes, hb0, hg0, _⟩ | ⟨c3, hs3, _shp, hes, _, hm3⟩
    · exact ⟨s, size, o, lb, kd, p, Or.inl ⟨r.ctx, du, ly, shp, hes⟩, hsk⟩
    · exact ⟨s, size, o, lb, kd, p, Or.inr ⟨r.ctx, du, ly, shp, content, hes⟩, hsk⟩
    · obtain ⟨cap', a', _, hrs, hcap⟩ := run_grant_of hes
      obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := ih s (by omega) _ cap' hrs rfl id
      have hl : cap'.loc = cap.loc := congrArg Handle.base hcap
      have hg : cap'.gen = cap.gen := congrArg Handle.gen hcap
      rw [hl, hg] at hcr
      exact ⟨a0, size, o, lb, kd, p, hcr, Hb.trans hb hsk⟩
    · obtain ⟨cap', _, hrs, hcap⟩ := run_share_of hes
      obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := ih s (by omega) _ cap' hrs rfl id
      have hl : cap'.loc = cap.loc := congrArg Handle.base hcap
      have hg : cap'.gen = cap.gen := congrArg Handle.gen hcap
      rw [hl, hg] at hcr
      exact ⟨a0, size, o, lb, kd, p, hcr, Hb.trans hb hsk⟩
    · obtain ⟨via, hrs, hvia⟩ := run_protect_of hes
      obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := ih s (by omega) _ via hrs rfl id
      have hl : via.loc = cap.loc := (congrArg Handle.base hvia).trans hb0
      have hg : via.gen = cap.gen := (congrArg Handle.gen hvia).trans hg0
      rw [hl, hg] at hcr
      exact ⟨a0, size, o, lb, kd, p, hcr, Hb.trans hb hsk⟩
    · obtain ⟨hsl, hst⟩ := reading_at (hes : (readRun (State.empty dom dR) [] run)[s]? = _)
      obtain ⟨hrr, hhs⟩ := readStep_preempt_inv hst.symm
      rw [hhs] at hm3
      obtain ⟨cap0, hcap0, hch⟩ := List.mem_map.mp hm3
      have hc0 := toHandle_inj hch
      subst hc0
      obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := created_preempt hR n ih s (by omega) _ c3 cap0 _
        (by rw [List.getElem?_eq_getElem hsl, hrr]) hcap0
      exact ⟨a0, size, o, lb, kd, p, hcr, Hb.trans hb hsk⟩

/-- No crash lies between the creation of a cell and a point at which A keeps it live: a crash ends every
    cell. -/
theorem noCrash_of_live {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {k : Nat} (hk : k ≤ run.length) {base : Loc} {cell : Cell}
    (hcell : ((State.empty dom dR).after (run.take k)).cells base = some cell) (hlive : cell.state = .live)
    {a size o lb : Nat} {kd : CellKind} {p : Nat} (hcr : (readX dom dR ua run).Created a base size cell.gen o lb kd p) :
    ¬ (readX dom dR ua run).CrashBetween a k := by
  rintro ⟨kc, hkc, h1, h2⟩
  have hak := hR.hb _ _ h1
  have hkk := hR.hb _ _ h2
  rcases hcr with ⟨c0, du0, ly0, shp0, hea⟩ | ⟨c0, du0, ly0, shp0, cv0, hea⟩
  · obtain ⟨_, _, _, cell0, hc0, hg0, _, _⟩ := reading_alloc (s₀ := State.empty dom dR) (run := run) hea
    have hge : GenAtLeast base cell.gen ((State.empty dom dR).after (run.take (a + 1))) :=
      ⟨cell0, hc0, Nat.le_of_eq hg0.symm⟩
    obtain ⟨cellk, hck, hgk⟩ := after_take_mono (Q := GenAtLeast base cell.gen)
      (fun s r hr h => apply_genAtLeast s r hr h) _ run (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (by omega : a + 1 ≤ kc) hge
    have hdead : Dead base cell.gen ((State.empty dom dR).after (run.take (kc + 1))) := by
      rcases hkc with hkc | hkc
      · have hrk := (crash_reading (dR := dR) (dom := dom)).mpr hkc
        have hkcl : kc < run.length := (List.getElem?_eq_some_iff.mp hrk).1
        have hrk' : run[kc] = .crash := by
          rw [List.getElem?_eq_getElem hkcl] at hrk
          exact Option.some.inj hrk
        rw [after_succ _ run hkcl, hrk']
        exact ⟨{ cellk with state := .freed }, by rw [apply_crash_cells, hck]; rfl, hgk, fun _ h => by cases h⟩
      · have hrk := (crashWarm_reading (dR := dR) (dom := dom)).mpr hkc
        have hkcl : kc < run.length := (List.getElem?_eq_some_iff.mp hrk).1
        have hrk' : run[kc] = .crashWarm := by
          rw [List.getElem?_eq_getElem hkcl] at hrk
          exact Option.some.inj hrk
        rw [after_succ _ run hkcl, hrk']
        exact ⟨{ cellk with state := .freed }, by rw [apply_crashWarm_cells, hck]; rfl, hgk, fun _ h => by cases h⟩
    have hd := dead_stays _ run hdead (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (k - (kc + 1)) (by omega)
    rw [show kc + 1 + (k - (kc + 1)) = k by omega, Dead, hcell] at hd
    obtain ⟨cell', hc', _, hnl⟩ := hd
    cases hc'
    exact hnl rfl hlive
  · obtain ⟨_, _, _, cell0, hc0, hg0, _, _⟩ := reading_allocFresh (s₀ := State.empty dom dR) (run := run) hea
    have hge : GenAtLeast base cell.gen ((State.empty dom dR).after (run.take (a + 1))) :=
      ⟨cell0, hc0, Nat.le_of_eq hg0.symm⟩
    obtain ⟨cellk, hck, hgk⟩ := after_take_mono (Q := GenAtLeast base cell.gen)
      (fun s r hr h => apply_genAtLeast s r hr h) _ run (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (by omega : a + 1 ≤ kc) hge
    have hdead : Dead base cell.gen ((State.empty dom dR).after (run.take (kc + 1))) := by
      rcases hkc with hkc | hkc
      · have hrk := (crash_reading (dR := dR) (dom := dom)).mpr hkc
        have hkcl : kc < run.length := (List.getElem?_eq_some_iff.mp hrk).1
        have hrk' : run[kc] = .crash := by
          rw [List.getElem?_eq_getElem hkcl] at hrk
          exact Option.some.inj hrk
        rw [after_succ _ run hkcl, hrk']
        exact ⟨{ cellk with state := .freed }, by rw [apply_crash_cells, hck]; rfl, hgk, fun _ h => by cases h⟩
      · have hrk := (crashWarm_reading (dR := dR) (dom := dom)).mpr hkc
        have hkcl : kc < run.length := (List.getElem?_eq_some_iff.mp hrk).1
        have hrk' : run[kc] = .crashWarm := by
          rw [List.getElem?_eq_getElem hkcl] at hrk
          exact Option.some.inj hrk
        rw [after_succ _ run hkcl, hrk']
        exact ⟨{ cellk with state := .freed }, by rw [apply_crashWarm_cells, hck]; rfl, hgk, fun _ h => by cases h⟩
    have hd := dead_stays _ run hdead (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (k - (kc + 1)) (by omega)
    rw [show kc + 1 + (k - (kc + 1)) = k by omega, Dead, hcell] at hd
    obtain ⟨cell', hc', _, hnl⟩ := hd
    cases hc'
    exact hnl rfl hlive

end Gabbro.Core.AB
