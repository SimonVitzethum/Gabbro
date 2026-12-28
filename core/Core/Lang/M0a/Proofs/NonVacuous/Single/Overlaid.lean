module

public import Core.Lang.M0a.Proofs.NonVacuous.Single.OnB
public import Core.Lang.M0a.Proofs.NonVacuous.Named
public import Core.Lang.M0a.Proofs.Place.Sites
public import Core.Trusted.Proofs.AB.Run.Coupled

/-
  A text whose devices lie where its own code should: at the address of its first line stands the first instruction of
  the device. So the line names an effect nothing has, on A (`effects_broken`) and on B (`effects_brokenB`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.AB
open Gabbro.Core

/-- The header: the code of a timer from line 28 on. -/
def laidHead : List DeclLine := fullHead [.deviceBase 28, .device .timer 1 [], .row 32]

def laidText : List Stmt := [.mark 5, .const (.num 0) 0, .stop]

/-- What the text is on both machines. -/
structure Laid (p : String) : Prop where
  no : ¬ stage.accepts p
  well : WellFormedText p
  selects : Selects stage p
  holds : ∀ x, stage.rowsHold p (refHw p x)
  instr : (stage.code p).instr 28 = some (.const 0 0)
  entry : (stage.code p).entry 0 = 28
  site : ∃ k, siteOfAddr p 28 = some k ∧ (sitesOf p)[k]? = some [.mark]
  inside : (stage.decl p).outside 0 = false
  device : deviceCtx p 0 = false

theorem laid_pin : Pin laidHead laidText := pin_of rfl

theorem laid_rows : rowsOk laidHead = true := rfl

theorem laid_lines : Readable laidHead laidText := readable_of laid_pin.ok

theorem laid_devices : ∃ D, devicesOfText (refText laidHead laidText) = [(.timer, 1, D)] := by
  refine ⟨{ (paramsOf []).normalize with ordered := messageOrderedText (refText laidHead laidText) }, ?_⟩
  unfold devicesOfText
  rw [laid_lines.declLines]
  rfl

theorem laid_code : ∃ D, stage.code (refText laidHead laidText) =
    Gabbro.Core.LibAB.withDevices (elaborateText (refText laidHead laidText)) 28 [(.timer, 1, D)] := by
  obtain ⟨D, hd⟩ := laid_devices
  have hb : deviceBaseOfText (refText laidHead laidText) = 28 := by
    unfold deviceBaseOfText
    rw [laid_lines.declLines]
    rfl
  refine ⟨D, ?_⟩
  show Gabbro.Core.LibAB.withDevices (elaborateText _) (deviceBaseOfText _) (devicesOfText _) = _
  rw [hd, hb]

/-- At the address the code of a timer lies at stands its first instruction. -/
theorem timer_first (code : Code) (b c : Nat) (D : Gabbro.Core.LibAB.DeviceParams) :
    (Gabbro.Core.LibAB.withDevices code b [(.timer, c, D)]).instr b = some (.const 0 0) := by
  refine (if_neg (Nat.lt_irrefl b)).trans ?_
  rw [Nat.sub_self]
  rfl

/-- The program keeps the entries of its own contexts. -/
theorem timer_entry (code : Code) (b c c' : Nat) (D : Gabbro.Core.LibAB.DeviceParams) (h : (c' == c) = false) :
    (Gabbro.Core.LibAB.withDevices code b [(.timer, c, D)]).entry c' = code.entry c' :=
  if_neg fun h1 => Bool.false_ne_true (h.symm.trans h1)

/-- Where no entry is declared, context `0` starts behind the header. -/
theorem entry_head {ds : List DeclLine} {ss : List Stmt} (R : Readable ds ss)
    (he : entriesOfText (refText ds ss) = []) :
    (elaborateText (refText ds ss)).entry 0 = ds.length := by
  show addrOfText _ _ = _
  rw [he, R.addr, List.find?_nil]
  exact R.headerLen

theorem laid_instr : (stage.code (refText laidHead laidText)).instr 28 = some (.const 0 0) := by
  obtain ⟨D, hc⟩ := laid_code
  rw [hc]
  exact timer_first _ _ _ _

theorem laid_entry : (stage.code (refText laidHead laidText)).entry 0 = 28 := by
  have he : entriesOfText (refText laidHead laidText) = [] := by
    rw [entriesOfText, families_eq, laid_lines.declLines]
    rfl
  obtain ⟨D, hc⟩ := laid_code
  have h1 := entry_head laid_lines he
  rw [hc, timer_entry _ _ _ _ _ rfl, h1]
  rfl

theorem laid_site : ∃ k, siteOfAddr (refText laidHead laidText) 28 = some k ∧
    (sitesOf (refText laidHead laidText))[k]? = some [.mark] := by
  rcases site_at (text := refText laidHead laidText) (pc := 28) (i := .mark 5) (laid_lines.instr 28)
    with ⟨h, -⟩ | ⟨e, k, h, h1, h2⟩
  · cases h
  · cases h
    exact ⟨k, h1, h2⟩

theorem laid_holds (x : Bool) : stage.rowsHold (refText laidHead laidText) (refHw (refText laidHead laidText) x) := by
  have row : ∀ i ∈ rowsOfText (refText laidHead laidText), (catalogue i).holds (fullHw (refText laidHead laidText)) ∧
      i % 32 ≠ 8 := fun i hi =>
    ⟨goodHw_row keyedHw_ok _ _ _ (laid_pin.head.kept laid_rows i hi).1, (laid_pin.head.kept laid_rows i hi).2⟩
  exact ⟨fun i hi => holds_crashes x (row i hi).2 (row i hi).1,
    ⟨⟨9, Nat.le_of_ble_eq_true rfl, rfl⟩, fun _ _ _ => Nat.one_pos⟩, rfl, rfl, rfl, rfl, rfl⟩

theorem laid : Laid (refText laidHead laidText) := by
  refine ⟨laid_pin.no, laid_pin.well, laid_pin.head.selects laid_rows, laid_holds, laid_instr, laid_entry, laid_site,
    ?_, ?_⟩
  · unfold CodeModel.decl Decl.ofText
    dsimp only
    rw [laid_lines.declLines]
    rfl
  · obtain ⟨D, hd⟩ := laid_devices
    unfold deviceCtx
    rw [hd]
    rfl

/-- The first step of the program is one of the device. -/
theorem effects_broken : ∃ p h, RefusedOn stage p h ∧ ¬ EffectsFaithful (stage.step p h) (stage.init p) (sitesOf p)
    (stage.siteOf p) (deviceCtx p) := by
  obtain ⟨p, L⟩ : ∃ p, Laid p := ⟨_, laid⟩
  refine ⟨p, refHw p false, ⟨L.no, L.well, L.selects, L.holds false, rfl⟩, fun h => ?_⟩
  obtain ⟨k, h1, h2⟩ := L.site
  have hp : ((stage.init p).ctl 0).pc = 28 := L.entry
  have h5 : (stage.code p).instr ((stage.init p).ctl 0).pc = some (.const 0 0) := (congrArg _ hp).trans L.instr
  have h3 := CStep.act (code := stage.code p) (decl := stage.decl p) (hw := refHw p false) (u := stage.init p)
    (c := 0) (i := .const 0 0) (r := none) (fun hf => by cases (hf 0 rfl L.inside)) L.inside rfl rfl
    ((congrArg _ hp).trans L.instr) (.const 0 0)
  obtain ⟨ef, h4, -⟩ := (h.2.2 _ (.cons h3 (.nil _)) 0 0 none _ _ _ _ _ rfl L.device).2 k _
    ((congrArg (siteOfAddr p) hp).trans h1) h2
  cases h4

/-- The execution in which nothing happens is one of every program. -/
theorem nothing_runs (p : String) {h : Hw} (hc : h.dmaCoherent = true) :
    ∃ x, stage.execsB p h x ∧ ∀ i, x.event i = none := by
  have h1 := coupled_fit (hw := h) stage (p := p) hc (.refl _) (KeepsAll.keeps trivial)
    (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
  exact ⟨_, h1, fun _ => rfl⟩

/-- A context that stands at an instruction without an event at the address of a site. -/
theorem idle_site {E : Axiomatic.Execution → Prop} {code : Code} {hw : Hw} {outside dev : Ctx → Bool}
    {sites : List (List Effect)} {siteOf : Nat → Option Nat} {x : Axiomatic.Execution} {pc k r v : Nat}
    {es : List Effect}
    (hx : E x) (hn : ∀ i, x.event i = none) (hp : code.entry 0 = pc) (hi : code.instr pc = some (.const r v))
    (h1 : siteOf pc = some k) (h2 : sites[k]? = some es) (ho : outside 0 = false) (hd : dev 0 = false) :
    ¬ Axiomatic.EffectsFaithfulB E code hw outside sites siteOf dev := fun h => by
  subst hp
  exact ((h.2.2 x hx 0 [] (Axiomatic.TCtl.init code 0) [] (.const r v) ho hd (.inl rfl)
    ⟨(fun i _ h => by rw [hn i] at h; cases h), nofun, List.Pairwise.nil⟩ _ (.inr rfl) (.here (.done _)) rfl
      hi).2 k _ h1 h2).2.1 _ (.const r v)

/-- And so on B, where the context has done nothing yet. -/
theorem effects_brokenB : ∃ p h, RefusedOn stage p h ∧ ¬ Axiomatic.EffectsFaithfulB (stage.execsB p h) (stage.code p) h
    (stage.decl p).outside (sitesOf p) (stage.siteOf p) (deviceCtx p) := by
  obtain ⟨p, L⟩ : ∃ p, Laid p := ⟨_, laid⟩
  obtain ⟨k, h1, h2⟩ := L.site
  obtain ⟨x, hx, hn⟩ := nothing_runs p (h := refHw p false) rfl
  exact ⟨p, refHw p false, ⟨L.no, L.well, L.selects, L.holds false, rfl⟩,
    idle_site hx hn L.entry L.instr h1 h2 L.inside L.device⟩

end Gabbro.Core.Lang.M0a
