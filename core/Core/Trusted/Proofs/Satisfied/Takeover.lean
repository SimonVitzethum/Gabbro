module

public import Core.Trusted.Proofs.Satisfied.Hardware
public import Core.Trusted.Proofs.Decl.PrintDeclText
public import Core.Trusted.Goal.Legs2

/-
  A driver whose device is compromised while it runs. The text shares a page with its device, gives it a second one,
  starts it, and takes the shared page back. In the run the bus side takes the device over and writes the shared page
  before the revoke, which is what the goal asks of a compromised device. The run is one of every model whose code
  begins with these instructions; that a checker accepts the text is not said here.
-/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref

/-- The instructions of the driver: two pages, each with its way out, the share and the grant, the start, the revoke. -/
def driverInstrs : List Instr :=
  [.const 0 1, .allocP 0 1 0 0 0, .branch 1 4, .stop, .allocP 1 1 0 0 0, .branch 1 8, .free 0, .stop, .share 0 0,
    .grant 1 0 none, .spawn 1 0 1, .revoke 0, .stop]

/-- The declarations of the driver: the clock device as context `1`, in its own domain and confined. -/
def driverDs : List DeclLine :=
  [.row 7, .row 9, .row 13, .row 18, .row 19, .row 21, .row 22, .row 24, .row 25, .row 26, .row 27, .row 28, .row 31,
    .row 32, .domain 0 0, .domain 1 1, .device .rtc 1 []]

/-- The text. -/
@[irreducible] def driverText : String := printDeclText driverDs

theorem driver_lines : declLines driverText = driverDs := by
  unfold driverText
  refine declLines_printDeclText fun d hd => ?_
  simp only [driverDs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact True.intro | exact Nat.zero_le _

/-- What the run needs of a program: its first instructions, its device and its parties. -/
structure Drives (code : Code) (decl : Decl) : Prop where
  starts : ∀ i, i < 13 → code.instr i = driverInstrs[i]?
  entry : code.entry 0 = 0
  program : decl.outside 0 = false
  device : decl.device 1 = true ∧ decl.outside 1 = false
  bus : decl.outside (busSide 1) = true

/-- The handle of the shared page. -/
def sharedPage : Cap := ⟨0, 0, true⟩

/-- What the bus side writes. -/
def busWrite : Event := ⟨busSide 1, .write, 0, .rlx, 0, none, 1, 0, 0, {}, none, none⟩

theorem later {l : List Step} {e : Option CEv} {es : List (Option CEv)} (h : List.Sublist l (emitted CEv.emit es)) :
    List.Sublist l (emitted CEv.emit (e :: es)) := h.trans (List.sublist_append_right _ _)

theorem of_env {l : List Step} {r : Step} {es : List (Option CEv)} (h : List.Sublist l (emitted CEv.emit es)) :
    List.Sublist (r :: l) (emitted CEv.emit (some (.env r) :: es)) := h.cons₂ r

theorem of_act {st : Step} {e : Option CEv} (h : (CEv.emit e).head? = some st) : st ∈ emitted CEv.emit [e] :=
  List.mem_append_left _ (List.mem_of_mem_head? h)

/-- **A compromised device writes the page the driver then takes back.** -/
theorem driver_taken {code : Code} {decl : Decl} (D : Drives code decl) (h : Hw) (hP : h.pool = none) (blind : Bool)
    (lvl rev : Nat → Nat) (dom : Ctx → Domain) : ∃ es u, ReachesBy (CStep code decl (goodHw h blind lvl rev)) (codeInit
        code dom) es u ∧
    ∃ shp, List.Sublist [.preempt (busSide 1) 1 0, .access (busSide 1) sharedPage busWrite none 0,
      .revoke 0 sharedPage shp] (emitted CEv.emit es) := by
  have runs : ∀ {u : CSys}, u.ref.started 0 = true → u.ref.ended 0 = false → ¬ CodeFinal decl u :=
    fun h1 h2 hf => Bool.false_ne_true (h2.symm.trans (hf 0 h1 D.program))
  have hi : codeInit code dom = ⟨State.empty dom none, upd (Ctl.init code) 0
      { pc := 0, reg := fun _ => 0, cap := fun _ => noCap, msg := fun _ => none, lab := fun _ => 0,
        rel := fun _ => false }, fun _ => 0, []⟩ := by
    refine congrArg (fun f => (⟨State.empty dom none, f, fun _ => 0, []⟩ : CSys)) (funext fun c => ?_)
    by_cases hc : c = 0
    · subst hc
      show Ctl.init code 0 = if (0 : Ctx) = 0 then _ else _
      rw [if_pos rfl, Ctl.init, D.entry]
    · show Ctl.init code c = if c = 0 then _ else _
      rw [if_neg hc]
  rw [hi]
  refine ⟨_, _, .cons _ (.act (c := 0) (runs rfl rfl) D.program rfl rfl (D.starts 0 (by omega)) (.const 0 1)) <|
    .cons _ (.act (c := 0) (runs rfl rfl) D.program rfl rfl (D.starts 1 (by omega))
      (.allocP 0 1 0 0 0 0 Nat.one_pos rfl (fun _ _ h => by cases h) (fun _ h => by cases h) ?_
        (fun _ _ h => by cases h) fun _ h => nomatch hP.symm.trans h)) <|
    .cons _ (.act (c := 0) (runs rfl rfl) D.program rfl rfl (D.starts 2 (by omega)) (.branchTaken 1 4 nofun)) <|
    .cons _ (.act (c := 0) (runs rfl rfl) D.program rfl rfl (D.starts 4 (by omega))
      (.allocP 1 1 0 0 0 512 Nat.one_pos (Nat.mod_self 512) (fun b cell h _ => ?_) (fun _ h => by cases h) ?_
        (fun _ _ h => by cases h) fun _ h => nomatch hP.symm.trans h)) <|
    .cons _ (.act (c := 0) (runs rfl rfl) D.program rfl rfl (D.starts 5 (by omega)) (.branchTaken 1 8 nofun)) <|
    .cons _ (.act (c := 0) (runs rfl rfl) D.program rfl rfl (D.starts 8 (by omega)) (.share 0 0)) <|
    .cons _ (.act (c := 0) (runs rfl rfl) D.program rfl rfl (D.starts 9 (by omega)) (.grant 1 0 none)) <|
    .cons _ (.act (c := 0) (runs rfl rfl) D.program rfl rfl (D.starts 10 (by omega)) (.spawn 1 0 1)) <|
    .cons _ (.env (r := .preempt (busSide 1) 1 0) ⟨D.bus, D.device.2, rfl, .inr ⟨D.device.1, rfl, rfl⟩⟩
      ⟨fun h => (by rcases h with h | h <;> cases h), fun _ => rfl⟩) <|
    .cons _ (.env (r := .access (busSide 1) sharedPage busWrite none 0) ⟨D.bus, fun _ => rfl, fun _ => ?_, rfl, .inl rfl,
      rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, Nat.two_pow_pos 64, nofun⟩ ⟨fun h => (by rcases h with h | h <;> cases
          h), fun
          _ => rfl⟩) <|
    .cons _ (.act (c := 0) (runs rfl rfl) D.program rfl rfl (D.starts 11 (by omega)) (.revoke 0)) (.refl _), ?last⟩
  case last =>
    exact ⟨_, later <| later <| later <| later <| later <| later <| later <| later <|
      of_env <| of_env <| List.singleton_sublist.mpr (of_act rfl)⟩
  · show 0 + 1 * 512 ≤ 2 ^ 64
    omega
  · by_cases hb : b = 0
    · subst hb
      have hs : cell.size = 1 * 512 := by
        cases h
        rfl
      exact .inl (by rw [hs])
    · have h' : (if b = 0 then _ else none) = some cell := h
      rw [if_neg hb] at h'
      cases h'
  · show 512 + 1 * 512 ≤ 2 ^ 64
    omega
  · refine .inl ⟨?_, fun _ => rfl, .inl ⟨List.not_mem_nil, _, rfl, rfl, nofun, ?_, fun _ _ =>
      .inr ?_⟩⟩
    · exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · show 0 / 512 * 512 ≤ 0 ∧ 0 < (0 + 1 * 512 + 512 - 1) / 512 * 512
      omega
    · show rawLayout (1 * 512) (0 - 0) = some (0, 1)
      exact if_pos (show (0 - 0 : Nat) < 1 * 512 by omega)

/-- The declarations and the placed code of the text have what the run needs, in every model that elaborates it to
    these instructions. -/
theorem driver_drives (M : CodeModel) (hM : M.elaborate driverText = ⟨fun pc => driverInstrs[pc]?, fun _ => 0⟩) :
    Drives (M.code driverText) (M.decl driverText) := by
  have hdev : devicesOfText driverText = [(.rtc, 1, (paramsOf []).normalize)] := by
    have hord : messageOrderedText driverText = false := by rw [messageOrderedText, driver_lines]; rfl
    rw [devicesOfText, hord, driver_lines]
    rfl
  have hbase : deviceBaseOfText driverText = 2 ^ 40 := by
    rw [deviceBaseOfText, driver_lines]
    rfl
  have hc : M.code driverText = LibAB.link ⟨fun pc => driverInstrs[pc]?, fun _ => 0⟩
      (LibAB.Code.ofList (LibAB.Device.rtc.program (paramsOf []).normalize) fun _ => 0) (2 ^ 40) fun c => c == 1 := by
    rw [CodeModel.code, hM, hdev, hbase, LibAB.withDevices, LibAB.withDevices]
  refine ⟨fun i hi => ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [hc]
    exact if_pos (Nat.lt_trans hi (by omega))
  · rw [hc]
    rfl
  all_goals
    simp only [CodeModel.decl, Decl.ofText, driver_lines]
    rfl

/-- A model that elaborates the text to its instructions. -/
def driverModel : CodeModel where
  elaborate _ := ⟨fun pc => driverInstrs[pc]?, fun _ => 0⟩
  accepts p := p == driverText
  siteOf _ _ := none
  srules := ⟨fun p => [p], fun _ => []⟩

theorem drives_erfuellbar : ∃ code decl, Drives code decl :=
  ⟨_, _, driver_drives driverModel rfl⟩

/-- **The text of a compromised device**: what the goal asks of one, but for the checker, holds of this text in every
    model that elaborates it to its instructions and gives it no pool. -/
theorem driver_compromised (M : CodeModel)
    (hM : M.elaborate driverText = ⟨fun pc => driverInstrs[pc]?, fun _ => 0⟩) (hP : M.pool driverText = none) :
    ∃ h es u c c' cap cap' ev shp, M.rowsHold driverText h ∧ ReachesBy (M.step driverText h) (M.init driverText) es u ∧
      ev.kind = .write ∧ cap.loc = cap'.loc ∧ cap.gen = cap'.gen ∧ List.Sublist [.preempt (busSide c) c 0,
        .access (busSide c) cap ev none 0, .revoke c' cap' shp] (emitted CEv.emit es) := by
  obtain ⟨h, hc⟩ := Hw.CryptoOk_erfuellbar
  have hk : ∀ i ∈ rowsOfText driverText, Kept i := by
    have hr : rowsOfText driverText = [7, 9, 13, 18, 19, 21, 22, 24, 25, 26, 27, 28, 31, 32, 29, 30] := by
      rw [rowsOfText, driver_lines]
      rfl
    rw [hr]
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨nofun, nofun, nofun⟩
  have hd : durableOfText driverText = none := by
    rw [durableOfText, driver_lines]
    rfl
  obtain ⟨es, u, hr, shp, hs⟩ := driver_taken (driver_drives M hM) { h with pool := M.pool driverText } hP
    (((S.osCatalogue (osOfText driverText)).map fun c => c.io.blind).getD false) (M.decl driverText).level
    (M.decl driverText).reveal (M.initDom driverText)
  refine ⟨_, es, u, 1, 0, sharedPage, sharedPage, busWrite, shp, rowsHold_good hc M _ hk, ?_, rfl, rfl, rfl, hs⟩
  rw [CodeModel.init, hd]
  exact hr

end Gabbro.Core.Goal
