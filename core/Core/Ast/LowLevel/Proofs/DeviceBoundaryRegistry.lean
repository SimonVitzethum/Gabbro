module

public import Core.Ast.LowLevel.Proofs.DeviceRegisters
public import Core.Katalog.Erfuellbar

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Device

open Gabbro.Core.Text Katalog Maschine

/-- The single range check in an elaborated fallible register-reading unit. -/
structure NumericBoundaryRow where
  object : Objekt
  offset : Nat
  range : ReadRange
  destination : Identifier
  failure : Identifier

def Denotation.numericBoundaryReport : Denotation k scope → List NumericBoundaryRow
  | .fallibleRead destination binding offset range failure =>
    [⟨binding.object, offset, range, destination, failure⟩]
  | .read .. | .write .. | .transition .. | .consume .. => []

/-- The report selects exactly the same device declaration as elaboration. -/
def numericBoundaryReport (names : SourceScope k) (source : Source scope) :
    Option (List NumericBoundaryRow) :=
  (elaborate names source).map Denotation.numericBoundaryReport

/-- Each reported check comes from the same registered operation in both
    rule tables. The table also supplies the source's allowed outside action. -/
def DeviceBoundaryReportAussage : Prop :=
  ∀ (k : Katalog) (scope : Scope) (names : SourceScope k) (source : Source scope)
    (locals : Ast.Umgebung scope) (d : Denotation k scope),
    elaborate names source = some d →
    numericBoundaryReport names source = some d.numericBoundaryReport ∧
    ∀ row ∈ d.numericBoundaryReport,
      ∃ (binding : Binding k),
        d = .fallibleRead row.destination binding row.offset row.range row.failure ∧
        row.object = binding.object ∧
        Annahme.AussenLokal (d.unit locals) ∧
        (∀ instr, (d.unit locals).system.regel instr =
          registerRule binding (.fallibleRead row.offset row.range))

theorem deviceBoundaryReport : DeviceBoundaryReportAussage := by
  intro k scope names source locals d elaborated
  refine ⟨by rw [numericBoundaryReport, elaborated] <;> rfl, ?_⟩
  intro row reported
  cases d with
  | read | write | transition | consume =>
    change row ∈ ([] : List NumericBoundaryRow) at reported
    exact (List.not_mem_nil reported).elim
  | fallibleRead destination binding offset range failure =>
    change row ∈ [⟨binding.object, offset, range, destination, failure⟩] at reported
    obtain rfl := List.mem_singleton.mp reported
    refine ⟨binding, rfl, rfl, ?_, fun _ => rfl⟩
    exact register_unit_aussenLokal _ binding (.fallibleRead offset range) .ready none
      _ rfl (fun _ => rfl)


/-- A real fallible register read selects the reported check on every platform
    with the standard register map. The same declared check has both results. -/
def DeviceBoundaryReportErfuellbarAussage : Prop :=
  ∀ (platform : Plattform), ∃ (names : SourceScope platform.katalog) (source : Source [])
    (text : RawText) (row : NumericBoundaryRow) (binding : Binding platform.katalog)
    (start : AussenStart) (h : Katalog.Umgebung) (acceptView declineView : AussenSicht),
    let d : Denotation platform.katalog [] :=
      .fallibleRead row.destination binding row.offset row.range row.failure
    let accept : Antwort := ⟨binding.handle.origin, [binding.handle.origin], .ok (.register 1)⟩
    let decline : Antwort := ⟨binding.handle.origin, [binding.handle.origin], .ok (.register 2)⟩
    let E := d.unit leereUmgebung
    let before := (I.startzustand E start).2
    let access : RegisterAccess := .fallibleRead row.offset row.range
    let issue : Plan := { internal with aktion := .frage (binding.question access) }
    let after := setFrame before entryContext
      { before.lokal entryContext with pending := some (binding.question access) }
    Parse text source ∧ elaborate names source = some d ∧
    numericBoundaryReport names source = some [row] ∧
    Annahme.AussenLokal E ∧
    Hardware E.katalog h ∧ E.ZulStart h start ∧
    h.politik.sicht 0 [] = acceptView ∧ h.politik.sicht 1 [] = declineView ∧
    E.system.ISchritt entryContext before () [issue] after ∧
    E.system.ImplSchritt entryContext before () [issue] after ∧
    atomar platform acceptView (binding.question access) = .antwort accept ∧
    atomar platform declineView (binding.question access) = .antwort decline ∧
    Aussen.GueltigBeiCommit platform acceptView (binding.question access) ∧
    Aussen.GueltigBeiCommit platform declineView (binding.question access) ∧
    d.resume ((RegisterAccess.fallibleRead row.offset row.range).result accept) =
      .bind row.destination 1 ∧
    d.resume ((RegisterAccess.fallibleRead row.offset row.range).result decline) = .branch row.failure

private theorem fallibleParse (destination : Identifier) (register : RegisterName) (handler : Identifier)
    (source : Source []) (form : source = .fallibleRead destination register handler) :
    Parse (PrintedToken.render source.printPieces) source := by
  subst source
  let tree : Source [] := .fallibleRead destination register handler
  obtain ⟨pieces, lexical, align⟩ := PrintedToken.renderLexed 0 tree.printPieces
  refine ⟨True.intro, pieces, lexical, ?_⟩
  have symbols : ∀ ts : List LocatedToken,
      DerivesSymbols (tokenGrammar (Reads [])) (ts.map Symbol.terminal) ts := by
    intro ts
    induction ts with
    | nil => exact .nil
    | cons t ts ih => exact .terminal ih
  have reads : Reads [] (canonicalTokens pieces) tree := by
    rw [align]
    exact .fallibleRead destination register handler
  exact .production ⟨semanticTokens pieces, rfl, reads⟩ (symbols (semanticTokens pieces))

private def reportBinding (platform : Plattform) : Binding platform.katalog where
  handle := ⟨0, ⟨⟨.virtio, 0⟩, 0⟩, [.read]⟩
  row := platform.virtio
  selected := by
    cases platform <;>
      simp only [Katalog.enthaelt, Plattform.katalog, Plattform.zeilen, Plattform.endpunkte,
        List.map_cons, List.mem_append, List.mem_cons, eq_self, or_true, true_or]
  described := by cases platform <;> rfl

private def reportView (binding : Binding k) (value : Nat) : AussenSicht :=
  ⟨fun o => ⟨0, o == binding.object, true, [], fun _ => value⟩,
    fun endpoint channel =>
      if endpoint == binding.object.endpoint && channel == binding.handle.channel then
        some binding.handle else none,
    fun _ _ => none⟩

private theorem reportReplies (platform : Plattform) (range : ReadRange) :
    let binding := reportBinding platform
    let question := binding.question (.fallibleRead 0x70 range)
    let origin := binding.handle.origin
    atomar platform (reportView binding 1) question = .antwort ⟨origin, [origin], .ok (.register 1)⟩ ∧
    atomar platform (reportView binding 2) question = .antwort ⟨origin, [origin], .ok (.register 2)⟩ := by
  cases platform <;> exact ⟨rfl, rfl⟩

private theorem reportImageValid (platform : Plattform) : image.gueltig platform.ziel := by
  refine ⟨?_, ?_, ?_⟩
  · cases platform <;> exact List.Mem.head _
  · intro a byte present
    change (if a = 0 then some 0 else none) = some byte at present
    split at present
    · rename_i atZero
      subst a
      exact Nat.pow_pos (Nat.zero_lt_succ _)
    · cases present
  · intro a member
    obtain rfl := List.mem_singleton.mp member
    exact ⟨0, rfl⟩

theorem deviceBoundaryReport_erfuellbar : DeviceBoundaryReportErfuellbarAussage := by
  intro platform
  let binding := reportBinding platform
  let range : ReadRange := ⟨1, 1, Nat.le_refl _⟩
  let row : Register := ⟨0x70, 4, true, true, false, none⟩
  let declaration : RegisterDeclaration platform.katalog :=
    ⟨binding, row, by cases platform <;> rfl, some range⟩
  let device := keywordName 'd' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)
  let field := keywordName 'r' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)
  let destination := keywordName 'x' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)
  let handler := keywordName 'h' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)
  let register : RegisterName := ⟨device, field⟩
  let resolve (name : RegisterName) :=
    if (name.device.val, name.field.val) == (device.val, field.val) then some declaration else none
  let names : SourceScope platform.katalog :=
    ⟨resolve, fun _ => none⟩
  let source : Source [] := .fallibleRead destination register handler
  let d : Denotation platform.katalog [] := .fallibleRead destination binding row.offset range handler
  let checked : NumericBoundaryRow := ⟨binding.object, row.offset, range, destination, handler⟩
  have lowered : elaborate names source = some d := by
    simp only [elaborate, names, resolve, source, register, beq_self_eq_true, if_true] <;> rfl
  have report := deviceBoundaryReport _ _ names source leereUmgebung d lowered
  obtain ⟨_, _, _, localRule, _⟩ := report.2 checked (List.mem_cons_self)
  let outside := reportView binding
  let visible : Nat → AussenVerlauf → AussenSicht := fun time _ => if time = 0 then outside 1 else outside 2
  let h := Katalog.Umgebung.referenz platform.katalog 1 visible
  have hardware : Hardware platform.katalog h :=
    Katalog.Umgebung.referenz_hardware _ _ _ platform.katalog_wohlgeformt (Nat.zero_lt_succ _)
  obtain ⟨start, admitted, _⟩ := zulStart_leer_erfuellbar hardware (reportImageValid platform)
  let E := d.unit leereUmgebung
  let before := (I.startzustand E start).2
  let access : RegisterAccess := .fallibleRead row.offset range
  let issue : Plan := { internal with aktion := .frage (binding.question access) }
  let after := setFrame before entryContext
    { before.lokal entryContext with pending := some (binding.question access) }
  have bok : before.buchung = startBuchung binding.object binding.handle := by
    change startDeviceBuchung binding start = _
    have granted : start.outside = outside 1 := admitted.2.2.2.2.2.2.2
    unfold startDeviceBuchung deviceHandoffValid
    rw [granted] <;> rfl
  have authority : Befugt binding .ready access before entryContext := by
    refine ⟨by rw [bok] <;> rfl, rfl, ?_, ?_⟩
    · intro request member
      change request ∈ [⟨binding.handle, Recht.read⟩] at member
      obtain rfl := List.mem_singleton.mp member
      change before.buchung.aussengriff entryContext binding.handle .read
      rw [bok]
      exact ⟨rfl, rfl, List.mem_cons_self⟩
    · change (binding.row.register row.offset).any (fun r => r.read && !r.consume) = true
      rw [declaration.described] <;> rfl
  have step : Rule binding access .ready none entryContext before issue after := .issue authority rfl
  have accepted := (reportReplies platform range).1
  have rejected := (reportReplies platform range).2
  refine ⟨names, source, PrintedToken.render source.printPieces, checked, binding, start, h, outside 1, outside 2,
    fallibleParse destination register handler source rfl, lowered, report.1, localRule, hardware,
    admitted, rfl, rfl, ?_, ?_, accepted, rejected, ?_, ?_, rfl, rfl⟩
  · exact ⟨(), rfl, issue, rfl, step⟩
  · exact ⟨(), rfl, issue, rfl, step⟩
  · exact register_commit _ binding access _ _ accepted rfl
  · exact register_commit _ binding access _ _ rejected rfl

end Gabbro.Core.Ast.LowLevel.Device
