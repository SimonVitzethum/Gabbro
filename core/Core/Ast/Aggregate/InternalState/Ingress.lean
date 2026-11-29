module

public import Core.Ast.Aggregate.InternalState.Narrow
public import Core.Ast.Semantik.Elaborierung
public import Core.Aussen.Frage.Verbrauche
public import Core.Aussen.Provenienz

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Katalog

/-- Numeric ingress validates a raw value against the unit's declared interval and
    retains its provenance after successful validation. -/
def validateInteger (lo hi : Int) (raw : Aussen.Wert Int) : Option (Aussen.Wert (Zahl lo hi)) :=
  (narrow lo hi raw.inhalt).map fun refined => ⟨refined, raw.spur⟩

/-- Catalogue kind validation stays first, followed by one numerical test. A refused
    value is never made available at the narrower type. -/
def validateReply (lo hi : Int) (question : Frage) (reply : Antwort) :
    Option (Aussen.Wert (Zahl lo hi)) := do
  let raw ← reply.uebersetzt question
  let number ← Semantik.alsGanzzahl raw
  validateInteger lo hi (Aussen.ausAntwort reply number.zahl.wert)

def IntegerIngressAussage : Prop :=
  ∀ lo hi (raw : Aussen.Wert Int),
    ((∃ refined, validateInteger lo hi raw = some refined ∧ refined.inhalt.wert = raw.inhalt ∧
      refined.spur = raw.spur) ↔ checkNarrow lo hi raw.inhalt = true) ∧
    (validateInteger lo hi raw = none ↔ checkNarrow lo hi raw.inhalt = false)

theorem integerIngress : IntegerIngressAussage := by
  intro lo hi raw
  have result := narrowResult lo hi raw.inhalt
  cases h : narrow lo hi raw.inhalt with
  | none =>
    have rejected := result.2.mp h
    simp only [validateInteger, h, Option.map_none, reduceCtorEq, false_and,
      exists_false, rejected, Bool.false_eq_true, iff_self, and_self]
  | some n =>
    have exactValue : n.wert = raw.inhalt := by
      unfold narrow at h
      split at h
      · cases h
        rfl
      · cases h
    have accepted := result.1.mp ⟨n, h, exactValue⟩
    constructor
    · exact ⟨fun _ => accepted, fun _ => ⟨⟨n, raw.spur⟩, by simp only [validateInteger, h, Option.map_some],
        exactValue, rfl⟩⟩
    · simp only [validateInteger, h, Option.map_some, reduceCtorEq, accepted, reduceCtorEq]

/-- Numeric validation composes with the existing answer translator without losing origin. -/
def NumericReplyIngressAussage : Prop :=
  ∀ lo hi q a raw number, a.uebersetzt q = some raw → Semantik.alsGanzzahl raw = some number →
    ((∃ refined, validateReply lo hi q a = some refined ∧ refined.inhalt.wert = number.zahl.wert ∧
      refined.spur = Aussen.einzel a.origin) ↔ checkNarrow lo hi number.zahl.wert = true) ∧
    (validateReply lo hi q a = none ↔ checkNarrow lo hi number.zahl.wert = false)

theorem numericReplyIngress : NumericReplyIngressAussage := by
  intro lo hi q a raw number ht hn
  simpa only [validateReply, ht, hn, bind, Option.bind, Aussen.ausAntwort] using
    integerIngress lo hi (Aussen.ausAntwort a number.zahl.wert)

/-- The existing consume transaction owns the input cursor. Numerical validation
    must move into that transaction when the boundary form is wired to the source:
    catalogue refusal leaves the cursor alone, numerical failure consumes the
    answer and follows the source's failure edge. -/
def ReplyCursorAussage : Prop :=
  ∀ (form : Semantik.Schrittform) c (s : Semantik.Zustand) ev,
    s.naechsteAntwort c = some ev →
    (AntwortEreignis.gueltigBeiCommit (s.lokal c).platform ev →
      (form.verbraucheNach c s).verbraucht c = s.verbraucht c + 1) ∧
    (¬ AntwortEreignis.gueltigBeiCommit (s.lokal c).platform ev →
      (form.verbraucheNach c s).verbraucht = s.verbraucht)

theorem replyCursor : ReplyCursorAussage := by
  intro form c s ev next
  exact ⟨fun valid => (Aussenfrage.verbraucheEinmalLesen.1 form c s ev next valid).1,
    Aussenfrage.verbraucheEinmalLesen.2.1 form c s ev next⟩

/-- Numeric part of the admitted consume transaction. The normal consume path
    handles catalogue errors and nonnumeric replies. The numeric failure block
    gets the original frame and the advanced receive cursor. The typed result
    carries the provenance label for the receiving binding. -/
def consumeNumericReply (c : Maschine.Kontext) (slot failure : Nat) (lo hi : Int)
    (s : Semantik.Zustand) (ev : AntwortEreignis) (_pending : s.naechsteAntwort c = some ev)
    (_valid : AntwortEreignis.gueltigBeiCommit (s.lokal c).platform ev)
    (raw : Dynamisch) (_translated : ev.reply.uebersetzt ev.question = some raw)
    (number : Semantik.Ganzzahl) (_numeric : Semantik.alsGanzzahl raw = some number) :
    Option (Aussen.Wert (Zahl lo hi)) × Semantik.Zustand :=
  let consumed := s.verbrauche c
  let result := validateInteger lo hi (Aussen.ausAntwort ev.reply number.zahl.wert)
  let frame := s.lokal c
  let next := match result with
    | some typed => frame.schreibe slot (some ⟨.int lo hi, typed.inhalt⟩)
    | none => { frame with pc := failure }
  (result, { consumed with lokal := Function.update consumed.lokal c next })

/-- The same pending reply is taken on both numerical outcomes. Its number and
    origin reach the typed binding on success. Failure writes no raw value. -/
def NumericReplyTransferAussage : Prop :=
  ∀ c slot failure lo hi s ev pending valid raw translated number numeric,
    let (result, next) := consumeNumericReply c slot failure lo hi s ev pending valid
      raw translated number numeric
    next.verbraucht c = s.verbraucht c + 1 ∧
    (∀ other, other ≠ c → next.verbraucht other = s.verbraucht other) ∧
    (match result with
      | some typed =>
        typed.inhalt.wert = number.zahl.wert ∧ typed.spur ev.reply.origin ∧
        (next.lokal c).temp slot = some ⟨.int lo hi, typed.inhalt⟩ ∧
        (next.lokal c).pc = (s.lokal c).pc + 1
      | none =>
        (next.lokal c).temp = (s.lokal c).temp ∧ (next.lokal c).pc = failure)

/-- The deployment proof must find an actual admitted numeric answer in a unit
    run. The same raw input witnesses both validation branches at different
    declared intervals. -/
def NumericReplyTransferErfuellbarAussage : Prop :=
  ∃ (p : Semantik.Fragment) (platform : Plattform) (run : Maschine.I.Lauf (p.einheit platform))
    (cut : Maschine.I.Schnitt (p.einheit platform) run) (c : Maschine.Kontext) (slot : Nat)
    (ev : AntwortEreignis) (raw : Dynamisch) (number : Semantik.Ganzzahl),
    Maschine.I.Laeufe (p.einheit platform) run ∧
    let s := run.zeit.zustand cut.val
    Semantik.kopf p.code s c = some (.aussen (.verbrauche slot 0)) ∧
    s.naechsteAntwort c = some ev ∧
    AntwortEreignis.gueltigBeiCommit (s.lokal c).platform ev ∧
    ev.reply.uebersetzt ev.question = some raw ∧ Semantik.alsGanzzahl raw = some number ∧
    (validateReply number.zahl.wert number.zahl.wert ev.question ev.reply).isSome = true ∧
    validateReply (number.zahl.wert + 1) (number.zahl.wert + 1) ev.question ev.reply = none

end Gabbro.Core.Ast.InternalState
