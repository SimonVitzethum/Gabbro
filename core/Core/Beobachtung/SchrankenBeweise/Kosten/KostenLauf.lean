module

public import Core.Beobachtung.SchrankenBeweise.Kosten.KostenRahmen
public import Core.Ast.Semantik.Elaborierung

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Maschine Katalog

def KostenGrenzen.ZustandGut (g : KostenGrenzen) (s : Zustand) : Prop :=
  ∀ c, g.RahmenGut (s.lokal c)

variable {Gut : Rahmen → Prop} {s u : Zustand} {b : Befehl} {c : Kontext} {stapel : Option Nat}

private theorem update_rahmen {frames : Kontext → Rahmen} {r : Rahmen}
    (ok : ∀ d, Gut (frames d)) (new : Gut r) :
    ∀ d, Gut (Function.update frames c r d) := by
  intro d
  by_cases h : d = c
  · subst d
    simpa only [Function.update_self] using new
  · simpa only [Function.update_of_ne h] using ok d

private theorem transfer_gut (ok : Gut (s.lokal c))
    (halt : ∀ r, Gut r → ∀ reason, Gut (r.halt reason))
    (transfer : ∀ v, Gut (b.uebertrag (s.lokal c) s.regionLive v)) (v : Int) :
    Gut ((b.form.mitStapelgrenze stapel).uebertrag (s.lokal c) s.regionLive v) := by
  cases stapel with
  | none => exact transfer v
  | some n =>
    change Gut ((s.lokal c).begrenzeStapel _ n)
    unfold Rahmen.begrenzeStapel
    split
    · exact transfer v
    · exact halt _ ok _

private theorem nach_gut (ok : ∀ d, Gut (s.lokal d))
    (transfer : ∀ v, Gut ((b.form.mitStapelgrenze stapel).uebertrag (s.lokal c) s.regionLive v))
    (v : Int) : ∀ d, Gut (((b.form.mitStapelgrenze stapel).nach c s v).lokal d) :=
  update_rahmen ok (transfer v)

private theorem verbrauche_gut (ok : ∀ d, Gut (s.lokal d))
    (transfer : ∀ v, Gut ((b.form.mitStapelgrenze stapel).uebertrag (s.lokal c) s.regionLive v))
    (reply : ∀ dst q a, Gut (verbraucheSchreibe dst q (s.lokal c) a))
    (halt : ∀ r, Gut r → ∀ reason, Gut (r.halt reason))
    (springe : ∀ (r : Rahmen) pc, Gut r → Gut { r with pc := pc }) :
    ∀ d, Gut (((b.form.mitStapelgrenze stapel).verbraucheNach c s).lokal d) := by
  unfold Schrittform.verbraucheNach
  split
  · exact nach_gut ok transfer 0
  · split
    · split
      · exact update_rahmen ok (reply _ _ _)
      · exact update_rahmen ok (springe _ _ (ok c))
    · exact update_rahmen ok (halt _ (ok c) _)

private theorem faeden_gut (ok : ∀ d, Gut (s.lokal d))
    (transfer : ∀ v, Gut ((b.form.mitStapelgrenze stapel).uebertrag (s.lokal c) s.regionLive v))
    (halt : ∀ r, Gut r → ∀ reason, Gut (r.halt reason))
    (kind : ∀ (r : Rahmen) pc, Gut (r.kindRahmen pc))
    (start : Gut (Rahmen.start [])) :
    ∀ d, Gut (((b.form.mitStapelgrenze stapel).faedenNach c s).lokal d) := by
  have child : Gut { (b.form.operand (s.lokal c)).faden.anfang with fortsetzungen := [] } := by
    cases b <;> try exact start
    case zugriff z =>
      cases z <;> simp only [Befehl.form, Befehl.operand, Zugriffsform.operand]
      all_goals repeat' first | exact start | split | unfold Rahmen.zugriffOperand
    case aussen z => cases z <;> exact start
    case faden z => cases z <;> first | exact start | exact kind _ _
  unfold Schrittform.faedenNach
  dsimp only
  split
  all_goals try exact nach_gut ok transfer 0
  · apply update_rahmen (update_rahmen ok (transfer _)) child
  · split
    · exact update_rahmen ok (transfer _)
    · exact update_rahmen ok (halt _ (ok c) _)
    all_goals exact ok

private theorem ideal_gut (ok : ∀ d, Gut (s.lokal d))
    (transfer : ∀ v, Gut (b.uebertrag (s.lokal c) s.regionLive v))
    (reply : ∀ dst q a, Gut (verbraucheSchreibe dst q (s.lokal c) a))
    (halt : ∀ r, Gut r → ∀ reason, Gut (r.halt reason))
    (springe : ∀ (r : Rahmen) pc, Gut r → Gut { r with pc := pc })
    (kind : ∀ (r : Rahmen) pc, Gut (r.kindRahmen pc))
    (start : Gut (Rahmen.start []))
    (step : (b.form.mitStapelgrenze stapel).ideal c s w plans u) : ∀ d, Gut (u.lokal d) := by
  have next := transfer_gut (stapel := stapel) (ok c) halt transfer
  unfold Schrittform.ideal at step
  split at step
  all_goals first
  | (obtain ⟨_, rfl⟩ := step; exact nach_gut ok next 0)
  | (obtain ⟨_, rfl⟩ := step; exact verbrauche_gut ok next reply halt springe)
  | (rcases step with ⟨_, _, rfl⟩ | ⟨_, v, _, _, rfl⟩
     · exact update_rahmen ok (halt _ (ok c) _)
     · exact nach_gut ok next v)
  | (rcases step with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
     · exact update_rahmen ok (halt _ (ok c) _)
     · exact faeden_gut ok next halt kind start)

/-- The machine protocol commits its own fields and retains the instruction's frames. -/
theorem protokoll_lokal {e : Einrichtung Nat Zelle Int Nat Rahmen PUnit PUnit}
    {v : Zustand} (action : FuehrtAus e t c s u a labels events v) : v.lokal = u.lokal := by
  cases action <;> rfl

theorem kopf_position {code : List Befehl} (head : kopf code s c = some b) :
    code[(s.lokal c).pc]? = some b := by
  unfold kopf at head
  cases hstatus : s.status c <;> rw [hstatus] at head
  case ruht => cases head
  case beendet => cases head
  case laeuft =>
    cases hreturn : (s.lokal c).rueckgabe <;> rw [hreturn] at head
    case some => cases head
    case none =>
      cases hstop : (s.lokal c).stopp <;> rw [hstop] at head
      case some => cases head
      case none => exact head


/-- A frame invariant transports through every admitted step, saved frame,
    loader start and crash reset. The invariant specifies its own preservation
    under a frame transfer, a refused step or a consumed answer. -/
theorem rahmenInvariant_lauf (p : Fragment) (P : Plattform) (bounds : Beobachtung.Schrankendaten Nat Rahmen)
    {ρ : Lauf (p.einheit P bounds)} {h : Katalog.Umgebung}
    (run : Laeufe (p.einheit P bounds) h ρ)
    (start : ∀ (scope : Scope) (pc : Nat) (platform : Plattform) (regions : List Strecke)
      (kanaele : Endpunkt → Nat → Option Handle),
      Gut { Rahmen.start scope with pc := pc, platform := platform, arrivalRegions := regions, kanaele := kanaele })
    (transfer : ∀ t (s : Zustand) c b, ρ.zeit.zustand t = some s → (∀ d, Gut (s.lokal d)) →
      kopf p.code s c = some b → (∃ spurv, ρ.zeit.spur t = some (.kontext c (), spurv)) →
      ∀ v, Gut (b.uebertrag (s.lokal c) s.regionLive v))
    (reply : ∀ r, Gut r → ∀ dst q a, Gut (verbraucheSchreibe dst q r a))
    (halt : ∀ r, Gut r → ∀ reason, Gut (r.halt reason))
    (springe : ∀ (r : Rahmen) pc, Gut r → Gut { r with pc := pc })
    (kind : ∀ (r : Rahmen) pc, Gut (r.kindRahmen pc))
    (t : Nat) (cut : ρ.zeit.zustand t = some s) : ∀ c, Gut (s.lokal c) := by
  induction t generalizing s with
  | zero =>
    rw [(p.laden_start P bounds (run.anfang.symm.trans cut)).1]
    intro c
    by_cases hc : c = eintritt
    · subst c
      simpa only [I.startzustand, Fragment.einheit, Zustand.start, startdaten, if_pos rfl, if_true] using
        start p.eingang 0 P ρ.start.regions (p.oeffentlicheKanaele ρ.start)
    · simpa only [I.startzustand, Fragment.einheit, Zustand.start, startdaten, if_neg hc] using
        start p.eingang (Option.getD (p.eintritte c) 0) P [] (fun _ _ => none)
  | succ t ih =>
    have tick := ρ.zeit.takt t
    rw [cut] at tick
    cases before : ρ.zeit.zustand t with
    | none =>
      rw [before] at tick
      cases tick with
      | wartet _ same _ => cases same
      | schritt _ step => cases step
    | some prev =>
      rw [before] at tick
      have ok := ih before
      cases tick with
      | wartet _ same _ => cases same; exact ok
      | schritt label step =>
        cases step with
        | schritt step =>
          cases step with
          | kontext _ _ rule effect =>
            obtain ⟨b, head, instruction⟩ := rule
            have good := ideal_gut (stapel := bounds.stapel) (w := PUnit.unit) ok
              (transfer t _ _ _ before ok head ⟨_, label⟩) (reply _ (ok _)) halt springe kind
              (start [] 0 .x86_64 [] (fun _ _ => none)) instruction
            obtain ⟨_, _, _, v, protocol, _, after⟩ := effect
            rw [after]
            intro d
            change Gut (v.lokal d)
            rw [protokoll_lokal protocol]
            exact good d
          | antwort _ answer =>
            obtain ⟨_, _, _, after⟩ := answer
            rw [after]
            exact ok
          | interrupt _ interrupt =>
            obtain ⟨_, _, _, _, _, _, _, _, _, _, after⟩ := interrupt
            rw [after]
            exact ok
          | absturz crash =>
            obtain ⟨_, _, _, _, rfl⟩ := crash
            exact fun _ => start p.eingang _ _ _ _
          | iommu dma => rw [dma.lokal]; exact ok

/-- At every observed cut, all active and saved frames obey the cost limits if the
    three installing instructions have valid operands and site metadata. -/
theorem KostenGrenzen.lauf {g : KostenGrenzen} (p : Fragment) (P : Plattform)
    (bounds : Beobachtung.Schrankendaten Nat Rahmen)
    {ρ : Lauf (p.einheit P bounds)} {h : Katalog.Umgebung}
    (run : Laeufe (p.einheit P bounds) h ρ)
    (installs : ∀ t s c b, ρ.zeit.zustand t = some s → g.ZustandGut s →
      kopf p.code s c = some b → (∃ spurv, ρ.zeit.spur t = some (.kontext c (), spurv)) →
      g.Einrichtung b (s.lokal c))
    (t : Nat) (cut : ρ.zeit.zustand t = some s) : g.ZustandGut s := by
  refine rahmenInvariant_lauf p P bounds run (fun scope _ _ _ _ => g.start scope) ?_ ?_
    (fun _ ok _ => ok) (fun _ _ ok => ok) (fun _ _ => g.start []) t cut
  · intro t frameState c b before ok head tick v
    exact KostenGrenzen.uebertrag (ok c) (installs t frameState c b before ok head tick)
      (Zustand.regionLive frameState) v
  · intro r ok dst q a
    unfold verbraucheSchreibe
    split <;> exact ok

/-- The instruction was observed executing at the stated frame of this run. -/
def kostenSchreibschritt (p : Fragment) {platform : Plattform}
    {bounds : Beobachtung.Schrankendaten Nat Rahmen} (ρ : Lauf (p.einheit platform bounds))
    (instruction : Befehl) (frame : Rahmen) : Prop :=
  ∃ t s c spurv, ρ.zeit.zustand t = some s ∧
    ρ.zeit.spur t = some (.kontext c (), spurv) ∧ kopf p.code s c = some instruction ∧
    s.lokal c = frame

/-- A loop counter belongs to the address and initial value of its installer,
    a range endpoint is the exact operand of its installer, and an installed
    measure is the nonnegative operand of its named activation's check. -/
def kostenSchreiborte (p : Fragment) {platform : Plattform}
    {bounds : Beobachtung.Schrankendaten Nat Rahmen} (ρ : Lauf (p.einheit platform bounds)) :
    KostenGrenzen where
  zaehler test n :=
    (∃ r src distance a, kostenSchreibschritt p ρ (.setzePasszahl src distance) r ∧
      r.zahl src = some a ∧ test = r.pc + distance ∧ n ≤ a.zahl.wert.toNat) ∨
    (∃ r lo hi ty skip shadow missing a b,
      kostenSchreibschritt p ρ (.forAnfang lo hi ty skip shadow missing) r ∧
      r.zahl lo = some a ∧ r.zahl hi = some b ∧ a.zahl.wert < b.zahl.wert ∧
      test = r.pc + 1 ∧ n ≤ (b.zahl.wert - a.zahl.wert).toNat)
  zaehlerKleiner := by
    intro _ _ _ smaller origin
    rcases origin with ⟨r, src, dist, a, step, operand, address, value⟩ |
        ⟨r, lo, hi, ty, skip, shadow, missing, a, b, step, lower, upper, ordered, address, value⟩
    · exact .inl ⟨r, src, dist, a, step, operand, address, smaller.trans value⟩
    · exact .inr ⟨r, lo, hi, ty, skip, shadow, missing, a, b, step, lower, upper, ordered,
        address, smaller.trans value⟩
  obergrenze test b :=
    ∃ r lo hi ty skip shadow missing,
      kostenSchreibschritt p ρ (.forAnfang lo hi ty skip shadow missing) r ∧
      r.zahl hi = some b ∧ test = r.pc + 1
  mass name n := ∃ r id slot a, name = some id ∧
    kostenSchreibschritt p ρ (.pruefeMass slot) r ∧ r.funktion = some id ∧ r.zahl slot = some a ∧
    0 ≤ a.zahl.wert ∧ n = a.zahl.wert.toNat

/-- Runtime provenance holds in all admitted runs, including for frames saved
    across other calls. Decrementing a counter preserves its initial bound. -/
theorem kostenSchreiborte_lauf (p : Fragment) (P : Plattform)
    (bounds : Beobachtung.Schrankendaten Nat Rahmen)
    {ρ : Lauf (p.einheit P bounds)} {h : Katalog.Umgebung}
    (run : Laeufe (p.einheit P bounds) h ρ) (t : Nat)
    (cut : ρ.zeit.zustand t = some s) : (kostenSchreiborte p ρ).ZustandGut s := by
  apply KostenGrenzen.lauf p P bounds run _ t cut
  intro t before c b atCut _ head tick
  obtain ⟨spurv, event⟩ := tick
  have step : kostenSchreibschritt p ρ b (before.lokal c) := ⟨t, before, c, spurv, atCut, event, head, rfl⟩
  cases b <;> simp only [KostenGrenzen.Einrichtung]
  all_goals try trivial
  case setzePasszahl src distance =>
    intro a read
    exact Or.inl ⟨_, src, distance, a, step, read, rfl, Nat.le_refl _⟩
  case forAnfang lower upper ty skip shadow missing =>
    intro a endpoint low high ordered
    exact ⟨Or.inr ⟨_, lower, upper, ty, skip, shadow, missing, a, endpoint, step,
      low, high, ordered, rfl, Nat.le_refl _⟩,
      ⟨_, lower, upper, ty, skip, shadow, missing, step, high, rfl⟩⟩
  case pruefeMass slot =>
    intro id a named read nonnegative
    exact ⟨_, id, slot, a, rfl, step, named, read, nonnegative, rfl⟩

end Gabbro.Core.Ast.Semantik
