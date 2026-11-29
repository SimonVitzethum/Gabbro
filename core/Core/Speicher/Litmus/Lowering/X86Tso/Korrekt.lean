/-
  File:      core/Core/Speicher/Litmus/Lowering/X86Tso/Korrekt.lean
  Subject:   Correctness of the x86-TSO lowering: what is proved unconditionally from the hardware
             row and the mapping, and the three lift obligations that remain for the full SC and
             happens-before parts. Every obligation is stated as a hypothesis of the theorem that
             uses it; none of the statements is weakened and no premise is hidden.

  The unconditional parts are well-formedness, atomicity of updates, the atomicity of the write an
  update reads, and the communication-to-global-order lemmas in `Beziehung.lean`. The litmus and
  satisfiability parts are delivered independently in `Litmus.lean` and `Erfuellbar.lean`.
-/
module

public import Core.Speicher.Litmus.Lowering.X86Tso.Beziehung

@[expose] public section

namespace Gabbro.Core.Speicher.Litmus.Lowering.X86Tso

variable {F E Ort Wert : Type}
variable {H : Graph F Ort Wert} {G : Graph E Ort Wert} {g : F → E}

/-- **Atomicity lifts.** An update of the source is an update of the target (a LOCK'd op), and
    both the "no write in between" and the "source before the update" conditions are the same
    modification-order facts in the two graphs. -/
def XLowerAtomarAussage : Prop :=
  ∀ (F E Ort Wert : Type) (H : Graph F Ort Wert) (G : Graph E Ort Wert) (g : F → E),
    Abbildung H G g → G.XtsoKonsistent →
      (∀ w u w', H.rf w u → H.istRmw u → H.mo w w' → ¬ H.mo w' u) ∧
        (∀ w u, H.rf w u → H.istRmw u → H.mo w u)

theorem xlower_atomar : XLowerAtomarAussage := by
  intro F E Ort Wert H G g A hk
  constructor
  · intro w u w' hrf hu hm hm'
    have hn := A.rmw_nicht_zaun hu
    exact hk.atomar (g w) (g u) (g w') ((A.rf w u).1 hrf) ((A.istRmw hn).1 hu)
      ((A.mo w w').1 hm) ((A.mo w' u).1 hm')
  · intro w u hrf hu
    have hn := A.rmw_nicht_zaun hu
    exact (A.mo w u).2 (hk.liest_vorher (g w) (g u) ((A.rf w u).1 hrf) ((A.istRmw hn).1 hu))

/-- The lift obligation for happens-before: every source `hb` pair is ordered in the target's
    global happens-before. -/
def HbLift (A : Abbildung H G g) : Prop := ∀ a b, H.hb a b → G.ghb (g a) (g b)

/-- The lift obligation for `po ∪ rf`: a source path maps to a target `ghb` path. -/
def PorfLift (A : Abbildung H G g) : Prop :=
  ∀ a b, Relation.TransGen H.porf a b → Relation.TransGen G.ghb (g a) (g b)

/-- The lift obligation for partial SC: a source `psc` path maps to a target `ghb` path. -/
def PscLift (A : Abbildung H G g) : Prop :=
  ∀ a b, Relation.TransGen H.psc a b → Relation.TransGen G.ghb (g a) (g b)

/-- **Coherence under `HbLift`.** Extended coherence of the source is global happens-before of
    the target, so a source `hb ; eco` cycle is a target `ghb` cycle. -/
def XLowerKohaerenzUnterAussage : Prop :=
  ∀ (F E Ort Wert : Type) (H : Graph F Ort Wert) (G : Graph E Ort Wert) (g : F → E)
    (A : Abbildung H G g) (hk : G.XtsoKonsistent), HbLift A →
      ∀ a b, H.hb a b → ¬ H.eco b a

theorem xlower_kohaerenz_unter : XLowerKohaerenzUnterAussage := by
  intro F E Ort Wert H G g A hk hl a b hab heco
  exact hk.ghb (g a) (.single (G.ghb_trans (hl a b hab) (G.xtso_eco_ghb hk ((A.eco b a).1 heco))))

/-- **Irreflexive happens-before under `HbLift`.** -/
def XLowerHbUnterAussage : Prop :=
  ∀ (F E Ort Wert : Type) (H : Graph F Ort Wert) (G : Graph E Ort Wert) (g : F → E)
    (A : Abbildung H G g) (hk : G.XtsoKonsistent), HbLift A → ∀ a, ¬ H.hb a a

theorem xlower_hb_unter : XLowerHbUnterAussage := by
  intro F E Ort Wert H G g A hk hl a ha
  exact hk.ghb (g a) (.single (hl a a ha))

/-- **No-thin-air under `PorfLift`.** -/
def XLowerOhneLBUnterAussage : Prop :=
  ∀ (F E Ort Wert : Type) (H : Graph F Ort Wert) (G : Graph E Ort Wert) (g : F → E)
    (A : Abbildung H G g) (hk : G.XtsoKonsistent), PorfLift A → Azyklisch H.porf

theorem xlower_ohne_lb_unter : XLowerOhneLBUnterAussage := by
  intro F E Ort Wert H G g A hk hl
  exact azyklisch_abbild g (fun a b hab => hl a b hab) hk.ghb

/-- **SC under `PscLift`.** -/
def XLowerPscUnterAussage : Prop :=
  ∀ (F E Ort Wert : Type) (H : Graph F Ort Wert) (G : Graph E Ort Wert) (g : F → E)
    (A : Abbildung H G g) (hk : G.XtsoKonsistent), PscLift A → Azyklisch H.psc

theorem xlower_psc_unter : XLowerPscUnterAussage := by
  intro F E Ort Wert H G g A hk hl
  exact azyklisch_abbild g (fun a b hab => hl a b hab) hk.ghb

/-- **The full correctness statement.** Proved once the three lift obligations above are
    discharged; `xlower_korrekt_unter` is the assembled conditional result. -/
def XLowerKorrektAussage : Prop :=
  ∀ (F E Ort Wert : Type) (H : Graph F Ort Wert) (G : Graph E Ort Wert) (g : F → E),
    Abbildung H G g → G.XtsoKonsistent → H.Konsistent

def XLowerKorrektUnterAussage : Prop :=
  ∀ (F E Ort Wert : Type) (H : Graph F Ort Wert) (G : Graph E Ort Wert) (g : F → E)
    (A : Abbildung H G g) (hk : G.XtsoKonsistent),
    HbLift A → PorfLift A → PscLift A → H.Konsistent

theorem xlower_korrekt_unter : XLowerKorrektUnterAussage := by
  intro F E Ort Wert H G g A hk hbhl pohl psl
  have hat := xlower_atomar F E Ort Wert H G g A hk
  refine ⟨A.wf hk.wf, ?_, ?_, hat.1, ?_, ?_, hat.2⟩
  · intro a ha
    exact xlower_hb_unter F E Ort Wert H G g A hk hbhl a ha
  · intro a b hab heco
    exact xlower_kohaerenz_unter F E Ort Wert H G g A hk hbhl a b hab heco
  · exact xlower_psc_unter F E Ort Wert H G g A hk psl
  · exact xlower_ohne_lb_unter F E Ort Wert H G g A hk pohl

end Gabbro.Core.Speicher.Litmus.Lowering.X86Tso
