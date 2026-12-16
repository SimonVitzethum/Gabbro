module

public import Core.Trusted.Proofs.K3.M1.Conc.Session4.GenProbInvB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session4

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.Session2
open Gabbro.Core.Goal.M1.Session

/-- Ticking an owed instruction keeps the strengthened invariant. -/
theorem sessGenBInvD_tick {outFirst : Bool} {hw : Hw} {t : TCtl} {p : Pending}
    (ht : SessGenBInvD outFirst hw t) (h0 : t.owed = some p) (htk : p.ticked = false) :
    SessGenBInvD outFirst hw { t with owed := some { p with ticked := true } } := by
  obtain ⟨hB, hr2, hmsg, hpin⟩ := ht
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, howed⟩ := hB
  have hpinp := hpin p h0
  rcases howed with ⟨hn, -⟩ | ⟨p0, h0b, hins, -, hpc⟩ | ⟨p0, h0b, -, htkb, -⟩ |
    ⟨p0, h0b, hins, -, hpc⟩ | ⟨p0, h0b, -, htkb, -⟩ | ⟨p0, h0b, hins, -, hpc⟩ |
    ⟨p0, h0b, -, htkb, -⟩ | ⟨p0, h0b, hins, -, hpc⟩ | ⟨p0, h0b, -, htkb, -⟩ |
    ⟨p0, h0b, hins, -, hpc⟩ | ⟨p0, h0b, -, htkb, -⟩
  · rw [h0] at hn
    cases hn
  · have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    have hins' : p.ins = p0.ins := by rw [hpp]
    refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩, hr2, hmsg, ?_⟩
    · exact Or.inr (Or.inr (Or.inl ⟨{ p with ticked := true }, rfl, hins'.trans hins, rfl, hpc⟩))
    · intro p' hp'
      have hpe : p' = { p with ticked := true } := (Option.some.inj hp').symm
      subst hpe
      exact hpinp
  · have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    rw [hpp, htk] at htkb
    cases htkb
  · have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    have hins' : p.ins = p0.ins := by rw [hpp]
    refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩, hr2, hmsg, ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨{ p with ticked := true }, rfl,
        hins'.trans hins, rfl, hpc⟩))))
    · intro p' hp'
      have hpe : p' = { p with ticked := true } := (Option.some.inj hp').symm
      subst hpe
      exact hpinp
  · have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    rw [hpp, htk] at htkb
    cases htkb
  · have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    have hins' : p.ins = p0.ins := by rw [hpp]
    refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩, hr2, hmsg, ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨{ p with ticked := true }, rfl, hins'.trans hins, rfl, hpc⟩))))))
    · intro p' hp'
      have hpe : p' = { p with ticked := true } := (Option.some.inj hp').symm
      subst hpe
      exact hpinp
  · have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    rw [hpp, htk] at htkb
    cases htkb
  · have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    have hins' : p.ins = p0.ins := by rw [hpp]
    refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩, hr2, hmsg, ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨{ p with ticked := true }, rfl, hins'.trans hins, rfl, hpc⟩))))))))
    · intro p' hp'
      have hpe : p' = { p with ticked := true } := (Option.some.inj hp').symm
      subst hpe
      exact hpinp
  · have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    rw [hpp, htk] at htkb
    cases htkb
  · have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    have hins' : p.ins = p0.ins := by rw [hpp]
    refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩, hr2, hmsg, ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨{ p with ticked := true }, rfl, hins'.trans hins, rfl, hpc⟩)))))))))
    · intro p' hp'
      have hpe : p' = { p with ticked := true } := (Option.some.inj hp').symm
      subst hpe
      exact hpinp
  · have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    rw [hpp, htk] at htkb
    cases htkb

/-- Touching a ticked instruction keeps the strengthened invariant. -/
theorem sessGenBInvD_touch {outFirst : Bool} {hw : Hw} {t : TCtl} {p : Pending}
    (ht : SessGenBInvD outFirst hw t) (h0 : t.owed = some p) (htk : p.ticked = true) :
    SessGenBInvD outFirst hw { t with owed := none } := by
  obtain ⟨hB, hr2, hmsg, -⟩ := ht
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, howed⟩ := hB
  rcases howed with ⟨hn, -⟩ | ⟨p0, h0b, -, htkb, -⟩ | ⟨p0, h0b, -, -, hpc⟩ |
    ⟨p0, h0b, -, htkb, -⟩ | ⟨p0, h0b, -, -, hpc⟩ | ⟨p0, h0b, -, htkb, -⟩ |
    ⟨p0, h0b, -, -, hpc⟩ | ⟨p0, h0b, -, htkb, -⟩ | ⟨p0, h0b, -, -, hpc⟩ |
    ⟨p0, h0b, -, htkb, -⟩ | ⟨p0, h0b, -, -, hpc⟩
  · rw [h0] at hn
    cases hn
  · have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    rw [hpp, htk] at htkb
    cases htkb
  · refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, Or.inl ⟨rfl, Or.inr (Or.inl hpc)⟩⟩, hr2, hmsg,
      fun p' hp' => by cases hp'⟩
  · have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    rw [hpp, htk] at htkb
    cases htkb
  · refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl hpc))⟩⟩, hr2,
      hmsg, fun p' hp' => by cases hp'⟩
  · have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    rw [hpp, htk] at htkb
    cases htkb
  · refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl
      hpc)))⟩⟩, hr2, hmsg, fun p' hp' => by cases hp'⟩
  · have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    rw [hpp, htk] at htkb
    cases htkb
  · refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr
      hpc)))⟩⟩, hr2, hmsg, fun p' hp' => by cases hp'⟩
  · have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    rw [hpp, htk] at htkb
    cases htkb
  · refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, Or.inl ⟨rfl, Or.inr (Or.inl hpc)⟩⟩, hr2, hmsg,
      fun p' hp' => by cases hp'⟩

end Gabbro.Core.Goal.M1.Session4
