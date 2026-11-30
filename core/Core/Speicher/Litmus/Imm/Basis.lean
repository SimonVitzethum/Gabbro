/-
  File:      core/Core/Speicher/Litmus/Imm/Basis.lean
  Subject:   THE INTERMEDIATE MEMORY MODEL (IMM), part 1: the extra event-structure facts and the
             external/internal coherence relations. IMM is the intermediate model of Podkopaev,
             Lahav and Vafeiadis, "Bridging the Gap between Programming Languages and Hardware Weak
             Memory Models", POPL 2019 (arXiv:1807.07892v3), sections 2.2 and 3.

  The existing `Graph` of Core.Speicher keeps its one vocabulary (lab, po, rf, mo, rb, eco, hb).
  The paper's extra data (thread identity, dependencies, exclusive reads, SC fences, strong RMWs)
  are carried by a separate structure `immZusatz`, so no existing graph type is changed. Every
  field ranges over all values, so whatever the paper leaves free is free here too.

  Deviation, documented as required by the brief: the paper splits a read-modify-write into an
  exclusive read event and a write event joined by an `rmw` pair. Core.Speicher has ONE event that
  reads and writes. Consequently `casdep` and the `[R_ex];po` dependency clause are carried as
  explicit fields/instances on that single event rather than on a separate read part; the paper's
  `rmw` pair is represented by `Graph.istRmw` plus reads-from into that event.
 -/
module

public import Core.Speicher.Konsistent

@[expose] public section

namespace Gabbro.Core.Speicher

/-- **The event-structure facts IMM reads from a candidate execution**, beside the `Graph`.
    `gleich` is the paper's thread relation (it induces `e` external and `i` internal); `addr`,
    `data`, `ctrl` and `casdep` are the paper's syntactic dependencies; `exklusiv` marks an exclusive
    read; `freigabe` and `akquire` mark release writes and acquire reads; `scFence` marks `F sc`;
    `stark` marks a strong RMW write. -/
structure immZusatz (E : Type) where
  gleich : E → E → Prop
  addr : E → E → Prop
  data : E → E → Prop
  ctrl : E → E → Prop
  casdep : E → E → Prop
  exklusiv : E → Prop
  freigabe : E → Prop
  akquire : E → Prop
  scFence : E → Prop
  stark : E → Prop

namespace immZusatz

/-- The trivial facts: one context, no dependencies, no fences, no strong writes. -/
def einfach (E : Type) : immZusatz E where
  gleich := fun _ _ => True
  addr := fun _ _ => False
  data := fun _ _ => False
  ctrl := fun _ _ => False
  casdep := fun _ _ => False
  exklusiv := fun _ => False
  freigabe := fun _ => False
  akquire := fun _ => False
  scFence := fun _ => False
  stark := fun _ => False

end immZusatz

namespace Graph

variable {E Ort Wert : Type} (G : Graph E Ort Wert) (I : immZusatz E)

/-- **Reads-from external**, `rfe = rf \ po` of the paper, using the IMM thread relation. -/
def immRfe (a b : E) : Prop := G.rf a b ∧ ¬ I.gleich a b

/-- **Reads-from internal**, `rfi = rf ∩ po` of the paper. -/
def immRfi (a b : E) : Prop := G.rf a b ∧ I.gleich a b

/-- **Coherence-order external** (`coe`) and internal (`coi`). -/
def immCoe (a b : E) : Prop := G.mo a b ∧ ¬ I.gleich a b

def immCoi (a b : E) : Prop := G.mo a b ∧ I.gleich a b

/-- **From-read external** (`fre`) and internal (`fri`): `fr = rf⁻¹ ; co`. -/
def immFre (a b : E) : Prop := G.rb a b ∧ ¬ I.gleich a b

def immFri (a b : E) : Prop := G.rb a b ∧ I.gleich a b

/-- **Program order restricted to one location** (`po|loc`). -/
def immPoLoc (a b : E) : Prop := G.po a b ∧ G.ort a = G.ort b

variable {G I}

/-- Every reads-from edge is external or internal. -/
theorem imm_rfe_oder_rfi {a b : E} (h : G.rf a b) : G.immRfe I a b ∨ G.immRfi I a b := by
  by_cases hg : I.gleich a b
  · exact Or.inr ⟨h, hg⟩
  · exact Or.inl ⟨h, hg⟩

/-- Every modification-order edge is external or internal. -/
theorem imm_coe_oder_coi {a b : E} (h : G.mo a b) : G.immCoe I a b ∨ G.immCoi I a b := by
  by_cases hg : I.gleich a b
  · exact Or.inr ⟨h, hg⟩
  · exact Or.inl ⟨h, hg⟩

/-- Every from-read edge is external or internal. -/
theorem imm_fre_oder_fri {a b : E} (h : G.rb a b) : G.immFre I a b ∨ G.immFri I a b := by
  by_cases hg : I.gleich a b
  · exact Or.inr ⟨h, hg⟩
  · exact Or.inl ⟨h, hg⟩

/-- An external reads-from step is an `eco` step. -/
theorem imm_eco_von_rfe {a b : E} (h : G.immRfe I a b) : G.eco a b := G.eco_von_rf h.1

/-- An external modification-order step is an `eco` step. -/
theorem imm_eco_von_coe {a b : E} (h : G.immCoe I a b) : G.eco a b := G.eco_von_mo h.1

/-- An external from-read step is an `eco` step. -/
theorem imm_eco_von_fre {a b : E} (h : G.immFre I a b) : G.eco a b := G.eco_von_rb h.1

end Graph

end Gabbro.Core.Speicher
