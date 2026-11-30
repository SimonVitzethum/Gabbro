/-
  File:      core/Core/Speicher/Litmus/Imm/AArch64.lean
  Subject:   THE AARCH64 HARDWARE SIDE of the IMM chain. The IMM event facts of an AArch64 row
             are read off the row's extra relations; the `ar` components that the row orders
             directly are proved, and the acyclicity reduction to `a64ob` is in place. The
             remaining components are named precisely at the end of the file.
 -/
module

public import Core.Speicher.Litmus.Imm.RC11
public import Core.Speicher.Litmus.Hardware.AArch64.Relationen

@[expose] public section

namespace Gabbro.Core.Speicher

namespace Graph

variable {E Ort Wert : Type} (G : Graph E Ort Wert) (Z : a64Zusatz E)

/-- The IMM event facts of an AArch64 candidate execution. Context and dependencies are the row's
    relations, control is restricted to a write target (the row's `dob` shape), acquire/release
    are the row's LDAR/STLR classes, the SC fence is a DMB ISH, and a strong write is an RMW. -/
def a64ImmZusatz : immZusatz E where
  gleich := Z.gleich
  addr := Z.addr
  data := Z.data
  ctrl := fun a b => Z.ctrl a b ∧ G.schreibt b
  casdep := fun _ _ => False
  exklusiv := fun a => G.istRmw a ∧ G.liest a
  freigabe := fun a => G.a64istFreigabe a
  akquire := fun a => G.a64istAkquire a
  scFence := fun a => Z.dmbVoll a ∧ G.istZaun a
  stark := fun a => G.istRmw a ∧ G.schreibt a

namespace a64Imm

/-- External reads-from of IMM is the row's observed-by. -/
theorem rfe_in_ob {a b : E} (h : G.immRfe (G.a64ImmZusatz Z) a b) : G.a64ob Z a b := by
  exact a64ob_von_schritt (a64obs_von_rfe ⟨h.1, h.2⟩)

/-- External modification order of IMM is the row's observed-by. -/
theorem coe_in_ob {a b : E} (h : G.immCoe (G.a64ImmZusatz Z) a b) : G.a64ob Z a b := by
  exact a64ob_von_schritt (a64obs_von_coe ⟨h.1, h.2⟩)

/-- External from-read of IMM is the row's observed-by. -/
theorem fre_in_ob {a b : E} (h : G.immFre (G.a64ImmZusatz Z) a b) : G.a64ob Z a b := by
  exact a64ob_von_schritt (a64obs_von_fre ⟨h.1, h.2⟩)

/-- Program order into a release write is barrier-ordered-by. -/
theorem bob_freigabe_in_ob {a b : E} (hpo : G.po a b) (hf : G.a64istFreigabe b) :
    G.a64ob Z a b := by
  exact a64ob_von_schritt (a64bob_von_freigabe ⟨hpo, hf⟩)

/-- Program order out of an acquire read is barrier-ordered-by. -/
theorem bob_akquire_in_ob {a b : E} (ha : G.a64istAkquire a) (hpo : G.po a b) :
    G.a64ob Z a b := by
  exact a64ob_von_schritt (a64bob_von_akquire ⟨ha, hpo⟩)

/-- A detour is the composition of an external coherence edge and an external reads-from edge,
    both of which the row orders; the `po` part of the detour is not needed for this inclusion. -/
theorem detour_ziel_in_ob {a b : E} (h : G.immDetour (G.a64ImmZusatz Z) a b) :
    ∃ w, G.a64ob Z a w ∧ G.a64ob Z w b := by
  obtain ⟨_, ⟨w, hcoe, hrfe⟩⟩ := h
  exact ⟨w, coe_in_ob G Z hcoe, rfe_in_ob G Z hrfe⟩

/-- **Acyclicity reduction.** If every IMM `ar` step is ordered by the row, the row's external
    axiom gives acyclicity of `ar`. -/
theorem ar_azyklisch_von_ob (hk : G.a64AArch64Konsistent Z)
    (hall : ∀ a b, G.immAr (G.a64ImmZusatz Z) a b → G.a64ob Z a b) :
    Azyklisch (G.immAr (G.a64ImmZusatz Z)) := by
  intro a hcyc
  exact hk.extern a (transGen_von_trans (r := fun x y : E => G.a64ob Z x y)
    (fun x y z hxy hyz => a64ob_trans hxy hyz) (transGen_mono hall hcyc))

/-- `rf`-completeness is the completeness predicate already carried by the run. -/
theorem rf_vollstaendig_von_vollstaendig (hv : G.Vollstaendig) :
    ∀ r, G.liest r → ∃ w, G.rf w r := hv

end a64Imm

end Graph

end Gabbro.Core.Speicher

/-
  OPEN STEP (`armv8_to_imm`). From `a64AArch64Konsistent Z` and `G.Vollstaendig` one still has to
  discharge three clauses of `ImmKonsistent` and four inclusions of `ar` into `a64ob`:

  (1) `hb_irrefl` and `kohaerent`. `G.hb` and `G.eco` are RC11's relations, so these clauses are
      exactly the mixed `a64ob`/`a64intern` contraction that `Lowering/AArch64/Ob.lean` leaves
      open: a cross-location `po` segment in an `hb` path is not an internal-visibility step and
      is not ordered by `a64ob` unless it begins at an acquire or ends at a release. The IMM
      split does not remove this clause: `ImmKonsistent.kohaerent` is `hb;eco` disjointness over
      the same `G.hb` and `G.eco` as RC11 consistency. Missing lemma (Ob.lean, after line 91):

        theorem kohaerent_von_sw (L : LowerAArch64 G H Z ab) (hk : H.a64AArch64Konsistent Z)
          (hw : G.Wohlgeformt) {a b : E} (h : G.hb a b) (heco : G.eco b a) : False

      For the hardware-side statement the same lemma is needed with `ab = id` and `H = G`.

  (2) `immBob` with a fence endpoint. `immBob`'s fence clauses read `G.istZaun`, while the row's
      `a64bob` orders only DMB fences (`Z.dmbVoll`, `Z.dmbLese`, `Z.dmbSchreibe`); a DMB ISHLD,
      DMB ISHST or ISB fence is a `G.istZaun` without an `a64bob` clause. Either strengthen the
      IMM instance's fence class to DMB ISH (then `immBob`'s fence clauses need `I.scFence`, a
      change to `Imm.Relationen`'s `immBob`) or add the missing row clause.

  (3) `immPpo`. A single `immPpoSchritt` from a read through `addr`/`data`/`ctrl` lands in `a64dob`
      only when its target writes; intermediate steps into reads and the `[R_ex];po` step have no
      `a64dob` clause. The paper's `dob` clauses with `coi` and `rfi` tails (the last two clauses
      of `a64dob`) cover the remaining cases but need the full `deps`-path induction.

  (4) `immDetour` and `immPsc`. `immDetour` contains a plain `po a b` that the row orders only at
      synchronisation points; its two external edges are proved above. `immPsc` needs the `hb`
      transfer of (1) plus `a64bob_von_dmb_voll` at the fence endpoints.
-/
