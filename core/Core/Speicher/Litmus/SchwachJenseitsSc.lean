/-
  File:      core/Core/Speicher/Litmus/SchwachJenseitsSc.lean
  Subject:   WEAK MEMORY BEYOND DRF-SC, CLAIMED (wave w2-weakmem): every safety leg over all RC11
             executions, SC equality exactly for DRF, and every hardware execution as an RC11 execution.

  MEASUREMENT (no statement changed). The safety legs of the goal (`Speichersicher`,
  `InvariantenErhalten`, `Rennfrei`, `ToctouFrei` over `Maschine` runs) and the memory-layer
  statements (`GraphmaschineAequivalentAussage`, `KohaerenzKatalogAussage`, `RmwNichtDoppeltAussage`,
  `RmwAtomarAussage`, `PayloadSichtbarAussage`, `RennfreiAusLokalAussage`) carry NO `NurSC`,
  `Rennfrei` or `SCKonsistent` premise anywhere in `core/Core/Ast/`, `core/Core/Sicherheit/` or
  `core/Core/Maschine/`: they hold over EVERY RC11-consistent execution, with relaxed, acquire,
  release and `seq_cst` atomics in any mixture, including non-SC outcomes. The only SC-conditional
  statements are `drf_sc` and the forbidden halves of the litmus catalogue (`SbScVerbotenAussage`,
  `IriwScVerbotenAussage`), which correctly carry their `NurSC` premise and already have their
  relaxed counterparts (`SbRaErlaubtAussage`, `IriwRaErlaubtAussage`, `payloadSichtbar_nichtTrivial`).
  Nothing is weakened; nothing is generalised because nothing was SC-only.

  WHAT THIS FILE ADDS (four new statements, pinned nowhere; the integration measures them):
  * `RelaxedSbErreichbarAussage`: the graph machine REACHES store buffering with relaxed atomics
    (`Erzeugt (sbGraph .rlx)`): a machine run with relaxed modes and a non-SC outcome. The
    non-triviality half (`relaxedSbErreichbar_nichtTrivial`) is the negation: with `seq_cst` the
    same shape is produced by no run (via `Einbettung.symm`, as in `BegleitSpeicher`).
  * `RelaxedNichtScAussage`: the negation in general -- some consistent graph with every mode
    relaxed is NOT sequentially consistent. SC equality fails without DRF.
  * `DrfScInterleavingAussage`: the strongest true SC form -- a consistent, all-`seq_cst`,
    race-free graph IS an interleaving (`drf_sc` + `sc_verschraenkung`). Satisfiable by the
    empty graph; the `NurSC` premise is load-bearing (`drfScInterleaving_nichtTrivial`).
  * `HardwareIstRc11Aussage`: every hardware execution of a lowered program is an RC11 execution --
    unconditionally for x86-TSO (`xlower_korrekt`) and RVWMO on the over-fenced mapping class
    (`lowerRiscVKorrekt`), conditionally for AArch64 (`lowerAArch64_korrekt`, with the four
    ordering obligations). Non-vacuous by the x86 self-mapping of relaxed store buffering
    (`xlower_erfuellbar`): the relaxed SB outcome also runs on TSO hardware.
  * `SchwachJenseitsScAussage`: the joining statement of the four.

  GAP (exactly named, not claimed). The UNCONDITIONAL AArch64 transfer
  (`LowerAArch64 G H Z ab -> H.a64AArch64Konsistent Z -> G.Konsistent`, without the `hb`/`eco`
  ordering premises) is open: its missing link is the hardware-side IMM transfer
  (`armv8_to_imm`: `ImmKonsistent.kohaerent` over the `a64ob` contraction, the mixed
  `ob`/internal cycle of `Lowering/AArch64/Fragment.lean`) together with the IMM-level lowering
  carrying `ImmZuRC11` (`lowerAArch64_korrekt_imm`). The RVWMO counterpart is proved, but only on
  the over-fenced mapping class (`LowerRiscV.poSicherung` for EVERY program-order edge); the cheap
  standard mapping (`LowerRiscVStandard`) still owes its correctness proof. References:
  `Core/Speicher/Litmus/Imm/Komposition.lean` (OPEN STEP), `Core/Speicher/Litmus/Imm/Hardware.lean`
  (OPEN STEP), `Core/Katalog/Rows/RiscV/Lowering/StandardKorrekt.lean` (partial statement only).
-/
module

public import Core.Speicher.Litmus.Sb
public import Core.Speicher.SCOrdnung
public import Core.Speicher.DRFSC
public import Core.Speicher.Trennung
public import Core.Speicher.GraphmaschineVollstaendig
public import Core.Speicher.Litmus.Lowering.X86Tso.Korrekt
public import Core.Speicher.Litmus.Lowering.X86Tso.Erfuellbar
public import Core.Katalog.Rows.RiscV.Lowering.KorrektUnbedingt
public import Core.Speicher.Litmus.Lowering.AArch64.Katalog
public import Core.Ziel.Korrektheit.Beweise.Graphmaschine

@[expose] public section

namespace Gabbro.Core.Speicher

open SbEv

/-! ## Store buffering with relaxed atomics is reached by the graph machine -/

/-- The threads of the store-buffering graph: the initial writes, thread 1, thread 2. -/
def sbFaden : SbEv → Nat
  | .ix => 0
  | .iy => 0
  | .a1 => 1
  | .b1 => 1
  | .a2 => 2
  | .b2 => 2

/-- An injective rank of the store-buffering events (for the `Finite` instance; unlike `sbRang`
    it separates the two threads). -/
def sbRang6 : SbEv → Nat
  | .ix => 0
  | .iy => 1
  | .a1 => 2
  | .b1 => 3
  | .a2 => 4
  | .b2 => 5

instance : Finite SbEv :=
  Finite.of_injective (fun e => (⟨sbRang6 e, by cases e <;> decide⟩ : Fin 6))
    (fun a b h => by
      have h' : sbRang6 a = sbRang6 b := congrArg Fin.val h
      cases a <;> cases b <;> first
        | rfl
        | exact absurd h' (by decide))

/-- The events of one thread of the store-buffering graph are ordered by program order. -/
theorem sbFaden_po (a b : SbEv) (h : sbFaden a = sbFaden b) (hne : a ≠ b) :
    (sbGraph .rlx).po a b ∨ (sbGraph .rlx).po b a := by
  cases a <;> cases b <;> first
    | exact absurd rfl hne
    | (simp only [sbFaden] at h; exact absurd h (by decide))
    | exact Or.inl (Or.inl ⟨rfl, by decide⟩)
    | exact Or.inr (Or.inl (Or.inl ⟨rfl, by decide⟩))
    | exact Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    | exact Or.inl (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))

/-- **The graph machine reaches store buffering with relaxed atomics**: the store-buffering
    graph in mode `rlx` (both reads observe the initial writes) is consistent, complete and
    thread-ordered, hence produced by a run of the machine (`Zustand.erzeugt`). The run uses
    relaxed atomic modes and reaches a non-SC outcome. -/
def RelaxedSbErreichbarAussage : Prop :=
  Zustand.Erzeugt (sbGraph .rlx) sbFaden

theorem relaxedSb_erreichbar : RelaxedSbErreichbarAussage :=
  Zustand.erzeugt (sbGraph .rlx) sbFaden
    (sb_ohne_sc_erlaubt .rlx (by decide)).1 (sb_vollstaendig .rlx) sbFaden_po

/-- The relaxed reachability is sharp: with `seq_cst` the same shape is produced by NO run of
    the machine (a run producing it would transport consistency back along the inverse of its
    bijective embedding, contradicting `sb_sc_inkonsistent`). -/
theorem relaxedSbErreichbar_nichtTrivial : ¬ Zustand.Erzeugt (sbGraph .sc) sbFaden := by
  rintro ⟨Z, hZ, e, hbij, _, heinb⟩
  have hgut := Zustand.erreichbar_gut hZ
  have hsymm := Graph.Einbettung.symm heinb hbij
  exact sb_sc_inkonsistent (hsymm.konsistent hgut.1)

/-! ## Without DRF there is no SC equality -/

/-- **No SC equality without DRF** (the negation): some consistent graph whose every access is
    relaxed is not sequentially consistent. The witness is the relaxed store-buffering graph. -/
def RelaxedNichtScAussage : Prop :=
  ∃ (E Ort Wert : Type) (G : Graph E Ort Wert),
    G.Konsistent ∧ ¬ G.SCKonsistent ∧ ∀ a, G.modus a = .rlx

theorem relaxedNichtSc : RelaxedNichtScAussage := by
  refine ⟨SbEv, Bool, Nat, sbGraph .rlx, (sb_ohne_sc_erlaubt .rlx (by decide)).1, ?_, ?_⟩
  · intro hsc
    obtain ⟨-, p₁, p₂, r₁, r₂⟩ := sb_ohne_sc_erlaubt .rlx (by decide)
    exact hsc a1 (.tail (.tail (.tail (.single (Or.inl p₁)) (Or.inr (Or.inr (Or.inr r₁))))
      (Or.inl p₂)) (Or.inr (Or.inr (Or.inr r₂))))
  · intro a
    cases a <;> rfl

/-! ## With DRF, SC equality is an interleaving -/

/-- **The strongest true SC form**: a consistent graph with only `seq_cst` atomics and no race
    IS an interleaving on one memory -- a strict total order extending program order and
    modification order in which every read reads the last write before it (`drf_sc` for the
    acyclicity, `sc_verschraenkung` for its reading as an interleaving). -/
def DrfScInterleavingAussage : Prop :=
  ∀ (E Ort Wert : Type) (G : Graph E Ort Wert),
    G.Konsistent → G.NurSC → G.Rennfrei →
      ∃ T : E → E → Prop, (∀ a b c, T a b → T b c → T a c) ∧ (∀ a, ¬ T a a) ∧
        (∀ a b, a ≠ b → T a b ∨ T b a) ∧ (∀ a b, G.po a b → T a b) ∧
        (∀ a b, G.mo a b → T a b) ∧
        (∀ w r, G.rf w r → T w r ∧
          ∀ w', G.schreibt w' → G.ort w' = G.ort r → T w' r → w' = w ∨ T w' w)

theorem drfScInterleaving : DrfScInterleavingAussage := by
  intro E Ort Wert G hk hn hr
  exact Graph.sc_verschraenkung hk.wf (Graph.drf_sc hk hn hr)

/-- The premises of the interleaving hold jointly: the empty graph is consistent and vacuously
    all-`seq_cst` and race free (as in `BegleitSpeicher` for the IRIW ban). -/
theorem drfScInterleaving_erfuellbar :
    ∃ (E Ort Wert : Type) (G : Graph E Ort Wert),
      G.Konsistent ∧ G.NurSC ∧ G.Rennfrei := by
  refine ⟨Fin 0, Bool, Nat,
    (Zustand.leer (F := Unit) (Ort := Bool) (Wert := Nat)).graph, ?_, ?_, ?_⟩
  · exact Zustand.leer_konsistent
  · intro a
    exact (Zustand.leer_elim (F := Unit) (Ort := Bool) (Wert := Nat) a).elim
  · intro a b _ _
    exact (Zustand.leer_elim (F := Unit) (Ort := Bool) (Wert := Nat) a).elim

/-- The `NurSC` premise is load-bearing: the relaxed store-buffering graph is consistent but not
    all-`seq_cst`. Dropping the mode premise makes the statement false. -/
theorem drfScInterleaving_nichtTrivial :
    ∃ (E Ort Wert : Type) (G : Graph E Ort Wert), G.Konsistent ∧ ¬ G.NurSC := by
  refine ⟨SbEv, Bool, Nat, sbGraph .rlx, (sb_ohne_sc_erlaubt .rlx (by decide)).1, ?_⟩
  intro hn
  have n1 : ¬ (sbGraph .rlx).na a1 := by
    simp only [Graph.na, Graph.modus, sbGraph, sbLab, reduceCtorEq, not_false_eq_true]
  have n2 : ¬ (sbGraph .rlx).sc a1 := by
    simp only [Graph.sc, Graph.modus, sbGraph, sbLab, reduceCtorEq, not_false_eq_true]
  exact (hn a1).elim n1 n2

/-! ## Every hardware execution of a lowered program is an RC11 execution -/

/-- **The hardware mapping**: every hardware-consistent target of a lowering is RC11-consistent
    at the source -- unconditionally for x86-TSO (`xlower_korrekt`: every field from the mapping
    and TSO consistency alone) and for RVWMO on the over-fenced mapping class
    (`lowerRiscVKorrekt`), and conditionally for AArch64 (`lowerAArch64_korrekt`, under the
    `hb`/`porf`/`eco`/`psc`-into-`ob` obligations; only `porf` is discharged in `korrekt_ohne_porf`,
    the rest is the open step named in the file header). -/
def HardwareIstRc11Aussage : Prop :=
  Litmus.Lowering.X86Tso.XLowerKorrektAussage ∧
    Gabbro.Core.Katalog.Rows.RiscV.Lowering.LowerRiscVKorrektAussage ∧
    Graph.LowerAArch64.lowerAArch64KorrektAussage

theorem hardwareIstRc11 : HardwareIstRc11Aussage :=
  ⟨Litmus.Lowering.X86Tso.xlower_korrekt,
    Gabbro.Core.Katalog.Rows.RiscV.Lowering.lowerRiscVKorrekt,
    Graph.LowerAArch64.lowerAArch64_korrekt⟩

/-- The mapping is non-vacuous: the x86 self-mapping of relaxed store buffering is a
    TSO-consistent hardware execution of an RC11-consistent source with two unordered writes
    (`xlower_erfuellbar`) -- the relaxed SB outcome also runs on TSO hardware. -/
theorem hardwareIstRc11_erfuellbar :
    Litmus.Lowering.X86Tso.XLowerErfuellbarAussage :=
  Litmus.Lowering.X86Tso.xlower_erfuellbar

/-! ## The joining statement of the wave -/

/-- **Weak memory beyond DRF-SC, claimed**: the machine reaches a relaxed non-SC outcome, no SC
    equality holds without DRF, DRF with `seq_cst` is an interleaving, and every hardware
    execution of a lowered program is an RC11 execution (x86-TSO and RVWMO unconditionally,
    AArch64 under the stated obligations). -/
def SchwachJenseitsScAussage : Prop :=
  RelaxedSbErreichbarAussage ∧ RelaxedNichtScAussage ∧
    DrfScInterleavingAussage ∧ HardwareIstRc11Aussage

theorem schwachJenseitsSc : SchwachJenseitsScAussage :=
  ⟨relaxedSb_erreichbar, relaxedNichtSc, drfScInterleaving, hardwareIstRc11⟩

end Gabbro.Core.Speicher
