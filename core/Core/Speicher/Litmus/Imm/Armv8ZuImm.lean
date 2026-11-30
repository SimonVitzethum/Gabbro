/-
  File:      core/Core/Speicher/Litmus/Imm/Armv8ZuImm.lean
  Subject:   THE HARDWARE-SIDE IMM TRANSFER, first connected step. The extra relations of an
             AArch64 row are required to be a well-formed dependency structure; under that
             requirement every preserved-program-order step maps into AArch64 ordered-before and
             every extended-coherence step into internal visibility. The transfer statement keeps
             exactly the mixed-cycle clause as a premise, so the isolated clause is named instead
             of being hidden in an unproved theorem.

  The IMM paper (Podkopaev/Lahav/Vafeiadis, POPL 2019, section 6) maps `ppo` into `dob` and
  `eco` into the hardware coherence relation. Here `Z`'s dependencies are required to be program
  order and the cheap mapping's control edge orders every read-before-store pair; then a whole
  `ppo` path is one `ctrl` edge into `dob`. The remaining clause of `ImmKonsistent.kohaerent`
  is the cross-location `po` segment of `hb`, which is neither an internal-visibility step nor
  ordered by `a64ob`; it is stated as the premise `kohaerent` of `Armv8ZuImmAussage`.
 -/
module

public import Core.Speicher.Litmus.Imm.AArch64
public import Core.Speicher.Litmus.Imm.Erfuellbar

@[expose] public section

namespace Gabbro.Core.Speicher

namespace Graph

variable {E Ort Wert : Type} (G : Graph E Ort Wert) (Z : a64Zusatz E)

/-- **Well-formedness of the IMM event facts of an AArch64 row.** Dependencies are program-order,
    internal reads-from follows program order, and the cheap mapping's control edge orders every
    read-before-store pair. These are exactly the data the IMM instance needs from the mapping;
    no execution order is assumed beyond program order. -/
structure a64ImmWohldefiniert : Prop where
  rf_intern_po : ∀ a b, G.rf a b → Z.gleich a b → G.po a b
  daten_po : ∀ a b, Z.data a b → G.po a b
  adress_po : ∀ a b, Z.addr a b → G.po a b
  ctrl_po : ∀ a b, Z.ctrl a b → G.po a b
  billigCtrl : ∀ a b, G.po a b → G.liest a → G.schreibt b → Z.ctrl a b

namespace a64ImmUebertrag

variable {G Z}

/-- An access is not a fence. -/
private theorem zugriffNichtZaun {a : E} (h : G.liest a ∨ G.schreibt a) : ¬ G.istZaun a := by
  intro hz
  rcases h with hl | hs
  · cases hlab : (G.lab a).art <;>
      simp only [Graph.liest, Graph.istZaun, Art.liest, hlab, reduceCtorEq, not_false_eq_true] at hl hz
  · cases hlab : (G.lab a).art <;>
      simp only [Graph.schreibt, Graph.istZaun, Art.schreibt, hlab, reduceCtorEq, not_false_eq_true] at hs hz

/-- A control dependency into a write is dependency-ordered-before: the `ctrl;[W]` clause of
    `a64dob`. -/
private theorem dobVonCtrl {a b : E} (h : Z.ctrl a b ∧ G.schreibt b) : G.a64obSchritt Z a b :=
  Or.inr (Or.inl (Or.inr (Or.inr (Or.inl h))))

/-- Program order is transitive, from the row's well-formedness. -/
theorem po_trans (hk : G.a64AArch64Konsistent Z) {a b c : E} (hab : G.po a b) (hbc : G.po b c) :
    G.po a c := hk.wf.po_trans a b c hab hbc

/-- One preserved-program-order step is program order. -/
theorem ppoSchritt_po (hwf : a64ImmWohldefiniert G Z) (hk : G.a64AArch64Konsistent Z) {a b : E}
    (h : G.immPpoSchritt (G.a64ImmZusatz Z) a b) : G.po a b := by
  rcases h with ⟨_, hd | hrf⟩
  · rcases hd with hd | hd | hd | hd | hd
    · exact hwf.daten_po a b hd
    · exact hwf.ctrl_po a b hd.1
    · obtain ⟨x, hax, hxb⟩ := hd
      have haxpo : G.po a x := hwf.adress_po a x hax
      rcases hxb with rfl | hxb
      · exact haxpo
      · exact hk.wf.po_trans a x b haxpo hxb
    · exact False.elim hd
    · exact hd.2
  · exact hwf.rf_intern_po a b hrf.1 hrf.2

/-- A whole preserved-program-order path is program order. -/
theorem ppo_po (hwf : a64ImmWohldefiniert G Z) (hk : G.a64AArch64Konsistent Z) {a b : E}
    (h : G.immPpo (G.a64ImmZusatz Z) a b) : G.po a b := by
  exact transGen_von_trans (r := G.po) (fun x y z hxy hyz => po_trans (G := G) (Z := Z) hk hxy hyz)
    (transGen_mono (r := G.immPpoSchritt (G.a64ImmZusatz Z)) (s := G.po)
      (fun x y hxy => ppoSchritt_po (G := G) (Z := Z) hwf hk hxy) h.1)

/-- **Preserved program order lies in ordered-before.** A path from a read to a write is, under
    the cheap mapping, a single control dependency, hence one `a64dob` step. This is the AArch64
    half of the paper's section 6 `ppo` mapping, including the artificial control edge. -/
theorem ppo_in_ob (hwf : a64ImmWohldefiniert G Z) (hk : G.a64AArch64Konsistent Z) {a b : E}
    (h : G.immPpo (G.a64ImmZusatz Z) a b) : G.a64ob Z a b := by
  have hpo : G.po a b := ppo_po hwf hk h
  obtain ⟨_, hfirst⟩ := transGen_kopf h.1
  have hctrl : Z.ctrl a b := hwf.billigCtrl a b hpo hfirst.1 h.2
  exact a64ob_von_schritt (dobVonCtrl (G := G) (Z := Z) ⟨hctrl, h.2⟩)

/-- **A detour lies in ordered-before.** Its two external edges are ordered by the row, so the
    detour is two `a64ob` steps. -/
theorem detour_in_ob {a b : E} (h : G.immDetour (G.a64ImmZusatz Z) a b) : G.a64ob Z a b := by
  obtain ⟨w, haw, hwb⟩ := a64Imm.detour_ziel_in_ob G Z h
  exact a64ob_trans haw hwb

/-- Every extended-coherence step is an internal-visibility step: reads-from is included directly,
    and reads-before and modification order are included through coherence-after. -/
theorem ecoSchritt_intern {a b : E} (h : G.ecoSchritt a b) : G.a64internSchritt a b := by
  rcases h with hr | hm | hrb
  · exact Or.inr (Or.inr hr)
  · exact Or.inr (Or.inl (Or.inr hm))
  · exact Or.inr (Or.inl (Or.inl hrb))

/-- Extended coherence is an internal-visibility path. This is the hardware coherence half of the
    paper's section 6 argument; the `hb` half needs the cross-location contraction. -/
theorem eco_intern {a b : E} (h : G.eco a b) : Relation.TransGen G.a64internSchritt a b :=
  transGen_mono (r := G.ecoSchritt) (s := G.a64internSchritt)
    (fun x y hxy => ecoSchritt_intern (G := G) hxy) h

/-- The release head of a classic synchronisation is equal to its write. -/
private theorem kopf_gleich {a w : E} (h : G.FreigabeKopf a w) (hnz : ¬ G.istZaun a) : a = w := by
  rcases h with ⟨rfl, _, _⟩ | ⟨hza, _, _⟩
  · rfl
  · exact False.elim (hnz hza.1)

/-- A release sequence is an internal-visibility path: its same-location program-order members are
    internal, and its update members are reads-from steps. -/
private theorem rs_intern {w x : E} (h : G.Rs w x) :
    Relation.ReflTransGen G.a64internSchritt w x := by
  induction h with
  | selbst _ _ => exact .refl
  | po _ hpo _ ho _ => exact .single (Or.inl ⟨hpo, ho.symm⟩)
  | rmw _ hrf _ ih => exact ih.tail (Or.inr (Or.inr hrf))

/-- The acquire tail of a classic synchronisation is equal to its read. -/
private theorem schwanz_gleich {r b : E} (h : G.ErwerbSchwanz r b) (hnz : ¬ G.istZaun b) : r = b := by
  rcases h with ⟨rfl, _, _⟩ | ⟨_, _, _, hzb⟩
  · rfl
  · exact False.elim (hnz hzb.1)

/-- **A synchronisation between memory accesses is an internal-visibility path.** Its head and
    tail are the accesses themselves, its release sequence is internal, and its reads-from edge is
    an internal step. Fence endpoints are not covered; they are part of the mixed-cycle clause. -/
theorem sw_intern_zugriff {a b : E} (ha : G.liest a ∨ G.schreibt a) (hb : G.liest b ∨ G.schreibt b)
    (h : G.sw a b) : Relation.TransGen G.a64internSchritt a b := by
  obtain ⟨w, x, r, hkopf, hrs, hrf, _, _, hschwanz⟩ := h
  have haw : a = w := kopf_gleich hkopf (zugriffNichtZaun ha)
  have hrb : r = b := schwanz_gleich hschwanz (zugriffNichtZaun hb)
  subst w
  subst r
  rcases Relation.ReflTransGen.cases_head (rs_intern hrs) with heq | ⟨y, hy, hrest⟩
  · rw [← heq] at hrf
    exact Relation.TransGen.single (Or.inr (Or.inr hrf))
  · exact Relation.TransGen.head' hy (hrest.tail (Or.inr (Or.inr hrf)))

end a64ImmUebertrag

/-- **The hardware-side transfer, with the mixed-cycle clause explicit.** AArch64 consistency and
    completeness give four fields of `ImmKonsistent` outright; the row's external axiom gives
    acyclicity of `ar` once every `ar` step is ordered. The remaining premises are the mixed
    `ob`/internal contraction of `hb` and the `ar` cases not discharged by the mapping
    (`immBob`'s fence clauses, `immPsc` and the strong-write clause). -/
def Armv8ZuImmAussage : Prop :=
  ∀ (E Ort Wert : Type) (G : Graph E Ort Wert) (Z : a64Zusatz E),
    a64ImmWohldefiniert G Z →
    G.a64AArch64Konsistent Z →
    G.Vollstaendig →
    (∀ a, ¬ G.hb a a) →
    (∀ a b, G.hb a b → ¬ G.eco b a) →
    (∀ a b, G.immAr (G.a64ImmZusatz Z) a b → G.a64ob Z a b) →
    ImmKonsistent G (G.a64ImmZusatz Z)

theorem armv8ZuImm : Armv8ZuImmAussage := by
  intro E Ort Wert G Z hwf hk hv hhb hkoh har
  refine ⟨hk.wf, hv, hhb, hkoh, hk.atomar, hk.liest_vorher, ?_⟩
  exact a64Imm.ar_azyklisch_von_ob G Z hk har

/-- The extra relations of the minimal IMM execution are an AArch64 row with no dependencies,
    fences or communication. -/
def armv8ErfZ : a64Zusatz ImmErfEv where
  gleich := fun a b => a = b
  addr := fun _ _ => False
  data := fun _ _ => False
  ctrl := fun _ _ => False
  isb := fun _ => False
  dmbVoll := fun _ => False
  dmbLese := fun _ => False
  dmbSchreibe := fun _ => False
  q := fun _ => False

theorem armv8ErfWohldefiniert : a64ImmWohldefiniert immErfGraph armv8ErfZ where
  rf_intern_po := by intro a b h _; exact False.elim h
  daten_po := by intro a b h; exact False.elim h
  adress_po := by intro a b h; exact False.elim h
  ctrl_po := by intro a b h; exact False.elim h
  billigCtrl := by intro a b h _ _; exact False.elim h

theorem armv8ErfKeinInternSchritt {a b : ImmErfEv}
    (h : immErfGraph.a64internSchritt a b) : False := by
  rcases h with ⟨hpo, _⟩ | hca | hrf
  · exact hpo
  · rcases hca with hrb | hmo
    · obtain ⟨w, hrf, _, _⟩ := hrb
      exact hrf
    · exact hmo
  · exact hrf

theorem armv8ErfKeinBob {a b : ImmErfEv} (h : immErfGraph.a64bob armv8ErfZ a b) : False := by
  rcases h with hf | har | hfl | haq | hfs | hfr | hrc
  · obtain ⟨f, _, hdf, _⟩ := hf
    exact hdf
  · exact har.2.1
  · obtain ⟨_, f, _, hdf, _⟩ := hfl
    exact hdf
  · exact haq.2
  · obtain ⟨_, f, _, hdf, _, _⟩ := hfs
    exact hdf
  · exact hfr.1
  · obtain ⟨x, hpx, _, _⟩ := hrc
    exact hpx

theorem armv8ErfKeinObSchritt {a b : ImmErfEv}
    (h : immErfGraph.a64obSchritt armv8ErfZ a b) : False := by
  rcases h with hobs | hdob | haob | hbob
  · rcases hobs with hfe | hfre | hcoe
    · exact hfe.1
    · obtain ⟨w, hrf, _, _⟩ := hfre.1
      exact hrf
    · exact hcoe.1
  · rcases hdob with ha | hd | hc | hi | hadr | hcoi | hrfi
    · exact ha
    · exact hd
    · exact hc.1
    · obtain ⟨x, _, hisb, _, _⟩ := hi
      exact hisb
    · obtain ⟨x, haddr, _, _⟩ := hadr
      exact haddr
    · obtain ⟨x, _, hcoi'⟩ := hcoi
      exact hcoi'.1
    · obtain ⟨x, _, hrfi'⟩ := hrfi
      exact hrfi'.1
  · have hr : False := by
      simpa only [immErfGraph, immErfLab, Graph.istRmw, reduceCtorEq] using haob.1
    exact hr
  · exact armv8ErfKeinBob hbob

theorem armv8ErfKonsistent : immErfGraph.a64AArch64Konsistent armv8ErfZ where
  wf := immErfWf
  intern := by
    intro a hcyc
    obtain ⟨_, hstep⟩ := transGen_kopf hcyc
    exact armv8ErfKeinInternSchritt hstep
  extern := by
    intro a hcyc
    obtain ⟨_, hstep⟩ := transGen_kopf hcyc
    exact armv8ErfKeinObSchritt hstep
  atomar := by intro w u w' hrf _ _ _; exact False.elim hrf
  liest_vorher := by intro w u hrf _; exact False.elim hrf

theorem armv8ErfVollstaendig : immErfGraph.Vollstaendig := by
  intro r hl
  exfalso
  simpa only [immErfGraph, immErfLab, Graph.liest, Art.liest] using hl

theorem armv8ErfKeinImmAr {a b : ImmErfEv}
    (h : immErfGraph.immAr (immErfGraph.a64ImmZusatz armv8ErfZ) a b) : False := by
  rcases h with hrfe | hbob | hppo | hdet | hpsc | hst
  · exact hrfe.1
  · rcases hbob with h | h | h | h | h
    · exact h.1
    · exact h.1.1
    · exact h.1
    · exact h.2
    · have hstark : False := by
        simpa only [immErfGraph, immErfLab, Graph.modus, Modus.stark] using h.1.2
      exact hstark
  · obtain ⟨hpfad, _⟩ := hppo
    obtain ⟨_, hfirst⟩ := transGen_kopf hpfad
    exfalso
    simpa only [immErfGraph, immErfLab, Graph.liest, Art.liest] using hfirst.1
  · exact hdet.1
  · exact hpsc.1.1
  · have hr : False := by
      simpa only [immErfGraph, immErfLab, Graph.istRmw, reduceCtorEq] using hst.1.1
    exact hr

/-- Non-vacuity of the premise bundle of `Armv8ZuImmAussage`: the minimal execution satisfies every
    premise, proved at the event level with no witness run. -/
def Armv8ZuImmErfuellbarAussage : Prop :=
  ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (Z : a64Zusatz E),
    Nonempty E ∧ a64ImmWohldefiniert G Z ∧ G.a64AArch64Konsistent Z ∧ G.Vollstaendig ∧
      (∀ a, ¬ G.hb a a) ∧ (∀ a b, G.hb a b → ¬ G.eco b a) ∧
      (∀ a b, G.immAr (G.a64ImmZusatz Z) a b → G.a64ob Z a b)

theorem armv8ZuImmErfuellbar : Armv8ZuImmErfuellbarAussage := by
  refine ⟨ImmErfEv, Fin 1, Nat, immErfGraph, armv8ErfZ, ?_, armv8ErfWohldefiniert,
    armv8ErfKonsistent, armv8ErfVollstaendig, ?_, ?_, ?_⟩
  · exact ⟨PUnit.unit⟩
  · intro a hcyc
    obtain ⟨_, hstep⟩ := transGen_kopf hcyc
    exact immErf_kein_hbSchritt hstep
  · intro a b hhb heco
    exfalso
    obtain ⟨_, hstep⟩ := transGen_kopf hhb
    exact immErf_kein_hbSchritt hstep
  · intro a b har
    exact False.elim (armv8ErfKeinImmAr har)

end Graph

end Gabbro.Core.Speicher

/-
  OPEN STEP (`armv8_to_imm`, unconditional). `armv8ZuImm` above is proved; the three premises of
  `Armv8ZuImmAussage` that are not discharged here are still obligations:

  (1) `hb_irrefl` and `kohaerent`. `eco_intern` shows the whole return edge of the coherence cycle
      is an internal-visibility path and `sw_intern_zugriff` shows every synchronisation between
      accesses is internal. What remains is the cross-location `po` segment of an `hb` path: it is
      not a `a64internSchritt` (which contains only same-location `po`) and it is not `a64ob`
      unless it begins at an acquire or ends at a release. The missing lemma is

        theorem kohaerent_von_sw_quer (hwf : a64ImmWohldefiniert G Z)
          (hk : G.a64AArch64Konsistent Z) {a b : E} (h : G.hb a b) (heco : G.eco b a) : False

      Sketch: decompose `h` into maximal internal segments (`Ob.lean`'s `InternKette`) joined by
      cross-location `po`; at each join the `billigCtrl` edge closes a read-to-store segment in
      `a64dob`, and a write-to-read or write-to-write segment must be closed in `a64ob` at a
      release head or acquire tail. Contract the mixed `a64ob`/internal cycle to one of `hk.extern`
      or `hk.intern`. `hb_irrefl` is the same contraction with `heco` trivial. This is the same
      gap as `Lowering/AArch64/Ob.lean` (after its line 91) and `Imm/Komposition.lean` (line 40);
      no counterexample to the clause has been found.

  (2) Remaining `immAr` inclusions into `a64ob`. `rfe`, the release/acquire `bob` clauses, `ppo`
      (`ppo_in_ob`) and `detour` (`detour_in_ob`) are proved. Missing: `immBob`'s fence clauses
      (`po;[F]`, `[F];po`) because the row's DMB clauses require `po` on both sides; `immPsc`,
      which needs (1) and `a64bob_von_dmb_voll` at SC fence endpoints; the strong-write clause
      `(I.stark a ∧ po a b ∧ schreibt b)`, which has no `a64dob` counterpart for a cross-location
      pair of writes. Each must be closed by a path contraction as in (2) of `Imm/AArch64.lean`,
      not by weakening `ImmKonsistent`.
 -/
