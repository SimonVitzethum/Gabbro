module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Heads

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  Switch-tag transport for the refuter texts: appending a same-domain switch line
  `.switch n n` with a tag `n` that is unique to one refuter gives that refuter its own
  text without changing its declarations, rows or host contract; the empty-header
  facts are transported along.
-/

/-- Membership in the declarations of a switch-tagged refuter text: in the base header,
    or the tag itself. -/
theorem mem_declsOf_append_switch {ds : List DeclLine} (hds : ∀ d ∈ ds, DeclPrintable d)
    {n : Nat} {d : DeclLine} :
    some d ∈ declsOf (rText (ds ++ [DeclLine.switch n n])) ↔
      some d ∈ declsOf (rText ds) ∨ d = DeclLine.switch n n := by
  rw [mem_declsOf_rText (printable_append_switch hds n), mem_declsOf_rText hds]
  simp only [List.mem_append, List.mem_singleton]

/-- Appending a same-domain switch tag to an entry-free header preserves the
    well-formedness of the declarations: every clause is a membership clause apart from
    the entry-line bounds (vacuous without entries), the duplicate keys (the tag has
    none), the answer labels (the tag declares none) and the final body line. -/
theorem declsWF_switch_append {ds : List DeclLine} {n : Nat}
    (hds : ∀ d ∈ ds ++ [DeclLine.switch n n], DeclPrintable d)
    (hentry : ∀ d ∈ ds ++ [DeclLine.switch n n], ∀ c l, d ≠ DeclLine.entry c l)
    (hn : n < 2 ^ 64) (h : DeclsWellFormed (rText ds)) :
    DeclsWellFormed (rText (ds ++ [DeclLine.switch n n])) := by
  have hds0 : ∀ d ∈ ds, DeclPrintable d :=
    fun d hd => hds d (List.mem_append_left _ hd)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35,
    h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52,
    h53, h54⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    rw [rText_declsOf (printable_append_switch hds0 n)] at hd
    simp only [List.mem_map] at hd
    obtain ⟨x, -, rfl⟩ := hd
    rfl
  · intro dv c ps hm
    rw [mem_declsOf_append_switch hds0] at hm
    rcases hm with hm | hm
    · obtain ⟨hc0, hps, hout, hentry⟩ := h2 dv c ps hm
      refine ⟨hc0, hps, ?_, ?_⟩
      · intro k hk
        rw [mem_declsOf_append_switch hds0] at hk
        rcases hk with hk | hk
        · exact hout k hk
        · cases hk
      · intro l hl
        rw [mem_declsOf_append_switch hds0] at hl
        rcases hl with hl | hl
        · exact hentry l hl
        · cases hl
    · cases hm
  · intro dv₁ c₁ ps₁ dv₂ c₂ ps₂ hm1 hm2 hne ha1 ha2
    rw [mem_declsOf_append_switch hds0] at hm1 hm2
    rcases hm1 with hm1 | hm1 <;> rcases hm2 with hm2 | hm2
    · exact h3 dv₁ c₁ ps₁ dv₂ c₂ ps₂ hm1 hm2 hne ha1 ha2
    · cases hm2
    · cases hm1
    · cases hm1
  · intro dv c ps hm hcase
    rw [mem_declsOf_append_switch hds0] at hm
    rcases hm with hm | hm
    · exact h4 dv c ps hm hcase
    · cases hm
  · intro dv c ps hm
    rw [mem_declsOf_append_switch hds0] at hm
    rcases hm with hm | hm
    · exact h5 dv c ps hm
    · cases hm
  · intro b hm
    rw [mem_declsOf_append_switch hds0] at hm
    rcases hm with hm | hm
    · exact h6 b hm
    · cases hm
  · intro c₁ l c₂ hm1 hm2
    rw [mem_declsOf_append_switch hds0] at hm1 hm2
    rcases hm1 with hm1 | hm1 <;> rcases hm2 with hm2 | hm2
    · exact h7 c₁ l c₂ hm1 hm2
    · cases hm2
    · cases hm1
    · cases hm1
  · intro k hm
    rw [mem_declsOf_append_switch hds0] at hm
    rcases hm with hm | hm
    · exact h8 k hm
    · cases hm
  · intro c m p r hm
    rw [mem_declsOf_append_switch hds0] at hm
    rcases hm with hm | hm
    · exact h9 c m p r hm
    · cases hm
  · intro q p r hm
    rw [mem_declsOf_append_switch hds0] at hm
    rcases hm with hm | hm
    · exact h10 q p r hm
    · cases hm
  · intro q p r k hm
    rw [mem_declsOf_append_switch hds0] at hm
    rcases hm with hm | hm
    · exact h11 q p r k hm
    · cases hm
  · intro d m hm
    rw [mem_declsOf_append_switch hds0] at hm
    rcases hm with hm | hm
    · exact h12 d m hm
    · cases hm
  · intro as hm
    rw [mem_declsOf_append_switch hds0] at hm
    rcases hm with hm | hm
    · obtain ⟨b, m, hdur, hmpos, hatoms⟩ := h13 as hm
      refine ⟨b, m, ?_, hmpos, hatoms⟩
      rw [mem_declsOf_append_switch hds0]
      exact Or.inl hdur
    · cases hm
  · intro q ws hm
    rw [mem_declsOf_append_switch hds0] at hm
    rcases hm with hm | hm
    · exact h14 q ws hm
    · cases hm
  · intro q p r g hm
    rw [mem_declsOf_append_switch hds0] at hm
    rcases hm with hm | hm
    · obtain ⟨ws, hws⟩ := h15 q p r g hm
      refine ⟨ws, ?_⟩
      rw [mem_declsOf_append_switch hds0]
      exact Or.inl hws
    · cases hm
  · intro q p r ws hm1 hm2
    rw [mem_declsOf_append_switch hds0] at hm1 hm2
    rcases hm1 with hm1 | hm1
    · rcases hm2 with hm2 | hm2
      · exact h16 q p r ws hm1 hm2
      · cases hm2
    · cases hm1
  · intro c l k hm1 hm2
    rw [mem_declsOf_append_switch hds0] at hm1 hm2
    rcases hm1 with hm1 | hm1
    · rcases hm2 with hm2 | hm2
      · exact h17 c l k hm1 hm2
      · cases hm2
    · cases hm1
  · intro c l hm
    rw [mem_declsOf_append_switch hds0] at hm
    rcases hm with hm | hm
    · exact absurd rfl
        (hentry _ (List.mem_append_left _ ((mem_declsOf_rText hds0).mp hm)) c l)
    · cases hm
  · intro m hm
    rw [mem_declsOf_append_switch hds0] at hm
    rcases hm with hm | hm
    · exact h19 m hm
    · cases hm
  · intro i hm
    rw [mem_declsOf_append_switch hds0] at hm
    rcases hm with hm | hm
    · exact h20 i hm
    · cases hm
  · intro m i hm1 hm2
    rw [mem_declsOf_append_switch hds0] at hm1 hm2
    rcases hm1 with hm1 | hm1 <;> rcases hm2 with hm2 | hm2
    · exact h21 m i hm1 hm2
    · cases hm2
    · cases hm1
    · cases hm1
  · intro i j hm1 hm2
    rw [mem_declsOf_append_switch hds0] at hm1 hm2
    rcases hm1 with hm1 | hm1 <;> rcases hm2 with hm2 | hm2
    · exact h22 i j hm1 hm2
    · cases hm2
    · cases hm1
    · cases hm1
  · intro c m hm
    rw [mem_declsOf_append_switch hds0] at hm
    rcases hm with hm | hm
    · exact h23 c m hm
    · cases hm
  · intro d m hm
    rw [mem_declsOf_append_switch hds0] at hm
    rcases hm with hm | hm
    · exact h24 d m hm
    · cases hm
  · intro l m hm
    rw [mem_declsOf_append_switch hds0] at hm
    rcases hm with hm | hm
    · exact h25 l m hm
    · cases hm
  · intro c m hm
    rw [mem_declsOf_append_switch hds0] at hm
    rcases hm with hm | hm
    · exact h26 c m hm
    · cases hm
  · intro c d hm
    rw [mem_declsOf_append_switch hds0] at hm
    rcases hm with hm | hm
    · exact h27 c d hm
    · cases hm
  · intro c ch hm
    rw [mem_declsOf_append_switch hds0] at hm
    rcases hm with hm | hm
    · exact h28 c ch hm
    · cases hm
  · intro d m hm
    rw [mem_declsOf_append_switch hds0] at hm
    rcases hm with hm | hm
    · exact h29 d m hm
    · cases hm
  · intro q ws hm
    rw [mem_declsOf_append_switch hds0] at hm
    rcases hm with hm | hm
    · exact h30 q ws hm
    · cases hm
  · intro c m p r hm
    rw [mem_declsOf_append_switch hds0] at hm
    rcases hm with hm | hm
    · exact h31 c m p r hm
    · cases hm
  · intro c hm
    rw [mem_declsOf_append_switch hds0] at hm
    rcases hm with hm | hm
    · exact h32 c hm
    · cases hm
  · intro c b hm
    rw [mem_declsOf_append_switch hds0] at hm
    rcases hm with hm | hm
    · exact h33 c b hm
    · cases hm
  · intro q p r hm
    rw [mem_declsOf_append_switch hds0] at hm
    rcases hm with hm | hm
    · exact h34 q p r hm
    · cases hm
  · intro q p r k hm
    rw [mem_declsOf_append_switch hds0] at hm
    rcases hm with hm | hm
    · exact h35 q p r k hm
    · cases hm
  · intro ch ts hm
    rw [mem_declsOf_append_switch hds0] at hm
    rcases hm with hm | hm
    · exact h36 ch ts hm
    · cases hm
  · intro d m hm
    rw [mem_declsOf_append_switch hds0] at hm
    rcases hm with hm | hm
    · exact h37 d m hm
    · cases hm
  · intro dv c ps hm
    rw [mem_declsOf_append_switch hds0] at hm
    rcases hm with hm | hm
    · exact h38 dv c ps hm
    · cases hm
  · intro b hm
    rw [mem_declsOf_append_switch hds0] at hm
    rcases hm with hm | hm
    · exact h39 b hm
    · cases hm
  · intro ch q side ts hm
    rw [mem_declsOf_append_switch hds0] at hm
    rcases hm with hm | hm
    · exact h40 ch q side ts hm
    · cases hm
  · intro c cs hm
    rw [mem_declsOf_append_switch hds0] at hm
    rcases hm with hm | hm
    · exact h41 c cs hm
    · cases hm
  · intro c qs hm
    rw [mem_declsOf_append_switch hds0] at hm
    rcases hm with hm | hm
    · exact h42 c qs hm
    · cases hm
  · intro k pt hm
    rw [mem_declsOf_append_switch hds0] at hm
    rcases hm with hm | hm
    · exact h43 k pt hm
    · cases hm
  · intro m hm
    rw [mem_declsOf_append_switch hds0] at hm
    rcases hm with hm | hm
    · exact h44 m hm
    · cases hm
  · intro q m hm
    rw [mem_declsOf_append_switch hds0] at hm
    rcases hm with hm | hm
    · exact h45 q m hm
    · cases hm
  · intro b m hm
    rw [mem_declsOf_append_switch hds0] at hm
    rcases hm with hm | hm
    · exact h46 b m hm
    · cases hm
  · intro as hm
    rw [mem_declsOf_append_switch hds0] at hm
    rcases hm with hm | hm
    · exact h47 as hm
    · cases hm
  · intro c l hm
    rw [mem_declsOf_append_switch hds0] at hm
    rcases hm with hm | hm
    · exact h48 c l hm
    · cases hm
  · intro d e hm
    rw [mem_declsOf_append_switch hds0] at hm
    rcases hm with hm | hm
    · exact h49 d e hm
    · injection hm with hd he
      subst hd
      subst he
      exact ⟨hn, hn⟩
  · have htag : ([DeclLine.switch n n] : List DeclLine).filterMap DeclLine.key = [] := rfl
    rw [rText_declLines (printable_append_switch hds0 n), List.filterMap_append, htag,
      List.append_nil]
    rw [rText_declLines hds0] at h50
    exact h50
  · intro q p r c k hdis hmout
    rw [mem_declsOf_append_switch hds0] at hmout
    rw [labelOfText_append_switch hds0 n q]
    rcases hmout with hmout | hmout
    · rcases hdis with hdis | ⟨g, hg⟩
      · rw [mem_declsOf_append_switch hds0] at hdis
        rcases hdis with hdis | hdis
        · exact h51 q p r c k (Or.inl hdis) hmout
        · cases hdis
      · rw [mem_declsOf_append_switch hds0] at hg
        rcases hg with hg | hg
        · exact h51 q p r c k (Or.inr ⟨g, hg⟩) hmout
        · cases hg
    · cases hmout
  · intro q p r hdis
    rw [labelOfText_append_switch hds0 n q]
    rcases hdis with hdis | ⟨g, hg⟩
    · rw [mem_declsOf_append_switch hds0] at hdis
      rcases hdis with hdis | hdis
      · exact h52 q p r (Or.inl hdis)
      · cases hdis
    · rw [mem_declsOf_append_switch hds0] at hg
      rcases hg with hg | hg
      · exact h52 q p r (Or.inr ⟨g, hg⟩)
      · cases hg
  · intro c
    constructor <;> intro h
    · obtain ⟨cs, hcs⟩ := h
      rw [mem_declsOf_append_switch hds0] at hcs
      rcases hcs with hcs | hcs
      · obtain ⟨qs, hqs⟩ := (h53 c).mp ⟨cs, hcs⟩
        refine ⟨qs, ?_⟩
        rw [mem_declsOf_append_switch hds0]
        exact Or.inl hqs
      · cases hcs
    · obtain ⟨qs, hqs⟩ := h
      rw [mem_declsOf_append_switch hds0] at hqs
      rcases hqs with hqs | hqs
      · obtain ⟨cs, hcs⟩ := (h53 c).mpr ⟨qs, hqs⟩
        refine ⟨cs, ?_⟩
        rw [mem_declsOf_append_switch hds0]
        exact Or.inl hcs
      · cases hqs
  · exact rText_finalLine _

/-- The declarations of a switch-tagged empty-header refuter text are well formed. -/
theorem declsWellFormed_rText_switch {n : Nat} (hn : n < 2 ^ 64) :
    DeclsWellFormed (rText [DeclLine.switch n n]) :=
  declsWF_switch_append (ds := []) (n := n) (printable_append_switch print_nil n)
    (no_entry_append_switch no_entry_nil n) hn
    declsWellFormed_rText_nil

/-- A switch-tagged empty-header refuter text is well formed. -/
theorem wellFormed_rText_switch {n : Nat} (hn : n < 2 ^ 64) :
    WellFormedText (rText [DeclLine.switch n n]) :=
  rText_wellFormed (printable_append_switch print_nil n) (declsWellFormed_rText_switch hn)
    (rText_entries (printable_append_switch print_nil n)
      (no_entry_append_switch no_entry_nil n))

/-- The header rows of a switch-tagged empty-header refuter text are none. -/
theorem rowsOfText_rText_switch {n : Nat} :
    rowsOfText (rText [DeclLine.switch n n]) = [] := by
  have hprint : ∀ d ∈ ([DeclLine.switch n n] : List DeclLine), DeclPrintable d := by
    intro d hd
    simp only [List.mem_singleton] at hd
    subst hd
    exact declPrintable_switch n
  show rowsOfText (printTextOf [DeclLine.switch n n] [p0Send]) = []
  rw [rowsOfText_printTextOf hprint rText_textOk (rText_ne _)]
  simp only [List.filterMap_cons, List.filterMap_nil]

/-- The fault envelope of a switch-tagged empty-header refuter text is none. -/
theorem decl_faults_rText_switch {n : Nat} :
    (Decl.ofText (rText [DeclLine.switch n n])).faults = none := by
  have hprint : ∀ d ∈ ([DeclLine.switch n n] : List DeclLine), DeclPrintable d := by
    intro d hd
    simp only [List.mem_singleton] at hd
    subst hd
    exact declPrintable_switch n
  show (Decl.ofText (printTextOf [DeclLine.switch n n] [p0Send])).faults = none
  rw [decl_faults_printTextOf hprint rText_textOk (rText_ne _)]
  simp only [List.foldl_cons, List.foldl_nil]

/-- The rows on S of a switch-tagged empty-header refuter text. -/
theorem rowsOfS_rText_switch {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    {n : Nat} : M.rowsOfS (rText [DeclLine.switch n n]) = [7, 3, 18] := by
  have hprint : ∀ d ∈ ([DeclLine.switch n n] : List DeclLine), DeclPrintable d := by
    intro d hd
    simp only [List.mem_singleton] at hd
    subst hd
    exact declPrintable_switch n
  have hdev : ∀ d ∈ ([DeclLine.switch n n] : List DeclLine), ∀ dv c ps,
      d ≠ DeclLine.device dv c ps := by
    intro d hd dv c ps h
    simp only [List.mem_singleton] at hd
    subst hd
    cases h
  have hos : ∀ d ∈ ([DeclLine.switch n n] : List DeclLine), ∀ m, d ≠ DeclLine.os m := by
    intro d hd m h
    simp only [List.mem_singleton] at hd
    subst hd
    cases h
  rw [rText_rowsOfS hE hprint hdev hos, rowsOfText_rText_switch]
  simp only [CodeModel.decl, decl_faults_rText_switch, List.nil_append, ↓reduceIte]
  rfl

/-- The generic host keeps the contract of a switch-tagged empty-header refuter text. -/
theorem osOk_switch {M : CodeModel} {n : Nat} :
    S.OsOk (M.scontract (rText [DeclLine.switch n n])) S.genericOs :=
  rText_osOk_generic (printable_append_switch print_nil n)
    (no_os_append_switch no_os_nil n) (no_durable_append_switch no_durable_nil n)

/-- Hardware for a switch-tagged empty-header refuter text under a gadget of bounded
    length. -/
theorem hw_switch {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p) {n : Nat}
    {T : List (S.SInstr × Option S.SOp)}
    (hforms : M.srules.forms (rText [DeclLine.switch n n]) = [rText [DeclLine.switch n n]])
    (hT : M.srules.template (rText [DeclLine.switch n n]) = T) (hN : T.length ≤ 2 ^ 32) :
    ∃ hw, M.hwOkS (rText [DeclLine.switch n n]) hw ∧ hw.bufLimit = some 0 ∧
      hw.crashes = false ∧ hw.faults = false ∧ hw.cpuFaults = false ∧
      hw.sampling = false := by
  obtain ⟨hw, hhw, hcrash, hfault, hbuf, hcpu, hsamp, -, -, -, -, -, -, -, -⟩ :=
    exists_hwOkS_rText (crashes := false) (faults := false) (rowsOfS_rText_switch hE)
      (fun i hi => by
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl))
      (fun c hc => by
        obtain ⟨i, hi, hm, -⟩ := hc
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> omega)
      (image_code_lt hforms hT) hN (fun _ => rfl)
  exact ⟨hw, hhw, hbuf, hcrash, hfault, hcpu, hsamp⟩

end Gabbro.Core.Goal.M1.RefS
