module

public import Core.Trusted.Proofs.K3.M1.RefS.Steps

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  Shared facts for the refuter indices: well-formedness of the empty header, the rows of
  the empty-header text, the marked operation and access of a concrete step, the code
  bound of a one-form image, and vacuous `OutsideKeeps` for traces without outside steps.
-/

/-- The declarations of the empty-header refuter text are well formed. -/
theorem declsWellFormed_rText_nil : DeclsWellFormed (rText []) := by
  unfold DeclsWellFormed
  rw [rText_declsOf (ds := []) (fun d hd => by cases hd),
    rText_declLines (ds := []) (fun d hd => by cases hd)]
  simp only [List.map_nil, List.not_mem_nil, List.filterMap_nil, List.nodup_nil, and_true,
    true_and, not_false_eq_true, false_implies, and_false, iff_true, true_iff, forall_true_eq,
    exists_false, or_false]
  exact rText_finalLine []

theorem print_nil : ∀ d ∈ ([] : List DeclLine), DeclPrintable d :=
  fun d hd => by cases hd

theorem no_os_nil : ∀ d ∈ ([] : List DeclLine), ∀ n, d ≠ DeclLine.os n :=
  fun d hd => by cases hd

theorem no_device_nil : ∀ d ∈ ([] : List DeclLine), ∀ dv c ps, d ≠ DeclLine.device dv c ps :=
  fun d hd => by cases hd

theorem no_durable_nil : ∀ d ∈ ([] : List DeclLine), ∀ b n, d ≠ DeclLine.durable b n :=
  fun d hd => by cases hd

theorem no_entry_nil : ∀ d ∈ ([] : List DeclLine), ∀ c l, d ≠ DeclLine.entry c l :=
  fun d hd => by cases hd

/-- The empty-header refuter text is well formed. -/
theorem wellFormed_rText_nil : WellFormedText (rText []) :=
  rText_wellFormed print_nil declsWellFormed_rText_nil
    (rText_entries print_nil no_entry_nil)

/-- The header rows of the empty-header text are none. -/
theorem rowsOfText_rText_nil : rowsOfText (rText []) = [] := by
  show rowsOfText (printTextOf [] [p0Send]) = []
  rw [rowsOfText_printTextOf print_nil rText_textOk (rText_ne [])]
  rfl

/-- The fault envelope of the empty-header text is none. -/
theorem decl_faults_rText_nil : (Decl.ofText (rText [])).faults = none := by
  show (Decl.ofText (printTextOf [] [p0Send])).faults = none
  rw [decl_faults_printTextOf print_nil rText_textOk (rText_ne [])]
  rfl

/-- The rows on S of the empty-header refuter text. -/
theorem rowsOfS_rText_nil {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p) :
    M.rowsOfS (rText []) = [7, 7, 3] := by
  rw [rText_rowsOfS hE print_nil no_device_nil no_os_nil, rowsOfText_rText_nil]
  simp only [CodeModel.decl, decl_faults_rText_nil, List.nil_append, ↓reduceIte]
  rfl

/-- Membership in the declarations of a refuter text is membership in its header. -/
theorem mem_declsOf_rText {ds : List DeclLine} (hds : ∀ d ∈ ds, DeclPrintable d) {d : DeclLine} :
    some d ∈ declsOf (rText ds) ↔ d ∈ ds := by
  rw [rText_declsOf hds]
  constructor
  · intro h
    simp only [List.mem_map, Option.some.injEq] at h
    obtain ⟨x, hx, rfl⟩ := h
    exact hx
  · intro h
    exact List.mem_map.2 ⟨d, h, rfl⟩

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
theorem declsWF_switch_append {ds : List DeclLine} (hds : ∀ d ∈ ds, DeclPrintable d) {n : Nat}
    (hentry : ∀ d ∈ ds ++ [DeclLine.switch n n], ∀ c l, d ≠ DeclLine.entry c l)
    (hn : n < 2 ^ 64) (h : DeclsWellFormed (rText ds)) :
    DeclsWellFormed (rText (ds ++ [DeclLine.switch n n])) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35,
    h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52,
    h53, h54⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    rw [rText_declsOf (printable_append_switch hds n)] at hd
    simp only [List.mem_map] at hd
    obtain ⟨x, -, rfl⟩ := hd
    rfl
  · intro dv c ps hm
    rw [mem_declsOf_append_switch hds] at hm
    rcases hm with hm | hm
    · obtain ⟨hc0, hps, hout, hentry⟩ := h2 dv c ps hm
      refine ⟨hc0, hps, ?_, ?_⟩
      · intro k hk
        rw [mem_declsOf_append_switch hds] at hk
        rcases hk with hk | hk
        · exact hout k hk
        · cases hk
      · intro l hl
        rw [mem_declsOf_append_switch hds] at hl
        rcases hl with hl | hl
        · exact hentry l hl
        · cases hl
    · cases hm
  · intro dv₁ c₁ ps₁ dv₂ c₂ ps₂ hm1 hm2 hne ha1 ha2
    rw [mem_declsOf_append_switch hds] at hm1 hm2
    rcases hm1 with hm1 | hm1 <;> rcases hm2 with hm2 | hm2
    · exact h3 dv₁ c₁ ps₁ dv₂ c₂ ps₂ hm1 hm2 hne ha1 ha2
    · cases hm2
    · cases hm1
    · cases hm1
  · intro dv c ps hm hcase
    rw [mem_declsOf_append_switch hds] at hm
    rcases hm with hm | hm
    · exact h4 dv c ps hm hcase
    · cases hm
  · intro dv c ps hm
    rw [mem_declsOf_append_switch hds] at hm
    rcases hm with hm | hm
    · exact h5 dv c ps hm
    · cases hm
  · intro b hm
    rw [mem_declsOf_append_switch hds] at hm
    rcases hm with hm | hm
    · exact h6 b hm
    · cases hm
  · intro c₁ l c₂ hm1 hm2
    rw [mem_declsOf_append_switch hds] at hm1 hm2
    rcases hm1 with hm1 | hm1 <;> rcases hm2 with hm2 | hm2
    · exact h7 c₁ l c₂ hm1 hm2
    · cases hm2
    · cases hm1
    · cases hm1
  · intro k hm
    rw [mem_declsOf_append_switch hds] at hm
    rcases hm with hm | hm
    · exact h8 k hm
    · cases hm
  · intro c m p r hm
    rw [mem_declsOf_append_switch hds] at hm
    rcases hm with hm | hm
    · exact h9 c m p r hm
    · cases hm
  · intro q p r hm
    rw [mem_declsOf_append_switch hds] at hm
    rcases hm with hm | hm
    · exact h10 q p r hm
    · cases hm
  · intro q p r k hm
    rw [mem_declsOf_append_switch hds] at hm
    rcases hm with hm | hm
    · exact h11 q p r k hm
    · cases hm
  · intro d m hm
    rw [mem_declsOf_append_switch hds] at hm
    rcases hm with hm | hm
    · exact h12 d m hm
    · cases hm
  · intro as hm
    rw [mem_declsOf_append_switch hds] at hm
    rcases hm with hm | hm
    · obtain ⟨b, m, hdur, hmpos, hatoms⟩ := h13 as hm
      refine ⟨b, m, ?_, hmpos, hatoms⟩
      rw [mem_declsOf_append_switch hds]
      exact Or.inl hdur
    · cases hm
  · intro q ws hm
    rw [mem_declsOf_append_switch hds] at hm
    rcases hm with hm | hm
    · exact h14 q ws hm
    · cases hm
  · intro q p r g hm
    rw [mem_declsOf_append_switch hds] at hm
    rcases hm with hm | hm
    · obtain ⟨ws, hws⟩ := h15 q p r g hm
      refine ⟨ws, ?_⟩
      rw [mem_declsOf_append_switch hds]
      exact Or.inl hws
    · cases hm
  · intro q p r ws hm1 hm2
    rw [mem_declsOf_append_switch hds] at hm1 hm2
    rcases hm1 with hm1 | hm1
    · rcases hm2 with hm2 | hm2
      · exact h16 q p r ws hm1 hm2
      · cases hm2
    · cases hm1
  · intro c l k hm1 hm2
    rw [mem_declsOf_append_switch hds] at hm1 hm2
    rcases hm1 with hm1 | hm1
    · rcases hm2 with hm2 | hm2
      · exact h17 c l k hm1 hm2
      · cases hm2
    · cases hm1
  · intro c l hm
    rw [mem_declsOf_append_switch hds] at hm
    rcases hm with hm | hm
    · exact absurd rfl
        (hentry _ (List.mem_append_left _ ((mem_declsOf_rText hds).mp hm)) c l)
    · cases hm
  · intro m hm
    rw [mem_declsOf_append_switch hds] at hm
    rcases hm with hm | hm
    · exact h19 m hm
    · cases hm
  · intro i hm
    rw [mem_declsOf_append_switch hds] at hm
    rcases hm with hm | hm
    · exact h20 i hm
    · cases hm
  · intro m i hm1 hm2
    rw [mem_declsOf_append_switch hds] at hm1 hm2
    rcases hm1 with hm1 | hm1 <;> rcases hm2 with hm2 | hm2
    · exact h21 m i hm1 hm2
    · cases hm2
    · cases hm1
    · cases hm1
  · intro i j hm1 hm2
    rw [mem_declsOf_append_switch hds] at hm1 hm2
    rcases hm1 with hm1 | hm1 <;> rcases hm2 with hm2 | hm2
    · exact h22 i j hm1 hm2
    · cases hm2
    · cases hm1
    · cases hm1
  · intro c m hm
    rw [mem_declsOf_append_switch hds] at hm
    rcases hm with hm | hm
    · exact h23 c m hm
    · cases hm
  · intro d m hm
    rw [mem_declsOf_append_switch hds] at hm
    rcases hm with hm | hm
    · exact h24 d m hm
    · cases hm
  · intro l m hm
    rw [mem_declsOf_append_switch hds] at hm
    rcases hm with hm | hm
    · exact h25 l m hm
    · cases hm
  · intro c m hm
    rw [mem_declsOf_append_switch hds] at hm
    rcases hm with hm | hm
    · exact h26 c m hm
    · cases hm
  · intro c d hm
    rw [mem_declsOf_append_switch hds] at hm
    rcases hm with hm | hm
    · exact h27 c d hm
    · cases hm
  · intro c ch hm
    rw [mem_declsOf_append_switch hds] at hm
    rcases hm with hm | hm
    · exact h28 c ch hm
    · cases hm
  · intro d m hm
    rw [mem_declsOf_append_switch hds] at hm
    rcases hm with hm | hm
    · exact h29 d m hm
    · cases hm
  · intro q ws hm
    rw [mem_declsOf_append_switch hds] at hm
    rcases hm with hm | hm
    · exact h30 q ws hm
    · cases hm
  · intro c m p r hm
    rw [mem_declsOf_append_switch hds] at hm
    rcases hm with hm | hm
    · exact h31 c m p r hm
    · cases hm
  · intro c hm
    rw [mem_declsOf_append_switch hds] at hm
    rcases hm with hm | hm
    · exact h32 c hm
    · cases hm
  · intro c b hm
    rw [mem_declsOf_append_switch hds] at hm
    rcases hm with hm | hm
    · exact h33 c b hm
    · cases hm
  · intro q p r hm
    rw [mem_declsOf_append_switch hds] at hm
    rcases hm with hm | hm
    · exact h34 q p r hm
    · cases hm
  · intro q p r k hm
    rw [mem_declsOf_append_switch hds] at hm
    rcases hm with hm | hm
    · exact h35 q p r k hm
    · cases hm
  · intro ch ts hm
    rw [mem_declsOf_append_switch hds] at hm
    rcases hm with hm | hm
    · exact h36 ch ts hm
    · cases hm
  · intro d m hm
    rw [mem_declsOf_append_switch hds] at hm
    rcases hm with hm | hm
    · exact h37 d m hm
    · cases hm
  · intro dv c ps hm
    rw [mem_declsOf_append_switch hds] at hm
    rcases hm with hm | hm
    · exact h38 dv c ps hm
    · cases hm
  · intro b hm
    rw [mem_declsOf_append_switch hds] at hm
    rcases hm with hm | hm
    · exact h39 b hm
    · cases hm
  · intro ch q side ts hm
    rw [mem_declsOf_append_switch hds] at hm
    rcases hm with hm | hm
    · exact h40 ch q side ts hm
    · cases hm
  · intro c cs hm
    rw [mem_declsOf_append_switch hds] at hm
    rcases hm with hm | hm
    · exact h41 c cs hm
    · cases hm
  · intro c qs hm
    rw [mem_declsOf_append_switch hds] at hm
    rcases hm with hm | hm
    · exact h42 c qs hm
    · cases hm
  · intro k pt hm
    rw [mem_declsOf_append_switch hds] at hm
    rcases hm with hm | hm
    · exact h43 k pt hm
    · cases hm
  · intro m hm
    rw [mem_declsOf_append_switch hds] at hm
    rcases hm with hm | hm
    · exact h44 m hm
    · cases hm
  · intro q m hm
    rw [mem_declsOf_append_switch hds] at hm
    rcases hm with hm | hm
    · exact h45 q m hm
    · cases hm
  · intro b m hm
    rw [mem_declsOf_append_switch hds] at hm
    rcases hm with hm | hm
    · exact h46 b m hm
    · cases hm
  · intro as hm
    rw [mem_declsOf_append_switch hds] at hm
    rcases hm with hm | hm
    · exact h47 as hm
    · cases hm
  · intro c l hm
    rw [mem_declsOf_append_switch hds] at hm
    rcases hm with hm | hm
    · exact h48 c l hm
    · cases hm
  · intro d e hm
    rw [mem_declsOf_append_switch hds] at hm
    rcases hm with hm | hm
    · exact h49 d e hm
    · injection hm with hd he
      subst hd
      subst he
      exact ⟨hn, hn⟩
  · have htag : ([DeclLine.switch n n] : List DeclLine).filterMap DeclLine.key = [] := rfl
    rw [rText_declLines (printable_append_switch hds n), List.filterMap_append, htag,
      List.append_nil]
    rw [rText_declLines hds] at h50
    exact h50
  · intro q p r c k hdis hmout
    rw [mem_declsOf_append_switch hds] at hmout
    rw [labelOfText_append_switch hds n q]
    rcases hmout with hmout | hmout
    · rcases hdis with hdis | ⟨g, hg⟩
      · rw [mem_declsOf_append_switch hds] at hdis
        rcases hdis with hdis | hdis
        · exact h51 q p r c k (Or.inl hdis) hmout
        · cases hdis
      · rw [mem_declsOf_append_switch hds] at hg
        rcases hg with hg | hg
        · exact h51 q p r c k (Or.inr ⟨g, hg⟩) hmout
        · cases hg
    · cases hmout
  · intro q p r hdis
    rw [labelOfText_append_switch hds n q]
    rcases hdis with hdis | ⟨g, hg⟩
    · rw [mem_declsOf_append_switch hds] at hdis
      rcases hdis with hdis | hdis
      · exact h52 q p r (Or.inl hdis)
      · cases hdis
    · rw [mem_declsOf_append_switch hds] at hg
      rcases hg with hg | hg
      · exact h52 q p r (Or.inr ⟨g, hg⟩)
      · cases hg
  · intro c
    constructor <;> intro h
    · obtain ⟨cs, hcs⟩ := h
      rw [mem_declsOf_append_switch hds] at hcs
      rcases hcs with hcs | hcs
      · obtain ⟨qs, hqs⟩ := (h53 c).mp ⟨cs, hcs⟩
        refine ⟨qs, ?_⟩
        rw [mem_declsOf_append_switch hds]
        exact Or.inl hqs
      · cases hcs
    · obtain ⟨qs, hqs⟩ := h
      rw [mem_declsOf_append_switch hds] at hqs
      rcases hqs with hqs | hqs
      · obtain ⟨cs, hcs⟩ := (h53 c).mpr ⟨qs, hqs⟩
        refine ⟨cs, ?_⟩
        rw [mem_declsOf_append_switch hds]
        exact Or.inl hcs
      · cases hqs
  · exact rText_finalLine _

/-- The marked operation of an execution step. -/
theorem op_exec {tr : S.STrace} {img : S.SImage} {i : Nat} {s : S.SState} {k rip : Nat}
    {t : S.Thread} {o : S.SOp} (hi : tr[i]? = some (s, .exec k rip))
    (ht : s.threads k = some t) (hann : img.ann rip = some o) :
    tr.op img i = some (o.read t) := by
  simp only [S.STrace.op, hi, ht, hann, Option.bind_some, Option.map_some]

/-- The marked operation of a system call step. -/
theorem op_call {tr : S.STrace} {img : S.SImage} {i k n r : Nat} {args : List Nat}
    {ps : List S.Pending} {s : S.SState} {t : S.Thread} {o : S.SOp}
    (hi : tr[i]? = some (s, .call k n args r ps)) (ht : s.threads k = some t)
    (hann : img.ann t.rip = some o) : tr.op img i = some (o.read t) := by
  simp only [S.STrace.op, hi, ht, hann, Option.bind_some, Option.map_some]

/-- No marked operation at a step whose instruction carries no mark. -/
theorem op_eq_none_of_ann_none {tr : S.STrace} {img : S.SImage} {i k rip : Nat}
    {s : S.SState} (hi : tr[i]? = some (s, .exec k rip)) (hann : img.ann rip = none) :
    tr.op img i = none := by
  simp only [S.STrace.op, hi, hann, Option.bind_none]

/-- The address bound of a one-form image: its code lies below the template length. -/
theorem image_code_lt {M : CodeModel} {p : String} {T : List (S.SInstr × Option S.SOp)}
    (hforms : M.srules.forms p = [p]) (hT : M.srules.template p = T) :
    ∀ a, (∃ i, (M.simage p).code a = some i) → a < T.length := by
  intro a ⟨i, hi⟩
  rw [(image_code_of hforms hT a).1] at hi
  cases h : T[a]? with
  | none =>
    rw [h] at hi
    cases hi
  | some q =>
    exact (List.getElem?_eq_some_iff.mp h).1

/-- A trace with no outside step keeps the windows vacuously. -/
theorem outsideKeeps_none {tr : S.STrace} {img : S.SImage} {hw : S.SHw}
    (h : ∀ p ∈ tr, (∀ party a v, p.2 ≠ S.SEv.outside party a v) ∧
      ∀ party a, p.2 ≠ S.SEv.outsideRead party a) :
    S.OutsideKeeps tr img hw hw.confined := by
  constructor
  · intro i s party a v hi
    have hmem : (s, S.SEv.outside party a v) ∈ tr := List.mem_iff_getElem?.mpr ⟨i, hi⟩
    exact absurd rfl ((h _ hmem).1 party a v)
  · intro i s party a hi
    have hmem : (s, S.SEv.outsideRead party a) ∈ tr := List.mem_iff_getElem?.mpr ⟨i, hi⟩
    exact absurd rfl ((h _ hmem).2 party a)

/-- The start thread's registers all read `0`. -/
theorem start_reg (q : S.GReg) :
    (S.Thread.start S.genericOs.startRegs S.genericOs.startFlags).reg q = 0 := by
  show S.word (S.genericOs.startRegs q) = 0
  simp only [S.genericOs]
  exact word_zero

theorem thread_start_facts :
    (S.Thread.start S.genericOs.startRegs S.genericOs.startFlags).rip = 0 ∧
    (S.Thread.start S.genericOs.startRegs S.genericOs.startFlags).done = false ∧
    (S.Thread.start S.genericOs.startRegs S.genericOs.startFlags).blocked = false ∧
    (S.Thread.start S.genericOs.startRegs S.genericOs.startFlags).buf = [] ∧
    (S.Thread.start S.genericOs.startRegs S.genericOs.startFlags).entry = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The generic host keeps the contract of the empty-header refuter text. -/
theorem osOk_nil {M : CodeModel} : S.OsOk (M.scontract (rText [])) S.genericOs :=
  rText_osOk_generic print_nil no_os_nil no_durable_nil

/-- Hardware for the empty-header refuter text under a gadget of bounded length. -/
theorem hw_nil {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    {T : List (S.SInstr × Option S.SOp)} (hforms : M.srules.forms (rText []) = [rText []])
    (hT : M.srules.template (rText []) = T) (hN : T.length ≤ 2 ^ 32) :
    ∃ hw, M.hwOkS (rText []) hw ∧ hw.bufLimit = some 0 ∧ hw.crashes = false ∧
      hw.faults = false ∧ hw.cpuFaults = false ∧ hw.sampling = false := by
  obtain ⟨hw, hhw, hcrash, hfault, hbuf, hcpu, hsamp, -, -, -, -, -, -, -, -⟩ :=
    exists_hwOkS_rText (crashes := false) (faults := false) (rowsOfS_rText_nil hE)
      (fun i hi => by
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl))
      (fun c hc => by
        obtain ⟨i, hi, hm, -⟩ := hc
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> omega)
      (image_code_lt hforms hT) hN (fun _ => rfl)
  exact ⟨hw, hhw, hbuf, hcrash, hfault, hcpu, hsamp⟩

/-- The declarations of a switch-tagged empty-header refuter text are well formed. -/
theorem declsWellFormed_rText_switch {n : Nat} (hn : n < 2 ^ 64) :
    DeclsWellFormed (rText [DeclLine.switch n n]) :=
  declsWF_switch_append print_nil (no_entry_append_switch no_entry_nil n) hn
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
    {n : Nat} : M.rowsOfS (rText [DeclLine.switch n n]) = [7, 7, 3] := by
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

/-- Hardware for a refuter text whose selected rows are among `7`, `3`, `22`. -/
theorem hw_of_rows {M : CodeModel} {ds : List DeclLine} {rows : List Nat}
    (hrows : M.rowsOfS (rText ds) = rows)
    (hsub : ∀ i ∈ rows, i = 7 ∨ i = 3 ∨ i = 22)
    (hconf : ∀ c, ¬ ∃ i ∈ rows, i % 16 = 0 ∧ i / 16 = c)
    {T : List (S.SInstr × Option S.SOp)} (hforms : M.srules.forms (rText ds) = [rText ds])
    (hT : M.srules.template (rText ds) = T) (hN : T.length ≤ 2 ^ 32) :
    ∃ hw, M.hwOkS (rText ds) hw ∧ hw.bufLimit = some 0 ∧ hw.crashes = false ∧
      hw.faults = false ∧ hw.cpuFaults = false ∧ hw.sampling = false ∧
      hw.confined = (fun _ => false) := by
  obtain ⟨hw, hhw, hcrash, hfault, hbuf, hcpu, hsamp, -, -, -, -, -, hconf, -, -⟩ :=
    exists_hwOkS_rText (crashes := false) (faults := false) hrows hsub hconf
      (image_code_lt hforms hT) hN (fun _ => rfl)
  exact ⟨hw, hhw, hbuf, hcrash, hfault, hcpu, hsamp, hconf⟩

end Gabbro.Core.Goal.M1.RefS
