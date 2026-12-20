module

public import Core.Trusted.Proofs.K3.M1.DeclOf
public import Core.Trusted.Proofs.K3.M1.StmtOk
public import Core.Trusted.Proofs.K3.TextCode
public import Core.Trusted.Proofs.Platform.Hardware
public import Core.Trusted.Goal.StatementNonVacuous
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Common ground for the named refuters (NV:240-345): a hardware choice satisfying the
  catalogue rows the refuter texts select, the code facts of a printed header/body text
  under an arbitrary model pinned to the trusted elaboration, and the well-formedness of
  a printed header/body text from hypotheses over its header list and body list.
-/

/-- A hardware choice whose platform duties hold, fault-free, with constant duration and
    touch, satisfying rows `3, 5, 7, 10, 12, 15`. -/
theorem refHwExists : ∃ h : Hw, h.PlatformOk ∧ h.faults = false ∧ h.cpuFaults = false ∧
    h.crashes = false ∧ h.blindHost = false ∧ h.pageWords = 512 ∧ h.specWindow = 0 ∧
    h.storeBypass = false ∧ h.bufferSampling = false ∧ h.specBarrier = true ∧
    h.specFollowsCode = true ∧ h.dur = (fun _ _ _ => 1) ∧ h.touch = (fun _ _ _ => 0) ∧
    h.wall = (fun tl => tl.foldl (fun acc p => acc + p.2) 0) ∧
    h.timingCell = (fun _ => 0) ∧
    ∀ i ∈ ([3, 5, 7, 10, 12, 15, 18, 19, 20, 24, 27] : List Nat), (catalogue i).holds h := by
  obtain ⟨h0, hh0⟩ := Hw.CryptoOk_erfuellbar
  set h : Hw := { h0 with
    pageWords := 512, dur := fun _ _ _ => 1, touch := fun _ _ _ => 0,
    wall := fun tl => tl.foldl (fun acc p => acc + p.2) 0, storeBypass := false,
    bufferSampling := false, specBarrier := true, specFollowsCode := true,
    cpuFaults := false, faults := false, crashes := false, dmaCoherent := true,
    iommuFlushOnRevoke := true, persistAtomic8 := true, blindHost := false,
    timingCell := fun _ => 0, specWindow := 0, imageIntact := true, fair := true, fairBound := 1,
    authenticLink := true, noUndeclaredAccess := true, noRestore := true } with hhdef
  refine ⟨h, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · refine ⟨hh0, ⟨9, by decide, rfl⟩, fun _ _ _ => Nat.zero_lt_one, rfl, ?_⟩
    intro tl x
    show tl.foldl (fun acc p => acc + p.2) 0 + x.2 ≤ (tl ++ [x]).foldl (fun acc p => acc + p.2) 0
    rw [List.foldl_append]
    exact Nat.le_refl _
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rfl
    · refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl,
        fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl, rfl⟩
    · exact rfl
    · exact rfl
    · exact rfl
    · exact rfl
    · exact rfl
    · exact ⟨rfl, Nat.zero_lt_one⟩
    · exact rfl
    · exact rfl
    · exact rfl

/-- Overwriting the fault, crash, atomicity, confinement and blind-host fields of a
    hardware choice keeps its platform duties. -/
theorem platformOk_with {h : Hw} (hp : h.PlatformOk) (f cf cr mc bh : Bool)
    (conf : Ctx → Bool) :
    ({ h with faults := f, cpuFaults := cf, crashes := cr, mca := mc, blindHost := bh, confined := conf }).PlatformOk := by
  obtain ⟨hc, hpage, hdur, hwall0, hwall⟩ := hp
  exact ⟨hc, hpage, hdur, hwall0, hwall⟩

/-- The code of a printed text under a pinned model, with no declared devices, is its
    elaboration. -/
theorem code_eq_elaborate {M : CodeModel} (hE : M.elaborate = elaborateText)
    {ds : List DeclLine} {ss : List Stmt}
    (hdev : devicesOfText (printTextOf ds ss) = []) :
    M.code (printTextOf ds ss) = elaborateText (printTextOf ds ss) := by
  simp only [CodeModel.code, hE, hdev, Gabbro.Core.LibAB.withDevices]

/-- No instruction of a printed header/body text stands at or past its last line. -/
theorem elaborateText_instr_none_ge {ds : List DeclLine} {ss : List Stmt}
    (hss : ∀ s ∈ ss, StmtTextOk s) (hne : ds.length + ss.length ≠ 0) {pc : Nat}
    (hpc : ds.length + ss.length ≤ pc) :
    (elaborateText (printTextOf ds ss)).instr pc = none := by
  have hr : (List.range (ds.length + ss.length))[pc]? = none :=
    List.getElem?_eq_none_iff.mpr (by simp only [List.length_range]; exact hpc)
  simp only [elaborateText, placed_printTextOf hss hne, List.getElem?_map, hr,
    Option.map_none, Option.bind_none]

/-- Every instruction of a printed header/body text is the elaboration of one of its
    body forms, at that form's line. -/
theorem elaborateText_instr_cases {ds : List DeclLine} {ss : List Stmt}
    (hss : ∀ s ∈ ss, StmtTextOk s) (hne : ds.length + ss.length ≠ 0) {pc : Nat}
    {i : Instr} (hi : (elaborateText (printTextOf ds ss)).instr pc = some i) :
    ∃ j s, j < ss.length ∧ pc = ds.length + j ∧ ss[j]? = some s ∧
      i = elaborateStmt (namedRegs (printTextOf ds ss)) s := by
  by_cases hhead : pc < ds.length
  · rw [elaborateText_printTextOf_instr_header hss hne hhead] at hi
    cases hi
  · by_cases hge : ds.length + ss.length ≤ pc
    · rw [elaborateText_instr_none_ge hss hne hge] at hi
      cases hi
    · have hj : pc - ds.length < ss.length := by omega
      obtain ⟨s, hs⟩ : ∃ s, ss[pc - ds.length]? = some s := ⟨ss[pc - ds.length], List.getElem?_eq_getElem hj⟩
      refine ⟨pc - ds.length, s, hj, by omega, hs, ?_⟩
      have h := elaborateText_printTextOf_instr hss hne hs
      rw [show ds.length + (pc - ds.length) = pc by omega] at h
      rw [h] at hi
      exact (Option.some.inj hi).symm

/-- The placed program of a printed header/body text has one fragment a line. -/
theorem placed_length_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hss : ∀ s ∈ ss, StmtTextOk s) (hne : ds.length + ss.length ≠ 0) :
    (placed (printTextOf ds ss)).length = ds.length + ss.length := by
  rw [placed_printTextOf hss hne, List.length_map, List.length_range]

/-- The declarations of a printed header/body text are well formed, given the
    declaration conditions over the header list itself and the body lines not declaring. -/
theorem declsWellFormed_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hds : ∀ d ∈ ds, DeclPrintable d) (hss : ∀ s ∈ ss, StmtTextOk s)
    (hne : ds.length + ss.length ≠ 0)
    (h2 : ∀ dv c ps, DeclLine.device dv c ps ∈ ds → c ≠ 0 ∧
      (deviceAsks dv = true → ps ≠ []) ∧ (∀ k, DeclLine.outside c k ∉ ds) ∧
      ∀ l, DeclLine.entry c l ∉ ds)
    (h3 : ∀ dv₁ c₁ ps₁ dv₂ c₂ ps₂, DeclLine.device dv₁ c₁ ps₁ ∈ ds →
      DeclLine.device dv₂ c₂ ps₂ ∈ ds → (dv₁ ≠ dv₂ ∨ c₁ ≠ c₂) →
      deviceAsks dv₁ = true → deviceAsks dv₂ = true →
      deviceQuestionsDisjoint ps₁ ps₂)
    (h4 : ∀ dv c ps, DeclLine.device dv c ps ∈ ds →
      (dv = .monitor ∨ dv = .rme ∨ dv = .worldGuard ∨ dv = .tdx) →
      (paramsOf ps).secureDom ≠ (paramsOf ps).normalDom)
    (h5 : ∀ dv c ps, DeclLine.device dv c ps ∈ ds →
      ps[1]? ≠ some 0 ∧ ps[6]? ≠ some 0 ∧ ps[7]? ≠ some 0 ∧ ps[10]? ≠ some 0)
    (h6 : ∀ b, DeclLine.deviceBase b ∈ ds → b ≠ 0)
    (h7 : ∀ c₁ l c₂, DeclLine.entry c₁ l ∈ ds → DeclLine.entry c₂ l ∈ ds → c₁ = c₂)
    (h8 : ∀ k, DeclLine.outside 0 k ∉ ds)
    (h9 : ∀ c n p r, DeclLine.ends c n p r ∈ ds → 0 < n ∧ 0 < r ∧ 0 < p ∧ p ≤ r)
    (h10 : ∀ q p r, DeclLine.privacy q p r ∈ ds → 0 < r ∧ r ≤ p)
    (h11 : ∀ q p r k, DeclLine.guess q p r k ∈ ds → 0 < r ∧ p < r ∧ 0 < k)
    (h12 : ∀ d n, DeclLine.share d n ∈ ds → 0 < n)
    (h13 : ∀ as, DeclLine.recover as ∈ ds →
      ∃ b n, DeclLine.durable b n ∈ ds ∧ 0 < n ∧ ∀ a ∈ as, a.inRegion b n)
    (h14 : ∀ q ws, DeclLine.random q ws ∈ ds → 0 < ws.sum ∧ ws.length ≤ 2 ^ 64)
    (h15 : ∀ q p r g, DeclLine.guess q p r g ∈ ds →
      ∃ ws, DeclLine.random q ws ∈ ds)
    (h16 : ∀ q p r ws, DeclLine.privacy q p r ∈ ds → DeclLine.random q ws ∉ ds)
    (h17 : ∀ c l k, DeclLine.entry c l ∈ ds → DeclLine.outside c k ∉ ds)
    (h18 : ∀ c l, DeclLine.entry c l ∈ ds →
      ds.length ≤ l ∧ l < ds.length + ss.length)
    (h19 : ∀ n, DeclLine.constTime n ∈ ds → 0 < n ∧ n < 2 ^ 64)
    (h20 : ∀ i, DeclLine.row i ∈ ds → i < 2 ^ 64 ∧ i % 32 ≤ 20 ∧
      ((i % 32 = 4 ∨ i % 32 = 6) → 0 < i / 32))
    (h21 : ∀ n i, DeclLine.constTime n ∈ ds → DeclLine.row i ∈ ds →
      (i % 32 = 6 → i / 32 = n) ∧ (i % 32 = 4 → n ≤ i / 32))
    (h22 : ∀ i j, DeclLine.row i ∈ ds → DeclLine.row j ∈ ds →
      (i % 32 = 6 → j % 32 = 6 → i / 32 = j / 32) ∧
      (i % 32 = 6 → j % 32 = 4 → i / 32 ≤ j / 32))
    (h23 : ∀ c n, DeclLine.budget c n ∈ ds → c < 2 ^ 64 ∧ n < 2 ^ 64)
    (h24 : ∀ d n, DeclLine.memLimit d n ∈ ds → d < 2 ^ 64 ∧ n < 2 ^ 64)
    (h25 : ∀ l n, DeclLine.holdLimit l n ∈ ds → l < 2 ^ 64 ∧ n < 2 ^ 64)
    (h26 : ∀ c n, DeclLine.outside c n ∈ ds → c < 2 ^ 64 ∧ n < 2 ^ 64)
    (h27 : ∀ c d, DeclLine.domain c d ∈ ds → c < 2 ^ 64 ∧ d < 2 ^ 64)
    (h28 : ∀ c ch, DeclLine.release c ch ∈ ds → c < 2 ^ 64 ∧ ch < 2 ^ 64)
    (h29 : ∀ d n, DeclLine.level d n ∈ ds → d < 2 ^ 64 ∧ n < 2 ^ 64)
    (h30 : ∀ q ws, DeclLine.random q ws ∈ ds → q < 2 ^ 64 ∧ ∀ w ∈ ws, w < 2 ^ 64)
    (h31 : ∀ c n p r, DeclLine.ends c n p r ∈ ds → c < 2 ^ 64 ∧ n < 2 ^ 64 ∧ r < 2 ^ 64)
    (h32 : ∀ c, DeclLine.terminates c ∈ ds → c < 2 ^ 64)
    (h33 : ∀ c b, DeclLine.expected c b ∈ ds → c < 2 ^ 64 ∧ b < 2 ^ 64)
    (h34 : ∀ q p r, DeclLine.privacy q p r ∈ ds → q < 2 ^ 64 ∧ p < 2 ^ 64 ∧ r < 2 ^ 64)
    (h35 : ∀ q p r k, DeclLine.guess q p r k ∈ ds →
      q < 2 ^ 64 ∧ r < 2 ^ 64 ∧ k < 2 ^ 64)
    (h36 : ∀ ch ts, DeclLine.protocol ch ts ∈ ds → ch < 2 ^ 64 ∧
      ∀ t ∈ ts, t.1 < 2 ^ 64 ∧ t.2.1 < 2 ^ 64 ∧ t.2.2 < 2 ^ 64)
    (h37 : ∀ d n, DeclLine.share d n ∈ ds → d < 2 ^ 64 ∧ n < 2 ^ 64)
    (h38 : ∀ dv c ps, DeclLine.device dv c ps ∈ ds →
      c < 2 ^ 64 ∧ ∀ x ∈ ps, x < 2 ^ 64)
    (h39 : ∀ b, DeclLine.deviceBase b ∈ ds → b < 2 ^ 64)
    (h40 : ∀ ch q side ts, DeclLine.session ch q side ts ∈ ds → ch < 2 ^ 64 ∧ q < 2 ^ 64 ∧
      ∀ t ∈ ts, t.1 < 2 ^ 64 ∧ t.2.2.1 < 2 ^ 64 ∧ t.2.2.2 < 2 ^ 64)
    (h41 : ∀ c cs, DeclLine.sends c cs ∈ ds → c < 2 ^ 64 ∧ ∀ ch ∈ cs, ch < 2 ^ 64)
    (h42 : ∀ c qs, DeclLine.asks c qs ∈ ds → c < 2 ^ 64 ∧ ∀ q ∈ qs, q < 2 ^ 64)
    (h43 : ∀ k pt, DeclLine.faults k pt ∈ ds →
      k < 2 ^ 64 ∧ ∀ o, pt = some o → o < 2 ^ 64)
    (h44 : ∀ n, DeclLine.os n ∈ ds → n < 2 ^ 64)
    (h45 : ∀ q n, DeclLine.label q n ∈ ds → q < 2 ^ 64 ∧ n < 2 ^ 64)
    (h46 : ∀ b n, DeclLine.durable b n ∈ ds → b < 2 ^ 64 ∧ n < 2 ^ 64 ∧ b + n ≤ 2 ^ 64)
    (h47 : ∀ as, DeclLine.recover as ∈ ds → ∀ a ∈ as, match a with
      | .eq l n => l < 2 ^ 64 ∧ n < 2 ^ 64
      | .ne l n => l < 2 ^ 64 ∧ n < 2 ^ 64
      | .le l l' => l < 2 ^ 64 ∧ l' < 2 ^ 64)
    (h48 : ∀ c l, DeclLine.entry c l ∈ ds → c < 2 ^ 64 ∧ l < 2 ^ 64)
    (h49 : ∀ d e, DeclLine.switch d e ∈ ds → d < 2 ^ 64 ∧ e < 2 ^ 64)
    (h50 : (ds.filterMap DeclLine.key).Nodup)
    (h51 : ∀ q p r c k, (DeclLine.privacy q p r ∈ ds ∨
        ∃ g, DeclLine.guess q p r g ∈ ds) → DeclLine.outside c k ∈ ds →
      ¬ Flows (labelOfText (printTextOf ds ss) q) k)
    (h52 : ∀ q p r, (DeclLine.privacy q p r ∈ ds ∨
        ∃ g, DeclLine.guess q p r g ∈ ds) →
      ¬ Flows (labelOfText (printTextOf ds ss) q) 0)
    (h53 : ∀ c, (∃ cs, DeclLine.sends c cs ∈ ds) ↔ ∃ qs, DeclLine.asks c qs ∈ ds)
    (h54 : ∀ s ∈ ss, declareLine (joinWords (printStmt s)) = false) :
    DeclsWellFormed (printTextOf ds ss) := by
  have hof : declsOf (printTextOf ds ss) = ds.map some :=
    declsOf_printTextOf hds hss hne
  have hmem : ∀ {d : DeclLine}, some d ∈ declsOf (printTextOf ds ss) → d ∈ ds := by
    intro d hd
    rw [hof] at hd
    obtain ⟨d', hd', hdd⟩ := List.mem_map.mp hd
    rw [Option.some.injEq] at hdd
    exact hdd ▸ hd'
  have hmem' : ∀ {d : DeclLine}, d ∈ ds → some d ∈ declsOf (printTextOf ds ss) := by
    intro d hd
    rw [hof]
    exact List.mem_map.mpr ⟨d, hd, rfl⟩
  refine ⟨fun d hd => by
      rw [hof] at hd
      obtain ⟨d', -, rfl⟩ := List.mem_map.mp hd
      rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro dv c ps h
    obtain ⟨h1, h2a, h3a, h4a⟩ := h2 dv c ps (hmem h)
    exact ⟨h1, h2a, fun k hk => h3a k (hmem hk), fun l hl => h4a l (hmem hl)⟩
  · intro dv₁ c₁ ps₁ dv₂ c₂ ps₂ h₁ h₂ hne h₁asks h₂asks
    exact h3 dv₁ c₁ ps₁ dv₂ c₂ ps₂ (hmem h₁) (hmem h₂) hne h₁asks h₂asks
  · intro dv c ps h hdv
    exact h4 dv c ps (hmem h) hdv
  · intro dv c ps h
    exact h5 dv c ps (hmem h)
  · intro b h
    exact h6 b (hmem h)
  · intro c₁ l c₂ h₁ h₂
    exact h7 c₁ l c₂ (hmem h₁) (hmem h₂)
  · intro k hk
    exact h8 k (hmem hk)
  · intro c n p r h
    exact h9 c n p r (hmem h)
  · intro q p r h
    exact h10 q p r (hmem h)
  · intro q p r k h
    exact h11 q p r k (hmem h)
  · intro d n h
    exact h12 d n (hmem h)
  · intro as h
    obtain ⟨b, n, hb, hn, hin⟩ := h13 as (hmem h)
    exact ⟨b, n, hmem' hb, hn, hin⟩
  · intro q ws h
    exact h14 q ws (hmem h)
  · intro q p r g h
    obtain ⟨ws, hws⟩ := h15 q p r g (hmem h)
    exact ⟨ws, hmem' hws⟩
  · intro q p r ws h hcontra
    exact h16 q p r ws (hmem h) (hmem hcontra)
  · intro c l k h hcontra
    exact h17 c l k (hmem h) (hmem hcontra)
  · intro c l h
    have hlen := h18 c l (hmem h)
    have hhl : ((splitCharsAll (· == '\n') (stripText 0 (printTextOf ds ss).toList)).takeWhile
        headerLine).length = ds.length :=
      headerLen_printTextOf hss hne
    have htot : (splitCharsAll (· == '\n') (stripText 0 (printTextOf ds ss).toList)).length =
        ds.length + ss.length := by
      have h2 : (rawLines (printTextOf ds ss)).length = ds.length + ss.length := by
        rw [rawLines_printTextOf hss hne, List.length_append, List.length_map,
          List.length_map]
      exact h2
    rw [hhl, htot]
    exact hlen
  · intro n h
    exact h19 n (hmem h)
  · intro i h
    obtain ⟨h1, h2, h3⟩ := h20 i (hmem h)
    refine ⟨h1, ?_, h3⟩
    interval_cases h : i % 32 <;> decide
  · intro n i h₁ h₂
    exact h21 n i (hmem h₁) (hmem h₂)
  · intro i j h₁ h₂
    exact h22 i j (hmem h₁) (hmem h₂)
  · intro c n h
    exact h23 c n (hmem h)
  · intro d n h
    exact h24 d n (hmem h)
  · intro l n h
    exact h25 l n (hmem h)
  · intro c n h
    exact h26 c n (hmem h)
  · intro c d h
    exact h27 c d (hmem h)
  · intro c ch h
    exact h28 c ch (hmem h)
  · intro d n h
    exact h29 d n (hmem h)
  · intro q ws h
    exact h30 q ws (hmem h)
  · intro c n p r h
    exact h31 c n p r (hmem h)
  · intro c h
    exact h32 c (hmem h)
  · intro c b h
    exact h33 c b (hmem h)
  · intro q p r h
    exact h34 q p r (hmem h)
  · intro q p r k h
    exact h35 q p r k (hmem h)
  · intro ch ts h
    exact h36 ch ts (hmem h)
  · intro d n h
    exact h37 d n (hmem h)
  · intro dv c ps h
    exact h38 dv c ps (hmem h)
  · intro b h
    exact h39 b (hmem h)
  · intro ch q side ts h
    exact h40 ch q side ts (hmem h)
  · intro c cs h
    exact h41 c cs (hmem h)
  · intro c qs h
    exact h42 c qs (hmem h)
  · intro k pt h
    exact h43 k pt (hmem h)
  · intro n h
    exact h44 n (hmem h)
  · intro q n h
    exact h45 q n (hmem h)
  · intro b n h
    exact h46 b n (hmem h)
  · intro as h
    exact h47 as (hmem h)
  · intro c l h
    exact h48 c l (hmem h)
  · intro d e h
    exact h49 d e (hmem h)
  · rw [declLines_printTextOf hds hss hne]
    exact h50
  · intro q p r c k hpriv hout
    have hpriv' : DeclLine.privacy q p r ∈ ds ∨ ∃ g, DeclLine.guess q p r g ∈ ds := by
      rcases hpriv with h | ⟨g, hg⟩
      · exact Or.inl (hmem h)
      · exact Or.inr ⟨g, hmem hg⟩
    exact h51 q p r c k hpriv' (hmem hout)
  · intro q p r hpriv
    have hpriv' : DeclLine.privacy q p r ∈ ds ∨ ∃ g, DeclLine.guess q p r g ∈ ds := by
      rcases hpriv with h | ⟨g, hg⟩
      · exact Or.inl (hmem h)
      · exact Or.inr ⟨g, hmem hg⟩
    exact h52 q p r hpriv'
  · intro c
    constructor
    · rintro ⟨cs, hcs⟩
      obtain ⟨qs, hqs⟩ := (h53 c).mp ⟨cs, hmem hcs⟩
      exact ⟨qs, hmem' hqs⟩
    · rintro ⟨qs, hqs⟩
      obtain ⟨cs, hcs⟩ := (h53 c).mpr ⟨qs, hmem hqs⟩
      exact ⟨cs, hmem' hcs⟩
  · intro line hl
    rw [splitLines_printTextOf hss hne, dropWhile_printTextOf_lines hss] at hl
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hl
    exact Or.inl (h54 s hs)

/-- A printed header/body text is well formed when its declarations are, its jump and
    branch targets land on body lines or at its end, its entries land on body lines, its
    last body line is a `stop` or a `jump` (so no fall-through runs onto the halt address), and
    no body line allocates without a failure channel (no plain `alloc`: `lineReads`
    refuses it). The last premise is `rfl` for a concrete body without one. -/
theorem wellFormedText_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hds : ∀ d ∈ ds, DeclPrintable d) (hss : ∀ s ∈ ss, StmtTextOk s)
    (hne : ds.length + ss.length ≠ 0)
    (hdecls : DeclsWellFormed (printTextOf ds ss))
    (hnoalloc : ss.all (fun s => match s with | .alloc .. => false | _ => true) = true)
    (htargets : ∀ t, (∃ s ∈ ss, s = .jump t ∨ ∃ r, s = .branch r t) →
      ds.length ≤ t ∧ t < ds.length + ss.length)
    (hentries : ∀ c l, DeclLine.entry c l ∈ ds →
      ds.length ≤ l ∧ l < ds.length + ss.length)
    (hlast : ss.getLast?.elim true (fun s => match s with
      | .stop => true | .jump _ => true | _ => false) = true := by rfl) :
    WellFormedText (printTextOf ds ss) := by
  have hstrip : (stripText? 0 (printTextOf ds ss).toList).isSome = true := by
    apply stripText?_zero_isSome
    have hlist : (printTextOf ds ss).toList =
        joinLines ((ds.map fun d => joinWords (printDeclWords d)) ++
          (ss.map fun s => joinWords (printStmt s))) := String.toList_ofList
    rw [hlist]
    exact no_bad_chars_joinLines_printTextOf hss
  have haddr : ∀ l, addrOfText (printTextOf ds ss) l = l :=
    addrOfText_printTextOf hss hne
  have hadrin : ∀ n, addrIn ((lineForms (printTextOf ds ss)).map
      (LineForm.size (namedRegs (printTextOf ds ss))
        (tempBase (printTextOf ds ss)))) n = n :=
    addrIn_ones (lineFormSizes_printTextOf_ones hss hne)
  have hplacedlen : (placed (printTextOf ds ss)).length = ds.length + ss.length :=
    placed_length_printTextOf hss hne
  have hreads_atom : ∀ (s : Stmt) (i : Nat), ds.length ≤ i →
      ss[i - ds.length]? = some s →
      lineReads (printTextOf ds ss) (lineForms (printTextOf ds ss))
        ((lineForms (printTextOf ds ss)).map
          (LineForm.size (namedRegs (printTextOf ds ss))
            (tempBase (printTextOf ds ss)))) i (.atom s) = true := by
    intro s i hlen hpos
    have hpos2 : i - ds.length < ss.length := (List.getElem?_eq_some_iff.mp hpos).1
    have hmem : s ∈ ss := List.mem_of_getElem? hpos
    have hplaced : ∀ j, ds.length ≤ j → j < ds.length + ss.length →
        ((placed (printTextOf ds ss))[j]?.bind Prod.fst).isSome = true := by
      intro j _ hj
      obtain ⟨s', hs'⟩ : ∃ s, ss[j - ds.length]? = some s :=
        ⟨ss[j - ds.length], List.getElem?_eq_getElem (by omega)⟩
      have hinstr := elaborateText_printTextOf_instr hss hne hs'
      rw [show ds.length + (j - ds.length) = j by omega] at hinstr
      simp only [elaborateText] at hinstr
      simp only [hinstr, Option.isSome_some]
    have hfall : i + 1 < ds.length + ss.length ∨ s = .stop ∨ ∃ t, s = .jump t := by
      by_cases hlt : i + 1 < ds.length + ss.length
      · exact Or.inl hlt
      · have hlast_eq : ss.getLast? = some s := by
          have h1 : ss.length - 1 = i - ds.length := by omega
          rw [List.getLast?_eq_getElem?, h1]
          exact hpos
        rw [hlast_eq] at hlast
        simp only [Option.elim_some] at hlast
        cases s with
        | stop => exact Or.inr (Or.inl rfl)
        | jump t => exact Or.inr (Or.inr ⟨t, rfl⟩)
        | _ => cases hlast
    cases s with
    | jump t =>
      have htgt := htargets t ⟨_, hmem, Or.inl rfl⟩
      dsimp only [lineReads, lineFragment, fragSuccsOkFrom, elaborateStmt, Stmt.relocate,
        Instr.succs, Option.elim]
      simp only [hadrin, List.all_cons, List.all_nil, Bool.and_true]
      exact hplaced t htgt.1 htgt.2
    | branch r t =>
      have htgt := htargets t ⟨_, hmem, Or.inr ⟨r, rfl⟩⟩
      have hlt : i + 1 < ds.length + ss.length := by
        rcases hfall with h | hstop | ⟨t', hjump⟩
        · exact h
        · cases hstop
        · cases hjump
      dsimp only [lineReads, lineFragment, fragSuccsOkFrom, elaborateStmt, Stmt.relocate,
        Instr.succs, Option.elim]
      simp only [hadrin, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      exact ⟨hplaced t htgt.1 htgt.2, hplaced (i + 1) (by omega) hlt⟩
    | alloc k sz lb kd pu ex =>
      have hall := List.all_eq_true.mp hnoalloc _ hmem
      exact Bool.noConfusion hall
    | stop => rfl
    | _ =>
      have hlt : i + 1 < ds.length + ss.length := by
        rcases hfall with h | h | ⟨t, h⟩
        · exact h
        · cases h
        · cases h
      dsimp only [lineReads, lineFragment, fragSuccsOkFrom, elaborateStmt, Stmt.relocate,
        Instr.succs, Option.elim]
      simp only [hadrin, List.all_cons, List.all_nil, Bool.and_true]
      exact hplaced (i + 1) (by omega) hlt
  have hreads : ∀ i f, (lineForms (printTextOf ds ss))[i]? = some f →
      i < headerLen (printTextOf ds ss) ∨
        lineReads (printTextOf ds ss) (lineForms (printTextOf ds ss))
          ((lineForms (printTextOf ds ss)).map
            (LineForm.size (namedRegs (printTextOf ds ss))
              (tempBase (printTextOf ds ss)))) i f = true := by
    intro i f hi
    rw [lineForms_printTextOf hss hne] at hi
    have hhl : headerLen (printTextOf ds ss) = ds.length :=
      headerLen_printTextOf hss hne
    by_cases hhead : i < ds.length
    · refine Or.inl ?_
      rw [hhl]
      exact hhead
    · have hi2 : i - ds.length < ss.length := by
        have hlen := (List.getElem?_eq_some_iff.mp hi).1
        simp only [List.length_append, List.length_map] at hlen
        omega
      have hi3 : ((ds.map fun _ => LineForm.bad) ++ (ss.map LineForm.atom))[i]? =
          some (.atom (ss[i - ds.length]?.getD .stop)) := by
        rw [List.getElem?_append_right (by simp only [List.length_map]; omega),
          List.getElem?_map]
        simp only [List.length_map, List.getElem?_eq_getElem hi2, Option.map_some,
          Option.getD_some]
      rw [hi3] at hi
      have hf : f = .atom (ss[i - ds.length]?.getD .stop) := (Option.some.inj hi).symm
      subst hf
      have hposi : ss[i - ds.length]? = some (ss[i - ds.length]?.getD .stop) := by
        rw [List.getElem?_eq_getElem hi2]
        simp only [Option.getD_some]
      exact Or.inr (hreads_atom _ i (by omega) hposi)
  refine ⟨hstrip, hdecls, hreads, ?_⟩
  intro c l hl
  rw [entriesOfText_printTextOf hds hss hne] at hl
  have hmem : DeclLine.entry c l ∈ ds := by
    have h := List.mem_filterMap.mp hl
    obtain ⟨d, hd, hdd⟩ := h
    cases d with
    | entry c' l' =>
      simp only [Option.some.injEq] at hdd
      obtain ⟨rfl, rfl⟩ := hdd
      exact hd
    | _ => simp only [] at hdd; cases hdd
  obtain ⟨hlo, hhi⟩ := hentries c l hmem
  have hj : l - ds.length < ss.length := by omega
  obtain ⟨s', hs'⟩ : ∃ s, ss[l - ds.length]? = some s := ⟨ss[l - ds.length], List.getElem?_eq_getElem hj⟩
  have hinstr := elaborateText_printTextOf_instr hss hne hs'
  rw [show ds.length + (l - ds.length) = l by omega] at hinstr
  simp only [elaborateText] at hinstr
  simp only [haddr, hinstr, Option.isSome_some]

end Gabbro.Core.Goal.M1.RefNamed
