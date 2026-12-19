module

public import Core.Trusted.Proofs.K3.M1.TextOf

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The declarations of a printed header/body text, field by field: each field of
  `Decl.ofText` on the printed text is the fold the definition makes over the header
  list itself, since the text reads back to exactly that header.
-/

theorem durableOfText_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hds : ∀ d ∈ ds, DeclPrintable d) (hss : ∀ s ∈ ss, StmtTextOk s)
    (hne : ds.length + ss.length ≠ 0) :
    durableOfText (printTextOf ds ss) =
      ds.foldl (fun o d =>
        match d with
        | .durable b n => some (b, n)
        | _ => o) none := by
  simp only [durableOfText, declLines_printTextOf hds hss hne]
  rfl

theorem labelOfText_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hds : ∀ d ∈ ds, DeclPrintable d) (hss : ∀ s ∈ ss, StmtTextOk s)
    (hne : ds.length + ss.length ≠ 0) (q : Nat) :
    labelOfText (printTextOf ds ss) q =
      ds.foldl (fun n d =>
        match d with
        | .label q' m => if q' = q then m else n
        | _ => n) 0 := by
  simp only [labelOfText, declLines_printTextOf hds hss hne]
  rfl

theorem domainsOfText_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hds : ∀ d ∈ ds, DeclPrintable d) (hss : ∀ s ∈ ss, StmtTextOk s)
    (hne : ds.length + ss.length ≠ 0) (c : Ctx) :
    domainsOfText (printTextOf ds ss) c =
      ds.foldl (fun n d =>
        match d with
        | .domain c' m => if c' = c then m else n
        | _ => n) 0 := by
  simp only [domainsOfText, declLines_printTextOf hds hss hne]
  rfl

theorem rowsOfText_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hds : ∀ d ∈ ds, DeclPrintable d) (hss : ∀ s ∈ ss, StmtTextOk s)
    (hne : ds.length + ss.length ≠ 0) :
    rowsOfText (printTextOf ds ss) =
      (ds.filterMap fun d =>
        match d with
        | .row i => some i
        | .constTime n => some (32 * n + 6)
        | _ => none) ++ [29] ++
      (if ds.any (fun d =>
          match d with
          | .device .. => true
          | .outside .. => true
          | _ => false) then [30] else []) := by
  simp only [rowsOfText, declLines_printTextOf hds hss hne]
  rfl

theorem osOfText_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hds : ∀ d ∈ ds, DeclPrintable d) (hss : ∀ s ∈ ss, StmtTextOk s)
    (hne : ds.length + ss.length ≠ 0) :
    osOfText (printTextOf ds ss) =
      ds.foldl (fun b d =>
        match d with
        | .os n => n
        | _ => b) 0 := by
  simp only [osOfText, declLines_printTextOf hds hss hne]
  rfl

theorem deviceBaseOfText_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hds : ∀ d ∈ ds, DeclPrintable d) (hss : ∀ s ∈ ss, StmtTextOk s)
    (hne : ds.length + ss.length ≠ 0) :
    deviceBaseOfText (printTextOf ds ss) =
      ds.foldl (fun b d =>
        match d with
        | .deviceBase n => n
        | _ => b) (2 ^ 40) := by
  simp only [deviceBaseOfText, declLines_printTextOf hds hss hne]
  rfl

theorem devicesOfText_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hds : ∀ d ∈ ds, DeclPrintable d) (hss : ∀ s ∈ ss, StmtTextOk s)
    (hne : ds.length + ss.length ≠ 0) :
    devicesOfText (printTextOf ds ss) =
      ((ds.filterMap fun d =>
        match d with
        | .device dv c ps => some (dv, c, (paramsOf ps).normalize)
        | _ => none).foldl
        (fun acc x => if acc.any (fun y => y.2.1 == x.2.1) then acc else acc ++ [x]) []) := by
  simp only [devicesOfText, declLines_printTextOf hds hss hne]
  rfl

theorem decl_constDuration_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hds : ∀ d ∈ ds, DeclPrintable d) (hss : ∀ s ∈ ss, StmtTextOk s)
    (hne : ds.length + ss.length ≠ 0) :
    (Decl.ofText (printTextOf ds ss)).constDuration =
      ds.foldl (fun n d =>
        match d with
        | .constTime m => some m
        | _ => n) none := by
  simp only [Decl.ofText, declLines_printTextOf hds hss hne]
  rfl

theorem decl_budget_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hds : ∀ d ∈ ds, DeclPrintable d) (hss : ∀ s ∈ ss, StmtTextOk s)
    (hne : ds.length + ss.length ≠ 0) :
    (Decl.ofText (printTextOf ds ss)).budget = fun dom =>
      ds.foldl (fun o d =>
        match d with
        | .budget d' m => if d' = dom then some m else o
        | _ => o) none := by
  simp only [Decl.ofText, declLines_printTextOf hds hss hne]
  rfl

theorem decl_memLimit_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hds : ∀ d ∈ ds, DeclPrintable d) (hss : ∀ s ∈ ss, StmtTextOk s)
    (hne : ds.length + ss.length ≠ 0) :
    (Decl.ofText (printTextOf ds ss)).memLimit = fun dom =>
      ds.foldl (fun o d =>
        match d with
        | .memLimit d' m => if d' = dom then some m else o
        | _ => o) none := by
  simp only [Decl.ofText, declLines_printTextOf hds hss hne]
  rfl

theorem decl_holdLimit_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hds : ∀ d ∈ ds, DeclPrintable d) (hss : ∀ s ∈ ss, StmtTextOk s)
    (hne : ds.length + ss.length ≠ 0) :
    (Decl.ofText (printTextOf ds ss)).holdLimit = fun l =>
      ds.foldl (fun o d =>
        match d with
        | .holdLimit l' m => if l' = l then some m else o
        | _ => o) none := by
  simp only [Decl.ofText, declLines_printTextOf hds hss hne]
  rfl

theorem decl_recover_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hds : ∀ d ∈ ds, DeclPrintable d) (hss : ∀ s ∈ ss, StmtTextOk s)
    (hne : ds.length + ss.length ≠ 0) :
    (Decl.ofText (printTextOf ds ss)).recover = fun w =>
      ds.all fun d =>
        match d with
        | .recover as => as.any (·.eval (durableView
            (ds.foldl (fun o d =>
              match d with
              | .durable b n => some (b, n)
              | _ => o) none) w))
        | _ => true := by
  simp only [Decl.ofText, durableOfText, declLines_printTextOf hds hss hne]
  rfl

theorem decl_outside_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hds : ∀ d ∈ ds, DeclPrintable d) (hss : ∀ s ∈ ss, StmtTextOk s)
    (hne : ds.length + ss.length ≠ 0) :
    (Decl.ofText (printTextOf ds ss)).outside = fun c =>
      ds.any fun d =>
        match d with
        | .outside c' _ => c' == c
        | _ => false := by
  simp only [Decl.ofText, declLines_printTextOf hds hss hne]
  rfl

theorem decl_clearance_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hds : ∀ d ∈ ds, DeclPrintable d) (hss : ∀ s ∈ ss, StmtTextOk s)
    (hne : ds.length + ss.length ≠ 0) :
    (Decl.ofText (printTextOf ds ss)).clearance = fun c =>
      ds.foldl (fun n d =>
        match d with
        | .outside c' m => if c' = c then m else n
        | _ => n) 0 := by
  simp only [Decl.ofText, declLines_printTextOf hds hss hne]
  rfl

theorem decl_release_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hds : ∀ d ∈ ds, DeclPrintable d) (hss : ∀ s ∈ ss, StmtTextOk s)
    (hne : ds.length + ss.length ≠ 0) :
    (Decl.ofText (printTextOf ds ss)).release = fun c ch =>
      ds.any fun d =>
        match d with
        | .release c' ch' => c' == c && ch' == ch
        | _ => false := by
  simp only [Decl.ofText, declLines_printTextOf hds hss hne]
  rfl

theorem decl_level_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hds : ∀ d ∈ ds, DeclPrintable d) (hss : ∀ s ∈ ss, StmtTextOk s)
    (hne : ds.length + ss.length ≠ 0) :
    (Decl.ofText (printTextOf ds ss)).level = fun dom =>
      ds.foldl (fun n d =>
        match d with
        | .level d' m => if d' = dom then m else n
        | _ => n) 0 := by
  simp only [Decl.ofText, declLines_printTextOf hds hss hne]
  rfl

theorem decl_deterministic_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hds : ∀ d ∈ ds, DeclPrintable d) (hss : ∀ s ∈ ss, StmtTextOk s)
    (hne : ds.length + ss.length ≠ 0) :
    (Decl.ofText (printTextOf ds ss)).deterministic =
      ds.any fun d =>
        match d with
        | .deterministic => true
        | _ => false := by
  simp only [Decl.ofText, declLines_printTextOf hds hss hne]
  rfl

theorem decl_random_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hds : ∀ d ∈ ds, DeclPrintable d) (hss : ∀ s ∈ ss, StmtTextOk s)
    (hne : ds.length + ss.length ≠ 0) :
    (Decl.ofText (printTextOf ds ss)).random = fun q =>
      ds.foldl (fun o d =>
        match d with
        | .random q' ws => if q' = q then ws else o
        | _ => o) [] := by
  simp only [Decl.ofText, declLines_printTextOf hds hss hne]
  rfl

theorem decl_ends_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hds : ∀ d ∈ ds, DeclPrintable d) (hss : ∀ s ∈ ss, StmtTextOk s)
    (hne : ds.length + ss.length ≠ 0) :
    (Decl.ofText (printTextOf ds ss)).ends =
      ds.filterMap fun d =>
        match d with
        | .ends c n p r => some (c, n, p, r)
        | _ => none := by
  simp only [Decl.ofText, declLines_printTextOf hds hss hne]
  rfl

theorem decl_terminates_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hds : ∀ d ∈ ds, DeclPrintable d) (hss : ∀ s ∈ ss, StmtTextOk s)
    (hne : ds.length + ss.length ≠ 0) :
    (Decl.ofText (printTextOf ds ss)).terminates = fun c =>
      ds.any fun d =>
        match d with
        | .terminates c' => c' == c
        | _ => false := by
  simp only [Decl.ofText, declLines_printTextOf hds hss hne]
  rfl

theorem decl_expected_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hds : ∀ d ∈ ds, DeclPrintable d) (hss : ∀ s ∈ ss, StmtTextOk s)
    (hne : ds.length + ss.length ≠ 0) :
    (Decl.ofText (printTextOf ds ss)).expected = fun c =>
      ds.foldl (fun o d =>
        match d with
        | .expected c' b => if c' = c then some b else o
        | _ => o) none := by
  simp only [Decl.ofText, declLines_printTextOf hds hss hne]
  rfl

theorem decl_privacy_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hds : ∀ d ∈ ds, DeclPrintable d) (hss : ∀ s ∈ ss, StmtTextOk s)
    (hne : ds.length + ss.length ≠ 0) :
    (Decl.ofText (printTextOf ds ss)).privacy = fun q =>
      ds.foldl (fun o d =>
        match d with
        | .privacy q' p r => if q' = q then some (p, r) else o
        | _ => o) none := by
  simp only [Decl.ofText, declLines_printTextOf hds hss hne]
  rfl

theorem decl_guess_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hds : ∀ d ∈ ds, DeclPrintable d) (hss : ∀ s ∈ ss, StmtTextOk s)
    (hne : ds.length + ss.length ≠ 0) :
    (Decl.ofText (printTextOf ds ss)).guess = fun q =>
      ds.foldl (fun o d =>
        match d with
        | .guess q' p r k => if q' = q then some (p, r, k) else o
        | _ => o) none := by
  simp only [Decl.ofText, declLines_printTextOf hds hss hne]
  rfl

theorem decl_protocol_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hds : ∀ d ∈ ds, DeclPrintable d) (hss : ∀ s ∈ ss, StmtTextOk s)
    (hne : ds.length + ss.length ≠ 0) :
    (Decl.ofText (printTextOf ds ss)).protocol = fun ch =>
      ds.foldl (fun o d =>
        match d with
        | .protocol ch' ts => if ch' = ch then some ts else o
        | _ => o) none := by
  simp only [Decl.ofText, declLines_printTextOf hds hss hne]
  rfl

theorem decl_share_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hds : ∀ d ∈ ds, DeclPrintable d) (hss : ∀ s ∈ ss, StmtTextOk s)
    (hne : ds.length + ss.length ≠ 0) :
    (Decl.ofText (printTextOf ds ss)).share = fun dom =>
      ds.foldl (fun o d =>
        match d with
        | .share d' n => if d' = dom then some n else o
        | _ => o) none := by
  simp only [Decl.ofText, declLines_printTextOf hds hss hne]
  rfl

theorem decl_reach_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hds : ∀ d ∈ ds, DeclPrintable d) (hss : ∀ s ∈ ss, StmtTextOk s)
    (hne : ds.length + ss.length ≠ 0) :
    (Decl.ofText (printTextOf ds ss)).reach = fun c =>
      if ds.any (fun d =>
          match d with
          | .sends c' _ => c' == c
          | .asks c' _ => c' == c
          | _ => false)
        then some (ds.foldl (fun o d =>
              match d with
              | .sends c' chs => if c' = c then chs else o
              | _ => o) [],
            ds.foldl (fun o d =>
              match d with
              | .asks c' qs => if c' = c then qs else o
              | _ => o) [])
        else none := by
  simp only [Decl.ofText, declLines_printTextOf hds hss hne]
  rfl

theorem decl_faults_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hds : ∀ d ∈ ds, DeclPrintable d) (hss : ∀ s ∈ ss, StmtTextOk s)
    (hne : ds.length + ss.length ≠ 0) :
    (Decl.ofText (printTextOf ds ss)).faults =
      ds.foldl (fun o d =>
        match d with
        | .faults n p => some (n, p)
        | _ => o) none := by
  simp only [Decl.ofText, declLines_printTextOf hds hss hne]
  rfl

theorem decl_qlabel_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hds : ∀ d ∈ ds, DeclPrintable d) (hss : ∀ s ∈ ss, StmtTextOk s)
    (hne : ds.length + ss.length ≠ 0) :
    ∀ q, (Decl.ofText (printTextOf ds ss)).qlabel q =
      ds.foldl (fun n d =>
        match d with
        | .label q' m => if q' = q then m else n
        | _ => n) 0 := by
  intro q
  simp only [Decl.ofText, labelOfText, declLines_printTextOf hds hss hne]
  rfl

theorem decl_switches_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hds : ∀ d ∈ ds, DeclPrintable d) (hss : ∀ s ∈ ss, StmtTextOk s)
    (hne : ds.length + ss.length ≠ 0) :
    (Decl.ofText (printTextOf ds ss)).switches = fun d e =>
      decide (d = e) || ds.any fun l =>
        match l with
        | .switch d' e' => d' == d && e' == e
        | _ => false := by
  simp only [Decl.ofText, declLines_printTextOf hds hss hne]
  rfl

theorem decl_session_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hds : ∀ d ∈ ds, DeclPrintable d) (hss : ∀ s ∈ ss, StmtTextOk s)
    (hne : ds.length + ss.length ≠ 0) :
    (Decl.ofText (printTextOf ds ss)).session = fun ch =>
      ds.foldl (fun o d =>
        match d with
        | .session ch' q side ts => if ch' = ch then some (q, side, ts) else o
        | _ => o) none := by
  simp only [Decl.ofText, declLines_printTextOf hds hss hne]
  rfl

theorem decl_device_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hds : ∀ d ∈ ds, DeclPrintable d) (hss : ∀ s ∈ ss, StmtTextOk s)
    (hne : ds.length + ss.length ≠ 0) :
    (Decl.ofText (printTextOf ds ss)).device = fun c =>
      ds.any fun l =>
        match l with
        | .device _ c' _ => c' == c
        | _ => false := by
  simp only [Decl.ofText, declLines_printTextOf hds hss hne]
  rfl

end Gabbro.Core.Goal.M1
