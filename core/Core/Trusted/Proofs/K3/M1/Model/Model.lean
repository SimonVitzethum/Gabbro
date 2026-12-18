module

public import Core.Trusted.Proofs.K3.M1.Programs
public import Core.Trusted.Proofs.K3.M1.ProgramsB
public import Core.Trusted.Proofs.K3.M1.Programs2
public import Core.Trusted.Proofs.K3.M1.PBig.Big
public import Core.Trusted.Proofs.K3.M1.Conc.Session.SessionS
public import Core.Trusted.Proofs.K3.M1.Conc.Session2.SessionS2
public import Core.Trusted.Proofs.K3.Model

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The model `M1` (assignment K3-W16a): the nineteen texts of `L`, the rules `srules1`
  and the model itself, with the pinning, acceptance and split facts the already merged
  K3 theorems assume of a model. The template cases of `srules1` are the templates the
  merged S theorems assume (`p0Template` of `M0`, `Session.sessTemplate` of W5); every
  further case is one more line. The two entry programs split at their entry line: the
  first segment carries the joining newline, so the second segment begins at the entry
  line and the join of the segments is the whole text.
-/

/-- The nineteen program texts accepted by `M1`, in the order of the programme list. -/
def L : List String :=
  [p0, p_det, p_fault, p_share, p_secret, p_blind, p_inout, p_mem, p_big,
   p_spawnjoin, p_preempt, p_sessA, p_sessB, Session2.p_sessC, p_ends, p_term, p_priv,
   p_guess, p_out]

/-- The head segment of `p_spawnjoin`: header and body up to the entry line `8`, with
    the joining newline. -/
def spawnJoinSegHead : String := printTextOf pSpawnJoinD (pSpawnJoinS.take 7) ++ "\n"

/-- The tail segment of `p_spawnjoin`: the spawned context from the entry line on. -/
def spawnJoinSegTail : String := printTextOf [] (pSpawnJoinS.drop 7)

/-- The head segment of `p_preempt`: header and body up to the entry line `8`, with the
    joining newline. -/
def preemptSegHead : String := printTextOf pPreemptD (pPreemptS.take 7) ++ "\n"

/-- The tail segment of `p_preempt`: the spawned context from the entry line on. -/
def preemptSegTail : String := printTextOf [] (pPreemptS.drop 7)

/-- The rules of `M1`: every text is one form, except the two entry programs, which cut
    at their entry line; the template of a form is by text, the merged cases first and
    the exit fragment by default. -/
def srules1 : S.Rules where
  forms := fun p => if p = p_spawnjoin then [spawnJoinSegHead, spawnJoinSegTail]
    else if p = p_preempt then [preemptSegHead, preemptSegTail]
    else [p]
  template := fun f => if f = p0 then p0Template
    else if f = p_sessA then Session.sessTemplate
    else if f = p_sessB then Session.sessTemplate
    else if f = Session2.p_sessC then Session2.sessCTemplate
    else [(S.SInstr.movRI .rax 4, none), (S.SInstr.syscall, none)]

/-- The model `M1`: the trusted elaboration, the checker accepting exactly the texts of
    `L`, the trusted site map, and the rules `srules1`. -/
def M1 : CodeModel where
  elaborate := elaborateText
  accepts := fun p => decide (p ∈ L)
  siteOf := siteOfAddr
  srules := srules1

/-- `M1` accepts a text exactly when it is one of the nineteen texts. -/
theorem m1_accepts_iff : ∀ p, M1.accepts p = true ↔ p ∈ L := by
  intro p
  simp only [M1, decide_eq_true_eq]

/-- `M1` accepts every text of `L`. -/
theorem m1_accepts_of_mem {p : String} (hp : p ∈ L) : M1.accepts p = true :=
  (m1_accepts_iff p).mpr hp

/-- `M1` accepts `p0`, `p_det` and `p_fault`. -/
theorem m1_accepts_p0 : M1.accepts p0 = true :=
  m1_accepts_of_mem (by simp only [L, List.mem_cons, eq_self_iff_true, true_or])

/-- `M1` accepts `p_det`. -/
theorem m1_accepts_p_det : M1.accepts p_det = true :=
  m1_accepts_of_mem (by simp only [L, List.mem_cons, List.not_mem_nil, or_false,
    eq_self_iff_true, or_true, true_or])

/-- `M1` accepts `p_fault`. -/
theorem m1_accepts_p_fault : M1.accepts p_fault = true :=
  m1_accepts_of_mem (by simp only [L, List.mem_cons, List.not_mem_nil, or_false,
    eq_self_iff_true, or_true, true_or])

/-- `M1` accepts `p_share`. -/
theorem m1_accepts_p_share : M1.accepts p_share = true :=
  m1_accepts_of_mem (by simp only [L, List.mem_cons, List.not_mem_nil, or_false,
    eq_self_iff_true, or_true, true_or])

/-- `M1` accepts `p_secret`. -/
theorem m1_accepts_p_secret : M1.accepts p_secret = true :=
  m1_accepts_of_mem (by simp only [L, List.mem_cons, List.not_mem_nil, or_false,
    eq_self_iff_true, or_true, true_or])

/-- `M1` accepts `p_blind`. -/
theorem m1_accepts_p_blind : M1.accepts p_blind = true :=
  m1_accepts_of_mem (by simp only [L, List.mem_cons, List.not_mem_nil, or_false,
    eq_self_iff_true, or_true, true_or])

/-- `M1` accepts `p_inout`. -/
theorem m1_accepts_p_inout : M1.accepts p_inout = true :=
  m1_accepts_of_mem (by simp only [L, List.mem_cons, List.not_mem_nil, or_false,
    eq_self_iff_true, or_true, true_or])

/-- `M1` accepts `p_mem`. -/
theorem m1_accepts_p_mem : M1.accepts p_mem = true :=
  m1_accepts_of_mem (by simp only [L, List.mem_cons, List.not_mem_nil, or_false,
    eq_self_iff_true, or_true, true_or])

/-- `M1` accepts `p_big`. -/
theorem m1_accepts_p_big : M1.accepts p_big = true :=
  m1_accepts_of_mem (by simp only [L, List.mem_cons, List.not_mem_nil, or_false,
    eq_self_iff_true, or_true, true_or])

/-- `M1` accepts `p_spawnjoin`. -/
theorem m1_accepts_p_spawnjoin : M1.accepts p_spawnjoin = true :=
  m1_accepts_of_mem (by simp only [L, List.mem_cons, List.not_mem_nil, or_false,
    eq_self_iff_true, or_true, true_or])

/-- `M1` accepts `p_preempt`. -/
theorem m1_accepts_p_preempt : M1.accepts p_preempt = true :=
  m1_accepts_of_mem (by simp only [L, List.mem_cons, List.not_mem_nil, or_false,
    eq_self_iff_true, or_true, true_or])

/-- `M1` accepts `p_sessA`. -/
theorem m1_accepts_p_sessA : M1.accepts p_sessA = true :=
  m1_accepts_of_mem (by simp only [L, List.mem_cons, List.not_mem_nil, or_false,
    eq_self_iff_true, or_true, true_or])

/-- `M1` accepts `p_sessB`. -/
theorem m1_accepts_p_sessB : M1.accepts p_sessB = true :=
  m1_accepts_of_mem (by simp only [L, List.mem_cons, List.not_mem_nil, or_false,
    eq_self_iff_true, or_true, true_or])

/-- `M1` accepts `p_sessC`. -/
theorem m1_accepts_p_sessC : M1.accepts Session2.p_sessC = true :=
  m1_accepts_of_mem (by simp only [L, List.mem_cons, List.not_mem_nil, or_false,
    eq_self_iff_true, or_true, true_or])

/-- `M1` accepts `p_ends`. -/
theorem m1_accepts_p_ends : M1.accepts p_ends = true :=
  m1_accepts_of_mem (by simp only [L, List.mem_cons, List.not_mem_nil, or_false,
    eq_self_iff_true, or_true, true_or])

/-- `M1` accepts `p_term`. -/
theorem m1_accepts_p_term : M1.accepts p_term = true :=
  m1_accepts_of_mem (by simp only [L, List.mem_cons, List.not_mem_nil, or_false,
    eq_self_iff_true, or_true, true_or])

/-- `M1` accepts `p_priv`. -/
theorem m1_accepts_p_priv : M1.accepts p_priv = true :=
  m1_accepts_of_mem (by simp only [L, List.mem_cons, List.not_mem_nil, or_false,
    eq_self_iff_true, or_true, true_or])

/-- `M1` accepts `p_guess`. -/
theorem m1_accepts_p_guess : M1.accepts p_guess = true :=
  m1_accepts_of_mem (by simp only [L, List.mem_cons, List.not_mem_nil, or_false,
    eq_self_iff_true, or_true, true_or])

/-- `M1` accepts `p_out`. -/
theorem m1_accepts_p_out : M1.accepts p_out = true :=
  m1_accepts_of_mem (by simp only [L, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false, eq_self_iff_true, or_true, true_or])

/-- The elaboration pinning of `M1`: definitional. -/
theorem m1_elaborate_pin : ∀ p, M1.elaborate p = elaborateText p := fun _ => rfl

/-- The site-map pinning of `M1`: definitional. -/
theorem m1_site_pin : ∀ p pc, M1.siteOf p pc = siteOfAddr p pc := fun _ _ => rfl

/-- Joining printed lines over an appended nonempty list inserts the newline between
    the parts. -/
theorem joinLines_append_ne {A B : List (List Char)} (hA : A ≠ []) (hB : B ≠ []) :
    joinLines (A ++ B) = joinLines A ++ '\n' :: joinLines B := by
  induction A with
  | nil => exact absurd rfl hA
  | cons a A ih =>
    cases A with
    | nil =>
      cases B with
      | nil => exact absurd rfl hB
      | cons b B =>
        show a ++ '\n' :: joinLines (b :: B) = (a ++ []) ++ '\n' :: joinLines (b :: B)
        simp only [List.append_nil]
    | cons a' A =>
      have ih' := ih (List.cons_ne_nil _ _)
      cases B with
      | nil => exact absurd rfl hB
      | cons b B =>
        show a ++ '\n' :: joinLines ((a' :: A) ++ (b :: B)) =
            (a ++ '\n' :: joinLines (a' :: A)) ++ '\n' :: joinLines (b :: B)
        rw [ih']
        simp only [List.append_assoc]
        rfl

/-- A printed text over a body split at a nonempty tail is the head text, a newline,
    and the tail text. -/
theorem printTextOf_append_newline {ss ts : List Stmt} {dss : List DeclLine}
    (hne1 : dss.map (fun d => joinWords (printDeclWords d)) ++
        ss.map (fun s => joinWords (printStmt s)) ≠ [])
    (hts : ts ≠ []) :
    printTextOf dss ss ++ "\n" ++ printTextOf [] ts = printTextOf dss (ss ++ ts) := by
  apply String.toList_injective
  have hB : ts.map (fun s => joinWords (printStmt s)) ≠ [] := by
    cases ts with
    | nil => exact absurd rfl hts
    | cons t ts => exact List.cons_ne_nil _ _
  have h := joinLines_append_ne hne1 hB
  simp only [printTextOf, String.toList_append, String.toList_ofList,
    show ("\n" : String).toList = ['\n'] from rfl, List.map_append, List.map_nil,
    List.nil_append]
  rw [← List.append_assoc (dss.map fun d => joinWords (printDeclWords d))
    (ss.map fun s => joinWords (printStmt s)) (ts.map fun s => joinWords (printStmt s)),
    List.append_assoc (joinLines ((dss.map fun d => joinWords (printDeclWords d)) ++
        ss.map (fun s => joinWords (printStmt s)))) ['\n']
      (joinLines (ts.map fun s => joinWords (printStmt s)))]
  exact h.symm

/-- The segments of `p_spawnjoin` join to its text. -/
theorem spawnJoinSegs_join : String.join [spawnJoinSegHead, spawnJoinSegTail] = p_spawnjoin := by
  have hne1 : pSpawnJoinD.map (fun d => joinWords (printDeclWords d)) ++
        (pSpawnJoinS.take 7).map (fun s => joinWords (printStmt s)) ≠ [] :=
    List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _
  have hts : pSpawnJoinS.drop 7 ≠ [] := by
    have hlen : (pSpawnJoinS.drop 7).length = 3 := rfl
    intro hcontra
    rw [hcontra] at hlen
    simp only [List.length_nil] at hlen
    cases hlen
  have h := printTextOf_append_newline (ss := pSpawnJoinS.take 7)
    (ts := pSpawnJoinS.drop 7) hne1 hts
  rw [List.take_append_drop] at h
  have hjoin : String.join [spawnJoinSegHead, spawnJoinSegTail] =
      spawnJoinSegHead ++ spawnJoinSegTail := by
    rw [String.join_cons, String.join_cons, String.join_nil]
    exact congrArg (fun t => spawnJoinSegHead ++ t) (String.append_eq_left_iff.mpr rfl)
  show String.join [spawnJoinSegHead, spawnJoinSegTail] =
    printTextOf pSpawnJoinD pSpawnJoinS
  rw [hjoin, spawnJoinSegHead, spawnJoinSegTail, ← h, String.append_assoc]

/-- The segments of `p_preempt` join to its text. -/
theorem preemptSegs_join : String.join [preemptSegHead, preemptSegTail] = p_preempt := by
  have hne1 : pPreemptD.map (fun d => joinWords (printDeclWords d)) ++
        (pPreemptS.take 7).map (fun s => joinWords (printStmt s)) ≠ [] :=
    List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _
  have hts : pPreemptS.drop 7 ≠ [] := by
    have hlen : (pPreemptS.drop 7).length = 2 := rfl
    intro hcontra
    rw [hcontra] at hlen
    simp only [List.length_nil] at hlen
    cases hlen
  have h := printTextOf_append_newline (ss := pPreemptS.take 7)
    (ts := pPreemptS.drop 7) hne1 hts
  rw [List.take_append_drop] at h
  have hjoin : String.join [preemptSegHead, preemptSegTail] =
      preemptSegHead ++ preemptSegTail := by
    rw [String.join_cons, String.join_cons, String.join_nil]
    exact congrArg (fun t => preemptSegHead ++ t) (String.append_eq_left_iff.mpr rfl)
  show String.join [preemptSegHead, preemptSegTail] =
    printTextOf pPreemptD pPreemptS
  rw [hjoin, preemptSegHead, preemptSegTail, ← h, String.append_assoc]

/-- The split of `M1` is total: one form a text, two segments an entry program. -/
theorem srules1_splits : ∀ p, srules1.Splits p := by
  intro p
  by_cases h1 : p = p_spawnjoin
  · subst h1
    show String.join (srules1.forms p_spawnjoin) = p_spawnjoin
    have hf : srules1.forms p_spawnjoin = [spawnJoinSegHead, spawnJoinSegTail] := by
      simp only [srules1, eq_self_iff_true, ↓reduceIte]
    rw [hf]
    exact spawnJoinSegs_join
  · by_cases h2 : p = p_preempt
    · subst h2
      show String.join (srules1.forms p_preempt) = p_preempt
      have hf : srules1.forms p_preempt = [preemptSegHead, preemptSegTail] := by
        simp only [srules1, h1, ↓reduceIte]
      rw [hf]
      exact preemptSegs_join
    · show String.join (srules1.forms p) = p
      have hf : srules1.forms p = [p] := by
        simp only [srules1, h1, h2, ↓reduceIte]
      rw [hf, String.join_cons, String.join_nil]
      exact String.append_eq_left_iff.mpr rfl

/-- The `Splits` conjunct of `GabbroGoal` for `M1`. -/
theorem m1_splits : ∀ p, M1.srules.Splits p := srules1_splits

/-- The forms of `p_spawnjoin` under `srules1`: its two entry segments. -/
theorem srules1_forms_spawnjoin :
    srules1.forms p_spawnjoin = [spawnJoinSegHead, spawnJoinSegTail] := by
  simp only [srules1, eq_self_iff_true, ↓reduceIte]

/-- The forms of `p_preempt` under `srules1`: its two entry segments. -/
theorem srules1_forms_preempt_ne (h : p_preempt ≠ p_spawnjoin) :
    srules1.forms p_preempt = [preemptSegHead, preemptSegTail] := by
  simp only [srules1, h, ↓reduceIte, eq_self_iff_true]

/-- `p_sessA` is not `p0`: the headers differ. -/
theorem p_sessA_ne_p0 : p_sessA ≠ p0 := by
  intro h
  have hd := congrArg declLines h
  rw [pSessA_text.1, p0_declLines] at hd
  simp only [pSessAD, p0D, List.cons.injEq, reduceCtorEq, false_and] at hd

/-- `p_sessB` is not `p0`: the headers differ. -/
theorem p_sessB_ne_p0 : p_sessB ≠ p0 := by
  intro h
  have hd := congrArg declLines h
  rw [pSessB_text.1, p0_declLines] at hd
  simp only [pSessBD, p0D, List.cons.injEq, reduceCtorEq, false_and] at hd

/-- `p_sessB` is not `p_sessA`: the session sides differ. -/
theorem p_sessB_ne_p_sessA : p_sessB ≠ p_sessA := by
  intro h
  have hd := congrArg declLines h
  rw [pSessB_text.1, pSessA_text.1] at hd
  simp only [pSessBD, pSessAD, List.cons.injEq, DeclLine.session.injEq] at hd
  cases hd.1.2.2.1

/-- `p0` is neither entry program: the headers differ. -/
theorem p0_ne_spawnjoin : p0 ≠ p_spawnjoin := by
  intro h
  have hd := congrArg declLines h
  rw [p0_declLines, pSpawnJoin_text.1] at hd
  simp only [pSpawnJoinD, p0D, List.cons.injEq, reduceCtorEq, false_and] at hd

/-- `p0` is not `p_preempt`: the headers differ. -/
theorem p0_ne_preempt : p0 ≠ p_preempt := by
  intro h
  have hd := congrArg declLines h
  rw [p0_declLines, pPreempt_text.1] at hd
  simp only [pPreemptD, p0D, List.cons.injEq, reduceCtorEq, false_and] at hd

/-- `p_spawnjoin` is not `p_preempt`: the entry lines differ. -/
theorem p_spawnjoin_ne_p_preempt : p_spawnjoin ≠ p_preempt := by
  intro h
  have hd := congrArg declLines h
  rw [pSpawnJoin_text.1, pPreempt_text.1] at hd
  simp only [pSpawnJoinD, pPreemptD, List.cons.injEq, DeclLine.entry.injEq] at hd
  omega

/-- Any text other than the entry programs is one form of itself. -/
theorem srules1_forms_of_ne {p : String} (h1 : p ≠ p_spawnjoin) (h2 : p ≠ p_preempt) :
    srules1.forms p = [p] := by
  simp only [srules1, h1, h2, ↓reduceIte]

/-- `p_sessC` is not `p0`: the headers differ. -/
theorem p_sessC_ne_p0 : Session2.p_sessC ≠ p0 := by
  intro h
  have hd := congrArg declLines h
  rw [Session2.pSessC_text.1, p0_declLines] at hd
  simp only [Session2.pSessCD, p0D, List.cons.injEq, reduceCtorEq, false_and] at hd

/-- `p_sessC` is not `p_sessA`: the sites differ (a send stands first). -/
theorem p_sessC_ne_p_sessA : Session2.p_sessC ≠ p_sessA := by
  intro h
  have hd := congrArg sitesOf h
  rw [Session2.pSessC_sites, pSessA_sites] at hd
  simp only [List.cons.injEq, reduceCtorEq] at hd
  exact hd.1.1

/-- `p_sessC` is not `p_sessB`: the session sides differ. -/
theorem p_sessC_ne_p_sessB : Session2.p_sessC ≠ p_sessB := by
  intro h
  have hd := congrArg declLines h
  rw [Session2.pSessC_text.1, pSessB_text.1] at hd
  simp only [Session2.pSessCD, pSessBD, List.cons.injEq, DeclLine.session.injEq] at hd
  cases hd.1.2.2.1

/-- The template of `p0` under `srules1` is the template of `M0`. -/
theorem srules1_template_p0 : srules1.template p0 = p0Template := by
  simp only [srules1, eq_self_iff_true, ↓reduceIte]

/-- The template of `p_sessA` under `srules1` is the session template. -/
theorem srules1_template_sessA : srules1.template p_sessA = Session.sessTemplate := by
  simp only [srules1, p_sessA_ne_p0, ↓reduceIte, eq_self_iff_true]

/-- The template of `p_sessB` under `srules1` is the session template. -/
theorem srules1_template_sessB : srules1.template p_sessB = Session.sessTemplate := by
  simp only [srules1, p_sessB_ne_p0, p_sessB_ne_p_sessA, ↓reduceIte, eq_self_iff_true]

/-- The template of `p_sessC` under `srules1` is the output-first template. -/
theorem srules1_template_sessC : srules1.template Session2.p_sessC =
    Session2.sessCTemplate := by
  simp only [srules1, p_sessC_ne_p0, p_sessC_ne_p_sessA, p_sessC_ne_p_sessB, ↓reduceIte,
    eq_self_iff_true]

/-- The forms of `p0` under `M1`: one form. -/
theorem m1_forms_p0 : M1.srules.forms p0 = [p0] :=
  srules1_forms_of_ne p0_ne_spawnjoin p0_ne_preempt

/-- The template of `p0` under `M1` is the template of `M0`. -/
theorem m1_template_p0 : M1.srules.template p0 = p0Template := srules1_template_p0

/-- The forms of `p_sessA` under `M1` and its session template: the hypotheses of the
    session S theorems at `M1`. -/
theorem m1_sessA_srules : M1.srules.forms p_sessA = [p_sessA] ∧
    M1.srules.template p_sessA = Session.sessTemplate := by
  have h1 : p_sessA ≠ p_spawnjoin := by
    intro h
    have hd := congrArg declLines h
    rw [pSessA_text.1, pSpawnJoin_text.1] at hd
    simp only [pSessAD, pSpawnJoinD, List.cons.injEq, reduceCtorEq] at hd
    cases hd.1
  have h2 : p_sessA ≠ p_preempt := by
    intro h
    have hd := congrArg declLines h
    rw [pSessA_text.1, pPreempt_text.1] at hd
    simp only [pSessAD, pPreemptD, List.cons.injEq, reduceCtorEq] at hd
    cases hd.1
  exact ⟨srules1_forms_of_ne h1 h2, srules1_template_sessA⟩

/-- The forms of `p_sessB` under `M1` and its session template: the hypotheses of the
    session S theorems at `M1`. -/
theorem m1_sessB_srules : M1.srules.forms p_sessB = [p_sessB] ∧
    M1.srules.template p_sessB = Session.sessTemplate := by
  have h1 : p_sessB ≠ p_spawnjoin := by
    intro h
    have hd := congrArg declLines h
    rw [pSessB_text.1, pSpawnJoin_text.1] at hd
    simp only [pSessBD, pSpawnJoinD, List.cons.injEq, reduceCtorEq] at hd
    cases hd.1
  have h2 : p_sessB ≠ p_preempt := by
    intro h
    have hd := congrArg declLines h
    rw [pSessB_text.1, pPreempt_text.1] at hd
    simp only [pSessBD, pPreemptD, List.cons.injEq, reduceCtorEq] at hd
    cases hd.1
  exact ⟨srules1_forms_of_ne h1 h2, srules1_template_sessB⟩

/-- The forms of `p_sessC` under `M1` and its output-first template: the hypotheses
    of the output-first session S theorems at `M1`. -/
theorem m1_sessC_srules : M1.srules.forms Session2.p_sessC = [Session2.p_sessC] ∧
    M1.srules.template Session2.p_sessC = Session2.sessCTemplate := by
  have h1 : Session2.p_sessC ≠ p_spawnjoin := by
    intro h
    have hd := congrArg declLines h
    rw [Session2.pSessC_text.1, pSpawnJoin_text.1] at hd
    simp only [Session2.pSessCD, pSpawnJoinD, List.cons.injEq, reduceCtorEq] at hd
    cases hd.1
  have h2 : Session2.p_sessC ≠ p_preempt := by
    intro h
    have hd := congrArg declLines h
    rw [Session2.pSessC_text.1, pPreempt_text.1] at hd
    simp only [Session2.pSessCD, pPreemptD, List.cons.injEq, reduceCtorEq] at hd
    cases hd.1
  exact ⟨srules1_forms_of_ne h1 h2, srules1_template_sessC⟩

/-- The forms of `p_preempt` under `M1`: its two entry segments. -/
theorem m1_forms_preempt : M1.srules.forms p_preempt =
    [preemptSegHead, preemptSegTail] :=
  srules1_forms_preempt_ne (Ne.symm p_spawnjoin_ne_p_preempt)

/-- The definitional conjuncts of `GabbroGoal` for `M1`: the elaboration pinning, the
    unconditional `Splits`, and the site-map pinning. -/
theorem m1_pins : (∀ p, M1.elaborate p = elaborateText p) ∧
    (∀ p, M1.srules.Splits p) ∧ (∀ p pc, M1.siteOf p pc = siteOfAddr p pc) :=
  ⟨m1_elaborate_pin, m1_splits, m1_site_pin⟩

end Gabbro.Core.Goal.M1
