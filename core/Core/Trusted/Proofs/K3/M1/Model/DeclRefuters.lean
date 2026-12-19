module

public import Core.Trusted.Proofs.K3.M1.Model.Model
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed.Easy1
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed.Easy2a
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed.Easy2b
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed.Shares294
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed2.Prob290Text
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed2.Prob290TextX
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed2.Deterministic286Text

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal.M1.RefNamed

/-!
  The header discharge for `M1` (assignment K3-W16a): the seventeen distinct headers of
  the nineteen texts, and the refuter texts whose header is none of them. A refuter
  with a foreign header is outside `L` by its header alone; the refuters with an empty
  header are discharged in `EmptyRefuters` by their length and first instruction.
-/

/-- The sixteen distinct headers of the nineteen texts of `L`. -/
def lHeaders : List (List DeclLine) :=
  [[.row 7, .row 3, .row 18] ++ m1RowDecls,
   [.deterministic, .row 7, .row 3, .row 18] ++ m1RowDecls,
   [.faults 1 none, .row 7, .row 18] ++ m1RowDecls,
   [.share 0 3, .row 7, .row 3, .row 18] ++ m1RowDecls,
   [.label 0 1, .row 7, .row 3, .row 18] ++ m1RowDecls,
   [.os 1, .level 0 1, .row 5, .row 15, .row 7, .row 3, .row 18] ++ m1RowDecls,
   [.switch 0 1, .switch 1 0, .release 0 0, .row 304, .row 5, .row 10, .row 12, .row 15,
     .row 7, .row 3, .row 18] ++ m1RowDecls,
   [.entry 1 (4 + m1Rows.length + 7), .row 7, .row 3, .row 18] ++ m1RowDecls,
   [.entry 2 (4 + m1Rows.length + 7), .row 7, .row 3, .row 18] ++ m1RowDecls,
   [.session 0 0 false [(0, false, 0, 0), (0, true, 0, 0)], .row 7, .row 3, .row 18] ++
    m1RowDecls,
   [.session 0 0 true [(0, false, 0, 0), (0, true, 0, 0)], .row 7, .row 3, .row 18] ++
    m1RowDecls,
   [.random 0 [1, 1], .ends 0 100 1 2, .row 7, .row 3, .row 18, .row 17] ++ m1RowDecls,
   [.random 0 [1, 1], .terminates 0, .expected 0 1000, .row 7, .row 3, .row 18, .row 17] ++
    m1RowDecls,
   [.privacy 0 4 2, .random 1 [1, 1], .random 2 [1, 1], .os 1, .row 5, .row 15, .row 7,
     .row 3, .row 18, .row 17] ++ m1RowDecls,
   [.random 0 [1, 1], .random 1 [1, 1], .guess 0 1 2 2, .os 1, .row 5, .row 15, .row 7,
     .row 3, .row 18, .row 17] ++ m1RowDecls,
   [.outside 1 0, .row 32, .row 304, .row 7, .row 3, .row 18, .row 13, .row 21,
    .row 22] ++ m1RowDecls ]

theorem declLines_p_det : declLines p_det = [.deterministic, .row 7, .row 3, .row 18] ++ m1RowDecls := pDet_text.1

theorem declLines_p_fault : declLines p_fault = [.faults 1 none, .row 7, .row 18] ++ m1RowDecls := pFault_text.1

theorem declLines_p_share : declLines p_share = [.share 0 3, .row 7, .row 3, .row 18] ++ m1RowDecls := pShare_text.1

theorem declLines_p_secret : declLines p_secret = [.label 0 1, .row 7, .row 3, .row 18] ++ m1RowDecls := pSecret_text.1

theorem declLines_p_blind : declLines p_blind = [.os 1, .level 0 1, .row 5, .row 15, .row 7, .row 3, .row 18] ++
    m1RowDecls := pBlind_text.1

theorem declLines_p_inout : declLines p_inout = [.row 7, .row 3, .row 18] ++ m1RowDecls := pInout_text.1

theorem declLines_p_mem : declLines p_mem = [.row 7, .row 3, .row 18] ++ m1RowDecls := pMem_text.1

theorem declLines_p_big : declLines p_big = [.switch 0 1, .switch 1 0, .release 0 0, .row 304, .row 5, .row 10, .row 12,
    .row 15, .row 7, .row 3, .row 18] ++ m1RowDecls := pBig_text.1

theorem declLines_p_spawnjoin : declLines p_spawnjoin =
    [.entry 1 (4 + m1Rows.length + 7), .row 7, .row 3, .row 18] ++ m1RowDecls :=
  pSpawnJoin_text.1

theorem declLines_p_preempt : declLines p_preempt =
    [.entry 2 (4 + m1Rows.length + 7), .row 7, .row 3, .row 18] ++ m1RowDecls :=
  pPreempt_text.1

theorem declLines_p_sessA : declLines p_sessA =
    [.session 0 0 false [(0, false, 0, 0), (0, true, 0, 0)], .row 7, .row 3, .row 18] ++
    m1RowDecls := pSessA_text.1

theorem declLines_p_sessB : declLines p_sessB =
    [.session 0 0 true [(0, false, 0, 0), (0, true, 0, 0)], .row 7, .row 3, .row 18] ++
    m1RowDecls := pSessB_text.1

theorem declLines_p_sessC : declLines Session2.p_sessC =
    [.session 0 0 false [(0, false, 0, 0), (0, true, 0, 0)], .row 7, .row 3, .row 18] ++
    m1RowDecls := Session2.pSessC_text.1

theorem declLines_p_ends : declLines p_ends =
    [.random 0 [1, 1], .ends 0 100 1 2, .row 7, .row 3, .row 18, .row 17] ++
    m1RowDecls := pEnds_text.1

theorem declLines_p_term : declLines p_term =
    [.random 0 [1, 1], .terminates 0, .expected 0 1000, .row 7, .row 3, .row 18,
    .row 17] ++ m1RowDecls := pTerm_text.1

theorem declLines_p_priv : declLines p_priv =
    [.privacy 0 4 2, .random 1 [1, 1], .random 2 [1, 1], .os 1, .row 5, .row 15,
    .row 7, .row 3, .row 18, .row 17] ++ m1RowDecls := pPriv_text.1

theorem declLines_p_guess : declLines p_guess =
    [.random 0 [1, 1], .random 1 [1, 1], .guess 0 1 2 2, .os 1, .row 5, .row 15,
    .row 7, .row 3, .row 18, .row 17] ++ m1RowDecls := pGuess_text.1

theorem declLines_p_out : declLines p_out =
    [.outside 1 0, .row 32, .row 304, .row 7, .row 3, .row 18, .row 13, .row 21,
      .row 22] ++ m1RowDecls := pOut_text.1

/-- The header of every text of `L` is one of the sixteen headers. -/
theorem l_declLines_mem {x : String} (hx : x ∈ L) : declLines x ∈ lHeaders := by
  simp only [L, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [p0_declLines]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))))
  · rw [declLines_p_det]
    exact List.mem_cons_of_mem _ (List.mem_cons_self)
  · rw [declLines_p_fault]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))
  · rw [declLines_p_share]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))
  · rw [declLines_p_secret]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))
  · rw [declLines_p_blind]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))
  · rw [declLines_p_inout]
    exact List.mem_cons_self
  · rw [declLines_p_mem]
    exact List.mem_cons_self
  · rw [declLines_p_big]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))
  · rw [declLines_p_spawnjoin]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))
  · rw [declLines_p_preempt]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))
  · rw [declLines_p_sessA]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))
  · rw [declLines_p_sessB]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))
  · rw [declLines_p_sessC]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))
  · rw [declLines_p_ends]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))
  · rw [declLines_p_term]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))
  · rw [declLines_p_priv]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))
  · rw [declLines_p_guess]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))
  · rw [declLines_p_out]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))

/-- A text of `L` with an empty header is `p0`, `p_inout` or `p_mem`. -/
theorem l_eq_of_declLines_nil {x : String} (hx : x ∈ L) (h : declLines x = []) :
    x = p0 ∨ x = p_inout ∨ x = p_mem := by
  simp only [L, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [p0_declLines] at h
    simp only [p0D, List.cons_ne_nil] at h
  · rw [declLines_p_det] at h
    simp only [List.cons_ne_nil] at h
  · rw [declLines_p_fault] at h
    simp only [List.cons_ne_nil] at h
  · rw [declLines_p_share] at h
    simp only [List.cons_ne_nil] at h
  · rw [declLines_p_secret] at h
    simp only [List.cons_ne_nil] at h
  · rw [declLines_p_blind] at h
    simp only [List.cons_ne_nil] at h
  · rw [declLines_p_inout] at h
    simp only [List.cons_ne_nil] at h
  · rw [declLines_p_mem] at h
    simp only [List.cons_ne_nil] at h
  · rw [declLines_p_big] at h
    simp only [List.cons_ne_nil] at h
  · rw [declLines_p_spawnjoin] at h
    simp only [List.cons_ne_nil] at h
  · rw [declLines_p_preempt] at h
    simp only [List.cons_ne_nil] at h
  · rw [declLines_p_sessA] at h
    simp only [List.cons_ne_nil] at h
  · rw [declLines_p_sessB] at h
    simp only [List.cons_ne_nil] at h
  · rw [declLines_p_sessC] at h
    simp only [List.cons_ne_nil] at h
  · rw [declLines_p_ends] at h
    simp only [List.cons_ne_nil] at h
  · rw [declLines_p_term] at h
    simp only [List.cons_ne_nil] at h
  · rw [declLines_p_priv] at h
    simp only [List.cons_ne_nil] at h
  · rw [declLines_p_guess] at h
    simp only [List.cons_ne_nil] at h
  · rw [declLines_p_out] at h
    simp only [List.cons_ne_nil] at h

/-- The header of `r264` is its two os lines. -/
theorem declLines_r264 : declLines r264 = r264D :=
  declLines_printTextOf r264_declPrintable r264_textOk r264_ne

/-- `r264` is outside `L` by its header. -/
theorem r264_not_mem_L : r264 ∉ L := by
  intro hx
  have hd := l_declLines_mem hx
  rw [declLines_r264] at hd
  simp only [r264D, lHeaders, m1RowDecls_eq, m1Rows, List.length_cons, List.length_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> cases h

/-- The header of `r265` is its os line. -/
theorem declLines_r265 : declLines r265 = r265D :=
  declLines_printTextOf r265_declPrintable r265_textOk r265_ne

/-- `r265` is outside `L` by its header. -/
theorem r265_not_mem_L : r265 ∉ L := by
  intro hx
  have hd := l_declLines_mem hx
  rw [declLines_r265] at hd
  simp only [r265D, lHeaders, m1RowDecls_eq, m1Rows, List.length_cons, List.length_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> cases h

/-- The header of `r344` is its durable line. -/
theorem declLines_r344 : declLines r344 = r344D :=
  declLines_printTextOf r344_declPrintable r344_textOk r344_ne

/-- `r344` is outside `L` by its header. -/
theorem r344_not_mem_L : r344 ∉ L := by
  intro hx
  have hd := l_declLines_mem hx
  rw [declLines_r344] at hd
  simp only [r344D, lHeaders, m1RowDecls_eq, m1Rows, List.length_cons, List.length_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> cases h

/-- The header of `r334` is its deviceBase and entry lines. -/
theorem declLines_r334 : declLines r334 = r334D :=
  declLines_printTextOf r334_declPrintable r334_textOk r334_ne

/-- `r334` is outside `L` by its header. -/
theorem r334_not_mem_L : r334 ∉ L := by
  intro hx
  have hd := l_declLines_mem hx
  rw [declLines_r334] at hd
  simp only [r334D, lHeaders, m1RowDecls_eq, m1Rows, List.length_cons, List.length_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> cases h

/-- The header of `r337` is its deviceBase line. -/
theorem declLines_r337 : declLines r337 = r337D :=
  declLines_printTextOf r337_declPrintable r337_textOk r337_ne

/-- `r337` is outside `L` by its header. -/
theorem r337_not_mem_L : r337 ∉ L := by
  intro hx
  have hd := l_declLines_mem hx
  rw [declLines_r337] at hd
  simp only [r337D, lHeaders, m1RowDecls_eq, m1Rows, List.length_cons, List.length_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> cases h

/-- The header of `r338` is its deviceBase line. -/
theorem declLines_r338 : declLines r338 = r338D :=
  declLines_printTextOf r338_declPrintable r338_textOk r338_ne

/-- `r338` is outside `L` by its header. -/
theorem r338_not_mem_L : r338 ∉ L := by
  intro hx
  have hd := l_declLines_mem hx
  rw [declLines_r338] at hd
  simp only [r338D, lHeaders, m1RowDecls_eq, m1Rows, List.length_cons, List.length_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> cases h

/-- The header of `r340` is the deviceBase line `3`. -/
theorem declLines_r340 : declLines r340 = r338D :=
  declLines_printTextOf r338_declPrintable r340_textOk r340_ne

/-- `r340` is outside `L` by its header. -/
theorem r340_not_mem_L : r340 ∉ L := by
  intro hx
  have hd := l_declLines_mem hx
  rw [declLines_r340] at hd
  simp only [r338D, lHeaders, m1RowDecls_eq, m1Rows, List.length_cons, List.length_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> cases h

/-- The header of `r342` is its deviceBase line. -/
theorem declLines_r342 : declLines r342 = r342D :=
  declLines_printTextOf r342_declPrintable r342_textOk r342_ne

/-- `r342` is outside `L` by its header. -/
theorem r342_not_mem_L : r342 ∉ L := by
  intro hx
  have hd := l_declLines_mem hx
  rw [declLines_r342] at hd
  simp only [r342D, lHeaders, m1RowDecls_eq, m1Rows, List.length_cons, List.length_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> cases h

/-- The header of `r294` is its share line over `1`, not over the `3` of `p_share`. -/
theorem declLines_r294 : declLines r294 = r294D :=
  declLines_printTextOf r294_declPrintable r294_textOk r294_ne

/-- `r294` is outside `L` by its header. -/
theorem r294_not_mem_L : r294 ∉ L := by
  intro hx
  have hd := l_declLines_mem hx
  rw [declLines_r294] at hd
  simp only [r294D, lHeaders, m1RowDecls_eq, m1Rows, List.length_cons, List.length_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> cases h

/-- The header of `r286` is its deterministic and faults lines. -/
theorem declLines_r286 : declLines r286 = r286D :=
  declLines_printTextOf r286_declPrintable r286_textOk r286_ne

/-- `r286` is outside `L` by its header. -/
theorem r286_not_mem_L : r286 ∉ L := by
  intro hx
  have hd := l_declLines_mem hx
  rw [declLines_r286] at hd
  simp only [r286D, lHeaders, m1RowDecls_eq, m1Rows, List.length_cons, List.length_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> cases h

/-- The header of `r290e` is its ends line. -/
theorem declLines_r290e : declLines r290e = r290eD :=
  declLines_printTextOf r290e_declPrintable r290_textOk r290e_ne

/-- `r290e` is outside `L` by its header. -/
theorem r290e_not_mem_L : r290e ∉ L := by
  intro hx
  have hd := l_declLines_mem hx
  rw [declLines_r290e] at hd
  simp only [r290eD, lHeaders, m1RowDecls_eq, m1Rows, List.length_cons, List.length_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> cases h

/-- The header of `r290t` is its terminates line. -/
theorem declLines_r290t : declLines r290t = r290tD :=
  declLines_printTextOf r290t_declPrintable r290_textOk r290t_ne

/-- `r290t` is outside `L` by its header. -/
theorem r290t_not_mem_L : r290t ∉ L := by
  intro hx
  have hd := l_declLines_mem hx
  rw [declLines_r290t] at hd
  simp only [r290tD, lHeaders, m1RowDecls_eq, m1Rows, List.length_cons, List.length_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> cases h

/-- The header of `r290x` is its expected line. -/
theorem declLines_r290x : declLines r290x = r290xD :=
  declLines_printTextOf r290x_declPrintable r290_textOk r290x_ne

/-- `r290x` is outside `L` by its header. -/
theorem r290x_not_mem_L : r290x ∉ L := by
  intro hx
  have hd := l_declLines_mem hx
  rw [declLines_r290x] at hd
  simp only [r290xD, lHeaders, m1RowDecls_eq, m1Rows, List.length_cons, List.length_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> cases h

end Gabbro.Core.Goal.M1
