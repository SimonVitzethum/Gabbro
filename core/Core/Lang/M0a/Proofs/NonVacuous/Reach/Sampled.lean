module

public import Core.Lang.M0a.Proofs.NonVacuous.Reach.Events
public import Core.Lang.M0a.Proofs.Image.Compare.Follow

/-
  A run of an accepted text in which the hardware samples a register between two hidden instructions of the thread, and
  after which the thread stands before a step the outside sees (`open_sampled`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

/-- Where the only thread stands at a call of the operating system, every step it can take is seen. -/
theorem done_at_call {img : S.SImage} {os : S.Os} {hw : S.SHw} {s : S.SState} {t : S.Thread}
    (h0 : s.threads 0 = some t) (h1 : ∀ j, s.threads (j + 1) = none) (hc : img.code t.rip = some .syscall) (c : Nat) :
    IdealRun.Done (S.implS img os hw) c s := by
  rintro l u ⟨e, rfl, h⟩ ha
  show S.SEv.visibleB img e = true
  cases e with
  | exec k a =>
    cases k with
    | zero =>
      cases h with
      | exec h2 _ _ h3 _ h4 =>
        cases h0.symm.trans h2
        cases hc.symm.trans h3
        cases h4
    | succ k => cases h with | exec h2 => cases (h1 k).symm.trans h2
  | _ => first | rfl | cases ha

/-- The walk of a text to its second call, in two parts, and what it passes. -/
def Passing (k : KCode) (n n' : Nat) : Prop :=
  ((walkC 1 (KCode.whole.image k) n blankM begun).bind fun w =>
      (walkC 1 (KCode.whole.image k) n' w.2.1 w.1).map fun w' =>
        (w.2.2.2, w'.2.2.2, Nat.ble (w.1.reg .r12 + 1) (2 ^ 64), w.2.2.1.length, (w.2.2.1[17]?).map Prod.fst,
          (w.2.2.1[21]?).map Prod.fst, (w'.2.2.1[0]?).map Prod.fst, (w'.2.2.1[4]?).map Prod.fst, w'.1.rip)) =
    some (true, true, true, 22, some (.exec 0 17), some (.exec 0 21), some (.exec 0 22),
      some (.call 0 1 [1, 1, 1, 0, 0, 0] 2 []), 40)

theorem asker_passes : Passing askerTree 22 18 := rfl

/-- What the image of the text holds at those lines. -/
def Lined (img : S.SImage) : Prop := ∃ i₁ o₁ i₂ i₃,
  (img.code 17 = some i₁ ∧ img.ann 17 = o₁) ∧ S.isRegionMark o₁ = true ∧ img.code 21 = some (.movRR i₂ .rax) ∧
    img.ann 21 = none ∧ img.code 22 = some (.movRI i₃ 1) ∧ img.ann 22 = none ∧ img.code 40 = some .syscall

theorem asker_lined : Lined (stage.simage Prog.asker.text) := by
  have L := fun a i o => asker_leads a i o
  obtain ⟨h1, h2⟩ := L 21 _ _ rfl
  obtain ⟨h3, h4⟩ := L 22 _ _ rfl
  exact ⟨_, _, _, _, L 17 _ _ rfl, rfl, h1, h2, h3, h4, (L 40 _ _ rfl).1⟩

/-- A step that is seen counts. -/
theorem seen_counts {img : S.SImage} {os : S.Os} {hw : S.SHw} {tr : S.STrace} {i : Nat} {s : S.SState} {e : S.SEv}
    (h : tr[i]? = some (s, e)) (hv : S.SEv.visibleB img e = true) :
    1 ≤ ((tr.map fun q => some (q.2, S.touchedWords img os q.1 q.2)).filter (S.implS img os hw).visible).length :=
  List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, List.mem_of_getElem? h, rfl⟩, hv⟩)

theorem counts_apart {α β : Type} {f : α → β} {q : β → Bool} {a b c : List α} (h1 : 1 ≤ ((a.map f).filter q).length)
    (h2 : 1 ≤ ((c.map f).filter q).length) : 2 ≤ (((a ++ (b ++ c)).map f).filter q).length := by
  rw [List.map_append, List.filter_append, List.length_append, List.map_append, List.filter_append,
    List.length_append]
  omega

/-- The run behind the walk, cut between the two hidden steps. -/
theorem passed_run {p : String} {k : KCode} {n n' : Nat} (T : Leads k p) (hP : Passing k n n') :
    ∃ pre post s₁ s₃ s u₁ u z₁ z₂, S.SRun (stage.simage p) (textHost p) (openHw p) (S.SState.start (textHost p))
        (pre ++ [(s₁, .exec 0 21)]) s₃ ∧
      S.SRun (stage.simage p) (textHost p) (openHw p) s₃ ((s₃, .exec 0 22) :: post) s ∧
      (s₃.threads 0 = some u₁ ∧ u₁.done = false ∧ u₁.reg .r12 < 2 ^ 64) ∧
      (s.threads 0 = some u ∧ (∀ j, s.threads (j + 1) = none) ∧ u.rip = 40) ∧
      (pre ++ [(s₁, S.SEv.exec 0 21)])[17]? = some (z₁, .exec 0 17) ∧
      ((s₃, S.SEv.exec 0 22) :: post)[4]? = some (z₂, .call 0 1 [1, 1, 1, 0, 0, 0] 2 []) ∧
      (pre ++ [(s₁, S.SEv.exec 0 21)]).all (fun q => innerEv q.2) = true ∧
      ((s₃, S.SEv.exec 0 22) :: post).all (fun q => innerEv q.2) = true := by
  obtain ⟨⟨u₁, m₁, x₁, b₁⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp hP
  obtain ⟨⟨u, m, x, b⟩, h3, h4⟩ := Option.map_eq_some_iff.mp h2
  simp only [Prod.mk.injEq] at h4
  obtain ⟨rfl, rfl, h5, h6, h7, h8, h9, h10, h11⟩ := h4
  have w1 : (1 : Nat) < 2 ^ 64 := small_word (Nat.le_of_ble_eq_true rfl)
  obtain ⟨tr₁, s₂, M₁, H₁⟩ := (stance_start p).walk T w1 n h1
  obtain ⟨tr₂, s, M₂, H₂⟩ := StanceFrom.walk (s₀ := s₂) T w1 n'
    ⟨.nil _, H₁.first, H₁.runs, H₁.awake, H₁.quiet, H₁.dry, H₁.home, H₁.mem, H₁.still, H₁.alone⟩ h3
  have at_ : ∀ {img : S.SImage} {tr : S.STrace} {ms : List Foot} {i : Nat} {e : S.SEv}, Trodden img tr ms →
      (ms[i]?).map Prod.fst = some e → ∃ s, tr[i]? = some (s, e) := fun M h => by
    obtain ⟨⟨e, o⟩, g1, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨s', _, g2, -⟩ := M.at g1
    exact ⟨s', g2⟩
  obtain ⟨z₁, k1⟩ := at_ M₁ h7
  obtain ⟨s₁, k2⟩ := at_ M₁ h8
  obtain ⟨s₃, k3⟩ := at_ M₂ h9
  obtain ⟨z₂, k4⟩ := at_ M₂ h10
  have hl : tr₁.length = 22 := by rw [← h6, ← M₁.marks, List.length_map]
  obtain ⟨pre, rfl⟩ : ∃ pre, tr₁ = pre ++ [(s₁, .exec 0 21)] := by
    refine ⟨tr₁.take 21, ?_⟩
    obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp k2
    rw [← he, List.take_append_getElem]
    exact (List.take_of_length_le (Nat.le_of_eq hl)).symm
  obtain ⟨post, rfl⟩ : ∃ post, tr₂ = (s₃, .exec 0 22) :: post := by
    cases tr₂ with
    | nil => cases k3
    | cons q l => cases k3; exact ⟨l, rfl⟩
  have R₁ := run_open (p := p) H₁.run M₁.plain
  have R₂ := run_open (p := p) H₂.run M₂.plain
  obtain rfl : s₃ = s₂ := by cases R₂; rfl
  exact ⟨pre, post, s₁, s₃, s, u₁, u, z₁, z₂, R₁, R₂, ⟨H₁.first, H₁.runs, Nat.le_of_ble_eq_true h5⟩,
    ⟨H₂.first, H₂.alone, h11⟩, k1, k4, M₁.inner, M₂.inner⟩

/-- The hardware samples a register of a live thread. -/
theorem sample_step {code : Nat → Option S.SInstr} {os : S.Os} {p : String} {s : S.SState} {t : S.Thread}
    (h1 : s.threads 0 = some t) (h2 : t.done = false) (h3 : t.reg .r12 < 2 ^ 64) :
    S.SStep code os (openHw p) s (.sampled (.reg 0 .r12) (t.reg .r12)) s := by
  refine .sampled (.inl rfl) ⟨fun j r h => ?_, fun j h => by cases h⟩ h3 ?_
  · cases h; exact ⟨t, h1, h2⟩
  · show (if _ then (s.threads 0).bind _ else none) = _
    rw [if_pos (.inl rfl), h1]
    show (if t.done then none else some (t.reg .r12)) = _
    rw [h2]
    rfl

/-- What of those lines the outside sees. -/
theorem Lined.seen {img : S.SImage} (h : Lined img) : S.SEv.visibleB img (.exec 0 21) = false ∧
    S.SEv.visibleB img (.exec 0 22) = false ∧ S.SEv.visibleB img (.exec 0 17) = true ∧ img.code 40 = some .syscall := by
  obtain ⟨i₁, o₁, i₂, i₃, ⟨c1, c2⟩, c3, c4, c5, c6, c7, c8⟩ := h
  unfold S.SEv.visibleB
  dsimp only
  refine ⟨by rw [c4, c5]; rfl, by rw [c6, c7]; rfl, ?_, c8⟩
  rw [c1, c2]
  split <;> first | rfl | (rw [c3, Bool.or_true]) | exact c3

/-- A run with a sample put between two hidden steps of it. -/
theorem sampled_between {img : S.SImage} {os : S.Os} {hw : S.SHw} {pre post : S.STrace} {s₀ s₁ s₃ s z₁ z₂ : S.SState}
    {a₁ a₂ i₁ i₂ v : Nat} {r : S.GReg} {e₁ e₂ : S.SEv} (R₁ : S.SRun img os hw s₀ (pre ++ [(s₁, .exec 0 a₁)]) s₃)
    (R₂ : S.SRun img os hw s₃ ((s₃, .exec 0 a₂) :: post) s) (hs : S.SStep img.code os hw s₃ (.sampled (.reg 0 r) v) s₃)
    (h1 : S.SEv.visibleB img (.exec 0 a₁) = false) (h2 : S.SEv.visibleB img (.exec 0 a₂) = false)
    (k1 : (pre ++ [(s₁, S.SEv.exec 0 a₁)])[i₁]? = some (z₁, e₁)) (g1 : S.SEv.visibleB img e₁ = true)
    (k2 : ((s₃, S.SEv.exec 0 a₂) :: post)[i₂]? = some (z₂, e₂)) (g2 : S.SEv.visibleB img e₂ = true)
    (n1 : (pre ++ [(s₁, S.SEv.exec 0 a₁)]).all (fun q => innerEv q.2) = true)
    (n2 : ((s₃, S.SEv.exec 0 a₂) :: post).all (fun q => innerEv q.2) = true) :
    ∃ tr : S.STrace, S.SRun img os hw s₀ tr s ∧ S.OutsideKeeps tr img hw hw.confined ∧
      (∃ pre post j a₁ a₂ r v, ∃ s₁ s₂ s₃ : S.SState,
        tr = pre ++ (s₁, .exec j a₁) :: (s₂, .sampled (.reg j r) v) :: (s₃, .exec j a₂) :: post ∧
        (S.implS img os hw).visible (some (.exec j a₁, S.touchedWords img os s₁ (.exec j a₁))) = false ∧
        ¬ IdealRun.Done (S.implS img os hw) j s₂) ∧
      ((tr.map fun q => some (q.2, S.touchedWords img os q.1 q.2)).filter (S.implS img os hw).visible).length ≥ 2 := by
  have e1 : pre ++ (s₁, S.SEv.exec 0 a₁) :: (s₃, .sampled (.reg 0 r) v) :: (s₃, .exec 0 a₂) :: post =
      (pre ++ [(s₁, .exec 0 a₁)]) ++ ([(s₃, .sampled (.reg 0 r) v)] ++ (s₃, .exec 0 a₂) :: post) := by
    rw [List.append_assoc]; rfl
  refine ⟨pre ++ (s₁, .exec 0 a₁) :: (s₃, .sampled (.reg 0 r) v) :: (s₃, .exec 0 a₂) :: post, ?_, inner_keeps ?_,
    ⟨pre, post, 0, a₁, a₂, r, v, s₁, s₃, s₃, rfl, h1, fun hd => ?_⟩, ?_⟩
  · rw [e1]
    exact R₁.append (.cons hs R₂)
  · rw [e1, List.all_append, n1, List.all_append, n2]
    rfl
  · cases R₂ with
    | cons g1 _ => exact absurd (h2.symm.trans (hd _ _ ⟨_, rfl, g1⟩ rfl)) Bool.noConfusion
  · rw [e1]
    exact counts_apart (seen_counts k1 g1) (seen_counts k2 g2)

/-- **A sample between two hidden steps of a thread of an accepted text.** -/
theorem open_sampled : ∃ p os hw, ∃ tr : S.STrace, ∃ s, stage.accepts p ∧ stage.hwOkS p hw ∧
    S.OsOk (stage.scontract p) os ∧ hw.sampling = true ∧
    S.SRun (stage.simage p) os hw (S.SState.start os) tr s ∧
    S.OutsideKeeps tr (stage.simage p) hw hw.confined ∧ (∀ c, IdealRun.Done (S.implS (stage.simage p) os hw) c s) ∧
    (∃ pre post j a₁ a₂ r v, ∃ s₁ s₂ s₃ : S.SState,
      tr = pre ++ (s₁, .exec j a₁) :: (s₂, .sampled (.reg j r) v) :: (s₃, .exec j a₂) :: post ∧
      (S.implS (stage.simage p) os hw).visible
        (some (.exec j a₁, S.touchedWords (stage.simage p) os s₁ (.exec j a₁))) = false ∧
      ¬ IdealRun.Done (S.implS (stage.simage p) os hw) j s₂) ∧
    ((tr.map fun q => some (q.2, S.touchedWords (stage.simage p) os q.1 q.2)).filter
      (S.implS (stage.simage p) os hw).visible).length ≥ 2 := by
  have ha := Prog.asker_ok.accepts
  obtain ⟨pre, post, s₁, s₃, s, u₁, u, z₁, z₂, R₁, R₂, ⟨f1, f2, f3⟩, ⟨f4, f5, f6⟩, k1, k4, i1, i2⟩ :=
    passed_run asker_leads asker_passes
  obtain ⟨hv1, hv2, hv3, c8⟩ := asker_lined.seen
  obtain ⟨tr, h1, h2, h3, h4⟩ := sampled_between R₁ R₂ (sample_step f1 f2 f3) hv1 hv2 k1 hv3 k4 rfl i1 i2
  exact ⟨_, _, _, tr, s, ha, open_ok ha, host_ok stage _, rfl, h1, h2,
    done_at_call f4 f5 (by rw [f6]; exact c8), h3, h4⟩

end Gabbro.Core.Lang.M0a
