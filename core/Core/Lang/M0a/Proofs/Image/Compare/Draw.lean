module

public import Core.Trusted.Proofs.Platform.S.SamePublic
public import Core.Lang.M0a.Proofs.Image.Compare.Secure

/-
  Noninterference in probability on S. The history of a valid adversary is a run, and no running thread of the image
  reaches an address that is not mapped. Everything of the text is public and no question is random, so two adversaries
  that pick alike where the observer sees alike take the same steps.
-/

@[expose] public section

namespace Gabbro.Core.S

variable {img : SImage} {os : Os} {hw : SHw} {s s' s'' : SState} {tr : STrace}

/-- A run with one more step. -/
theorem SRun.snoc (h : SRun img os hw s tr s') {e : SEv} (hs : SStep img.code os hw s' e s'') :
    SRun img os hw s (tr ++ [(s', e)]) s'' := by
  induction h with
  | nil => exact .cons hs (.nil _)
  | cons h1 _ ih => exact .cons h1 (ih hs)

theorem lastS_snoc (h : List SChoice) (c : SChoice) : lastS os (h ++ [c]) = c.2 := by
  rw [lastS, List.getLast?_concat]
  rfl

theorem traceOf_snoc (h : List SChoice) (c : SChoice) :
    traceOf os (h ++ [c]) = traceOf os h ++ (c.1.map fun e => (lastS os h, e)).toList := by
  unfold traceOf
  rw [List.length_append, List.length_singleton, List.range_succ, List.filterMap_append]
  refine congrArg₂ (· ++ ·) (List.filterMap_congr fun j hj => ?_) ?_
  · have hj := List.mem_range.mp hj
    rw [List.getElem?_append_left hj, List.take_append_of_le_length (Nat.le_of_lt hj)]
  · rw [List.filterMap_cons, List.filterMap_nil, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.take_append_of_le_length (Nat.le_refl _), List.take_length]
    obtain ⟨e, s⟩ := c
    cases e <;> rfl

/-- The history of a valid adversary is a run. -/
theorem ReachedSF.run {A : SAdversary} (hA : ValidSF img os hw A) {h : List SChoice} (hr : ReachedSF img os hw A h) :
    SRun img os hw (SState.start os) (traceOf os h) (lastS os h) := by
  induction hr with
  | nil => exact .nil _
  | @step h d hd hr ih =>
    show SRun img os hw _ (traceOf os (h ++ [pickSF img os hw A h d])) (lastS os (h ++ [pickSF img os hw A h d]))
    rw [traceOf_snoc, lastS_snoc]
    rcases hA.2 h d hr hd with ⟨h1, h2⟩ | ⟨e, h1, h2⟩
    · rw [h1, h2]
      exact (List.append_nil _).symm ▸ ih
    · rw [h1]
      exact ih.snoc h2

end Gabbro.Core.S

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal

variable {I : Img} {T : Mid → Due → Pt → Prop} {o : Mid} {d₀ : Due} {img : S.SImage} {os : S.Os} {hw : S.SHw}
  {s : S.SState} {tr : S.STrace} {ℓ : Nat}

/-- No running thread of the image is at an access that is not mapped: it could trap. -/
theorem Tells.mapped (R : Runs I T o d₀) (H : Host I img os hw) (h : Tells I T o img tr s) : S.NoBadAccess img s := by
  intro k t a hk hd hc hb
  obtain ⟨u, d, t₁, h1, h2⟩ := h.on
  obtain ⟨rfl, rfl⟩ := h1.unique hk
  obtain ⟨j, hj, _, _, h3, h4⟩ := h1.safe R H hd
  rcases hc with ⟨g, hc⟩ | ⟨g, hc⟩ | ⟨g, hc⟩ | ⟨g, hc⟩ | hc
  · exact h3 _ g (.inl (Option.some.inj (hj.symm.trans hc))) hb
  · exact h3 _ g (.inr (Option.some.inj (hj.symm.trans hc))) hb
  all_goals
    obtain rfl := Option.some.inj (hj.symm.trans hc)
    rcases h4 with ⟨_, _, h4⟩ | h4 | h4 <;> cases h4

/-- Where everything is public and nothing is drawn, noninterference in probability holds. -/
theorem drawn_secure (R : Runs I T o d₀) (H : Host I img os hw) (b : Bare img.decl)
    (ht : ∀ {tr s}, S.SRun img os hw (S.SState.start os) tr s → S.OutsideKeeps tr img hw hw.confined →
      Tells I T o img tr s) (hv : ∀ rip e, img.reveals rip e = false) (hq : ∀ q, img.decl.qlabel q = 0)
    (hp : ∀ c, img.decl.partyLabel c = 0) (hl : ∀ d, img.decl.level d = 0) (hc : ∀ a i, img.code a = some i →
      tame i = true) (ha : ∀ a, Marking (img.ann a)) : S.ProbSecure img os hw ℓ := by
  refine S.probSecure_public ⟨⟨fun q => by rw [hq, Nat.zero_and], fun c => by rw [hp, Nat.zero_and],
    fun d => by rw [hl, Nat.zero_and], fun rip _ _ l _ _ h => ?_, fun ⟨_, _, _, _, h⟩ => ?_⟩, H.stableHw, H.noRestore,
    fun A h hA hr => (ht (hr.run hA) (hA.1 h hr)).mapped R H⟩ (fun r e => ?_) fun q ws h h' => ?_
  · rcases ha rip with h1 | h1 | h1 | h1 | h1 | h1 <;> cases h1.symm.trans h <;> exact Nat.zero_and ℓ
  · cases hc _ _ h
  · rw [H.told, hv]
  · exact absurd (h.symm.trans (b.random q)) h'

end Gabbro.Core.Lang.M0a.OnS
