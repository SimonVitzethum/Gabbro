module

public import Core.Lang.M0a.Proofs.Image.Run.Program
public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Calm.Base

/-
  Every run of the image of a small text on quiet hardware tells the story of its lines, whether the checker accepts the
  text or not: the lines only have to keep to their arrays and to the roles of their registers. So what a refused text
  sends in any run is read off its lines.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

/-- Hardware on which nothing happens but what the program does. -/
structure QuietHw (hw : S.SHw) : Prop where
  own : OwnHw hw
  faults : hw.faults = false
  intact : hw.imageIntact = true
  resident : hw.residentPrivate = true
  physical : hw.noPhysicalObservation = true
  told : hw.freeTold = fun _ _ => false

theorem calm_quiet (p : String) : QuietHw (calmHw p false) := ⟨calm_own _ _, rfl, rfl, rfl, rfl, rfl⟩

/-- The image with a host whose path to the outside is not blind: S steps on it alike. -/
noncomputable def openOf (img : S.SImage) : S.SImage := { img with io := S.genericContract.io }

/-- The image holds the lines `k`, alone and without parties, and its host is the generic one. -/
structure Mirrors (k : KCode) (img : S.SImage) (os : S.Os) : Prop where
  code : ∀ l, img.code l = (k.fullImage[l]?).map Prod.fst
  ann : ∀ l, img.ann l = (k.fullImage[l]?).bind Prod.snd
  encodes : ∀ x ∈ k.fullImage, x.1.encodable = true
  starts : img.decl.ctxOf 0 = some 0
  small : k.slots ≤ 2 ^ 28
  own : k.slots ≠ 0 → ∃ n, 8 * k.slots ≤ n ∧ (8 * OnS.ownWord, n) ∈ os.loaded
  outside : ∀ c, img.decl.outside c = false
  device : ∀ c, img.decl.device c = false
  hosted : ∀ hw : S.SHw, hw.freeTold = (fun _ _ => false) → OnS.Hosted (openOf img) os hw

/-- The lines keep to their arrays and to the roles of their registers. -/
structure Ruled (k : KCode) (M : Nat) (ro : Nat → OnS.Role) : Prop where
  roles : OnS.By ro .no k
  firm : ∀ r, ro r ≠ .loose
  closes : OnS.Closes k
  fine : Fine (OnS.Sound none M) (fun _ => True) Regs.zero k

/-- What the run shows is the story of the lines, and every call is one of the first thread, in context `0`. -/
structure Recounted (k : KCode) (img : S.SImage) (tr : S.STrace) : Prop where
  told : ∃ N u, OnS.Told (OnS.Mid.first k) (tr.filterMap (OnS.shownBy (openOf img))) N u
  own : ∀ q ∈ tr, ∀ j n args r ps, q.2 = .call j n args r ps → n ≠ 8 ∧
    (q.1.threads j).bind (fun t => img.decl.ctxOf t.entry) = some 0

section follows

variable {k : KCode} {M : Nat} {ro : Nat → OnS.Role} {img : S.SImage} {os : S.Os} {hw : S.SHw}

theorem Mirrors.host (A : Mirrors k img os) (Q : QuietHw hw) : OnS.Host (OnS.treeImg k) (openOf img) os hw := by
  refine ⟨A.hosted hw Q.told, A.code, A.ann, fun l i h => ?_, A.starts, A.small, A.own, fun c hc => ?_, Q.faults,
    Q.own.cpu, Q.own.stable, Q.own.reset, Q.intact, Q.own.und, Q.resident, Q.physical, Q.own.restores,
    OnS.treeImg_alone _⟩
  · have h : img.code l = some i := h
    rw [A.code l] at h
    obtain ⟨x, h1, rfl⟩ := Option.map_eq_some_iff.mp h
    exact A.encodes x (List.mem_of_getElem? h1)
  · rcases hc with h | h
    · exact Bool.noConfusion ((A.outside c).symm.trans h)
    · exact Bool.noConfusion ((A.device c).symm.trans h)

theorem Ruled.runs (R : Ruled k M ro) (hs : k.slots ≤ 2 ^ 28) :
    ∃ T, OnS.Runs (OnS.treeImg k) T (OnS.Mid.first k) (.first k.slots) := by
  have hl : OnS.Slack k ro := fun r h => absurd h (R.firm r)
  refine ⟨OnS.Rel (OnS.treePlan k ro hl) M, fun q hq => OnS.start_leads hs R.roles R.fine R.closes hl hq,
    fun _ _ _ => OnS.goes_on rfl, fun _ _ _ h => h.over, rfl, fun b n => ?_⟩
  rw [OnS.Due.first]
  split <;> exact ⟨nofun, nofun⟩

theorem opened {s₀ s : S.SState} {tr : S.STrace} (h : S.SRun img os hw s₀ tr s) :
    S.SRun (openOf img) os hw s₀ tr s := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih => exact .cons h ih

/-- **Every run of the image tells the story of its lines.** -/
theorem Mirrors.recounted (A : Mirrors k img os) (R : Ruled k M ro) (Q : QuietHw hw) {tr : S.STrace}
    (hr : S.Runs img os hw tr) : Recounted k img tr := by
  obtain ⟨T', R'⟩ := R.runs A.small
  have H := A.host Q
  obtain ⟨⟨s, hs⟩, ho⟩ := hr
  have none' : ∀ {c}, ¬ (img.decl.outside c = true ∨ img.decl.device c = true) := fun h => by
    rw [A.outside, A.device] at h
    rcases h with h | h <;> cases h
  have ho' : S.OutsideKeeps ([] ++ tr) (openOf img) hw hw.confined :=
    ⟨fun i s c a v h => (none' (ho.1 i s c a v h).1).elim, fun i s c a h => (none' (ho.2 i s c a h).1).elim⟩
  obtain ⟨h1, h2⟩ := OnS.tells_run R' H (opened hs) (OnS.tells_start R' H) ho'
  refine ⟨?_, fun q hq j n args r ps he => ?_⟩
  · obtain ⟨u, d, t, -, w, h3, -⟩ := h1.on
    rw [OnS.exchangesAll_eq] at h3
    exact ⟨_, w, h3⟩
  · have h3 := h1.calls q hq j n args r ps he
    refine ⟨fun h => ?_, ?_⟩
    · rcases h3 with h' | h' | h' | ⟨h', -⟩ | h' | h' <;> omega
    · obtain ⟨a, b, rfl⟩ := List.append_of_mem hq
      obtain ⟨u, d, t, h4, -⟩ := (h2 a q b rfl).on
      obtain ⟨x, hx⟩ := List.getElem?_of_mem hq
      obtain ⟨s'', hx⟩ := step_of hs x q.1 q.2 hx
      rw [he] at hx
      cases hx with
      | call h5 =>
        obtain ⟨rfl, rfl⟩ := h4.unique h5
        rw [h5]
        show img.decl.ctxOf _ = _
        rw [h4.entry]
        exact A.starts

/-- Without a party the rule for the outside asks nothing. -/
theorem Mirrors.keeps (A : Mirrors k img os) {tr : S.STrace} {hw' : S.SHw} {c c' : Nat → Bool}
    (h : S.OutsideKeeps tr img hw c) : S.OutsideKeeps tr img hw' c' := by
  have none' : ∀ {c}, ¬ (img.decl.outside c = true ∨ img.decl.device c = true) := fun h => by
    rw [A.outside, A.device] at h
    rcases h with h | h <;> cases h
  exact ⟨fun i s c a v h' => (none' (h.1 i s c a v h').1).elim, fun i s c a h' => (none' (h.2 i s c a h').1).elim⟩

/-- No comparison of the image is revealed. -/
theorem Mirrors.silent (A : Mirrors k img os) (a : Nat) (e : Nat × Nat) : img.reveals a e = false := by
  have h1 := A.ann a
  unfold S.SImage.reveals
  split
  · rename_i h2 _
    rw [h2] at h1
    obtain ⟨x, h3, h4⟩ := Option.bind_eq_some_iff.mp h1.symm
    have h5 := (wide_full k x (List.mem_of_getElem? h3)).1
    rw [h4] at h5
    cases h5
  · rfl

/-- The hardware on which the secret-free run of the leg on secrets runs is the same. -/
theorem Mirrors.told_same (A : Mirrors k img os) (Q : QuietHw hw) : { hw with freeTold := img.reveals } = hw :=
  OnS.told_same Q.told A.silent

end follows

section host

theorem hosted_of {c : S.OsContract} (h : ∀ x, c.persistent x = false) (h1 : c.spawnCall = 3) (h2 : c.exitCall = 4)
    {img : S.SImage} {hw : S.SHw} (ht : hw.freeTold = fun _ _ => false) : OnS.Hosted (openOf img) (hostFor c) hw :=
  ⟨rfl, ⟨_, S.osOk_generic { c with io := S.genericContract.io } (.inl rfl) h1 h2, rfl, h1, h2⟩, h, rfl, ht⟩

/-- What the declarations and the lines of a text have to be, so that its runs follow them. -/
structure Modest (M : CodeModel) (k : KCode) (p : String) : Prop where
  alone : k.whole.alone = true
  encodes : ∀ x ∈ k.whole.fullImage, x.1.encodable = true
  small : k.whole.slots ≤ 2 ^ 28
  own : k.whole.slots ≠ 0 → ∃ n, 8 * k.whole.slots ≤ n ∧ (8 * OnS.ownWord, n) ∈ M.loaded p
  outside : ∀ c, (M.simage p).decl.outside c = false
  device : ∀ c, (M.simage p).decl.device c = false
  durable : durableOfText p = none

theorem Modest.follows {M : CodeModel} {k : KCode} {p : String} (A : Modest M k p)
    (h0 : (M.simage p).decl.ctxOf 0 = some 0)
    (h1 : ∀ l, (M.simage p).code l = (k.whole.fullImage[l]?).map Prod.fst)
    (h2 : ∀ l, (M.simage p).ann l = (k.whole.fullImage[l]?).bind Prod.snd)
    (h4 : ∀ x, (M.scontract p).persistent x = false) :
    Mirrors k.whole (M.simage p) (hostFor (M.scontract p)) := by
  have h5 : (M.scontract p).loaded = M.loaded p := by
    unfold CodeModel.scontract
    rfl
  have h : (M.scontract p).spawnCall = 3 ∧ (M.scontract p).exitCall = 4 := by
    show (contractOf p).spawnCall = 3 ∧ (contractOf p).exitCall = 4
    unfold contractOf
    match osOfText p with
    | 0 | 1 | _ + 2 => exact ⟨rfl, rfl⟩
  refine ⟨h1, h2, A.encodes, h0, A.small, fun h => ?_, A.outside, A.device, fun hw ht => ?_⟩
  · show ∃ n, _ ∧ _ ∈ (M.scontract p).loaded
    rw [h5]
    exact A.own h
  · generalize M.scontract p = c at h4 h ⊢
    exact hosted_of h4 h.1 h.2 ht

theorem Speaks.follows {ds : List DeclLine} {k : KCode} {p : String} (T : Speaks ds k p) (A : Modest stage k p) :
    Mirrors k.whole (stage.simage p) (textHost p) := by
  have hc : srules.code p = k.whole.fullImage := T.code.trans (if_pos A.alone)
  refine A.follows T.starts (fun l => (image_of hc l).1) (fun l => (image_of hc l).2) (fun x => ?_)
  show (match durableOfText p with | some (b, n) => decide (8 * b ≤ x ∧ x < 8 * b + 8 * n) | none => false) = false
  rw [A.durable]

end host

end Gabbro.Core.Lang.M0a
