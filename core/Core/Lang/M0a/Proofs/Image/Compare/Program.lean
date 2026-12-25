module

public import Core.Lang.M0a.Proofs.Image.Legs.Program
public import Core.Lang.M0a.Proofs.Image.Compare.Draw
public import Core.Lang.M0a.Proofs.Image.Compare.Code
public import Core.Lang.M0a.Proofs.Image.Compare.Serial

/-
  The guarantees on machine S that compare runs, for the image of every accepted text, in the wording of `S.ImageKept`.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

theorem sdecl_level (M : CodeModel) (t : String) (d : Nat) : (M.sdeclOf t).level d = levelOfText t d := rfl

theorem sdecl_clearance (M : CodeModel) (t : String) (c : Nat) :
    (M.sdeclOf t).clearance c = (Decl.ofText t).clearance c := rfl

theorem Asked.other {n m : Nat} {args : List Nat} (h : Asked n args) (hm : m = 3 ∨ m = 8) : n ≠ m := by
  rcases h with h | h | h | ⟨h, _⟩ | h | h <;> rcases hm with rfl | rfl <;> rw [h] <;> exact nofun

/-- The code of the text of a program of one context. -/
theorem template_alone {p : Prog} (hp : p.Accepted) : template p.text = p.code.fullImage := by
  rw [template, readCode_text hp, Option.elim_some, headed_text (h := p.headLines) headLines_ne hp.text_eq
    (code_lines_ne p), KCode.alone_of hp.code_plain]
  rfl

/-- One thread runs alone, so no other has anything under way. -/
theorem Seen.suits {Fit : Nat → Know → Prop} {img : S.SImage} {os : S.Os} {hw : S.SHw} {tr : S.STrace} {s : S.SState}
    (H : Hosted img os hw) (h : Seen img tr s) (hrun : S.SRun img os hw (S.SState.start os) tr s) :
    ∀ q ∈ tr, Suits img os Fit q.1 q.2 := fun q hq => by
  obtain ⟨t, h1, _⟩ := h.alone q hq
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hq
  obtain ⟨_, hs⟩ := step_at hrun _ _ _ (split_at hi)
  have ho := h.own q hq
  have hc := h.calls q hq
  obtain ⟨s, e⟩ := q
  have zero : ∀ {k t'}, s.threads k = some t' → k = 0 := fun {k t'} h2 => by
    rw [show s.threads = _ from h1] at h2
    by_cases h3 : k = 0
    · exact h3
    · cases (if_neg h3).symm.trans h2
  have other : ∀ {k j}, k = 0 → j ≠ k → ∀ p, p ∉ S.Ledger.bufOf s j := fun {k j} h2 hj p hp => by
    rw [S.Ledger.bufOf, show s.threads = _ from h1] at hp
    dsimp only at hp
    rw [if_neg (h2 ▸ hj)] at hp
    cases hp
  have calls : ∀ {k n args r ps}, e = .call k n args r ps → k = 0 ∧ Asked n args := fun he =>
    ⟨by subst he; exact ho, hc _ _ _ _ _ he⟩
  refine ⟨?_, fun he h2 _ _ j hj p hp => absurd hp (other (zero h2) hj p), fun _ h2 h3 => ?_,
    fun he _ j hj p hp => absurd hp (other (calls he).1 hj p),
    fun he _ j hj p hp => absurd hp (other (calls he).1 hj p),
    fun {k n args r ps} he => ?_, fun {k n args r ps a sp j} he h2 _ => ?_⟩
  · cases hs with
    | call _ _ _ _ _ _ _ _ _ hans => exact .inr (H.stores hans)
    | crash => exact .inl rfl
    | _ => first | exact .inr trivial | exact absurd ho id
  · cases h.code _ _ h3
  · obtain ⟨c, h3, h4, _⟩ := H.keeps
    cases h5 : os.stops n args with
    | none => rfl
    | some x =>
      have h6 := ((h3.stops _ _ _).mp h5).1
      rw [h4] at h6
      exact absurd ((decide_eq_true_iff (p := n = 8)).mp h6) ((calls he).2.other (.inr rfl))
  · obtain ⟨c, h3, _, h4, _⟩ := H.keeps
    exact absurd ((h3.spawns _ _ _ _ _ h2).1.trans h4) ((calls he).2.other (.inl rfl))

variable (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t) (hr : M.srules = srules) (ho : M.ownMemory = ownMemory)

include ha hr ho

/-- The image of an accepted text keeps its secrets, in single runs and in probability, runs as if its stores reached
    memory at once, runs alike on every processor, and takes no step apart that must be whole. -/
theorem image_compared {t : String} (ht : M.accepts t) {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M.scontract t) os)
    (hh : M.hwOkS t hw) : (∀ ℓ, S.Secure (M.simage t) os hw ℓ false) ∧ (∀ ℓ, S.Secure (M.simage t) os hw ℓ true) ∧
      (∀ ℓ, S.ProbSecure (M.simage t) os { hw with freeTold := (M.simage t).reveals } ℓ) ∧
      S.SeqConsistent (M.simage t) os hw ∧ S.Portable (M.simage t) os hw ∧ S.RefinesIdealS (M.simage t) os hw := by
  rw [ha] at ht
  obtain ⟨p, hp, rfl⟩ := accepts_program ht
  have H := prog_host M hr ho hp hos hh
  have K : Knows (M.simage p.text) (Enough p.text) := image_knows (fun f hf => by
    rw [formsOf_one hp.noEntry] at hf
    rw [List.mem_singleton.mp hf, template_alone hp]
    exact fine_full _) M hr
  have seen : ∀ {tr s}, S.SRun (M.simage p.text) os hw (S.SState.start os) tr s →
      S.OutsideKeeps tr (M.simage p.text) hw hw.confined → Seen (M.simage p.text) tr s := prog_seen M hr ho hp hos hh
  have h0 : Seen (M.simage p.text) [] (S.SState.start os) := seen (.nil _) ⟨nofun, nofun⟩
  have b : Bare (M.simage p.text).decl := by
    rw [simage_decl]
    exact sdecl_bare M hp.headed
  have told : { hw with freeTold := (M.simage p.text).reveals } = hw := told_same H.told (h0.no_reveal b)
  have own : ∀ tr, S.Runs (M.simage p.text) os hw tr → ∀ q ∈ tr, Own q.2 := fun _ h => by
    obtain ⟨⟨_, h1⟩, h2⟩ := h
    exact (seen h1 h2).own
  have label : ∀ q, (M.simage p.text).decl.qlabel q = 0 := fun q => by
    rw [simage_decl]
    exact hp.headed.label q
  obtain ⟨T, R, tells⟩ := prog_tells M hr ho hp
  have mine : ∀ tr, S.Runs (M.simage p.text) os hw tr → ∀ q ∈ tr, ∀ c a v, q.2 ≠ .outside c a v :=
    fun tr h q hq c a v he => by
      have h1 := own tr h q hq
      rw [he] at h1
      exact h1
  refine ⟨fun _ => secure_self told label mine, fun _ => secure_self told label mine, fun _ => ?_,
    fun tr h _ => ?_, fun hw' tr _ _ _ hcr _ _ _ _ h => ?_, own_refines H.persistent own⟩
  · rw [told]
    have level : ∀ d, (M.simage p.text).decl.level d = 0 := fun d => by
      rw [simage_decl, sdecl_level]
      exact hp.headed.level d
    refine drawn_secure b H.told H.stableHw H.noRestore (fun h1 h2 => (tells hos hh h1 h2).1.mapped R H)
      (h0.no_reveal b) label (fun c => ?_) level (fun ⟨_, _, _, _, h⟩ => by cases h0.code _ _ h)
      fun rip _ _ l _ _ h => ?_
    rotate_left
    · rcases h0.ann rip with h1 | h1 | h1 | h1 | h1 | h1 <;> cases h1.symm.trans h <;> rfl
    rw [S.SDecl.partyLabel]
    split
    · exact level _
    · rw [simage_decl, sdecl_clearance]
      exact hp.headed.clearance c
  · obtain ⟨⟨_, hrun⟩, hout⟩ := h.1
    exact serial_run K H.toHosted rfl hrun ((seen hrun hout).suits H.toHosted hrun)
  · obtain ⟨⟨_, hrun⟩, hout⟩ := h.1
    obtain ⟨tr', h1, _, h2⟩ := serial_run K H.toHosted hcr hrun ((seen hrun hout).suits H.toHosted hrun)
    exact ⟨tr', h1, h2⟩

end Gabbro.Core.Lang.M0a.OnS
