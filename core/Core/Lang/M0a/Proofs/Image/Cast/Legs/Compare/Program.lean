module

public import Core.Lang.M0a.Proofs.Image.Cast.Text.Kept
public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Compare.Asleep
public import Core.Lang.M0a.Proofs.Image.Compare.Program
public import Core.Trusted.Proofs.Ideal.MoveS.Rearranged

/-
  The guarantees on machine S that compare runs, for the image of a program that starts contexts: its secrets are kept,
  in single runs and in probability, and no unit of a thread is cut (`S.RefinesIdealS`), out of memory safety, disjoint
  regions and the marks of what others see.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal

variable {p : Prog} {os : S.Os} {hw : S.SHw} (hp : p.Ok) (hc : p.code.alone = false) (M : CodeModel)
  (hr : M.srules = srules) (ho : M.ownMemory = ownMemory)

include hp hc hr ho

/-- **No running thread stands at an access to memory that is not mapped**: it would trap, and no run does. -/
theorem Prog.Ok.crew_mapped (hos : S.OsOk (M.scontract p.text) os) (hh : M.hwOkS p.text hw) {tr : S.STrace}
    {s : S.SState} (hrun : S.SRun (M.simage p.text) os hw (S.SState.start os) tr s)
    (hout : S.OutsideKeeps tr (M.simage p.text) hw hw.confined) : S.NoBadAccess (M.simage p.text) s := by
  intro k t o hk hd hi hbad
  have C := Prog.Ok.crowded M hr ho hp hc hos hh hrun hout
  obtain ⟨γ, K, V, h, rfl, hstop, _⟩ := Prog.Ok.crew_history hp hc M hr ho hos hh hrun hout
  have hb : t.blocked = false := Bool.eq_false_iff.mpr fun hb => by
    have h1 := (Cast.asleep (Prog.Ok.cast hp hc M hr ho hos hh) h _ (Nat.le_refl _) k t hk hb).1
    rcases hi with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, _, h2⟩ | h2 <;> cases h1.symm.trans h2
  have henc : o.encodable = true := by
    have F := (firm_crew hp hc M hr ho hos hh).encodes
    rcases hi with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨l, _, h2⟩ | h2
    · exact F _ _ h2
    · exact F _ _ h2
    · have h3 := F _ _ h2
      cases l <;> first | exact h3 | exact (Bool.and_eq_true_iff.mp h3).2
    · exact F _ _ h2
  have hs := S.SStep.memTrap (code := (M.simage p.text).code) (os := os) (hw := hw) hk hd hb henc hi hbad
    (by rw [hstop]; exact nofun)
  have quiet : ∀ q ∈ tr ++ [(V tr.length, S.SEv.trap k)], (∀ c a v, q.2 ≠ .outside c a v) ∧
      ∀ c a, q.2 ≠ .outsideRead c a := fun q hq => by
    rcases List.mem_append.mp hq with hq | hq
    · exact ⟨fun c a v he => (C.quiet q hq).elim (fun h => nomatch he.symm.trans h) (fun h => by rw [he] at h; exact h),
        fun c a he => (C.quiet q hq).elim (fun h => nomatch he.symm.trans h) (fun h => by rw [he] at h; exact h)⟩
    · cases List.mem_singleton.mp hq
      exact ⟨nofun, nofun⟩
  have C' := Prog.Ok.crowded M hr ho hp hc hos hh (hrun.snoc hs)
    ⟨fun i s c a v hq => ((quiet _ (List.mem_of_getElem? hq)).1 c a v rfl).elim,
      fun i s c a hq => ((quiet _ (List.mem_of_getElem? hq)).2 c a rfl).elim⟩
  exact (C'.quiet _ (List.mem_append_right _ (.head _))).elim nofun id

/-- **The image of a program that starts contexts keeps its secrets**, in single runs, with and without time, and in
    probability. No text of today declares a secret, so each run is its own secret-free run. -/
theorem Prog.Ok.crew_secure (hos : S.OsOk (M.scontract p.text) os) (hh : M.hwOkS p.text hw) :
    (∀ ℓ, S.Secure (M.simage p.text) os hw ℓ false) ∧ (∀ ℓ, S.Secure (M.simage p.text) os hw ℓ true) ∧
      ∀ ℓ, S.ProbSecure (M.simage p.text) os { hw with freeTold := (M.simage p.text).reveals } ℓ := by
  obtain ⟨told₀, -, -, h29, -, -, -, -, -, h27, -⟩ := prog_hw M hp hh
  have C₀ := Prog.Ok.crowded M hr ho hp hc hos hh (.nil _) ⟨nofun, nofun⟩
  have b : Bare (M.simage p.text).decl := by
    rw [simage_decl]
    exact sdecl_bare M hp.headed
  have told : { hw with freeTold := (M.simage p.text).reveals } = hw := told_same told₀ C₀.no_reveal
  have label : ∀ q, (M.simage p.text).decl.qlabel q = 0 := fun q => by
    rw [simage_decl]
    exact hp.headed.label q
  have level : ∀ d, (M.simage p.text).decl.level d = 0 := fun d => by
    rw [simage_decl, sdecl_level]
    exact hp.headed.level d
  have mine : ∀ tr, S.Runs (M.simage p.text) os hw tr → ∀ q ∈ tr, ∀ c a v, q.2 ≠ .outside c a v :=
    fun tr h q hq c a v he => by
      obtain ⟨⟨_, h1⟩, h2⟩ := h
      rcases (Prog.Ok.crowded M hr ho hp hc hos hh h1 h2).quiet q hq with h3 | h3 <;> rw [he] at h3 <;> cases h3
  refine ⟨fun _ => secure_self told label mine, fun _ => secure_self told label mine, fun _ => ?_⟩
  rw [told]
  refine drawn_secure b told₀ h29 h27 (fun h1 h2 => Prog.Ok.crew_mapped hp hc M hr ho hos hh h1 h2) C₀.no_reveal label
    (fun c => ?_) level (fun ⟨_, _, _, _, h⟩ => by cases C₀.code _ _ h) fun rip b s l k p h => ?_
  · rw [S.SDecl.partyLabel]
    split
    · exact level _
    · rw [simage_decl, sdecl_clearance]
      exact hp.headed.clearance c
  · have h1 := C₀.ann rip
    rw [h] at h1
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp h1).1

/-- **No unit of a thread is cut**: between two visible steps of a thread no other touches what it touches. -/
theorem Prog.Ok.crew_refines (hm : M.lockMemory = lockMemory) (hos : S.OsOk (M.scontract p.text) os)
    (hh : M.hwOkS p.text hw) : S.RefinesIdealS (M.simage p.text) os hw := by
  rintro tr ⟨⟨⟨s, hrun⟩, hout⟩, _⟩
  have G := Prog.Ok.crew_run hp hc M hr ho hm hos hh hrun hout
  have hio : (M.simage p.text).io = (M.scontract p.text).io := by rw [CodeModel.simage, image_io]
  obtain ⟨-, -, -, -, h30, -⟩ := prog_hw M hp hh
  refine ⟨hrun.whole G.memSafe G.disjoint G.sharedMarked (fun i s hq => ?_)
    (fun n args r => (hos.mapsAgree n args r).trans (by rw [hio]))
    (fun n args => (hos.unmapsAgree n args).trans (by rw [hio])) hos.loads
    (fun hist n args view mapped r ps h p hp => by
      rw [hio]
      exact (hos.stores hist n args view mapped r ps h p hp).2.2) h30,
    hrun.regionsWhole G.memSafe G.disjoint G.sharedMarked⟩
  exact ((Prog.Ok.crowded M hr ho hp hc hos hh hrun hout).quiet_at hq).elim nofun id

end Gabbro.Core.Lang.M0a.OnS
