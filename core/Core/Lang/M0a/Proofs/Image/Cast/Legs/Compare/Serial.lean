module

public import Core.Lang.M0a.Proofs.Image.Cast.Text.Kept
public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Compare.Apart
public import Core.Lang.M0a.Proofs.Image.Compare.Code
public import Core.Lang.M0a.Proofs.Image.Compare.Serial
public import Core.Lang.M0a.Proofs.Image.Compare.Draw

/-
  Sequential consistency and portability of the image of a program that starts contexts (`Prog.Ok.crew_serial`). Its
  runs have no race, so each step keeps clear of what other threads have under way; and each run has a twin on every
  processor with the same crashes whose stores reach memory at once. The lines of a lock need no more: they reach its
  words by locked instructions alone, which wait until nothing of their thread is under way.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (bufOf bufOf_some access_at)

variable {p : Prog} {os : S.Os} {hw : S.SHw}

/-- What stands from the start of a form of a text on reads only what a thread that starts knows. -/
theorem fine_starts {T : String → SCode} : ∀ (fs : List String) (l off : Nat), (∀ f ∈ fs, Fine (T f)) →
    ∀ x ∈ S.formStarts T l off fs, off ≤ x.2 ∧ check .start ((S.layout T off fs).drop (x.2 - off)) = true
  | [], _, _, _ => nofun
  | f :: fs, l, off, h => fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨Nat.le_refl _, ?_⟩
      rw [Nat.sub_self]
      exact (fine_layout (f :: fs) off h).1
    · obtain ⟨h1, h2⟩ := fine_starts fs _ _ (fun g hg => h g (List.mem_cons_of_mem _ hg)) x hx
      refine ⟨(Nat.le_add_right _ _).trans h1, ?_⟩
      obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le h1
      rw [hy, Nat.add_sub_cancel_left] at h2
      have h0 : S.layout T off (f :: fs) = place off (T f) ++ S.layout T (off + (T f).length) fs := rfl
      rw [hy, Nat.add_assoc, Nat.add_sub_cancel_left, h0,
        show (T f).length + y = (place off (T f)).length + y by rw [place_length], drop_past]
      exact h2

/-- A context the declarations tell begins at address `0` or at the code of a form. -/
theorem ctx_starts {R : S.Rules} {t : String} {es : List (Nat × Nat × Nat)} {a : Nat × Nat} {c : Nat}
    (hc : R.ctxOf t es a = some c) : a.1 = 0 ∨ ∃ y ∈ S.formStarts R.template 0 0 (R.forms t), y.2 = a.1 := by
  rw [S.Rules.ctxOf] at hc
  split at hc
  · next x hx =>
    have h1 := List.find?_some hx
    obtain ⟨y, h2, h3⟩ := Option.map_eq_some_iff.mp (beq_iff_eq.mp h1)
    exact .inr ⟨y, List.mem_of_find?_eq_some h2, h3⟩
  · by_cases h1 : a.1 = 0
    · exact .inl h1
    · cases (if_neg h1).symm.trans hc

/-- Where a context begins, a thread that starts knows enough. -/
theorem enough_ctx {t : String} (h : ∀ f ∈ formsOf t, Fine (template f)) {es : List (Nat × Nat × Nat)} {a : Nat × Nat}
    {c : Nat} (hc : srules.ctxOf t es a = some c) : Enough t a.1 .start := by
  refine ⟨rfl, ?_⟩
  rcases ctx_starts hc with h1 | ⟨y, h2, h3⟩
  · rw [h1, List.drop_zero]
    exact (fine_code h).1
  · rw [srules_template, srules_forms] at h2
    rw [S.Rules.code, srules_template, srules_forms, ← h3]
    exact (fine_starts (T := template) _ 0 0 h y h2).2

section program

variable (hp : p.Ok) (hc : p.code.alone = false) (M : CodeModel) (hr : M.srules = srules) (ho : M.ownMemory = ownMemory)

include hp hc in
/-- The code of each context reads only what is known. -/
theorem Prog.Ok.fine_forms : ∀ f ∈ formsOf p.text, Fine (template f) := by
  obtain ⟨f, gs, h1, h2, _, h3, h4⟩ := Prog.Ok.forms_crew hp hc
  rw [h1]
  intro g hg
  rcases List.mem_cons.mp hg with rfl | hg
  · rw [h2]
    exact fine_main _
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
    obtain ⟨g', h5, h6⟩ := h4 i _ (List.getElem?_eq_getElem (h3 ▸ hi))
    cases (List.getElem?_eq_getElem hi).symm.trans h5
    rw [h6]
    exact fine_worker _

include hp hc hr ho

/-- A locked instruction works on a whole word. -/
theorem Prog.Ok.crew_even (hm : M.lockMemory = lockMemory) (hos : S.OsOk (M.scontract p.text) os)
    (hh : M.hwOkS p.text hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M.simage p.text) os hw (S.SState.start os) tr s)
    (hout : S.OutsideKeeps tr (M.simage p.text) hw hw.confined) {i : Nat} {x : S.SAccess}
    (hx : tr.access (M.simage p.text) i = some x) (hl : x.locked = true) : x.addr % 8 = 0 := by
  have b : Bare (M.simage p.text).decl := by
    rw [simage_decl]
    exact sdecl_bare M hp.headed
  have hq : ∀ q, (M.simage p.text).decl.qlabel q = 0 := fun q => by
    rw [simage_decl]
    exact hp.headed.label q
  obtain ⟨_, _, _, h, _⟩ := Prog.Ok.crew_history hp hc M hr ho hos hh hrun hout
  have C := Prog.Ok.crowded M hr ho hp hc hos hh hrun hout
  have O := Prog.Ok.cast hp hc M hr ho hos hh
  have hls : lockMemory p.text = (M.simage p.text).decl.locks := (congrFun hm _).symm
  exact (Cast.on_lock O (Prog.Ok.orders hp) (hls ▸ Prog.Ok.plots hp hc) (Prog.Ok.racked hp) hos.disjointMaps h
    (hls ▸ Prog.Ok.grounds hp hc) hos.loads.symm b.persistent
    (lflows_zero (b := 0) (C.writeLabel (O.code 0 p.zero_context) hq (main_wiping hp hc) b.persistent hrun i))
    hx hl).2.1

/-- **No step of a run comes in the way of what other threads have under way.** -/
theorem Prog.Ok.crew_suits (hm : M.lockMemory = lockMemory) (hos : S.OsOk (M.scontract p.text) os)
    (hh : M.hwOkS p.text hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M.simage p.text) os hw (S.SState.start os) tr s)
    (hout : S.OutsideKeeps tr (M.simage p.text) hw hw.confined) :
    ∀ q ∈ tr, Suits (M.simage p.text) os (Enough p.text) q.1 q.2 := fun q hq => by
  obtain ⟨n, hq⟩ := List.getElem?_of_mem hq
  have hn := (List.getElem?_eq_some_iff.mp hq).1
  -- the run goes on by a step that touches nothing, so every step of it has one behind it
  have hrun' := hrun.snoc (S.SStep.evict (w := 0))
  have hq' : (tr ++ [(s, S.SEv.evict 0)])[n]? = some q := (List.getElem?_append_left hn).trans hq
  have hn' : n + 1 < (tr ++ [(s, S.SEv.evict 0)]).length := by
    rw [List.length_append]
    exact Nat.succ_lt_succ hn
  have hout' : S.OutsideKeeps (tr ++ [(s, S.SEv.evict 0)]) (M.simage p.text) hw hw.confined := by
    have C := Prog.Ok.crowded M hr ho hp hc hos hh hrun hout
    have no : ∀ q ∈ tr ++ [(s, S.SEv.evict 0)], (∀ c a v, q.2 ≠ .outside c a v) ∧ ∀ c a, q.2 ≠ .outsideRead c a :=
      fun q hq => by
        rcases List.mem_append.mp hq with hq | hq
        · have h := C.quiet q hq
          exact ⟨fun c a v he => h.elim (fun h => nomatch he.symm.trans h) (fun h => by rw [he] at h; exact h),
            fun c a he => h.elim (fun h => nomatch he.symm.trans h) (fun h => by rw [he] at h; exact h)⟩
        · cases List.mem_singleton.mp hq
          exact ⟨nofun, nofun⟩
    exact ⟨fun i s c a v hq => ((no _ (List.mem_of_getElem? hq)).1 c a v rfl).elim,
      fun i s c a hq => ((no _ (List.mem_of_getElem? hq)).2 c a rfl).elim⟩
  generalize htr : tr ++ [(s, S.SEv.evict 0)] = tr' at hrun' hq' hn' hout'
  have C := Prog.Ok.crowded M hr ho hp hc hos hh hrun' hout'
  have O := Prog.Ok.cast hp hc M hr ho hos hh
  have R := Prog.Ok.orders hp
  have hio : (M.simage p.text).io = (M.scontract p.text).io := by rw [CodeModel.simage, image_io]
  have hmap := fun n args r => (hos.mapsAgree n args r).trans (congrArg (fun io => S.SysIO.maps io n args r) hio.symm)
  have hun := fun n args => (hos.unmapsAgree n args).trans (congrArg (fun io => S.SysIO.unmaps io n args) hio.symm)
  have free := (Prog.Ok.crew_run hp hc M hr ho hm hos hh hrun' hout').raceFree
  have cold := S.Ledger.run_cold (firm_crew hp hc M hr ho hos hh) hrun'
  obtain ⟨_, _, _, h, _⟩ := Prog.Ok.crew_history hp hc M hr ho hos hh hrun' hout'
  obtain ⟨u, e⟩ := q
  have hi := Nat.lt_of_succ_lt hn'
  refine ⟨C.quiet_at hq', fun he h1 h2 h3 j hj q hq x h4 h5 => ?_, fun {k t l o r} he h1 h2 => ?_,
    fun he h1 j _ q hq x h2 h3 h4 => ?_, fun {k n' args r ps a len} he h1 j _ q hq x h2 h3 => ?_,
    fun {k n' args r ps} he => ?_, fun {k n' args r ps a sp j} he h1 h2 => ?_⟩
  · subst he
    exact C.apart hrun' free (C.drained hmap hun) cold hn' hq' h1 h2 h3 hj hq h4 h5
  · subst he
    exact Prog.Ok.crew_even hp hc M hr ho hm hos hh hrun' hout' (access_at hq' h1 h2) rfl
  · subst he
    cases (show _ = [] from (C.quiet_at hq').elim nofun id)
    obtain ⟨rfl, hP⟩ := h.passed n hi _ _ hq'
    rcases hP.goes with ⟨h9, _⟩ | ⟨_, h9, h10, _⟩
    · cases h9
    · exact hP.world.apart h9 (h10.mapped_free h1 ⟨h2, h3⟩) j q hq h4
  · subst he
    obtain ⟨_, _, _, _, _, _, _, _, T, _⟩ := Cast.at_turn O R h hq' nofun
    have h4 : len = 0 := (T.reads O h1).2
    rw [h4] at h3
    exact absurd h2 (Nat.not_le_of_lt h3)
  · subst he
    have h1 := (Cast.meek O R h hq').1
    cases h2 : os.stops n' args with
    | none => rfl
    | some x =>
      have h3 := ((hos.stops n' args x).mp h2).1
      rw [← hio, h1] at h3
      cases h3
  · subst he
    cases (show ps = [] from (C.quiet_at hq').elim nofun id)
    obtain ⟨⟨s₁, e₁⟩, hq₁⟩ : ∃ q, tr'[n + 1]? = some q := ⟨_, List.getElem?_eq_getElem hn'⟩
    obtain ⟨_, _, h3, hs⟩ := hrun'.before hq₁
    cases hq'.symm.trans h3
    obtain ⟨γ, h4, _⟩ := C.crowd _ (List.mem_of_getElem? hq₁)
    generalize hev : S.SEv.call k n' args r [] = e at hs
    cases hs with
    | @call _ _ t _ b1 =>
      injection hev with e1 e2 e3 e4 e5
      subst e1 e2 e3 e4 e5
      have hne : j ≠ k := fun h => by
        subst h
        rw [b1] at h2
        cases h2.1
      have h5 := (call_threads (os := os) (hw := hw) (s := u) (k := k) (t := t) (r := r) j).trans (if_neg hne)
      rw [h1] at h5
      dsimp only at h5
      rw [if_pos h2] at h5
      have h6 := h4 j _ h5
      rw [simage_ctx, hr] at h6
      exact enough_ctx (Prog.Ok.fine_forms hp hc) h6
    | _ => cases hev

/-- **A program that starts contexts runs as if its stores reached memory at once, and alike on every processor.** -/
theorem Prog.Ok.crew_serial (hm : M.lockMemory = lockMemory) (hos : S.OsOk (M.scontract p.text) os)
    (hh : M.hwOkS p.text hw) :
    S.SeqConsistent (M.simage p.text) os hw ∧ S.Portable (M.simage p.text) os hw := by
  have K := image_knows (Prog.Ok.fine_forms hp hc) M hr
  have H := hosted_crew hp M hr hos hh
  refine ⟨fun tr h _ => ?_, fun hw' tr _ _ _ hcr _ _ _ _ h => ?_⟩
  · obtain ⟨⟨_, hrun⟩, hout⟩ := h.1
    exact serial_run K H rfl hrun (Prog.Ok.crew_suits hp hc M hr ho hm hos hh hrun hout)
  · obtain ⟨⟨_, hrun⟩, hout⟩ := h.1
    obtain ⟨tr', h1, _, h2⟩ := serial_run K H hcr hrun (Prog.Ok.crew_suits hp hc M hr ho hm hos hh hrun hout)
    exact ⟨tr', h1, h2⟩

end program

end Gabbro.Core.Lang.M0a.OnS
