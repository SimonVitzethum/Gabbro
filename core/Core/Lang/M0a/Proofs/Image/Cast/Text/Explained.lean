module

public import Core.Lang.M0a.Proofs.Image.Cast.Back.Explains
public import Core.Lang.M0a.Proofs.Image.Cast.Text.Legs
public import Core.Lang.M0a.Proofs.Image.Cast.Text.Marks
public import Core.Lang.M0a.Proofs.Image.Cast.Text.Once
public import Core.Lang.M0a.Proofs.Image.Cast.Text.Registers
public import Core.Lang.M0a.Proofs.Image.OnA.Realises

/-
  **Every run of the image of a program in order that starts contexts, on machine S, is explained by a run of machine
  A** (`Prog.Ok.crew_explained`), and so in the wording of the goal (`crew_realises`): the same exchanges with the
  outside in one order, the same marks of each context, the same contexts started and ended, no fault, and no question
  the lines did not ask. The program has no lock.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

variable {p : Prog}

namespace OnS

/-- Whatever the memory that lasts holds, a start of a program that declares none is admissible. -/
theorem at_admissible (dom : Ctx → Domain) (w : Loc → Nat) : AdmissibleStart (State.at dom none w) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

section start

variable {code : Code} {decl : Decl} {h : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {P : Nat → Nat} {G : Rig}
  {dom : Ctx → Domain}

theorem startA_begins (hm : decl.outside 0 = false) (w : Loc → Nat) : Begins code decl h (startA code dom w) :=
  ⟨.empty hm (fun _ => rfl) rfl (fun _ => rfl) (fun _ => rfl) rfl rfl fun _ => rfl, fun _ => rfl,
    fun _ _ _ h => (by cases h.1), rfl, fun _ => .inr rfl, fun _ => rfl, fun _ _ _ h => by cases h.1⟩

/-- At the start of machine A on which something may be found each context is at its first line. -/
theorem ByA.Stage.first (hG : G.Ok code decl h ρ t W) (hm : decl.outside 0 = false) (w : Loc → Nat)
    (ha : G.Alive code decl h (fun _ => []) (startA code dom w)) :
    Stage G code decl h ρ t W P (startA code dom w) (fun _ => [])
      (fun c => Mid.first (G.tree c) (Regs.begin (G.gifts c))) Shelf.new (startA code dom w) := by
  have hb : Begins code decl h (startA code dom w) := startA_begins hm w
  obtain ⟨h1, h2⟩ := Scene.begin (P := P) hG (hb.world.many hG.calm.main) (fun _ => rfl)
    (fun c _ => .of_ctl (hb.ended c) (hb.bare c) (hb.ctl c) nofun fun _ => hb.places) (fun _ _ _ => rfl) rfl rfl
    (fun _ => rfl) nofun ha
  exact ⟨h1, h2, fun _ _ _ => ⟨fun h => h, fun _ => trivial⟩⟩

theorem startA_free (hm : decl.outside 0 = false) (w : Loc → Nat) : Tidy decl.outside (startA code dom w).ref ∧
    (startA code dom w).ref.dom = dom ∧ Unlocked (startA code dom w).ref ∧
      (∀ l, (startA code dom w).ref.lockRank l = none) ∧ (∀ c, (startA code dom w).ref.held c = []) ∧
        (startA code dom w).ref.serving = (startA code dom w).ref.nextTicket :=
  ⟨free_tidy hm (at_admissible _ w) rfl, rfl, unlocked_empty (fun _ => rfl) (fun _ _ => rfl) fun _ => rfl, fun _ => rfl,
    fun _ => rfl, rfl⟩

end start

/-- The start of machine A on which something may be found is one of the rig of the program. -/
theorem Prog.Ok.stage {h : Hw} (hp : p.Ok) (hsel : Selected p.text h) (w : Loc → Nat) {P : Nat → Nat} :
    ByA.Stage p.rig (elaborateText p.text) (Decl.ofText p.text) h (wordReg p.text) (tempBase p.text) p.whole.regs P
      (startA (elaborateText p.text) (domainsOfText p.text) w) (fun _ => [])
      (fun c => Mid.first (p.rig.tree c) (Regs.begin (p.rig.gifts c))) Shelf.new
      (startA (elaborateText p.text) (domainsOfText p.text) w) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := startA_free (code := elaborateText p.text) (dom := domainsOfText p.text)
    hp.meek.main w
  exact ByA.Stage.first (hp.rig hsel) hp.meek.main w (hp.starts_rig hsel (startA_begins hp.meek.main w) h1 h2 h3 h4 h5
    h6)

variable (M : CodeModel) (hr : M.srules = srules) (ho : M.ownMemory = ownMemory)

include hr ho

/-- **Every run of the image of a program that starts contexts is explained by a run of A.** -/
theorem Prog.Ok.crew_explained (hp : p.Ok) (hc : p.crew ≠ []) (hl : p.locks = []) {os : S.Os} {hw : S.SHw}
    {tr : S.STrace} {s : S.SState} {h : Hw} {w : Loc → Nat} (hos : S.OsOk (M.scontract p.text) os)
    (hh : M.hwOkS p.text hw) (hrun : S.SRun (M.simage p.text) os hw (S.SState.start os) tr s)
    (hout : S.OutsideKeeps tr (M.simage p.text) hw hw.confined) (hsel : Selected p.text h) (hpw : h.pageWords = 512)
    (hcr : h.crashes = hw.crashes) :
    ∃ es u, ReachesBy (CStep (elaborateText p.text) (Decl.ofText p.text) h)
        (startA (elaborateText p.text) (domainsOfText p.text) w) es u ∧ M.Matches p.text tr s es u := by
  have hio : (M.simage p.text).io = (M.scontract p.text).io := by rw [CodeModel.simage, image_io]
  have h0 : p.code.latchEnd = 0 := p.codeOf_zero ▸ hp.latchEnd_free hl p.zero_context
  have hZ : (p.cast hp).locks = [] := congrArg List.range h0
  obtain ⟨γ, K, hs, ht⟩ := ByA.Kept.run (Prog.Ok.cast hp hc M hr ho hos hh) (entry_main hp)
    (firm_crew hp hc M hr ho hos hh) hrun hout (fun n args r => (hos.mapsAgree n args r).trans (by rw [hio]))
    (fun n args => (hos.unmapsAgree n args).trans (by rw [hio])) hos.disjointMaps (hp.rig hsel) hp.once
    (ByA.far_places hp.regs_short) hpw hp.cast_fits hZ hcr (by rw [simage_ctx, hr]; exact hp.ctxOf_first hc)
    (Prog.Ok.stage hp hsel w)
  obtain ⟨_, X, L, σ, es, a, N, _⟩ := K.met
  have hdev := no_device M hp
  have hfil : ∀ x : List Shown, x.filter (fun e => !(M.sdeclOf p.text).device e.1) = x := fun x =>
    List.filter_eq_self.mpr fun e _ => by rw [hdev]; rfl
  have same : ∀ k t, s.threads k = some t → a.ref.started (γ k).ctx = true ∧
      (t.done || (s.stopping.map Prod.fst).contains k) = a.ref.ended (γ k).ctx ∧
        S.DomainAtEnd tr (M.simage p.text) k t (a.ref.dom (γ k).ctx) := fun k t h => by
    have h1 := N.begun k t h
    refine ⟨h1, ?_, .inr ⟨fun _ _ _ _ ho => absurd ho (wide_domain (wide_simage M hr _)), _, (N.mem k t h).2, ?_⟩⟩
    · rw [hs, N.stage.scene.over _ h1, ← N.over k t h]
      exact Bool.or_false _
    · obtain ⟨_, h2⟩ := N.stage.scene.alive
      rw [sdecl_domain, h2.dom, p.rig_dom]
  have h1 := N.since.shown
  rw [List.take_length] at h1
  refine ⟨es, a, N.since.run, ?_, ?_, ?_, fun c _ _ => ?_, fun c _ _ => ⟨fun k t h hc => ?_, fun h0 h => ?_⟩,
    fun i c q ha => ?_⟩
  · exact Nat.le_trans (Nat.le_of_eq (congrArg List.length (no_faults N.since.sound))) (Nat.zero_le _)
  · refine (no_glitches N.since.clean).trans (List.filterMap_eq_nil_iff.mpr fun q hq => ?_).symm
    obtain ⟨s, e⟩ := q
    have h2 := ht _ hq
    cases e <;> first | rfl | (rcases h2 with h2 | h2 <;> cases h2)
  · rw [hfil, h1]
  · rw [N.since.marks, List.take_length]
  · cases (N.mem k t h).2.symm.trans hc
    exact same k t h
  · obtain ⟨k, t, h2, rfl⟩ := N.each c h
    exact ⟨k, t, h2, (N.mem k t h2).2, (same k t h2).2⟩
  · have hi : i < tr.length := by
      obtain ⟨_, _, _, _, h2, _⟩ := ha
      exact (List.getElem?_eq_some_iff.mp h2).1
    obtain ⟨es₁, ⟨es₂, rfl⟩, h2, h3⟩ := N.asks i hi c q ha
    refine ⟨es₁.length, ?_⟩
    rw [List.take_left' rfl]
    show List.filter _ (aExchangesAll (emitted CEv.emit es₁)) <+: _ ∧ _
    rw [hfil, h2]
    exact ⟨List.prefix_refl _, rfl, h3⟩

/-- The first part of `SRealises` for a program that starts contexts: S only does what A does, and asks only what A
    asks. -/
theorem crew_realises (he : ∀ t, M.elaborate t = elaborateText t) (hp : p.Ok) (hc : p.crew ≠ [])
    (hl : p.locks = []) : ∀ os hw tr s, S.OsOk (M.scontract p.text) os → M.hwOkS p.text hw →
      S.SRun (M.simage p.text) os hw (S.SState.start os) tr s → S.OutsideKeeps tr (M.simage p.text) hw hw.confined →
      S.InEnvelope (M.simage p.text) tr →
      (∀ (i : Nat) st k rip t c, tr[i]? = some (st, S.SEv.exec k rip) → st.threads k = some t →
        (M.simage p.text).decl.ctxOf t.entry = some c → (M.sdeclOf p.text).device c = false) ∧
      ∃ h es u, M.rowsHold p.text h ∧ h.hash = hw.hash ∧ h.mac = hw.mac ∧ h.keyOf = hw.keyOf ∧
        h.crashes = hw.crashes ∧ h.faults = hw.faults ∧ h.cpuFaults = hw.cpuFaults ∧ hw.pageBytes = 8 * h.pageWords ∧
        ReachesBy (M.step p.text h) (M.initOn p.text (S.SState.start os)) es u ∧ M.Matches p.text tr s es u := by
  intro os hw tr s hos hh hrun hout _
  have hcode : M.code p.text = elaborateText p.text := by
    rw [CodeModel.code, hp.headed.devices, he]
    rfl
  refine ⟨fun _ _ _ _ _ c _ _ _ => no_device M hp c, ?_⟩
  obtain ⟨-, h2, h3, -⟩ := prog_hw M hp hh
  obtain ⟨h, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hardware M hp hh h2 h3
  obtain ⟨es, u, h10, h11⟩ := Prog.Ok.crew_explained M hr ho hp hc hl
    (w := fun l => S.read64 (S.SState.start os).durable (8 * l)) hos hh hrun hout ⟨h1.1, h1.2.1⟩ h9 h5
  refine ⟨h, es, u, h1, h2, h3, h4, h5, h6, h7, h8, ?_, h11⟩
  have h0 : M.initOn p.text (S.SState.start os) = startA (elaborateText p.text) (domainsOfText p.text)
      fun l => S.read64 (S.SState.start os).durable (8 * l) := by
    rw [CodeModel.initOn, CodeModel.initFrom, CodeModel.init, hcode, hp.headed.durable]
    rfl
  rw [h0, CodeModel.step, hcode]
  exact h10

omit ho in
/-- There is such a program, with a host and hardware its text admits, and a run under them that crashes and begins
    again. -/
theorem crew_realises_erfuellbar : ∃ (p : Prog) (os : S.Os) (hw : S.SHw) (tr : S.STrace) (s : S.SState),
    (p.Ok ∧ p.crew ≠ [] ∧ p.locks = []) ∧ S.OsOk (M.scontract p.text) os ∧ M.hwOkS p.text hw ∧
      S.SRun (M.simage p.text) os hw (S.SState.start os) tr s ∧ S.OutsideKeeps tr (M.simage p.text) hw hw.confined ∧
        tr.map Prod.snd = [.crash, .exec 0 0] :=
  have hp : Prog.starter.Ok := Prog.ok_of rfl (Nat.le_of_ble_eq_true rfl)
  have hc : Prog.starter.crew ≠ [] := List.cons_ne_nil _ _
  let ⟨os, hw, tr, s, h⟩ := crew_legs_erfuellbar hp hc M hr
  ⟨_, os, hw, tr, s, ⟨hp, hc, rfl⟩, h⟩

end OnS

end Gabbro.Core.Lang.M0a
