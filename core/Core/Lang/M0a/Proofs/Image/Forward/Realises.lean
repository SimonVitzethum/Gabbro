module

public import Core.Lang.M0a.Proofs.Image.Forward.Program
public import Core.Lang.M0a.Proofs.Image.OnA.Realises
public import Core.Lang.M0a.Proofs.Image.OnA.Ends
public import Core.Lang.M0a.Proofs.Image.Forward.Hardware
public import Core.Lang.M0a.Proofs.Goal.MachineS

/-
  The second part of `SRealises`, in the wording of the goal: every run of machine A of an accepted text in which the
  outside answers what was asked is one of its image (`realises_forth`); and with the other parts the whole statement
  (`srealises`). `forward_leg` is the same as the premise of the assembly of the goal.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal Forward

/-- The start of A finds nothing. -/
theorem start_begins {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {w : Loc → Nat}
    (hm : decl.outside 0 = false) : Begins code decl hw (startA code dom w) :=
  ⟨.empty hm (fun _ => rfl) rfl (fun _ => rfl) (fun _ => rfl) rfl rfl fun _ => rfl, fun _ => rfl, fun _ _ _ h =>
    (by cases h.1), rfl,
    fun _ => .inr rfl, fun _ => rfl, fun _ _ _ h => by cases h.1⟩

/-- The books of the start of A are empty. -/
theorem startA_booked {code : Code} {decl : Decl} {dom : Ctx → Domain} {w : Loc → Nat} :
    Booked decl (dom 0) [] (startA code dom w).ref :=
  .start (fun _ => rfl) (fun _ => rfl) rfl ⟨rfl, rfl⟩

/-- Without a durable region it does not matter what was found there. -/
theorem startA_eq (code : Code) (dom : Ctx → Domain) (w w' : Loc → Nat) : startA code dom w = startA code dom w' := by
  have h : ∀ v : Loc → Nat, (fun l => if (State.empty dom none).inDurable l then v l else 0) = fun _ => 0 :=
    fun _ => funext fun _ => rfl
  rw [startA, startA, State.at, State.at, h w, h w']

namespace Forward

variable {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {u : CSys} {r : Ref.Run}
  {Q : List (Option Deed) → Mid → Prop} {l : List (Option Deed)} {P : CSys → Prop}

theorem Soon.ended (h : Soon code decl hw 0 .alone P u) (h' : ∀ u, P u → u.ref.ended 0 = false) :
    u.ref.ended 0 = false := by
  cases h with
  | here h => exact h' _ h
  | act _ h => exact h

/-- The program has ended on A where the follower has. -/
theorem Stage.ended (h : Stage code decl hw ρ t W Q l r u) : ∃ m, Q l m ∧ u.ref.ended 0 = m.over := by
  cases h with
  | over h1 _ _ h2 h3 => exact ⟨_, h2, h1.trans h3.symm⟩
  | going h1 h2 h3 => exact ⟨_, h1, (h3.ended fun _ h => h.ended).trans h2.symm⟩
  | ahead h1 h2 => exact ⟨_, h1, h2.ended⟩

/-- The thread, whether it has ended or not. -/
theorem Shadows.thread {k : KCode} {P : Plan (treeImg k)} {M : Nat} {img : S.SImage} {os : S.Os} {hw : S.SHw} {m : Mid}
    (h : Shadows k P M img os hw l m) : ∃ tr s t, Went img os hw (S.SState.start os) tr s (l.filterMap Deed.shown)
      (l.filterMap Deed.mark) ∧ s.threads = (fun j => if j = 0 then some t else none) ∧ t.entry = 0 ∧
      t.done = m.over ∧ s.stopping = [] := by
  obtain ⟨tr, s, h1, h2, h3⟩ := h.run
  cases hv : m.over with
  | false => obtain ⟨t, A, _⟩ := h2 hv; exact ⟨tr, s, t, h1, A.only, A.entry, A.live, A.still⟩
  | true => obtain ⟨t, g1, g2, g3, g4⟩ := h3 hv; exact ⟨tr, s, t, h1, g1, g2, g3, g4⟩

end Forward

variable (M : CodeModel) (hr : M.srules = srules) (ho : M.ownMemory = ownMemory) {p : Prog}

include hr ho

/-- **Every run of A of a program, its questions answered as they are asked, is one of its image on S.** -/
theorem prog_forth (hp : p.Accepted) {h : Hw} {w : Loc → Nat} {es : List (Option CEv)} {u : CSys}
    (hsel : Selected p.text h)
    (hrun : ReachesBy (CStep (elaborateText p.text) (Decl.ofText p.text) h)
      (startA (elaborateText p.text) (domainsOfText p.text) w) es u)
    (hask : Forward.Asked (elaborateText p.text) (Decl.ofText p.text) h
      (startA (elaborateText p.text) (domainsOfText p.text) w) es)
    (hg : ∀ c d cap a shp, (Decl.ofText p.text).outside c = true → Step.grant c d cap a shp ∉ emitted CEv.emit es)
    (hs : ∀ c d cap shp, (Decl.ofText p.text).outside c = true → Step.share c d cap shp ∉ emitted CEv.emit es)
    {hw : S.SHw} (hh : M.hwOkS p.text hw) (hcr : hw.crashes = h.crashes) :
    ∃ tr s, S.SRun (M.simage p.text) (hostOf M p.text) hw (S.SState.start (hostOf M p.text)) tr s ∧
      S.OutsideKeeps tr (M.simage p.text) hw hw.confined ∧
      S.exchangesAll (M.simage p.text) tr =
        (aExchangesAll (emitted CEv.emit es)).filter (fun e => !(M.sdeclOf p.text).device e.1) ∧
      (∀ party, (M.decl p.text).outside party = true ∨ (M.sdeclOf p.text).device party = true →
        sOutsideBytes tr party = (aOutsideWrites (emitted CEv.emit es) party).flatMap wordBytes) ∧
      (∀ c, (M.decl p.text).outside c = false → (M.sdeclOf p.text).device c = false →
        sMarksOf (M.simage p.text) tr c = aMarksOf (emitted CEv.emit es) c) ∧ M.EndRel p.text tr s u := by
  obtain ⟨ro, _, F⟩ := prog_shadow M hr ho hp hh
  rw [hcr] at F
  have H := prog_fits hp hsel
  have main := fun es ha => follows H F (start_begins (dom := domainsOfText p.text) (w := w) hp.meek.main) rfl es ha
  obtain ⟨⟨l, h1, h2⟩, _⟩ := main es hask u hrun
  obtain ⟨m, h3, h4⟩ := h2.ended
  obtain ⟨tr, s, t, h5, h6, h7, h8, h9⟩ := h3.thread
  have hbook := books_run (D := domainsOfText p.text 0) H.calm H.form
    startA_booked (fun es₁ es₂ v he hv => by
        obtain ⟨⟨_, _, g⟩, _⟩ := main es₁ (fun a m b hab => hask a m (b ++ es₂) (by
          rw [he, hab, List.append_assoc]
          rfl)) v hv
        exact g.world) hg hs u hrun
  have hout : S.OutsideKeeps tr (M.simage p.text) hw hw.confined := own_keeps fun q hq => mine_own (h5.mine q hq)
  have hos := hostOf_ok M hp
  have hseen := prog_seen M hr ho hp hos hh h5.run hout
  have hctx := (prog_host M hr ho hp hos hh).ctx
  have hdev := no_device M hp.toOk
  refine ⟨tr, s, h5.run, hout, ?_, fun c hc => ?_, fun c hc _ => ?_, fun c hc _ =>
    ⟨fun k t' ht hk => ?_, fun h0 hst => ?_⟩⟩
  · rw [exchangesAll_eq, h5.shown, h1.ex]
    exact (List.filter_eq_self.mpr fun e _ => by rw [hdev]; rfl).symm
  · rw [mine_bytes h5.mine, hbook.writes H.calm.main (hc.resolve_right fun h => by rw [hdev] at h; cases h)]
    rfl
  · by_cases h0 : c = 0
    · subst h0
      rw [sMarksOf_eq, h5.marks, h1.marks]
    · rw [hseen.marks_other h0, h1.other c hc h0]
  · rw [h6] at ht
    replace ht : (if k = 0 then some t else none) = some t' := ht
    split at ht
    · next hk0 =>
      subst hk0
      cases ht
      rw [h7, hctx] at hk
      cases hk
      refine ⟨by rw [h2.world.started]; rfl, ?_, .inr ⟨fun _ _ _ _ ho => absurd ho (hseen.not_op rfl), 0, ?_, ?_⟩⟩
      · rw [h9, h8, h4]
        exact Bool.or_false _
      · rw [h7]
        exact hctx
      · rw [sdecl_domain]
        exact hbook.dom.1.symm
    · cases ht
  · rw [h2.world.started] at hst
    exact absurd ((decide_eq_true_iff (p := c = 0)).mp hst) h0

variable (ha : ∀ t, M.accepts t = accepts t) (he : ∀ t, M.elaborate t = elaborateText t)

include ha he

/-- **The second part of `SRealises`**: S does what A does. -/
theorem realises_forth {p : String} (ht : M.accepts p) : ∀ w h es u, (∀ l, w l < 2 ^ 64) → M.rowsHold p h →
    ReachesBy (M.step p h) (M.initFrom p w) es u → WithinEnvelope (M.decl p) es →
    M.AnswersAsked p h (M.initFrom p w) es u →
    (∀ c d cap a shp, (M.decl p).outside c = true → Step.grant c d cap a shp ∉ emitted CEv.emit es) →
    (∀ c d cap shp, (M.decl p).outside c = true → Step.share c d cap shp ∉ emitted CEv.emit es) →
    h.cpuFaults = false →
    ∀ hw : S.SHw, M.hwOkS p hw → hw.keyOf = h.keyOf →
    hw.hash = h.hash → hw.mac = h.mac → hw.crashes = h.crashes → hw.faults = h.faults → hw.cpuFaults = h.cpuFaults →
    hw.pageBytes = 8 * h.pageWords →
    ∃ os tr s, S.OsOk (M.scontract p) os ∧ M.initOn p (S.SState.start os) = M.initFrom p w ∧
      S.SRun (M.simage p) os hw (S.SState.start os) tr s ∧
      S.OutsideKeeps tr (M.simage p) hw hw.confined ∧
      S.exchangesAll (M.simage p) tr =
        (aExchangesAll (emitted CEv.emit es)).filter (fun e => !(M.sdeclOf p).device e.1) ∧
      (∀ party, (M.decl p).outside party = true ∨ (M.sdeclOf p).device party = true →
        sOutsideBytes tr party = (aOutsideWrites (emitted CEv.emit es) party).flatMap wordBytes) ∧
      (∀ c, (M.decl p).outside c = false → (M.sdeclOf p).device c = false →
        sMarksOf (M.simage p) tr c = aMarksOf (emitted CEv.emit es) c) ∧ M.EndRel p tr s u := by
  intro w h es u _ hrows hrun _ hask hg hs _ hw hh _ _ _ hcr _ _ _
  rw [ha] at ht
  obtain ⟨p, hp, rfl⟩ := accepts_program ht
  have hcode : M.code p.text = elaborateText p.text := by
    rw [CodeModel.code, hp.headed.devices, he]
    rfl
  have h0 : ∀ w, M.initFrom p.text w = startA (elaborateText p.text) (domainsOfText p.text) w := fun w => by
    rw [CodeModel.initFrom, CodeModel.init, hcode, hp.headed.durable]
    rfl
  have h1 := asked_of hask
  rw [h0, CodeModel.step, hcode] at hrun
  rw [h0, hcode] at h1
  obtain ⟨tr, s, h2⟩ := prog_forth M hr ho hp ⟨hrows.1, hrows.2.1⟩ hrun h1 hg hs hh hcr
  refine ⟨hostOf M p.text, tr, s, hostOf_ok M hp, ?_, h2⟩
  rw [CodeModel.initOn, h0, h0]
  exact startA_eq ..

/-- The leg of the assembly. -/
theorem forward_leg : ForwardLeg M := fun _ ht => realises_forth M hr ho ha he ht

/-- **The image of every accepted text realises it**: all of `SRealises`. -/
theorem srealises {p : String} (ht : M.accepts p) : M.SRealises p :=
  ⟨realises_back M ha hr ho he ht, realises_forth M hr ho ha he ht, realises_stores M ha hr ho ht,
    stalls_as_a M ha hr ho ht⟩

end Gabbro.Core.Lang.M0a.OnS
