module

public import Core.Lang.M0a.Proofs.Image.Forward.Program
public import Core.Lang.M0a.Proofs.Image.OnA.Realises
public import Core.Lang.M0a.Proofs.Image.OnA.Ends
public import Core.Lang.M0a.Proofs.Image.Forward.Hardware
public import Core.Lang.M0a.Image.Model
public import Core.Lang.M0a.Proofs.Image.Compare.Program
public import Core.Lang.M0a.Proofs.Image.Conjuncts

/-
  The second part of `SRealises`, in the wording of the goal: every run of machine A of a text of one context in which
  the outside answers what was asked is one of its image (`realises_forth`); and with the other parts the whole
  statement (`srealises`).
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

/-- Without a durable region it does not matter what was found there. -/
theorem startA_eq (code : Code) (dom : Ctx → Domain) (w w' : Loc → Nat) : startA code dom w = startA code dom w' := by
  have h : ∀ v : Loc → Nat, (fun l => if (State.empty dom none).inDurable l then v l else 0) = fun _ => 0 :=
    fun _ => funext fun _ => rfl
  rw [startA, startA, State.at, State.at, h w, h w']

namespace Forward

variable {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {u : CSys} {r : Ref.Run}
  {Q : List (Option Deed) → Mid → Prop} {l : List (Option Deed)} {P : CSys → Prop}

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
theorem prog_forth (hp : p.Lone) {h : Hw} {w : Loc → Nat} {es : List (Option CEv)} {u : CSys}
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
        sPartySees (M.simage p.text) tr party = (aPartySees (startA (elaborateText p.text) (domainsOfText p.text)
          w).ref (emitted CEv.emit es) party).flatMap PartyAccess.bytes) ∧
      (∀ c, (M.decl p.text).outside c = false → (M.sdeclOf p.text).device c = false →
        sMarksOf (M.simage p.text) tr c = aMarksOf (emitted CEv.emit es) c) ∧ M.EndRel p.text tr s u := by
  obtain ⟨ro, _, F⟩ := prog_shadow M hr ho hp hh
  rw [hcr] at F
  have H := prog_fits hp hsel
  have main := fun es ha => follows H F (start_begins (dom := domainsOfText p.text) (w := w) hp.meek.main) rfl es ha
  obtain ⟨⟨l, h1, h2⟩, _⟩ := main es hask u hrun
  obtain ⟨m, h3, h4⟩ := h2.ended
  obtain ⟨tr, s, t, h5, h6, h7, h8, h9⟩ := h3.thread
  obtain ⟨hbook, hdom⟩ := prog_booked hp hsel hrun hg hs
  have hout : S.OutsideKeeps tr (M.simage p.text) hw hw.confined := own_keeps fun q hq => mine_own (h5.mine q hq)
  have hos := hostOf_ok M hp
  have hseen := prog_seen M hr ho hp hos hh h5.run hout
  have hctx := (prog_host M hr ho hp hos hh).ctx
  have hdev := no_device M hp.toOk
  refine ⟨tr, s, h5.run, hout, ?_, fun c hc => ?_, fun c hc _ => ?_, fun c hc _ =>
    ⟨fun k t' ht hk => ?_, fun h0 hst => ?_⟩⟩
  · rw [exchangesAll_eq, h5.shown, h1.ex]
    exact (List.filter_eq_self.mpr fun e _ => by rw [hdev]; rfl).symm
  · rw [sees_own fun q hq => mine_own (h5.mine q hq), hbook.sees (hc.resolve_right fun h => by rw [hdev] at h; cases h)]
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
        exact (congrFun hdom 0).symm
    · cases ht
  · rw [h2.world.started] at hst
    exact absurd ((decide_eq_true_iff (p := c = 0)).mp hst) h0

variable (he : ∀ t, M.elaborate t = elaborateText t ∧ M.pool t = none)

include he

/-- **The second part of `SRealises`**: S does what A does. -/
theorem realises_forth {p : Prog} (hp : p.Lone) : ∀ w h es u, (∀ l, w l < 2 ^ 64) → M.rowsHold p.text h →
    ReachesBy (M.step p.text h) (M.initFrom p.text w) es u → WithinEnvelope (M.decl p.text) es →
    M.AnswersAsked p.text h (M.initFrom p.text w) es u →
    (∀ c d cap a shp, (M.decl p.text).outside c = true → Step.grant c d cap a shp ∉ emitted CEv.emit es) →
    (∀ c d cap shp, (M.decl p.text).outside c = true → Step.share c d cap shp ∉ emitted CEv.emit es) →
    h.cpuFaults = false →
    ∀ hw : S.SHw, M.hwOkS p.text hw → hw.keyOf = h.keyOf →
    hw.hash = h.hash → hw.mac = h.mac → hw.crashes = h.crashes → hw.faults = h.faults → hw.cpuFaults = h.cpuFaults →
    hw.pageBytes = 8 * h.pageWords →
    ∃ os tr s, S.OsOk (M.scontract p.text) os ∧ M.initOn p.text (S.SState.start os) = M.initFrom p.text w ∧
      S.SRun (M.simage p.text) os hw (S.SState.start os) tr s ∧
      S.OutsideKeeps tr (M.simage p.text) hw hw.confined ∧
      S.exchangesAll (M.simage p.text) tr =
        (aExchangesAll (emitted CEv.emit es)).filter (fun e => !(M.sdeclOf p.text).device e.1) ∧
      (∀ party, (M.decl p.text).outside party = true ∨ (M.sdeclOf p.text).device party = true →
        sPartySees (M.simage p.text) tr party =
          (aPartySees (M.initFrom p.text w).ref (emitted CEv.emit es) party).flatMap PartyAccess.bytes) ∧
      (∀ c, (M.decl p.text).outside c = false → (M.sdeclOf p.text).device c = false →
        sMarksOf (M.simage p.text) tr c = aMarksOf (emitted CEv.emit es) c) ∧ M.EndRel p.text tr s u := by
  intro w h es u _ hrows hrun _ hask hg hs _ hw hh _ _ _ hcr _ _ _
  have hcode : M.code p.text = elaborateText p.text := by
    rw [CodeModel.code, hp.headed.devices, (he _).1]
    rfl
  have h0 : ∀ w, M.initFrom p.text w = startA (elaborateText p.text) (domainsOfText p.text) w := fun w => by
    rw [CodeModel.initFrom, CodeModel.init, hcode, hp.headed.durable]
    rfl
  have h1 := asked_of hask
  rw [h0, CodeModel.step, hcode] at hrun
  rw [h0, hcode] at h1
  obtain ⟨tr, s, h2⟩ := prog_forth M hr ho hp (selected he hrows) hrun h1 hg hs hh hcr
  refine ⟨hostOf M p.text, tr, s, hostOf_ok M hp, ?_, ?_⟩
  · rw [CodeModel.initOn, h0, h0]
    exact startA_eq ..
  · rw [h0]
    exact h2

/-- **The image of every text of one context realises it**: all of `SRealises`. -/
theorem srealises {p : Prog} (hp : p.Lone) : M.SRealises p.text :=
  ⟨realises_back M hr ho he hp, realises_forth M hr ho he hp, realises_stores M hr ho hp,
    stalls_as_a M hr ho hp⟩

end Gabbro.Core.Lang.M0a.OnS
