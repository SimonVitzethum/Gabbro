module
public import Core.Trusted.Proofs.Runs.Flow.Same.Below
public import Core.Trusted.Proofs.AB.Sim.Upto
public import Core.Trusted.Proofs.AB.Run.Read.BypassReadA

/-
  What two executions of B that are the same below an index must share besides for the steps of one below that index to
  be steps of the other (`Carries`), and that this is enough: an instruction with its event, a transient run, and the
  reading of a control from the events of a context.
-/
@[expose] public section
namespace Gabbro.Core.Axiomatic
open Gabbro.Core.Ref

/-- What a step of `x` below `n` reads is the same in `y`, which records nothing the environment left open. -/
structure Carried (x y : Execution) (n : Nat) : Prop extends Below x y n where
  free : ∀ k, y.free k = none
  domainAt : ∀ {c i d : Nat}, i < n → x.DomainAt c i d → y.DomainAt c i d
  domainDet : ∀ (c : Nat) {i : Nat}, i < n → y.domainAtDet c i = x.domainAtDet c i
  wordLabel : ∀ {i : Nat} (l lb : Nat), i < n → y.wordLabel i l lb = x.wordLabel i l lb
  cellLabel : ∀ {i : Nat} {h : Handle} {lb : Nat}, i < n → x.CellLabel i h lb → y.CellLabel i h lb
  made : y.Created = x.Created
  authIdx : ∀ {c i : Nat} {t : TCtl} {a : Option Reg} {j : Option Nat}, i < n → AuthIdx x c i t a j →
    AuthIdx y c i t a j
  readsAt : ∀ {i l v : Nat} {rf : Option Nat}, i < n → ReadsAt x i l rf v → ReadsAt y i l rf v
  silent : ∀ {hf : Nat → Nat → Nat} {c j : Nat} {t t' : TCtl} {ins : Instr}, j < n → Silent x hf c j t ins t' →
    Silent y hf c j t ins t'

/-- And an instruction of `x` without an event, at whatever index, runs somewhere in `y`. -/
structure Carries (x y : Execution) (n : Nat) : Prop extends Carried x y n where
  late : ∀ {hf : Nat → Nat → Nat} {c j d : Nat} {t t' : TCtl} {ins : Instr}, Silent x hf c j t ins t' →
    x.DomainAt c j d → ∃ j', Silent y hf c j' t ins t' ∧ y.DomainAt c j' d

/-- The newest update a word still holds is one of the events read. -/
theorem visible_lt {x : Execution} {dur : Option (Nat × Nat)} {j l u : Nat}
    (h : visibleUpdate dur (x.upTo j) l = some u) : u < j := by
  have h1 := List.mem_range.mp (List.mem_reverse.mp (List.mem_of_find?_eq_some h))
  refine Nat.lt_of_lt_of_le h1 (Nat.le_trans (List.length_filterMap_le _ _) ?_)
  rw [List.length_range]

namespace Below
variable {x y : Execution} {n : Nat} (L : Below x y n)
include L

theorem locksAt {i : Nat} (hi : i ≤ n) : y.locksAt i = x.locksAt i := by
  have h := L.upTo hi
  rw [Execution.upTo, Execution.upTo] at h
  rw [Execution.locksAt, Execution.locksAt, h]

theorem ticketsAt {i : Nat} (hi : i ≤ n) : y.ticketsAt i = x.ticketsAt i := by
  have h := L.upTo hi
  rw [Execution.upTo, Execution.upTo] at h
  rw [Execution.ticketsAt, Execution.ticketsAt, h]

theorem old {k : Nat} {e : Ev} (hk : k < n) (h : x.event k = some e) : y.event k = some e := (L.event k hk).trans h

end Below

namespace Carried
variable {x y : Execution} {n : Nat} (L : Carried x y n)
include L

theorem clockTicks (isolated : Nat → Bool) (c : Ctx) {i : Nat} (hi : i < n) :
    y.clockTicks isolated c i = x.clockTicks isolated c i := by
  rw [clockTicks_eq, clockTicks_eq, L.domainDet c hi]
  exact L.ticksBy (Nat.le_of_lt hi) fun k p hk _ => by rw [L.domainDet p.1 (Nat.lt_trans hk hi)]

theorem emits {hw : Hw} {dur : Instr → Nat} {c : Ctx} {i : Nat} (hi : i < n) {t t' : TCtl} {ins : Instr} {e : Ev}
    (h : Emits x hw dur c i t ins e t') : Emits y hw dur c i t ins e t' := by
  have hi' := Nat.le_of_lt hi
  have dom : ∀ {d}, x.DomainAt c i d → y.DomainAt c i d := L.domainAt hi
  have cel : ∀ {h lb}, x.CellLabel i h lb → y.CellLabel i h lb := L.cellLabel hi
  have val : ∀ {l rf v}, (∀ w, rf = some w → w < i) → ReadValue x l rf v → ReadValue y l rf v :=
    fun h => L.readValue fun w hw => Nat.lt_trans (h w hw) hi
  have aut : ∀ {a ai}, AuthIdx x c i t a ai → AuthIdx y c i t a ai := L.authIdx hi
  have into : ∀ {l p b old}, x.IntoWord i l p b old → y.IntoWord i l p b old := fun {l p b old} h => by
    unfold Execution.IntoWord at h ⊢
    by_cases hp : p = {}
    · rw [if_pos hp] at h ⊢
      exact h
    · rw [if_neg hp] at h ⊢
      exact ⟨val h.2 h.1, h.2⟩
  have rd : ∀ {l rf v}, ReadsAt x i l rf v → ReadsAt y i l rf v := L.readsAt hi
  have dur : ∀ {P : Nat → Nat → Prop}, (∀ b n, x.durRegion = some (b, n) → P b n) →
      ∀ b n, y.durRegion = some (b, n) → P b n := fun h b n h1 => h b n (by rw [← L.durRegion]; exact h1)
  have gen : ∀ {b g : Nat}, g = ((x.cellsAt i b).elim 0 fun c => c.2.1 + 1) →
      g = ((y.cellsAt i b).elim 0 fun c => c.2.1 + 1) := fun h => by rw [L.cellsAt hi']; exact h
  cases h with
  | alloc k size label kind purpose layout exec base gen' owner h1 h2 h3 h4 h5 h6 h7 =>
      rw [← L.roomAt hw hi']
      exact .alloc k size label kind purpose layout exec base gen' owner (dom h1) h2 h3 h4 (dur h5)
        (by rw [L.durRegion, L.sizesAt hi']; exact h6) (gen h7)
  | free k lb h1 => exact .free k lb (cel h1)
  | load r k off order ty width rf v lb h1 h2 h3 =>
      rw [← L.wordLabel _ _ hi]; exact .load r k off order ty width rf v lb (val h2 h1) h2 (cel h3)
  | store k off v order ty width auth ai b old h1 h2 =>
      exact .store k off v order ty width auth ai b old (aut h1) (into h2)
  | rmw op r k off v order ty width rf old lb b new n h1 h2 h3 h4 h5 h6 =>
      rw [← L.wordLabel _ _ hi]
      exact .rmw op r k off v order ty width rf old lb b new n (val h2 h1) h2 (cel h3) (into h4) h5 h6
  | rmwFail op r k off v order ty width rf old lb g h1 h2 h3 h4 =>
      rw [← L.wordLabel _ _ hi]
      exact .rmwFail op r k off v order ty width rf old lb g (val h2 h1) h2 (cel h3) h4
  | fence order => exact .fence order
  | send q p label channel released auth ai h1 => exact .send q p label channel released auth ai (aut h1)
  | ask q => exact .ask q
  | grant k dst auth ai h1 => rw [← L.createdLabelAt _ hi']; exact .grant k dst auth ai (aut h1)
  | quarantine k => rw [← L.createdLabelAt _ hi']; exact .quarantine k
  | revoke k => rw [← L.createdLabelAt _ hi']; exact .revoke k
  | erase k => exact .erase k
  | persist k => exact .persist k
  | protect k => rw [← L.createdLabelAt _ hi']; exact .protect k
  | spawn st r d => rw [← L.shapeAt hi']; exact .spawn st r d
  | spawnFail st r d => rw [← L.shapeAt hi']; exact .spawnFail st r d
  | join r => exact .join r
  | switchDomain d => exact .switchDomain d
  | clock r v h1 =>
      have hd := L.domainDet c hi
      rw [← hd]
      exact .clock r v (by rw [L.startNo hi', L.clockTicks _ c hi]; exact h1)
  | crypto key nonce purpose algo nv ai nf h1 h2 =>
      refine .crypto key nonce purpose algo nv ai nf (aut h1) ?_
      cases nonce with
      | none => cases nv with
        | none => exact h2
        | some p => exact h2
      | some r => cases nv with
        | none => exact h2
        | some p => exact ⟨h2.1, rd h2.2⟩
  | wrap key dest => exact .wrap key dest
  | lock l rank => exact .lock l rank
  | lockWait l rank => exact .lockWait l rank
  | unlock l => exact .unlock l
  | ctEq r a b va vb la lb v fa fb h0 h0' h1 h2 h3 h4 =>
      simp only [← L.wordLabel _ _ hi]; exact .ctEq r a b va vb la lb v fa fb h0 h0' (cel h1) (cel h2) (rd h3) (rd h4)
  | mark p => exact .mark p
  | require p => exact .require p
  | assert r => exact .assert r
  | share k dst => rw [← L.createdLabelAt _ hi']; exact .share k dst
  | mac r key data purpose => exact .mac r key data purpose
  | preempt r h1 h2 h3 h4 =>
      simp only [← L.createdLabelAt _ hi', ← L.heldList _ hi', ← L.shapeAt hi', ← L.domainDet c hi]
      refine .preempt r h1 ?_ ?_ (by rw [L.locksAt hi', L.ticketsAt hi']; exact h4)
      · refine h2.imp id ?_
        rintro ⟨s, c₀, d, h5, h6, h7⟩
        exact ⟨s, c₀, d, L.old (Nat.lt_trans h6 hi) h5, h6, fun k h8 h9 => by
          rw [L.event k (Nat.lt_trans h9 hi)]; exact h7 k h8 h9⟩
      · intro e he h5
        rw [L.event e (Nat.lt_trans he hi)] at h5
        obtain ⟨k, h6, h7, h8⟩ := h3 e he h5
        exact ⟨k, h6, h7, L.crash (Nat.lt_trans h7 hi) h8⟩
  | allocFail k size label kind purpose layout exec owner h1 h2 =>
      rw [← L.roomAt hw hi']; exact .allocFail k size label kind purpose layout exec owner (dom h1)
        (by rw [L.durRegion, L.sizesAt hi']; exact h2)
  | allocS k st size label kind purpose layout exec base gen' owner h1 h2 h3 h4 h5 h6 h7 =>
      rw [← L.roomAt hw hi']
      exact .allocS k st size label kind purpose layout exec base gen' owner (dom h1) h2 h3 h4 (dur h5)
        (by rw [L.durRegion, L.sizesAt hi']; exact h6) (gen h7)
  | allocSFail k st size label kind purpose layout exec owner h1 h2 =>
      rw [← L.roomAt hw hi']; exact .allocSFail k st size label kind purpose layout exec owner (dom h1)
        (by rw [L.durRegion, L.sizesAt hi']; exact h2)
  | allocP k st pages label purpose base gen' owner h1 h2 h3 h4 h5 h6 h7 =>
      rw [← L.shapeAt hi']
      exact .allocP k st pages label purpose base gen' owner (dom h1) h2 h3 h4 (dur h5) h6 (gen h7)
  | allocPFail k st pages label purpose owner h1 =>
      rw [← L.shapeAt hi']; exact .allocPFail k st pages label purpose owner (dom h1)
  | allocFresh k size label kind purpose layout exec base gen' owner content h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      rw [← L.roomAt hw hi']
      exact .allocFresh k size label kind purpose layout exec base gen' owner content h0 (dom h1) h2 h3 h4 (dur h5)
        (by rw [L.durRegion, L.sizesAt hi']; exact h6)
        (by rw [L.durRegion, L.made]; exact h7) h8 (gen h9)
  | allocSFresh k st size label kind purpose layout exec base gen' owner content h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      rw [← L.roomAt hw hi']
      exact .allocSFresh k st size label kind purpose layout exec base gen' owner content h0 (dom h1) h2 h3 h4 (dur h5)
        (by rw [L.durRegion, L.sizesAt hi']; exact h6)
        (by rw [L.durRegion, L.made]; exact h7) h8 (gen h9)
  | allocPFresh k st pages label purpose base gen' owner content h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      rw [← L.shapeAt hi']
      exact .allocPFresh k st pages label purpose base gen' owner content h0 (dom h1) h2 h3 h4 (dur h5) h6
        (by rw [L.durRegion, L.made]; exact h7) h8 (gen h9)

theorem ctrlStep {code : Code} {hw : Hw} {c : Ctx} {j : Nat} (hj : j < n) {t t' : TCtl} {e : Ev}
    (h : CtrlStep x code hw c j t e t') : CtrlStep y code hw c j t e t' := by
  have hi' := Nat.le_of_lt hj
  cases h with
  | recv m => exact .recv m
  | tickOwed h1 h2 => exact .tickOwed h1 h2
  | tickSilent h1 h2 h3 h4 =>
      rw [← L.view _ hi', ← L.view _ hi', ← L.touchOf _ _ hi']
      exact .tickSilent h1 h2 (L.silent hj h3) (L.domainAt hj h4)
  | tickAny => exact .tickAny
  | touchOwed h1 h2 => rw [← L.uarchAt (Nat.le_of_lt hj)]; exact .touchOwed h1 h2
  | touchAny => exact .touchAny
  | emit h1 h2 h3 h4 =>
      simp only [← L.view _ hi'] at h3
      rw [← L.view _ hi', ← L.touchOf _ _ hi']
      exact .emit h1 h2 (L.emits hj h3) (L.domainAt hj h4)
  | specStep h1 h2 => exact .specStep h1 h2
  | glitch h1 => exact .glitch h1
  | glitchPc h1 h2 => exact .glitchPc h1 h2
  | undSet h1 h2 => exact .undSet h1 h2
  | crash h1 => exact .crash h1
  | crashWarm h1 => exact .crashWarm h1
  | resetDev => exact .resetDev
  | clockJump => exact .clockJump
  | endCtx h1 h2 => exact .endCtx h1 h2
  | envAct h1 h2 => exact .envAct h1 h2

theorem lateAt (evs : List (Nat × Ev)) : y.LateAt evs :=
  fun _ j _ _ _ _ _ _ _ h => nomatch (L.free j).symm.trans h

end Carried

namespace Carries
variable {x y : Execution} {n : Nat} (L : Carries x y n)
include L

theorem ctrlFold {code : Code} {hw : Hw} {c : Ctx} {t t' : TCtl} {evs : List (Nat × Ev)}
    (h : CtrlFold x code hw c t evs t') (hn : ∀ p ∈ evs, p.1 < n) : CtrlFold y code hw c t evs t' := by
  induction h with
  | nil => exact .nil
  | @silent j dm w ins t1 u evs t h1 h2 h3 h4 _ ih =>
      obtain ⟨j', h6, h7⟩ := L.late h3 h4
      have h8 : t.cellBases y j' ins = t.cellBases x j ins := by
        rw [AB.silent_cellBases h6 t j' 0, L.cellBases t (Nat.zero_le n), AB.silent_cellBases h3 t 0 j]
      have h5 := ih hn
      unfold TCtl.view TCtl.touchOf at h5
      rw [← h8] at h5
      exact .silent h1 h2 h6 h7 h5
  | cons h1 _ ih =>
      exact .cons (L.ctrlStep (hn _ List.mem_cons_self) h1) (ih fun p hp => hn p (List.mem_cons_of_mem _ hp))

/-- `y` records nothing, so what it goes on with bounds no answer count and no restart. -/
theorem restartsAt {code : Code} {c : Ctx} {i : Nat} {t : TCtl} (h : x.RestartsAt code c i t) :
    y.RestartsAt code c i t :=
  ⟨h.1, fun _ h2 => nomatch (L.free i).symm.trans h2⟩

/-- The events of a context and the crashes before `i`, read forward, give the same control in both. -/
theorem sampled {code : Code} {hw : Hw} {k : Ctx} {i : Nat} (hi : i < n) {P : TCtl → Prop}
    (h : ∃ t0 t' evs, RestartTCtlOk code k t0 ∧ CtrlFold x code hw k t0 evs t' ∧
      (∀ f, x.free i = some f → t' = f.ctl k) ∧ P t' ∧
      (∀ p ∈ evs, p.1 < i ∧ x.event p.1 = some p.2 ∧ ((p.2.ctx = k ∧ p.2.ofHw = false) ∨ p.2 = .crash ∨
        p.2 = .crashWarm)) ∧ ∀ j e, x.event j = some e → ((e.ctx = k ∧ e.ofHw = false) ∨ e = .crash ∨
        e = .crashWarm) → j < i → (j, e) ∈ evs) :
    ∃ t0 t' evs, RestartTCtlOk code k t0 ∧ CtrlFold y code hw k t0 evs t' ∧
      (∀ f, y.free i = some f → t' = f.ctl k) ∧ P t' ∧
      (∀ p ∈ evs, p.1 < i ∧ y.event p.1 = some p.2 ∧ ((p.2.ctx = k ∧ p.2.ofHw = false) ∨ p.2 = .crash ∨
        p.2 = .crashWarm)) ∧ ∀ j e, y.event j = some e → ((e.ctx = k ∧ e.ofHw = false) ∨ e = .crash ∨
        e = .crashWarm) → j < i → (j, e) ∈ evs := by
  obtain ⟨t0, t', evs, h1, h2, -, h3, h4, h5⟩ := h
  refine ⟨t0, t', evs, h1, L.ctrlFold h2 fun p hp => Nat.lt_trans (h4 p hp).1 hi,
    fun _ h => (nomatch (L.free i).symm.trans h), h3, fun p hp => ?_,
    fun j e h6 h7 h8 => ?_⟩
  · obtain ⟨h6, h7, h8⟩ := h4 p hp
    exact ⟨h6, L.old (Nat.lt_trans h6 hi) h7, h8⟩
  · exact h5 j e (by rw [← L.event j (Nat.lt_trans h8 hi)]; exact h6) h7 h8

theorem fits {code : Code} {hw : Hw} {c : Ctx} {i : Nat} (hi : i < n) {fw : List (Nat × Nat)} {t : TCtl}
    {ch : TChoice} : ch.FitsB y code hw c i fw t ↔ ch.FitsB x code hw c i fw t := by
  cases ch with
  | stale idx => simp only [TChoice.FitsB, L.bypassAt (Nat.le_of_lt hi)]
  | _ => rfl

theorem transient {code : Code} {hw : Hw} {c : Ctx} {i : Nat} (hi : i < n) {dn : List (Ctx × Nat)}
    {fw : List (Nat × Nat)} {m w w' ds : Nat} {t : TCtl} {sc : List TChoice}
    (h : TransientB x code hw c i dn fw m t w w' ds sc) : TransientB y code hw c i dn fw m t w w' ds sc := by
  have hi' := Nat.le_of_lt hi
  induction h with
  | done => exact .done
  | silent lab h1 h2 h3 h4 _ ih =>
      simp only [← L.view _ hi', ← L.touchOf _ _ hi'] at ih ⊢
      exact .silent lab h1 h2 h3 (L.silent hi h4) ih
  | emit lab h1 h2 h3 h4 h5 h6 h7 h8 _ ih =>
      simp only [← L.view _ hi', ← L.touchOf _ _ hi'] at h6 ih ⊢
      exact .emit lab h1 h2 h3 h4 h5 (L.emits hi h6) h7 (by rw [L.durRegion, L.upTo hi']; exact h8) ih
  | clock lab h1 h2 h3 h4 _ ih =>
      simp only [← L.view _ hi', ← L.touchOf _ _ hi'] at ih ⊢
      exact .clock lab h1 h2 h3 (by rw [L.startNo hi', L.clockTicks _ c hi]; exact h4) ih
  | stale idx h1 h2 h3 h4 _ ih =>
      simp only [← L.view _ hi', ← L.touchOf _ _ hi'] at ih ⊢
      refine .stale idx h1 h2 (by rw [L.bypassAt hi']; exact h3) ?_ ih
      have h5 := Nat.le_trans (Nat.le_of_lt (AB.bypassAt_lt x i _ (List.mem_of_getElem? h3))) hi'
      rw [L.durRegion, L.upTo h5]
      exact L.readValue (fun w hw => Nat.lt_of_lt_of_le (visible_lt hw) h5) h4
  | redirect pc' h1 _ ih => exact .redirect pc' h1 ih
  | forward idx h1 h2 h3 _ ih =>
      simp only [← L.view _ hi', ← L.touchOf _ _ hi'] at ih ⊢
      exact .forward idx h1 h2 h3 ih
  | pass h1 h2 _ ih =>
      simp only [← L.view _ hi', ← L.touchOf _ _ hi'] at ih ⊢
      exact .pass h1 h2 ih
  | alloc base h1 _ ih =>
      simp only [← L.view _ hi', ← L.touchOf _ _ hi'] at ih ⊢
      exact .alloc base h1 ih
  | allocS base h1 _ ih =>
      simp only [← L.view _ hi', ← L.touchOf _ _ hi'] at ih ⊢
      exact .allocS base h1 ih
  | squash h1 => exact .squash fun h => h1 ((L.fits hi).mp h)
  | current a h1 h2 h3 _ ih =>
      simp only [← L.view _ hi', ← L.touchOf _ _ hi'] at ih ⊢
      refine .current a h1 h2 ?_ ih
      rw [L.durRegion, L.upTo hi']
      exact L.readValue (fun w hw => Nat.lt_trans (visible_lt hw) hi) h3
  | allocP base h1 _ ih =>
      simp only [← L.view _ hi', ← L.touchOf _ _ hi'] at ih ⊢
      exact .allocP base h1 ih
  | @regSample _ _ _ _ _ _ _ _ _ _ _ _ v lb _ _ c' rr h1 h2 h3 _ ih =>
      simp only [← L.view _ hi', ← L.touchOf _ _ hi'] at ih ⊢
      refine .regSample c' rr h1 h2 ?_ ih
      obtain ⟨t0, t', evs, h4, h5, h0, h6, h7, h8⟩ := h3
      obtain ⟨t0, t', evs, h4, h5, h0, h6, h8⟩ :=
        L.sampled hi (P := fun t' => v = t'.reg rr ∧ lb = t'.lab rr) ⟨t0, t', evs, h4, h5, h0, ⟨h6, h7⟩, h8⟩
      exact ⟨t0, t', evs, h4, h5, h0, h6.1, h6.2, h8⟩
  | @divStale _ _ _ t _ _ _ o r a b v lb _ c' rr h1 h2 h3 h4 _ ih =>
      simp only [← L.view _ hi', ← L.touchOf _ _ hi'] at ih ⊢
      refine .divStale c' rr h1 h2 h3 ?_ ih
      rcases h4 with ⟨k, t0, t', evs, h4, h5, h6, h0, h7, h8, h9⟩ | h4
      · obtain ⟨t0, t', evs, h5, h6, h0, h7, h9⟩ :=
          L.sampled hi (P := fun t' => v = t'.reg rr ∧ lb = joinLabel (t'.lab rr) (joinLabel (joinLabel (t.lab a)
            (t.lab b)) t.ctlLab)) ⟨t0, t', evs, h5, h6, h0, ⟨h7, h8⟩, h9⟩
        exact Or.inl ⟨k, t0, t', evs, h4, h5, h6, h0, h7.1, h7.2, h9⟩
      · exact Or.inr h4

theorem ended {hw : Hw} {c : Ctx} {dm i : Nat} {t : TCtl} {evs : List (Nat × Ev)} (h : Ended x hw c dm i t evs)
    (hi : i ≤ n) (hn : ∀ p ∈ evs, p.1 < n) : Ended y hw c dm i t evs := by
  refine ⟨fun p hp => ?_, h.2⟩
  rw [L.uarchAt hi, L.uarchAt (Nat.le_of_lt (hn p hp)), L.view _ hi, L.touchOf _ _ hi]
  exact h.1 p hp

end Carries
end Gabbro.Core.Axiomatic
