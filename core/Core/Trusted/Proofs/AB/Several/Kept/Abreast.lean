module

public import Core.Trusted.Proofs.AB.Several.Beside.Alike
public import Core.Trusted.Proofs.Runs.Flow.LeftoverB
public import Core.Trusted.Proofs.Runs.Flow.Same.StartFree

/-
  Two ways of a context of B from different starts over the same events (`Abreast`): in a text that writes every
  register before it reads it both stand at one address, with one value in every register the text wrote.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x : Execution} {code : Code} {hw : Hw} {c i n : Nat} {t s t' s' : TCtl} {D K : Reg → Prop} {ins : Instr}
  {e : Ev}

/-- An allocation that reports its outcome in a register. -/
theorem TCtl.SameBut.status (h : t.SameBut D K s) (k st : Reg) {y z : Handle} (hy : y = z) (v a b : Nat)
    (cl cl' : Reg → Nat) : TCtl.SameBut (fun q => D q ∧ q ∉ [st]) (fun q => K q ∧ q ∉ [k])
      ({ t with cap := fun r => if r = k then y else t.cap r, capLab := cl, pc := t.pc + 1 }.put st v a)
      ({ s with cap := fun r => if r = k then z else s.cap r, capLab := cl', pc := s.pc + 1 }.put st v b) := by
  have h1 := h.withCap k hy cl cl'
  refine ⟨h1.pc, h1.msg, fun q hq => ?_, h1.cap⟩
  change (if q = st then v % 2 ^ 64 else t.reg q) = if q = st then v % 2 ^ 64 else s.reg q
  by_cases hr : q = st
  · rw [if_pos hr, if_pos hr]
  · rw [if_neg hr, if_neg hr]
    exact h.reg q fun hd => hq ⟨hd, fun hm => hr (List.mem_singleton.mp hm)⟩

/-- An instruction whose event is one from two controls that agree on what it reads leaves them so. -/
theorem Emits.same {dur dur' : Instr → Nat} {e₁ e₂ : Ev} (hi : ins.Threaded) (h : t.SameBut D K s)
    (h₁ : Emits x hw dur c i t ins e₁ t') (h₂ : Emits x hw dur' c i s ins e₂ s') (he : e₁ = e₂) :
    t'.SameBut (fun q => D q ∧ q ∉ ins.flow.1) (fun k => K k ∧ k ∉ ins.flow.2.2.1) s' := by
  cases h₁ with
  | load r k off order ty width rf v lb hv =>
    cases h₂ with
    | load _ _ _ _ _ _ rf' v' lb' hv' =>
      have h1 := (Ev.access.inj he).2.1
      have h2 : t.addr k off = s.addr k off := congrArg Event.loc h1
      have h3 : rf = rf' := congrArg Event.rf h1
      have h4 : width.bytes t.reg = width.bytes s.reg := congrArg Event.part h1
      rw [h2, h3] at hv
      rw [hv.unique hv', h4]
      exact h.put r rfl _ _
  | lockWait =>
    cases h₂ with
    | lockWait => exact ⟨h.pc, h.msg, h.next.reg, h.next.cap⟩
    | lock => cases he
  | alloc =>
    cases h₂ with
    | alloc =>
      obtain ⟨-, h1, -, h2, -⟩ := Ev.alloc.inj he
      exact h.withCap _ (by rw [h1, h2]) _ _
    | allocFail | allocFresh => cases he
  | allocFresh =>
    cases h₂ with
    | allocFresh =>
      obtain ⟨-, h1, -, h2, -⟩ := Ev.allocFresh.inj he
      exact h.withCap _ (by rw [h1, h2]) _ _
    | allocFail | alloc => cases he
  | allocFail =>
    cases h₂ with
    | allocFail => exact h.withCap _ rfl _ _
    | alloc | allocFresh => cases he
  | allocS =>
    cases h₂ with
    | allocS =>
      obtain ⟨-, h1, -, h2, -⟩ := Ev.alloc.inj he
      exact h.status _ _ (by rw [h1, h2]) _ _ _ _ _
    | allocSFail | allocSFresh => cases he
  | allocSFresh =>
    cases h₂ with
    | allocSFresh =>
      obtain ⟨-, h1, -, h2, -⟩ := Ev.allocFresh.inj he
      exact h.status _ _ (by rw [h1, h2]) _ _ _ _ _
    | allocSFail | allocS => cases he
  | allocSFail =>
    cases h₂ with
    | allocSFail => exact h.status _ _ rfl _ _ _ _ _
    | allocS | allocSFresh => cases he
  | allocP =>
    cases h₂ with
    | allocP =>
      obtain ⟨-, h1, -, h2, -⟩ := Ev.alloc.inj he
      exact h.status _ _ (by rw [h1, h2]) _ _ _ _ _
    | allocPFail | allocPFresh => cases he
  | allocPFresh =>
    cases h₂ with
    | allocPFresh =>
      obtain ⟨-, h1, -, h2, -⟩ := Ev.allocFresh.inj he
      exact h.status _ _ (by rw [h1, h2]) _ _ _ _ _
    | allocPFail | allocP => cases he
  | allocPFail =>
    cases h₂ with
    | allocPFail => exact h.status _ _ rfl _ _ _ _ _
    | allocP | allocPFresh => cases he
  | spawn | spawnFail => cases h₂ <;> first | (cases he; done) | exact h.put _ rfl _ _
  | store | send | ask | grant | free | lock | unlock | join | mark | require | assert | share =>
    cases h₂ <;> first | (cases he; done) | exact h.next
  | _ => exact hi.elim

/-- Two controls at one address that agree on what the text wrote since the last start. -/
def Abreast (code : Code) (t s : TCtl) : Prop := ∃ D K, code.Unwritten D K t.pc ∧ t.SameBut D K s

theorem Abreast.pc (h : Abreast code t s) : t.pc = s.pc :=
  have ⟨_, _, _, h⟩ := h
  h.pc

theorem Abreast.symm (h : Abreast code t s) : Abreast code s t :=
  have ⟨D, K, h1, h2⟩ := h
  ⟨D, K, h2.pc ▸ h1, h2.symm⟩

theorem Abreast.owing (h : Abreast code t s) (p q : Option Pending) :
    Abreast code { t with owed := p } { s with owed := q } :=
  have ⟨D, K, h1, h2⟩ := h
  ⟨D, K, h1, h2.pc, h2.msg, h2.reg, h2.cap⟩

theorem Abreast.reads (hc : code.WritesFirst) (h : Abreast code t s) (hi : code.instr t.pc = some ins) :
    ∀ r ∈ ins.flow.2.1, t.reg r = s.reg r := by
  obtain ⟨D, K, h1, h2⟩ := h
  exact fun r hr => h2.reg r ((hc _ _ _ _ h1 hi).1 r hr)

/-- From two controls a loader or a crash may leave. -/
theorem Abreast.start (h : RestartTCtlOk code c t) (h' : RestartTCtlOk code c s) :
    Abreast code t s ∧ t.owed = none ∧ s.owed = none := by
  have h1 : ∀ {t : TCtl}, RestartTCtlOk code c t → t.pc = code.entry c ∧ t.msg = (fun _ => none) ∧ t.owed = none := by
    rintro t (h | rfl)
    · exact ⟨h.1, funext fun r => (h.2.1 r).2.2.2.2.1, h.2.2.2⟩
    · exact ⟨rfl, rfl, rfl⟩
  obtain ⟨a1, a2, a3⟩ := h1 h
  obtain ⟨b1, b2, b3⟩ := h1 h'
  exact ⟨⟨fun _ => True, fun _ => True, a1 ▸ .entry c, a1.trans b1.symm, a2.trans b2.symm,
    fun _ h => (h trivial).elim, fun _ h => (h trivial).elim⟩, a3, b3⟩

/-- An instruction without an event keeps the two level. -/
theorem Abreast.silent (hc : code.WritesFirst) (hirr : ∀ j, ¬ Hb x j j) (h : Abreast code t s)
    (hi : code.instr t.pc = some ins) {f : Nat → Nat → Nat} (h₁ : Silent x f c n (t.atJoin code.joinAt) ins t')
    (h₂ : Silent x f c n (s.atJoin code.joinAt) ins s') : Abreast code t' s' := by
  obtain ⟨D, K, h1, h2⟩ := h
  obtain ⟨hr, -⟩ := hc _ _ _ _ h1 hi
  have h3 : (t.atJoin code.joinAt).SameBut D K (s.atJoin code.joinAt) := ⟨h2.pc, h2.msg, h2.reg, h2.cap⟩
  obtain ⟨u, h4, h5⟩ := h₁.sameBut h3 hr
  cases h4.determined hirr h₂
  exact ⟨_, _, .next h1 hi h₁.goes_on, h5⟩

/-- An instruction without an event that one runs the other can run too. -/
theorem Abreast.runs (hc : code.WritesFirst) (h : Abreast code t s) (hi : code.instr t.pc = some ins)
    {f : Nat → Nat → Nat} (h₁ : Silent x f c n (t.atJoin code.joinAt) ins t') :
    ∃ s', Silent x f c n (s.atJoin code.joinAt) ins s' := by
  obtain ⟨D, K, h1, h2⟩ := h
  obtain ⟨hr, -⟩ := hc _ _ _ _ h1 hi
  obtain ⟨u, h4, -⟩ := h₁.sameBut (t := t.atJoin code.joinAt) (u := s.atJoin code.joinAt)
    ⟨h2.pc, h2.msg, h2.reg, h2.cap⟩ hr
  exact ⟨u, h4⟩

/-- An instruction with an event keeps the two level. -/
theorem Abreast.emit (hc : code.WritesFirst) (hth : ins.Threaded) (h : Abreast code t s)
    (hi : code.instr t.pc = some ins) {dur dur' : Instr → Nat} (h₁ : Emits x hw dur c n (t.atJoin code.joinAt) ins e t')
    (h₂ : Emits x hw dur' c n (s.atJoin code.joinAt) ins e s') : Abreast code t' s' := by
  obtain ⟨D, K, h1, h2⟩ := h
  have h3 : (t.atJoin code.joinAt).SameBut D K (s.atJoin code.joinAt) := ⟨h2.pc, h2.msg, h2.reg, h2.cap⟩
  replace h3 := Emits.same hth h3 h₁ h₂ rfl
  rcases h₁.goes_on with h4 | h4
  · exact ⟨_, _, .next h1 hi h4, h3⟩
  · exact ⟨D, K, by rw [show t'.pc = t.pc from h4]; exact h1, h3.pc, h3.msg, fun r hr => h3.reg r fun h => hr h.1,
      fun k hk => h3.cap k fun h => hk h.1⟩

end Gabbro.Core.Axiomatic
