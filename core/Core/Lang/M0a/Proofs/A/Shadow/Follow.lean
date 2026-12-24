module

public import Core.Lang.M0a.Proofs.Front.Fed
public import Core.Lang.M0a.Proofs.A.Guarantees
public import Core.Lang.M0a.Proofs.A.Shadow.Shade
public import Core.Trusted.Proofs.Runs.Flow.Clock.ClockFlowRun

/-
  The flow leg on A: along every run of an accepted text the shadow of the program carries no label in what it reads, so
  every effect flows where its declaration says.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

/-- What holds at the start and is kept by every step of a trace holds along it. -/
theorem trace_follow {step : CSys → Option CEv → CSys → Prop} {u₀ : CSys} {tr : List (Option CEv × CSys)}
    {P : Nat → CSys → Prop} (h : Trace step u₀ tr) (h0 : P 0 u₀)
    (hs : ∀ k e, (tr[k]?).map Prod.fst = some e → step (preState u₀ tr k) e (preState u₀ tr (k + 1)) →
      P k (preState u₀ tr k) → P (k + 1) (preState u₀ tr (k + 1))) : ∀ k, k ≤ tr.length → P k (preState u₀ tr k)
  | 0, _ => h0
  | k + 1, hk => by
    have h1 : (tr[k]?).map Prod.fst = some tr[k].1 := by rw [List.getElem?_eq_getElem hk]; rfl
    exact hs k _ h1 (h.step_at h1) (trace_follow h h0 hs k (Nat.le_of_lt hk))

variable {p : Prog} {hw : Hw} {code : Code} {u₀ : CSys} {tr : List (Option CEv × CSys)} {k : Nat}

/-- The shadow after an instruction of the stage. -/
theorem shadow_act {r : Option Step} {v rd : Bool} {d cell w : Nat} {i : Instr}
    (h : (tr[k]?).map Prod.fst = some (some (.act 0 r v d cell w rd)))
    (hi : code.instr ((preState u₀ tr k).ctl 0).pc = some i)
    (hf : InstrForm i) :
    ∃ sh words fl, sh = (shadowOf code u₀ tr k 0).step ((preState u₀ tr k).ctl 0).pc i
        (code.joinAt ((preState u₀ tr k).ctl 0).pc) ((preState u₀ tr (k + 1)).ctl 0).lab
        ((preState u₀ tr (k + 1)).ctl 0).capLab
        (msgAnsOf (preState u₀ tr k).ref (crashEpoch tr k) 0 ((preState u₀ tr k).ctl 0))
        (match i with
          | .take _ q => some (((preState u₀ tr k).ctl 0).reg q,
              shownTagged (preState u₀ tr k).ref (crashEpoch tr k) 0 (((preState u₀ tr k).ctl 0).reg q))
          | _ => none) words fl .clock (2 ^ 64) ∧
      (shadowOf code u₀ tr (k + 1) 0 = sh ∨ ∃ b n, shadowOf code u₀ tr (k + 1) 0 = sh.clearMem b n) := by
  rw [shadowOf, h]
  dsimp only
  rw [if_pos rfl, hi]
  cases i with
  | allocS a st w lb kd pu ly ex =>
    refine ⟨_, (Instr.allocS a st w lb kd pu ly ex).memWords (fun r => (((preState u₀ tr k).ctl 0).cap r).loc)
      ((preState u₀ tr k).ctl 0).addr, 0, rfl, ?_⟩
    dsimp only
    split
    · exact .inl rfl
    · exact .inl rfl
    · split
      · exact .inr ⟨_, _, rfl⟩
      · exact .inl rfl
  | const | arith | jump | branch | load | store | send | ask | msgPayload | msgPresent | stop | free | assert | take =>
    exact ⟨_, _, _, rfl, .inl rfl⟩
  | _ => exact hf.elim

theorem Mild.contrib {outside : Ctx → Bool} {cs qs : List Nat} {s : State} {r : Step} (h : Mild outside cs qs s r) :
    r.shapeContrib = 0 := by
  cases r with
  | alloc => exact h.2.2.2.2.2.2.2.2.2.1
  | free => exact h.2.2.2.2.1
  | grant => exact h.2.2.1
  | share => exact h.2.1
  | endCtx => exact h.2.2.1
  | access | send | ask | clause | recv | allocFail | tick | touch | flushDev | writeBack | crash | spec
    | noise | clockJump | spawn | spawnFail | join | mark | require | lockAcquire | lockWait | lockRelease => rfl
  | _ => exact h.elim

/-- A step of the outside but a crash leaves the shadow as it is. -/
theorem shadow_env {outside : Ctx → Bool} {cs qs : List Nat} {r : Step}
    (h : (tr[k]?).map Prod.fst = some (some (.env r))) (hm : Mild outside cs qs (preState u₀ tr k).ref r) (hn :
      r ≠ .crash) :
    shadowOf code u₀ tr (k + 1) 0 = shadowOf code u₀ tr k 0 := by
  have h0 := hm.contrib
  rw [shadowOf, h]
  cases r with
  | crash => exact (hn rfl).elim
  | alloc | access | free | send | ask | grant | share | endCtx | clause | recv | allocFail | tick | touch | flushDev
  | writeBack
    | spec | noise | clockJump | spawn | spawnFail | join | mark | require | lockAcquire | lockWait | lockRelease =>
    dsimp only
    rw [h0, if_pos rfl]
    show { shadowOf code u₀ tr k 0 with shape := (shadowOf code u₀ tr k 0).shape ||| 0 } = _
    rw [Nat.or_zero]
  | _ => exact hm.elim

/-- A step that is a crash, after which the program is at its entry, or none. -/
theorem crash_or_not {code : Code} {decl : Decl} {u v : CSys} {e : Option CEv} (h : CStep code decl hw u e v) :
    e = some (.env .crash) ∧ (v.ctl 0).pc = code.entry 0 ∨ e ≠ some (.env .crash) := by
  by_cases he : e = some (.env .crash)
  · refine .inl ⟨he, ?_⟩
    subst he
    cases h with
    | env _ h7 => exact (h7.1 (.inl rfl) 0).elim And.left fun h => congrArg Ctl.pc h
  · exact .inr he

/-- What neither the program nor a crash does leaves the registers and the shadow of the program alone. -/
theorem idle_step {code : Code} {decl : Decl} {cs qs : List Nat} (hc : Calm decl hw) {e : Option CEv}
    (hk : (tr[k]?).map Prod.fst = some e) (hs : CStep code decl hw (preState u₀ tr k) e (preState u₀ tr (k + 1)))
    (hn : e ≠ some (.env .crash)) (hm : ∀ r, e = some (.env r) → Mild decl.outside cs qs (preState u₀ tr k).ref r)
    (ha : ∀ c r b d cell w rd, e ≠ some (.act c r b d cell w rd)) :
    (preState u₀ tr (k + 1)).ctl 0 = (preState u₀ tr k).ctl 0 ∧
      shadowOf code u₀ tr (k + 1) 0 = shadowOf code u₀ tr k 0 := by
  have ff : ∀ {b : Bool}, b = true → b = false → False := fun h h' => by rw [h] at h'; cases h'
  have env : ∀ r, e = some (.env r) → shadowOf code u₀ tr (k + 1) 0 = shadowOf code u₀ tr k 0 := fun r hr => by
    subst hr
    exact shadow_env hk (hm r rfl) fun h => hn (by rw [h])
  generalize hv : preState u₀ tr (k + 1) = v at hs ⊢
  generalize preState u₀ tr k = u at hs
  cases hs with
  | act => exact (ha _ _ _ _ _ _ _ rfl).elim
  | @env r ctl' h6 h7 =>
    have hr : r ≠ .crash := fun h => hn (by rw [h])
    have h8 : r ≠ .crashWarm := fun h => by subst h; exact ff hc.reset h6.2
    refine ⟨congrFun ((h7.2 ⟨hr, h8⟩).trans (afterOutside_main hr h8 fun d hd => ?_)) 0, env r rfl⟩
    rw [hd] at h6
    exact ff hc.reset h6.1
  | spec | noise | clockJump => exact ⟨rfl, by rw [shadowOf, hk]⟩
  | undRegRead h1 => exact (ff hc.undeclared h1).elim
  | physObsCF h1 => exact (ff hc.physical h1).elim
  | glitch _ h1 | glitchPc _ h1 => exact h1.elim (fun h1 => (ff h1 hc.cpuFaults).elim) fun h1 => (ff hc.stable h1).elim
  | undSet _ h1 => exact (ff hc.undeclared h1).elim
  | restore h1 => exact (ff hc.restore h1).elim

/-- The shadow carries no label but in registers not written since the start. -/
def Dim (code : Code) (sh : Shadow Ans) (pc : Nat) : Prop := ∃ D K, code.Unwritten D K pc ∧ Shade sh D K

section follow

variable (hp : p.Accepted) (hw' : Selected p.text hw)

include hp hw'

/-- The instruction a step of the program does, and what it leaves. -/
theorem Alive.wrote {u v : CSys} (h : Alive p hw u) {c : Ctx} {r : Option Step} {b rd : Bool} {d cell w : Nat}
    (hs : CStep (elaborateText p.text) (Decl.ofText p.text) hw u (some (.act c r b d cell w rd)) v) :
    c = 0 ∧ ∃ i d' tl, u.ref.ended 0 = false ∧ (elaborateText p.text).instr (u.ctl 0).pc = some i ∧ InstrForm i ∧
      Wrote i (u.ctl 0) (v.ctl 0) ∧
        Exec hw u.ref 0 ((u.ctl 0).atJoin (elaborateText p.text)) d' tl i r (v.ctl 0) := by
  have hu := h.world hp hw'
  cases hs with
  | @act _ i _ l h1 h2 h3 h4 h5 h6 =>
    have h0 : c = 0 := by
      rw [hu.started] at h3
      exact decide_eq_true_eq.mp h3
    subst h0
    have hm : ∀ r', r = some r' → Mild (Decl.ofText p.text).outside p.linkNumbers p.questionNumbers u.ref r' :=
      fun r' hr => h.acts hp hw' h4 h5 (hr ▸ h6)
    have hlab : ∀ x k o w t wd, i = .load x k o w t wd →
        u.ref.wordLabel ((u.ctl 0).cap k) ((u.ctl 0).addr k o) = 0 := by
      rintro x k o w t wd rfl
      cases h6
      rw [State.wordLabel, h.tidy.fresh, if_neg List.not_mem_nil]
      exact usable_label h.tidy (hm _ rfl).1
    have hb := (h.blank.exec_ hp.writesFirst h5 (hp.instrForm h5).crew.team h.tidy.shape h.tidy.told hlab
      (crew_waits (hp.instrForm h5).crew h6) h6).2
    have hv : upd u.ctl 0 l 0 = l := upd_self ..
    rw [← hv] at hb h6
    exact ⟨rfl, i, _, _, h4, h5, hp.instrForm h5, hb, h6⟩

/-- Along a run of an accepted text the shadow stays without a label where the program reads it. -/
theorem Alive.dim (h : Alive p hw u₀) (h0 : (u₀.ctl 0).pc = (elaborateText p.text).entry 0)
    (ht : Trace (CStep (elaborateText p.text) (Decl.ofText p.text) hw) u₀ tr) : ∀ k, k ≤ tr.length →
      Alive p hw (preState u₀ tr k) ∧
        Dim (elaborateText p.text) (shadowOf (elaborateText p.text) u₀ tr k 0) ((preState u₀ tr k).ctl 0).pc := by
  refine trace_follow (P := fun k u => Alive p hw u ∧
    Dim (elaborateText p.text) (shadowOf (elaborateText p.text) u₀ tr k 0) (u.ctl 0).pc) ht
    ⟨h, _, _, by rw [h0]; exact .entry 0, .start _ _⟩ fun k e hk hs hu => ?_
  have hc := hp.calm hw'
  have ff : ∀ {b : Bool}, b = true → b = false → False := fun h h' => by rw [h] at h'; cases h'
  obtain ⟨h1, D, K, h2, h3⟩ := hu
  obtain ⟨h4, h5⟩ := h1.step hp hw' hs
  refine ⟨h4, ?_⟩
  have henv : ∀ r, e = some (.env r) → Mild (Decl.ofText p.text).outside p.linkNumbers p.questionNumbers
      (preState u₀ tr k).ref r := fun r hr => by
    subst hr
    exact h5.mild 0 r rfl
  by_cases ha : ∃ c r b d cell w rd, e = some (.act c r b d cell w rd)
  · obtain ⟨c, r, b, d, cell, w, rd, rfl⟩ := ha
    obtain ⟨rfl, i, _, _, _, h6, h7, h8, _⟩ := h1.wrote hp hw' hs
    obtain ⟨sh, words, fl, h9, h10⟩ := shadow_act hk h6 h7
    have h11 : Shade sh (fun r => D r ∧ r ∉ i.flow.1) fun k => K k ∧ k ∉ i.flow.2.2.1 := by
      rw [h9]
      exact Shade.step h7.crew h3 (hp.writesFirst D K _ i h2 h6) h8.num h8.cap
    refine ⟨_, _, .next h2 h6 h8.pc, ?_⟩
    rcases h10 with h10 | ⟨b, n, h10⟩
    · rw [h10]
      exact h11
    · rw [h10]
      exact ⟨h11.ctl, h11.lab, h11.capLab, h11.msgLab, h11.course⟩
  · rcases crash_or_not hs with ⟨rfl, hx⟩ | hn
    · refine ⟨_, _, by rw [hx]; exact .entry 0, ?_⟩
      rw [shadowOf, hk]
      have := Shade.start (α := Ans) ((preState u₀ tr (k + 1)).ctl 0).lab ((preState u₀ tr (k + 1)).ctl 0).capLab
      exact ⟨this.ctl, this.lab, this.capLab, this.msgLab, this.course⟩
    · obtain ⟨h6, h7⟩ := idle_step (code := elaborateText p.text) hc hk hs hn henv
        fun c r b d cell w rd h => ha ⟨c, r, b, d, cell, w, rd, h⟩
      rw [h7, h6]
      exact ⟨D, K, h2, h3⟩

/-- The flow leg on A from every start of an accepted text. -/
theorem Starts.flows (h : Starts p hw u₀) {level chan : Nat → Nat} :
    FlowsKept (CStep (elaborateText p.text) (Decl.ofText p.text) hw) (elaborateText p.text) level chan u₀ := by
  refine ⟨hp.writesFirst, fun tr ht k c r b d cell w rd ins hk hi => ?_⟩
  have hl : k < tr.length := by
    obtain ⟨x, hx, _⟩ := Option.map_eq_some_iff.mp hk
    exact (List.getElem?_eq_some_iff.mp hx).1
  obtain ⟨h1, D, K, h2, h3⟩ := h.alive.dim hp hw' h.begins.pc ht k (Nat.le_of_lt hl)
  obtain ⟨rfl, i, _, _, _, h4, h5, _⟩ := h1.wrote hp hw' (ht.step_at hk)
  rw [hi] at h4
  cases h4
  have h6 := hp.writesFirst D K _ ins h2 hi
  have h7 := h3.at ((preState u₀ tr k).ctl 0).pc
  have h8 := h7.inLab h6
  have h9 := h7.ctlLab
  have zero : ∀ {a b : Nat}, a = 0 → Ref.Flows a b := fun h => by rw [h]; exact flows_zero _
  cases ins with
  | send z v lb ch rel au =>
    refine zero (or_zero_ (or_zero_ (or_zero_ h5.1 (h7.lab z (h6.1 z (.head _)))) ?_) h9)
    split
    · rfl
    · exact h7.lab v (h6.1 v (.tail _ (.head _)))
  | ask => exact or_zero_ h7.course h8
  | allocS => exact zero (or_zero_ h8 h1.tidy.shape)
  | store => exact ⟨zero h8, True.intro, .inl h9⟩
  | free => exact zero h8
  | stop => exact or_zero_ h7.course h8
  | const | arith | jump | branch | load | msgPayload | msgPresent | assert | take => trivial
  | _ => exact h5.elim

end follow

end Gabbro.Core.Lang.M0a
