module

public import Core.Lang.M0a.Proofs.Front.Fed
public import Core.Lang.M0a.Proofs.A.Guarantees
public import Core.Lang.M0a.Proofs.A.Shadow.Shade
public import Core.Trusted.Proofs.Runs.Flow.Clock.ClockFlowRun

/-
  The flow leg on A: along every run of an accepted text the shadow of each context has no label in what it reads, so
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

variable {p : Prog} {hw : Hw} {code : Code} {u₀ : CSys} {tr : List (Option CEv × CSys)} {k : Nat} {c d : Ctx}

/-- The answers context `c` has in its message registers before step `k`. -/
def heldAns (u₀ : CSys) (tr : List (Option CEv × CSys)) (k : Nat) (c : Ctx) : Reg → List Ans :=
  msgAnsOf (preState u₀ tr k).ref (crashEpoch tr k) c ((preState u₀ tr k).ctl c)

/-- The shadow of a context after an instruction of its own. -/
theorem shadow_act {r : Option Step} {v rd : Bool} {n cell w : Nat} {i : Instr}
    (h : (tr[k]?).map Prod.fst = some (some (.act c r v n cell w rd)))
    (hi : code.instr ((preState u₀ tr k).ctl c).pc = some i)
    (hf : TeamForm i) :
    ∃ sh words fl, sh = (shadowOf code u₀ tr k c).step ((preState u₀ tr k).ctl c).pc i
        (code.joinAt ((preState u₀ tr k).ctl c).pc) ((preState u₀ tr (k + 1)).ctl c).lab
        ((preState u₀ tr (k + 1)).ctl c).capLab (heldAns u₀ tr k c)
        (match i with
          | .take _ q => some (((preState u₀ tr k).ctl c).reg q,
              shownTagged (preState u₀ tr k).ref (crashEpoch tr k) c (((preState u₀ tr k).ctl c).reg q))
          | _ => none) words fl .clock (2 ^ 64) ∧
      (shadowOf code u₀ tr (k + 1) c = sh ∨ ∃ b n, shadowOf code u₀ tr (k + 1) c = sh.clearMem b n) := by
  rw [shadowOf, h]
  dsimp only
  rw [if_pos rfl, hi]
  cases i with
  | allocS a st w lb kd pu ly ex =>
    refine ⟨_, (Instr.allocS a st w lb kd pu ly ex).memWords (fun r => (((preState u₀ tr k).ctl c).cap r).loc)
      ((preState u₀ tr k).ctl c).addr, 0, rfl, ?_⟩
    dsimp only
    split
    · exact .inl rfl
    · exact .inl rfl
    · split
      · exact .inr ⟨_, _, rfl⟩
      · exact .inl rfl
  | const | arith | jump | branch | load | store | send | ask | msgPayload | msgPresent | stop | free | assert | take
    | spawn | join | mark | require | lock | unlock | share | pick | grant =>
    exact ⟨_, _, _, rfl, .inl rfl⟩
  | _ => exact hf.elim

/-- An instruction of another context leaves the shadow as it is, but for the answers the shape of the memory depends
    on. -/
theorem shadow_other {r : Option Step} {v rd : Bool} {n cell w : Nat} {i : Instr}
    (h : (tr[k]?).map Prod.fst = some (some (.act d r v n cell w rd)))
    (hi : code.instr ((preState u₀ tr k).ctl d).pc = some i) (hcd : c ≠ d) :
    ∃ m xs, shadowOf code u₀ tr (k + 1) c = { shadowOf code u₀ tr k c with
        shape := m, shapeAns := (shadowOf code u₀ tr k c).shapeAns ++ xs } ∧
      ∀ a ∈ xs, a ∈ (shadowOf code u₀ tr k d).shapeAnsOf i (heldAns u₀ tr k d) := by
  rw [shadowOf, h]
  dsimp only
  rw [if_neg (Ne.symm hcd), hi]
  cases r with
  | none => exact ⟨(shadowOf code u₀ tr k c).shape, [], by rw [List.append_nil], nofun⟩
  | some r => exact ⟨_, _, rfl, fun _ => id⟩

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
    shadowOf code u₀ tr (k + 1) c = shadowOf code u₀ tr k c := by
  have h0 := hm.contrib
  rw [shadowOf, h]
  cases r with
  | crash => exact (hn rfl).elim
  | alloc | access | free | send | ask | grant | share | endCtx | clause | recv | allocFail | tick | touch | flushDev
  | writeBack
    | spec | noise | clockJump | spawn | spawnFail | join | mark | require | lockAcquire | lockWait | lockRelease =>
    dsimp only
    rw [h0, if_pos rfl]
    show { shadowOf code u₀ tr k c with shape := (shadowOf code u₀ tr k c).shape ||| 0 } = _
    rw [Nat.or_zero]
  | _ => exact hm.elim

/-- What neither a context of the program nor a crash does leaves the registers and the shadows alone. -/
theorem idle_step {code : Code} {decl : Decl} {cs qs : List Nat} (hc : Calm decl hw) {e : Option CEv}
    (hk : (tr[k]?).map Prod.fst = some e) (hs : CStep code decl hw (preState u₀ tr k) e (preState u₀ tr (k + 1)))
    (hn : e ≠ some (.env .crash)) (hm : ∀ r, e = some (.env r) → Mild decl.outside cs qs (preState u₀ tr k).ref r)
    (ha : ∀ c r b d cell w rd, e ≠ some (.act c r b d cell w rd)) :
    (preState u₀ tr (k + 1)).ctl = (preState u₀ tr k).ctl ∧
      ∀ c, shadowOf code u₀ tr (k + 1) c = shadowOf code u₀ tr k c := by
  have ff : ∀ {b : Bool}, b = true → b = false → False := fun h h' => by rw [h] at h'; cases h'
  have env : ∀ r, e = some (.env r) → ∀ c, shadowOf code u₀ tr (k + 1) c = shadowOf code u₀ tr k c := fun r hr c => by
    subst hr
    exact shadow_env hk (hm r rfl) fun h => hn (by rw [h])
  generalize hv : preState u₀ tr (k + 1) = v at hs ⊢
  generalize preState u₀ tr k = u at hs
  cases hs with
  | act => exact (ha _ _ _ _ _ _ _ rfl).elim
  | @env r ctl' h6 h7 =>
    have hr : r ≠ .crash := fun h => hn (by rw [h])
    have h8 : r ≠ .crashWarm := fun h => by subst h; exact ff hc.reset h6.2
    refine ⟨(h7.2 ⟨hr, h8⟩).trans (afterOutside_main hr h8 fun d hd => ?_), env r rfl⟩
    rw [hd] at h6
    exact ff hc.reset h6.1
  | spec | noise | clockJump => exact ⟨rfl, fun _ => by rw [shadowOf, hk]⟩
  | undRegRead h1 => exact (ff hc.undeclared h1).elim
  | physObsCF h1 => exact (ff hc.physical h1).elim
  | glitch _ h1 | glitchPc _ h1 => exact h1.elim (fun h1 => (ff h1 hc.cpuFaults).elim) fun h1 => (ff hc.stable h1).elim
  | undSet _ h1 => exact (ff hc.undeclared h1).elim
  | restore h1 => exact (ff hc.restore h1).elim

/-- The shadow carries no label but in registers not written since the start. -/
def Dim (code : Code) (sh : Shadow Ans) (pc : Nat) : Prop := ∃ D K, code.Unwritten D K pc ∧ Shade sh D K

/-- The instruction `i` a context does: public labels in what it writes, and the next address, or it waits for a lock
    and stays where it is. -/
def Moves (i : Instr) (l l' : Ctl) : Prop :=
  Wrote i l l' ∨ i.flow.1 = [] ∧ i.flow.2.2.1 = [] ∧ l'.pc = l.pc

theorem Dim.act {sh : Shadow Ans} {pc : Nat} {i : Instr} {l l' : Ctl} {join : Option Nat}
    {msgAns : Reg → List Ans} {took : Option (Nat × Option Ans)} {words : List Nat} {fl : Nat} (hr : code.WritesFirst)
    (h : Dim code sh pc) (hp : l.pc = pc) (hi : code.instr pc = some i) (hf : TeamForm i) (hm : Moves i l l') :
    Dim code (sh.step pc i join l'.lab l'.capLab msgAns took words fl .clock (2 ^ 64)) l'.pc := by
  obtain ⟨D, K, h1, h2⟩ := h
  rcases hm with hm | ⟨h3, h4, h5⟩
  · exact ⟨_, _, .next h1 hi (hp ▸ hm.pc), .step hf h2 (hr D K _ i h1 hi) hm.num hm.cap⟩
  · refine ⟨D, K, by rw [h5, hp]; exact h1, (Shade.step hf h2 (hr D K _ i h1 hi) (fun q hq => ?_) fun q hq => ?_).mono
      (fun _ => And.left) fun _ => And.left⟩
    · rw [h3] at hq; cases hq
    · rw [h4] at hq; cases hq

section follow

variable {G : Rig} {decl : Decl} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {see : Ctx → List Nat}

variable (hG : G.Ok code decl hw ρ t W)

include hG

/-- The instruction a step of a context does, and what it leaves. -/
theorem Rig.Alive.wrote {u v : CSys} (h : G.Alive code decl hw see u) {r : Option Step} {b rd : Bool}
    {n cell w : Nat} (hs : CStep code decl hw u (some (.act c r b n cell w rd)) v) :
    c ∈ G.crew ∧ ∃ i n' tl, u.ref.started c = true ∧ u.ref.ended c = false ∧
      code.instr (u.ctl c).pc = some i ∧ TeamForm i ∧ Moves i (u.ctl c) (v.ctl c) ∧
        Exec hw u.ref c ((u.ctl c).atJoin code) n' tl i r (v.ctl c) ∧ ∀ d, d ≠ c → v.ctl d = u.ctl d := by
  obtain ⟨w, tr, hseg, howe⟩ := h.seg
  cases hs with
  | @act _ i _ l h1 h2 h3 h4 h5 h6 =>
    have hcm := hseg.member c h3
    have ha := fun r' (hr : r = some r') => h.acts hG hseg howe h3 h4 h5 (hr ▸ h6)
    have hlab : ∀ x k o w t wd, i = .load x k o w t wd →
        u.ref.wordLabel ((u.ctl c).cap k) ((u.ctl c).addr k o) = 0 := by
      rintro x k o w t wd rfl
      cases h6
      rw [State.wordLabel, h.tidy.fresh, if_neg List.not_mem_nil]
      exact usable_label h.tidy (ha _ rfl).1.1
    have hl : l = upd u.ctl c l c := (if_pos rfl).symm
    refine ⟨hcm, i, _, _, h3, h4, h5, hG.ok.form h5, ?_, exec_eq h6 hl.symm, fun d hd => if_neg hd⟩
    show Moves i (u.ctl c) (upd u.ctl c l c)
    rw [← hl]
    by_cases hw' : ∃ c k, r = some (.lockWait c k)
    · obtain ⟨c', k', rfl⟩ := hw'
      cases h6
      exact .inr ⟨rfl, rfl, rfl⟩
    · exact .inl ((h.blank c hcm).exec_ hG.reads h5 (hG.ok.form h5) h.tidy.shape hG.calm.pool h.tidy.told hlab
        (fun c k h => hw' ⟨c, k, h⟩) h6).2

omit hG in
/-- What a crash leaves: every context at its entry, without an answer. -/
theorem crash_starts {u v : CSys} (hs : CStep code decl hw u (some (.env .crash)) v) (c : Ctx) :
    (v.ctl c).pc = code.entry c ∧ ∀ m, (v.ctl c).msg m = none := by
  cases hs with
  | env _ h =>
    rcases h.1 (.inl rfl) c with h | h
    · exact ⟨h.1, fun m => (h.2.1 m).2.2.2.2.1⟩
    · exact ⟨congrArg Ctl.pc h, fun m => congrFun (congrArg Ctl.msg h) m⟩

/-- Along a run each context's shadow stays without a label where the context reads it. -/
theorem Rig.Alive.dim (h : G.Alive code decl hw see u₀) (h0 : ∀ c ∈ G.crew, (u₀.ctl c).pc = code.entry c)
    (ht : Trace (CStep code decl hw) u₀ tr) : ∀ k, k ≤ tr.length →
      (∃ see, G.Alive code decl hw see (preState u₀ tr k)) ∧
        ∀ c ∈ G.crew, Dim code (shadowOf code u₀ tr k c) ((preState u₀ tr k).ctl c).pc := by
  refine trace_follow (P := fun k u => (∃ see, G.Alive code decl hw see u) ∧
    ∀ c ∈ G.crew, Dim code (shadowOf code u₀ tr k c) (u.ctl c).pc) ht
    ⟨⟨_, h⟩, fun c hc => ⟨_, _, by rw [h0 c hc]; exact .entry c, .start _ _⟩⟩ fun k e hk hs hu => ?_
  obtain ⟨⟨see, h1⟩, h2⟩ := hu
  obtain ⟨h4, h5, _⟩ := h1.step hG hs
  refine ⟨⟨_, h4⟩, fun c hc => ?_⟩
  by_cases ha : ∃ c r b d cell w rd, e = some (.act c r b d cell w rd)
  · obtain ⟨d, r, b, n, cell, w, rd, rfl⟩ := ha
    obtain ⟨_, i, _, _, _, _, h6, h7, h8, _, h9⟩ := h1.wrote hG hs
    by_cases hcd : c = d
    · subst hcd
      obtain ⟨sh, words, fl, h10, h11⟩ := shadow_act hk h6 h7
      have h12 : Dim code sh ((preState u₀ tr (k + 1)).ctl c).pc := by
        rw [h10]
        exact (h2 c hc).act hG.reads rfl h6 h7 h8
      rcases h11 with h11 | ⟨b, n, h11⟩
      · rw [h11]
        exact h12
      · obtain ⟨D, K, g1, g2⟩ := h12
        rw [h11]
        exact ⟨D, K, g1, g2.ctl, g2.lab, g2.capLab, g2.msgLab, g2.course⟩
    · obtain ⟨m, xs, h10, _⟩ := shadow_other hk h6 hcd
      obtain ⟨D, K, g1, g2⟩ := h2 c hc
      rw [h10, h9 c hcd]
      exact ⟨D, K, g1, g2.ctl, g2.lab, g2.capLab, g2.msgLab, g2.course⟩
  · by_cases hn : e = some (.env .crash)
    · subst hn
      refine ⟨_, _, by rw [(crash_starts hs c).1]; exact .entry c, ?_⟩
      rw [shadowOf, hk]
      have := Shade.start (α := Ans) ((preState u₀ tr (k + 1)).ctl c).lab ((preState u₀ tr (k + 1)).ctl c).capLab
      exact ⟨this.ctl, this.lab, this.capLab, this.msgLab, this.course⟩
    · obtain ⟨h6, h7⟩ := idle_step (code := code) hG.calm hk hs hn
        (fun r hr => by subst hr; exact h5.mild 0 r rfl) fun c r b d cell w rd h => ha ⟨c, r, b, d, cell, w, rd, h⟩
      rw [h7, h6]
      exact h2 c hc

/-- The flow leg on A for a program of several contexts. -/
theorem Rig.Alive.flows (h : G.Alive code decl hw see u₀) (h0 : ∀ c ∈ G.crew, (u₀.ctl c).pc = code.entry c)
    {level chan : Nat → Nat} : FlowsKept (CStep code decl hw) code hw level chan u₀ := by
  refine ⟨hG.reads, fun tr ht k c r b d cell w rd ins hk hi => ?_⟩
  have hl : k < tr.length := by
    obtain ⟨x, hx, _⟩ := Option.map_eq_some_iff.mp hk
    exact (List.getElem?_eq_some_iff.mp hx).1
  obtain ⟨⟨_, h1⟩, h2⟩ := h.dim hG h0 ht k (Nat.le_of_lt hl)
  obtain ⟨hc, i, _, _, _, _, h4, h5, _⟩ := h1.wrote hG (ht.step_at hk)
  obtain ⟨D, K, h2, h3⟩ := h2 c hc
  rw [hi] at h4
  cases h4
  have h6 := hG.reads D K _ ins h2 hi
  have h7 := h3.at ((preState u₀ tr k).ctl c).pc
  have h8 := h7.inLab h6
  have h9 := h7.ctlLab
  have zero : ∀ {a b : Nat}, a = 0 → Ref.Flows a b := fun h => by rw [h]; exact flows_zero _
  cases ins with
  | send z v lb ch rel au =>
    refine zero (or_zero_ (or_zero_ (or_zero_ h5.1 (h7.lab z (h6.1 z (.head _)))) ?_) h9)
    split
    · rfl
    · exact h7.lab v (h6.1 v (.tail _ (.head _)))
  | ask | stop | spawn | join | lock | unlock => exact or_zero_ h7.course h8
  | allocS => exact zero (or_zero_ h8 ((State.room_none hG.calm.pool _).trans h1.tidy.shape))
  | store => exact ⟨zero h8, True.intro, .inl h9⟩
  | free | grant | share => exact zero h8
  | const | arith | jump | branch | load | msgPayload | msgPresent | assert | take | pick | mark | require => trivial
  | _ => exact h5.elim

end follow

/-- The flow leg on A from every start of an accepted text. -/
theorem Starts.flows (hp : p.Ok) (hw' : Selected p.text hw) (h : Starts p hw u₀) {level chan : Nat → Nat} :
    FlowsKept (CStep (elaborateText p.text) (Decl.ofText p.text) hw) (elaborateText p.text) hw level chan u₀ :=
  (h.rig hp hw').flows (hp.rig hw') fun c _ => h.begins.at_ c

end Gabbro.Core.Lang.M0a
