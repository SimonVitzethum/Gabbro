module

public import Core.Lang.M0a.Proofs.NonVacuous.Reach.Slow
public import Core.Lang.M0a.Proofs.NonVacuous.Secret.Stale

/-
  Every choice of a transient run on A is one an accepted text sees (`open_choices`): on a core that predicts what it
  likes the run goes to any line of the text, so each kind needs the line that takes it.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

/-- The hardware of A whose core predicts what it likes and forwards what it holds. -/
def wildHw (h : Hw) : Hw :=
  { h with
    bufferSampling := true, storeBypass := true, specBarrier := false, specFollowsCode := false, rsbSafe := false
    bhiSafe := false, divStaleSafe := false, specWindow := 2 }

/-- No row of an accepted text speaks of prediction. -/
theorem accepted_wild {p : String} (ha : accepts p = true) :
    ∃ h, stage.rowsHold p (wildHw h) ∧ CalmHw (wildHw h) := by
  obtain ⟨h₀, hc₀⟩ := Hw.CryptoOk_erfuellbar
  have hk := accepted_kept ha
  have hr := rowsHold_good hc₀ stage p hk
  refine ⟨goodHw { h₀ with pool := none } _ _ _, ⟨fun i hi => ?_, hr.2⟩, ⟨rfl, rfl, rfl, rfl, Nat.one_pos, rfl, rfl,
      rfl, rfl⟩⟩
  have hold := hr.1 i hi
  rcases accepted_row ha hi with h1 | h1 | rfl | rfl
  · simp only [rowsNamed, List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hold
  · unfold catalogue at hold ⊢
    rw [h1] at hold ⊢
    exact hold
  · exact hold
  · exact hold

/-- What stands in a list stands somewhere in the code. -/
theorem stands_of {code : Code} {P : Instr → Bool} : ∀ {l : List (Instr × Option Nat)} {a : Nat},
    AllAt (Holding code) a l →
    (l.any fun x => P x.1) = true → ∃ pc i, code.instr pc = some i ∧ P i = true
  | [], _, _, h => by cases h
  | i :: l, a, h1, h2 => by
    rcases Bool.or_eq_true_iff.mp h2 with h | h
    · exact ⟨a, i.1, h1.1, h⟩
    · exact stands_of h1.2 h

def isLoad : Instr → Bool | .load .. => true | _ => false
def isStoreLine : Instr → Bool | .store .. => true | _ => false
def isRoom : Instr → Bool | .allocS .. => true | _ => false
def isStop : Instr → Bool | .stop => true | _ => false
def isDiv : Instr → Bool | .arith .div .. => true | _ => false

theorem storer_has {P : Instr → Bool} (h : ((Prog.storer.code.instrs (wordReg Prog.storer.text)
      (tempBase Prog.storer.text) (Prog.storer.headLines.length + (Prog.storer.front 0).len)
      ((elaborateText Prog.storer.text).entry 0)).any fun x => P x.1) = true) :
    ∃ pc i, (elaborateText Prog.storer.text).instr pc = some i ∧ P i = true := by
  have h' := Prog.Ok.holdingAt (p := Prog.storer) Prog.storer.zero_context
  rw [Prog.codeOf_zero] at h'
  exact stands_of h' h

theorem storer_load : ∃ pc r k off o ty w, (elaborateText Prog.storer.text).instr pc = some (.load r k off o ty w) := by
  obtain ⟨pc, i, h, h'⟩ := storer_has (P := isLoad) rfl
  cases i <;> first | exact ⟨_, _, _, _, _, _, _, h⟩ | cases h'

theorem storer_store : ∃ pc k q v o ty w a, (elaborateText Prog.storer.text).instr pc =
    some (.store k q v o ty w a) := by
  obtain ⟨pc, i, h, h'⟩ := storer_has (P := isStoreLine) rfl
  cases i <;> first | exact ⟨_, _, _, _, _, _, _, _, h⟩ | cases h'

theorem storer_room : ∃ pc k s z lb kd pu ly ex, (elaborateText Prog.storer.text).instr pc =
    some (.allocS k s z lb kd pu ly ex) := by
  obtain ⟨pc, i, h, h'⟩ := storer_has (P := isRoom) rfl
  cases i <;> first | exact ⟨_, _, _, _, _, _, _, _, _, h⟩ | cases h'

theorem storer_stop : ∃ pc, (elaborateText Prog.storer.text).instr pc = some .stop := by
  obtain ⟨pc, i, h, h'⟩ := storer_has (P := isStop) rfl
  cases i <;> first | exact ⟨_, h⟩ | cases h'

theorem storer_div : ∃ pc r a b, (elaborateText Prog.storer.text).instr pc = some (.arith .div r a b) := by
  obtain ⟨pc, i, h, h'⟩ := storer_has (P := isDiv) rfl
  cases i with
  | arith o _ _ _ => cases o <;> first | exact ⟨_, _, _, _, h⟩ | cases h'
  | _ => cases h'

/-- A run of the text by its own steps comes to a transient run that takes the choice. -/
def ChoiceSeen (ch : TChoice) : Prop :=
  ∃ h es u c pc n cell w ch' sc ds, stage.rowsHold Prog.storer.text h ∧ CalmHw h ∧
    ReachesBy (CStep (elaborateText Prog.storer.text) (Decl.ofText Prog.storer.text) h)
      (codeInit (elaborateText Prog.storer.text) (domainsOfText Prog.storer.text) none)
      (es ++ [some (.spec c pc n cell w sc ds)]) u ∧
    (∀ o ∈ es, Lang.M0a.CEv.Asked o) ∧ ch' ∈ sc ∧ ch'.ctorIdx = ch.ctorIdx ∧ TakenWhole n sc

/-- A transient run from where context 0 of the program stands is a choice the text sees. -/
theorem choice_seen {h : Hw} (hr : stage.rowsHold Prog.storer.text (wildHw h)) (H : CalmHw (wildHw h)) {u : CSys}
    {n w ds : Nat} {ch : TChoice} {sc : List TChoice} {es : List (Option CEv)}
    (hu : ReachesBy (CStep (elaborateText Prog.storer.text) (Decl.ofText Prog.storer.text) (wildHw h))
      (codeInit (elaborateText Prog.storer.text) (domainsOfText Prog.storer.text) none) es u)
    (hq : ∀ o ∈ es, Lang.M0a.CEv.Asked o)
    (h1 : u.ref.started 0 = true) (h2 : u.ref.ended 0 = false) (hn : n ≤ 2)
    (T : Transient (elaborateText Prog.storer.text) (wildHw h) (u.ref.withRegs (Decl.ofText Prog.storer.text) u.ctl) 0
      (u.ref.clockTicks (wildHw h).isolated 0) [] [] n (u.ctl 0) (u.uarch ((wildHw h).timingCell (u.ref.dom 0))) w ds
        sc)
    (hc : ch ∈ sc) (ht : TakenWhole n sc) : ChoiceSeen ch := by
  have hp := Prog.storer_ok
  exact ⟨wildHw h, es, _, 0, _, n, _, w, ch, sc, ds, hr, H, reachesBy_append hu (.cons _ (.spec (fun hf => by
    have := hf 0 h1 hp.home_inside; rw [h2] at this; cases this) hp.home_inside h1 h2 rfl hn (.inl T)) (.refl _)), hq,
    hc, rfl, ht⟩

/-- After a store the word that was there before may still be read by a run ahead. -/
theorem stored_past {code : Code} {decl : Decl} {hw : Hw} {w u : CSys} {cap : Cap} {ev : Event} {e d cell x : Nat}
    {v rd : Bool} (h : CStep code decl hw w (some (.act 0 (some (.access 0 cap ev none e)) v d cell x rd)) u)
    (hk : ev.kind = .write) : u.ref.started 0 = true ∧ u.ref.ended 0 = false ∧
      ∃ l y, u.ref.bypass[0]? = some (0, l, y, false) := by
  generalize hr : some (Step.access 0 cap ev none e) = r at h
  cases h with
  | act _ _ h1 h2 _ _ =>
    subst hr
    refine ⟨h1, h2, ev.loc, w.ref.word ev.loc, ?_⟩
    show (if ev.kind.writes then (0, ev.loc, w.ref.word ev.loc, false) :: w.ref.bypass else w.ref.bypass)[0]? = _
    rw [hk]
    rfl

theorem bypass_withRegs (s : State) (d : Decl) (l : Ctx → Ctl) : (s.withRegs d l).bypass = s.bypass := rfl

theorem run_past_store {code : Code} {hw : Hw} {s : State} {c c' : Ctx} {tl : List (Ctx × Nat)} {ct : Ctl}
    {w pl a v : Nat}
    {r k off : Reg} {o : Order} {ty : Nat} {wd : Width} {f : Bool} (hf : hw.specFollowsCode = false)
    (hb : hw.bufferSampling = true) (hl : code.instr pl = some (.load r k off o ty wd))
    (h : s.bypass[0]? = some (c', a, v, f)) :
    ∃ w' ds, Transient code hw s c tl [] [] 1 ct w w' ds [.redirect pl, .stale 0] :=
  ⟨_, _, .redirect pl (fun h => by rw [hf] at h; cases h.1) (.stale (lb := 0) 0 hl (.inr hb) h .stop)⟩

theorem storer_asked {es : List (Option CEv)} {cap : Cap} {ev : Event} {e d cell x : Nat} {v rd : Bool}
    (h : ∀ o ∈ es, Lang.M0a.CEv.Asked o) :
    ∀ o ∈ es ++ [some (.act 0 (some (.access 0 cap ev none e)) v d cell x rd)], Lang.M0a.CEv.Asked o := fun o ho => by
  rcases List.mem_append.mp ho with ho | ho
  · exact h o ho
  · rw [List.mem_singleton.mp ho]
    exact .inl ⟨_, _, _, _, _, _, _, rfl⟩

/-- After its store the text runs ahead with the word that was there before. -/
theorem stale_seen {h : Hw} (hr : stage.rowsHold Prog.storer.text (wildHw h)) (H : CalmHw (wildHw h)) :
    ChoiceSeen (.stale 0) := by
  obtain ⟨pl, r, k, off, o, ty, wd, hl⟩ := storer_load
  obtain ⟨es, w, v, d, cell, x, rd, u, cap, ev, e, h1, h2, h3, -, h4, -⟩ := storer_comes ⟨hr.1, hr.2.1, hr.2.2.2.2.2.2⟩
      H
  obtain ⟨h6, h7, l, y, h8⟩ := stored_past h2 h3
  obtain ⟨w', ds, T⟩ := run_past_store (hw := wildHw h)
    (s := u.ref.withRegs (Decl.ofText Prog.storer.text) u.ctl) (c := 0)
    (tl := u.ref.clockTicks (wildHw h).isolated 0) (ct := u.ctl 0)
    (w := u.uarch ((wildHw h).timingCell (u.ref.dom 0))) rfl rfl hl
    (by rw [bypass_withRegs]; exact h8)
  exact choice_seen hr H (reachesBy_append h1 (.cons _ h2 (.refl _))) (storer_asked h4) h6 h7 (Nat.le_succ 1) T
    (.tail _ (.head _)) ⟨rfl, Nat.one_pos, rfl⟩

/-- Every choice of a transient run is one a run of the text takes. -/
theorem choice_runs : ∀ ch : TChoice, ChoiceSeen ch := by
  obtain ⟨h, hr, H⟩ := accepted_wild Prog.storer_ok.accepts
  have own : ∀ {ch ch' : TChoice}, ChoiceSeen ch' → ch'.ctorIdx = ch.ctorIdx → ChoiceSeen ch := fun h he => by
    unfold ChoiceSeen
    rw [← he]
    exact h
  have away : ∀ {P : Prop} {b c : Bool}, (false = true ∧ b = true ∧ c = true → P) := fun h => by cases h.1
  have start := fun {n w ds ch sc} hn T => choice_seen (n := n) (w := w) (ds := ds) (ch := ch) (sc := sc) hr H (.refl _)
    (fun _ h => absurd h List.not_mem_nil) rfl rfl hn T
  obtain ⟨pl, r, k, off, o, ty, wd, hl⟩ := storer_load
  obtain ⟨ps, ks, qs, vs, os, ts, ws, as, hs⟩ := storer_store
  obtain ⟨pa, ka, sa, za, la, da, ua, ya, xa, ha⟩ := storer_room
  obtain ⟨pe, he⟩ := storer_stop
  obtain ⟨pd, rd, ad, bd, hd⟩ := storer_div
  intro ch
  cases ch with
  | step => exact own (start (ch := .step) (by omega) (.redirect pd away (.step hd rfl rfl nofun rfl (.arith ..) .stop))
      (.tail _ (.head _)) ⟨rfl, Nat.one_pos, rfl⟩) rfl
  | redirect => exact own (start (ch := .redirect pd) (by omega) (.redirect pd away
      (.step hd rfl rfl nofun rfl (.arith ..) .stop)) (.head _) ⟨rfl, Nat.one_pos, rfl⟩) rfl
  | pass => exact own (start (ch := .pass) (by omega) (.redirect pe away (.pass he (.inl rfl) .stop))
      (.tail _ (.head _)) ⟨rfl, Nat.one_pos, rfl⟩) rfl
  | alloc => exact own (start (ch := .alloc 0) (by omega) (.redirect pa away (.allocS 0 ha .stop)) (.tail _ (.head _))
      ⟨rfl, Nat.one_pos, rfl⟩) rfl
  | current => exact own (start (ch := .current 0) (by omega) (.redirect pl away
      (.current (lb := 0) 0 hl (.inl rfl) .stop)) (.tail _ (.head _)) ⟨rfl, Nat.one_pos, rfl⟩) rfl
  | regSample => exact own (start (ch := .regSample 0 r) (by omega) (.redirect pl away
      (.regSample 0 r hl (.inl rfl) rfl rfl .stop)) (.tail _ (.head _)) ⟨rfl, Nat.one_pos, rfl⟩) rfl
  | divStale => exact own (start (ch := .divStale none r) (by omega) (.redirect pd away
      (.divStale none r hd (.inl rfl) (.inl rfl) rfl rfl .stop)) (.tail _ (.head _)) ⟨rfl, Nat.one_pos, rfl⟩) rfl
  | forward => exact own (start (ch := .forward 0) (by omega) (.redirect ps away (.step hs rfl rfl nofun rfl (.store ..)
      (.redirect pl away (.forward (lb := 0) 0 hl rfl (.inr rfl) .stop)))) (.tail _ (.tail _ (.tail _ (.head _))))
      ⟨rfl, Nat.two_pos, rfl⟩) rfl
  | stale => exact own (stale_seen hr H) rfl

/-- **Every choice of a transient run on A is one an accepted text sees.** -/
theorem open_choices : ∀ ch : TChoice, ∃ p h, stage.accepts p ∧ stage.rowsHold p h ∧ ∃ s t c pc n cell w ch' sc ds,
    Reaches (stage.step p h) (stage.init p) s ∧ stage.step p h s (some (.spec c pc n cell w sc ds)) t ∧ ch' ∈ sc ∧
      ch'.ctorIdx = ch.ctorIdx ∧ TakenWhole n sc := by
  intro ch
  obtain ⟨h, es, u, c, pc, n, cell, w, ch', sc, ds, hr, -, h1, -, h2, h3, h4⟩ := choice_runs ch
  obtain ⟨p, -, -, -, hc, -⟩ := starts_init stage (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) Prog.storer_ok.accepts hr
  have hd : durableOfText Prog.storer.text = none := Prog.storer_ok.headed.durable
  obtain ⟨v, h5, h6⟩ := OnS.reaches_snoc h1
  refine ⟨_, h, Prog.storer_ok.accepts, hr, ?_⟩
  unfold CodeModel.init CodeModel.step
  rw [hc, hd]
  exact ⟨v, u, c, pc, n, cell, w, ch', sc, ds, reaches_of_by h5, h6, h2, h3, h4⟩

end Gabbro.Core.Lang.M0a
