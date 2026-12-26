module

public import Core.Lang.M0a.Proofs.Image.Forward.Stage

/-
  Whoever follows the lines follows every run of machine A in which the outside answers only what was asked: it does the
  deeds the run shows, in their order, over every crash (`follows`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Forward

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

variable {l : List (Option Deed)} {r : Ref.Run} {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg}
  {W : List Nat} {u v : CSys} {Q : List (Option Deed) → Mid → Prop} {o : Mid} {c : Bool} {e : Option CEv} {i : Instr}
  {x : Option Step}

theorem Did.same (h : Did code hw u i x e v) (hx : x = none) :
    v.ref.received = u.ref.received ∧ v.ref.askedBy = u.ref.askedBy := by
  obtain ⟨d, tl, rd, _, h1, _⟩ := h.acts
  rw [h1, hx]
  exact ⟨rfl, rfl⟩

theorem Tells.look {q : Nat} (h : Tells decl r []) : Tells decl r [some (.look q none)] := ⟨h.ex, h.marks, h.other⟩

theorem none_asks (h : ∀ c q, Step.ask c q ∉ r) : ∀ c q, Step.ask c q ∈ r → q ≠ 0 := fun c q hm => absurd hm (h c q)

/-- One instruction of a program on the way to a line. -/
theorem did_going (F : Follower c o Q) (hc : Calm decl hw) (hn : Names ρ t W)
    {m : Mid} (hq : Q l m) (hv : m.over = false)
    (hs : Soon code decl hw 0 .alone (Line code decl hw ρ t W m) u)
    (hr : (since l).Of u.ref) (hd : Did code hw u i x e v) :
    Onward code decl hw ρ t W Q l r (CEv.emit e) v := by
  obtain ⟨m, hq, hv, h | ⟨R, B, L, a, k, K, rfl, h⟩⟩ := poised F hn hq hv hs
  · obtain ⟨j, hj, hsil⟩ := h.next
    cases hj.symm.trans hd.instr
    obtain ⟨d, tl, rd, h1, h2, h3⟩ := hd.acts
    have hx := silent_step hsil h1
    refine ⟨[], hd.tells hc.main (by rw [hx]; exact .nil), ?_,
      none_asks (hd.asks fun c q h => by rw [hx] at h; cases h)⟩
    rw [List.append_nil]
    exact .going hq hv (h.leads _ u _ v hd.instr (Near.refl h.world _) rfl (hd.acts' (by rw [hx]; exact id)))
      (hr.same (hd.same hx).1 (hd.same hx).2)
  · have keep : v.ref.received = u.ref.received ∧ v.ref.askedBy = u.ref.askedBy → (since l).Of v.ref :=
      fun h => hr.same h.1 h.2
    have other : a ≠ .stop → (∀ g s w, a ≠ .allocS g s w) → (∀ m p, a ≠ .take m p) →
        Onward code decl hw ρ t W Q l r (CEv.emit e) v := fun h1 h2 h3 => by
      obtain ⟨d, u', hm, h4, h5, h6⟩ := line_did hc hn h hd h1 (F.sound hq).1 h2 h3 (F.sound hq).2
      have h7 : ∀ c q, Step.ask c q ∈ CEv.emit e → q ≠ 0 := by
        rcases h6 with h6 | ⟨z, rfl, h6⟩
        · exact none_asks h6
        · exact fun c q hm => by rw [h6 c q hm]; exact F.asks hq
      cases d with
      | none =>
        refine ⟨[], hm.tells, ?_, h7⟩
        rw [List.append_nil]
        exact .going (F.quiet hq hm.step) hm.over (.here hm.line) (hm.past hr nofun)
      | some d =>
        exact ⟨[some d], hm.tells, .going (F.deed hq hm.step fun b n h => h4 b n (congrArg some h)) hm.over
          (.here hm.line) (since_go (hm.past hr fun q he => since_asked (F.once hq (he ▸ hm.step)))), h7⟩
    cases a with
    | stop =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := stop_did hc h hd
      refine ⟨[], h2, ?_, none_asks h1⟩
      rw [List.append_nil]
      exact .over h3 h4 h5 (F.quiet hq .stop) rfl
    | allocS g s w =>
      have h0 : R.num w ≠ 0 := (F.sound hq).1
      obtain ⟨h1, h2, ⟨u', hm⟩ | h3⟩ := alloc_did hc hn h hd h0
      · exact ⟨_, hm.tells, .going (F.deed hq hm.step nofun) hm.over (.here hm.line) (since_go (keep h1)),
          none_asks h2⟩
      · obtain ⟨b, h4⟩ := F.room hq h0
        exact ⟨_, (h3 b).1, .going h4 rfl (.here (h3 b).2) (since_go (keep h1)), none_asks h2⟩
    | take m p =>
      obtain ⟨h1, h2, h3, h4⟩ := take_did hc hn h hd
      have h5 := F.fresh hq (.take (w := none) nofun)
      rw [hr.none (since_answered h5)] at h4
      exact ⟨_, h3.look, .going (F.deed hq (.take (w := none) nofun) nofun) rfl (.here h4) (since_go (keep h1)),
        none_asks h2⟩
    | _ => exact other nofun nofun nofun

/-- An answer arrives. -/
theorem hears_on (F : Follower c o Q) (hn : Names ρ t W) {m : Msg} (h : Stage code decl hw ρ t W Q l r u)
    (hd : Hears decl hw u m e v) (h1 : Opened 0 m.qid r = true) (h2 : ∀ q, Step.ask 0 q ∈ r → q ≠ 0) {g q : Reg}
    (h3 : code.instr (u.ctl 0).pc = some (.take g q)) (h4 : (u.ctl 0).reg q = m.qid) :
    Onward code decl hw ρ t W Q l r (CEv.emit e) v := by
  obtain ⟨rfl, hnear, hctl, hword, _, href⟩ := hd
  replace href : v.ref = Step.apply u.ref (.recv 0 m) := href
  cases h with
  | over _ _ h5 =>
    refine absurd ?_ (h2 m.qid ((open_ask h1).resolve_left nofun))
    rw [← h4, h5]
  | @ahead R B L m' p w k K _ h6 _ _ h7 =>
    cases h3.symm.trans h6.lies.atom.1
    rw [← line_reads h6 (.head _) (.head _), h4, h1] at h7
    cases h7
  | going h5 h5' h6 h7 =>
    obtain ⟨m', hq, _, h | ⟨R, B, L, a, k, K, rfl, h⟩⟩ := poised F hn h5 h5' h6
    · obtain ⟨j, hj, hsil⟩ := h.next
      cases hj.symm.trans h3
      exact hsil.elim
    · have h8 := h3.symm.trans h.lies.atom.1
      cases a with
      | take m' p =>
        have h9 : R.num p = m.qid := by
          rw [← line_reads h (.head _) (.head _), ← h4]
          injection h8 with h8
          injection h8 with _ h8
          rw [h8]
        have hl : some m.payload = (some m).map Msg.payload := rfl
        have hw' : ∀ x ∈ some m.payload, x < wordBound := fun x hx => by cases hx; exact hword
        have hq' := F.deed hq (.take (m := m') (p := p) hw') nofun
        obtain ⟨h10, h11⟩ := h7.recv m
        refine ⟨_, ?_, .ahead (m := m') hq' (h.near hn hnear (by rw [hctl])) ?_ ?_ ?_, ?_⟩
        · rw [h9]
          exact .of says_heard
        · rw [h9, href, h11]
          rfl
        · rw [h9, href]
          exact since_go h10
        · rw [h9, Opened, List.foldl_append]
          exact if_pos ⟨rfl, rfl⟩
        · intro c q hm
          cases List.mem_singleton.mp hm
      | more x on => rcases Extra.on_cases on with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩
      | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
          cases h8
      | _ => cases h8

/-- An event the program does not notice. -/
theorem unseen_on (hn : Names ρ t W) (h : Stage code decl hw ρ t W Q l r u) (hd : Unseen decl hw u e v) :
    Onward code decl hw ρ t W Q l r (CEv.emit e) v := by
  have hp : (v.ctl 0).pc = (u.ctl 0).pc := by rw [hd.ctl]
  refine ⟨[], hd.tells, ?_, none_asks hd.asks⟩
  rw [List.append_nil]
  cases h with
  | over h1 h2 h3 h4 h5 => exact .over (hd.near.ended.trans h1) hd.near.world (by rw [hd.ctl]; exact h3) h4 h5
  | going h1 h1' h2 h3 =>
    exact .going h1 h1' (h2.near (fun _ _ h => h.near hn) hd.near hp) (h3.same hd.received hd.askedBy)
  | ahead h1 h2 h3 h4 h5 =>
    exact .ahead h1 (h2.near hn hd.near hp) (by rw [shown_congr hd.received hd.askedBy]; exact h3)
      (h4.same hd.received hd.askedBy) (opened_shut h5 hd.asks)

/-- An instruction of the program. -/
theorem did_on (F : Follower c o Q) (hc : Calm decl hw) (hn : Names ρ t W) (h : Stage code decl hw ρ t W Q l r u)
    (hd : Did code hw u i x e v) : Onward code decl hw ρ t W Q l r (CEv.emit e) v := by
  cases h with
  | over h1 => rw [hd.ended] at h1; cases h1
  | going h1 h1' h2 h3 => exact did_going F hc hn h1 h1' h2 h3 hd
  | ahead h1 h2 h3 h4 h5 =>
    obtain ⟨g1, g2, g3, g4⟩ := take_did hc hn h2 hd
    rw [h3] at g4
    refine ⟨[], g3, ?_, none_asks g2⟩
    rw [List.append_nil]
    exact .going h1 rfl (.here g4) (h4.same g1.1 g1.2)

/-- What the run needs of its code. -/
structure Fits (code : Code) (decl : Decl) (hw : Hw) (ρ : Nat → Reg) (t : Reg) (W : List Nat) (o : Mid) : Prop where
  calm : Calm decl hw
  names : Names ρ t W
  form : ∀ pc i, code.instr pc = some i → InstrForm i
  first : code.WritesFirst
  begins : ∀ v, Begins code decl hw v → Line code decl hw ρ t W o v

/-- **A follower follows every run of machine A** whose answers are asked for. -/
theorem follows (H : Fits code decl hw ρ t W o) (F : Follower hw.crashes o Q) {u₀ : CSys}
    (h₀ : Begins code decl hw u₀) (hr₀ : u₀.ref.received = []) (es : List (Option CEv)) :
    Asked code decl hw u₀ es → ∀ u, ReachesBy (CStep code decl hw) u₀ es u →
      (∃ l, Tells decl (emitted CEv.emit es) l ∧ Stage code decl hw ρ t W Q l (emitted CEv.emit es) u) ∧
      (∀ q, Step.ask 0 q ∈ emitted CEv.emit es → q ≠ 0) ∧
      ∀ v, ReachesBy (CStep code decl hw) u₀ es v → Twin code u v := by
  induction es using snoc_ind with
  | nil =>
    intro _ u h
    cases h
    refine ⟨⟨[], .nil, .going F.first (H.begins _ h₀).over (.here (H.begins _ h₀)) 
      ⟨by rw [hr₀]; exact nofun, by rw [h₀.asked]; exact nofun, by rw [h₀.asked]; exact fun _ => Nat.zero_le _⟩⟩,
      nofun, fun v h => ?_⟩
    cases h
    exact twin_start (h₀.ctl 0) (h₀.ctl 0) rfl
  | snoc es e ih =>
    intro ha v hv
    have ha' : Asked code decl hw u₀ es := fun es₁ m es₂ h => ha es₁ m (es₂ ++ [e]) (by rw [h, List.append_assoc]; rfl)
    obtain ⟨u, hu, hs⟩ := reaches_snoc hv
    obtain ⟨⟨l, h1, h2⟩, h3, h4⟩ := ih ha' u hu
    have he : emitted CEv.emit (es ++ [e]) = emitted CEv.emit es ++ CEv.emit e := by
      rw [emitted_append]
      exact congrArg _ (List.append_nil _)
    have done : Onward code decl hw ρ t W Q l (emitted CEv.emit es) (CEv.emit e) v →
        (∃ l, Tells decl (emitted CEv.emit (es ++ [e])) l ∧
          Stage code decl hw ρ t W Q l (emitted CEv.emit (es ++ [e])) v) ∧
        ∀ q, Step.ask 0 q ∈ emitted CEv.emit (es ++ [e]) → q ≠ 0 := by
      rintro ⟨l', g1, g2, g3⟩
      rw [he]
      exact ⟨⟨_, h1.append g1, g2⟩, fun q hq => (List.mem_append.mp hq).elim (h3 q) (g3 0 q)⟩
    refine and_assoc.mp ⟨?_, fun w hw' => ?_⟩
    swap
    · obtain ⟨u', hu', hs'⟩ := reaches_snoc hw'
      exact (h4 u' hu').step H.calm H.form H.first h2.world hs hs'
    refine done ?_
    by_cases hcr : Crash e
    · rcases hcr with rfl | rfl
      · obtain ⟨g1, g2⟩ := crash_step hs
        have hb : Begins code decl hw v := by
          obtain ⟨g3, g4, g5, g6, g7, g8, g9⟩ := Begins.crash (code := code) (ctl := v.ctl) h2.world g2
          exact ⟨by rw [g1]; exact g3, by rw [g1]; exact g4, by rw [g1]; exact g5, by rw [g1]; exact g6, g7,
            by rw [g1]; exact g8, by rw [g1]; exact g9⟩
        have hh : hw.crashes = true := by
          cases hs with
          | env h _ => exact h.resolve_right fun h => by rw [H.calm.stable] at h; cases h
        obtain ⟨m, hq⟩ : ∃ m, Q l m := by cases h2 <;> exact ⟨_, ‹_›⟩
        refine ⟨[none], .of says_crash, .going (F.crash hh hq) (H.begins _ hb).over (.here (H.begins _ hb)) ?_,
          fun c q hm => ?_⟩
        · rw [g1]
          exact ⟨nofun, nofun, fun _ => Nat.zero_le _⟩
        · cases List.mem_singleton.mp hm
      · exact (warm_step H.calm hs).elim
    rcases event_cases H.calm h2.world hs hcr with g | ⟨m, g⟩ | ⟨i, x, g⟩
    · exact unseen_on H.names h2 g
    · obtain ⟨g1, w, i, q, g2, g3, g4, g5⟩ := ha es m [] (by rw [g.event])
      obtain ⟨_, D, K, k1, k2⟩ := h4 w g2
      rw [k2.pc] at g3
      have k3 := H.form _ _ g3
      have k4 := (H.first _ _ _ _ k1 g3).1
      cases i with
      | take a q' =>
        cases g4
        rw [k2.reg q (k4 q (.head _))] at g5
        exact hears_on F H.names h2 g g1 h3 g3 g5
      | store _ _ _ _ _ _ au => rw [Instr.answerRead, k3.2.2.2] at g4; cases g4
      | send _ _ _ _ _ au => rw [Instr.answerRead, k3.2.2] at g4; cases g4
      | grant | crypto => exact k3.elim
      | _ => cases g4
    · exact did_on F H.calm H.names h2 g

end Gabbro.Core.Lang.M0a.OnS.Forward
