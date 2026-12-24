module

public import Core.Lang.M0a.Proofs.Sound.Program

/-
  A checked loop never goes wrong: the place at its head describes the values at the start of every pass, whatever
  number of passes came before, and every pass makes its measure smaller.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

variable {num : Numbers} {f g : Facts} {σ τ : Nat → Int} {vars : List Slot} {s t u : Vals} {ms : List Int}
  {p q r w : Place} {d : Decls} {b k : Body} {ps : List Place} {tr : List Exchange} {o : Outcome} {c : Cond}
  {invs : List Cond} {m : Num} {xs : List Name}

theorem measure_named : ∀ {m : Num}, m.Named s → m.measure.1.Named s ∧ ∀ e, m.measure.2 = some e → e.Named s
  | .paren e, h => measure_named (m := e) h
  | .cast e _, h => measure_named (m := e) h
  | .lit _, h | .var _, h | .len _, h => ⟨h, nofun⟩
  | .bin o a b, h => by
    cases o with
    | sub => exact ⟨h.1, fun e he => by cases he; exact h.2⟩
    | _ => exact ⟨h, nofun⟩

/-- What holds of the values `t` at the head of a loop that began with `s`. -/
structure Again (num : Numbers) (xs : List Name) (p : Place) (invs : List Cond) (s t : Vals) : Prop where
  stays : Stays xs s t
  holds : Holds t invs
  shapes : ∃ g τ vars, Vars num g τ vars t ∧ skeleton vars = skeleton p.vars

/-- The head of a loop: its clauses have types there, the invariants hold before the first pass, and the place
    describes the values before every pass. -/
theorem head_sound (hp : p.At d.memory num s ms σ) (h : loopHead d c invs m xs p = .ok q) :
    c.ty d q.vars = .ok () ∧ (∀ i ∈ invs, i.ty d q.vars = .ok ()) ∧ (∃ t, m.ty d q.vars = .ok t) ∧
      skeleton q.vars = skeleton p.vars ∧ Again num xs p invs s s ∧
      ∀ t, Again num xs p invs s t → q.Of d.memory num t ms := by
  obtain ⟨_, h1, h⟩ := bind_ok h
  obtain ⟨_, h2, h⟩ := bind_ok h
  obtain ⟨_, h3, h⟩ := bind_ok h
  obtain ⟨f, h4, h⟩ := bind_ok h
  obtain ⟨g, h5, h⟩ := bind_ok h
  cases h
  have h2 := forM_ok h2
  have hk : skeleton (forget xs p.vars f).1 = skeleton p.vars := forget_skeleton xs f p.vars
  obtain ⟨h6, τ, h7⟩ := clauses_sound (r := some .invariantBroken) hp.sat hp.base hp.vars
    (fun c hc => cond_named hp.vars (h2 c hc)) (.inl nofun) h4
  have hv := hp.vars.grows h7
  refine ⟨(Cond.ty_congr hk c).trans h1, fun i hi => (Cond.ty_congr hk i).trans (h2 i hi),
    ⟨_, (Num.ty_congr hk m).trans h3⟩, hk, ⟨.refl _ _, h6, _, _, _, hv, rfl⟩, fun t ht => ?_⟩
  obtain ⟨g', υ, vars, h8, h9⟩ := ht.shapes
  obtain ⟨φ, h10, h11⟩ := forget_sound h7.sat (Nat.lt_of_lt_of_le hp.base h7.size) (ht.stays.loose hv h8 h9)
  have h12 := h7.trans h10
  obtain ⟨_, ψ, h13⟩ := clauses_sound h10.sat (Nat.lt_of_lt_of_le hp.base h12.size) h11
    (fun c hc => cond_named h11 ((Cond.ty_congr hk c).trans (h2 c hc))) (.inr ht.holds) h5
  have h14 := hp.grows (h12.trans h13)
  exact ⟨ψ, h14.sat, h14.base, h11.grows h13, by rw [skeleton_names hk]; exact hp.names,
    h14.marksIn, h14.marks, Nat.le_trans (Nat.le_of_eq (held_skeleton hk)) hp.room⟩

/-- The start of a pass. -/
theorem body_sound (hq : q.At d.memory num t ms σ) (hc : c.ty d q.vars = .ok ()) (hm : m.Named t)
    (h : loopBody c m q = .ok r) :
    (∃ b, c.run t = some b) ∧ (c.run t = some true → ∃ x y : Nat, m.sides t = some (x, y) ∧
      (m.measure.2 = none → y = 0) ∧ r.Of d.memory num t (x :: y :: ms)) := by
  obtain ⟨f, h1, h⟩ := bind_ok h
  obtain ⟨⟨a, f1⟩, h2, h⟩ := bind_ok h
  obtain ⟨b, h3, _, h4⟩ := assumeAll_sound hq.sat hq.base hq.vars (cond_named hq.vars hc) h1
  refine ⟨⟨b, h3⟩, fun hb => ?_⟩
  obtain ⟨τ, h5⟩ := h4 (Option.some.inj (h3.symm.trans hb))
  obtain ⟨hm1, hm2⟩ := measure_named hm
  have hq1 := hq.grows h5
  obtain ⟨υ, x, h6⟩ := m.measure.1.eval_sound hq1.sat hq1.base hq1.vars hm1 h2
  have hq2 := hq1.grows h6.grows
  dsimp only at h
  cases hn : m.measure.2 with
  | none =>
    rw [hn] at h
    cases h
    refine ⟨x, 0, by rw [Num.sides, h6.runs, hn]; rfl, fun _ => rfl, υ, hq2.sat, hq2.base, hq2.vars, hq2.names, ?_, ?_,
      hq2.room⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨h6.known, by rw [h6.den]; exact word_le h6.word⟩
      · rcases List.mem_cons.mp he with rfl | he
        · exact ⟨hq2.base, (zero_word hq2.sat).2⟩
        · exact hq2.marksIn e he
    · rw [List.map_cons, List.map_cons, h6.den, (zero_word hq2.sat).1]
      exact congrArg (fun l => (x : Int) :: ((0 : Nat) : Int) :: l) hq2.marks
  | some n =>
    rw [hn] at h
    obtain ⟨⟨e, f2⟩, h7, h⟩ := bind_ok h
    cases h
    obtain ⟨φ, y, h8⟩ := n.eval_sound hq2.sat hq2.base hq2.vars (hm2 n hn) h7
    have hq3 := hq2.grows h8.grows
    have hx := (h8.grows.agree.den h6.known).trans h6.den
    refine ⟨x, y, by rw [Num.sides, h6.runs, hn, Option.bind_some]; dsimp only; rw [h8.runs]; rfl, nofun, φ, hq3.sat,
      hq3.base, hq3.vars, hq3.names, ?_, ?_, hq3.room⟩
    · intro z he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨Nat.lt_of_lt_of_le h6.known h8.grows.size, by rw [hx]; exact word_le h6.word⟩
      · rcases List.mem_cons.mp he with rfl | he
        · exact ⟨h8.known, by rw [h8.den]; exact word_le h8.word⟩
        · exact hq3.marksIn z he
    · rw [List.map_cons, List.map_cons, hx, h8.den]
      exact congrArg (fun l => (x : Int) :: (y : Int) :: l) hq3.marks

theorem less_sound {x y : Term} {x' y' : Nat} (hf : f.Sat σ) (h0 : 0 < f.tab.size) (hv : Vars num f σ vars t)
    (hm : m.Named t) (h1 : x.v < f.tab.size) (h2 : y.v < f.tab.size) (hx : x.den σ = x') (hy : y.den σ = y')
    (hz : m.measure.2 = none → y' = 0) (h : measureLess vars m x y f = .ok ()) :
    ∃ z, m.sides t = some z ∧ Smaller z (x', y') := by
  obtain ⟨⟨a, f1⟩, h3, h⟩ := bind_ok h
  obtain ⟨hm1, hm2⟩ := measure_named hm
  obtain ⟨τ, v, h4⟩ := m.measure.1.eval_sound hf h0 hv hm1 h3
  dsimp only at h
  cases hn : m.measure.2 with
  | none =>
    rw [hn] at h
    have h5 := h4.grows.sat.follows (need_ok h)
    rw [h4.den, h4.grows.agree.den h1, hx] at h5
    refine ⟨(v, 0), by rw [Num.sides, h4.runs, hn]; rfl, ?_⟩
    rw [hz hn]
    exact ⟨Nat.zero_le _, Nat.zero_le _, by dsimp only; omega⟩
  | some n =>
    rw [hn] at h
    obtain ⟨⟨e, f2⟩, h5, h⟩ := bind_ok h
    obtain ⟨φ, w, h6⟩ := n.eval_sound h4.grows.sat (Nat.lt_of_lt_of_le h0 h4.grows.size) (hv.grows h4.grows) (hm2 n hn)
      h5
    have h7 := need_ok h
    dsimp only at h7
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true] at h7
    obtain ⟨⟨⟨h8, h9⟩, h10⟩, h11⟩ := h7
    have ha := (h6.grows.agree.den h4.known).trans h4.den
    have hx := ((h4.grows.trans h6.grows).agree.den h1).trans hx
    have hy := ((h4.grows.trans h6.grows).agree.den h2).trans hy
    have h8 := h6.grows.sat.follows h8
    have h9 := h6.grows.sat.follows h9
    have h10 := h6.grows.sat.follows h10
    have h11 := h11.imp h6.grows.sat.follows h6.grows.sat.follows
    rw [ha, h6.den] at h8
    rw [ha, hx] at h9
    rw [hy, h6.den] at h10
    rw [ha, hx, hy, h6.den] at h11
    refine ⟨(v, w), by rw [Num.sides, h4.runs, hn, Option.bind_some]; dsimp only; rw [h6.runs]; rfl, ?_⟩
    refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> omega

/-- The end of a pass. -/
theorem way_sound {x y : Nat} (hw : w.Of d.memory num u (x :: y :: ms)) (hi : ∀ i ∈ invs, i.ty d q.vars = .ok ())
    (hm : ∃ t, m.ty d q.vars = .ok t) (hz : m.measure.2 = none → y = 0) (h : loopWay invs m q w = .ok ()) :
    skeleton w.vars = skeleton q.vars ∧ Holds u invs ∧ ∃ z, m.sides u = some z ∧ Smaller z (x, y) := by
  obtain ⟨σ, hw⟩ := hw
  obtain ⟨_, h1, h⟩ := bind_ok h
  obtain ⟨f, h2, h⟩ := bind_ok h
  have h1 := eq_of_beq (need_ok h1)
  obtain ⟨_, hm⟩ := hm
  obtain ⟨h3, τ, h4⟩ := clauses_sound (r := some .invariantBroken) hw.sat hw.base hw.vars
    (fun c hc => cond_named hw.vars ((Cond.ty_congr h1 c).trans (hi c hc))) (.inl nofun) h2
  refine ⟨h1, h3, ?_⟩
  have hw' := hw.grows h4
  have hn := ty_named hw.vars m ((Num.ty_congr h1 m).trans hm)
  split at h
  · rename_i a b l he
    have h5 := hw'.marks
    dsimp only at h5
    rw [he, List.map_cons, List.map_cons, List.cons.injEq, List.cons.injEq] at h5
    have h6 := hw'.marksIn
    dsimp only at h6
    rw [he] at h6
    exact less_sound (f := f) (vars := w.vars) hw'.sat hw'.base hw'.vars hn (h6 a List.mem_cons_self).1
      (h6 b (List.mem_cons_of_mem _ List.mem_cons_self)).1 h5.1 h5.2.1 hz h
  · cases h

theorem good_loop (ihb : Good d num b) (ih : Good d num k) : Good d num (.loop c invs m b k) := by
  intro p ps s ms tr o hc ⟨σ, hp⟩ hr
  rw [Body.check] at hc
  obtain ⟨q, h1, hc⟩ := bind_ok hc
  obtain ⟨r, h2, hc⟩ := bind_ok hc
  obtain ⟨ws, h3, hc⟩ := bind_ok hc
  obtain ⟨ws', h4, hc⟩ := bind_ok hc
  obtain ⟨_, h5, hc⟩ := bind_ok hc
  obtain ⟨g, h6, hc⟩ := bind_ok hc
  obtain ⟨hcty, hity, hmty, hk, hs, hq⟩ := head_sound hp h1
  have h5 := forM_ok h5
  -- one pass: it ends in the state of the next, with a smaller measure
  have pass : ∀ {t u : Vals} {tr : List Exchange} {x y : Nat}, Again num b.assigned p invs s t →
    (∃ σ, q.At d.memory num t ms σ) →
      (m.measure.2 = none → y = 0) → r.Of d.memory num t (x :: y :: ms) → Run num t b tr (.fin u) →
      Again num b.assigned p invs s (u.leave t.length) ∧
        ∃ z, m.sides (u.leave t.length) = some z ∧ Smaller z (x, y) := by
    intro t u tr x y ha ⟨_, hqt⟩ hz hrt hrun
    rw [hqt.vars.length] at h4
    obtain ⟨w, hw, h7⟩ := good_leave ihb h3 hrt h4 hrun
    obtain ⟨h8, h9, h10⟩ := way_sound h7 hity hmty hz (h5 w hw)
    obtain ⟨υ, h7⟩ := h7
    exact ⟨⟨ha.stays.trans (run_stays hrun u rfl) (List.Subset.refl _) (List.Subset.refl _), h9, _, _, _, h7.vars,
      h8.trans hk⟩, h10⟩
  -- the start of a pass
  have start : ∀ {t}, Again num b.assigned p invs s t → (∃ σ, q.At d.memory num t ms σ) ∧ (∃ b, c.run t = some b) ∧
      (c.run t = some true → ∃ x y : Nat, m.sides t = some (x, y) ∧ (m.measure.2 = none → y = 0) ∧
        r.Of d.memory num t (x :: y :: ms)) := by
    intro t ha
    obtain ⟨σ, hqt⟩ := hq t ha
    obtain ⟨_, hm⟩ := hmty
    exact ⟨⟨σ, hqt⟩, body_sound hqt hcty (ty_named hqt.vars m hm) h2⟩
  generalize hl : Body.loop c invs m b k = l at hr
  have main : ∀ {t : Vals} {l : Body} {tr : List Exchange} {o : Outcome}, Run num t l tr o → .loop c invs m b k = l →
      Again num b.assigned p invs s t → o.Fine d.memory ∧ ∀ s', o = .fin s' → ∃ q ∈ ps, q.Of d.memory num s' ms := by
    intro t l tr o hr
    induction hr with
    | cut =>
      intro _ ha
      obtain ⟨⟨_, hqt⟩, _⟩ := start ha
      exact ⟨hqt.fine, nofun⟩
    | wrong hb =>
      intro hl ha
      cases hl
      obtain ⟨_, ⟨x, h7⟩, h8⟩ := start ha
      rcases hb with hb | hb | ⟨hb, h9⟩
      · exact absurd ha.holds hb
      · rw [h7] at hb; cases hb
      · obtain ⟨_, _, h10, _⟩ := h8 hb
        rw [h9] at h10; cases h10
    | loopEnd _ hb hr =>
      intro hl ha
      cases hl
      obtain ⟨⟨σ, hqt⟩, _⟩ := start ha
      obtain ⟨τ, h7⟩ := unless_sound hqt.sat hqt.base hqt.vars (cond_named hqt.vars hcty) hb h6
      exact ih hc ⟨τ, hqt.grows h7⟩ hr
    | loopPass _ hb hx hr _ _ _ _ _ ih' =>
      intro hl ha
      cases hl
      obtain ⟨hqt, _, h8⟩ := start ha
      obtain ⟨x, y, _, hz, h9⟩ := h8 hb
      exact ih' rfl (pass ha hqt hz h9 hr).1
    | loopStop _ hb _ hr ho =>
      intro hl ha
      cases hl
      obtain ⟨_, _, h8⟩ := start ha
      obtain ⟨x, y, _, hz, h9⟩ := h8 hb
      exact ⟨(ihb h3 h9 hr).1, fun s' he => by rw [he] at ho; exact ho.elim⟩
    | loopWrong _ hb hx hr hn =>
      intro hl ha
      cases hl
      obtain ⟨hqt, _, h8⟩ := start ha
      obtain ⟨x, y, h9, hz, h10⟩ := h8 hb
      obtain ⟨h11, h12⟩ := pass ha hqt hz h10 hr
      cases hx.symm.trans h9
      exact absurd ⟨h11.holds, h12⟩ hn
    | _ => intro hl; cases hl
  exact main hr hl hs

/-- No checked block goes wrong, and where it comes to its end one of the places the checker found describes the
    values. -/
theorem good_all (hd : d.Fits num) : ∀ b, Good d num b
  | .done => good_done
  | .ret => good_ret
  | .letNum _ _ _ _ k => good_letNum (good_all hd k)
  | .setNum _ _ k => good_setNum (good_all hd k)
  | .letLoad _ _ _ _ k => good_letLoad (good_all hd k)
  | .setLoad _ _ _ k => good_setLoad (good_all hd k)
  | .store _ _ _ k => good_store (good_all hd k)
  | .alloc _ _ _ h k => good_alloc (good_all hd h) (good_all hd k)
  | .free _ k => good_free (good_all hd k)
  | .send _ _ k => good_send (good_all hd k)
  | .ask _ _ _ k => good_ask (good_all hd k)
  | .poll _ _ _ _ h k => good_poll (good_all hd h) (good_all hd k)
  | .ite _ t k => good_ite (good_all hd t) (good_all hd k)
  | .alt _ t e k => good_alt (good_all hd t) (good_all hd e) (good_all hd k)
  | .loop _ _ _ b k => good_loop (good_all hd b) (good_all hd k)
  | .more _ _ _ _ b e k => good_more hd (good_all hd b) (good_all hd e) (good_all hd k)
  | .assert _ k => good_assert (good_all hd k)

/-- The checker is sound: no context of an accepted program goes wrong. -/
theorem Prog.Ok.sound {p : Prog} (hp : p.Ok) {c : Ref.Ctx} (hc : c ∈ p.contexts) : p.Sound c := fun _ h => by
  obtain ⟨_, _, h1, _, rfl⟩ := hp.contextChecked hc
  exact (good_all (hp.declsFit hc) _ h1 start_of h).1

/-- How the making of the places of the locks ends. -/
theorem Placing.ends {ls : List (Nat × Nat)} {d : List Nat} {tr : List Exchange} {o : Outcome} (h : Placing ls d tr o) :
    o = .fin [] ∨ o = .ret ∨ o = .cut [] := by
  induction h with
  | over => exact .inl rfl
  | placed _ ih => exact ih
  | refused => exact .inr (.inl rfl)
  | cut => exact .inr (.inr rfl)

/-- No run of an accepted program goes wrong. -/
theorem Prog.Ok.never {p : Prog} (hp : p.Ok) (tr : List Exchange) : ¬ p.Runs p.number tr .wrong := by
  rintro (⟨h, _⟩ | ⟨tr', _, h⟩)
  · cases h
  · rcases h with ⟨_, h⟩ | ⟨_, _, _, _, h⟩
    · rcases h.ends with h | h | h <;> cases h
    · rw [← p.bodyOf_zero, ← p.numberAt_zero] at h
      exact hp.sound p.zero_context _ h

/-- At every moment of a run of a context of an accepted program its living arrays take in whole pages at most the
    words the context may take. -/
theorem Prog.Ok.within {p : Prog} (hp : p.Ok) {c : Ref.Ctx} (hc : c ∈ p.contexts) {tr : List Exchange} {s : Vals}
    (h : Run (p.numberAt c) [] (p.bodyOf c) tr (.cut s)) : s.held ≤ p.roomAt c := by
  obtain ⟨_, _, h1, _, rfl⟩ := hp.contextChecked hc
  exact (good_all (hp.declsFit hc) _ h1 start_of h).1

end Gabbro.Core.Lang.M0a
