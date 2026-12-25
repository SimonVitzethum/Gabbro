module

public import Core.Trusted.Proofs.AB.Several.Beside.Stand

/-
  A run of A beside an execution of B grows by the step of the next event (`Footing.grow`). An outside party may act
  right
  after any step of the program, so a word the program reads plainly is settled (`Footing.calm`), and a cell the program
  frees is held by no outside party.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.AB

variable {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {x : Execution} {n c : Nat} {u u' : CSys}
  {run rest : Run} {ix : List Nat} {L L' : List Ev} {e : Ev} {s : State} {st : Step} {ps : List Step}

/-- The pace of an instruction leaves the cells and who holds them. -/
theorem paces_keep : ∀ (ps : List Step) (s : State), (∀ st ∈ ps, st.Paces) →
    (ps.foldl Step.apply s).cells = s.cells ∧ (ps.foldl Step.apply s).held = s.held ∧
      (ps.foldl Step.apply s).revoked = s.revoked ∧ (ps.foldl Step.apply s).ended = s.ended
  | [], _, _ => ⟨rfl, rfl, rfl, rfl⟩
  | p :: ps, s, h => by
    obtain ⟨h1, h2, h3, h4⟩ := paces_keep ps (p.apply s) fun st hst => h st (List.mem_cons_of_mem _ hst)
    have h5 := h p List.mem_cons_self
    refine ⟨h1.trans ?_, h2.trans ?_, h3.trans ?_, h4.trans ?_⟩ <;>
      cases p <;> first | exact h5.elim | rfl

/-- The pace of an instruction changes nothing for an access after it. -/
theorem paces_access {c : Ctx} {v : Cap} {ev : Event} {a : Option Msg} {d : Nat} : ∀ (ps : List Step) (s : State),
    (∀ st ∈ ps, st.Paces) →
    (OutsideStep decl hw hw.confined hw.faults hw.crashes (ps.foldl Step.apply s) (.access c v ev a d) ↔
      OutsideStep decl hw hw.confined hw.faults hw.crashes s (.access c v ev a d)) ∧
    (memorySafeAt (ps.foldl Step.apply s) (.access c v ev a d) ↔ memorySafeAt s (.access c v ev a d))
  | [], _, _ => ⟨Iff.rfl, Iff.rfl⟩
  | p :: ps, s, h => by
    obtain ⟨h1, h2⟩ := paces_access ps (p.apply s) fun st hst => h st (List.mem_cons_of_mem _ hst)
    have h3 := h p List.mem_cons_self
    refine ⟨h1.trans ?_, h2.trans ?_⟩ <;> cases p <;> first | exact h3.elim | exact Iff.rfl

/-- What an outside party may write is read off the cells and who holds them. -/
theorem Open.of {l : Nat} {s' : State} (h : Open decl hw s l) (h1 : s'.cells = s.cells) (h2 : s'.held = s.held)
    (h3 : s'.revoked = s.revoked) : Open decl hw s' l := by
  unfold Open
  rw [h1, h2, h3]
  exact h

/-- A step of the run is memory safe and confined where the run stands. -/
theorem Reached.safeAt (S : Several code decl hw dom x) (h : Reached code decl hw dom u' (run ++ st :: rest) L')
    (hs : s = run.foldl Step.apply (State.empty dom none)) : memorySafeAt s st ∧ confinementAt s st := by
  obtain ⟨es, h1, h2, h3⟩ := h.by_
  have hS := S.safe es u' h1 h2
  rw [← h3] at hS
  have h4 : (run ++ st :: rest)[run.length]? = some st := by
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have h5 := hS.1 _ _ h4
  have h6 := hS.2 _ _ h4
  rw [List.take_left] at h5 h6
  rw [hs]
  exact ⟨h5, h6⟩

/-- The program frees no cell an outside party holds: the party could still read it. -/
theorem Footing.kept (S : Several code decl hw dom x) (H : Footing code decl hw dom x n u run ix L) (hps : ∀ st ∈ ps,
    st.Paces)
    {c : Ctx} {v : Cap} {d shp : Nat} (hR : Reached code decl hw dom u' (run ++ .free c v d shp :: ps) L')
    (href : u'.ref = ps.foldl Step.apply ((Step.free c v d shp).apply u.ref)) (hc : decl.outside c = false)
    (hv : u.ref.revoked = []) : ∀ c' cap, decl.outside c' = true → cap ∈ u.ref.held c' → cap.loc = v.loc →
      cap.gen ≠ v.gen := by
  intro c' cap h1 h2 h3 h4
  have h5 : Usable u.ref c v := by
    rcases (hR.safeAt S H.reached.ref).1 with h5 | ⟨-, h5, -⟩
    · exact h5.1
    · rw [hv] at h5; cases h5
  obtain ⟨ev, h6, h7⟩ := lent_reads (t := d) (shp := shp) (S.pages c' h1).2 (H.reached.word (fun _ _ => H.track.tracked)
      (H.reached.fits S.safe))
    H.beyond.lent hc h1 h2 h3 h4 (by rw [hv]; exact List.not_mem_nil) h5
  obtain ⟨u₂, h8, -, -⟩ := hR.env (st := .access c' cap ev none 0) trivial (by
    rw [href]; exact (paces_access (decl := decl) (hw := hw) ps _ hps).1.mpr h6)
  refine h7 ((paces_access (decl := decl) (hw := hw) ps _ hps).2.mp ?_)
  rw [← href]
  exact (h8.safeAt S hR.ref).1

/-- A word the program reads or writes plainly holds no write of an outside party: the party could write it again right
    after, a race. -/
theorem Footing.calm (S : Several code decl hw dom x) (H : Footing code decl hw dom x n u run ix L)
    (hps : ∀ st ∈ ps, st.Paces ∧ st.ctx = c) {v : Cap} {ev : Event} {a : Option Msg} {d : Nat}
    (hR : Reached code decl hw dom u' (run ++ .access c v ev a d :: ps) L')
    (href : u'.ref = ps.foldl Step.apply ((Step.access c v ev a d).apply u.ref)) (hc : decl.outside c = false)
    (ho : ev.order = .na) (hw' : ev.part = {}) (hec : ev.ctx = c) : x.Settled n ev.loc := by
  refine Classical.byContradiction fun hn => ?_
  -- an outside party wrote the word, so writes of outside parties are coherent
  have hcoh : hw.dmaCoherent = true := by
    refine Classical.byContradiction fun h1 => hn fun w e hw' h2 h3 => ?_
    cases e <;> first | exact h3.elim | skip
    rename_i h ev' a' d'
    cases h4 : decl.outside ev'.ctx with
    | false => exact absurd (S.own _ _ _ _ _ h2 h4) h3.2.2
    | true =>
      rcases S.foreign _ _ h2 rfl h4 rfl with ⟨_, _, h5, h6, -, -, -, h7, -⟩ | ⟨_, _, _, _, _, _, _, _, h5, -⟩ |
        ⟨_, _, _, _, h5 | h5, -⟩ | ⟨_, _, _, h5⟩ <;> cases h5
      rcases h6 with h6 | h6
      · exact absurd (h7 h6) h1
      · have h8 := h3.1
        rw [h6] at h8
        cases h8
  obtain ⟨k1, k2, k3, -⟩ := paces_keep ps ((Step.access c v ev a d).apply u.ref) fun st h => (hps st h).1
  have hO : Open decl hw u'.ref ev.loc :=
    (H.beyond.bare _ hn).of (by rw [href]; exact k1) (by rw [href]; exact k2) (by rw [href]; exact k3)
  obtain ⟨d', hd'⟩ : ∃ d', decl.outside d' = true := by
    obtain ⟨d', _, _, h, -⟩ := hO
    exact ⟨d', h⟩
  obtain ⟨d', cap, ev₂, h1, h2, h3, h4, h5⟩ := open_writes (S.pages d' hd').2 hcoh hO
  obtain ⟨u₂, h6, -, -⟩ := hR.env (st := .access d' cap ev₂ none 0) trivial h5
  obtain ⟨es, h7, h8, h9⟩ := h6.by_
  have hcd : c ≠ d' := fun h => by rw [h, h1] at hc; cases hc
  have g1 : ((run ++ .access c v ev a d :: ps) ++ [Step.access d' cap ev₂ none 0])[run.length]? =
      some (.access c v ev a d) := by
    rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have g2 : ((run ++ .access c v ev a d :: ps) ++ [Step.access d' cap ev₂ none 0])[(run ++
      .access c v ev a d :: ps).length]? = some (.access d' cap ev₂ none 0) := by
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  refine S.free es u₂ h7 h8 run.length (run ++ .access c v ev a d :: ps).length ?_
  rw [← h9]
  refine .inl ⟨_, _, _, _, _, _, _, _, _, _, g1, g2, ⟨h3.symm, by rw [hec, h2]; exact hcd, .inr h4, by
    rw [hw', h5.2.2.2.2.2.2.2.2.1]; rfl⟩,
    .inl (by rw [ho]; rfl), unordered hcd g2 fun k h10 h11 => ?_, fun h => ?_⟩
  · rw [List.getElem?_append_left h11, List.getElem?_append_right h10]
    rw [List.length_append] at h11
    cases h12 : k - run.length with
    | zero => exact ⟨_, rfl, ⟨by rw [ho]; rfl, by rw [ho]; exact nofun⟩, rfl⟩
    | succ m =>
      have h13 : m < ps.length := by
        rw [List.length_cons] at h11
        omega
      refine ⟨ps[m], List.getElem?_eq_getElem h13, ?_, (hps _ (List.getElem_mem h13)).2⟩
      have h14 := (hps _ (List.getElem_mem h13)).1
      cases h15 : ps[m] <;> rw [h15] at h14 <;> first | trivial | exact h14.elim
  · have h12 := stepHb_lt h
    rw [List.length_append, List.length_cons] at h12
    omega

/-- The run of A goes on by the step of the next event and its pace. -/
theorem Footing.grow (S : Several code decl hw dom x) (H : Footing code decl hw dom x n u run ix L)
    (he : x.event n = some e) (hh : e.ofHw = false) {r : Option Step}
    (hR : Reached code decl hw dom u' (run ++ (r.toList ++ ps)) L')
    (href : u'.ref = ps.foldl Step.apply (applyOpt u.ref r))
    (hps : ∀ st ∈ ps, st.Paces ∧ st.ctx = e.ctx ∧ st.ofHw = false)
    (hr : (r = none ∧ e.idle = true ∧ ¬ e.isAnswer) ∨ ∃ st, r = some st ∧ Does st e ∧ StepFits u.ref st e)
    (hl : ∀ st, r = some st → Lending st e → decl.outside e.ctx = true)
    (hd : decl.outside e.ctx = false ∨ ∀ st, r = some st → st.Lends ∧
      OutsideStep decl hw hw.confined hw.faults hw.crashes u.ref st) :
    x.Ordered (n + 1) ∧ ∃ ix', Footing code decl hw dom x (n + 1) u' (run ++ (r.toList ++ ps)) ix' L' := by
  have hT := H.track.append he hh (rs := r.toList ++ ps) (by
      intro st hst
      rcases List.mem_append.mp hst with h | h
      · rcases hr with ⟨rfl, -⟩ | ⟨st', rfl, h8, -⟩
        · cases h
        · cases List.mem_singleton.mp h
          exact ⟨h8.ctx.1, h8.ctx.2.1, .inl h8⟩
      · exact ⟨(hps st h).2.1, (hps st h).2.2, .inr (hps st h).1⟩) (by
      intro h
      rcases hr with ⟨-, h8, -⟩ | ⟨st', rfl, h8, -⟩
      · rw [h] at h8; cases h8
      · exact ⟨st', List.mem_append_left _ List.mem_cons_self, h8⟩)
  have hv : u.ref.revoked = [] := by
    have h16 := revoked_none (dom := dom) (fun _ _ => H.track.tracked) run.length (Nat.le_refl _)
    rw [Before, List.take_length] at h16
    rw [H.reached.ref]
    exact h16
  have hP : ∀ {P : State → Prop}, (∀ (s : State) (st : Step), st.Paces → P s → P (st.apply s)) → P (applyOpt u.ref r)
      → P u'.ref := by
    intro P h1 h2
    rw [href]
    have : ∀ (qs : List Step) (s : State), (∀ st ∈ qs, st.Paces) → P s → P (qs.foldl Step.apply s) := by
      intro qs
      induction qs with
      | nil => exact fun _ _ h => h
      | cons q qs ih => exact fun s h3 h4 => ih _ (fun st h => h3 st (List.mem_cons_of_mem _ h)) (h1 s q (h3 q
          List.mem_cons_self) h4)
    exact this ps _ (fun st h => (hps st h).1) h2
  have all : Neat x (n + 1) ∧ Even x (n + 1) (applyOpt u.ref r) ∧ Hands decl.outside x (n + 1) (applyOpt u.ref r) ∧
      Beyond decl hw x (n + 1) (applyOpt u.ref r) ∧
      ∀ c, decl.outside c = false → Answered x c (n + 1) (applyOpt u.ref r) := by
    rcases hr with ⟨rfl, h10, h11⟩ | ⟨st, rfl, h10, h11⟩
    · exact ⟨H.neat.idle he h10, H.even.idle he h10, H.hands.idle he h10, H.beyond.idle he h10, fun c hc =>
        (H.answered c hc).idle he h10 fun m h => h11 ⟨_, _, h⟩⟩
    · -- the step is safe where A stands
      obtain ⟨h14, h15⟩ := hR.safeAt S H.reached.ref
      have hd' : decl.outside st.ctx = false ∨ st.Lends := by
        rw [h10.ctx.1]
        exact hd.imp_right fun h => (h st rfl).1
      refine ⟨H.even.neat S.plain H.neat he h10 h11 hv h14 h15, H.even.does he (S.plain _ _ he) h10 h11,
        H.hands.does he h10 h11 (hl st rfl), H.beyond.does he h10 h11 hd' h14 h15 (fun c v d shp h => ?_) hv
          fun c via ev a d h h1 h2 => ?_, fun c hc => (H.answered c hc).does he h10⟩
      · subst h
        exact H.kept S (fun st h => (hps st h).1) hR href (hd'.resolve_right id) hv
      · subst h
        cases h10 with
        | @access _ _ _ ev' _ _ d' h₁ a' g1 g2 g3 g4 g5 =>
          rcases hd with h3 | h3
          · exact absurd (g5.symm.trans (S.own _ _ _ _ _ he h3)) h2
          · have h4 := (h3 _ rfl).2
            exact open_after (S.pages c h4.1).1 hv h4 h14 h1
  obtain ⟨hN, hE, hH, hB, hA⟩ := all
  obtain ⟨es, h8, h8', h9⟩ := hR.by_
  have hS := S.safe es u' h8 h8'
  rw [← h9] at hS
  exact ⟨hT.orders S.wf S.handoff hN S.plain hS.1 (by rw [h9]; exact S.free es u' h8 h8'), _, hR, hT,
    hP (fun _ _ h h' => h'.pace h) hE, hP (fun _ _ h h' => h'.pace h) hH, hN, hP (fun _ _ h h' => h'.pace h) hB,
    fun c hc => hP (fun _ _ h h' => h'.pace h) (hA c hc)⟩

end Gabbro.Core.Axiomatic
