module

public import Core.Lang.M0a.Proofs.Crew.Crew

/-
  Every step but a crash keeps what is known of a run of several contexts. An instruction of one context is a step of
  its own run and changes nothing any other one relies on.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {u v w x : CSys}
  {c d : Ctx} {mem : Ctx → Prop} {T : Team} {tr : Ctx → List Exchange} {see : Ctx → List Nat}

theorem Walk.snoc_rest {n : Nat} {t : List Exchange} (h : Walk code decl hw c .many n u t v)
    (hv : Near decl hw (fun _ => False) v x c .many ∧ (x.ctl c).pc = (v.ctl c).pc) :
    ∃ m, Walk code decl hw c .many m u t x := by
  obtain ⟨m, hm⟩ := h.trans (.rest (fun _ => hv) (.refl x))
  exact ⟨m, by rw [List.append_nil] at hm; exact hm⟩

theorem Walk.snoc_act {n : Nat} {i : Instr} {t ev : List Exchange} (h : Walk code decl hw c .many n u t v)
    (h1 : v.ref.ended c = false) (h2 : code.instr (v.ctl c).pc = some i) (h3 : Acts code hw v i ev x c) :
    ∃ m, Walk code decl hw c .many m u (t ++ ev) x := by
  obtain ⟨m, hm⟩ := h.trans (.act h1 h2 h3 (.refl x))
  exact ⟨m, by rw [List.append_nil] at hm; exact hm⟩

/-- A context an exchange of a run started was started. -/
theorem Crew.on (h : Crew T mem code decl hw w v tr see) (hc : c ∈ startsOf (tr d)) : v.ref.started c = true :=
  (h.started c).mpr (.inr ⟨d, hc⟩)

/-- A context at a start line starts one that runs not yet. -/
theorem Crew.unstarted (hT : T.Ok mem code decl ρ t W) (hc : Calm decl hw) (h : Crew T mem code decl hw w v tr see)
    (hm : mem d) (hnew : (foundBy ρ w d).New) {s x n : Nat} {on : (Extra.spawn s x n).on = true} {S : Regs}
    (hp : Spot (foundBy ρ w d) (T.tree d) (tr d) (.more (.spawn s x n) on) S) : v.ref.started (S.num x) = false := by
  refine Bool.eq_false_iff.mpr fun hs => ?_
  have h1 := hT.once d hm hnew (hp.cut (.more .started))
  rw [startsOf_append] at h1
  have h2 := h1.2 (S.num x) (List.mem_append_right _ (.head _))
  rcases (h.started _).mp hs with h0 | ⟨e, he⟩
  · exact h2.2.1 h0
  · have hse : v.ref.started e = true := by
      refine (Bool.eq_false_or_eq_true _).resolve_right fun hv => ?_
      rw [(h.idle e hv).1] at he
      cases he
    obtain ⟨h3, h4, h5⟩ := h.stand hT hc hse
    obtain ⟨_, h6⟩ := h5.lines
    have h7 := (hT.once e h3 h4 h6).2 _ he
    rw [← h7.1, h2.1] at he
    exact (List.nodup_append.mp h1.1).2.2 _ he _ (.head _) rfl

/-- An instruction of a started context: the world stays in order, and the other contexts are left alone. -/
theorem Crew.act (hT : T.Ok mem code decl ρ t W) (hc : Calm decl hw) (h : Crew T mem code decl hw w v tr see)
    (hs : v.ref.started d = true) (he : v.ref.ended d = false) {i : Instr} {ev : List Exchange}
    (hi : code.instr (v.ctl d).pc = some i) (ha : Acts code hw v i ev x d) :
    World decl hw.pageWords x.ref .many ∧ (∀ c, c ≠ d → Aside v.ref x.ref c) ∧
      ∀ e ∈ startsOf ev, mem e ∧ v.ref.started e = false ∧ ∀ p ∈ T.needs e, p ∈ see d := by
  obtain ⟨hm, hnew, hst⟩ := h.stand hT hc hs
  have hme := hT.inside d hm
  rcases hst with ⟨h1, _⟩ | ⟨S, hu, ⟨⟨j, h1, h2⟩, _⟩ | ⟨a, h1, h2⟩⟩
  · rw [he] at h1
    cases h1
  · rw [hi] at h1
    cases h1
    have ha' := ha
    obtain ⟨e, tl, r, rd, h3, h4, rfl⟩ := ha'
    generalize x.ctl d = l at h3
    have h0 : r = none ∧ startsOf (shown v.ref (v.ctl d) r i d) = [] := by
      cases h3 <;> first | exact ⟨rfl, rfl⟩ | exact h2.elim
    obtain ⟨rfl, h0⟩ := h0
    refine ⟨?_, fun c _ => silent_aside h2 ha, fun e he => by rw [h0] at he; cases he⟩
    rw [h4]
    exact (tick_world (me := d) h.world).1
  · rw [hi] at h2
    cases h2
    have hl := hT.lawful d hm hnew h1
    have hr : ∀ r ∈ a.writes ++ a.reads, r ∈ W := fun r hr => hT.regs d hm r (h1.regs r hr)
    refine ⟨?_, fun c hcd => line_aside hcd hme hc hr hu.1 hl.1.1 ha, fun e hev => ?_⟩
    · by_cases hstop : a = .stop
      · subst hstop
        exact (stopped hc hu.1.world ha (.refl x) hme).2.2.2.1
      · rcases did hc hT.names hstop hr hu.1 ha hme hl.2 with ⟨S', _, h3, _⟩ | h3
        · exact h3.world
        · exact (hl.1.1 h3).elim
    · obtain ⟨e', tl, r, rd, h3, _, rfl⟩ := ha
      generalize x.ctl d = l at h3
      cases a with
      | more y on =>
        cases y with
        | spawn s z d' =>
          have hz : (v.ctl d).reg (ρ z) = S.num z := hu.1.num z (hr z (.tail _ (.head _)))
          have hm' : mem (S.num z) ∧ v.ref.started (S.num z) = false ∧ ∀ p ∈ T.needs (S.num z), p ∈ see d :=
            ⟨(hT.member d hm hnew h1).1, h.unstarted hT hc hm hnew h1, fun p hp =>
              h.known d hs p (hT.given d hm hnew h1 p hp)⟩
          rw [← hz] at hm'
          cases h3 with
          | spawn => rw [List.mem_singleton.mp hev]; exact hm'
          | spawnFail => cases hev
        | join | mark | require => cases hev
        | _ => exact (hl.1.1 trivial).elim
      | _ => cases hev

/-- Every step but a crash keeps the crew, and adds exchanges to those of one context at most. -/
theorem Crew.step (hT : T.Ok mem code decl ρ t W) (hc : Calm decl hw) (h : Crew T mem code decl hw w v tr see)
    {e : Option CEv} (hs : CStep code decl hw v e x) (hn : ¬ Crash e) :
    ∃ tr', Crew T mem code decl hw w x tr' (knownAfter see (CEv.emit e)) ∧ ∀ c, ∃ ev, tr' c = tr c ++ ev := by
  rcases step_split hc hs hn with ⟨h1, h2, _, h3, hq, hk⟩ |
    ⟨d, i, r, a, e', cell, y, rd, rfl, hme, h3, h4, h5, h6, h7, ⟨g, tl, hx⟩, hr⟩
  · have near : ∀ c, mem c → Near decl hw (fun _ => False) v x c .many ∧ (x.ctl c).pc = (v.ctl c).pc := fun c hm =>
      ⟨h1 c .many (hT.inside c hm) h.world, by rw [h2]⟩
    rw [hk]
    refine ⟨tr, ⟨(near 0 hT.main).1.world, fun c hs' => ?_, fun c hs' => ?_, fun c => by rw [h3]; exact h.started c,
      by rw [hq]; exact h.asked, by rw [h3]; exact h.known⟩,
      fun c => ⟨[], (List.append_nil _).symm⟩⟩
    · rw [h3] at hs'
      obtain ⟨hm, n, u, h4, h5, h6, h7⟩ := h.walk c hs'
      obtain ⟨m, h8⟩ := h7.snoc_rest (near c hm)
      exact ⟨hm, m, u, h4, h5, h6, h8⟩
    · rw [h3] at hs'
      obtain ⟨h4, h5⟩ := h.idle c hs'
      refine ⟨h4, fun hm => ?_⟩
      obtain ⟨h5, h6⟩ := h5 hm
      have hn := (near c hm).1
      exact ⟨h5.aside ⟨hn.ended, hn.kept, hn.firm⟩ (by rw [h2]), by rw [h2]; exact h6⟩
  · obtain ⟨h8, h9, h10⟩ := h.act hT hc h3 h4 h5 h6
    have hka : ∀ c q, (c, q) ∈ x.ref.askedBy → (c, q) ∈ v.ref.askedBy ∨
        c = d ∧ q ∈ asksOf (shown v.ref (v.ctl d) r i d) := fun c q hq => by
      rw [hr] at hq
      exact exec_asked hx (hT.form h5) hq
    have hkn := exec_known hx (hT.form h5) see (n := e') (b := rd) (k := cell) (m := y)
    rw [show shown v.ref ((v.ctl d).atJoin code) r i d = shown v.ref (v.ctl d) r i d from rfl] at hkn
    generalize hev : shown v.ref (v.ctl d) r i d = ev at h6 h10 hka hkn
    have hst : ∀ c, x.ref.started c = true ↔ v.ref.started c = true ∨ c ∈ startsOf ev := fun c => by
      obtain ⟨g, tl, r', rd', g1, g2, g3⟩ := h6
      have := exec_started g1 c
      rw [g3, g2]
      exact this
    have hself : ∀ c, c = d → upd tr d (tr d ++ ev) c = tr c ++ ev := fun c hcd => by rw [upd, if_pos hcd, hcd]
    have hother : ∀ c, c ≠ d → upd tr d (tr d ++ ev) c = tr c := fun c hcd => by rw [upd, if_neg hcd]
    refine ⟨upd tr d (tr d ++ ev), ⟨h8, fun c hs' => ?_, fun c hs' => ?_, fun c => ?_, fun c q hq => ?_,
      fun c hs' p hp => ?_⟩, fun c => ?_⟩
    · by_cases hcd : c = d
      · subst hcd
        obtain ⟨hm, n, u, g1, g2, g3, g4⟩ := h.walk c h3
        obtain ⟨m, g5⟩ := g4.snoc_act h4 h5 h6
        exact ⟨hm, m, u, g1, g2, g3, by rw [hself c rfl]; exact g5⟩
      · rw [hother c hcd]
        by_cases hv : v.ref.started c = true
        · obtain ⟨hm, n, u, g1, g2, g3, g4⟩ := h.walk c hv
          obtain ⟨m, g5⟩ := g4.snoc_rest ((h9 c hcd).near h8 (h7 c hcd))
          exact ⟨hm, m, u, g1, g2, g3, g5⟩
        · obtain ⟨hm, _⟩ := h10 c (((hst c).mp hs').resolve_left hv)
          obtain ⟨g1, g2⟩ := h.idle c (Bool.eq_false_iff.mpr hv)
          obtain ⟨g2, g3⟩ := g2 hm
          rw [g1]
          exact ⟨hm, 0, x, g2.aside (h9 c hcd) (h7 c hcd), h8, (h7 c hcd).trans g3, .refl x⟩
    · have hv : v.ref.started c = false := Bool.eq_false_iff.mpr fun hv => by
        rw [(hst c).mpr (.inl hv)] at hs'
        cases hs'
      have hcd : c ≠ d := fun hcd => by rw [hcd, h3] at hv; cases hv
      obtain ⟨g1, g2⟩ := h.idle c hv
      exact ⟨(hother c hcd).trans g1, fun hm => ⟨(g2 hm).1.aside (h9 c hcd) (h7 c hcd), (h7 c hcd).trans (g2 hm).2⟩⟩
    · rw [hst, h.started]
      constructor
      · rintro ((h0 | ⟨e, he⟩) | he)
        · exact .inl h0
        · refine .inr ⟨e, ?_⟩
          by_cases hed : e = d
          · rw [hself e hed, startsOf_append]
            exact List.mem_append_left _ he
          · rw [hother e hed]
            exact he
        · refine .inr ⟨d, ?_⟩
          rw [hself d rfl, startsOf_append]
          exact List.mem_append_right _ he
      · rintro (h0 | ⟨e, he⟩)
        · exact .inl (.inl h0)
        · by_cases hed : e = d
          · rw [hself e hed, startsOf_append] at he
            exact (List.mem_append.mp he).elim (fun he => .inl (.inr ⟨e, he⟩)) .inr
          · rw [hother e hed] at he
            exact .inl (.inr ⟨e, he⟩)
    · rcases hka c q hq with hq | ⟨rfl, hq⟩
      · by_cases hcd : c = d
        · rw [hself c hcd, asksOf_append]
          exact List.mem_append_left _ (h.asked c q hq)
        · rw [hother c hcd]
          exact h.asked c q hq
      · rw [hself c rfl, asksOf_append]
        exact List.mem_append_right _ hq
    · have old : v.ref.started c = true → c ≠ d ∨ .mark p ∉ ev → p ∈ see c := fun hv hd => by
        refine h.known c hv p (hp.imp_left fun hp => ?_)
        by_cases hcd : c = d
        · rw [hself c hcd] at hp
          exact (List.mem_append.mp hp).resolve_right (hd.resolve_left (· hcd))
        · rw [hother c hcd] at hp
          exact hp
      rcases hkn with ⟨q, rfl, hk⟩ | ⟨z, rfl, hk⟩ | ⟨hno, h0, hk⟩ <;> show p ∈ knownAfter see (r.toList ++ _) c <;>
        rw [hk]
      · have hv : v.ref.started c = true := ((hst c).mp hs').resolve_right nofun
        rw [upd]
        split
        · rename_i hcd
          by_cases hpq : p = q
          · exact List.mem_cons.mpr (.inl hpq)
          · refine List.mem_cons_of_mem _ (hcd ▸ old hv (.inr fun hm => ?_))
            cases List.mem_singleton.mp hm
            exact hpq rfl
        · exact old hv (.inl ‹_›)
      · obtain ⟨_, h11, h12⟩ := h10 z (.head _)
        rw [upd]
        split
        · rename_i hcz
          rw [hcz] at hp
          have hzd : z ≠ d := fun h => by rw [h, h3] at h11; cases h11
          rw [hother z hzd, (h.idle z h11).1] at hp
          exact h12 p (hp.resolve_left nofun)
        · rename_i hcz
          exact old (((hst c).mp hs').resolve_right fun h => hcz (List.mem_singleton.mp h)) (.inr nofun)
      · exact old (((hst c).mp hs').resolve_right fun h => by rw [h0] at h; cases h) (.inr (hno p))
    · by_cases hcd : c = d
      · exact ⟨ev, hself c hcd⟩
      · exact ⟨[], (hother c hcd).trans (List.append_nil _).symm⟩

/-- What a step but a crash is for a started context: it rests, or does the instruction it is at. -/
theorem Crew.hop (hT : T.Ok mem code decl ρ t W) (hc : Calm decl hw) (h : Crew T mem code decl hw w v tr see)
    {e : Option CEv} (hs : CStep code decl hw v e x) (hn : ¬ Crash e) (hsc : v.ref.started c = true) :
    x.ref.started c = true ∧ ∃ n ev, Walk code decl hw c .many n v ev x := by
  have hm := (h.walk c hsc).1
  rcases step_split hc hs hn with ⟨h1, h2, _, h3, _⟩ | ⟨d, i, r, a, e', cell, y, rd, rfl, hme, h3, h4, h5, h6, h7, _⟩
  · exact ⟨by rw [h3]; exact hsc, _, _, .rest (fun hu => ⟨h1 c .many (hT.inside c hm) hu, by rw [h2]⟩) (.refl x)⟩
  · obtain ⟨h8, h9, _⟩ := h.act hT hc h3 h4 h5 h6
    refine ⟨?_, ?_⟩
    · obtain ⟨g, tl, r', rd', g1, g2, _⟩ := h6
      rw [g2]
      exact (exec_started g1 c).mpr (.inl hsc)
    · by_cases hcd : c = d
      · subst hcd
        exact ⟨_, _, .act h4 h5 h6 (.refl x)⟩
      · exact ⟨_, _, .rest (fun _ => (h9 c hcd).near h8 (h7 c hcd)) (.refl x)⟩

/-- Every run without a crash keeps the crew. -/
theorem Crew.run (hT : T.Ok mem code decl ρ t W) (hc : Calm decl hw) {es : List (Option CEv)}
    (hr : ReachesBy (CStep code decl hw) v es x) : ∀ {tr see}, Crew T mem code decl hw w v tr see →
    (∀ e ∈ es, ¬ Crash e) → ∃ tr' see', Crew T mem code decl hw w x tr' see' ∧ ∀ c, ∃ ev, tr' c = tr c ++ ev := by
  induction hr with
  | refl => exact fun h _ => ⟨_, _, h, fun c => ⟨[], (List.append_nil _).symm⟩⟩
  | cons e hs _ ih =>
    intro tr see h hn
    obtain ⟨tr1, h1, h2⟩ := h.step hT hc hs (hn e List.mem_cons_self)
    obtain ⟨tr2, see2, h3, h4⟩ := ih h1 fun e he => hn e (List.mem_cons_of_mem _ he)
    refine ⟨tr2, see2, h3, fun c => ?_⟩
    obtain ⟨e1, h5⟩ := h2 c
    obtain ⟨e2, h6⟩ := h4 c
    exact ⟨e1 ++ e2, by rw [h6, h5, List.append_assoc]⟩

end Gabbro.Core.Lang.M0a
