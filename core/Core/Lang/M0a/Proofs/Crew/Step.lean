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

/-- A context that its starter has not started runs not yet. -/
theorem Crew.waiting (hT : T.Ok mem code decl ρ t W) (hc : Calm decl hw) (h : Crew T mem code decl hw w v tr see)
    {z : Ctx} (h1 : T.owner z = d) (h2 : z ≠ 0) (h3 : z ∉ startsOf (tr d)) : v.ref.started z = false := by
  refine Bool.eq_false_iff.mpr fun hs => ?_
  rcases (h.started _).mp hs with h0 | ⟨e, he⟩
  · exact h2 h0
  · obtain ⟨_, h4, h5, _, h7⟩ := h.lined hT hc (c := e) fun hn => by rw [hn] at he; cases he
    have h8 := (hT.once e h4 h5 h7).2 _ he
    rw [← h8.1, h1] at he
    exact h3 he

/-- A context at a start line starts one that runs not yet. -/
theorem Crew.unstarted (hT : T.Ok mem code decl ρ t W) (hc : Calm decl hw) (h : Crew T mem code decl hw w v tr see)
    (hm : mem d) (hnew : (foundBy ρ w d (T.gifts d)).New (T.gifts d)) {s x n : Nat} {on : (Extra.spawn s x n).on = true}
    {S : Regs} (hp : Spot (foundBy ρ w d (T.gifts d)) (T.tree d) (tr d) (.more (.spawn s x n) on) S) :
    T.owner (S.num x) = d ∧ v.ref.started (S.num x) = false := by
  have h1 := hT.once d hm hnew (hp.cut (.more .started))
  rw [startsOf_append] at h1
  have h2 := h1.2 (S.num x) (List.mem_append_right _ (.head _))
  exact ⟨h2.1, h.waiting hT hc h2.1 h2.2.1 fun he => (List.nodup_append.mp h1.1).2.2 _ he _ (.head _) rfl⟩

/-- Where a place of a lock is given up, no other started context still runs. -/
theorem Crew.closed (hT : T.Ok mem code decl ρ t W) (hc : Calm decl hw) (h : Crew T mem code decl hw w v tr see)
    (hm : mem d) (hnew : (foundBy ρ w d (T.gifts d)).New (T.gifts d)) {a : Nat} {S : Regs}
    (hp : Spot (foundBy ρ w d (T.gifts d)) (T.tree d) (tr d) (.free a) S)
    (hk : S.key a = true) (h0 : d = 0) (hcd : c ≠ d) (hsc : v.ref.started c = true) : v.ref.ended c = true := by
  obtain ⟨h1, h2⟩ := hT.closes d hm hnew hp hk
  rcases (h.started c).mp hsc with h3 | ⟨e, he⟩
  · exact absurd (h3.trans h0.symm) hcd
  · by_cases hed : e = d
    · exact (h.waited d c (h1 c (hed ▸ he))).2
    · obtain ⟨_, h3, h4, _, h6⟩ := h.lined hT hc (c := e) fun hn => by rw [hn] at he; cases he
      rw [h2 e h3 hed h4 h6] at he
      cases he

/-- A context that runs not yet was given nothing. -/
theorem Crew.emptied (h : Crew T mem code decl hw w v tr see) (hsc : v.ref.started c = false) (d : Ctx) :
    handsTo c (tr d) = [] :=
  handsTo_none fun l hl => by
    rw [h.handed d l c hl] at hsc
    cases hsc

theorem gated_ne {t : List Exchange} (h : Gated t) : t ≠ [] := fun hn => by
  obtain ⟨t1, _, t2, h1, _⟩ := h
  rw [hn] at h1
  cases t1 <;> cases h1

/-- An instruction of a started context: the world stays in order, and the other contexts are left alone. -/
theorem Crew.act (hT : T.Ok mem code decl ρ t W) (hc : Calm decl hw) (h : Crew T mem code decl hw w v tr see)
    (hs : v.ref.started d = true) (he : v.ref.ended d = false) {i : Instr} {ev : List Exchange}
    (hi : code.instr (v.ctl d).pc = some i) (ha : Acts code hw v i ev x d) :
    World decl hw.pageWords x.ref .many ∧ (∀ c, c ≠ d → (∀ l, .hand l c ∉ ev) → (v.ref.started c = true →
        Aside v.ref x.ref c) ∧ (v.ref.started c = false → Adrift v.ref x.ref c)) ∧
      (∀ e ∈ startsOf ev, mem e ∧ v.ref.started e = false ∧ ∀ p ∈ T.needs e, p ∈ see d) ∧
      (∀ e, .wait e ∈ ev → v.ref.started e = true ∧ v.ref.ended e = true) ∧
      ∀ l e, .hand l e ∈ ev → ev = [.hand l e] ∧ mem e ∧ T.owner e = d ∧ e ≠ 0 ∧ e ≠ d ∧
        (v.ref.started e = true ∧ T.AtGate tr e) ∧ ∃ cap, Opens v.ref l cap ∧ x.ref.cells = v.ref.cells ∧
          x.ref.creator = v.ref.creator ∧
          x.ref.held e = cap :: v.ref.held e ∧ x.ref.locks = v.ref.locks ∧ x.ref.ended e = v.ref.ended e := by
  obtain ⟨hm, hnew, hst⟩ := h.stand_act hT hc hs hi ha
  have hme := hT.inside d hm
  rcases hst with ⟨h1, _⟩ | ⟨S, hu, ⟨⟨j, h1, h2⟩, _⟩ | ⟨a, h1, h2⟩⟩
  · rw [he] at h1
    cases h1
  · rw [hi] at h1
    cases h1
    have ha' := ha
    obtain ⟨e, tl, r, rd, h3, h4, rfl, _⟩ := ha'
    generalize x.ctl d = l at h3
    have h0 : r = none ∧ shown v.ref (v.ctl d) r i d = [] := by
      cases h3 <;> first | exact ⟨rfl, rfl⟩ | exact h2.elim
    obtain ⟨rfl, h0⟩ := h0
    refine ⟨?_, fun c _ _ => ⟨fun _ => silent_aside h2 ha, fun _ => (silent_aside h2 ha).adrift⟩,
      ?_, ?_, ?_⟩ <;> try (intros; rename_i he; rw [h0] at he; cases he)
    rw [h4]
    exact (tick_world (me := d) h.world).1
  · rw [hi] at h2
    cases h2
    have hl := hT.lawful d hm hnew h1
    have hr : ∀ r ∈ a.writes ++ a.reads, r ∈ W := fun r hr => hT.regs d hm r (h1.regs r hr)
    refine ⟨?_, fun c hcd hto => ⟨fun hsc => line_aside hcd hme hc hr hu.1 hl.1.1 ha hl.2 ?_ hto, fun hsc => ?_⟩,
      fun e hev => ?_, fun e hev => ?_, fun l e hev => ?_⟩
    · by_cases hstop : a = .stop
      · subst hstop
        exact (stopped hc hu.1.world ha (.refl x) hme).2.2.2.1
      · rcases did hc hT.names hstop hr hu.1 ha hme hl.2 (fun _ => hu.2.bare) with ⟨S', _, h3, _⟩ | h3
        · exact h3.world
        · exact (hl.1.1 h3).elim
    · rintro b rfl hk hsc
      exact h.closed hT hc hm hnew h1 hk (hl.2 rfl hk) hcd hsc
    · by_cases hfr : ∃ b, a = .free b ∧ S.key b = true
      · obtain ⟨b, rfl, hk⟩ := hfr
        obtain ⟨ws, hws⟩ := Option.ne_none_iff_exists'.mp hl.1.1
        obtain ⟨y, hy, _⟩ := hu.1.arr b (hr _ (.head _)) ws hws
        obtain ⟨e, tl, r, rd, h3, h4, _, _⟩ := ha
        generalize x.ctl d = l at h3
        cases h3
        have := free_adrift (e := e) (sh := joinLabel (joinLabel (cellLabel v.ref ((v.ctl d).cap (ρ b)))
          ((v.ctl d).capLab (ρ b))) ((v.ctl d).atJoin code).ctlLab) hcd hy
        rw [h4]
        exact ⟨this.ended, this.mine, this.hand, this.none, this.locks⟩
      · have hfr : ∀ b, a = .free b → S.key b = false := fun b hb => Bool.eq_false_iff.mpr fun hk => hfr ⟨b, hb, hk⟩
        exact (line_aside hcd hme hc hr hu.1 hl.1.1 ha hl.2 (fun b hb hk => by rw [hfr b hb] at hk; cases hk)
          hto).adrift
    · obtain ⟨e', tl, r, rd, h3, _, rfl, _⟩ := ha
      generalize x.ctl d = l at h3
      cases a with
      | more y on =>
        cases y with
        | spawn s z d' =>
          have hz : (v.ctl d).reg (ρ z) = S.num z := hu.1.num z (hr z (.tail _ (.head _)))
          have hm' : mem (S.num z) ∧ v.ref.started (S.num z) = false ∧ ∀ p ∈ T.needs (S.num z), p ∈ see d :=
            ⟨(hT.member d hm hnew h1).1, (h.unstarted hT hc hm hnew h1).2, fun p hp =>
              h.known d hs p (hT.given d hm hnew h1 p hp)⟩
          rw [← hz] at hm'
          cases h3 with
          | spawn => rw [List.mem_singleton.mp hev]; exact hm'
          | spawnFail => cases hev
        | join | mark | require => cases hev
        | lock | unlock | allocL | share | pick | grant => cases h3 <;> cases hev
        | _ => exact (hl.1.1 trivial).elim
      | _ => cases hev
    · obtain ⟨e', tl, r, rd, h3, _, rfl, _⟩ := ha
      obtain ⟨g1, z, g2, g3⟩ := exec_waited h3 hev
      refine ⟨?_, g1⟩
      cases a with
      | more y on =>
        cases y with
        | join y =>
          cases g2
          rw [g3]
          have := h.on (hT.waits d hm hnew h1)
          rw [← hu.1.num y (hr y (.head _))] at this
          exact this
        | _ => cases g2
      | _ => cases g2
    · obtain ⟨e', tl, r, rd, h3, h4, rfl, _⟩ := ha
      generalize x.ctl d = m at h3
      cases a with
      | more y on =>
        cases y with
        | share k z =>
          have hz : (v.ctl d).reg (ρ z) = S.num z := hu.1.num z (hr z (.tail _ (.head _)))
          have hk : S.key k = true := Bool.not_eq_false _ ▸ hl.1.1
          have ho := (hu.1.locks rfl).opens hk
          obtain ⟨g1, g2, g5, g4, _⟩ := hT.hands d hm hnew h1
          have g3 : T.gifts (S.num z) ≠ [] := List.ne_nil_of_mem g5
          cases h3
          have hsh : [Exchange.hand (lockAt v.ref ((v.ctl d).cap (ρ k))) ((v.ctl d).reg (ρ z))] =
              [.hand k (S.num z)] := by rw [ho.at_, hz]
          have hev : .hand l e ∈ [Exchange.hand (lockAt v.ref ((v.ctl d).cap (ρ k))) ((v.ctl d).reg (ρ z))] := hev
          rw [hsh] at hev
          cases List.mem_singleton.mp hev
          have hz0 : S.num z ≠ 0 := fun h0 => g3 (h0 ▸ hT.empty)
          have hzd : S.num z ≠ d := fun h0 => by
            have := ((hT.once d hm hnew (h1.cut (.more (.share hk)))).2 (S.num z) (by
              rw [startsOf_append]
              exact List.mem_append_left _ g4.started)).2.2
            rw [h0] at this
            exact Nat.lt_irrefl _ this
          refine ⟨hsh, g1, g2, hz0, hzd, ⟨h.on g4.started, g3, h.behind d _ g4 g3⟩, _, ho, by rw [h4]; rfl,
            by rw [h4]; rfl, ?_,
            by rw [h4]; rfl, by rw [h4]; rfl⟩
          rw [h4]
          show upd v.ref.held ((v.ctl d).reg (ρ z)) (State.given v.ref d ((v.ctl d).reg (ρ z)) _) (S.num z) = _
          rw [hz, upd, if_pos rfl, State.given, if_pos hs]
          rfl
        | lock => cases h3 with
          | lockWait => cases hev
          | lock => exact nomatch List.mem_singleton.mp hev
        | spawn | allocL => cases h3 <;> exact nomatch List.mem_singleton.mp hev
        | join | mark | require | unlock | grant => cases h3; exact nomatch List.mem_singleton.mp hev
        | pick => cases h3; cases hev
        | _ => exact (hl.1.1 trivial).elim
      | send | ask | allocS | take => cases h3 <;> exact nomatch List.mem_singleton.mp hev
      | _ => cases h3 <;> cases hev

/-- Every step but a crash keeps the crew, and adds exchanges to those of one context at most. -/
theorem Crew.step (hT : T.Ok mem code decl ρ t W) (hc : Calm decl hw) (h : Crew T mem code decl hw w v tr see)
    {e : Option CEv} (hs : CStep code decl hw v e x) (hn : ¬ Crash e) :
    ∃ tr', Crew T mem code decl hw w x tr' (knownAfter see (CEv.emit e)) ∧
      ((tr' = tr ∧ (∀ c, decl.outside c = false → Firm v.ref x.ref c) ∧
          (∀ l b y, LockPlace v.ref l b y → LockPlace x.ref l b y ∧ x.ref.word b = v.ref.word b) ∧
            ∀ c, (x.ctl c).pc = (v.ctl c).pc) ∨
        ∃ d i ev, v.ref.started d = true ∧ v.ref.ended d = false ∧ code.instr (v.ctl d).pc = some i ∧
          Acts code hw v i ev x d ∧ tr' = upd tr d (tr d ++ ev) ∧
            ∃ r a e' y z rd, e = some (.act d r a e' y z rd) ∧ ev = shown v.ref (v.ctl d) r i d) := by
  rcases step_split hc hs hn with ⟨h1, h2, _, h3, hq, hk, hpl⟩ |
    ⟨d, i, r, a, e', cell, y, rd, rfl, hme, h3, h4, h5, h6, h7, ⟨g, tl, hx⟩, hr⟩
  · have near : ∀ c, mem c → Near decl hw (fun _ => False) v x c .many ∧ (x.ctl c).pc = (v.ctl c).pc := fun c hm =>
      ⟨h1 c .many (hT.inside c hm) h.world, (h2 c).elim (congrArg Ctl.pc) And.left⟩
    rw [hk]
    have h3' : ∀ c, x.ref.started c = v.ref.started c := congrFun h3
    refine ⟨tr, ⟨(near 0 hT.main).1.world, fun c hs' => h.member c ((h3' c).symm.trans hs'), fun c hs' hg => ?_,
      fun c hs' => ?_, fun d hg => ?_, h.behind, fun d l c hd => (h3' c).trans (h.handed d l c hd),
      fun c => by rw [h3]; exact h.started c, by rw [hq]; exact h.asked, by rw [h3]; exact h.known, fun d c hw => ?_⟩,
      .inl ⟨rfl, fun c hc => (h1 c .many hc h.world).firm, hpl h.world, fun c =>
        (h2 c).elim (congrArg Ctl.pc) And.left⟩⟩
    · rw [h3] at hs'
      obtain ⟨n, u, h4, h5, h6, h7⟩ := h.walk c hs' hg
      obtain ⟨m, h8⟩ := h7.snoc_rest (near c (h.member c hs'))
      exact ⟨m, u, h4, h5, h6, h8⟩
    · rw [h3] at hs'
      obtain ⟨h4, h5⟩ := h.idle c hs'
      refine ⟨h4, fun hm => ?_⟩
      obtain ⟨h5, h6⟩ := h5 hm
      have hn := (near c hm).1
      have hreg : (x.ctl c).reg = (v.ctl c).reg := funext fun q => hn.reg q id
      exact ⟨h5.aside (Aside.adrift ⟨hn.ended, hn.kept, hn.firm⟩) (fun _ l b y hp => (hpl h.world l b y hp).1)
        ⟨(near c hm).2, hreg, hn.msg⟩, hreg.trans h6⟩
    · obtain ⟨r, h4⟩ := h.gated d hg
      exact ⟨r, ((near d (h.lined hT hc (gated_ne hg)).2.1).1.firm.locks 0 r).mpr h4⟩
    · obtain ⟨h4, h5⟩ := h.waited d c hw
      exact ⟨by rw [h3]; exact h4, (near c (h.member c h4)).1.ended.trans h5⟩
  · obtain ⟨h8, h9, h10, h13, h14⟩ := h.act hT hc h3 h4 h5 h6
    have hka : ∀ c q, (c, q) ∈ x.ref.askedBy → (c, q) ∈ v.ref.askedBy ∨
        c = d ∧ q ∈ asksOf (shown v.ref (v.ctl d) r i d) := fun c q hq => by
      rw [hr] at hq
      exact exec_asked hx (hT.form h5) hq
    have hkn := exec_known hx (hT.form h5) see (n := e') (b := rd) (k := cell) (m := y)
    rw [show shown v.ref ((v.ctl d).atJoin code) r i d = shown v.ref (v.ctl d) r i d from rfl] at hkn
    generalize hev : shown v.ref (v.ctl d) r i d = ev at h6 h9 h10 h13 h14 hka hkn
    have hst : ∀ c, x.ref.started c = true ↔ v.ref.started c = true ∨ c ∈ startsOf ev := fun c => by
      obtain ⟨g, tl, r', rd', g1, g2, g3, _⟩ := h6
      have := exec_started g1 c
      rw [g3, g2]
      exact this
    have hself : ∀ c, c = d → upd tr d (tr d ++ ev) c = tr c ++ ev := fun c hcd => by rw [upd, if_pos hcd, hcd]
    have hother : ∀ c, c ≠ d → upd tr d (tr d ++ ev) c = tr c := fun c hcd => by rw [upd, if_neg hcd]
    obtain ⟨n0, u0, k1, k2, k3, k4, k5⟩ := h.ready hT hc h3 h5 h6
    have hatd : ¬ T.AtGate (upd tr d (tr d ++ ev)) d := fun hg => by
      have hg2 : tr d ++ ev = [] := (hself d rfl).symm.trans hg.2
      obtain ⟨g1, g2⟩ := List.append_eq_nil_iff.mp hg2
      exact (k5 ⟨hg.1, g1⟩).2 g2
    have hat : ∀ c, c ≠ d → (T.AtGate (upd tr d (tr d ++ ev)) c ↔ T.AtGate tr c) := fun c hcd => by
      rw [Team.AtGate, Team.AtGate, hother c hcd]
    have hgate := h6
    have hev' := hev.symm
    refine ⟨upd tr d (tr d ++ ev), ⟨h8, fun c hs' => ?_, fun c hs' hg => ?_, fun c hs' => ?_, fun c hg => ?_,
      fun e c hb hgc => ?_, fun e l c hl => ?_, fun c => ?_, fun c q hq => ?_,
      fun c hs' p hp => ?_, fun e c hw => ?_⟩, .inr ⟨d, i, ev, h3, h4, h5, h6, rfl, _, _, _, _, _, _, rfl, hev'⟩⟩
    · exact ((hst c).mp hs').elim (h.member c) fun h => (h10 c h).1
    · by_cases hcd : c = d
      · subst hcd
        obtain ⟨m, g5⟩ := k4.snoc_act h4 h5 h6
        exact ⟨m, u0, k1, k2, k3, by rw [hself c rfl]; exact g5⟩
      · have hg := fun h => hg ((hat c hcd).mpr h)
        rw [hother c hcd]
        by_cases hv : v.ref.started c = true
        · obtain ⟨n, u, g1, g2, g3, g4⟩ := h.walk c hv hg
          obtain ⟨m, g5⟩ := g4.snoc_rest (((h9 c hcd fun l hl =>
            hg (h14 l c hl).2.2.2.2.2.1.2).1 hv).near h8 (h7 c hcd))
          exact ⟨m, u, g1, g2, g3, g5⟩
        · have hv := Bool.eq_false_iff.mpr hv
          have hin := ((hst c).mp hs').resolve_left (by rw [hv]; exact nofun)
          have hm := (h10 c hin).1
          have hto : ∀ l, .hand l c ∉ ev := fun l hl => by
            rw [(h14 l c hl).1] at hin
            cases hin
          obtain ⟨g1, g2⟩ := h.idle c (.inl hv)
          obtain ⟨g2, g3⟩ := g2 hm
          have hgs : T.gifts c = [] := Classical.byContradiction fun h => hg ⟨h, g1⟩
          rw [g1, hgs]
          rw [h.emptied hv] at g2
          have hctl := h7 c hcd
          exact ⟨0, x, g2.aside ((h9 c hcd hto).2 hv) (absurd rfl) (by rw [hctl]; exact ⟨rfl, rfl, rfl⟩), ⟨hs', h8⟩,
            by rw [hctl]; exact g3, .refl x⟩
    · have hcd : c ≠ d := fun hcd => by
        subst hcd
        exact hs'.elim (fun hs' => by rw [(hst c).mpr (.inl h3)] at hs'; cases hs') hatd
      have hv : v.ref.started c = false ∨ T.AtGate tr c := hs'.imp (fun hs' => Bool.eq_false_iff.mpr fun hv => by
        rw [(hst c).mpr (.inl hv)] at hs'
        cases hs') (hat c hcd).mp
      obtain ⟨g1, g2⟩ := h.idle c hv
      have hctl := h7 c hcd
      refine ⟨(hother c hcd).trans g1, fun hm => ⟨?_, by rw [hctl]; exact (g2 hm).2⟩⟩
      have hf := (g2 hm).1
      by_cases hto : ∃ l, .hand l c ∈ ev
      · obtain ⟨l, hl⟩ := hto
        obtain ⟨m1, _, m2, m3, _, _, cap, m4, m5, m6, m7, m8, m9⟩ := h14 l c hl
        rw [m2] at hf ⊢
        rw [hself d rfl, m1, handsTo_append, handsTo_hand]
        exact hf.handed m3 m4 m5 m6 m7 m8 m9 hctl
      · have hto : ∀ l, .hand l c ∉ ev := fun l hl => hto ⟨l, hl⟩
        have hsame : handsTo c (upd tr d (tr d ++ ev) (T.owner c)) = handsTo c (tr (T.owner c)) := by
          by_cases hod : T.owner c = d
          · rw [hself _ hod, handsTo_append, handsTo_none hto, List.nil_append]
          · rw [hother _ hod]
        rw [hsame]
        have hctl' : (x.ctl c).pc = (v.ctl c).pc ∧ (x.ctl c).reg = (v.ctl c).reg ∧ (x.ctl c).msg = (v.ctl c).msg := by
          rw [hctl]
          exact ⟨rfl, rfl, rfl⟩
        cases hsv : v.ref.started c with
        | false =>
          exact hf.aside ((h9 c hcd hto).2 hsv) (fun hne => absurd (h.emptied hsv _) hne) hctl'
        | true =>
          have ha := (h9 c hcd hto).1 hsv
          exact hf.aside ha.adrift (fun _ => ha.firm.stay hsv hf.ended) hctl'
    · obtain ⟨g, tl, r', rd', g1, g2, g3, _⟩ := h6
      obtain ⟨m1, m2⟩ := exec_gate g1 (hT.form h5)
      by_cases hcd : c = d
      · rw [hself c hcd] at hg
        rw [hcd, g2]
        rw [hcd] at hg
        rcases hg.append with ⟨hg, hno⟩ | hin
        · obtain ⟨n, hn⟩ := h.gated d hg
          exact ⟨n, m2 (fun w hw => hno w (by rw [g3]; exact hw)) n hn⟩
        · obtain ⟨n, hn⟩ := m1 (by rw [g3] at hin; exact hin)
          exact ⟨n, hn⟩
      · rw [hother c hcd] at hg
        obtain ⟨n, hn⟩ := h.gated c hg
        have hv := (h.lined hT hc (gated_ne hg)).1
        refine ⟨n, (((h9 c hcd fun l hl => ?_).1 hv).firm.locks 0 n).mpr hn⟩
        exact gated_ne hg (h14 l c hl).2.2.2.2.2.1.2.2
    · by_cases hcd : c = d
      · subst hcd
        have hb' : Enclosed (tr e) c ∨ c ∈ startsOf ev := by
          by_cases hed : e = c
          · rw [hself e hed] at hb
            exact hb.append
          · rw [hother e hed] at hb
            exact .inl hb
        rcases hb' with hb' | hb'
        · obtain ⟨n, hn⟩ := h.gated e hb'.gated
          have hg := (k5 ⟨hgc, h.behind e c hb' hgc⟩).1
          rw [hn] at hg
          cases hg
        · rw [(h10 c hb').2.1] at h3
          cases h3
      · rw [hother c hcd]
        by_cases hed : e = d
        · rw [hself e hed, hed] at hb
          exact hb.append.elim (fun hb => h.behind d c hb hgc) fun hb => (h.idle c (.inl (h10 c hb).2.1)).1
        · rw [hother e hed] at hb
          exact h.behind e c hb hgc
    · have old : .hand l c ∈ tr e → x.ref.started c = true := fun hl => (hst c).mpr (.inl (h.handed e l c hl))
      by_cases hed : e = d
      · rw [hself e hed] at hl
        rcases List.mem_append.mp hl with hl | hl
        · exact old hl
        · exact (hst c).mpr (.inl (h14 l c hl).2.2.2.2.2.1.1)
      · rw [hother e hed] at hl
        exact old hl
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
          rw [hother z hzd, (h.idle z (.inl h11)).1] at hp
          exact h12 p (hp.resolve_left nofun)
        · rename_i hcz
          exact old (((hst c).mp hs').resolve_right fun h => hcz (List.mem_singleton.mp h)) (.inr nofun)
      · exact old (((hst c).mp hs').resolve_right fun h => by rw [h0] at h; cases h) (.inr (hno p))
    · have h11 : v.ref.started c = true ∧ v.ref.ended c = true := by
        by_cases hed : e = d
        · rw [hself e hed] at hw
          exact (List.mem_append.mp hw).elim (h.waited e c) (h13 c)
        · rw [hother e hed] at hw
          exact h.waited e c hw
      have hcd : c ≠ d := fun hcd => by rw [hcd, h4] at h11; cases h11.2
      have hto : ∀ l, .hand l c ∉ ev := fun l hl => by
        have := ((h.idle c (.inr (h14 l c hl).2.2.2.2.2.1.2)).2 (h.member c h11.1)).1.ended
        rw [h11.2] at this
        cases this
      exact ⟨(hst c).mpr (.inl h11.1), ((h9 c hcd hto).1 h11.1).ended.trans h11.2⟩

/-- What a step but a crash is for a started context: it rests, or does the instruction it is at. -/
theorem Crew.hop (hT : T.Ok mem code decl ρ t W) (hc : Calm decl hw) (h : Crew T mem code decl hw w v tr see)
    {e : Option CEv} (hs : CStep code decl hw v e x) (hn : ¬ Crash e) (hsc : v.ref.started c = true)
    (hgc : ¬ T.AtGate tr c) : x.ref.started c = true ∧ ∃ n ev, Walk code decl hw c .many n v ev x := by
  have hm := h.member c hsc
  rcases step_split hc hs hn with ⟨h1, h2, _, h3, _⟩ | ⟨d, i, r, a, e', cell, y, rd, rfl, hme, h3, h4, h5, h6, h7, _⟩
  · exact ⟨by rw [h3]; exact hsc, _, _, .rest (fun hu =>
    ⟨h1 c .many (hT.inside c hm) hu, (h2 c).elim (congrArg Ctl.pc) And.left⟩) (.refl x)⟩
  · obtain ⟨h8, h9, _, _, h14⟩ := h.act hT hc h3 h4 h5 h6
    refine ⟨?_, ?_⟩
    · obtain ⟨g, tl, r', rd', g1, g2, _, _⟩ := h6
      rw [g2]
      exact (exec_started g1 c).mpr (.inl hsc)
    · by_cases hcd : c = d
      · subst hcd
        exact ⟨_, _, .act h4 h5 h6 (.refl x)⟩
      · refine ⟨_, _, .rest (fun _ => ((h9 c hcd fun l hl => ?_).1 hsc).near h8 (h7 c hcd)) (.refl x)⟩
        exact hgc (h14 l c hl).2.2.2.2.2.1.2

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
    obtain ⟨e1, h5⟩ : ∃ ev, tr1 c = tr c ++ ev := by
      rcases h2 with ⟨rfl, _⟩ | ⟨d, _, ev, _, _, _, _, rfl, _⟩
      · exact ⟨[], (List.append_nil _).symm⟩
      · rw [upd]
        split
        · rename_i hcd
          exact ⟨ev, by rw [hcd]⟩
        · exact ⟨[], (List.append_nil _).symm⟩
    obtain ⟨e2, h6⟩ := h4 c
    exact ⟨e1 ++ e2, by rw [h6, h5, List.append_assoc]⟩

end Gabbro.Core.Lang.M0a
