module

public import Core.Lang.M0a.Proofs.Crew.Crew

/-
  What an instruction of one of several contexts does to the others: it leaves them alone, starts one that runs not yet,
  or hands one that waits at the gate the place of a lock (`Crew.act`).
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

end Gabbro.Core.Lang.M0a
