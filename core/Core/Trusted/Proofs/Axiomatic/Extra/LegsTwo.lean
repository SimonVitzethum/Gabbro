module

public import Core.Trusted.Axiomatic.Sites
public import Core.Trusted.Axiomatic.ProbB
public import Core.Trusted.Axiomatic.ComposeB
public import Core.Trusted.Axiomatic.IdealB
public import Core.Trusted.Axiomatic.OfEvents
public import Core.Trusted.Proofs.Code.ProbRefutable
public import Core.Trusted.Proofs.Ideal.IdealSound

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- A private check of a clause by context `0`. -/
def privA : Ev := .clause 0 true

/-- A second private check of a clause by context `0`. -/
def privB : Ev := .clause 0 false

/-- A send of context `1`, which the outside sees. -/
def sendV : Ev := .send 1 ⟨0, 0, 0⟩ 0 false none

/-- Two executions: context `0` checks a clause, then context `1` sends, or context `0` checks another. -/
def twoExecs (x : Execution) : Prop :=
  x = Execution.ofList [privA, sendV] (fun _ => 0) ∨ x = Execution.ofList [privA, privB] (fun _ => 0)

/-- The machine of the two executions. -/
noncomputable def twoImpl : IdealRun.Impl := implB (⟨fun _ => none, fun _ => 0⟩ : Code) twoExecs (fun _ => false) none

/-- The label of the event `e` after the events `evs`. -/
def twoLabel (evs : List Ev) (e : Ev) : Option (Ev × Bool) :=
  some (e.untimed, e.ofEnv (fun _ => false) || visibleAfter none evs e)

theorem two_step0 {l : Option twoImpl.Label} {u : twoImpl.State} (h : twoImpl.step [] l u) :
    u = [privA] ∧ l = twoLabel [] privA := by
  obtain ⟨e, x, hx, hs, rfl, rfl⟩ := h
  have h0 := hs 0 Nat.zero_lt_one
  rcases hx with rfl | rfl <;>
    (have he : privA.untimed = e.untimed := Option.some.inj h0
     cases e <;> simp only [privA, Ev.untimed, ↓reduceCtorEq] at he ⊢ <;> obtain ⟨rfl, rfl⟩ := he <;>
       exact ⟨rfl, rfl⟩)

theorem two_step1 {l : Option twoImpl.Label} {u : twoImpl.State} (h : twoImpl.step [privA] l u) :
    (u.map Ev.untimed = [privA.untimed, sendV.untimed] ∧ l = twoLabel [privA] sendV) ∨
      (u = [privA, privB] ∧ l = twoLabel [privA] privB) := by
  obtain ⟨e, x, hx, hs, rfl, rfl⟩ := h
  have h1 := hs 1 (by simp only [List.length_append, List.length_singleton, List.length_cons, List.length_nil]; omega)
  rcases hx with rfl | rfl
  · have he : sendV.untimed = e.untimed := Option.some.inj h1
    cases e <;> simp only [sendV, Ev.untimed, ↓reduceCtorEq] at he ⊢ <;>
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he <;> exact Or.inl ⟨rfl, rfl⟩
  · have he : privB.untimed = e.untimed := Option.some.inj h1
    cases e <;> simp only [privB, Ev.untimed, ↓reduceCtorEq] at he ⊢ <;>
      obtain ⟨rfl, rfl⟩ := he <;> exact Or.inr ⟨rfl, rfl⟩

theorem two_step2 {evs : List Ev} {l : Option twoImpl.Label} {u : twoImpl.State} (hl : evs.length = 2)
    (h : twoImpl.step evs l u) : False := by
  obtain ⟨e, x, hx, hs, _, _⟩ := h
  have h2 := hs 2 (by rw [List.length_append, List.length_singleton, hl]; omega)
  have hget : (evs ++ [e])[2]? = some e := by
    rw [List.getElem?_append_right (l₁ := evs) (i := 2) (by omega), hl]
    simp only [Nat.sub_self, List.getElem?_cons_zero]
  rw [hget] at h2
  rcases hx with rfl | rfl <;> dsimp only [Execution.ofList] at h2 <;>
    simp only [Option.map_none, Option.map_some] at h2 <;> cases h2

/-- No step of the two executions forces a context out or ends every context. -/
theorem two_forces {evs : List Ev} {l : Option twoImpl.Label} {u : twoImpl.State} (h : twoImpl.step evs l u) :
    twoImpl.forces l = none ∧ twoImpl.endsAll l = false := by
  obtain ⟨e, x, hx, hs, _, rfl⟩ := h
  have hi := hs evs.length (by rw [List.length_append, List.length_singleton]; omega)
  rw [List.getElem?_concat_length] at hi
  have hcases : x.event evs.length = none ∨ ∃ w, x.event evs.length = some w := by
    cases h : x.event evs.length with
    | none => exact Or.inl rfl
    | some w => exact Or.inr ⟨w, rfl⟩
  rcases hcases with hxv | ⟨w, hxv⟩
  · rw [hxv] at hi
    simp only [Option.map_none, Option.map_some] at hi
    cases hi
  ·
      have hwu : w.untimed = e.untimed := by
        rw [hxv] at hi
        exact Option.some.inj hi
      rcases hx with rfl | rfl
      · have hmem : w ∈ [privA, sendV] := List.mem_of_getElem? hxv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;> rw [← hwu] <;> exact ⟨rfl, rfl⟩
      · have hmem : w ∈ [privA, privB] := List.mem_of_getElem? hxv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;> rw [← hwu] <;> exact ⟨rfl, rfl⟩

/-- No ideal run starts from `[privA, privB]`'s end with a visible label. -/
theorem two_irun2 {E : Nat → Prop} (hE : ∀ c, ¬ E c) {susp : List Nat} {evs : List Ev}
    {os : List (Option twoImpl.Label)} {t : twoImpl.State}
    (hl : evs.length = 2) (h : IdealRun.IRun twoImpl E susp evs os t) : os = [] := by
  rcases IdealRun.IRun.inv h with ⟨_, rfl, _⟩ | ⟨k, u, o, os', _, hs, _, _⟩ |
    ⟨c, ls, u, os', _, _, rest⟩ |
    ⟨c, ls, ls2, u, u', v, om, os', n1, n2, _, _, hup1, hne1, _, _, _, _, _, _, _, _⟩
  · rfl
  · exfalso
    rcases IdealRun.IStep.inv hs with ⟨c, ls, _, _, hne, ⟨n, hp0, _⟩, _⟩ | ⟨l, _, _, hst, _⟩
    · rcases IdealRun.Path.inv hp0.path with ⟨rfl, _⟩ | ⟨l, u', ms, _, hst, _, _⟩
      · exact hne rfl
      · exact two_step2 hl hst
    · exact two_step2 hl hst
  · exact absurd (IdealRun.IRun.susp_nil hE (fun _ _ _ hst => two_forces hst) rest) (List.cons_ne_nil _ _)
  · exfalso
    rcases IdealRun.Path.inv hup1.path with ⟨rfl, _⟩ | ⟨l, u1, ms, _, hst, _, _⟩
    · exact hne1 rfl
    · exact two_step2 hl hst

/-- The ideal run of B is not degenerate: context `0` takes a private step after which it may step
    privately again, so its unit cannot stop for the visible step of context `1` that the run takes there. -/
theorem implB_refutable : ¬ IdealRun.RefinesIdeal twoImpl [] := by
  intro h
  have hp : IdealRun.Path twoImpl (fun _ _ => True) [] [twoLabel [] privA, twoLabel [privA] sendV]
      [privA, sendV] :=
    .cons ⟨privA, _, Or.inl rfl, fun i hi => by
        cases i with
        | zero => rfl
        | succ i =>
          change i + 1 < 1 at hi
          omega, rfl, rfl⟩ trivial
      (.cons ⟨sendV, _, Or.inl rfl, fun i _ => rfl, rfl, rfl⟩ trivial (.nil _))
  obtain ⟨t', obs, hr, heq, hh⟩ := h.2 _ _ hp
  have hlen : t'.length = 2 := by
    have h2 := List.Perm.length_eq heq.1
    rw [List.length_map] at h2
    have hmap : (t'.map Ev.untimed).length = t'.length := List.length_map Ev.untimed
    rw [← hmap, h2]; rfl
  have hE : ∀ c, ¬ (fun c => ¬ IdealRun.Done twoImpl c t') c := fun c hc =>
    hc fun l u hs _ => (two_step2 hlen hs).elim
  have hv := IdealRun.Hoist.visible hh
  have hfilt : List.filter twoImpl.visible
      (List.filter twoImpl.shown [twoLabel [] privA, twoLabel [privA] sendV]) = [twoLabel [privA] sendV] := rfl
  rw [hfilt] at hv
  rcases IdealRun.IRun.inv hr with ⟨_, rfl, _⟩ | ⟨k, u, o, os, rfl, hs, _, hr'⟩ |
    ⟨c, ls, u, os, _, _, rest⟩ |
    ⟨c, ls1, ls2, u, u', v, om, os, n1, n2, hobs, _, hup1, hne1, _, hmid, _, _, hup2, hne2, _, htail⟩
  · cases hv
  · rcases IdealRun.IStep.inv hs with ⟨c, ls, _, rfl, hne, ⟨n, hp0, _⟩, hdone⟩ | ⟨l, _, rfl, hst, hact⟩
    · rcases IdealRun.Path.inv hp0.path with ⟨rfl, _⟩ | ⟨l, u1, ms, rfl, hst, hP, hp'⟩
      · exact hne rfl
      · obtain ⟨rfl, rfl⟩ := two_step0 hst
        have hc : c = 0 := by
          have := hP.elim (·.1) (fun h => h.2.elim (fun e => absurd e (by decide))
            (fun e => e.elim (fun e => by cases e) (fun e => e.elim (fun e => by cases e) (fun e => absurd e (by intro h; simp only [twoImpl, implB, twoLabel, privA, Ev.untimed, reduceCtorEq] at h)))))
          change some 0 = some c at this
          exact (Option.some.inj this).symm
        subst hc
        rcases IdealRun.Path.inv hp' with ⟨rfl, rfl⟩ | ⟨l2, u2, ms2, rfl, hst', hP', hp''⟩
        · have := hdone _ _ (⟨privB, _, Or.inr rfl, fun i _ => rfl, rfl, rfl⟩ :
            twoImpl.step [privA] (twoLabel [privA] privB) [privA, privB]) rfl
          change false = true at this
          cases this
        · rcases two_step1 hst' with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
          · have h1 := hP'.elim (·.1) (fun h => h.2.elim (fun e => absurd e (by decide))
              (fun e => e.elim (fun e => by cases e) (fun e => e.elim (fun e => by cases e) (fun e => absurd e (by intro h; simp only [twoImpl, implB, twoLabel, sendV, Ev.untimed, reduceCtorEq] at h)))))
            change some 1 = some 0 at h1
            cases h1
          · rcases IdealRun.Path.inv hp'' with ⟨rfl, rfl⟩ | ⟨l3, u3, ms3, rfl, hst'', _, _⟩
            · have hos := two_irun2 hE rfl hr'
              subst hos
              have hf : List.filter twoImpl.visible
                  (List.filter twoImpl.shown [twoLabel [] privA, twoLabel [privA] privB] ++ []) = [] := rfl
              rw [hf] at hv
              cases hv
            · exact two_step2 rfl hst''
    · obtain ⟨rfl, rfl⟩ := two_step0 hst
      change some 0 = none at hact
      cases hact
  · exact absurd (IdealRun.IRun.susp_nil hE (fun _ _ _ hst => two_forces hst) rest) (List.cons_ne_nil _ _)
  · obtain ⟨ms, hq, hom⟩ := IdealRun.IRun.sound hmid
    obtain ⟨ts, ht, hos⟩ := IdealRun.IRun.sound htail
    have hstep_len : ∀ {evs : List Ev} {l : Option twoImpl.Label} {u : twoImpl.State},
        twoImpl.step evs l u → u.length = evs.length + 1 := by
      intro evs l u h
      obtain ⟨e, x, hx, hs, rfl, rfl⟩ := h
      simp only [List.length_append, List.length_singleton]
    have hpath_len : ∀ {s ls t}, IdealRun.Path twoImpl (fun _ _ => True) s ls t →
        t.length = s.length + ls.length := by
      intro s ls t hp
      induction hp with
      | nil => rfl
      | cons hs _ rest ih => rw [ih, hstep_len hs]; simp only [List.length_cons]; omega
    rcases IdealRun.Path.inv hup1.path with ⟨rfl, _⟩ | ⟨l1, u1, ms1, rfl, hst1, hP1, hp1⟩
    · exact hne1 rfl
    rcases IdealRun.Path.inv hup2.path with ⟨rfl, _⟩ | ⟨l2, u2, ms2, rfl, hst2, hP2, hp2⟩
    · exact hne2 rfl
    have e1 := hpath_len (IdealRun.Path.mono (fun _ _ _ => True.intro) hup1.path)
    have e2 := hpath_len hq
    have e3 := hpath_len (IdealRun.Path.mono (fun _ _ _ => True.intro) hup2.path)
    have e4 := hpath_len ht
    simp only [List.length_nil, List.length_cons, Nat.zero_add] at e1 e2 e3 e4
    have hms1 : ms1.length = 0 := by omega
    have hms : ms.length = 0 := by omega
    have hms2 : ms2.length = 0 := by omega
    have hts : ts.length = 0 := by omega
    obtain ⟨rfl, rfl⟩ := two_step0 hst1
    have hc : c = 0 := by
      have htmp := hP1.elim (·.1) (fun h => h.2.elim (fun e => absurd e (by decide))
        (fun e => e.elim (fun e => by cases e) (fun e => e.elim (fun e => by cases e)
          (fun e => absurd e (by intro h; simp only [twoImpl, implB, twoLabel, privA, Ev.untimed,
            reduceCtorEq] at h)))))
      change some 0 = some c at htmp
      exact (Option.some.inj htmp).symm
    subst hc
    have hms1' : ms1 = [] := List.eq_nil_of_length_eq_zero hms1
    rw [hms1'] at hp1
    rcases IdealRun.Path.inv hp1 with ⟨_, rfl⟩ | ⟨l', u'', ms', hls, _, _, _⟩
    · have hmseq : ms = [] := List.eq_nil_of_length_eq_zero hms
      rw [hmseq] at hq
      rcases IdealRun.Path.inv hq with ⟨_, rfl⟩ | ⟨l', u'', ms', hls, _, _, _⟩
      · rcases two_step1 hst2 with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
        · have htmp := hP2.elim (·.1) (fun h => h.2.elim (fun e => absurd e (by decide))
            (fun e => e.elim (fun e => by cases e) (fun e => e.elim (fun e => by cases e)
              (fun e => absurd e (by intro h; simp only [twoImpl, implB, twoLabel, sendV, Ev.untimed,
                reduceCtorEq] at h)))))
          change some 1 = some 0 at htmp
          cases htmp
        · have hms2' : ms2 = [] := List.eq_nil_of_length_eq_zero hms2
          have htseq : ts = [] := List.eq_nil_of_length_eq_zero hts
          have hom' : om = [] := by rw [← hom, hmseq]; rfl
          have hos' : os = [] := by rw [← hos, htseq]; rfl
          rw [hms1', hms2', hom', hos'] at hobs
          have hf : obs.filter twoImpl.visible = [] := by rw [hobs]; rfl
          rw [hf] at hv
          cases hv
      · cases hls
    · cases hls


end Gabbro.Core.Axiomatic
