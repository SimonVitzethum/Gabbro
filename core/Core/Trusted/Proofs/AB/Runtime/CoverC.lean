module

public import Core.Trusted.Proofs.AB.Inv.VisRun
public import Core.Trusted.Proofs.AB.Inv.LastCreation
public import Core.Trusted.Proofs.AB.Runtime.CoverB

/-
  What the reading says about updates, persists and crashes among the events read so far is what B says about
  them in the whole reading, as long as the earlier events are those of the whole reading: an allocation or
  erasure zeroes a word in both or in neither, and so for persists, since an erasure or persist names a cell
  with one allocation; every event comes before a later crash and after an earlier one.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}
variable {R evs : List Ev} {dom : Ctx → Nat}
/-- An update of B is one the reading counts. -/
theorem updates_to_in (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?) (hfresh : FreshGen (Execution.ofList R dom dR))
    (hcov : CovInv evs) {u : Nat} {l : Loc} (hu : u < evs.length)
    (h : (Execution.ofList R dom dR).Updates u l) : effIn dR evs l u = true :=
  updates_to_upd hpre hfresh hcov hu h
/-- An update the reading counts is one of B. -/
theorem updates_of_in (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?) {u : Nat} {l : Loc} (hu : u < evs.length)
    (h : effIn dR evs l u = true) : (Execution.ofList R dom dR).Updates u l := by
  have hx : (Execution.ofList R dom dR).event u = evs[u]? := hpre u hu
  unfold effIn at h
  rw [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h.1 with hup | hdrain
  · cases he : evs[u]? with
    | none => simp only [updatesIn, he, setsIn, zeroesIn, faultsIn, undWritesIn, Bool.false_or, Bool.false_eq_true] at hup
    | some e =>
      simp only [updatesIn, he] at hup
      rw [he] at hx
      cases e with
      | access hh ev a d =>
        change (ev.kind.writes && decide (ev.loc = l)) = true at hup
        rw [Bool.and_eq_true, decide_eq_true_eq] at hup
        exact Or.inl (Or.inl ⟨hh, ev, a, d, hx, hup.1, hup.2⟩)
      | fault l' v =>
        simp only [updatesIn, he, setsIn, zeroesIn, faultsIn, undWritesIn, Bool.false_or, Bool.or_false, decide_eq_true_eq] at hup
        subst hup
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hx⟩)))
      | allocFresh c base size gen o lb k p du ly shp cv =>
        have hup2 := hup
        simp only [updatesIn, he, setsIn, zeroesIn, faultsIn, undWritesIn, Bool.or_false] at hup2
        rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hup2
        exact Or.inr (Or.inr (Or.inl ⟨c, base, size, gen, o, lb, k, p, du, ly, shp, cv, hx, hup2.1, hup2.2,
          fun hk' => by
            have htrue := (keepsAt_iff hpre hu).mp hk'
            rw [htrue] at h
            cases h.2⟩))
      | resetDev d =>
        have hup2 := hup
        simp only [updatesIn, he, setsIn, zeroesIn, faultsIn, undWritesIn, Bool.or_false] at hup2
        obtain ⟨b, hbmem, hb⟩ := List.any_eq_true.mp hup2
        have hb1 : b ≤ l := by
          have := List.mem_range.mp hbmem
          omega
        cases hlast : lastCreationAt evs b u with
        | none =>
          rw [hlast] at hb
          simp only [Bool.false_eq_true] at hb
        | some p =>
          obtain ⟨c', sz'⟩ := p
          have hb' : decide (c' = d) && decide (l < b + sz') = true := by
            rw [hlast] at hb
            exact hb
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hb'
          obtain ⟨a, hau, hcrea, hcreation, hno⟩ := lastCreationAt_spec hlast
          have hevE : evs[u]? = some (.resetDev d) := he
          rcases hcreation with ⟨g', o', l', k', p', d', y', q', hea⟩ | ⟨g', o', l', k', p', d', y', q', cv', hea⟩
          · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨d, a, c', b, sz', g', o', l', k', p',
              hx, hb'.1, hb1, hb'.2,
              Or.inl ⟨d', y', q', (hpre a (by omega)).trans hea⟩, hau,
              fun a' c'' s'' g'' o'' l'' k'' p'' d'' y'' q'' h1 h2 =>
                ⟨fun hev => (hno a' h1 h2 c'' s'' g'' o'' l'' k'' p'' d'' y'' q'').1 ((hpre a' (by omega)).symm.trans hev),
                 fun content hev => (hno a' h1 h2 c'' s'' g'' o'' l'' k'' p'' d'' y'' q'').2 content ((hpre a' (by omega)).symm.trans hev)⟩⟩
          · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨d, a, c', b, sz', g', o', l', k', p',
              hx, hb'.1, hb1, hb'.2,
              Or.inr ⟨d', y', q', cv', (hpre a (by omega)).trans hea⟩, hau,
              fun a' c'' s'' g'' o'' l'' k'' p'' d'' y'' q'' h1 h2 =>
                ⟨fun hev => (hno a' h1 h2 c'' s'' g'' o'' l'' k'' p'' d'' y'' q'').1 ((hpre a' (by omega)).symm.trans hev),
                 fun content hev => (hno a' h1 h2 c'' s'' g'' o'' l'' k'' p'' d'' y'' q'').2 content ((hpre a' (by omega)).symm.trans hev)⟩⟩
      | alloc c base size gen o lb k p du ly shp =>
        simp only [updatesIn, he, setsIn, faultsIn, undWritesIn, Bool.or_false] at hup
        exact Or.inr (Or.inl (zeroes_of_in hpre hu (fun c' base' size' gen' o' lb' k' p' du' ly' shp' content' hcon => by rw [he] at hcon; cases hcon) (fun d' hcon => by rw [he] at hcon; cases hcon) (by exact hup) h.2))
      | erase c hh =>
        simp only [updatesIn, he, setsIn, faultsIn, undWritesIn, Bool.or_false] at hup
        exact Or.inr (Or.inl (zeroes_of_in hpre hu (fun c' base' size' gen' o' lb' k' p' du' ly' shp' content' hcon => by rw [he] at hcon; cases hcon) (fun d' hcon => by rw [he] at hcon; cases hcon) (by exact hup) h.2))
      | undWrite l' v =>
        simp only [updatesIn, he] at hup
        rw [decide_eq_true_eq] at hup
        exact Or.inl (Or.inr (Or.inr (Or.inr ⟨l', v, hx, hup⟩)))
      | _ =>
        simp only [updatesIn, he, setsIn, zeroesIn, faultsIn, undWritesIn, Bool.or_false, Bool.false_or, Bool.false_eq_true] at hup
  · cases he : evs[u]? with
    | none =>
      unfold drainedAt at hdrain
      rw [he] at hdrain
      cases hdrain
    | some e =>
      cases e with
      | drainDev l' =>
        unfold drainedAt at hdrain
        rw [he] at hdrain
        change (decide (l' = l) && (List.range u).any (fun w => match evs[w]? with
          | some (.devWrite _ e) => e.kind.writes && decide (e.loc = l) &&
              ((List.range u).all fun w' => match evs[w']? with
                | some (.devWrite _ e') => !(decide (w < w') && e'.kind.writes && decide (e'.loc = l))
                | _ => true) &&
              ((List.range u).all fun k => !(decide (w < k) && consumesAt evs l k))
          | _ => false)) = true at hdrain
        rw [Bool.and_eq_true, decide_eq_true_eq] at hdrain
        obtain ⟨w, hwmem, hpred⟩ := List.any_eq_true.mp hdrain.2
        have hlt : w < u := List.mem_range.mp hwmem
        cases hw2 : evs[w]? with
        | none => rw [hw2] at hpred; cases hpred
        | some e2 =>
          rw [hw2] at hpred
          cases e2 with
          | devWrite hh ee =>
            change (ee.kind.writes && decide (ee.loc = l) &&
              ((List.range u).all fun w' => match evs[w']? with
                | some (.devWrite _ e') => !(decide (w < w') && e'.kind.writes && decide (e'.loc = l))
                | _ => true) &&
              ((List.range u).all fun k => !(decide (w < k) && consumesAt evs l k))) = true at hpred
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
            have hwk := hpred.1.1.1
            have hloc := hpred.1.1.2
            have hmax := hpred.1.2
            have hnoc := hpred.2
            refine Or.inl (Or.inr (Or.inl ⟨l', w, hh, ee, by rw [hx, he], hdrain.1,
              (hpre w (hlt.trans hu)).trans hw2, hwk, hloc, hlt, ?_, ?_, ?_, ?_, ?_⟩))
            · intro w' h' e' hw1 hw2' hev hwk' hl'
              have hall := List.all_eq_true.mp hmax w' (List.mem_range.mpr hw2')
              have hevE : evs[w']? = some (.devWrite h' e') := (hpre w' (hw2'.trans hu)).symm.trans hev
              rw [hevE] at hall
              change (!(decide (w < w') && e'.kind.writes && decide (e'.loc = l))) = true at hall
              have ht : (decide (w < w') && e'.kind.writes && decide (e'.loc = l)) = true := by
                simp only [decide_eq_true hw1, hwk', decide_eq_true hl', Bool.and_true]
              rw [ht] at hall
              cases hall
            · intro k hk1 hk2 hkEv
              have hall := List.all_eq_true.mp hnoc k (List.mem_range.mpr hk2)
              have hevE : evs[k]? = some (.drainDev l) := (hpre k (hk2.trans hu)).symm.trans hkEv
              have hcons : consumesAt evs l k = true := by
                unfold consumesAt
                rw [hevE]
                exact decide_eq_true rfl
              rw [hcons, decide_eq_true hk1, Bool.and_true] at hall
              cases hall
            · intro k hk1 hk2 hkEv
              have hall := List.all_eq_true.mp hnoc k (List.mem_range.mpr hk2)
              have hevE : evs[k]? = some .crash := (hpre k (hk2.trans hu)).symm.trans hkEv
              have hcons : consumesAt evs l k = true := by
                unfold consumesAt
                rw [hevE]
              rw [hcons, decide_eq_true hk1, Bool.and_true] at hall
              cases hall
            · intro k hk1 hk2 d hkEv
              have hall := List.all_eq_true.mp hnoc k (List.mem_range.mpr hk2)
              have hevE : evs[k]? = some (.resetDev d) := (hpre k (hk2.trans hu)).symm.trans hkEv
              have hcons : consumesAt evs l k = true := by
                unfold consumesAt
                rw [hevE]
              rw [hcons, decide_eq_true hk1, Bool.and_true] at hall
              cases hall
            · intro k hk1 hk2 h' e' v'
              by_cases hloc2 : e'.loc = l
              · refine Or.inl (fun hkEv => ?_)
                have hall := List.all_eq_true.mp hnoc k (List.mem_range.mpr hk2)
                have hevE : evs[k]? = some (.drainDevTo h' e' v') := (hpre k (hk2.trans hu)).symm.trans hkEv
                have hcons : consumesAt evs l k = true := by
                  unfold consumesAt
                  rw [hevE]
                  exact decide_eq_true hloc2
                rw [hcons, decide_eq_true hk1, Bool.and_true] at hall
                cases hall
              · exact Or.inr hloc2
          | _ => cases hpred
      | drainDevTo hh ee vv =>
        unfold drainedAt at hdrain
        rw [he] at hdrain
        change (ee.kind.writes && decide (ee.loc = l) && (List.range u).any (fun w => match evs[w]? with
          | some (.devWrite h' e') => decide (h' = hh) && e'.same ee && e'.kind.writes &&
              decide (e'.loc = l) &&
              ((List.range u).all fun k => !(decide (w < k) && consumesAt evs l k))
          | _ => false)) = true at hdrain
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hdrain
        obtain ⟨w, hwmem, hpred⟩ := List.any_eq_true.mp hdrain.2
        have hlt : w < u := List.mem_range.mp hwmem
        cases hw2 : evs[w]? with
        | none => rw [hw2] at hpred; cases hpred
        | some e2 =>
          rw [hw2] at hpred
          cases e2 with
          | devWrite hh2 ee2 =>
            change (decide (hh2 = hh) && ee2.same ee && ee2.kind.writes && decide (ee2.loc = l) &&
              ((List.range u).all fun k => !(decide (w < k) && consumesAt evs l k))) = true at hpred
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
            obtain ⟨⟨⟨-, hsame⟩, hwk⟩, hloc⟩ := hpred.1
            have hnoc := hpred.2
            have hheq : hh2 = hh := hpred.1.1.1.1
            have heeq : ee2 = ee := Event.same_eq hsame
            subst hh2
            subst ee2
            refine Or.inl (Or.inr (Or.inr (Or.inl ⟨hh, ee, vv, w, by rw [hx, he], hdrain.1.2,
              (hpre w (hlt.trans hu)).trans hw2, hwk, rfl, hlt, ?_⟩)))
            · intro k hk1 hk2
              refine ⟨?_, ?_, ?_, ?_⟩
              · intro hkEv
                rw [hdrain.1.2] at hkEv
                have hall := List.all_eq_true.mp hnoc k (List.mem_range.mpr hk2)
                have hevE : evs[k]? = some (.drainDev l) := (hpre k (hk2.trans hu)).symm.trans hkEv
                have hcons : consumesAt evs l k = true := by
                  unfold consumesAt
                  rw [hevE]
                  exact decide_eq_true rfl
                rw [hcons, decide_eq_true hk1, Bool.and_true] at hall
                cases hall
              · intro hkEv
                have hall := List.all_eq_true.mp hnoc k (List.mem_range.mpr hk2)
                have hevE : evs[k]? = some .crash := (hpre k (hk2.trans hu)).symm.trans hkEv
                have hcons : consumesAt evs l k = true := by
                  unfold consumesAt
                  rw [hevE]
                rw [hcons, decide_eq_true hk1, Bool.and_true] at hall
                cases hall
              · intro d hkEv
                have hall := List.all_eq_true.mp hnoc k (List.mem_range.mpr hk2)
                have hevE : evs[k]? = some (.resetDev d) := (hpre k (hk2.trans hu)).symm.trans hkEv
                have hcons : consumesAt evs l k = true := by
                  unfold consumesAt
                  rw [hevE]
                rw [hcons, decide_eq_true hk1, Bool.and_true] at hall
                cases hall
              · intro h' e' v' heq hloc2
                have hall := List.all_eq_true.mp hnoc k (List.mem_range.mpr hk2)
                have hevE : evs[k]? = some (.drainDevTo h' e' v') :=
                  (hpre k (hk2.trans hu)).symm.trans heq
                have hcons : consumesAt evs l k = true := by
                  unfold consumesAt
                  rw [hevE]
                  exact decide_eq_true (hloc2.trans hloc)
                rw [hcons, decide_eq_true hk1, Bool.and_true] at hall
                cases hall
          | _ => cases hpred
      | _ =>
        unfold drainedAt at hdrain
        rw [he] at hdrain
        cases hdrain
/-- An event of context `c` happens before a later event `c` follows: one of its own or a crash. -/
theorem hb_to_mine {c : Ctx} {j n : Nat} {e e' : Ev} (hjn : j < n) (hj : R[j]? = some e)
    (hc : e.ctx = c ∧ e.ofHw = false) (hn : R[n]? = some e') (hm : Mine c e') : Hb (Execution.ofList R dom dR) j n := by
  rcases mine_iff.mp hm with h | h
  · exact Hb.po ⟨hjn, _, _, hj, hn, hc.1.trans h.1.symm, hc.2, h.2⟩
  · rcases h with rfl | rfl
    · exact hb_to_crash hjn (by rw [hj]; rfl) hn
    · exact hb_to_crashWarm hjn (by rw [hj]; rfl) hn
/-- An event that is neither of context `c` nor a crash is not one `c` follows. -/
theorem not_mine {c : Ctx} {e : Ev} (hc : e.ctx ≠ c) (hcr : isCrashEv e = false) : ¬ Mine c e := by
  rintro (⟨h, _⟩ | h)
  · exact hc h
  · rw [hcr] at h
    cases h
/-- An event of the hardware other than a crash is one no context follows. -/
theorem not_mine_hw {c : Ctx} {e : Ev} (hh : e.ofHw = true) (hcr : isCrashEv e = false) : ¬ Mine c e := by
  rintro (⟨_, h⟩ | h)
  · rw [hh] at h
    cases h
  · rw [hcr] at h
    cases h

end Gabbro.Core.AB
