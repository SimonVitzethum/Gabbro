module

public import Core.Lang.M0a.Proofs.B.Text

/-
  Every run of a context, first what comes before its body and then its body, is one of the lines of its code
  (`Prog.Ok.lines_of`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

theorem prefix_split {t l m : List Exchange} (h : t <+: l ++ m) : t <+: l ∨ ∃ t', t = l ++ t' ∧ t' <+: m := by
  by_cases hl : t.length ≤ l.length
  · exact .inl (List.prefix_of_prefix_length_le h (List.prefix_append _ _) hl)
  · obtain ⟨t', rfl⟩ := List.prefix_of_prefix_length_le (List.prefix_append l m) h (Nat.le_of_not_le hl)
    exact .inr ⟨t', rfl, (List.prefix_append_right_inj l).mp h⟩

variable {R S : Regs} {k : KCode} {tr t : List Exchange} {e : End} {n l v : Nat} {ls ds : List Nat}

/-- A run of lines can be watched up to each of its exchanges. -/
theorem lines_prefix (h : Lines R k tr e) : ∀ {t}, t <+: tr → Lines R k t .cut := by
  induction h with
  | cut | done | stop | breaks => intro t h; rw [List.prefix_nil.mp h]; exact .cut _ _
  | set _ ih => exact fun h => .set (ih h)
  | @atom R S a k ev tr o hd _ ih =>
    intro t h
    have hs : ev = [] ∨ ∃ x, ev = [x] := by
      cases hd with
      | more h => cases h <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩
      | _ => first | exact .inl rfl | exact .inr ⟨_, rfl⟩
    rcases prefix_split h with h' | ⟨t, rfl, h'⟩
    · rcases hs with rfl | ⟨x, rfl⟩
      · rw [List.prefix_nil.mp h']; exact .cut _ _
      · rcases List.prefix_cons_iff.mp h' with rfl | ⟨t, rfl, h2⟩
        · exact .cut _ _
        · rw [List.prefix_nil.mp h2]; exact .atom hd (.cut _ _)
    · exact .atom hd (ih h')
  | cond h1 _ ih1 ih2 =>
    intro t h
    rcases prefix_split h with h' | ⟨t, rfl, h'⟩
    · exact .condStop (ih1 h') trivial
    · exact .cond h1 (ih2 h')
  | condStop _ _ ih => exact fun h => .condStop (ih h) trivial
  | alt h1 _ ih1 ih2 =>
    intro t h
    rcases prefix_split h with h' | ⟨t, rfl, h'⟩
    · exact .altStop (ih1 h') trivial
    · exact .alt h1 (ih2 h')
  | altStop _ _ ih => exact fun h => .altStop (ih h) trivial
  | loopEnd h0 _ ih => exact fun h => .loopEnd h0 (ih h)
  | loopPass h0 h1 _ ih1 ih2 =>
    intro t h
    rcases prefix_split h with h' | ⟨t, rfl, h'⟩
    · exact .loopStop h0 (ih1 h') trivial
    · exact .loopPass h0 h1 (ih2 h')
  | loopStop h0 _ _ ih => exact fun h => .loopStop h0 (ih h) trivial

/-- The lines for the order do their exchanges, and what follows them goes on. -/
theorem KCode.Points.goes (h : Lines R k t e) : ∀ {a : KCode}, a.Points → Lines R (a.app k) (a.said ++ t) e
  | .done, _ => h
  | .atom (.more (.mark _) _) _, ha => .atom (ev := [_]) (.more .mark) (ha.2.goes h)
  | .atom (.more (.require _) _) _, ha => .atom (ev := [_]) (.more .require) (ha.2.goes h)

/-- The lines that take up the handles. -/
theorem pickAll_goes {gs : List Nat} (h : ∀ S, S.Waits gs [] → Lines S k t e) :
    ∀ {ls ds : List Nat} {R : Regs}, R.Waits ds ls → ds ++ ls = gs → gs.Nodup → gs.length < wordBound →
      Lines R (pickAll n ds.length ls k) t e
  | [], ds, R, hR, he, _, _ => h R (by rwa [← he, List.append_nil])
  | l :: ls, ds, R, hR, he, hn, hl => by
    have hi : ds.length < wordBound := by
      rw [← he, List.length_append, List.length_cons] at hl
      omega
    have hd : l ∉ ds := fun hm => (List.nodup_append.mp (he ▸ hn)).2.2 l hm l List.mem_cons_self rfl
    refine .set (.atom (ev := []) (.more (.pick ?_ (Bool.eq_false_iff.mpr fun h' => hd ((hR.key l).mp h')) hR.bare)) ?_)
    · rw [set_lit hi]
      exact hR.given ▸ List.getElem?_append_right (Nat.le_refl _) |>.trans (by rw [Nat.sub_self]; rfl)
    · rw [show ds.length + 1 = (ds ++ [l]).length from (List.length_append (as := ds) (bs := [l])).symm]
      exact pickAll_goes h hR.pick (by rw [List.append_assoc]; exact he) hn hl

/-- A context takes up the handles it is given at the gate. -/
theorem pickLines_goes {gs : List Nat} (hR : R.New gs) (hn : gs.Nodup) (h0 : 0 ∉ gs) (hl : gs.length < wordBound)
    (h : ∀ S, S.Ready gs → Lines S k t e) : Lines R (pickLines n gs k) (gateOf gs ++ t) e := by
  unfold pickLines gateOf
  split
  · rename_i hg
    rw [List.isEmpty_iff.mp hg] at h
    exact h R (.of hR.words.num hR.words.msg hR.bare hR.mine fun l => by rw [hR.key]; exact ⟨nofun, nofun⟩)
  · refine .atom (ev := [_]) (.more (.lock (hR.mine 0) (fun i r hi => nomatch (hR.mine i).symm.trans hi)
      ⟨(hR.key 0).symm, nofun⟩)) ?_
    refine pickAll_goes (gs := gs) (ds := []) (fun S hS => ?_) ⟨⟨hR.words.num, hR.words.arr, hR.words.msg⟩,
      hR.bare, fun l hl => (if_neg hl).trans (hR.mine l), ?_, fun l => ?_, hR.given⟩ rfl hn hl
    · have hk : S.key 0 = false := Bool.eq_false_iff.mpr fun h' => h0 ((hS.key 0).mp h')
      refine .atom (ev := [_]) (.more (.unlock hS.gate (w := none) hk)) (h _ (.of hS.words.num hS.words.msg hS.bare
        (fun l => ?_) hS.key))
      by_cases hl : l = 0
      · exact if_pos hl
      · exact (if_neg hl).trans (hS.mine l hl)
    · show upd R.mine 0 (some 0) 0 ≠ none
      rw [upd_at]
      exact nofun
    · rw [show (R.took 0 0 none).key l = R.key l from rfl, hR.key]
      exact ⟨nofun, nofun⟩

section place

variable (hR : R.Ready ds) (hl : l ∉ ds) (hl0 : l ≠ 0)

include hR hl hl0

theorem took_mine : (R.took l l none).mine l ≠ none := by
  rw [show (R.took l l none).mine l = some l from if_pos rfl]
  exact nofun

/-- The place of one lock is made and gets its value. -/
theorem place_goes {ls : List (Nat × Nat)} (hv : v < wordBound)
    (h : ∀ S, S.Ready (ds ++ [l]) → Lines S (placeAll n ls (ds ++ [l]) k) t e) :
    Lines R (placeAll n ((l, v) :: ls) ds k) (gotPlace l v ++ t) e := by
  have hk := hR.unkeyed hl
  have hm := took_mine hR hl hl0
  rw [placeAll, lineOf, dif_pos (alloc_on hl0)]
  refine .atom (ev := [_]) (.more (.lock (hR.mine l) (fun i r hi => nomatch (hR.mine i).symm.trans hi)
    ⟨hk.symm, nofun⟩)) (.set (.atom (ev := [_]) (.more (.placed hl0 (set_lit one_lt_word) hm hk)) (.set
      (.cond (S := ?S) (tr := []) ?a ?b))))
  case a =>
    rw [isZero_reg (w := 1) (set_val _ one_lt_word), if_pos]
    · exact .done _
    · exact set_val _ word_pos
  refine .set (.set (.atom (ev := []) (.store (ws := [0]) (if_pos rfl) ?_)
    (.atom (ev := [_]) (.more (.unlock (w := some v) hm ⟨upd_at _ _ _, ?_⟩)) (h _ hR.placed))))
  · rw [set_num_ne _ _ (by omega), set_lit word_pos]
    exact Nat.one_pos
  · refine (upd_at _ _ _).trans (congrArg some ?_)
    rw [set_num_ne _ _ (by omega), set_lit word_pos, set_lit hv]
    rfl

/-- The memory for the place of a lock is refused. -/
theorem noPlace_goes {ls : List (Nat × Nat)} {w : Nat → Nat} (hd : ds.Nodup) (hw : ∀ l, w l < wordBound) :
    Lines R (placeAll n ((l, v) :: ls) ds k) (noPlace l ds w) .ret := by
  have hk := hR.unkeyed hl
  have hm := took_mine hR hl hl0
  have hs : (madeOf ds).drops ++ (madeOf ds).backs = ds := List.append_nil ds
  rw [placeAll, lineOf, dif_pos (alloc_on hl0)]
  refine .atom (ev := [_]) (.more (.lock (hR.mine l) (fun i r hi => nomatch (hR.mine i).symm.trans hi)
    ⟨hk.symm, nofun⟩)) (.set (.atom (ev := [_]) (.more (.notPlaced hl0 (set_lit one_lt_word) hm hk)) (.set
      (.condStop ?_ trivial))))
  rw [isZero_reg (w := 0) (set_val _ word_pos), if_neg (by
    rw [set_val _ (by exact one_lt_word)]
    exact Nat.one_ne_zero)]
  refine .atom (ev := [_]) (.more (.unlock (w := none) hm ((congrFun hR.refused_key l).trans hk)))
    ((lines_close (by rw [hs]; exact hd) (by rw [hs]; exact hR.unplaced.idle)).mpr ⟨w, hw, .inr ⟨rfl, rfl⟩⟩)

end place

/-- The lines that make the places of the locks do what the program does. -/
theorem placeAll_goes {ls : List (Nat × Nat)} {o : Outcome} (h : Placing ls ds t o) : ∀ {R : Regs}, R.Ready ds →
    (ds ++ ls.map Prod.fst).Nodup → 0 ∉ ls.map Prod.fst → (∀ x ∈ ls, x.2 < wordBound) →
      (o = .fin [] → ∀ {t' e}, (∀ S, S.Ready (ds ++ ls.map Prod.fst) → Lines S k t' e) →
        Lines R (placeAll n ls ds k) (t ++ t') e) ∧
      (o = .ret → Lines R (placeAll n ls ds k) t .ret) ∧ (o = .cut [] → Lines R (placeAll n ls ds k) t .cut) := by
  have key : ∀ {l v : Nat} {ls : List (Nat × Nat)} {d : List Nat}, (d ++ ((l, v) :: ls).map Prod.fst).Nodup →
      0 ∉ ((l, v) :: ls).map Prod.fst → l ∉ d ∧ l ≠ 0 := fun hn h0 =>
    ⟨fun hm => (List.nodup_append.mp hn).2.2 _ hm _ List.mem_cons_self rfl, fun h => h0 (h ▸ List.mem_cons_self)⟩
  induction h with
  | over d =>
    intro R hR _ _ _
    refine ⟨fun _ t' e h => h R ?_, nofun, nofun⟩
    rwa [List.map_nil, List.append_nil]
  | @placed l v ls d tr o _ ih =>
    intro R hR hn h0 hv
    obtain ⟨hl, hl0⟩ := key hn h0
    have h1 := fun S hS => ih (R := S) hS (by rw [List.append_assoc]; exact hn) (fun h => h0 (List.mem_cons_of_mem _ h))
      fun x hx => hv x (List.mem_cons_of_mem _ hx)
    have hw := hv _ List.mem_cons_self
    refine ⟨fun ho t' e h => ?_, fun ho => place_goes hR hl hl0 hw fun S hS => (h1 S hS).2.1 ho,
      fun ho => place_goes hR hl hl0 hw fun S hS => (h1 S hS).2.2 ho⟩
    rw [List.append_assoc]
    refine place_goes hR hl hl0 hw fun S hS => (h1 S hS).1 ho fun T hT => h T ?_
    rwa [List.append_assoc] at hT
  | @refused l v ls d w hw =>
    intro R hR hn h0 hv
    obtain ⟨hl, hl0⟩ := key hn h0
    exact ⟨nofun, fun _ => noPlace_goes hR hl hl0 (List.nodup_append.mp hn).1 hw, nofun⟩
  | @cut l v ls d w tr hw ht =>
    intro R hR hn h0 hv
    obtain ⟨hl, hl0⟩ := key hn h0
    refine ⟨nofun, nofun, fun _ => ?_⟩
    rcases ht with ht | ht
    · have := place_goes (n := n) (k := k) (ls := ls) hR hl hl0 (hv _ List.mem_cons_self) fun S _ => .cut _ _
      rw [List.append_nil] at this
      exact lines_prefix this ht
    · exact lines_prefix (noPlace_goes hR hl hl0 (List.nodup_append.mp hn).1 hw) ht

variable {p : Prog} {c : Ctx} {o : Outcome}

/-- A run of context `c`: its first lines end it or are watched up to here, or its body follows them. -/
def Prog.RunsAt (p : Prog) (c : Ctx) (tr : List Exchange) (o : Outcome) : Prop :=
  (o.stops ∧ p.Lead c tr o) ∨ ∃ t t', tr = t ++ t' ∧ p.Lead c t (.fin []) ∧ Run (p.numberAt c) [] (p.bodyOf c) t' o

/-- The first lines of a context. -/
theorem Prog.Ok.lead_goes (hp : p.Ok) (hR : R.New (p.giftsTo c)) (hc : c ∈ p.contexts) (h : p.Lead c t o) :
    (o = .fin [] → ∀ {t' e}, (∀ S, S.Ready (p.numberAt c).locks → Lines S k t' e) →
      Lines R ((p.leadOf c).app k) (t ++ t') e) ∧
    (o = .ret → Lines R ((p.leadOf c).app k) t .ret) ∧ (o = .cut [] → Lines R ((p.leadOf c).app k) t .cut) := by
  by_cases h0 : c = 0
  · subst h0
    rw [Prog.leadOf, if_pos rfl, Prog.mainLead, openLines_app, placeAll_app]
    obtain ⟨a, ⟨ha, hs⟩, he⟩ := openLines_eq p.point (placeAll (p.locks.length + 1) p.places [] k)
      1 p.statics p.statics_on
    rw [show KCode.app .done k = k from rfl, he]
    have hs : a.said = p.opening := hs
    rw [Prog.Lead, if_pos rfl, ← hs] at h
    rcases h with ⟨rfl, h⟩ | ⟨t, rfl, h⟩
    · have := ha.goes (.cut R (placeAll (p.locks.length + 1) p.places [] k))
      rw [List.append_nil] at this
      exact ⟨nofun, nofun, fun _ => lines_prefix this h⟩
    · obtain ⟨h1, h2, h3⟩ := placeAll_goes (n := p.locks.length + 1) (k := k) h (R := R) (.of hR.words.num hR.words.msg
        hR.bare hR.mine fun l => by rw [hR.key]; exact ⟨nofun, nofun⟩)
        (by rw [List.nil_append, p.places_fst]; exact p.latches_nodup) p.places_pos fun x hx => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          exact hp.ordered.values _ (Prog.latch_decl hy)
      refine ⟨fun ho t' e h => ?_, fun ho => ha.goes (h2 ho), fun ho => ha.goes (h3 ho)⟩
      rw [List.append_assoc]
      refine ha.goes (h1 ho fun S hS => h S ?_)
      rw [List.nil_append, p.places_fst] at hS
      rw [p.numberAt_zero]
      exact hS
  · have hg : p.giftsTo c = (p.numberAt c).locks := Prog.giftsTo_locks hc h0
    rw [hg] at hR
    have hb : (p.numberAt c).locks = p.giftsOf (p.bodyOf c) := by rw [Prog.numberAt, if_neg h0]; rfl
    rw [Prog.leadOf, if_neg h0, Prog.crewLead, pickLines_app, requireAll_app, ← hb]
    obtain ⟨a, ⟨ha, hs⟩, he⟩ := requireAll_eq k ((List.range p.statics.length).map (· + 1)) p.points_on
    have hs : a.said = p.preface c := by rw [hs, Prog.preface, if_neg h0]
    rw [show KCode.app .done k = k from rfl, he]
    have goes : ∀ {t' e}, (∀ S, S.Ready (p.numberAt c).locks → Lines S k t' e) →
        Lines R (pickLines (p.locks.length + 1) (p.numberAt c).locks (a.app k))
          (gateOf (p.numberAt c).locks ++ p.preface c ++ t') e := fun h => by
      rw [List.append_assoc, ← hs]
      refine pickLines_goes hR (by rw [hb]; exact p.gifts_nodup _) (fun h => Prog.numberAt_pos h rfl) ?_
        fun S hS => ha.goes (h S hS)
      rw [hb]
      have h1 := p.gifts_length (p.bodyOf c)
      have h2 := hp.locks_short
      have h3 := textLimit_word
      omega
    rw [Prog.Lead, if_neg h0] at h
    rcases h with ⟨rfl, h⟩ | ⟨rfl, rfl⟩
    · refine ⟨nofun, nofun, fun _ => ?_⟩
      have := goes (fun S _ => .cut S k)
      rw [List.append_nil] at this
      exact lines_prefix this h
    · exact ⟨fun _ _ _ => goes, nofun, nofun⟩

/-- **Every run of a context is one of the lines of its code**, which end where it does. -/
theorem Prog.Ok.lines_of (hp : p.Ok) (hR : R.New (p.giftsTo c)) (hc : c ∈ p.contexts) (h : p.RunsAt c tr o) :
    ∃ e, Lines R (p.codeOf c) tr e ∧ (e = .cut ∨ e = .ret) ∧ (o.over → e = .ret) := by
  rw [p.codeOf_eq]
  rcases h with ⟨h1, h⟩ | ⟨t, t', rfl, h1, h2⟩
  · obtain ⟨_, h2, h3⟩ := hp.lead_goes (k := p.linesOf (p.numberAt c) (p.bodyOf c)) hR hc h
    cases o with
    | fin => exact h1.elim
    | ret => exact ⟨_, h2 rfl, .inr rfl, fun _ => rfl⟩
    | cut s =>
      have hs : s = [] := by
        rw [Prog.Lead] at h
        split at h
        · rcases h with ⟨h, _⟩ | ⟨_, _, h⟩
          · cases h; rfl
          · rcases h.ends with h | h | h <;> cases h; rfl
        · rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
          rfl
      exact ⟨_, h3 (by rw [hs]), .inl rfl, False.elim⟩
    | wrong =>
      rw [Prog.Lead] at h
      split at h
      · rcases h with ⟨h, _⟩ | ⟨_, _, h⟩
        · cases h
        · rcases h.ends with h | h | h <;> cases h
      · rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  · have goes : ∀ {e}, (∀ S, S.Ready (p.numberAt c).locks → Lines S (p.linesOf (p.numberAt c) (p.bodyOf c)) t' e) → _ :=
      (hp.lead_goes (k := p.linesOf (p.numberAt c) (p.bodyOf c)) hR hc h1).1 rfl (t' := t') (e := _)
    have body : ∀ S : Regs, S.Ready (p.numberAt c).locks → ∃ e, Lines S (p.linesOf (p.numberAt c) (p.bodyOf c)) t' e ∧
        (e = .cut ∨ e = .ret) ∧ (o.over → e = .ret) := fun S hS => by
      have hf := hS.fit (num := p.numberAt c) (n := p.base) (fun h => Prog.numberAt_pos h rfl) fun _ h =>
        Prog.numberAt_base h
      obtain ⟨e, h3, h4⟩ := (keeps_body (hp.numbersSmall c) _ [] p.base [] S hf (hp.sound hc)).there _ _ h2
      cases o with
      | fin s =>
        obtain ⟨T, rfl, _⟩ := h4.fin
        have := app_fin h3 rfl (.stop T .done)
        rw [List.append_nil] at this
        exact ⟨_, this, .inr rfl, fun _ => rfl⟩
      | ret =>
        cases e with
        | ret => exact ⟨_, app_stops h3 trivial _, .inr rfl, fun _ => rfl⟩
        | _ => exact h4.elim
      | cut _ =>
        cases e with
        | cut => exact ⟨_, app_stops h3 trivial _, .inl rfl, False.elim⟩
        | _ => exact h4.elim
      | wrong => exact (hp.sound hc _ h2).elim
    by_cases ho : o.over
    · exact ⟨_, goes fun S hS => let ⟨_, h3, _, h4⟩ := body S hS; h4 ho ▸ h3, .inr rfl, fun _ => rfl⟩
    · refine ⟨.cut, goes fun S hS => ?_, .inl rfl, fun h => absurd h ho⟩
      obtain ⟨_, h3, _⟩ := body S hS
      exact lines_prefix h3 (List.prefix_refl _)

end Gabbro.Core.Lang.M0a
