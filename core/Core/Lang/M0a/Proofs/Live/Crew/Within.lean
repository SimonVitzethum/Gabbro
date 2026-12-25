module
public import Core.Lang.M0a.Proofs.Live.Crew.Ends
public import Core.Lang.M0a.Proofs.Live.Within
/-
  How many instructions the contexts of a program execute from a start on without a crash: no more than a number that
  depends on the program alone (`Rig.Ok.within`).
-/
@[expose] public section
namespace Gabbro.Core.Lang.M0a
open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core.AB (ticket_upd_other ticket_upd_hit)
variable {G : Rig} {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat}
  {see : Ctx → List Nat} {u v : CSys} {c d : Ctx} {tr : Ctx → List Exchange} {nn nb : Ctx → Nat}
/-- The label is that of an instruction. -/
def isAct : Option CEv → Bool
  | some (.act ..) => true
  | _ => false
theorem isAct_true {e : Option CEv} {d : Ctx} (h : ActOf e d) : isAct e = true := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h
  rfl
theorem isAct_false {e : Option CEv} (hN : ∀ d, ¬ ActOf e d) : isAct e = false := by
  cases e with
  | none => rfl
  | some ev =>
    cases ev with
    | act c r v d cell x rd => exact (hN c ⟨r, v, d, cell, x, rd, rfl⟩).elim
    | _ => rfl
theorem crewSum_le {α : Type} {f g : α → Nat} : ∀ {l : List α}, (∀ a ∈ l, f a ≤ g a) →
    (l.map f).sum ≤ (l.map g).sum
  | [], _ => Nat.le_refl _
  | a :: l, h => by
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self) (crewSum_le fun b hb => h b (List.mem_cons_of_mem _ hb))
theorem crewSum_add {α : Type} {f g : α → Nat} : ∀ (l : List α),
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum
  | [] => rfl
  | a :: l => by rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.sum_cons,
      crewSum_add l]; exact Nat.add_add_add_comm _ _ _ _
theorem crewSum_one_le {l : List Ctx} {d : Ctx} (h : d ∈ l) : 1 ≤ (l.map fun c => if c = d then 1 else 0).sum := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons]
    by_cases ha : a = d
    · rw [if_pos ha]; exact Nat.le_add_right _ _
    · rw [if_neg ha, Nat.zero_add]
      exact ih ((List.mem_cons.mp h).resolve_left (fun hda => ha hda.symm))
theorem crewSum_const (l : List Ctx) : (l.map fun _ => 1).sum = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons]; exact Nat.add_comm _ _
theorem Rig.idle_le (G : Rig) (s : State) : G.idle s ≤ G.crew.length := by
  classical
  have h := crewSum_le (l := G.crew) (f := fun c => if ∀ l, s.ticket c l = none then 1 else 0) (g := fun _ => 1)
    (fun c _ => by
      by_cases hc : ∀ l, s.ticket c l = none
      · rw [if_pos hc]
      · rw [if_neg hc]; exact Nat.zero_le _)
  rwa [crewSum_const] at h
theorem ticket_other {s : State} {d c : Ctx} (hcd : c ≠ d) {k : Ctl} {dd : Nat} {tl : List (Ctx × Nat)}
    {i : Instr} {r : Option Step} {l : Ctl} (hExec : Exec hw s d k dd tl i r l) :
    ∀ x, (applyOpt s r).ticket c x = s.ticket c x := by
  cases hExec <;> intro x <;> first
    | rfl
    | exact ticket_upd_other s d _ _ _ c (fun h => hcd h.1)
open Classical in
/-- Twice what the crew still may do (one more per context not past its gate), plus the idle contexts. -/
noncomputable def potCrew (G : Rig) (x : CSys × (Ctx → List Exchange)) (nn : Ctx → Nat) : Nat :=
  2 * (G.crew.map fun c => nn c + (if G.Past x c then 0 else 1)).sum + G.idle x.1.ref
/-- What one run without a crash keeps: the crew\'s budgets, full for contexts not past their gate. -/
def CrewInv (G : Rig) (code : Code) (decl : Decl) (hw : Hw) (Kfun : Ctx → Nat) (w : CSys)
    (x : CSys × (Ctx → List Exchange)) (nn : Ctx → Nat) : Prop :=
  (∃ see, G.Alive code decl hw see x.1) ∧ G.Runs code decl hw w x ∧
    (∀ c ∈ G.crew, nn c ≤ Kfun c) ∧ (∀ c ∈ G.crew, ¬ G.Past x c → nn c = Kfun c) ∧
    (∀ c ∈ G.crew, G.Past x c → HaltsIn code decl hw c .many (nn c) x.1)
/-- From every state of a run of the program its contexts execute at most `K` instructions before the next crash. -/
theorem Rig.Ok.within {G : Rig} {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat}
    (hG : G.Ok code decl hw ρ t W) : ∃ K, ∀ {see : Ctx → List Nat} {u v : CSys} {es : List (Option CEv)},
      G.Alive code decl hw see u → ReachesBy (CStep code decl hw) u es v → (∀ e ∈ es, ¬ Crash e) →
        es.countP isAct ≤ K := by
  classical
  have hKex : ∀ c, ∃ K, c ∈ G.crew → ∀ {m j a : Nat} {R : Regs} {u : CSys},
      AllAt (Holding code) a ((G.tree c).instrs ρ t j a) →
      (∀ r ∈ (G.tree c).regs, r ∈ W) → Through (Lawful decl .many c (G.room c)) R (G.tree c) →
      Whole decl hw ρ W (G.room c) R u c .many → (u.ctl c).pc = a →
      (∀ S w tr, Lines R (G.tree c) tr (.fin S) → Whole decl hw ρ W (G.room c) S w c .many →
        (w.ctl c).pc = a + (G.tree c).size → HaltsIn code decl hw c .many m w) →
      HaltsIn code decl hw c .many (m + K) u := by
    intro c
    by_cases hm : c ∈ G.crew
    · obtain ⟨K, hK⟩ := lines_within hG.calm (hG.ok.inside c hm) hG.ok.names (G.tree c) (hG.stops c hm)
      exact ⟨K, fun _ => hK⟩
    · exact ⟨0, fun h => absurd h hm⟩
  choose Kfun hKfun using hKex
  have past_bound : ∀ {w : CSys} {x : CSys × (Ctx → List Exchange)} {c : Ctx},
      G.Runs code decl hw w x → c ∈ G.crew → G.Past x c →
      ∃ n, n ≤ Kfun c ∧ HaltsIn code decl hw c .many n x.1 := by
    intro w x c hruns hm hpast
    obtain ⟨see, hcrew⟩ := hruns
    obtain ⟨L, u0, hfresh, ⟨hstarted0, hworld0⟩, hreg, hwalk⟩ := hcrew.walk c hpast.1 hpast.2
    have hf : foundBy ρ w c (G.gifts c) = foundBy ρ u0 c (G.gifts c) := by rw [foundBy, foundBy, hreg]
    have hnew : (foundBy ρ w c (G.gifts c)).New (G.gifts c) := by rw [hf]; exact hfresh.new ρ
    have hw0 := hfresh.whole hstarted0 hworld0 ρ W (G.room c)
    rw [← hf] at hw0
    have h0 := hKfun c hm (m := 0) (hG.ok.holding c hm) (hG.ok.regs c hm) (hG.ok.lawful c hm hnew)
      hw0 hfresh.pc
      (fun S w' tr hS _ _ => (hG.ok.ends c hm hS).elim)
    rw [Nat.zero_add] at h0
    obtain ⟨a, _, ha⟩ := h0.of_walk hwalk
    exact ⟨Kfun c - a, Nat.sub_le _ _, ha⟩
  have step_case : ∀ {w u v : CSys} {e : Option CEv} {tr : Ctx → List Exchange} {nn : Ctx → Nat},
      CrewInv G code decl hw Kfun w (u, tr) nn → CStep code decl hw u e v → ¬ Crash e →
      ∃ tr' nn', CrewInv G code decl hw Kfun w (v, tr') nn' ∧
        potCrew G (v, tr') nn' + (if isAct e then 1 else 0) ≤ potCrew G (u, tr) nn := by
    intro w u v e tr nn hinv hs hn; classical
    obtain ⟨⟨seeA, halive⟩, hruns, hle, hnonpast, hhalts⟩ := hinv
    obtain ⟨seeC, hcrew⟩ := hruns
    obtain ⟨seeA', halive'⟩ := halive.next hG hs
    obtain ⟨tr2', hcrew2, hstep2⟩ := hcrew.step hG.ok hG.calm hs hn
    have hstarted_iff : tr2' = tr → ∀ c, (v.ref.started c = true ↔ u.ref.started c = true) :=
      fun htr c => by rw [hcrew2.started, hcrew.started, htr]
    have hpast_eq : tr2' = tr → ∀ c, G.Past (v, tr2') c ↔ G.Past (u, tr) c := fun htr c =>
      ⟨fun h => ⟨(hstarted_iff htr c).mp h.1, by rw [← htr]; exact h.2⟩,
        fun h => ⟨(hstarted_iff htr c).mpr h.1, by rw [htr]; exact h.2⟩⟩
    have hsum_eq : tr2' = tr → (G.crew.map fun c => nn c + (if G.Past (v, tr2') c then 0 else 1)).sum =
        (G.crew.map fun c => nn c + (if G.Past (u, tr) c then 0 else 1)).sum := by
      intro htr
      have hterm_eq : ∀ c ∈ G.crew, (nn c + (if G.Past (v, tr2') c then 0 else 1)) =
          nn c + (if G.Past (u, tr) c then 0 else 1) := fun c _ => by
        by_cases h1 : G.Past (v, tr2') c
        · rw [if_pos h1, if_pos ((hpast_eq htr c).mp h1)]
        · rw [if_neg h1, if_neg (fun h2 => h1 ((hpast_eq htr c).mpr h2))]
      exact le_antisymm (crewSum_le fun c hm => (hterm_eq c hm).le) (crewSum_le fun c hm => (hterm_eq c hm).ge)
    by_cases hActEx : ∃ d, ActOf e d
    · obtain ⟨d, hd⟩ := hActEx
      obtain ⟨i, r, ⟨a0, dd0, cell0, x0, rd0, heq0⟩, hstartu, hendu, hinstr, dd, tl, rd, hexec, href⟩ :=
        hd.takes hs
      have hmem : d ∈ G.crew := hcrew.member d hstartu
      by_cases hwait : Waits r
      · have htr : tr2' = tr := by
          rcases hstep2 with ⟨h1, _, _, _⟩ | ⟨d', i', ev, _, _, hinstr', _, htru, hex2⟩
          · exact h1
          · obtain ⟨r2, a2, e2', y2, z2, rd2, heq2, hev2⟩ := hex2
            cases heq2.symm.trans heq0
            have hev0 : ev = [] := by
              rw [hev2]
              have hii : i' = i := by
                have h9 := hinstr'.symm.trans hinstr
                cases h9
                rfl
              subst hii
              cases r with
              | none => exact hwait.elim
              | some s =>
                cases s with
                | lockWait cc lk =>
                  generalize hlctl : v.ctl d = lctl at hexec; cases hexec
                  rfl
                | _ => exact hwait.elim
            rw [htru, hev0, List.append_nil]
            funext c; by_cases hc : c = d
            · rw [upd, if_pos hc, hc]
            · rw [upd, if_neg hc]
        have hidle : G.idle v.ref < G.idle u.ref := by
          classical
          generalize hlctl : v.ctl d = lctl at hexec; cases r with
          | none => exact hwait.elim
          | some s =>
            cases s with
            | lockWait cc k =>
              cases hexec with
              | lockWait _ m g6 =>
                have hv : v.ref.ticket = upd u.ref.ticket d (upd (u.ref.ticket d) k (some (u.ref.nextTicket k))) := by
                  rw [href]; rfl
                have h1 : ¬ ∀ l, v.ref.ticket d l = none := fun hx => by
                  have h2 := hx k; rw [hv, ticket_upd_hit] at h2; cases h2
                have h2 : ∀ l, u.ref.ticket d l = none := fun l => by
                  cases ht : u.ref.ticket d l with
                  | none => rfl
                  | some n =>
                    obtain ⟨m', hm'⟩ := halive.ticks d l n ht; rw [hinstr] at hm'; cases hm'
                    exact ht.symm.trans g6
                refine sum_less (fun a _ => ?_) ⟨d, hmem, ?_⟩
                · show (if ∀ l, v.ref.ticket a l = none then 1 else 0) ≤ if ∀ l, u.ref.ticket a l = none then 1 else 0
                  by_cases hx : a = d
                  · rw [hx, ite_eq_right h1]; exact Nat.zero_le _
                  · rw [show v.ref.ticket a = u.ref.ticket a by rw [hv]; exact upd_other _ _ hx]
                · show (if ∀ l, v.ref.ticket d l = none then 1 else 0) <
                      (if ∀ l, u.ref.ticket d l = none then 1 else 0)
                  rw [ite_eq_right h1, ite_eq_left h2]
                  exact Nat.one_pos
            | _ => exact hwait.elim
        have hnear : ∀ c ∈ G.crew, Near decl hw (fun _ => False) u v c .many ∧
            (v.ctl c).pc = (u.ctl c).pc := by
          intro c hm
          rcases step_split hG.calm hs hn with ⟨h1, h2, _, _, _, _, _⟩ |
            ⟨me, i2, r2, a2, e2', cell2, y2, rd2, heq2, _, _, _, hinstr2, hacts2, _, _, _⟩
          · exact ⟨h1 c .many (hG.ok.inside c hm) hcrew.world, (h2 c).elim (congrArg Ctl.pc) And.left⟩
          · exfalso
            cases heq2.symm.trans heq0
            have hii : i2 = i := by
              have h9 := hinstr2.symm.trans hinstr
              cases h9
              rfl
            subst i2
            obtain ⟨dd3, tl3, r3, rd3, hexec3, _, htr3, hwait3⟩ := hacts2
            generalize hl1 : v.ctl d = l1 at hexec; generalize hl3 : v.ctl d = l3 at hexec3
            cases hexec with
            | lockWait lk rank hg =>
              cases hexec3 with
              | lock lk2 rank2 h1 h2 =>
                have hpc : ((u.ctl d).atJoin code).pc + 1 = ((u.ctl d).atJoin code).pc :=
                  congrArg Ctl.pc (hl3.symm.trans hl1)
                exact Nat.succ_ne_self _ hpc
              | lockWait lk2 rank2 h => exact hwait3 trivial
            | _ => exact hwait.elim
        refine ⟨tr2', nn, ⟨⟨seeA', halive'⟩, ⟨_, hcrew2⟩, hle,
          fun c hm hp => hnonpast c hm (fun hpu => hp ((hpast_eq htr c).mpr hpu)),
          fun c hm hp => (hhalts c hm ((hpast_eq htr c).mp hp)).rest (fun _ => hnear c hm)⟩, ?_⟩
        have hif1 : (if isAct e then (1 : Nat) else 0) = 1 := by rw [isAct_true hd]; rfl
        show 2 * (G.crew.map fun c => nn c + (if G.Past (v, tr2') c then 0 else 1)).sum + G.idle v.ref +
            (if isAct e then 1 else 0) ≤
            2 * (G.crew.map fun c => nn c + (if G.Past (u, tr) c then 0 else 1)).sum + G.idle u.ref
        rw [hif1, hsum_eq htr]
        exact Nat.add_le_add_left (Nat.succ_le_of_lt hidle) _
      · have hacts : Acts code hw u i (shown u.ref (u.ctl d) r i d) v d :=
          ⟨dd, tl, r, rd, hexec, href, rfl, hwait⟩
        have hahead : G.Past (u, tr) d → Ahead code decl hw d .many v u := fun _ =>
          ⟨0, [], u, i, _, .refl u, hendu, hinstr, hacts⟩
        have hstartedv : ∀ c, v.ref.started c = true ↔ u.ref.started c = true ∨
            c ∈ startsOf (shown u.ref ((u.ctl d).atJoin code) r i d) := fun c => by
          rw [href]; exact exec_started hexec c
        have hpersist : ∀ c, G.Past (u, tr) c → G.Past (v, tr2') c := by
          intro c hc
          refine ⟨(hstartedv c).mpr (.inl hc.1), ?_⟩; rcases hstep2 with ⟨h1, _, _, _⟩ |
            ⟨d', i', ev, _, _, _, _, htru, hex2⟩
          · rw [h1]
            exact hc.2
          · obtain ⟨r2, a2, e2', y2, z2, rd2, heq2, _⟩ := hex2
            have hdd : d' = d := by
              have h9 := heq2.symm.trans heq0
              cases h9
              rfl
            subst d'
            intro hg
            apply hc.2
            by_cases hcd : d = c
            · subst hcd
              refine ⟨hg.1, ?_⟩
              have h1 : tr2' d = tr d ++ ev := by rw [htru]; exact upd_self ..
              have h2 : tr d ++ ev = [] := h1.symm.trans hg.2
              exact (List.append_eq_nil_iff.mp h2).1
            · have h1 : tr2' c = tr c := by rw [htru, upd, if_neg (fun h => hcd h.symm)]
              exact ⟨hg.1, h1.symm.trans hg.2⟩
        have hpastvd : ¬ G.Past (u, tr) d → G.Past (v, tr2') d := by
          intro hnu
          have hgateu : G.AtGate tr d := by by_contra hg; exact hnu ⟨hstartu, hg⟩
          refine ⟨(hstartedv d).mpr (.inl hstartu), ?_⟩; rcases hstep2 with ⟨h1, _, _, hpc⟩ |
            ⟨d', i', ev, _, _, hinstr', hacts', htru, hex2⟩
          · exfalso
            obtain ⟨nk, hg⟩ := hcrew.at_gate hG.ok hstartu hgateu
            rw [hg] at hinstr
            cases hinstr
            generalize hl : v.ctl d = lctl at hexec
            cases hexec with
            | lock lk rank h1 h2 =>
              have h3 := hpc d
              rw [hl] at h3
              exact Nat.succ_ne_self _ h3
            | lockWait lk rank h => exact hwait trivial
          · obtain ⟨r2, a2, e2', y2, z2, rd2, heq2, _⟩ := hex2
            have hdd : d' = d := by
              have h9 := heq2.symm.trans heq0
              cases h9
              rfl
            subst d'
            obtain ⟨_, _, _, _, _, _, hready⟩ := hcrew.ready hG.ok hG.calm hstartu hinstr' hacts'
            have hevne : ev ≠ [] := (hready hgateu).2
            intro hg
            have h1 : tr2' d = tr d ++ ev := by rw [htru]; exact upd_self ..
            have h2 : tr d ++ ev = [] := h1.symm.trans hg.2
            exact hevne (List.append_eq_nil_iff.mp h2).2
        have hnb : ∀ c, ∃ n, c ∈ G.crew → G.Past (v, tr2') c → n ≤ Kfun c ∧
            HaltsIn code decl hw c .many n v := by
          intro c; by_cases hm : c ∈ G.crew
          · by_cases hp : G.Past (v, tr2') c
            · obtain ⟨n, h1, h2⟩ := past_bound ⟨_, hcrew2⟩ hm hp
              exact ⟨n, fun _ _ => ⟨h1, h2⟩⟩
            · exact ⟨0, fun _ h => absurd h hp⟩
          · exact ⟨0, fun h => absurd h hm⟩
        choose nb hnb using hnb
        have htrans : ∀ c, ∃ m, c ∈ G.crew → G.Past (u, tr) c → m ≤ nn c ∧
            HaltsIn code decl hw c .many m v := by
          intro c; by_cases hm : c ∈ G.crew
          · by_cases hpu : G.Past (u, tr) c
            · obtain ⟨_, n2, ev2, hwalk2⟩ := hcrew.hop hG.ok hG.calm hs hn hpu.1 hpu.2
              obtain ⟨a, _, ha⟩ := (hhalts c hm hpu).of_walk hwalk2
              exact ⟨nn c - a, fun _ _ => ⟨Nat.sub_le _ _, ha⟩⟩
            · exact ⟨nn c, fun _ h => absurd h hpu⟩
          · exact ⟨0, fun h => absurd h hm⟩
        choose mv hmv using htrans
        have hterm : ∀ c ∈ G.crew, ((if G.Past (v, tr2') c ∧ ¬ G.Past (u, tr) c then nb c
            else if c = d ∧ G.Past (u, tr) c then nn c - 1 else if G.Past (u, tr) c then mv c else nn c) +
            (if G.Past (v, tr2') c then 0 else 1)) + (if c = d then 1 else 0) ≤
            nn c + (if G.Past (u, tr) c then 0 else 1) := by
          intro c hm
          by_cases hcd : d = c
          · subst hcd
            by_cases hpu : G.Past (u, tr) d
            · have hpos : 0 < nn d := Nat.pos_of_ne_zero fun h0 => by
                have hh := hhalts d hm hpu
                rw [h0] at hh
                exact hh v (hahead hpu)
              rw [if_neg (fun h => h.2 hpu), if_pos ⟨rfl, hpu⟩, if_pos (hpersist d hpu), if_pos hpu, if_pos rfl]
              exact (Nat.sub_add_cancel hpos).le
            · have h1 := (hnb d hm (hpastvd hpu)).1
              have h2 := hnonpast d hm hpu
              rw [if_pos ⟨hpastvd hpu, hpu⟩, if_pos (hpastvd hpu), if_neg hpu, if_pos rfl]
              exact (Nat.succ_le_succ h1).trans_eq (congrArg (· + 1) h2.symm)
          · by_cases hpu : G.Past (u, tr) c
            · have h1 := (hmv c hm hpu).1
              rw [if_neg (fun h => h.2 hpu), if_neg (fun h => hcd h.1.symm), if_pos hpu, if_pos (hpersist c hpu),
                if_pos hpu, if_neg (fun h => hcd h.symm)]
              exact h1
            · by_cases hpv : G.Past (v, tr2') c
              · have h1 := (hnb c hm hpv).1
                have h2 := hnonpast c hm hpu
                rw [if_pos ⟨hpv, hpu⟩, if_pos hpv, if_neg hpu, if_neg (fun h => hcd h.symm)]
                exact (h1.trans_eq h2.symm).trans (Nat.le_succ _)
              · rw [if_neg (fun h => hpv h.1), if_neg (fun h => hpu h.2), if_neg (fun h => hpu h),
                  if_neg hpv, if_neg hpu, if_neg (fun h => hcd h.symm)]
        have hsum := crewSum_le hterm
        rw [crewSum_add] at hsum
        have hidleterm : ∀ c ∈ G.crew, (if ∀ l, v.ref.ticket c l = none then 1 else 0) ≤
            (if ∀ l, u.ref.ticket c l = none then 1 else 0) + (if c = d then 1 else 0) := by
          intro c hm
          by_cases hcd : d = c
          · subst hcd
            rw [if_pos rfl]; split <;> first | exact Nat.zero_le _ | exact Nat.succ_le_succ (Nat.zero_le _)
          · have hrow : ∀ l, v.ref.ticket c l = u.ref.ticket c l := fun l => by
              rw [href]; exact ticket_other (fun h => hcd h.symm) hexec l
            rw [if_neg (fun h : c = d => hcd h.symm)]
            have hfun : v.ref.ticket c = u.ref.ticket c := funext hrow
            rw [hfun]
            exact Nat.le_add_right _ _
        have hidle := crewSum_le hidleterm
        rw [crewSum_add] at hidle
        have hidle2 : G.idle v.ref ≤ G.idle u.ref + (G.crew.map fun c => if c = d then 1 else 0).sum := hidle
        have hcount : 1 ≤ (G.crew.map fun c => if c = d then 1 else 0).sum := crewSum_one_le hmem
        have hif1 : (if isAct e then (1 : Nat) else 0) = 1 := by rw [isAct_true hd]; rfl
        refine ⟨tr2', fun c => if G.Past (v, tr2') c ∧ ¬ G.Past (u, tr) c then nb c
          else if c = d ∧ G.Past (u, tr) c then nn c - 1 else if G.Past (u, tr) c then mv c else nn c,
          ⟨⟨seeA', halive'⟩, ⟨_, hcrew2⟩, ?_, ?_, ?_⟩, ?_⟩
        · intro c hm
          show (if G.Past (v, tr2') c ∧ ¬ G.Past (u, tr) c then nb c
            else if c = d ∧ G.Past (u, tr) c then nn c - 1 else if G.Past (u, tr) c then mv c else nn c) ≤ Kfun c
          by_cases hnew : G.Past (v, tr2') c ∧ ¬ G.Past (u, tr) c
          · rw [if_pos hnew]; exact (hnb c hm hnew.1).1
          · rw [if_neg hnew]
            by_cases hcdp : c = d ∧ G.Past (u, tr) c
            · rw [if_pos hcdp]
              exact Nat.le_trans (Nat.sub_le _ _) (hle c hm)
            · rw [if_neg hcdp]
              by_cases hpu : G.Past (u, tr) c
              · rw [if_pos hpu]
                exact Nat.le_trans (hmv c hm hpu).1 (hle c hm)
              · rw [if_neg hpu]; exact hle c hm
        · intro c hm hpv
          show (if G.Past (v, tr2') c ∧ ¬ G.Past (u, tr) c then nb c
            else if c = d ∧ G.Past (u, tr) c then nn c - 1 else if G.Past (u, tr) c then mv c else nn c) = Kfun c
          rw [if_neg (fun h => hpv h.1), if_neg (fun h => hpv (hpersist c h.2)),
            if_neg (fun hpu => hpv (hpersist c hpu))]
          exact hnonpast c hm (fun hpu => hpv (hpersist c hpu))
        · intro c hm hpv
          show HaltsIn code decl hw c .many (if G.Past (v, tr2') c ∧ ¬ G.Past (u, tr) c then nb c
            else if c = d ∧ G.Past (u, tr) c then nn c - 1 else if G.Past (u, tr) c then mv c else nn c) v
          by_cases hnew : G.Past (v, tr2') c ∧ ¬ G.Past (u, tr) c
          · rw [if_pos hnew]; exact (hnb c hm hpv).2
          · rw [if_neg hnew]
            by_cases hcdp : c = d ∧ G.Past (u, tr) c
            · obtain ⟨rfl, hpu⟩ := hcdp
              rw [if_pos ⟨rfl, hpu⟩]
              exact (hhalts c hm hpu).pred (hahead hpu)
            · rw [if_neg hcdp]
              by_cases hpu : G.Past (u, tr) c
              · rw [if_pos hpu]
                exact (hmv c hm hpu).2
              · exact absurd ⟨hpv, hpu⟩ hnew
        · show 2 * (G.crew.map fun c => (if G.Past (v, tr2') c ∧ ¬ G.Past (u, tr) c then nb c
              else if c = d ∧ G.Past (u, tr) c then nn c - 1 else if G.Past (u, tr) c then mv c else nn c) +
              (if G.Past (v, tr2') c then 0 else 1)).sum + G.idle v.ref +
              (if isAct e then 1 else 0) ≤
              2 * (G.crew.map fun c => nn c + (if G.Past (u, tr) c then 0 else 1)).sum + G.idle u.ref
          rw [hif1]
          generalize hS1 : (G.crew.map fun c => (if G.Past (v, tr2') c ∧ ¬ G.Past (u, tr) c then nb c
              else if c = d ∧ G.Past (u, tr) c then nn c - 1 else if G.Past (u, tr) c then mv c else nn c) +
              (if G.Past (v, tr2') c then 0 else 1)).sum = S1
          generalize hS2 : (G.crew.map fun c => nn c + (if G.Past (u, tr) c then 0 else 1)).sum = S2
          generalize hC1 : (G.crew.map fun c => if c = d then 1 else 0).sum = C1
          rw [hS1, hS2, hC1] at hsum
          rw [hC1] at hidle2 hcount
          exact calc 2 * S1 + G.idle v.ref + 1 ≤ 2 * S1 + (G.idle u.ref + C1) + 1 :=
                Nat.add_le_add_right (Nat.add_le_add_left hidle2 _) _
            _ = (2 * S1 + C1 + 1) + G.idle u.ref := by
                rw [Nat.add_right_comm (2 * S1) (G.idle u.ref + C1) 1,
                  Nat.add_assoc (2 * S1) 1 (G.idle u.ref + C1), Nat.add_comm (G.idle u.ref) C1,
                  ← Nat.add_assoc 1 C1 (G.idle u.ref), Nat.add_comm 1 C1,
                  ← Nat.add_assoc (2 * S1) (C1 + 1) (G.idle u.ref), ← Nat.add_assoc (2 * S1) C1 1]
            _ ≤ (2 * S1 + (C1 + C1)) + G.idle u.ref :=
                Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_left hcount C1) _) _
            _ = 2 * (S1 + C1) + G.idle u.ref := by
                rw [Nat.two_mul (S1 + C1), Nat.two_mul S1, Nat.add_add_add_comm]
            _ ≤ 2 * S2 + G.idle u.ref := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hsum) _
    · have hN : ∀ d, ¬ ActOf e d := fun d hd => hActEx ⟨d, hd⟩
      have htr : tr2' = tr := by
        rcases hstep2 with ⟨h1, _, _, _⟩ | ⟨d', i', ev, _, _, _, _, _, hex2⟩
        · exact h1
        · obtain ⟨r2, a2, e2', y2, z2, rd2, heq2, _⟩ := hex2
          exact absurd ⟨r2, a2, e2', y2, z2, rd2, heq2⟩ (hN d')
      have htick : v.ref.ticket = u.ref.ticket := still_ticket hG.calm hs hn hN
      have hnear : ∀ c ∈ G.crew, Near decl hw (fun _ => False) u v c .many ∧
          (v.ctl c).pc = (u.ctl c).pc := by
        intro c hm
        rcases step_split hG.calm hs hn with ⟨h1, h2, _, _, _, _, _⟩ |
          ⟨me, _, r2, a2, e2', cell2, y2, rd2, heq2, _⟩
        · exact ⟨h1 c .many (hG.ok.inside c hm) hcrew.world, (h2 c).elim (congrArg Ctl.pc) And.left⟩
        · exact absurd ⟨r2, a2, e2', cell2, y2, rd2, heq2⟩ (hN me)
      refine ⟨tr2', nn, ⟨⟨seeA', halive'⟩, ⟨_, hcrew2⟩, hle,
        fun c hm hp => hnonpast c hm (fun hpu => hp ((hpast_eq htr c).mpr hpu)),
        fun c hm hp => (hhalts c hm ((hpast_eq htr c).mp hp)).rest (fun _ => hnear c hm)⟩, ?_⟩
      have hif0 : (if isAct e then (1 : Nat) else 0) = 0 := by rw [isAct_false hN]; rfl
      have hidle : G.idle v.ref = G.idle u.ref := by rw [Rig.idle, Rig.idle, htick]
      show 2 * (G.crew.map fun c => nn c + (if G.Past (v, tr2') c then 0 else 1)).sum + G.idle v.ref +
          (if isAct e then 1 else 0) ≤
          2 * (G.crew.map fun c => nn c + (if G.Past (u, tr) c then 0 else 1)).sum + G.idle u.ref
      rw [hif0, hsum_eq htr, hidle]
      exact Nat.le_refl _
  have aux : ∀ {w : CSys} {u v : CSys} {es : List (Option CEv)},
      ReachesBy (CStep code decl hw) u es v →
      ∀ {x : CSys × (Ctx → List Exchange)} {nn : Ctx → Nat}, x.1 = u →
      CrewInv G code decl hw Kfun w x nn → (∀ e ∈ es, ¬ Crash e) →
      es.countP isAct ≤ potCrew G x nn := by
    intro w u v es hr
    induction hr with
    | refl => intro x nn _ _ _; exact Nat.zero_le _
    | cons e hs htail ih =>
      intro x nn hx hinv hnc
      obtain ⟨u1, tr⟩ := x
      subst hx
      obtain ⟨tr', nn', hinv', hpot⟩ := step_case hinv hs (hnc e List.mem_cons_self)
      have htail2 := ih rfl hinv' (fun e he => hnc e (List.mem_cons_of_mem _ he))
      rw [List.countP_cons]
      by_cases hact : isAct e = true
      · rw [if_pos hact] at hpot ⊢
        exact (Nat.add_le_add_right htail2 1).trans hpot
      · rw [if_neg hact] at hpot ⊢
        exact htail2.trans hpot
  refine ⟨2 * (G.crew.map fun c => Kfun c + 1).sum + G.crew.length, ?_⟩
  intro see u v es halive hr hncrash
  obtain ⟨w, tr0, hcrew0, _⟩ := halive.seg
  have hruns0 : G.Runs code decl hw w (u, tr0) := ⟨see, hcrew0⟩
  have hnb : ∀ c, ∃ n, c ∈ G.crew → G.Past (u, tr0) c → n ≤ Kfun c ∧
      HaltsIn code decl hw c .many n u := by
    intro c
    by_cases hm : c ∈ G.crew
    · by_cases hp : G.Past (u, tr0) c
      · obtain ⟨n, h1, h2⟩ := past_bound hruns0 hm hp
        exact ⟨n, fun _ _ => ⟨h1, h2⟩⟩
      · exact ⟨0, fun _ h => absurd h hp⟩
    · exact ⟨0, fun h => absurd h hm⟩
  choose nb0 hnb0 using hnb
  have hinv0 : CrewInv G code decl hw Kfun w (u, tr0)
      (fun c => if G.Past (u, tr0) c then nb0 c else Kfun c) :=
    ⟨⟨see, halive⟩, hruns0, fun c hm => by
      show (if G.Past (u, tr0) c then nb0 c else Kfun c) ≤ Kfun c
      by_cases hp : G.Past (u, tr0) c
      · rw [if_pos hp]; exact (hnb0 c hm hp).1
      · rw [if_neg hp], fun c hm hp => by
      show (if G.Past (u, tr0) c then nb0 c else Kfun c) = Kfun c
      rw [if_neg hp], fun c hm hp => by
      show HaltsIn code decl hw c .many (if G.Past (u, tr0) c then nb0 c else Kfun c) u
      rw [if_pos hp]; exact (hnb0 c hm hp).2⟩
  have hcount := aux hr rfl hinv0 hncrash
  have hsum : (G.crew.map fun c => (if G.Past (u, tr0) c then nb0 c else Kfun c) +
      (if G.Past (u, tr0) c then 0 else 1)).sum ≤ (G.crew.map fun c => Kfun c + 1).sum :=
    crewSum_le fun c hm => by
      by_cases hp : G.Past (u, tr0) c
      · rw [if_pos hp, if_pos hp]
        have h1 := (hnb0 c hm hp).1
        exact h1.trans (Nat.le_succ _)
      · rw [if_neg hp, if_neg hp]
  have hidle : G.idle u.ref ≤ G.crew.length := Rig.idle_le G u.ref
  have hpot : potCrew G (u, tr0) (fun c => if G.Past (u, tr0) c then nb0 c else Kfun c) ≤
      2 * (G.crew.map fun c => Kfun c + 1).sum + G.crew.length := by
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 hsum) hidle
  exact Nat.le_trans hcount hpot
end Gabbro.Core.Lang.M0a
