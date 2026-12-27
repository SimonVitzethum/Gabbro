module

public import Core.Trusted.Proofs.Memory.Litmus.ThreadsA
public import Core.Trusted.Proofs.AB.Inv.Held
public import Core.Trusted.Proofs.AB.Runtime.AllocB

/-
  Confined outside parties of machine A stay away from a cell the program made at address `0` and gave none of them
  (`out_of_reach`): whatever they do in a run whose threads end no cell and pass no handle to them, no step of theirs
  sets that word.
-/

public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.AB Gabbro.Core.Goal

/-- What a thread shows ends no cell, makes at most the first cell at `0`, and passes no handle to a party `o` names. -/
@[expose] def Ev.homebound (o : Ctx → Bool) : Ev → Bool
  | .alloc _ b _ g .. => b == 0 && g == 0
  | .share _ d .. => !o d
  | .allocFresh .. | .grant .. | .free .. | .quarantine .. | .revoke .. | .protect .. | .preempt .. => false
  | _ => true

/-- Hardware that holds every outside party to pages of 512 words, for a program without devices. -/
structure Fenced (decl : Decl) (hw : Hw) (o : Ctx → Bool) : Prop where
  confined : ∀ c, hw.confined c = true
  page : hw.pageWords = 512
  flush : hw.iommuFlushOnRevoke = true
  zeroes : hw.zeroesFresh = true
  signals : hw.noSignals = true
  devices : ∀ c, decl.device c = false
  named : ∀ c, decl.outside c = true → o c = true

/-- The event a thread shows of itself is one of the thread. -/
theorem shown_by {L : List Ev} {n : Nat} {x : Ev} {c : Ctx} (h1 : L[n]? = some x) (h2 : x.inThread c = true)
    (h3 : x.quietTick = false) : x.untimed ∈ threadOf c L := by
  obtain ⟨M, M', hM⟩ := List.append_of_mem (List.mem_of_getElem? h1)
  rw [hM, threadOf_append, threadOf_cons, threadOf_single, if_pos ⟨h2, h3⟩]
  exact List.mem_append_right _ (.head _)

/-- What a step of such a run does to cells and handles. -/
def Homely (decl : Decl) (s : State) : Step → Prop
  | .alloc c b .. => (decl.outside c = false ∧ b = 0 ∧ s.cells 0 = none) ∨
      (decl.outside c = true ∧ b % 512 = 0 ∧ ∀ cell, s.cells b = some cell → cell.state = .freed)
  | .grant c d cap _ _ | .share c d cap _ => (decl.outside c = true ∧ cap ∈ s.held c) ∨ decl.outside d = false
  | .allocFresh .. | .free .. | .quarantine .. | .revoke .. | .protect .. | .preempt .. | .crash | .crashWarm
  | .restore _ => False
  | _ => True

section
variable {code : Code} {decl : Decl} {hw : Hw} {o : Ctx → Bool} {u₀ u : CSys} {es : List (Option CEv)}

theorem homely_of (h : ReachesBy (CStep code decl hw) u₀ es u) (hinv : ForcedEnded u₀.ref) (C : Still hw)
    (F : Fenced decl hw o)
    (T : ∀ c, decl.outside c = false → ∀ x ∈ threadOf c (readRun u₀.ref [] (emitted CEv.emit es)),
      x.homebound o = true) :
    AllSteps u₀.ref (emitted CEv.emit es) (Homely decl) := by
  have O := (reaches_origin h hinv (no_restore h C.restore)).2
  intro n r hr
  have hg := reading_at_step (s₀ := u₀.ref) hr
  have mem := List.mem_of_getElem? hr
  -- an event of a context of the program that its thread shows
  have mine : ∀ {x : Ev}, (readRun u₀.ref [] (emitted CEv.emit es))[n]? = some x → decl.outside r.ctx = false →
      x.inThread r.ctx = true → x.quietTick = false → x.untimed.homebound o = true := fun g1 g2 g3 g4 =>
    T _ g2 _ (shown_by g1 g3 g4)
  have own : ∀ c : Ctx, (!false && (decide (c = c) && !false)) = true := fun c => by rw [decide_eq_true rfl]; rfl
  have G := O n r hr
  cases r with
  | alloc c b sz lb kd pu du ly ex sh =>
    by_cases ho : decl.outside c = true
    · rcases G with ⟨c', _, _, g, g', _⟩ | G | ⟨g, _⟩
      · subst g'
        exact nomatch g.symm.trans ho
      · refine .inr ⟨ho, F.page ▸ G.2.2.2.2.2.2.2.2.2.2.2.1, G.2.2.2.2.2.2.2.2.2.1⟩
      · cases g
    · have ho := Bool.eq_false_iff.mpr ho
      have := mine hg ho (own c) rfl
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp this
      have h1 : b = 0 := beq_iff_eq.mp h1
      subst h1
      refine .inl ⟨ho, rfl, ?_⟩
      have h2 : ((u₀.ref.after ((emitted CEv.emit es).take n)).cells 0).elim 0 (fun cell => cell.gen + 1) = 0 :=
        beq_iff_eq.mp h2
      cases hq : (u₀.ref.after ((emitted CEv.emit es).take n)).cells 0 with
      | none => rfl
      | some cell => rw [hq] at h2; cases h2
  | grant c d cap a sh =>
    by_cases ho : decl.outside c = true
    · rcases G with ⟨c', _, _, g, g', _⟩ | G | ⟨g, _⟩
      · subst g'
        exact nomatch g.symm.trans ho
      · exact .inl ⟨ho, G.2.2.1.1⟩
      · cases g
    · exact nomatch mine hg (Bool.eq_false_iff.mpr ho) (own c) rfl
  | share c d cap sh =>
    by_cases ho : decl.outside c = true
    · rcases G with ⟨c', _, _, g, g', _⟩ | G | ⟨g, _⟩
      · subst g'
        exact nomatch g.symm.trans ho
      · exact .inl ⟨ho, G.2.2.1.1⟩
      · cases g
    · have := mine hg (Bool.eq_false_iff.mpr ho) (own c) rfl
      refine .inr (Bool.eq_false_iff.mpr fun g => ?_)
      have h1 : (!o d) = true := this
      rw [F.named d g] at h1
      cases h1
  | allocFresh c =>
    by_cases ho : decl.outside c = true
    · rcases G with ⟨c', _, _, g, g', _⟩ | G | ⟨g, _⟩
      · subst g'
        exact nomatch g.symm.trans ho
      · exact nomatch F.zeroes.symm.trans G.2.2.2.1
      · cases g
    · exact nomatch mine hg (Bool.eq_false_iff.mpr ho) (own c) rfl
  | preempt c c' sh =>
    by_cases ho : decl.outside c = true
    · rcases G with ⟨c', _, _, g, g', _⟩ | G | ⟨g, _⟩
      · subst g'
        exact nomatch g.symm.trans ho
      · rcases G.2.2.2 with g | g
        · exact nomatch F.signals.symm.trans g.2.1
        · exact nomatch (F.devices c').symm.trans g.1
      · cases g
    · exact nomatch mine hg (Bool.eq_false_iff.mpr ho) (own c) rfl
  | free c | quarantine c | revoke c | protect c =>
    by_cases ho : decl.outside c = true
    · rcases G with ⟨c', _, _, g, g', _⟩ | G | ⟨g, _⟩
      · subst g'
        exact nomatch g.symm.trans ho
      · exact G
      · cases g
    · exact nomatch mine hg (Bool.eq_false_iff.mpr ho) (own c) rfl
  | crash =>
    rcases emitted_from h mem with ⟨_, _, _, _, _, _, _, hx, _⟩ | ⟨_, g⟩ | ⟨_, _, g⟩ | g
    · cases hx
    · rcases g with g | g
      · exact nomatch C.crashes.symm.trans g
      · exact nomatch C.stable.symm.trans g
    · cases g
    · exact g.1 0 trivial
  | crashWarm =>
    rcases emitted_from h mem with ⟨_, _, _, _, _, _, _, hx, _⟩ | ⟨_, g⟩ | ⟨_, _, g⟩ | g
    · cases hx
    · exact nomatch C.reset.symm.trans g.2
    · cases g
    · exact g.1 0 trivial
  | restore snap => exact no_restore h C.restore snap mem
  | _ => trivial

/-- **No outside party sets the word at `0`** in a run in which a context of the program made the first cell there. -/
theorem out_of_reach (h : ReachesBy (CStep code decl hw) u₀ es u) (hinv : ForcedEnded u₀.ref) (C : Still hw)
    (F : Fenced decl hw o) (h0 : ∀ c, u₀.ref.held c = [])
    (T : ∀ c, decl.outside c = false → ∀ x ∈ threadOf c (readRun u₀.ref [] (emitted CEv.emit es)),
      x.homebound o = true)
    {a : Nat} {c₀ sz ow lb pu du sh : Nat} {kd : CellKind} {ly : Nat → Option (Nat × Nat)}
    (ha : (readRun u₀.ref [] (emitted CEv.emit es))[a]? = some (.alloc c₀ 0 sz 0 ow lb kd pu du ly sh))
    (hc₀ : decl.outside c₀ = false) {n : Nat} {r : Step} (hr : (emitted CEv.emit es)[n]? = some r)
    (ho : decl.outside r.ctx = true) : ¬ r.sets 0 := by
  have H := homely_of h hinv C F T
  have O := (reaches_origin h hinv (no_restore h C.restore)).2
  obtain ⟨hal, ⟨lb', kd', ly', ex', sh', hra⟩, hgen, ⟨cell₀, hcell, -, -, hlive⟩⟩ := reading_alloc ha
  have hra : (emitted CEv.emit es)[a]? = some _ :=
    (List.getElem?_eq_getElem hal).trans (congrArg some hra)
  have hnone : (u₀.ref.after ((emitted CEv.emit es).take a)).cells 0 = none := by
    cases hq : (u₀.ref.after ((emitted CEv.emit es).take a)).cells 0 with
    | none => rfl
    | some cell => rw [hq] at hgen; cases hgen
  have after : ∀ {n : Nat} {r}, (emitted CEv.emit es)[n]? = some r → u₀.ref.after ((emitted CEv.emit es).take (n + 1)) =
      r.apply (u₀.ref.after ((emitted CEv.emit es).take n)) := fun h => Litmus.after_next h
  -- the cell stays in use
  have live : ∀ m, a + 1 + m ≤ (emitted CEv.emit es).length →
      ∃ cell, (u₀.ref.after ((emitted CEv.emit es).take (a + 1 + m))).cells 0 = some cell ∧ cell.state ≠ .freed := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨cell₀, hcell, hlive⟩
    | succ m ih =>
      intro hm
      obtain ⟨cell, h1, h2⟩ := ih (by omega)
      have hs := List.getElem?_eq_getElem (show a + 1 + m < (emitted CEv.emit es).length by omega)
      rw [← Nat.add_assoc, after hs]
      have g := H _ _ hs
      cases hq : (emitted CEv.emit es)[a + 1 + m] with
      | alloc c b sz lb kd pu du ly ex sh =>
        rw [hq] at g
        rw [apply_alloc_cells, if_neg]
        · exact ⟨cell, h1, h2⟩
        · rintro rfl
          rcases g with ⟨_, _, g⟩ | ⟨_, _, g⟩
          · cases h1.symm.trans g
          · exact h2 (g _ h1)
      | allocFresh | free | quarantine | revoke | protect | preempt | crash | crashWarm | restore =>
        rw [hq] at g
        exact g.elim
      | _ => exact ⟨cell, h1, h2⟩
  -- no outside party makes a cell at `0`
  have base : ∀ {m : Nat} {c b sz lb kd pu du ly ex sh}, (emitted CEv.emit es)[m]? = 
      some (Step.alloc c b sz lb kd pu du ly ex sh) →
      decl.outside c = true → 512 ≤ b := by
    intro m c b sz lb kd pu du ly ex sh hm hc
    rcases H _ _ hm with ⟨g, _⟩ | ⟨_, g, g'⟩
    · exact nomatch g.symm.trans hc
    by_cases hb : b = 0
    · subst hb
      have hml := (List.getElem?_eq_some_iff.mp hm).1
      rcases Nat.lt_trichotomy m a with h1 | rfl | h1
      · have h2 : GenAtLeast 0 0 (u₀.ref.after ((emitted CEv.emit es).take (m + 1))) := by
          unfold GenAtLeast
          rw [after hm, apply_alloc_cells, if_pos rfl]
          exact ⟨_, rfl, Nat.zero_le _⟩
        obtain ⟨cell, h3, _⟩ := after_take_mono (Q := GenAtLeast 0 0) (fun s r hr h => apply_genAtLeast s r hr h) u₀.ref
          (emitted CEv.emit es) (no_restore h C.restore) h1 h2
        cases h3.symm.trans hnone
      · cases hm.symm.trans hra
        exact nomatch hc₀.symm.trans hc
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h1
        obtain ⟨cell, h2, h3⟩ := live k (by omega)
        rw [Nat.add_right_comm] at h2
        exact absurd (g' _ h2) h3
    · exact Nat.le_of_not_lt fun h => hb ((Nat.mod_eq_of_lt h).symm.trans g)
  -- what an outside party holds lies on later pages
  have far : ∀ m, m ≤ (emitted CEv.emit es).length → ∀ c cap, decl.outside c = true →
      cap ∈ (u₀.ref.after ((emitted CEv.emit es).take m)).held c → 512 ≤ cap.loc := by
    intro m
    induction m with
    | zero =>
      intro _ c cap _ hcap
      rw [show u₀.ref.after ((emitted CEv.emit es).take 0) = u₀.ref from rfl, h0] at hcap
      cases hcap
    | succ m ih =>
      intro hm c cap hc hcap
      have hs := List.getElem?_eq_getElem (show m < (emitted CEv.emit es).length by omega)
      rw [after hs] at hcap
      rcases held_sub _ _ (fun snap g => no_restore h C.restore snap (g ▸ List.mem_of_getElem? hs)) c cap
        hcap with g | g
      · exact ih (by omega) c cap hc g
      · have g' := H _ _ hs
        cases hq : (emitted CEv.emit es)[m] with
        | alloc =>
          rw [hq] at g hs
          obtain ⟨rfl, rfl⟩ := g
          exact base hs hc
        | grant | share =>
          rw [hq] at g g'
          obtain ⟨rfl, rfl⟩ := g
          rcases g' with ⟨g1, g2⟩ | g1
          · exact ih (by omega) _ _ g1 g2
          · exact nomatch g1.symm.trans hc
        | allocFresh | protect | preempt =>
          rw [hq] at g'
          exact g'.elim
        | _ =>
          rw [hq] at g
          exact g.elim
  have hnl := (List.getElem?_eq_some_iff.mp hr).1
  have page : ∀ {b sz l : Nat}, 512 ≤ b → OnPages hw b sz l → l ≠ 0 := by
    rintro b sz l hb ⟨g, _⟩ rfl
    rw [F.page] at g
    have : 1 ≤ b / 512 := Nat.div_pos hb (Nat.succ_pos _)
    exact Nat.not_succ_le_zero 511 (Nat.le_trans (Nat.mul_le_mul_right 512 this) g)
  have G := O n r hr
  have hG : OutsideStep decl hw hw.confined hw.faults hw.crashes (u₀.ref.after ((emitted CEv.emit es).take n)) r ∨
      r.isTime = true := by
    rcases G with ⟨c', _, _, g, g', _⟩ | G | ⟨g, _⟩
    · rw [← g'] at g
      exact nomatch g.symm.trans ho
    · exact .inl G
    · exact .inr g
  intro hs
  cases r with
  | access c cap ev a' d =>
    rcases hG with G | G
    · have hstale : ¬ StaleReach hw (u₀.ref.after ((emitted CEv.emit es).take n)) c cap ev := by
        rintro ⟨g | ⟨_, ⟨x, g1, g2, _⟩, _⟩, sz, _, g3, _⟩
        · exact nomatch F.flush.symm.trans g
        · exact page (g2 ▸ far n (Nat.le_of_lt hnl) c x ho g1) g3 hs.2
      rcases G.2.2.1 (F.confined c) with ⟨g1, _, ⟨_, _, _, _, _, g3, _⟩ | g⟩ | ⟨_, g⟩
      · exact page (far n (Nat.le_of_lt hnl) c cap ho g1) g3 hs.2
      · exact hstale g
      · exact hstale g
    · cases G
  | alloc c b =>
    have h1 := base hr ho
    exact absurd hs.1 (Nat.not_le.mpr (Nat.lt_of_lt_of_le (Nat.succ_pos 511) h1))
  | allocFresh | crash | crashWarm | restore => exact (H _ _ hr).elim
  | fault =>
    rcases hG with G | G
    · rcases G.1 with g | g
      · exact nomatch C.faults.symm.trans g
      · exact nomatch C.stable.symm.trans g
    · cases G
  | undWrite =>
    rcases hG with G | G
    · rcases G.1 with g | g
      · exact nomatch C.declared.symm.trans g
      · exact nomatch C.quiet.symm.trans g.1
    · cases G
  | drainDev | drainDevTo =>
    rcases hG with G | G
    · exact nomatch C.coherent.symm.trans G.1
    · cases G
  | resetDev =>
    rcases hG with G | G
    · exact nomatch C.reset.symm.trans G.1
    · cases G
  | erase =>
    rcases hG with G | G
    · exact G
    · cases G
  | _ => exact hs
end

end Gabbro.Core.Axiomatic
