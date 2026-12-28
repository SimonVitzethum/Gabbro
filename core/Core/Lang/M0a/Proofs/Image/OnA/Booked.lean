module

public import Core.Lang.M0a.Proofs.A.Rig
public import Core.Lang.M0a.Proofs.Crew.Alive
public import Core.Lang.M0a.Proofs.Image.Forward.Books
public import Core.Trusted.Proofs.Code.Time
public import Core.Trusted.Proofs.Memory.Sees

/-
  What a run of machine A of an accepted text says of memory (`prog_booked`), and what the parties outside see of it:
  nothing (`prog_sees`), as the text shares no memory with them, and on machine S no step of theirs is there
  (`sees_own`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

variable {p : Prog}

namespace OnS

/-- Whatever the memory that lasts holds, a start of a program that declares none is admissible. -/
theorem at_admissible (dom : Ctx → Domain) (w : Loc → Nat) : AdmissibleStart (State.at dom none w) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

section start

variable {code : Code} {decl : Decl} {h : Hw} {dom : Ctx → Domain}

theorem startA_begins (hm : decl.outside 0 = false) (w : Loc → Nat) : Begins code decl h (startA code dom w) :=
  ⟨.empty hm (fun _ => rfl) rfl (fun _ => rfl) (fun _ => rfl) rfl rfl fun _ => rfl, fun _ => rfl,
    fun _ _ _ h => (by cases h.1), rfl, fun _ => .inr rfl, fun _ => rfl, fun _ _ _ h => by cases h.1⟩

theorem startA_free (hm : decl.outside 0 = false) (w : Loc → Nat) : Tidy decl.outside (startA code dom w).ref ∧
    (startA code dom w).ref.dom = dom ∧ Unlocked (startA code dom w).ref ∧
      (∀ l, (startA code dom w).ref.lockRank l = none) ∧ (∀ c, (startA code dom w).ref.held c = []) ∧
        (startA code dom w).ref.serving = (startA code dom w).ref.nextTicket :=
  ⟨free_tidy hm (at_admissible _ w) rfl, rfl, unlocked_empty (fun _ => rfl) (fun _ _ => rfl) fun _ => rfl, fun _ => rfl,
    fun _ => rfl, rfl⟩

end start

namespace Forward

/-- What holds of the state of A after a run. -/
theorem books_run {code : Code} {decl : Decl} {hw : Hw} {u₀ : CSys} (hc : Calm decl hw)
    (hf : ∀ pc i, code.instr pc = some i → TeamForm i) (h0 : Booked decl [] u₀.ref) {es : List (Option CEv)}
    (hw' : ∀ es₁ es₂ u, es = es₁ ++ es₂ → ReachesBy (CStep code decl hw) u₀ es₁ u →
      ∀ c, u.ref.started c = true → c < 2 ^ 64)
    (hg : ∀ c d cap a shp, Step.grant c d cap a shp ∈ emitted CEv.emit es →
      decl.outside c = false ∧ decl.outside d = false)
    (hs : ∀ c d cap shp, Step.share c d cap shp ∈ emitted CEv.emit es →
      decl.outside c = false ∧ decl.outside d = false) :
    ∀ u, ReachesBy (CStep code decl hw) u₀ es u → Booked decl (emitted CEv.emit es) u.ref := by
  induction es using snoc_ind with
  | nil =>
    intro u h
    cases h
    exact h0
  | snoc es e ih =>
    intro v hv
    have he : emitted CEv.emit (es ++ [e]) = emitted CEv.emit es ++ CEv.emit e := by
      rw [emitted_append]
      exact congrArg _ (List.append_nil _)
    rw [he] at hg hs ⊢
    obtain ⟨u, hu, h1⟩ := reaches_snoc hv
    exact event_booked hc hf (hw' es [e] u rfl hu) (ih (fun es₁ es₂ u h => hw' es₁ (es₂ ++ [e]) u (by
      rw [h, List.append_assoc])) (fun c d cap a shp hm => hg c d cap a shp (List.mem_append_left _ hm))
        (fun c d cap shp hm => hs c d cap shp (List.mem_append_left _ hm)) u hu) h1
      (fun c d cap a shp hm => hg c d cap a shp (List.mem_append_right _ hm))
      fun c d cap shp hm => hs c d cap shp (List.mem_append_right _ hm)

/-- The machine has a number for each context of a program. -/
theorem context_small (hp : p.Ok) {c : Ctx} (hc : c ∈ p.contexts) : c < 2 ^ 64 := by
  have h1 : textLimit < 2 ^ 64 := by
    rw [textLimit]
    exact Nat.le_of_ble_eq_true rfl
  refine Nat.lt_of_le_of_lt ?_ h1
  have h2 := hp.parts_short
  rcases p.mem_contexts.mp hc with rfl | ⟨i, b, hb, rfl⟩
  · exact Nat.zero_le _
  · have h3 := (List.getElem?_eq_some_iff.mp hb).1
    rw [Prog.firstStarted]
    omega

/-- **What a run of a program says of memory**, where no outside party passes any on. -/
theorem prog_booked (hp : p.Ok) {h : Hw} {w : Loc → Nat} {es : List (Option CEv)} {u : CSys} (hsel : Selected p.text h)
    (hrun : ReachesBy (CStep (elaborateText p.text) (Decl.ofText p.text) h)
      (startA (elaborateText p.text) (domainsOfText p.text) w) es u)
    (hg : ∀ c d cap a shp, (Decl.ofText p.text).outside c = true → Step.grant c d cap a shp ∉ emitted CEv.emit es)
    (hs : ∀ c d cap shp, (Decl.ofText p.text).outside c = true → Step.share c d cap shp ∉ emitted CEv.emit es) :
    Booked (Decl.ofText p.text) (emitted CEv.emit es) u.ref ∧
      u.ref.dom = domainsOfText p.text := by
  have hG := hp.rig hsel
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := startA_free (code := elaborateText p.text) (dom := domainsOfText p.text)
    hp.meek.main w
  have h0 := hp.starts_rig hsel (startA_begins hp.meek.main w) h1 h2 h3 h4 h5 h6
  obtain ⟨⟨_, g1⟩, _, g2, _⟩ := Rig.Alive.run hG hrun h0
  refine ⟨books_run hG.calm (fun _ _ => hG.ok.form) (.start (fun _ => rfl) (fun _ => rfl) rfl)
    (fun es₁ es₂ v _ hv c hc => ?_) (fun c d cap a shp hm => ?_) (fun c d cap shp hm => ?_) u hrun,
    g1.dom.trans p.rig_dom⟩
  · obtain ⟨⟨_, k1⟩, _⟩ := Rig.Alive.run hG hv h0
    obtain ⟨_, _, k2, _⟩ := k1.seg
    exact context_small hp (k2.member c hc)
  · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hm
    obtain ⟨_, _, _, k1 | ⟨k1, _, k2, _⟩⟩ := g2 k _ hk
    · exact absurd hm (hg c d cap a shp k1.1)
    · exact ⟨k1, by rw [k2]; exact hp.meek.main⟩
  · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hm
    obtain ⟨_, _, k1 | ⟨k1, k2, _⟩⟩ := g2 k _ hk
    · exact absurd hm (hs c d cap shp k1.1)
    · exact ⟨by rw [k1]; exact hp.meek.main, k2⟩

/-- A handle that is passed on in a run without outside parties that do so is passed on by a context of the program. -/
theorem passed_inside {code : Code} {decl : Decl} {hw : Hw} {es : List (Option CEv)} {u v : CSys}
    (h : ReachesBy (CStep code decl hw) u es v) (hc : ∀ e ∈ es, isAlien e = false) :
    ∀ x ∈ emitted CEv.emit es, (∃ c d cap a shp, x = .grant c d cap a shp) ∨ (∃ c d cap shp, x = .share c d cap shp) →
      decl.outside x.ctx = false := by
  induction h with
  | refl => exact fun x hx => absurd hx List.not_mem_nil
  | @cons s t u e es hs _ ih =>
    intro x hx hp
    rcases List.mem_append.mp (show x ∈ CEv.emit e ++ emitted CEv.emit es from hx) with hx | hx
    · have h0 := hc e (.head _)
      cases hs with
      | act _ h2 _ _ _ h6 =>
        rcases List.mem_append.mp hx with hx | hx
        · cases Option.mem_toList.mp hx
          rw [(exec_ctx h6).1]
          exact h2
        · rcases List.mem_cons.mp hx with rfl | hx
          · rcases hp with ⟨_, _, _, _, _, hp⟩ | ⟨_, _, _, _, hp⟩ <;> cases hp
          · cases List.mem_singleton.mp hx
            rcases hp with ⟨_, _, _, _, _, hp⟩ | ⟨_, _, _, _, hp⟩ <;> cases hp
      | env =>
        cases List.mem_singleton.mp hx
        rcases hp with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> cases h0
      | _ =>
        cases List.mem_singleton.mp hx
        rcases hp with ⟨_, _, _, _, _, hp⟩ | ⟨_, _, _, _, hp⟩ <;> cases hp
    · exact ih (fun e he => hc e (.tail _ he)) x hx hp

/-- **No party sees memory in a run of a program** in which none passes a handle on. -/
theorem prog_sees (hp : p.Ok) {h : Hw} {w : Loc → Nat} {es : List (Option CEv)} {u : CSys} (hsel : Selected p.text h)
    (hrun : ReachesBy (CStep (elaborateText p.text) (Decl.ofText p.text) h)
      (startA (elaborateText p.text) (domainsOfText p.text) w) es u) (hc : ∀ e ∈ es, isAlien e = false) {c : Ctx}
    (ho : (Decl.ofText p.text).outside c = true) (init : State) : aPartySees init (emitted CEv.emit es) c = [] := by
  have h1 := passed_inside hrun hc
  exact (prog_booked hp hsel hrun
    (fun c d cap a shp hc hm => Bool.false_ne_true ((h1 _ hm (.inl ⟨_, _, _, _, _, rfl⟩)).symm.trans hc))
    fun c d cap shp hc hm => Bool.false_ne_true ((h1 _ hm (.inr ⟨_, _, _, _, rfl⟩)).symm.trans hc)).1.sees ho init

/-- No party takes a step in a run of the threads. -/
theorem sees_own {img : S.SImage} {tr : S.STrace} (h : ∀ q ∈ tr, Own q.2) (c : Nat) : sPartySees img tr c = [] :=
  sees_nothing (fun q hq => by
    have := h q hq
    obtain ⟨s, e⟩ := q
    cases e <;> first | exact False.elim this | exact ⟨nofun, nofun⟩) c

end Forward

end OnS

end Gabbro.Core.Lang.M0a
