module

public import Core.Lang.M0a.Proofs.Image.Cast.Text.Explained
public import Core.Lang.M0a.Proofs.Together.Runs

/-
  **Every run of machine A over the text of a program without a crash is one of all its contexts together**
  (`Prog.Ok.together_back`): what the contexts exchange is kept in the order of the run.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

variable {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {v w x : CSys}
  {G H : List (Ctx × Exchange)} {c d : Ctx} {T : Team} {mem : Ctx → Prop} {p : Prog} {see : Ctx → List Nat}

/-- What the exchanges of a run say of who acts and who is waited for. -/
structure Paced (mem : Ctx → Prop) (G : List (Ctx × Exchange)) : Prop where
  own : ∀ e ∈ G, mem e.1
  begun : ∀ {G1 c x G2}, G = G1 ++ (c, x) :: G2 → c = 0 ∨ ∃ d, (d, .start c true) ∈ G1
  waited : ∀ {G1 d c G2}, G = G1 ++ (d, .wait c) :: G2 → c ≠ d ∧ (c = 0 ∨ ∃ e, (e, .start c true) ∈ G1) ∧
    ofCtx c G2 = []

/-- A split of a list with one more element at its end. -/
theorem split_last {α : Type} {G G1 G2 : List α} {y z : α} (h : G ++ [y] = G1 ++ z :: G2) :
    (∃ G3, G2 = G3 ++ [y] ∧ G = G1 ++ z :: G3) ∨ G2 = [] ∧ G1 = G ∧ z = y := by
  rcases List.eq_nil_or_concat G2 with rfl | ⟨G3, u, rfl⟩
  · obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    cases h2
    exact .inr ⟨rfl, h1.symm, rfl⟩
  · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at h
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    cases h2
    exact .inl ⟨G3, List.concat_eq_append .., h1⟩

/-- Context `0` and the contexts the exchanges started run. -/
theorem Crew.runs (h : Crew T mem code decl hw w v (ofCtx · G) see) :
    v.ref.started c = true ↔ c = 0 ∨ ∃ d, (d, .start c true) ∈ G :=
  (h.started c).trans (or_congr_right (exists_congr fun _ => starts_iff))

/-- A step but a crash keeps the order. -/
theorem Paced.step (hT : T.Ok mem code decl ρ t W) (hc : Calm decl hw)
    (h : Crew T mem code decl hw w v (ofCtx · G) see) (ho : Paced mem G) {e : Option CEv}
    (hs : CStep code decl hw v e x) (hn : ¬ Crash e) : Paced mem (G ++ seenAll code v e) := by
  obtain ⟨_, _, ⟨_, _, _, h5⟩ | ⟨d, i, ev, h3, h4, h5, h6, _, r, _, _, _, _, _, rfl, he⟩⟩ := h.step hT hc hs hn
  · rw [seen_rest hs h5, List.append_nil]
    exact ho
  · rw [show seenAll code v _ = ev.map (d, ·) by rw [seenAll, h5, he]; rfl]
    have hshort : ev = [] ∨ ∃ y, ev = [y] := by
      rw [he]
      cases i <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩ | skip
      cases r with
      | none => exact .inl rfl
      | some r => cases r <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩
    rcases hshort with rfl | ⟨y, rfl⟩
    · rw [List.map_nil, List.append_nil]
      exact ho
    · have hw' := (h.act hT hc h3 h4 h5 h6).2.2.2.1
      refine ⟨fun e he => ?_, fun he => ?_, fun he => ?_⟩
      · rcases List.mem_append.mp he with he | he
        · exact ho.own e he
        · rw [List.mem_singleton.mp he]
          exact h.member d h3
      · rcases split_last he with ⟨G3, _, h7⟩ | ⟨_, rfl, h7⟩
        · exact ho.begun h7
        · cases h7
          exact h.runs.mp h3
      · rename_i G1 d' c G2
        rcases split_last he with ⟨G3, rfl, h7⟩ | ⟨rfl, rfl, h7⟩
        · obtain ⟨k1, k2, k3⟩ := ho.waited h7
          refine ⟨k1, k2, ?_⟩
          have hcd : c ≠ d := fun hcd => by
            have := (h.waited d' c (mem_ofCtx.mpr (h7 ▸ List.mem_append_right _ (.head _)))).2
            rw [hcd, h4] at this
            cases this
          rw [ofCtx_append, k3]
          exact ofCtx_other hcd [y]
        · cases h7
          obtain ⟨k1, k2⟩ := hw' c (.head _)
          refine ⟨fun hcd => ?_, h.runs.mp k1, rfl⟩
          rw [hcd, h4] at k2
          cases k2

/-- Every run without a crash, with the exchanges of all contexts. -/
theorem Paced.run (hT : T.Ok mem code decl ρ t W) (hc : Calm decl hw) {es : List (Option CEv)}
    (hr : ReachesBy (CStep code decl hw) v es x) : ∀ {G see}, Crew T mem code decl hw w v (ofCtx · G) see →
    Paced mem G → Shelf.new.Fits G → (Shelf.new.after G).Shows v.ref → (∀ e ∈ es, ¬ Crash e) →
    ∃ H see', GoesAll code decl hw es.length v H x ∧ Crew T mem code decl hw w x (ofCtx · (G ++ H)) see' ∧
      Paced mem (G ++ H) ∧ Shelf.new.Fits (G ++ H) := by
  induction hr with
  | refl => exact fun h ho hf _ _ => ⟨[], _, .refl _, by rw [List.append_nil]; exact ⟨h, ho, hf⟩⟩
  | cons e hs _ ih =>
    intro G see h ho hf hsh hn
    have hn' := hn e List.mem_cons_self
    obtain ⟨h1, h2, h3⟩ := h.shelf_step hT hc hf hsh hs hn'
    obtain ⟨H, see', h4, h5⟩ := ih h1 (ho.step hT hc h hs hn') h2 h3 fun e he => hn e (List.mem_cons_of_mem _ he)
    exact ⟨_ ++ H, see', .step hs hn' h4, by rw [← List.append_assoc]; exact h5⟩

/-- A run of the lines of a context is one of its first lines and its body, which ends where the lines do. -/
theorem Prog.Ok.run_of (hp : p.Ok) (hc : c ∈ p.contexts) {R : Regs} (hR : R.New (p.giftsTo c)) {tr : List Exchange}
    {e : End} (h : Lines R (p.codeOf c) tr e) : ∃ o, p.RunsAt c tr o ∧ o ≠ .wrong ∧ (e = .ret → o.over) := by
  rcases hp.bodyRuns hc hR h with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨t, t', rfl, h1, o, h2, h3, h4, _⟩
  · exact ⟨.cut [], .inl ⟨trivial, h'⟩, nofun, nofun⟩
  · exact ⟨.ret, .inl ⟨trivial, h'⟩, nofun, fun _ => trivial⟩
  · exact ⟨o, .inr ⟨t, t', rfl, h1, h2⟩, h3, h4⟩

/-- A context that has done nothing. -/
theorem Prog.runsAt_nil (p : Prog) (c : Ctx) : p.RunsAt c [] (.cut []) := by
  refine .inl ⟨trivial, ?_⟩
  rw [Prog.Lead]
  split
  · exact .inl ⟨rfl, List.nil_prefix⟩
  · exact .inl ⟨rfl, List.nil_prefix⟩

open OnS

/-- **Preservation, back, for all contexts together.** -/
theorem Prog.Ok.together_back (hp : p.Ok) (hsel : Selected p.text hw) {es : List (Option CEv)} {u : CSys}
    (h : ReachesBy (CStep (elaborateText p.text) (Decl.ofText p.text) hw)
      (startA (elaborateText p.text) (domainsOfText p.text) fun _ => 0) es u) (hn : ∀ e ∈ es, ¬ Crash e) :
    ∃ G o, GoesAll (elaborateText p.text) (Decl.ofText p.text) hw es.length
      (startA (elaborateText p.text) (domainsOfText p.text) fun _ => 0) G u ∧ p.Together G o ∧
        ∀ c ∈ p.contexts, o c ≠ .wrong ∧ (u.ref.ended c = true → (o c).over) := by
  have hG := hp.rig hsel
  have hs := (OnS.Prog.Ok.stage hp hsel (fun _ => 0) (P := fun _ => 0)).scene
  obtain ⟨_, h0⟩ := hs.crew
  obtain ⟨G, see, h1, h2, h3, h4⟩ := Paced.run hG.ok hG.calm h (G := []) h0
    ⟨fun _ he => (by cases he), fun {G1 _ _ _} he => (by cases G1 <;> cases he),
      fun {G1 _ _ _} he => (by cases G1 <;> cases he)⟩ trivial hs.shows hn
  rw [List.nil_append] at h2 h3 h4
  have each : ∀ c, ∃ o, c ∈ p.contexts → p.RunsAt c (ofCtx c G) o ∧ o ≠ .wrong ∧ (u.ref.ended c = true → o.over) ∧
      (o.over → u.ref.started c = true) := fun c => by
    by_cases hc : c ∈ p.contexts
    · by_cases hi : u.ref.started c = false ∨ p.rig.toTeam.AtGate (ofCtx · G) c
      · obtain ⟨k1, k2⟩ := h2.idle c hi
        have k1 : ofCtx c G = [] := k1
        refine ⟨.cut [], fun _ => ⟨by rw [k1]; exact p.runsAt_nil c, nofun, fun he => ?_, False.elim⟩⟩
        rw [(k2 hc).1.ended] at he
        cases he
      · obtain ⟨hs, hg⟩ := not_or.mp hi
        have hs : u.ref.started c = true := Bool.not_eq_false _ ▸ hs
        obtain ⟨_, hR, hst⟩ := h2.stand hG.ok hG.calm hs hg
        generalize foundBy _ _ _ _ = R at hR hst
        have : ∃ e, Lines R (p.codeOf c) (ofCtx c G) e ∧ (u.ref.ended c = true → e = .ret) := by
          rcases hst with ⟨_, _, _, h⟩ | ⟨S, hw', h⟩
          · exact ⟨_, h, fun _ => rfl⟩
          · obtain ⟨e, h⟩ := Stand.lines (.inr ⟨S, hw', h⟩)
            exact ⟨e, h, fun he => absurd (hw'.1.ended.symm.trans he) nofun⟩
        obtain ⟨e, k1, k2⟩ := this
        obtain ⟨o, k3, k4, k5⟩ := hp.run_of hc hR k1
        exact ⟨o, fun _ => ⟨k3, k4, fun he => k5 (k2 he), fun _ => hs⟩⟩
    · exact ⟨.cut [], fun h => absurd h hc⟩
  obtain ⟨o, ho⟩ := Classical.axiomOfChoice each
  refine ⟨G, o, h1, ⟨fun c hc => (ho c hc).1, h3.own, h4, fun he => h3.begun he,
    fun c hc hv => h2.runs.mp ((ho c hc).2.2.2 hv), fun {G1 d c G2} he => ?_⟩,
      fun c hc => ⟨(ho c hc).2.1, (ho c hc).2.2.1⟩⟩
  obtain ⟨k1, k2, k3⟩ := h3.waited he
  obtain ⟨k4, k5⟩ := h2.waited d c (mem_ofCtx.mpr (he ▸ List.mem_append_right _ (.head _)))
  exact ⟨k1, k2, (ho c (h2.member c k4)).2.2.1 k5, k3⟩

end Gabbro.Core.Lang.M0a
