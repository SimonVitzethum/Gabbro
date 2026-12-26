module

public import Core.Lang.M0a.Proofs.Image.Forward.Script.Where
public import Core.Lang.M0a.Proofs.Image.Forward.Script.Leaves
public import Core.Lang.M0a.Proofs.Image.Cast.OnA.Stage

/-
  Where a run of machine A is, with all its contexts, and where the script is (`Runs`); and that an instruction of one
  context leaves the others where they are (`Runs.turn`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Script

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal Forward

/-- What is decided of a line of the program, at the registers where a context comes to it. -/
def Law (G : Rig) (decl : Decl) (c : Ctx) (R : Regs) (a : Atom) : Prop :=
  Lawful decl .many c (G.room c) R a ∧ (∃ t, Spot (.begin (G.gifts c)) (G.tree c) t a R) ∧ c ∈ G.crew

/-- The first line of a context. -/
def firstOf (G : Rig) (c : Ctx) : Mid := bare (.begin (G.gifts c)) (G.tree c) []

/-- The program before its first step. -/
def dawnOf (G : Rig) : Posture := ⟨firstOf G, fun c => decide (c = 0), fun _ => none⟩

/-- Since the last start `w` context `c` did the exchanges `X c` in the run `r` and `Y c` in the script, which is at
    `Z`. -/
structure Runs (G : Rig) (code : Code) (decl : Decl) (hw : Hw) (ρ : Nat → Reg) (t : Reg) (W : List Nat) (r : Ref.Run)
    (w : CSys) (X Y : Ctx → List Exchange) (Z : Posture) (u : CSys) : Prop where
  crew : ∃ see, Crew G.toTeam (· ∈ G.crew) code decl hw w u X see
  /-- Who runs not yet, or waits at the gate, is at its first line. -/
  first : ∀ c, u.ref.started c = false ∨ G.AtGate X c → Z.lines c = firstOf G c ∧ Y c = []
  here : ∀ c, u.ref.started c = true → ¬ G.AtGate X c →
    Where code decl hw ρ t W (G.room c) r c (Z.lines c) (X c) (Y c) u
  live : ∀ c, Z.live c = u.ref.started c
  told : ∀ c ∈ G.crew, (Z.lines c).over = false → Shut (Z.lines c) ∧
    Obeys (Spot (.begin (G.gifts c)) (G.tree c)) (Z.lines c).rest (Y c) (Z.lines c).regs (Z.lines c).now
  took : ∀ m ∈ u.ref.received, m.2.qid ∈ Lang.M0a.answered [] (Y m.1)
  opened : ∀ c q, Opened c q r = true → q ∈ asksOf (X c)
  asked : ∀ c q, u.ref.askedBy.count (c, q) ≤ (asksOf (X c)).count q
  shows : ∃ f, (⟨f, Z.left⟩ : Shelf).Shows u.ref
  /-- A lock the script holds is held. -/
  holds : ∀ c l, u.ref.started c = true → (Z.lines c).regs.mine l ≠ none → (Z.lines c).over = false →
    ∃ n, u.ref.locks l = some (c, n)

variable {G : Rig} {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {r r' : Ref.Run}
  {w u v : CSys} {X Y : Ctx → List Exchange} {Z : Posture} {c d : Ctx} {i : Instr} {x : Option Step} {e : Option CEv}
  {m : Mid} {y : List Exchange} {L : Nat → Option Nat}

/-- What is decided of the program: each context reads only what it wrote, looks only for an answer it has not
    taken, and stops at the end of its lines. -/
structure Able (G : Rig) (code : Code) (decl : Decl) (hw : Hw) (ρ : Nat → Reg) (t : Reg) (W : List Nat) : Prop where
  ok : G.Ok code decl hw ρ t W
  fed : ∀ c ∈ G.crew, (G.tree c).Fed []
  once : G.Once
  closes : ∀ c ∈ G.crew, Closes (G.tree c)

theorem Strolls.over {m u : Mid} (h : Strolls m u) (hu : u.over = false) : m.over = false := by
  cases h with
  | refl => exact hu
  | step h => exact step_source h

/-- A context that has all it relies on is at its first line. -/
theorem first_where (A : Able G code decl hw ρ t W) (hm : c ∈ G.crew) (h : M0a.Fresh code u c (G.gifts c))
    (hs : u.ref.started c = true) (hw' : World decl hw.pageWords u.ref .many) :
    Where code decl hw ρ t W (G.room c) r c (firstOf G c) [] [] u :=
  have h1 := h.whole hs hw' ρ W (G.room c)
  .going rfl (.here ⟨rfl, by rw [h.pc]; exact ⟨⟨_, A.ok.ok.holding c hm⟩, A.ok.ok.regs c hm, trivial⟩,
    foundBy ρ u c (G.gifts c), [], h1.1, fun _ => h1.2, ⟨rfl, rfl, nofun, rfl, rfl, rfl⟩, A.fed c hm, nofun⟩) rfl

theorem Runs.world (h : Runs G code decl hw ρ t W r w X Y Z u) : World decl hw.pageWords u.ref .many :=
  h.crew.elim fun _ h => h.world

theorem Runs.member (h : Runs G code decl hw ρ t W r w X Y Z u) (hs : u.ref.started c = true) : c ∈ G.crew :=
  h.crew.elim fun _ h => h.member c hs

/-- The context that does an instruction is where the script is for it; one at the gate comes through it now. -/
theorem Runs.stands (A : Able G code decl hw ρ t W) (h : Runs G code decl hw ρ t W r w X Y Z u)
    (hd : Forward.Did code hw u i x e v d) (hx : ¬ Waits x) (hs : u.ref.started d = true) :
    Where code decl hw ρ t W (G.room d) r d (Z.lines d) (X d) (Y d) u ∧
      (G.AtGate X d → shown u.ref (u.ctl d) x i d ≠ []) := by
  obtain ⟨see, hc⟩ := h.crew
  by_cases hg : G.AtGate X d
  · obtain ⟨n, u0, _, _, _, _, h6⟩ := hc.ready A.ok.ok A.ok.calm hs hd.instr (hd.acts' hx)
    obtain ⟨h7, h8⟩ := h6 hg
    have h9 := hc.passes A.ok.ok A.ok.calm (fun c hn => by
      obtain ⟨_, g2, g3, g4⟩ := hc.lined A.ok.ok A.ok.calm hn
      exact ⟨_, g4.choose, g2, g3, g4.choose_spec⟩) hs hg h7
    obtain ⟨h1, h2⟩ := h.first d (.inr hg)
    rw [h1, h2, hg.2]
    exact ⟨first_where A (hc.member d hs) h9 hs hc.world, fun _ => h8⟩
  · exact ⟨h.here d hs hg, fun h => absurd h hg⟩

theorem Runs.spot (h : Runs G code decl hw ρ t W r w X Y Z u) (hs : u.ref.started d = true) {R : Regs} {a : Atom}
    {k : KCode} {K : List KCode} (hl : Strolls (Z.lines d) (bare R (.atom a k) K)) :
    Spot (.begin (G.gifts d)) (G.tree d) (Y d) a R :=
  (hl.told rfl (h.told d (h.member hs) (hl.over rfl)).2).here

theorem Runs.law (A : Able G code decl hw ρ t W) (h : Runs G code decl hw ρ t W r w X Y Z u)
    (hs : u.ref.started d = true) {R : Regs} {a : Atom} {k : KCode} {K : List KCode}
    (hl : Strolls (Z.lines d) (bare R (.atom a k) K)) : Law G decl d R a :=
  ⟨A.ok.ok.lawful d (h.member hs) (Regs.begin_new _) (h.spot hs hl), ⟨_, h.spot hs hl⟩, h.member hs⟩

/-- The questions of an instruction are those of its context, and it shows them. -/
theorem exec_ask {s : State} {l l' : Ctl} {n q : Nat} {tl : List (Ctx × Nat)} (h : Exec hw s d l n tl i x l')
    (hf : TeamForm i) (hq : Step.ask c q ∈ x.toList) : c = d ∧ q ∈ asksOf (shown s l x i d) := by
  cases h with
  | ask k => cases List.mem_singleton.mp hq; exact ⟨rfl, .head _⟩
  | _ => first | exact hf.elim | exact nomatch List.mem_singleton.mp hq | exact nomatch hq

theorem exec_others {s : State} {l l' : Ctl} {n : Nat} {tl : List (Ctx × Nat)} (h : Exec hw s d l n tl i x l')
    (hf : TeamForm i) (hc : c ≠ d) (q : Nat) : (applyOpt s x).askedBy.count (c, q) = s.askedBy.count (c, q) := by
  cases h with
  | ask k =>
    show (s.askedBy ++ [(d, l.reg k)]).count (c, q) = _
    rw [List.count_append, List.count_singleton, if_neg fun he => hc (congrArg Prod.fst (beq_iff_eq.mp he)).symm]
    rfl
  | _ => first | exact hf.elim | rfl

/-- **An instruction of one context** leaves the others where they are; a context it starts is at its first line. -/
theorem Runs.turn (A : Able G code decl hw ρ t W) (h : Runs G code decl hw ρ t W r w X Y Z u)
    (hd : Forward.Did code hw u i x e v d) (hx : ¬ Waits x) (hs : u.ref.started d = true)
    (hctl : ∀ c, c ≠ d → v.ctl c = u.ctl c) {ev : List Exchange} (hev : shown u.ref (u.ctl d) x i d = ev)
    (h0 : G.AtGate X d → ev ≠ []) (h1 : Where code decl hw ρ t W (G.room d) (r ++ CEv.emit e) d m (X d ++ ev) y v)
    (h2 : m.over = false → Shut m ∧ Obeys (Spot (.begin (G.gifts d)) (G.tree d)) m.rest y m.regs m.now)
    (h3 : ∀ q ∈ Lang.M0a.answered [] (Y d), q ∈ Lang.M0a.answered [] y) (h4 : ∃ f, (⟨f, L⟩ : Shelf).Shows v.ref)
    (h5 : ∀ l, m.regs.mine l ≠ none → m.over = false → ∃ n, v.ref.locks l = some (d, n)) :
    Runs G code decl hw ρ t W (r ++ CEv.emit e) w (upd X d (X d ++ ev)) (upd Y d y)
      ⟨upd Z.lines d m, fun c => Z.live c || decide (c ∈ startsOf ev), L⟩ v := by
  obtain ⟨see, hc⟩ := h.crew
  have ha := hd.acts' hx
  have hf := A.ok.ok.form hd.instr
  obtain ⟨g, tl, rd, k1, k2, b, cell, w', he⟩ := hd.acts
  have hc' := hc.acts A.ok.ok A.ok.calm cell w' hs hd.ended hd.instr ha hctl k1 k2
  obtain ⟨g1, g2, g3, _, g4⟩ := hc.act A.ok.ok A.ok.calm hs hd.ended hd.instr ha
  rw [hev] at hc' ha g2 g3 g4
  have hstart : ∀ c, v.ref.started c = true ↔ u.ref.started c = true ∨ c ∈ startsOf ev := fun c => by
    have := exec_started k1 c
    rw [k2]
    rw [← hev]
    exact this
  have hX : ∀ {α : Type} {f : Ctx → α} {z : α} {c}, c ≠ d → upd f d z c = f c := fun hcd => if_neg hcd
  have hat : ∀ c, c ≠ d → (G.AtGate (upd X d (X d ++ ev)) c ↔ G.AtGate X c) := fun c hcd => by
    rw [Team.AtGate, Team.AtGate, hX hcd]
  have hto : ∀ c, ¬ G.AtGate X c → ∀ l, .hand l c ∉ ev := fun c hg l hl => hg (g4 l c hl).2.2.2.2.2.1.2
  have hsv : v.ref.started d = true := (hstart d).mpr (.inl hs)
  have hgd : ¬ G.AtGate (upd X d (X d ++ ev)) d := fun hg => by
    have := hg.2
    rw [upd, if_pos rfl] at this
    obtain ⟨k3, k4⟩ := List.append_eq_nil_iff.mp this
    exact h0 ⟨hg.1, k3⟩ k4
  have hasks : ∀ {c q}, Step.ask c q ∈ CEv.emit e → c = d ∧ q ∈ asksOf ev := fun {c q} hq => by
    rw [he] at hq
    rcases List.mem_append.mp hq with hq | hq
    · have := exec_ask k1 hf hq
      rw [← hev]
      exact this
    · rcases List.mem_cons.mp hq with hq | hq
      · cases hq
      · cases List.mem_singleton.mp hq
  have hrec : v.ref.received = u.ref.received := ByA.acts_quiet (hd.acts' hx)
  -- a context that this instruction starts
  have new : ∀ c, c ≠ d → u.ref.started c = false → v.ref.started c = true →
      c ∈ G.crew ∧ M0a.Fresh code v c [] ∧ X c = [] := fun c hcd hn hs' => by
    have hin := ((hstart c).mp hs').resolve_left (by rw [hn]; exact nofun)
    have hm := (g3 c hin).1
    obtain ⟨k1, k2⟩ := hc.idle c (.inl hn)
    obtain ⟨k2, k3⟩ := k2 hm
    rw [hc.emptied hn] at k2
    have hne : ∀ l, .hand l c ∉ ev := fun l hl => by
      rw [(g4 l c hl).1] at hin
      cases hin
    exact ⟨hm, k2.aside ((g2 c hcd hne).2 hn) (absurd rfl) (by rw [hctl c hcd]; exact ⟨rfl, rfl, rfl⟩), k1⟩
  refine ⟨⟨_, hc'⟩, fun c hv => ?_, fun c hv hg => ?_, fun c => ?_, fun c hm ho => ?_, fun p hp => ?_, fun c q hq => ?_,
    fun c q => ?_, h4, fun c l hv hl ho => ?_⟩
  · have hcd : c ≠ d := fun hcd => by
      subst hcd
      exact hv.elim (fun hv => by rw [hsv] at hv; cases hv) hgd
    show upd Z.lines d m c = _ ∧ _
    rw [hX hcd, hX hcd]
    refine h.first c (hv.imp (fun hv => Bool.eq_false_iff.mpr fun hx => ?_) (hat c hcd).mp)
    rw [(hstart c).mpr (.inl hx)] at hv
    cases hv
  · show Where code decl hw ρ t W _ _ _ (upd Z.lines d m c) _ _ _
    by_cases hcd : c = d
    · subst hcd
      simp only [upd, if_true]
      exact h1
    · rw [hX hcd, hX hcd, hX hcd]
      have hg' := fun hx => hg ((hat c hcd).mpr hx)
      cases hsa : u.ref.started c with
      | true =>
        have hn := ((g2 c hcd (hto c hg')).1 hsa).near g1 (hctl c hcd)
        refine (h.here c hsa hg').near A.ok.ok.names hn.1 hn.2 (fun q => ?_) fun q hq => ?_
        · unfold shownAnswer openAsk newestReceived
          rw [hrec, k2,
            show (Step.apply (applyOpt u.ref x) (.tick d g rd)).askedBy = (applyOpt u.ref x).askedBy from rfl,
            exec_others k1 hf hcd]
        · cases hb : Opened c q (r ++ CEv.emit e) with
          | false => rfl
          | true =>
            rw [Opened, List.foldl_append] at hb
            rcases open_ask hb with hb | hb
            · exact absurd hb (by rw [show r.foldl _ _ = _ from hq]; exact nofun)
            · exact absurd (hasks hb).1 hcd
      | false =>
        obtain ⟨k3, k4, k5⟩ := new c hcd hsa hv
        have hgs : G.gifts c = [] := Classical.byContradiction fun hx => hg' ⟨hx, k5⟩
        obtain ⟨k6, k7⟩ := h.first c (.inl hsa)
        rw [k6, k7, k5]
        exact first_where A k3 (by rw [hgs]; exact k4) hv g1
  · show (Z.live c || decide (c ∈ startsOf ev)) = _
    rw [h.live c]
    refine Bool.eq_iff_iff.mpr (Iff.trans ?_ (hstart c).symm)
    rw [Bool.or_eq_true, decide_eq_true_iff]
  · replace ho : (upd Z.lines d m c).over = false := ho
    show Shut (upd Z.lines d m c) ∧ Obeys _ (upd Z.lines d m c).rest _ (upd Z.lines d m c).regs (upd Z.lines d m c).now
    by_cases hcd : c = d
    · subst hcd
      simp only [upd, if_true] at ho ⊢
      exact h2 ho
    · rw [hX hcd] at ho ⊢
      rw [hX hcd]
      exact h.told c hm ho
  · rw [hrec] at hp
    have := h.took p hp
    by_cases hcd : p.1 = d
    · rw [hcd] at this ⊢
      rw [upd, if_pos rfl]
      exact h3 _ this
    · rw [hX hcd]
      exact this
  · rw [Opened, List.foldl_append] at hq
    by_cases hcd : c = d
    · subst hcd
      rw [upd, if_pos rfl, asksOf_append]
      exact List.mem_append.mpr ((open_ask hq).imp (h.opened c q) fun hq => (hasks hq).2)
    · rw [hX hcd]
      exact h.opened c q ((open_ask hq).resolve_right fun hq => hcd (hasks hq).1)
  · have k4 := ByA.exec_asks k1 hf c q
    rw [k2]
    refine Nat.le_trans k4 ?_
    rw [show shown u.ref ((u.ctl d).atJoin code) x i d = ev from hev]
    by_cases hcd : c = d
    · subst hcd
      rw [if_pos rfl, upd, if_pos rfl, asksOf_append, List.count_append]
      exact Nat.add_le_add_right (h.asked c q) _
    · rw [if_neg hcd, hX hcd]
      exact h.asked c q
  · replace hl : (upd Z.lines d m c).regs.mine l ≠ none := hl
    replace ho : (upd Z.lines d m c).over = false := ho
    by_cases hcd : c = d
    · subst hcd
      simp only [upd, if_true] at hl ho
      exact h5 l hl ho
    · rw [hX hcd] at hl ho
      cases hsa : u.ref.started c with
      | false =>
        rw [(h.first c (.inl hsa)).1] at hl
        exact absurd rfl hl
      | true =>
        by_cases hg : G.AtGate X c
        · rw [(h.first c (.inr hg)).1] at hl
          exact absurd rfl hl
        · obtain ⟨n, hn⟩ := h.holds c l hsa hl ho
          exact ⟨n, (((g2 c hcd (hto c hg)).1 hsa).adrift.locks l n).mpr hn⟩

end Gabbro.Core.Lang.M0a.OnS.Script
