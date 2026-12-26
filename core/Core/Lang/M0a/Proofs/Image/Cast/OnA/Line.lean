module

public import Core.Lang.M0a.Proofs.Image.Cast.OnA.Scene

/-
  One context of several goes on by its lines on machine A: the instructions between the lines (`Scene.mutes`), and the
  instruction of a line (`Scene.line`), with all other contexts where they were.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.ByA

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

/-- From `a` a run of A comes to a state with `Q`; in it context `d` does the exchanges `ev`, of which the outside sees
    `ex`, and marks `mk`. -/
def Comes (code : Code) (decl : Decl) (hw : Hw) (a : CSys) (d : Ctx) (ex : List Shown) (mk : List (Nat × Nat))
    (ev : List Exchange) (Q : CSys → Prop) : Prop :=
  ∃ es b, ReachesBy (CStep code decl hw) a es b ∧ GoesAll code decl hw es.length a (ev.map (d, ·)) b ∧
    Tells es d ex mk (asksOf ev) ∧ Q b

variable {G : Rig} {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {P : Nat → Nat}
  {w a b : CSys} {X : Ctx → List Exchange} {L : Ctx → Mid} {σ : Shelf} {c d : Ctx} {u v : Mid} {ev ev' : List Exchange}
  {ex ex' : List Shown} {mk mk' : List (Nat × Nat)} {Q Q' : CSys → Prop} {R V : Regs}
  {B B' : Nat → Nat} {N N' : List (Nat × Nat)} {s : Atom} {k : KCode} {K : List KCode}

theorem Comes.here (h : Q a) : Comes code decl hw a d [] [] [] Q := ⟨_, a, .refl a, .refl a, .nil, h⟩

theorem Comes.trans (h : Comes code decl hw a d ex mk ev Q) (h' : ∀ b, Q b → Comes code decl hw b d ex' mk' ev' Q') :
    Comes code decl hw a d (ex ++ ex') (mk ++ mk') (ev ++ ev') Q' := by
  obtain ⟨es, b, h1, g1, h2, h3⟩ := h
  obtain ⟨es', b', h4, g2, h5, h6⟩ := h' b h3
  refine ⟨_, b', reaches_trans h1 h4, ?_, by rw [asksOf_append]; exact h2.append h5, h6⟩
  rw [List.length_append, List.map_append]
  exact g1.trans g2

theorem Comes.mono (h : Comes code decl hw a d ex mk ev Q) (h' : ∀ b, Q b → Q' b) :
    Comes code decl hw a d ex mk ev Q' :=
  let ⟨es, b, h1, h2, h3, h4⟩ := h
  ⟨es, b, h1, h2, h3, h' b h4⟩

theorem upd_same {α : Type} (f : Ctx → α) (d : Ctx) : upd f d (f d) = f := by
  funext c
  rw [upd]
  split
  · rename_i hc; rw [hc]
  · rfl

/-- Instructions that show nothing leave the exchanges as they are, and the state in order. -/
theorem Mutes.crew {es : List (Option CEv)} (hG : G.Ok code decl hw ρ t W) (hm : Mutes code decl hw d a es b) :
    ∀ {see}, Crew G.toTeam (· ∈ G.crew) code decl hw w a X see →
      ∃ see', Crew G.toTeam (· ∈ G.crew) code decl hw w b X see' := by
  induction hm with
  | refl => exact fun h => ⟨_, h⟩
  | step h1 h2 _ _ _ h6 _ ih =>
    intro see h
    obtain ⟨_, h7⟩ := crew_turn hG h h1 h6 h2 (absurd rfl)
    rw [List.append_nil, upd_same] at h7
    exact ih h7

/-- **Where only context `d` moved on**, and nothing the others rely on changed, they are where they were. -/
theorem Scene.late (h : Scene G code decl hw ρ t W P w X L σ a)
    (hc : ∃ see, Crew G.toTeam (· ∈ G.crew) code decl hw w b X see) (ha : ∃ see, G.Alive code decl hw see b)
    (hn : Names ρ t W) (hl : Late a.ref b.ref) (hctl : ∀ c, c ≠ d → b.ctl c = a.ctl c)
    (hg : a.ref.started d = true → G.AtGate X d → v = L d)
    (hv : a.ref.started d = true → ¬ G.AtGate X d → v.over = false → Here code decl hw ρ t W (G.room d) d v b)
    (h0 : a.ref.started d = false → v = L d) (ho : v.over = (L d).over) (hr : v.rooms = (L d).rooms) :
    Scene G code decl hw ρ t W P w X (upd L d v) σ b := by
  have hw' := hc.elim fun _ hc => hc.world
  have hL : ∀ c, c ≠ d → upd L d v c = L c := fun c hcd => if_neg hcd
  have hd : upd L d v d = v := if_pos rfl
  refine ⟨hc, ha, h.init, fun c hv' => ?_, fun c hs hg' ho' => ?_, fun c hs => ?_, fun b' x hx hn => ?_,
    h.shows.same hl.cells hl.creator hl.word hl.locks hl.ended fun _ _ hx => by rw [hl.held]; exact hx,
    fun c q => by rw [hl.askedBy]; exact h.asked c q⟩
  · rw [hl.started] at hv'
    refine Eq.trans ?_ (h.first c hv')
    by_cases hcd : c = d
    · subst hcd
      rw [hd]
      cases hs : a.ref.started c with
      | false => exact h0 hs
      | true => exact hg hs (hv'.resolve_left (by rw [hs]; exact nofun))
    · exact hL c hcd
  · rw [hl.started] at hs
    by_cases hcd : c = d
    · subst hcd
      rw [hd] at ho' ⊢
      exact hv hs hg' ho'
    · rw [hL c hcd] at ho' ⊢
      exact (h.here c hs hg' ho').aside hn (M0a.Aside.same (congrFun hl.ended c) hl.cells hl.creator hl.word
        (congrFun hl.held c) (h5 := hl.locks) (h6 := fun hx => by rw [hl.started]; exact hx)) hw' (hctl c hcd)
  · rw [hl.started] at hs
    rw [hl.ended, h.over c hs]
    by_cases hcd : c = d
    · subst hcd
      rw [hd, ho]
    · rw [hL c hcd]
  · rw [hl.cells] at hx
    obtain ⟨h1, h2⟩ := h.cells b' x hx hn
    have hk : lockOf b.ref b' x = lockOf a.ref b' x := lockOf_eq (by rw [hl.creator])
    refine ⟨h1, h2.imp (fun ⟨l, k1, k2⟩ => ⟨l, hk.trans k1, k2⟩) fun ⟨k1, k2, k3, k4, k5⟩ => ?_⟩
    rw [hl.creator, hl.started]
    have h3 : (upd L d v (a.ref.creator b' x.gen)).over = (L (a.ref.creator b' x.gen)).over ∧
        (upd L d v (a.ref.creator b' x.gen)).rooms = (L (a.ref.creator b' x.gen)).rooms := by
      rw [upd]
      split
      · rename_i he
        rw [he]
        exact ⟨ho, hr⟩
      · exact ⟨rfl, rfl⟩
    exact ⟨k1, h3.1.trans k2, hk.trans k3, k4, by rw [h3.2]; exact k5⟩

/-- **The instructions between two lines** of one context leave all others where they are. -/
theorem Scene.mutes {es : List (Option CEv)} (hG : G.Ok code decl hw ρ t W) (h : Scene G code decl hw ρ t W P w X L σ a)
    (hsd : a.ref.started d = true) (hg : ¬ G.AtGate X d) (hm : Mutes code decl hw d a es b)
    (hv : Here code decl hw ρ t W (G.room d) d v b) (ho : v.over = false) (hu : (L d).over = false)
    (hr : v.rooms = (L d).rooms) : Scene G code decl hw ρ t W P w X (upd L d v) σ b :=
  h.late (h.crew.elim fun _ hc => hm.crew hG hc) (h.alive.elim fun _ hx => (hx.run hG hm.reaches).1) hG.ok.names hm.late
    (fun _ => hm.others) (fun _ hx => absurd hx hg) (fun _ _ _ => hv) (fun hx => by rw [hsd] at hx; cases hx)
    (ho.trans hu.symm) hr

theorem Heard.same (h : Heard X a) (h1 : b.ref.received = a.ref.received) (h2 : b.ref.ticket = a.ref.ticket) :
    Heard X b := ⟨by rw [h1]; exact h.took, by rw [h2]; exact h.calm⟩

/-- With the answers that came as they were, those who take them have taken them. -/
theorem Heard.more (h : Heard X a) (hb : b.ref.received = a.ref.received) (ht : ∀ c l, b.ref.ticket c l = none) :
    Heard (upd X d (X d ++ ev)) b := by
  refine ⟨fun m hm => ?_, ht⟩
  rw [hb] at hm
  have hx := h.took m hm
  rw [upd]
  split
  · rename_i hc
    rw [← hc, answered_append]
    exact answered_sub hx
  · exact hx

theorem did_tells {r : Option Step} {i : Instr} (h : Told r.toList d ex mk (asksOf ev)) {y : Bool}
    {n cell x : Nat} {rd : Bool} (hs : CStep code decl hw a (some (.act d r y n cell x rd)) b)
    (hi : code.instr (a.ctl d).pc = some i) (hx : shown a.ref (a.ctl d) r i d = ev) (hq : Q b) :
    Comes code decl hw a d ex mk ev Q :=
  ⟨_, b, .cons _ hs (.refl _), .one hs hi hx, .act h, hq⟩

/-- **The instruction of a line** of one context does what the line means and shows what its step shows; the others stay
    where they are. -/
theorem Scene.line {r : Nat → Option Step} {l : Ctl} (hG : G.Ok code decl hw ρ t W)
    (h : Scene G code decl hw ρ t W P w X L σ a) (hsd : a.ref.started d = true)
    (H : Here code decl hw ρ t W (G.room d) d ⟨R, B, N, .atom s k, K, false⟩ a) (hd : s.Does R ev V)
    (hl : Lawful decl .many d (G.room d) R s)
    (h1 : ∀ n tl, Exec hw a.ref d ((a.ctl d).atJoin code) n tl (s.instr ρ) (r n) l)
    (h2 : ∀ n, shown a.ref (a.ctl d) (r n) (s.instr ρ) d = ev) (h3 : ∀ n, Told (r n).toList d ex mk (asksOf ev))
    (h4 : ¬ G.AtGate (upd X d (X d ++ ev)) d)
    (h5 : ∀ (n : Nat) (rd : Bool) (b : CSys), b.ref = Step.apply (applyOpt a.ref (r n)) (.tick d n rd) → b.ctl d = l →
      (∀ c, a.ref.started c = true → b.ref.started c = true) →
      (∀ g ∈ W, V.arr g ≠ none → V.key g = false → (l.cap (ρ g)).loc = B' g) ∧
        ∀ b' x, b.ref.cells b' = some x → x.state ≠ .freed → Roomed P (upd L d ⟨V, B', N', k, K, false⟩) b.ref b' x)
    (h6 : ∀ n, ¬ Waits (r n) := by exact fun _ => id) :
    Comes code decl hw a d ex mk ev fun b => Scene G code decl hw ρ t W P w (upd X d (X d ++ ev))
      (upd L d ⟨V, B', N', k, K, false⟩) (σ.after (ev.map (d, ·))) b ∧ b.ref.received = a.ref.received ∧
        ∃ n, b.ref.ticket = (applyOpt a.ref (r n)).ticket := by
  obtain ⟨see, hc⟩ := h.crew
  have hm := hc.member d hsd
  have ho := hG.ok.inside d hm
  obtain ⟨hi, hr, hk⟩ := H.lies.atom
  obtain ⟨n, y, cell, x, rd, b, g1, g2, g3, g4, g5⟩ := act_any (H.carries.awake ho) hi h1
  have g2 := g2 (h6 n)
  rw [h2] at g2
  have hstop : s ≠ .stop := fun h => by rw [h] at hd; cases hd
  have hed := H.carries.ended
  rcases did hG.calm hG.ok.names hstop hr H.carries g2 ho hl.2 fun _ => H.whole.2.bare with ⟨V', g6, g7, g8⟩ | g6
  · rw [← does_det hd g6] at g7
    have hstart : ∀ c, a.ref.started c = true → b.ref.started c = true := fun c hs => by
      obtain ⟨g, tl, r', rd', k1, k2, _⟩ := g2
      rw [k2]
      exact (exec_started k1 c).mpr (.inl hs)
    obtain ⟨g9, g10⟩ := h5 n rd b g3 g4 hstart
    refine did_tells (i := s.instr ρ) (h3 n) g1 hi (h2 n) ⟨h.turn hG hsd hed g1 hi g2 (h2 n) g5 (fun _ => ?_)
      (fun hx => absurd hx h4)
      (fun _ _ => ⟨⟨g7, did_covers hG.calm hG.ok.names hr H.carries H.whole.2 hl.1.2 hd g2 hl.2⟩,
        by rw [g4]; exact g9, by rw [g8]; exact hk⟩) g7.ended g10
        (line_shows hG.calm hr H.carries hl.1.1 g2 h.shows).2, acts_quiet g2, n, by rw [g3]; rfl⟩
    rw [g8]
    exact Nat.succ_ne_self _
  · exact absurd g6 hl.1.1

end Gabbro.Core.Lang.M0a.OnS.ByA
