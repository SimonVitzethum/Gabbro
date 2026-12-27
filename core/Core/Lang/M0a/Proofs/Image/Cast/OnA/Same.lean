module

public import Core.Lang.M0a.Proofs.Image.Cast.OnA.Line

/-
  The lines of one context of several that make no cell and give none up, each as a run of machine A that shows what the
  line exchanges, marks and asks.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.ByA

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

/-- Context `d` is at the line `u` of its text, all others are at theirs, and each answer that came was taken. -/
structure At (G : Rig) (code : Code) (decl : Decl) (hw : Hw) (ρ : Nat → Reg) (t : Reg) (W : List Nat) (P : Nat → Nat)
    (w : CSys) (X : Ctx → List Exchange) (L : Ctx → Mid) (σ : Shelf) (d : Ctx) (u : Mid) (a : CSys) : Prop where
  scene : Scene G code decl hw ρ t W P w X L σ a
  heard : Heard X a
  started : a.ref.started d = true
  line : L d = u
  here : Here code decl hw ρ t W (G.room d) d u a

/-- After the exchanges `ev` context `d` is at `v`, and all others are where they were. -/
def Lands (G : Rig) (code : Code) (decl : Decl) (hw : Hw) (ρ : Nat → Reg) (t : Reg) (W : List Nat) (P : Nat → Nat)
    (w : CSys) (X : Ctx → List Exchange) (L : Ctx → Mid) (σ : Shelf) (d : Ctx) (ev : List Exchange) (v : Mid)
    (b : CSys) : Prop :=
  Scene G code decl hw ρ t W P w (upd X d (X d ++ ev)) (upd L d v) (σ.after (ev.map (d, ·))) b ∧
    Heard (upd X d (X d ++ ev)) b

variable {G : Rig} {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {P : Nat → Nat}
  {w a b : CSys} {X : Ctx → List Exchange} {L : Ctx → Mid} {σ : Shelf} {c d : Ctx} {u v : Mid} {ev : List Exchange}
  {ex : List Shown} {mk : List (Nat × Nat)} {R V : Regs}
  {B B' : Nat → Nat} {N N' : List (Nat × Nat)} {s : Atom} {k : KCode} {K : List KCode}

theorem gate_off (h : ¬ G.AtGate X d ∨ ev ≠ []) : ¬ G.AtGate (upd X d (X d ++ ev)) d := fun hg => by
  have h1 := hg.2
  rw [upd, if_pos rfl] at h1
  obtain ⟨h2, h3⟩ := List.append_eq_nil_iff.mp h1
  exact h.elim (fun h => h ⟨hg.1, h2⟩) fun h => h h3

theorem At.num (h : At G code decl hw ρ t W P w X L σ d ⟨R, B, N, .atom s k, K, false⟩ a) {g : Nat}
    (hg : g ∈ s.writes ++ s.reads) : (a.ctl d).reg (ρ g) = R.num g := h.here.carries.num g (h.here.lies.atom.2.1 g hg)

/-- **A line that leaves the cells alone.** -/
theorem At.same {r : Nat → Option Step} {l : Ctl} (hG : G.Ok code decl hw ρ t W)
    (h : At G code decl hw ρ t W P w X L σ d ⟨R, B, N, .atom s k, K, false⟩ a) (hl : Lawful decl .many d (G.room d) R s)
    (hg : ¬ G.AtGate X d ∨ ev ≠ []) (hd : s.Does R ev V)
    (h1 : ∀ n tl, Exec hw a.ref d ((a.ctl d).atJoin code) n tl (s.instr ρ) (r n) l)
    (h2 : ∀ n, shown a.ref (a.ctl d) (r n) (s.instr ρ) d = ev) (h3 : ∀ n, Told (r n).toList d ex mk (asksOf ev))
    (h4 : ∀ n, (applyOpt a.ref (r n)).cells = a.ref.cells ∧ (applyOpt a.ref (r n)).creator = a.ref.creator ∧
      (applyOpt a.ref (r n)).ticket = a.ref.ticket)
    (h5 : ∀ g ∈ W, V.arr g ≠ none → V.key g = false → R.arr g ≠ none ∧ R.key g = false ∧
      l.cap (ρ g) = (a.ctl d).cap (ρ g)) (h6 : ∀ n, ¬ Waits (r n) := by exact fun _ => id) :
    Comes code decl hw a d ex mk ev (Lands G code decl hw ρ t W P w X L σ d ev ⟨V, B, N, k, K, false⟩) := by
  refine (h.scene.line (h6 := h6) hG h.started h.here hd hl h1 h2 h3 (gate_off hg)
    fun n rd b hb hc hs => ⟨fun g hg hn hk => ?_, ?_⟩).mono fun b hb => ⟨hb.1, h.heard.more hb.2.1 fun c l => ?_⟩
  · obtain ⟨g1, g2, g3⟩ := h5 g hg hn hk
    rw [g3]
    exact h.here.base g hg g1 g2
  · exact h.scene.kept hs (by rw [hb]; exact (h4 n).1) (by rw [hb]; exact (h4 n).2.1) rfl (by rw [h.line])
  · obtain ⟨_, _, n, h7⟩ := hb
    rw [h7, (h4 n).2.2]
    exact h.heard.calm c l

theorem Lands.still (h : Scene G code decl hw ρ t W P w X (upd L d v) σ b) (h' : Heard X b) :
    Lands G code decl hw ρ t W P w X L σ d [] v b := by
  rw [Lands, List.append_nil, upd_same]
  exact ⟨h, h'⟩

/-- The lines without a deed: those between the lines, and the accesses to memory and to an answer. -/
theorem At.quiet (hG : G.Ok code decl hw ρ t W) (h : At G code decl hw ρ t W P w X L σ d u a) (hg : ¬ G.AtGate X d)
    (hl : ∀ s k, u.now = .atom s k → Lawful decl .many d (G.room d) u.regs s) (hs : u.Step none v)
    (hv : v.over = false) :
    Comes code decl hw a d [] [] [] (Lands G code decl hw ρ t W P w X L σ d [] v) := by
  have ho := hG.ok.inside d (h.scene.crew.elim fun _ hc => hc.member d h.started)
  have between : (∀ s k, u.now ≠ .atom s k) → v.rooms = u.rooms → u.over = false →
      Comes code decl hw a d [] [] [] (Lands G code decl hw ρ t W P w X L σ d [] v) := fun h1 h2 h3 => by
    obtain ⟨es, b, h4, h5⟩ := mute_line ho hG.ok.names hs h.here h1
    exact ⟨es, b, h4.reaches, h4.goes, h4.tells,
      .still (h.scene.mutes hG h.started hg h4 h5 hv (by rw [h.line]; exact h3)
      (by rw [h.line]; exact h2)) (h.heard.same h4.received h4.ticket)⟩
  have old : ∀ {R V : Regs} {f : Reg → Cap}, V.arr = R.arr → V.key = R.key → f = (a.ctl d).cap →
      ∀ g ∈ W, V.arr g ≠ none → V.key g = false → R.arr g ≠ none ∧ R.key g = false ∧ f (ρ g) = (a.ctl d).cap (ρ g) :=
    fun h1 h2 h3 g _ hn hk => ⟨by rw [← h1]; exact hn, by rw [← h2]; exact hk, by rw [h3]⟩
  cases hs with
  | stop => cases hv
  | load h1 h2 =>
    exact h.same (r := fun n => some (.access d _ _ none n)) hG (hl _ _ rfl) (.inl hg) (.load h1 h2)
      (fun n tl => .load ..) (fun _ => rfl) (fun _ => .plain rfl rfl rfl rfl (fun _ _ _ => rfl) rfl)
      (fun _ => ⟨rfl, rfl, rfl⟩) (old rfl rfl rfl)
  | @store R B N g i x k K ws h1 h2 =>
    refine h.same (r := fun n => some (.access d _ _ _ n)) hG (hl _ _ rfl) (.inl hg) (.store h1 h2)
      (fun n tl => .store ..) (fun _ => rfl) (fun _ => .plain rfl rfl rfl rfl (fun _ _ _ => rfl) rfl)
      (fun _ => ⟨rfl, rfl, rfl⟩) fun e _ hn hk => ⟨?_, hk, rfl⟩
    by_cases he : e = g
    · rw [he, h1]
      exact nofun
    · exact fun h' => hn ((if_neg he).trans h')
  | present =>
    exact h.same (r := fun _ => none) hG (hl _ _ rfl) (.inl hg) .present (fun n tl => .msgPresent ..) (fun _ => rfl)
      (fun _ => .nil) (fun _ => ⟨rfl, rfl, rfl⟩) (old rfl rfl rfl)
  | payload =>
    exact h.same (r := fun _ => none) hG (hl _ _ rfl) (.inl hg) .payload (fun n tl => .msgPayload ..) (fun _ => rfl)
      (fun _ => .nil) (fun _ => ⟨rfl, rfl, rfl⟩) (old rfl rfl rfl)
  | _ => exact between nofun rfl rfl

section deeds

variable (hG : G.Ok code decl hw ρ t W) (h : At G code decl hw ρ t W P w X L σ d ⟨R, B, N, .atom s k, K, false⟩ a)
  (hl : Lawful decl .many d (G.room d) R s) (hg : ¬ G.AtGate X d)

include hG h hl hg

/-- *send z x c*. -/
theorem At.send {z x c : Nat} (hs : s = .send z x c) (hz : R.num z = c) :
    Comes code decl hw a d [(d, true, c, c, R.num x, [])] [] [.send c (R.num x)]
      (Lands G code decl hw ρ t W P w X L σ d [.send c (R.num x)] ⟨R, B, N, k, K, false⟩) := by
  subst hs
  have h1 := h.num (.head _)
  have h2 := h.num (.tail _ (.head _))
  refine h.same (r := fun _ => some (.send d _ c _ _)) hG hl (.inl hg) (.send hz) (fun n tl => .send ..) (fun _ => ?_)
    (fun _ => ?_) (fun _ => ⟨rfl, rfl, rfl⟩) fun _ _ hn hk => ⟨hn, hk, rfl⟩
  · show [Exchange.send c ((a.ctl d).reg (ρ x))] = _
    rw [h2]
  · show Told [Step.send d ⟨(a.ctl d).reg (ρ z), _, (a.ctl d).reg (ρ x)⟩ c false none] _ _ _ _
    rw [h1, h2, hz]
    exact .plain rfl rfl rfl rfl (fun _ _ _ => rfl) rfl

/-- *ask z*. -/
theorem At.ask {z : Nat} (hs : s = .ask z) : Comes code decl hw a d [] [] [.ask (R.num z)]
    (Lands G code decl hw ρ t W P w X L σ d [.ask (R.num z)] ⟨R, B, N, k, K, false⟩) := by
  subst hs
  have h1 := h.num (.head _)
  refine h.same (r := fun _ => some (.ask d _)) hG hl (.inl hg) .ask (fun n tl => .ask _) (fun _ => ?_)
    (fun _ => ?_) (fun _ => ⟨rfl, rfl, rfl⟩) fun _ _ hn hk => ⟨hn, hk, rfl⟩
  · show [Exchange.ask ((a.ctl d).reg (ρ z))] = _
    rw [h1]
  · show Told [Step.ask d ((a.ctl d).reg (ρ z))] _ _ _ _
    rw [h1]
    refine .one rfl rfl rfl rfl (fun e q n => ?_) rfl
    show (if d = e ∧ R.num z = q then n + 1 else n) = if e = d then n + List.count q [R.num z] else n
    by_cases he : e = d
    · rw [if_pos he, List.count_singleton]
      by_cases hq : R.num z = q
      · rw [if_pos ⟨he.symm, hq⟩, if_pos (beq_iff_eq.mpr hq)]
      · rw [if_neg fun h' => hq h'.2, if_neg fun h' => hq (beq_iff_eq.mp h')]
        rfl
    · rw [if_neg he, if_neg fun h' => he h'.1.symm]

/-- *assert r*. -/
theorem At.held {g : Nat} (hs : s = .assert g) (h0 : R.num g ≠ 0) : Comes code decl hw a d [] [(7, 1)] []
    (Lands G code decl hw ρ t W P w X L σ d [] ⟨R, B, N, k, K, false⟩) := by
  subst hs
  have h1 := h.num (.head _)
  refine h.same (r := fun _ => some (.clause d _)) hG hl (.inl hg) (.assert h0) (fun n tl => .assert _) (fun _ => rfl)
    (fun _ => ?_) (fun _ => ⟨rfl, rfl, rfl⟩) fun _ _ hn hk => ⟨hn, hk, rfl⟩
  show Told [Step.clause d (decide ((a.ctl d).reg (ρ g) ≠ 0))] _ _ _ _
  rw [h1, decide_eq_true h0]
  exact .plain rfl rfl rfl rfl (fun _ _ _ => rfl) rfl

end deeds

end Gabbro.Core.Lang.M0a.OnS.ByA
