module

public import Core.Lang.M0a.Proofs.Image.OnA.Place

/-
  The lines that do something, on machine A: each is one instruction with the deed of the line, a room at the place it
  has on machine S; before a look that finds an answer the outside sends it.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

/-- What a story gains by a step. -/
def lineOf (d : Option Deed) : List (Option Deed) := d.elim [] fun d => [some d]

variable {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {D : Domain} {u v : Mid}
  {A : List Nat} {a b : CSys} {R S : Regs} {B B' : Nat → Nat} {L L' : List (Nat × Nat)} {K : List KCode} {k : KCode}
  {s : Atom} {ev : List Exchange} {ds : List (Option Deed)}

/-- The instruction of a line does what the line means, and shows what its step shows. -/
theorem line_run {r : Nat → Option Step} {l : Ctl} (hc : Calm decl hw) (hn : Names ρ t W)
    (h : On code decl hw ρ t W D ⟨R, B, L, .atom s k, K, false⟩ A a) (hd : s.Does R ev S)
    (h1 : ∀ d tl, Exec hw a.ref 0 ((a.ctl 0).atJoin code) d tl (s.instr ρ) (r d) l)
    (h2 : ∀ d, shown a.ref (a.ctl 0) (r d) (s.instr ρ) = ev) (h3 : ∀ d, Says (r d).toList ds)
    (h4 : ∀ d rd b, b.ref = Step.apply (applyOpt a.ref (r d)) (.tick 0 d rd) → b.ctl 0 = l →
      Carries decl hw ρ W S b → Lies code ρ t W (b.ctl 0).pc k K →
      On code decl hw ρ t W D ⟨S, B', L', k, K, false⟩ (Lang.M0a.answered A ev) b) :
    Comes code decl hw ρ t W D a ds ⟨S, B', L', k, K, false⟩ (Lang.M0a.answered A ev) := by
  obtain ⟨hi, hr, hl⟩ := h.lies.atom
  obtain ⟨d, _, _, _, rd, b, h5, h6, h7, h8⟩ := act_run hc h.carries.world h.carries.ended hi h1
  rw [h2] at h6
  have hstop : s ≠ .stop := fun h => by rw [h] at hd; cases hd
  rcases did hc hn hstop hr h.carries h6 with ⟨S', h9, h10, h11⟩ | h9
  · rw [← does_det hd h9] at h10
    exact ⟨_, b, h5, voice_act (h3 d), (h4 d rd b h7 h8 h10 (by rw [h11]; exact hl)).stands rfl⟩
  · exact absurd h9 (does_sound hd)

/-- A line that leaves the rooms alone. -/
theorem line_same {r : Nat → Option Step} {l : Ctl} (hc : Calm decl hw) (hn : Names ρ t W)
    (h : On code decl hw ρ t W D ⟨R, B, L, .atom s k, K, false⟩ A a) (hd : s.Does R ev S)
    (h1 : ∀ d tl, Exec hw a.ref 0 ((a.ctl 0).atJoin code) d tl (s.instr ρ) (r d) l)
    (h2 : ∀ d, shown a.ref (a.ctl 0) (r d) (s.instr ρ) = ev) (h3 : ∀ d, Says (r d).toList ds)
    (h4 : ∀ d, (applyOpt a.ref (r d)).cells = a.ref.cells ∧ (applyOpt a.ref (r d)).received = a.ref.received ∧
      (applyOpt a.ref (r d)).dom 0 = a.ref.dom 0 ∧ (applyOpt a.ref (r d)).startDom 0 = a.ref.startDom 0)
    (h5 : l.cap = (a.ctl 0).cap) (h6 : ∀ r, S.arr r ≠ none → R.arr r ≠ none) (h7 : A ⊆ Lang.M0a.answered A ev) :
    Comes code decl hw ρ t W D a ds ⟨S, B, L, k, K, false⟩ (Lang.M0a.answered A ev) :=
  line_run hc hn h hd h1 h2 h3 fun d rd b hb hl hS hk => by
    have h8 := (h.move (v := ⟨S, B, L, k, K, false⟩) ⟨by rw [hb]; exact (h4 d).1, by rw [hb]; exact (h4 d).2.1,
      by rw [hb]; exact (h4 d).2.2⟩ hS (by rw [hl]; exact h5) h6 rfl rfl hk)
    exact { h8 with heard := fun m hm => h7 (h8.heard m hm) }

/-- The outside answers a question. -/
theorem hear_run {q w : Nat} (hc : Calm decl hw) (hn : Names ρ t W) (h : On code decl hw ρ t W D u A a)
    (hw' : w < wordBound) : ∃ b, ReachesBy (CStep code decl hw) a [some (.env (.recv 0 ⟨q, decl.qlabel q, w⟩))] b ∧
      On code decl hw ρ t W D u (q :: A) b ∧ (newestReceived b.ref 0 q).map Msg.payload = some w := by
  have hu := h.carries.world
  have ho : OutsideStep decl hw hw.confined hw.faults hw.crashes a.ref (.recv 0 ⟨q, decl.qlabel q, w⟩) :=
    ⟨by rw [hu.started]; rfl, rfl, hw', fun h => absurd (hc.random q) h⟩
  have hs := CStep.env (code := code) (ctl' := a.ctl) ho ⟨fun h => (by rcases h with h | h <;> cases h), fun _ => rfl⟩
  obtain ⟨h1, h2, h3⟩ := outside_world hu hc ho nofun nofun
  refine ⟨_, .cons _ hs (.refl _), ⟨h.carries.near hn (D := fun _ => False) ⟨h1, congrFun h3 0, h2,
    outside_firm hc ho nofun nofun, rfl, rfl, fun _ _ => rfl⟩ fun _ => False.elim, fun m hm => ?_, h.rooms, h.base,
    h.dom, h.lies⟩, ?_⟩
  · rcases List.mem_append.mp hm with hm | hm
    · exact List.mem_cons_of_mem _ (h.heard m hm)
    · rw [List.mem_singleton.mp hm]
      exact List.mem_cons_self
  · show Option.map _ (newestReceived (Step.apply a.ref (.recv 0 ⟨q, decl.qlabel q, w⟩)) 0 q) = _
    rw [newestReceived, show (Step.apply a.ref (.recv 0 ⟨q, decl.qlabel q, w⟩)).received =
      a.ref.received ++ [(0, ⟨q, decl.qlabel q, w⟩)] from rfl, List.filter_append,
      show [((0 : Ctx), (⟨q, decl.qlabel q, w⟩ : Msg))].filter (fun p => decide (p.1 = 0 ∧ p.2.qid = q)) =
        [(0, ⟨q, decl.qlabel q, w⟩)] from List.filter_cons_of_pos (decide_eq_true ⟨rfl, rfl⟩),
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl

theorem heard_none {q : Nat} {s : State} (h : ∀ m ∈ s.received, m.2.qid ∈ A) (hq : q ∉ A) :
    newestReceived s 0 q = none := by
  have : (s.received.filter fun p => decide (p.1 = 0 ∧ p.2.qid = q)) = [] :=
    List.filter_eq_nil_iff.mpr fun m hm hd => hq ((decide_eq_true_eq.mp hd).2 ▸ h m hm)
  rw [newestReceived, this]
  rfl

/-- A look for an answer. -/
theorem take_run {m p : Nat} {w : Option Nat} (hc : Calm decl hw) (hn : Names ρ t W)
    (h : On code decl hw ρ t W D ⟨R, B, L, .atom (.take m p) k, K, false⟩ A a) (hx : ∀ x ∈ w, x < wordBound)
    (hq : w = none → R.num p ∉ A) :
    Comes code decl hw ρ t W D a [some (.look (R.num p) w)] ⟨R.setMsg m w, B, L, k, K, false⟩
      (Lang.M0a.answered A [.look (R.num p) w]) := by
  have hp : ∀ {A b}, On code decl hw ρ t W D ⟨R, B, L, .atom (.take m p) k, K, false⟩ A b →
      (b.ctl 0).reg (ρ p) = R.num p := fun h => h.carries.num p (h.lies.atom.2.1 p (.tail _ (.head _)))
  have take : ∀ {A b}, On code decl hw ρ t W D ⟨R, B, L, .atom (.take m p) k, K, false⟩ A b →
      (newestReceived b.ref 0 (R.num p)).map Msg.payload = w → R.num p ∈ A ∨ w = none →
      Comes code decl hw ρ t W D b [] ⟨R.setMsg m w, B, L, k, K, false⟩ A := fun {A b} h h1 h2 => by
    have := line_same (ds := []) (r := fun _ => none) hc hn h (.take hx) (fun d tl => .take ..) (fun _ => by
      show [Exchange.look ((b.ctl 0).reg (ρ p)) _] = _
      rw [hp h, h1]) (fun _ => .nil) (fun _ => ⟨rfl, rfl, rfl, rfl⟩) rfl (fun _ => id) (by
        cases w with
        | none => exact List.Subset.refl _
        | some => exact List.subset_cons_self _ _)
    obtain ⟨es, c, h3, h4, h5⟩ := this
    refine ⟨es, c, h3, h4, h5.world, h5.dom, h5.over, fun ho => ?_⟩
    have h6 := h5.on ho
    refine { h6 with heard := fun x hx => ?_ }
    have h7 := h6.heard x hx
    cases w with
    | none => exact h7
    | some => exact (List.mem_cons.mp h7).elim (fun h => h ▸ h2.elim id nofun) id
  cases w with
  | none =>
    obtain ⟨es, c, h1, h2, h3⟩ := take h (by rw [heard_none h.heard (hq rfl)]; rfl) (.inr rfl)
    exact ⟨es, c, h1, ⟨⟨h2.shows.ex, h2.shows.marks, h2.shows.other, h2.shows.asks, h2.shows.sound⟩, h2.sound⟩, h3⟩
  | some x =>
    obtain ⟨b, h1, h2, h3⟩ := hear_run (q := R.num p) hc hn h (hx x rfl)
    obtain ⟨es, c, h4, h5, h6⟩ := take h2 h3 (.inl List.mem_cons_self)
    exact ⟨_, c, reaches_trans h1 h4, (voice_env says_heard).append h5, h6⟩

/-- The end of the program. -/
theorem stop_come (hc : Calm decl hw) (h : On code decl hw ρ t W D ⟨R, B, L, .atom .stop k, K, false⟩ A a) :
    Comes code decl hw ρ t W D a [] ⟨R, B, L, k, K, true⟩ A := by
  obtain ⟨d, _, _, _, rd, b, h1, h2, h3, _⟩ := act_run (r := fun _ => some (.endCtx 0 _)) hc h.carries.world
    h.carries.ended h.lies.atom.1 fun _ _ => .stop
  obtain ⟨_, _, h4, h5, _⟩ := stopped (decl := decl) hc h.carries.world h2 (.refl b)
  exact ⟨_, b, h1, voice_act (says_still rfl rfl rfl (fun _ _ => rfl) rfl), h5, by rw [h3]; exact h.dom, fun _ => h4,
    nofun⟩

end Gabbro.Core.Lang.M0a.OnS
