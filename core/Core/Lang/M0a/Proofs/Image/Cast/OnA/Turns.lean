module

public import Core.Lang.M0a.Proofs.Image.Cast.OnA.Same

/-
  What is no line of its own on machine A, or more than one step of it: a look for an answer, which arrives right before
  it is taken; the turn a context draws before it takes a lock; the end of a context; the start of the program, and a
  crash, which leads back to it.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.ByA

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

variable {G : Rig} {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {P : Nat → Nat}
  {w a b : CSys} {X : Ctx → List Exchange} {L : Ctx → Mid} {σ : Shelf} {d : Ctx} {u : Mid} {R : Regs} {B : Nat → Nat}
  {N : List (Nat × Nat)} {s : Atom} {k : KCode} {K : List KCode} {q x : Nat}

theorem upd_line (h : L d = u) : upd L d u = L := by rw [← h]; exact upd_same L d

/-- What a context asked it asked once. -/
theorem Scene.once (hG : G.Ok code decl hw ρ t W) (h : Scene G code decl hw ρ t W P w X L σ a) (c : Ctx) :
    a.ref.askedBy.count (c, q) ≤ 1 := by
  refine Nat.le_trans (h.asked c q) ?_
  by_cases hn : X c = []
  · rw [hn]
    exact Nat.zero_le _
  · obtain ⟨see, hc⟩ := h.crew
    obtain ⟨_, h1, h2, o, h3⟩ := hc.lined hG.ok hG.calm hn
    exact List.nodup_iff_count.mp (hG.uses c h1 h2 h3).2.2 q

/-- **The outside answers a question** of a context. -/
theorem At.hears (hG : G.Ok code decl hw ρ t W) (h : At G code decl hw ρ t W P w X L σ d u a) (hx : x < wordBound) :
    ∃ b, CStep code decl hw a (some (.env (.recv d ⟨q, decl.qlabel q, x⟩))) b ∧ Scene G code decl hw ρ t W P w X L σ b ∧
      b.ref.received = a.ref.received ++ [(d, ⟨q, decl.qlabel q, x⟩)] ∧ b.ref.ticket = a.ref.ticket ∧
      b.ref.started d = true ∧
      Here code decl hw ρ t W (G.room d) d u b ∧ shownAnswer b.ref d q = some ⟨q, decl.qlabel q, x⟩ := by
  have ho : OutsideStep decl hw hw.confined hw.faults hw.crashes a.ref (.recv d ⟨q, decl.qlabel q, x⟩) :=
    ⟨h.started, rfl, hx, fun h => absurd (hG.calm.random q) h⟩
  have hs := CStep.env (code := code) (ctl' := a.ctl) ho ⟨fun h => (by rcases h with h | h <;> cases h), fun _ => rfl⟩
  obtain ⟨see, hc⟩ := h.scene.crew
  obtain ⟨X', h1, h2⟩ := hc.step hG.ok hG.calm hs fun hn => by rcases hn with hn | hn <;> cases hn
  have h3 : X' = X := by
    rcases h2 with ⟨h2, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h2, _⟩
    · exact h2
    · cases h2
  rw [h3] at h1
  have hl : Late a.ref (Step.apply a.ref (.recv d ⟨q, decl.qlabel q, x⟩)) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hh := h.here.aside (b := ⟨Step.apply a.ref (.recv d ⟨q, decl.qlabel q, x⟩), a.ctl, a.uarch, a.timeline⟩)
    hG.ok.names (M0a.Aside.same rfl rfl rfl rfl rfl) h1.world rfl
  refine ⟨_, hs, ?_, rfl, rfl, h.started, hh, (shown_closed fun ho => ?_).trans ?_⟩
  · have := h.scene.late (d := d) (v := u) ⟨_, h1⟩ (h.scene.alive.elim fun _ hx => ⟨_, (hx.step hG hs).1⟩)
      hG.ok.names hl (fun _ _ => rfl) (fun _ _ => h.line.symm) (fun _ _ _ => hh) (fun _ => h.line.symm) (by rw [h.line])
      (by rw [h.line])
    rwa [upd_line h.line] at this
  · refine Nat.not_lt.mpr (Nat.le_trans (h.scene.once hG d) ?_) ho
    exact List.countP_pos_iff.mpr ⟨(d, _), List.mem_append_right _ (List.mem_singleton_self _),
      Bool.and_eq_true_iff.mpr ⟨beq_self_eq_true _, beq_self_eq_true _⟩⟩
  · rw [newestReceived, show (Step.apply a.ref (.recv d ⟨q, decl.qlabel q, x⟩)).received = a.ref.received ++
      [(d, ⟨q, decl.qlabel q, x⟩)] from rfl, List.filter_append,
      show [(d, (⟨q, decl.qlabel q, x⟩ : Msg))].filter (fun p => decide (p.1 = d ∧ p.2.qid = q)) = [(d, _)] from
        List.filter_cons_of_pos (decide_eq_true ⟨rfl, rfl⟩), List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl

theorem told_hears {m : Msg} : Told [Step.recv d m] d [(d, false, 0, m.qid, m.payload, [])] [] [] :=
  .plain rfl rfl rfl rfl (fun _ _ _ => rfl) rfl

/-- *take m p*: a look for an answer finds the one that arrives now, or none where none was found before. -/
theorem At.looks {m p : Nat} {v : Option Nat} (hG : G.Ok code decl hw ρ t W)
    (h : At G code decl hw ρ t W P w X L σ d ⟨R, B, N, .atom (.take m p) k, K, false⟩ a)
    (hl : Lawful decl .many d (G.room d) R (.take m p)) (hg : ¬ G.AtGate X d) (hv : ∀ x ∈ v, x < wordBound)
    (hq : v = none → R.num p ∉ Lang.M0a.answered [] (X d)) :
    Comes code decl hw a d (v.elim [] fun x => [(d, false, 0, R.num p, x, [])]) [] [.look (R.num p) v]
      (Lands G code decl hw ρ t W P w X L σ d [.look (R.num p) v] ⟨R.setMsg m v, B, N, k, K, false⟩) := by
  have look : ∀ {a}, Scene G code decl hw ρ t W P w X L σ a → a.ref.started d = true →
      Here code decl hw ρ t W (G.room d) d ⟨R, B, N, .atom (.take m p) k, K, false⟩ a →
      (shownAnswer a.ref d (R.num p)).map Msg.payload = v → Comes code decl hw a d [] [] [.look (R.num p) v] fun b =>
        Scene G code decl hw ρ t W P w (upd X d (X d ++ [.look (R.num p) v]))
          (upd L d ⟨R.setMsg m v, B, N, k, K, false⟩)
          σ b ∧ b.ref.received = a.ref.received ∧ b.ref.ticket = a.ref.ticket := fun {a} h1 h2 h3 h4 => by
    have hp : (a.ctl d).reg (ρ p) = R.num p := h3.carries.num p (h3.lies.atom.2.1 p (.tail _ (.head _)))
    refine (h1.line (r := fun _ => none) hG h2 h3 (.take hv) hl (fun _ _ => .take ..) (fun _ => ?_) (fun _ => .nil)
      (gate_off (.inl hg)) fun n rd b hb _ hs => ⟨fun g hg hn hk => h3.base g hg hn hk, h1.kept hs (by rw [hb]; rfl)
        (by rw [hb]; rfl) rfl (by rw [h.line])⟩) |>.mono fun b hb => ⟨hb.1, hb.2.1, hb.2.2.elim fun _ hx => hx⟩
    show [Exchange.look ((a.ctl d).reg (ρ p)) _] = _
    rw [hp, h4]
  cases v with
  | none =>
    refine (look h.scene h.started h.here ?_).mono fun b hb =>
      ⟨hb.1, h.heard.more hb.2.1 fun c l => by rw [hb.2.2]; exact h.heard.calm c l⟩
    have : (a.ref.received.filter fun r => decide (r.1 = d ∧ r.2.qid = R.num p)) = [] :=
      List.filter_eq_nil_iff.mpr fun r hr hd => by
        obtain ⟨h1, h2⟩ := decide_eq_true_eq.mp hd
        have := h.heard.took r hr
        rw [h1, h2] at this
        exact hq rfl this
    rw [shown_none_iff.mpr (.inr (by rw [newestReceived, this]; rfl))]
    rfl
  | some x =>
    obtain ⟨b, h1, h2, h3, ht, h4, h5, h6⟩ := h.hears (q := R.num p) hG (hv x rfl)
    obtain ⟨es, c, h7, g7, h8, h9, h10, h11⟩ := look h2 h4 h5 (by rw [h6]; rfl)
    refine ⟨_, c, .cons _ h1 h7, .step h1 (fun h => by rcases h with h | h <;> cases h) g7,
      (Tells.env told_hears).append h8, h9, fun r hr => ?_,
      fun c l => by rw [h11, ht]; exact h.heard.calm c l⟩
    rw [h10, h3] at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact (h.heard.more (ev := [.look (R.num p) (some x)]) (b := a) rfl h.heard.calm).took r hr
    · rw [List.mem_singleton.mp hr]
      show R.num p ∈ Lang.M0a.answered [] (upd X d (X d ++ _) d)
      rw [upd, if_pos rfl, answered_append]
      exact .head _

/-- **A context draws its turn** for a lock it is at; at the gate too. -/
theorem At.draws {l n : Nat} {on : (Extra.lock l n).on = true} (hG : G.Ok code decl hw ρ t W)
    (h : At G code decl hw ρ t W P w X L σ d ⟨R, B, N, .atom (.more (.lock l n) on) k, K, false⟩ a) :
    ∃ es b, ReachesBy (CStep code decl hw) a es b ∧ GoesAll code decl hw es.length a [] b ∧
      Tells es d [] [] [] ∧ Scene G code decl hw ρ t W P w X L σ b ∧
      Here code decl hw ρ t W (G.room d) d ⟨R, B, N, .atom (.more (.lock l n) on) k, K, false⟩ b ∧
        b.ref.received = a.ref.received ∧ Late a.ref b.ref ∧ b.ref.serving = a.ref.serving ∧
          b.ref.ticket = upd a.ref.ticket d (upd (a.ref.ticket d) l (some (a.ref.nextTicket l))) := by
  have ho := hG.ok.inside d (h.scene.crew.elim fun _ hc => hc.member d h.started)
  have hi := h.here.lies.atom.1
  obtain ⟨n', y, cell, x, rd, b, g1, _, g3, g4, g5⟩ := act_any (r := fun _ => some (.lockWait d l))
    (h.here.carries.awake ho) hi fun _ _ => .lockWait l n (h.heard.calm d l)
  have hl : Late a.ref b.ref := by rw [g3]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨see, hc⟩ := h.scene.crew
  obtain ⟨see', hc'⟩ := crew_turn (ev := []) hG hc g1 rfl hi (absurd rfl)
  rw [List.append_nil, upd_same] at hc'
  have hA : M0a.Aside a.ref b.ref d := .same (congrFun hl.ended d) hl.cells hl.creator hl.word (congrFun hl.held d)
    (h5 := hl.locks) (h6 := fun hx => by rw [hl.started]; exact hx)
  have hh : Here code decl hw ρ t W (G.room d) d ⟨R, B, N, .atom (.more (.lock l n) on) k, K, false⟩ b :=
    h.here.near (Q := fun _ => False) hG.ok.names ⟨hc'.world, hA.ended, hA.kept, hA.firm, by rw [g4]; rfl,
      by rw [g4]; rfl, fun _ _ => by rw [g4]; rfl⟩ (fun _ => False.elim) (by rw [g4]; exact h.here.lies)
  have hs := h.scene.late (d := d) (v := ⟨R, B, N, .atom (.more (.lock l n) on) k, K, false⟩) ⟨_, hc'⟩
    (h.scene.alive.elim fun _ hx => ⟨_, (hx.step hG g1).1⟩) hG.ok.names hl g5 (fun _ _ => h.line.symm) (fun _ _ _ => hh)
    (fun _ => h.line.symm) (by rw [h.line]) (by rw [h.line])
  rw [upd_line h.line] at hs
  exact ⟨_, b, .cons _ g1 (.refl _), .one (ev := []) g1 hi rfl, .act (x := some (.lockWait d l))
    (.plain rfl rfl rfl rfl (fun _ _ _ => rfl) rfl), hs, hh, by rw [g3]; rfl, hl, by rw [g3]; rfl, by rw [g3]; rfl⟩

/-- *stop*: the context ends, without a room left; `N` may name rooms it gave back. -/
theorem At.ends (hG : G.Ok code decl hw ρ t W)
    (h : At G code decl hw ρ t W P w X L σ d ⟨R, B, N, .atom .stop k, K, false⟩ a)
    (hl : Lawful decl .many d (G.room d) R .stop) (hg : ¬ G.AtGate X d) :
    Comes code decl hw a d [] [] [] (Lands G code decl hw ρ t W P w X L σ d [] ⟨R, B, N, k, K, true⟩) := by
  have hm := h.scene.crew.elim fun _ hc => hc.member d h.started
  have ho := hG.ok.inside d hm
  obtain ⟨hi, hr, _⟩ := h.here.lies.atom
  obtain ⟨n, y, cell, x, rd, b, g1, g2, g3, g4, g5⟩ := act_any (r := fun _ => some (.endCtx d _))
    (h.here.carries.awake ho) hi fun _ _ => .stop
  have g2 := g2 id
  obtain ⟨_, _, h4, h5, _⟩ := stopped (decl := decl) hG.calm h.here.carries.world g2 (.refl b) ho
  refine did_tells (r := some (.endCtx d _)) (i := .stop) (.plain rfl rfl rfl rfl (fun _ _ _ => rfl) rfl) g1 hi rfl
      ⟨h.scene.turn hG h.started
    h.here.carries.ended g1 hi g2 rfl g5 (absurd rfl) (fun hx => absurd hx (gate_off (.inl hg))) nofun h4
    (fun b' y hy hn => ?_) (line_shows (a := .stop) hG.calm hr h.here.carries hl.1.1 g2 h.scene.shows).2,
      h.heard.more (acts_quiet g2) fun c l => by rw [g3]; exact h.heard.calm c l⟩
  have hc : b.ref.cells = a.ref.cells := by rw [g3]; rfl
  have hc' : b.ref.creator = a.ref.creator := by rw [g3]; rfl
  have hs : b.ref.started = a.ref.started := by rw [g3]; rfl
  rw [hc] at hy
  obtain ⟨h6, h7⟩ := h.scene.cells b' y hy hn
  have hk : lockOf b.ref b' y = lockOf a.ref b' y := lockOf_eq (by rw [hc'])
  refine ⟨h6, h7.imp (fun ⟨l, k1, k2⟩ => ⟨l, hk.trans k1, k2⟩) fun ⟨k1, k2, k3, k4, k5⟩ => ?_⟩
  rw [hc', hs]
  have hne : a.ref.creator b' y.gen ≠ d := fun he => by
    obtain ⟨g, _, hn, _⟩ := h.here.whole.2.cover b' y ⟨hy, h6, by rw [owner, k3, he]⟩
    exact hn (hl.1.2.1 g)
  rw [show upd L d (⟨R, B, N, k, K, true⟩ : Mid) (a.ref.creator b' y.gen) = L (a.ref.creator b' y.gen) from if_neg hne]
  exact ⟨k1, k2, hk.trans k3, k4, k5⟩

/-- **The start of the program**: context 0 is at its first line, and no other one runs. -/
theorem Scene.begin {see : Ctx → List Nat} (hG : G.Ok code decl hw ρ t W) (h1 : World decl hw.pageWords a.ref .many)
    (h2 : ∀ c, a.ref.started c = decide (c = 0)) (h3 : ∀ c ∈ G.crew, M0a.Fresh code a c [])
    (h4 : ∀ c ∈ G.crew, ∀ r, (a.ctl c).reg r = 0) (h5 : a.ref.askedBy = []) (h6 : a.ref.received = [])
    (h7 : ∀ l, a.ref.locks l = none) (h8 : ∀ b x, a.ref.cells b = some x → x.state = .freed)
    (h9 : G.Alive code decl hw see a) (h10 : ∀ c l, a.ref.ticket c l = none) :
    Scene G code decl hw ρ t W P a (fun _ => [])
      (fun c => Mid.first (G.tree c) (Regs.begin (G.gifts c))) Shelf.new a ∧ Heard (fun _ => []) a := by
  refine ⟨⟨⟨_, .start h1 h2 hG.ok h3 h5⟩, ⟨_, h9⟩, h4, fun _ _ => rfl, fun c hs _ _ => ?_, fun c hs => ?_,
    fun b x hx hn => absurd (h8 b x hx) hn, ⟨fun l => by rw [h7]; rfl, fun l b x hx => ?_⟩, fun c q => ?_⟩,
      fun m hm => ?_, h10⟩
  · rw [h2] at hs
    cases decide_eq_true_eq.mp hs
    have := h3 0 hG.ok.main
    exact enter hG.ok hG.ok.main (by rw [hG.ok.empty]; exact this) (by rw [h2]; rfl) h1 (h4 0 hG.ok.main)
  · rw [h2] at hs
    cases decide_eq_true_eq.mp hs
    exact (h3 0 hG.ok.main).ended
  · have := hx.2.1
    rw [h8 b x hx.1] at this
    cases this
  · rw [h5]
    exact Nat.zero_le _
  · rw [h6] at hm
    cases hm

/-- **A crash** leads back to the start of the program. -/
theorem Scene.crash (hG : G.Ok code decl hw ρ t W) (h : Scene G code decl hw ρ t W P w X L σ a)
    (hr : hw.crashes = true) :
    ∃ b, CStep code decl hw a (some (.env .crash)) b ∧ Scene G code decl hw ρ t W P b (fun _ => [])
      (fun c => Mid.first (G.tree c) (Regs.begin (G.gifts c))) Shelf.new b ∧ Heard (fun _ => []) b := by
  have hs : CStep code decl hw a (some (.env .crash)) ⟨Step.apply a.ref .crash, Ctl.init code, a.uarch, a.timeline⟩ :=
    .env (.inl hr) ⟨fun _ _ => .inr rfl, fun h => absurd rfl h.1⟩
  obtain ⟨see, hc⟩ := h.crew
  have hf : ∀ b x, (Step.apply a.ref .crash).cells b = some x → x.state = .freed := fun b x hx => by
    obtain ⟨y, _, rfl⟩ := Option.map_eq_some_iff.mp hx
    rfl
  obtain ⟨h1, _⟩ := bare_world (decl := decl) (s := Step.apply a.ref .crash) hc.world.main (fun _ => rfl)
    hc.world.durable hf (fun _ => rfl) rfl rfl (fun _ => rfl) hw.pageWords
  refine ⟨_, hs, h.alive.elim fun _ hx => Scene.begin hG (h1.many hG.calm.main) (fun _ => rfl) (fun c _ => ?_)
    (fun _ _ _ => rfl) rfl rfl (fun _ => rfl) hf (hx.step hG hs).1 fun _ _ => rfl⟩
  refine .of_ctl rfl (fun b x hx => ?_) (.inr rfl) nofun fun _ => bare_place hf
  have := hx.2.1
  rw [hf b x hx.1] at this
  cases this

end Gabbro.Core.Lang.M0a.OnS.ByA
