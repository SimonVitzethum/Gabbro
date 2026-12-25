module

public import Core.Lang.M0a.Proofs.Image.Cast.OnA.Here
public import Core.Lang.M0a.Proofs.Crew.Alive
public import Core.Lang.M0a.Proofs.Crew.Shelf

/-
  Where all contexts are on machine A while the lines of each go on (`Scene`), and that an instruction of one of them
  leaves the others where they are (`Scene.turn`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.ByA

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

/-- A cell of A is one of the places of the locks, at its own address `P l`, or a room of a context that runs. -/
def Roomed (P : Nat → Nat) (L : Ctx → Mid) (s : State) (b : Loc) (x : Ref.Cell) : Prop :=
  x.state = .live ∧ ((∃ l, lockOf s b x = some l ∧ b = P l) ∨
    (s.started (s.creator b x.gen) = true ∧ (L (s.creator b x.gen)).over = false ∧ lockOf s b x = none ∧ x.size ≠ 0 ∧
      (b, x.size) ∈ (L (s.creator b x.gen)).rooms))

/-- From the start `w` the run came to `a`, with the exchanges `X c` of each context `c`, which is at the line `L c`;
    `σ`
    is what the contexts left in the locks. -/
structure Scene (G : Rig) (code : Code) (decl : Decl) (hw : Hw) (ρ : Nat → Reg) (t : Reg) (W : List Nat) (P : Nat → Nat)
    (w : CSys) (X : Ctx → List Exchange) (L : Ctx → Mid) (σ : Shelf) (a : CSys) : Prop where
  crew : ∃ see, Crew G.toTeam (· ∈ G.crew) code decl hw w a X see
  alive : ∃ see, G.Alive code decl hw see a
  init : ∀ c ∈ G.crew, ∀ r, (w.ctl c).reg r = 0
  /-- Who runs not yet, or waits at the gate, is at its first line. -/
  first : ∀ c, a.ref.started c = false ∨ G.AtGate X c → L c = Mid.first (G.tree c) (Regs.begin (G.gifts c))
  here : ∀ c, a.ref.started c = true → ¬ G.AtGate X c → (L c).over = false →
    Here code decl hw ρ t W (G.room c) c (L c) a
  over : ∀ c, a.ref.started c = true → a.ref.ended c = (L c).over
  cells : ∀ b x, a.ref.cells b = some x → x.state ≠ .freed → Roomed P L a.ref b x
  shows : σ.Shows a.ref
  asked : ∀ c q, a.ref.askedBy.count (c, q) ≤ (asksOf (X c)).count q

/-- Each answer that arrived was taken by who it went to, and no context waits for a lock. -/
structure Heard (X : Ctx → List Exchange) (a : CSys) : Prop where
  took : ∀ m ∈ a.ref.received, m.2.qid ∈ Lang.M0a.answered [] (X m.1)
  calm : ∀ c l, a.ref.ticket c l = none

variable {G : Rig} {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {P : Nat → Nat}
  {w a b : CSys} {X : Ctx → List Exchange} {L : Ctx → Mid} {σ σ' : Shelf} {c d : Ctx} {u : Mid} {see : Ctx → List Nat}
  {i : Instr} {r : Option Step} {ev : List Exchange}

/-- A context that has all it relies on is at its first line. -/
theorem enter (hT : G.toTeam.Ok (· ∈ G.crew) code decl ρ t W) (hm : c ∈ G.crew) (hf : M0a.Fresh code a c (G.gifts c))
    (hs : a.ref.started c = true) (hw' : World decl hw.pageWords a.ref .many) (h0 : ∀ r, (a.ctl c).reg r = 0) :
    Here code decl hw ρ t W (G.room c) c (Mid.first (G.tree c) (Regs.begin (G.gifts c))) a where
  whole := by
    have h := hf.whole hs hw' ρ W (G.room c)
    have h1 : foundBy ρ a c (G.gifts c) = Regs.begin (G.gifts c) := by
      rw [foundBy, show (fun r => (a.ctl c).reg (ρ r)) = fun _ => 0 from funext fun r => h0 _]
      rfl
    rwa [h1] at h
  base r _ hn := absurd rfl hn
  lies := by
    rw [hf.pc]
    exact ⟨⟨_, hT.holding c hm⟩, hT.regs c hm, trivial⟩

/-- The exchanges after an instruction of a context. -/
theorem crew_turn (hG : G.Ok code decl hw ρ t W) (h : Crew G.toTeam (· ∈ G.crew) code decl hw w a X see) {y : Bool}
    {n cell x : Nat} {rd : Bool} (hs : CStep code decl hw a (some (.act d r y n cell x rd)) b)
    (hev : shown a.ref (a.ctl d) r i d = ev) (hi : code.instr (a.ctl d).pc = some i)
    (hpc : ev ≠ [] → (b.ctl d).pc ≠ (a.ctl d).pc) :
    ∃ see', Crew G.toTeam (· ∈ G.crew) code decl hw w b (upd X d (X d ++ ev)) see' := by
  obtain ⟨X', h1, h2⟩ := h.step hG.ok hG.calm hs fun hn => hn.elim nofun nofun
  refine ⟨_, (?_ : X' = _) ▸ h1⟩
  rcases h2 with ⟨rfl, _, _, h3⟩ | ⟨d', i', ev', _, _, h3, _, h4, _, _, _, _, _, _, h5, h6⟩
  · have : ev = [] := Classical.byContradiction fun hn => hpc hn (h3 d)
    rw [this, List.append_nil]
    funext c
    rw [upd]
    split
    · rename_i hc; rw [hc]
    · rfl
  · cases h5
    rw [hi] at h3
    cases h3
    rw [h4, h6, hev]

theorem exec_quiet {s : State} {l l' : Ctl} {n : Nat} {tl : List (Ctx × Nat)} (h : Exec hw s d l n tl i r l') :
    (applyOpt s r).received = s.received := by cases h <;> rfl

theorem exec_asks {s : State} {l l' : Ctl} {n : Nat} {tl : List (Ctx × Nat)} (h : Exec hw s d l n tl i r l')
    (hf : TeamForm i) (c q : Nat) : (applyOpt s r).askedBy.count (c, q) ≤
      s.askedBy.count (c, q) + if c = d then (asksOf (shown s l r i d)).count q else 0 := by
  cases h with
  | ask k =>
    show (s.askedBy ++ [(d, l.reg k)]).count (c, q) ≤ _ + if c = d then [l.reg k].count q else 0
    rw [List.count_append]
    refine Nat.add_le_add_left ?_ _
    split
    · rename_i hc
      rw [hc, List.count_singleton, List.count_singleton]
      by_cases hq : l.reg k = q
      · rw [hq, if_pos (beq_self_eq_true _), if_pos (beq_self_eq_true _)]
      · rw [if_neg fun he => hq (congrArg Prod.snd (beq_iff_eq.mp he))]
        exact Nat.zero_le _
    · rename_i hc
      rw [List.count_singleton, if_neg fun he => hc (congrArg Prod.fst (beq_iff_eq.mp he)).symm]
  | _ => first | exact hf.elim | exact Nat.le_add_right _ _

/-- **An instruction of one context** leaves the others where they are; a context it starts is at its first line. -/
theorem Scene.turn (hG : G.Ok code decl hw ρ t W) (h : Scene G code decl hw ρ t W P w X L σ a)
    (hsd : a.ref.started d = true) (hed : a.ref.ended d = false) {y : Bool} {n cell x : Nat} {rd : Bool}
    (hs : CStep code decl hw a (some (.act d r y n cell x rd)) b) (hi : code.instr (a.ctl d).pc = some i)
    (ha : Acts code hw a i ev b d) (hev : shown a.ref (a.ctl d) r i d = ev) (hctl : ∀ e, e ≠ d → b.ctl e = a.ctl e)
    (hpc : ev ≠ [] → (b.ctl d).pc ≠ (a.ctl d).pc) (h1 : G.AtGate (upd X d (X d ++ ev)) d → u = L d)
    (h2 : ¬ G.AtGate (upd X d (X d ++ ev)) d → u.over = false → Here code decl hw ρ t W (G.room d) d u b)
    (h3 : b.ref.ended d = u.over)
    (h4 : ∀ b' x, b.ref.cells b' = some x → x.state ≠ .freed → Roomed P (upd L d u) b.ref b' x)
    (h5 : σ'.Shows b.ref) : Scene G code decl hw ρ t W P w (upd X d (X d ++ ev)) (upd L d u) σ' b := by
  obtain ⟨see, hc⟩ := h.crew
  obtain ⟨see', hc'⟩ := crew_turn hG hc hs hev hi hpc
  obtain ⟨g1, g2, g3, _, g4⟩ := hc.act hG.ok hG.calm hsd hed hi ha
  have hstart : ∀ c, b.ref.started c = true ↔ a.ref.started c = true ∨ c ∈ startsOf ev := fun c => by
    obtain ⟨g, tl, r', rd', k1, k2, k3, _⟩ := ha
    have := exec_started k1 c
    rw [k3, k2]
    exact this
  have hnames := hG.ok.names
  have hX : ∀ c, c ≠ d → upd X d (X d ++ ev) c = X c := fun c hcd => if_neg hcd
  have hL : ∀ c, c ≠ d → upd L d u c = L c := fun c hcd => if_neg hcd
  have hat : ∀ c, c ≠ d → (G.AtGate (upd X d (X d ++ ev)) c ↔ G.AtGate X c) := fun c hcd => by
    rw [Team.AtGate, Team.AtGate, hX c hcd]
  have hto : ∀ c, ¬ G.AtGate X c → ∀ l, .hand l c ∉ ev := fun c hg l hl => hg (g4 l c hl).2.2.2.2.2.1.2
  -- a context that this instruction starts
  have new : ∀ c, c ≠ d → a.ref.started c = false → b.ref.started c = true →
      L c = Mid.first (G.tree c) (Regs.begin (G.gifts c)) ∧ X c = [] ∧ c ∈ G.crew ∧ M0a.Fresh code b c [] ∧
        ∀ r, (b.ctl c).reg r = 0 := fun c hcd hn hs' => by
    have hin := ((hstart c).mp hs').resolve_left (by rw [hn]; exact nofun)
    have hm := (g3 c hin).1
    obtain ⟨k1, k2⟩ := hc.idle c (.inl hn)
    obtain ⟨k2, k3⟩ := k2 hm
    rw [hc.emptied hn] at k2
    have hne : ∀ l, .hand l c ∉ ev := fun l hl => by
      rw [(g4 l c hl).1] at hin
      cases hin
    exact ⟨h.first c (.inl hn), k1, hm, k2.aside ((g2 c hcd hne).2 hn) (absurd rfl)
      (by rw [hctl c hcd]; exact ⟨rfl, rfl, rfl⟩), fun r => by rw [hctl c hcd, k3]; exact h.init c hm r⟩
  refine ⟨⟨see', hc'⟩, h.alive.elim fun _ hx => ⟨_, (hx.step hG hs).1⟩, h.init, fun c hv => ?_, fun c hv hg ho => ?_,
    fun c hv => ?_, h4, h5, fun c q => ?_⟩
  · by_cases hcd : c = d
    · subst hcd
      have hg := hv.resolve_left (by rw [(hstart c).mpr (.inl hsd)]; exact nofun)
      rw [upd, if_pos rfl, h1 hg]
      refine h.first c (.inr ⟨hg.1, ?_⟩)
      have := hg.2
      rw [upd, if_pos rfl] at this
      exact (List.append_eq_nil_iff.mp this).1
    · rw [hL c hcd]
      refine h.first c (hv.imp (fun hv => Bool.eq_false_iff.mpr fun hx => ?_) (hat c hcd).mp)
      rw [(hstart c).mpr (.inl hx)] at hv
      cases hv
  · by_cases hcd : c = d
    · subst hcd
      rw [show upd L c u c = u from if_pos rfl] at ho ⊢
      exact h2 hg ho
    · rw [hL c hcd] at ho ⊢
      have hg' := fun hx => hg ((hat c hcd).mpr hx)
      cases hsa : a.ref.started c with
      | true =>
        exact (h.here c hsa hg' ho).aside hnames ((g2 c hcd (hto c hg')).1 hsa) g1 (hctl c hcd)
      | false =>
        obtain ⟨k1, k2, k3, k4, k5⟩ := new c hcd hsa hv
        have hgs : G.gifts c = [] := Classical.byContradiction fun hx => hg' ⟨hx, k2⟩
        rw [k1]
        exact enter hG.ok k3 (by rw [hgs]; exact k4) hv g1 k5
  · by_cases hcd : c = d
    · subst hcd
      rw [h3, show upd L c u c = u from if_pos rfl]
    · rw [hL c hcd]
      cases hsa : a.ref.started c with
      | false =>
        obtain ⟨k1, _, _, k4, _⟩ := new c hcd hsa hv
        rw [k1, k4.ended]
        rfl
      | true =>
        rw [← h.over c hsa]
        by_cases hx : ∃ l, .hand l c ∈ ev
        · obtain ⟨l, hl⟩ := hx
          exact (g4 l c hl).2.2.2.2.2.2.choose_spec.2.2.2.2.2
        · exact ((g2 c hcd fun l hl => hx ⟨l, hl⟩).1 hsa).ended
  · obtain ⟨g, tl, r', rd', k1, k2, k3, _⟩ := ha
    have k4 := exec_asks k1 (hG.ok.form hi) c q
    rw [k2]
    refine Nat.le_trans k4 ?_
    rw [show shown a.ref ((a.ctl d).atJoin code) r' i d = ev from k3.symm]
    by_cases hcd : c = d
    · subst hcd
      rw [if_pos rfl, upd, if_pos rfl, asksOf_append, List.count_append]
      exact Nat.add_le_add_right (h.asked c q) _
    · rw [if_neg hcd, hX c hcd]
      exact h.asked c q

/-- The cells as before, and the rooms too. -/
theorem Scene.kept (h : Scene G code decl hw ρ t W P w X L σ a)
    (hs : ∀ c, a.ref.started c = true → b.ref.started c = true)
    (h1 : b.ref.cells = a.ref.cells) (h2 : b.ref.creator = a.ref.creator) (h3 : u.over = false)
    (h4 : u.rooms = (L d).rooms) : ∀ b' x, b.ref.cells b' = some x → x.state ≠ .freed →
      Roomed P (upd L d u) b.ref b' x := fun b' x hx hn => by
  rw [h1] at hx
  have hl : lockOf b.ref b' x = lockOf a.ref b' x := lockOf_eq (by rw [h2])
  refine (h.cells b' x hx hn).imp_right (.imp (fun ⟨l, k1, k2⟩ => ⟨l, hl.trans k1, k2⟩) fun ⟨k1, k2, k3, k4, k5⟩ => ?_)
  rw [h2]
  refine ⟨hs _ k1, ?_, hl.trans k3, k4, ?_⟩ <;> rw [upd] <;> split
  · exact h3
  · exact k2
  · rename_i hc
    rw [h4, ← hc]
    exact k5
  · exact k5

/-- No instruction changes the answers that came. -/
theorem acts_quiet (ha : Acts code hw a i ev b d) : b.ref.received = a.ref.received := by
  obtain ⟨g, tl, r', rd', k1, k2, _⟩ := ha
  rw [k2]
  exact exec_quiet k1

end Gabbro.Core.Lang.M0a.OnS.ByA
