module

public import Core.Lang.M0a.Proofs.Crew.Team

/-
  A run of a program of several contexts: each started one stands in its own lines, as if it ran alone, and each other
  one is as the start of the program left it. This holds in every state a run without a crash comes to.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {u v w x : CSys}
  {c d : Ctx} {mem : Ctx → Prop} {T : Team} {tr : Ctx → List Exchange} {see : Ctx → List Nat}

/-- Context `c` relies on places of locks and did not take the gate yet. -/
def Team.AtGate (T : Team) (tr : Ctx → List Exchange) (c : Ctx) : Prop := T.gifts c ≠ [] ∧ tr c = []

/-- From the start `w` of the program the run came to `v`, with the exchanges `tr c` of each context `c`,
    which knows the
    points `see c` to be marked. -/
structure Crew (T : Team) (mem : Ctx → Prop) (code : Code) (decl : Decl) (hw : Hw) (w v : CSys)
    (tr : Ctx → List Exchange) (see : Ctx → List Nat) : Prop where
  world : World decl hw.pageWords v.ref .many
  member : ∀ c, v.ref.started c = true → mem c
  /-- A started context that is past the gate: since its start, or since it came through the gate, a run as this context
      sees it, from the registers it had at `w`. -/
  walk : ∀ c, v.ref.started c = true → ¬ T.AtGate tr c → ∃ n u, Fresh code u c (T.gifts c) ∧ (u.ref.started c = true ∧
    World decl hw.pageWords u.ref .many) ∧
    (u.ctl c).reg = (w.ctl c).reg ∧ Walk code decl hw c .many n u (tr c) v
  /-- Any other context is as it was at `w`, but for the handles it was given. -/
  idle : ∀ c, v.ref.started c = false ∨ T.AtGate tr c → tr c = [] ∧
    (mem c → Fresh code v c (handsTo c (tr (T.owner c))) ∧ (v.ctl c).reg = (w.ctl c).reg)
  /-- Who holds the gate. -/
  gated : ∀ d, Gated (tr d) → ∃ r, v.ref.locks 0 = some (d, r)
  behind : ∀ d c, Enclosed (tr d) c → T.gifts c ≠ [] → tr c = []
  /-- Only started contexts were given handles. -/
  handed : ∀ d l c, .hand l c ∈ tr d → v.ref.started c = true
  /-- The started contexts are context 0 and those the exchanges of some context started. -/
  started : ∀ c, v.ref.started c = true ↔ c = 0 ∨ ∃ d, c ∈ startsOf (tr d)
  /-- Each asked question is one of the exchanges of who asked it. -/
  asked : ∀ c q, (c, q) ∈ v.ref.askedBy → q ∈ asksOf (tr c)
  /-- A started context knows the points it marked and those it relies on. -/
  known : ∀ c, v.ref.started c = true → ∀ p, .mark p ∈ tr c ∨ p ∈ T.needs c → p ∈ see c
  /-- Who was waited for has ended. -/
  waited : ∀ d c, .wait c ∈ tr d → v.ref.started c = true ∧ v.ref.ended c = true

/-- The start of a program is a run of no steps. -/
theorem Crew.start (hw' : World decl hw.pageWords w.ref .many) (hs : ∀ c, w.ref.started c = decide (c = 0))
    (hT : T.Ok mem code decl ρ t W) (hf : ∀ c, mem c → Fresh code w c []) (ha : w.ref.askedBy = []) :
    Crew T mem code decl hw w w (fun _ => []) fun _ => [] where
  world := hw'
  member c hc := by
    rw [hs] at hc
    cases decide_eq_true_eq.mp hc
    exact hT.main
  walk c hc _ := by
    rw [hs] at hc
    cases decide_eq_true_eq.mp hc
    exact ⟨0, w, by rw [hT.empty]; exact hf 0 hT.main, ⟨by rw [hs]; rfl, hw'⟩, rfl, .refl w⟩
  gated d h := by
    obtain ⟨t1, _, _, h, _⟩ := h
    cases t1 <;> cases h
  behind _ _ _ _ := rfl
  handed _ _ _ h := by cases h
  idle c _ := ⟨rfl, fun hc => ⟨hf c hc, rfl⟩⟩
  started c := by
    rw [hs, decide_eq_true_eq]
    exact ⟨.inl, fun h => h.elim id fun ⟨_, h⟩ => by cases h⟩
  asked c q h := by rw [ha] at h; cases h
  known c hc p h := by
    rw [hs] at hc
    rw [decide_eq_true_eq.mp hc, hT.bare] at h
    exact h.elim nofun nofun
  waited _ _ h := by cases h

/-- A context at the gate takes it with its first instruction, and only while it is open. -/
theorem Crew.at_gate (hT : T.Ok mem code decl ρ t W) (h : Crew T mem code decl hw w v tr see)
    (hs : v.ref.started c = true)
    (hg : T.AtGate tr c) : ∃ n, code.instr (v.ctl c).pc = some (.lock 0 n) := by
  have hm := h.member c hs
  obtain ⟨n, on, k, hk⟩ := hT.gate c hm hg.1
  have h1 := hT.holding c hm
  rw [hk] at h1
  rw [(((h.idle c (.inr hg)).2 hm).1).pc]
  exact ⟨n, h1.1⟩

/-- Where the gate is open, a context at the gate has all handles it relies on. -/
theorem Crew.passes (hT : T.Ok mem code decl ρ t W) (hc : Calm decl hw) (h : Crew T mem code decl hw w v tr see)
    (hst : ∀ d, tr d ≠ [] → ∃ R o, mem d ∧ R.New (T.gifts d) ∧ Lines R (T.tree d) (tr d) o)
    (hs : v.ref.started c = true) (hg : T.AtGate tr c) (hf : v.ref.locks 0 = none) : Fresh code v c (T.gifts c) := by
  have hm := h.member c hs
  have h1 := ((h.idle c (.inr hg)).2 hm).1
  rcases (h.started c).mp hs with h0 | ⟨d, hd⟩
  · exact absurd (h0 ▸ hT.empty) hg.1
  · obtain ⟨R, o, h2, h3, h4⟩ := hst d fun h => by rw [h] at hd; cases hd
    have h5 : ¬ Gated (tr d) := fun hg => by
      obtain ⟨r, h⟩ := h.gated d hg
      rw [hf] at h
      cases h
    have h6 := ((hT.once d h2 h3 h4).2 c hd).1
    rw [h6, hT.handed d h2 h3 h4 h5 c hd] at h1
    exact h1

/-- A started context stands in its own lines. -/
theorem Crew.stand (hT : T.Ok mem code decl ρ t W) (hc : Calm decl hw) (h : Crew T mem code decl hw w v tr see)
    (hs : v.ref.started c = true) (hg : ¬ T.AtGate tr c) :
    mem c ∧ (foundBy ρ w c (T.gifts c)).New (T.gifts c) ∧
      Stand code decl hw ρ W (T.room c) (foundBy ρ w c (T.gifts c)) (T.tree c) (tr c) v c .many := by
  have hm := h.member c hs
  obtain ⟨n, u, h1, h2, h3, h4⟩ := h.walk c hs hg
  have hf : foundBy ρ w c (T.gifts c) = foundBy ρ u c (T.gifts c) := by rw [foundBy, foundBy, h3]
  have hnew := h1.new ρ
  refine ⟨hm, by rw [hf]; exact hnew, ?_⟩
  rw [hf]
  rcases lines_through hc (hT.inside c hm) hT.names (T.tree c) (hT.holding c hm) (hT.regs c hm) (hT.lawful c hm hnew)
    (h1.whole h2.1 h2.2 ρ W _) h1.pc h4 with h | ⟨S, _, _, _, _, _, h5, _⟩
  · exact h
  · exact (hT.ends c hm h5).elim

theorem Stand.lines {M : Nat} {R : Regs} {k : KCode} {t : List Exchange} {mo : Crowd}
    (h : Stand code decl hw ρ W M R k t v c mo) : ∃ o, Lines R k t o := by
  rcases h with ⟨_, _, _, h⟩ | ⟨S, _, ⟨_, h⟩ | ⟨a, h, _⟩⟩
  · exact ⟨_, h⟩
  · exact ⟨_, h⟩
  · have := h.on (ev := []) (e := .cut) trivial fun _ => .cut _ _
    rw [List.append_nil] at this
    exact ⟨_, this⟩

/-- The exchanges of a context are those of its lines. -/
theorem Crew.lined (hT : T.Ok mem code decl ρ t W) (hc : Calm decl hw) (h : Crew T mem code decl hw w v tr see)
    (hne : tr c ≠ []) : v.ref.started c = true ∧ mem c ∧ (foundBy ρ w c (T.gifts c)).New (T.gifts c) ∧
      ∃ o, Lines (foundBy ρ w c (T.gifts c)) (T.tree c) (tr c) o := by
  have hs : v.ref.started c = true := (Bool.eq_false_or_eq_true _).resolve_right fun hv => hne (h.idle c (.inl hv)).1
  obtain ⟨h1, h2, h3⟩ := h.stand hT hc hs fun h => hne h.2
  exact ⟨hs, h1, h2, h3.lines⟩

/-- A context that does an instruction came through the gate, or comes through it now with all its handles. -/
theorem Crew.ready (hT : T.Ok mem code decl ρ t W) (hc : Calm decl hw) (h : Crew T mem code decl hw w v tr see)
    (hs : v.ref.started c = true) {i : Instr} {ev : List Exchange} (hi : code.instr (v.ctl c).pc = some i)
    (ha : Acts code hw v i ev x c) : ∃ n u, Fresh code u c (T.gifts c) ∧ (u.ref.started c = true ∧
      World decl hw.pageWords u.ref .many) ∧ (u.ctl c).reg = (w.ctl c).reg ∧ Walk code decl hw c .many n u (tr c) v ∧
        (T.AtGate tr c → v.ref.locks 0 = none ∧ ev ≠ []) := by
  by_cases hg : T.AtGate tr c
  · obtain ⟨n, h1⟩ := h.at_gate hT hs hg
    rw [hi] at h1
    cases h1
    obtain ⟨d, tl, r, rd, h2, _, h3, h4⟩ := ha
    generalize x.ctl c = m at h2
    cases h2 with
    | lockWait => exact absurd trivial h4
    | lock _ _ g1 g2 =>
      refine ⟨0, v, h.passes hT hc (fun d hd => ?_) hs hg g1, ⟨hs, h.world⟩, ((h.idle c (.inr hg)).2 (h.member c hs)).2,
        by rw [hg.2]; exact .refl v, fun _ => ⟨g1, by rw [h3]; exact List.cons_ne_nil _ _⟩⟩
      obtain ⟨_, k1, k2, o, k3⟩ := h.lined hT hc hd
      exact ⟨_, o, k1, k2, k3⟩
  · obtain ⟨n, u, h1, h2, h3, h4⟩ := h.walk c hs hg
    exact ⟨n, u, h1, h2, h3, h4, fun h => absurd h hg⟩

/-- Where a context does an instruction, it stands in its own lines. -/
theorem Crew.stand_act (hT : T.Ok mem code decl ρ t W) (hc : Calm decl hw) (h : Crew T mem code decl hw w v tr see)
    (hs : v.ref.started c = true) {i : Instr} {ev : List Exchange} (hi : code.instr (v.ctl c).pc = some i)
    (ha : Acts code hw v i ev x c) :
    mem c ∧ (foundBy ρ w c (T.gifts c)).New (T.gifts c) ∧
      Stand code decl hw ρ W (T.room c) (foundBy ρ w c (T.gifts c)) (T.tree c) (tr c) v c .many := by
  have hm := h.member c hs
  obtain ⟨n, u, h1, h2, h3, h4, _⟩ := h.ready hT hc hs hi ha
  have hf : foundBy ρ w c (T.gifts c) = foundBy ρ u c (T.gifts c) := by rw [foundBy, foundBy, h3]
  have hnew := h1.new ρ
  refine ⟨hm, by rw [hf]; exact hnew, ?_⟩
  rw [hf]
  rcases lines_through hc (hT.inside c hm) hT.names (T.tree c) (hT.holding c hm) (hT.regs c hm) (hT.lawful c hm hnew)
    (h1.whole h2.1 h2.2 ρ W _) h1.pc h4 with h | ⟨S, _, _, _, _, _, h5, _⟩
  · exact h
  · exact (hT.ends c hm h5).elim

variable {s : State} {l l' : Ctl} {e : Nat} {tl : List (Ctx × Nat)} {i : Instr} {r : Option Step}

/-- Which contexts an instruction starts. -/
theorem exec_started (h : Exec hw s d l e tl i r l') (c : Ctx) :
    (applyOpt s r).started c = true ↔ s.started c = true ∨ c ∈ startsOf (shown s l r i d) := by
  cases h with
  | spawn st r dom =>
    show upd s.started (l.reg r) true c = true ↔ s.started c = true ∨ c ∈ [l.reg r]
    rw [upd, List.mem_singleton]
    split
    · exact ⟨fun _ => .inr ‹_›, fun _ => rfl⟩
    · exact ⟨.inl, fun h => h.elim id fun h => absurd h ‹_›⟩
  | _ => exact ⟨.inl, fun h => h.elim id fun h => by cases h⟩

/-- Lock 0 after an instruction: taken or given back by its exchange, or as before. -/
theorem exec_gate (h : Exec hw s d l e tl i r l') (hf : TeamForm i) :
    ((∃ w, .lock 0 w ∈ shown s l r i d) → ∃ n, (applyOpt s r).locks 0 = some (d, n)) ∧
      ((∀ w, .unlock 0 w ∉ shown s l r i d) → ∀ n, s.locks 0 = some (d, n) → (applyOpt s r).locks 0 = some (d, n)) := by
  cases h with
  | lock k n g1 g2 =>
    refine ⟨fun ⟨w, hw⟩ => ⟨n, ?_⟩, fun _ m hm => ?_⟩
    · cases List.mem_singleton.mp hw
      show upd s.locks 0 (some (d, n)) 0 = _
      rw [upd, if_pos rfl]
    · by_cases hk : (0 : Nat) = k
      · subst hk
        rw [g1] at hm
        cases hm
      · show upd s.locks k (some (d, n)) 0 = _
        rw [upd, if_neg hk]
        exact hm
  | unlock k =>
    refine ⟨fun ⟨w, hw⟩ => (by cases List.mem_singleton.mp hw), fun hn m hm => ?_⟩
    refine (if_neg fun hk => ?_).trans hm
    obtain ⟨rfl, _⟩ := hk
    exact hn _ (.head _)
  | lockWait => exact ⟨nofun, fun _ _ => id⟩
  | _ => first | exact hf.elim | exact ⟨fun ⟨w, hw⟩ => by rcases hw with _ | ⟨_, ⟨⟩⟩, fun _ _ => id⟩

/-- Who an instruction waits for has ended. -/
theorem exec_waited (h : Exec hw s d l e tl i r l') {c : Ctx} (hc : .wait c ∈ shown s l r i d) :
    s.ended c = true ∧ ∃ r, i = .join r ∧ c = l.reg r := by
  cases h with
  | join r h => cases List.mem_singleton.mp hc; exact ⟨h, r, rfl, rfl⟩
  | _ => rcases hc with _ | ⟨_, ⟨⟩⟩

/-- Which questions an instruction asks. -/
theorem exec_asked (h : Exec hw s d l e tl i r l') (hf : TeamForm i) {q : Nat} (hq : (c, q) ∈ (applyOpt s r).askedBy) :
    (c, q) ∈ s.askedBy ∨ c = d ∧ q ∈ asksOf (shown s l r i d) := by
  cases h with
  | ask =>
    rcases List.mem_append.mp hq with hq | hq
    · exact .inl hq
    · cases List.mem_singleton.mp hq
      exact .inr ⟨rfl, .head _⟩
  | _ => first | exact .inl hq | exact hf.elim

/-- What an instruction lets the contexts know of the marked points: one that marks a point, one that starts a context,
    or one that does neither. -/
theorem exec_known (h : Exec hw s d l e tl i r l') (hf : TeamForm i) (see : Ctx → List Nat) {n : Nat} {b : Bool}
    {k m : Nat} :
    (∃ p, shown s l r i d = [.mark p] ∧
      knownAfter see (r.toList ++ [.tick d n b, .touch d k m]) = upd see d (p :: see d)) ∨
    (∃ x, shown s l r i d = [.start x true] ∧
      knownAfter see (r.toList ++ [.tick d n b, .touch d k m]) = upd see x (see d)) ∨
    (∀ p, .mark p ∉ shown s l r i d) ∧ startsOf (shown s l r i d) = [] ∧
      knownAfter see (r.toList ++ [.tick d n b, .touch d k m]) = see := by
  cases h with
  | mark => exact .inl ⟨_, rfl, rfl⟩
  | spawn => exact .inr (.inl ⟨_, rfl, rfl⟩)
  | _ =>
    first
    | exact hf.elim
    | exact .inr (.inr ⟨fun p hp => by rcases hp with _ | ⟨_, ⟨⟩⟩, rfl, rfl⟩)

end Gabbro.Core.Lang.M0a
