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

/-- From the start `w` of the program the run came to `v`, with the exchanges `tr c` of each context `c`,
    which knows the
    points `see c` to be marked. -/
structure Crew (T : Team) (mem : Ctx → Prop) (code : Code) (decl : Decl) (hw : Hw) (w v : CSys)
    (tr : Ctx → List Exchange) (see : Ctx → List Nat) : Prop where
  world : World decl hw.pageWords v.ref .many
  /-- A started context: since its own start, a run as this context sees it, from the registers it had at `w`. -/
  walk : ∀ c, v.ref.started c = true → mem c ∧ ∃ n u, Fresh code u c ∧ World decl hw.pageWords u.ref .many ∧
    u.ctl c = w.ctl c ∧ Walk code decl hw c .many n u (tr c) v
  /-- Any other context is as it was at `w`. -/
  idle : ∀ c, v.ref.started c = false → tr c = [] ∧ (mem c → Fresh code v c ∧ v.ctl c = w.ctl c)
  /-- The started contexts are context 0 and those the exchanges of some context started. -/
  started : ∀ c, v.ref.started c = true ↔ c = 0 ∨ ∃ d, c ∈ startsOf (tr d)
  /-- Each asked question is one of the exchanges of who asked it. -/
  asked : ∀ c q, (c, q) ∈ v.ref.askedBy → q ∈ asksOf (tr c)
  /-- A started context knows the points it marked and those it relies on. -/
  known : ∀ c, v.ref.started c = true → ∀ p, .mark p ∈ tr c ∨ p ∈ T.needs c → p ∈ see c

/-- The start of a program is a run of no steps. -/
theorem Crew.start (hw' : World decl hw.pageWords w.ref .many) (hs : ∀ c, w.ref.started c = decide (c = 0))
    (hT : T.Ok mem code decl ρ t W) (hf : ∀ c, mem c → Fresh code w c) (ha : w.ref.askedBy = []) :
    Crew T mem code decl hw w w (fun _ => []) fun _ => [] where
  world := hw'
  walk c hc := by
    rw [hs] at hc
    cases decide_eq_true_eq.mp hc
    exact ⟨hT.main, 0, w, hf 0 hT.main, hw', rfl, .refl w⟩
  idle c _ := ⟨rfl, fun hc => ⟨hf c hc, rfl⟩⟩
  started c := by
    rw [hs, decide_eq_true_eq]
    exact ⟨.inl, fun h => h.elim id fun ⟨_, h⟩ => by cases h⟩
  asked c q h := by rw [ha] at h; cases h
  known c hc p h := by
    rw [hs] at hc
    rw [decide_eq_true_eq.mp hc, hT.bare] at h
    exact h.elim nofun nofun

/-- A started context stands in its own lines. -/
theorem Crew.stand (hT : T.Ok mem code decl ρ t W) (hc : Calm decl hw) (h : Crew T mem code decl hw w v tr see)
    (hs : v.ref.started c = true) :
    mem c ∧ (foundBy ρ w c).New ∧ Stand code decl hw ρ W (T.room c) (foundBy ρ w c) (T.tree c) (tr c) v c .many := by
  obtain ⟨hm, n, u, h1, h2, h3, h4⟩ := h.walk c hs
  have hf : foundBy ρ w c = foundBy ρ u c := by rw [foundBy, foundBy, h3]
  have hnew := h1.new ρ
  refine ⟨hm, by rw [hf]; exact hnew, ?_⟩
  rw [hf]
  rcases lines_through hc (hT.inside c hm) hT.names (T.tree c) (hT.holding c hm) (hT.regs c hm) (hT.lawful c hm hnew)
    (h1.whole h2 ρ W _) h1.pc h4 with h | ⟨S, _, _, _, _, _, h5, _⟩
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

/-- Which questions an instruction asks. -/
theorem exec_asked (h : Exec hw s d l e tl i r l') (hf : CrewForm i) {q : Nat} (hq : (c, q) ∈ (applyOpt s r).askedBy) :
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
theorem exec_known (h : Exec hw s d l e tl i r l') (hf : CrewForm i) (see : Ctx → List Nat) {n : Nat} {b : Bool}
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
