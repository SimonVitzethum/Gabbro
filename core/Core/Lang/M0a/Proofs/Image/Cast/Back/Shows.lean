module

public import Core.Lang.M0a.Proofs.Image.Cast.Trail
public import Core.Lang.M0a.Proofs.Image.Cast.Alike
public import Core.Lang.M0a.Proofs.Image.Several.Crew.Legs

/-
  What an instruction of a thread shows on machine S (`Reveals`): the exchange and the mark of the event, read off what
  the
  thread sees before and behind it.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (How Sites Sight howOf Tame norm)

variable {img : S.SImage} {os : S.Os} {hw : S.SHw} {W : Sites} {c n a k q : Nat} {σ τ : Sight} {w : How} {o : S.SOp}
  {t t' : S.Thread} {s s' : S.SState} {e : S.SEv} {sh : List Shown} {mk : List (Nat × Nat)}

/-- The event `e` takes thread `k` from `t` to `t'` in the way `w`. -/
structure Stepped (img : S.SImage) (os : S.Os) (hw : S.SHw) (s : S.SState) (e : S.SEv) (s' : S.SState) (k : Nat) (w
    : How)
    (t t' : S.Thread) : Prop where
  how : howOf os e = some (k, w)
  tame : S.Ledger.Tame e
  step : S.SStep img.code os hw s e s'
  before : s.threads k = some t
  behind : s'.threads k = some t'

/-- A step of a thread of context `c` that sees `σ` before and `τ` behind it exchanges `sh` and marks `mk`. -/
def Reveals (img : S.SImage) (os : S.Os) (hw : S.SHw) (σ τ : Sight) (w : How) (c : Nat) (sh : List Shown)
    (mk : List (Nat × Nat)) : Prop :=
  ∀ {s e s' k t t'}, Stepped img os hw s e s' k w t t' → σ.t = norm t → (w ≠ .gone → τ.t = norm t') →
    img.decl.ctxOf t.entry = some c →
    (shownBy img (s, e)).toList = sh ∧ ∀ d, (markBy img d (s, e)).toList = if d = c then mk else []

/-- What an instruction marks for a context. -/
theorem mark_by {m : Option S.SOpV} (h1 : S.STrace.thread [(s, e)] 0 = some k) (h2 : S.STrace.op [(s, e)] img 0 = m)
    (h3 : s.threads k = some t) (hc : img.decl.ctxOf t.entry = some c) (d : Nat) :
    (markBy img d (s, e)).toList = if d = c then (m.bind sMarkOf).toList else [] := by
  have h4 : S.STrace.ctx [(s, e)] img 0 k = some c := by
    show (s.threads k).bind _ = _
    rw [h3]
    exact hc
  rw [markBy, h1]
  show (if S.STrace.ctx [(s, e)] img 0 k = some d then (S.STrace.op [(s, e)] img 0).bind sMarkOf else none).toList = _
  rw [h2, h4]
  by_cases hd : d = c
  · rw [if_pos hd, if_pos (by rw [hd])]
  · rw [if_neg hd, if_neg fun h => hd (Option.some.inj h).symm]
    rfl

theorem read_norm (o : S.SOp) (t : S.Thread) : o.read (norm t) = o.read t := by cases o <;> rfl

/-- An instruction with a mark. -/
theorem Bears.reveals (h : Bears img σ o) : Reveals img os hw σ τ .on c [] (sMarkOf (o.read σ.t)).toList := by
  intro s e s' k t t' hs hσ _ hc
  obtain ⟨h1, h2, h3, h4, _⟩ := hs
  have hrip : σ.t.rip = t.rip := by rw [hσ]; rfl
  cases e with
  | exec k' rip =>
    cases h1
    obtain ⟨u, h5⟩ : ∃ u, s.threads k = some u ∧ u.rip = rip := by cases h3; exact ⟨_, by assumption, rfl⟩
    cases h4.symm.trans h5.1
    cases h5.2
    have h6 : S.STrace.op [(s, .exec k t.rip)] img 0 = some (o.read t) := by
      show (img.ann t.rip).bind (fun o => (s.threads k).map o.read) = _
      rw [← hrip, h.ann, h4]
      rfl
    refine ⟨rfl, fun d => ?_⟩
    rw [mark_by (k := k) rfl h6 h4 hc, hσ, read_norm]
    rfl
  | call =>
    obtain ⟨u, h5, _⟩ : ∃ u, s.threads _ = some u ∧ img.code u.rip = some .syscall := by
      cases h3; exact ⟨_, by assumption, by assumption⟩
    cases (congrArg Prod.fst (Option.some.inj h1) : _ = k)
    cases h4.symm.trans h5
    exact absurd (hrip ▸ by assumption) h.code
  | _ => cases h1

/-- What the mark of the instruction a thread is at marks where the event is no instruction of its own. -/
theorem mark_at (h1 : S.STrace.thread [(s, e)] 0 = some k)
    (h2 : S.STrace.op [(s, e)] img 0 = (s.threads k).bind fun t => (img.ann t.rip).map fun o => o.read t)
    (h3 : s.threads k = some t) (hc : img.decl.ctxOf t.entry = some c) (d : Nat) :
    (markBy img d (s, e)).toList =
      if d = c then (((img.ann t.rip).map fun o => o.read t).bind sMarkOf).toList else [] := by
  rw [mark_by h1 h2 h3 hc, h3]
  rfl

/-- The event of a thread at a call that goes on. -/
theorem Asks.called {m : Option S.SOp} (h : Asks img σ m n a) (hs : Stepped img os hw s e s' k .on t t')
    (hσ : σ.t = norm t) : ∃ r, e = .call k n t.args r [] ∧ os.exits n = false ∧ t.reg .rax = n ∧ t.reg .rdi = a ∧
      img.ann t.rip = m ∧ r < 2 ^ 64 ∧ s' = S.callState os hw s k t r [] ∧
      os.answer s.hist n t.args (t.view s.mem) s.mapped r [] := by
  obtain ⟨h1, h2, h3, h4, _⟩ := hs
  have hreg : σ.t.reg = t.reg := by rw [hσ]; rfl
  have hrip : σ.t.rip = t.rip := by rw [hσ]; rfl
  have hn := h.num
  have ha := h.arg
  have hc := h.code
  rw [hreg] at hn ha
  rw [hrip] at hc
  cases h3 with
  | exec h5 _ _ h6 _ h7 =>
    cases (congrArg Prod.fst (Option.some.inj h1) : _ = k)
    cases h4.symm.trans h5
    cases h6.symm.trans hc
    cases h7
  | call h5 _ _ _ _ _ _ h6 _ h7 =>
    cases (congrArg Prod.fst (Option.some.inj h1) : _ = k)
    cases h4.symm.trans h5
    cases (h2 : _ = [])
    rw [hn] at h7 h1 ⊢
    refine ⟨_, rfl, ?_, rfl, ha, by rw [← hrip]; exact h.ann, h6, rfl, h7⟩
    cases h8 : os.exits n with
    | false => rfl
    | true =>
      have := congrArg Prod.snd (Option.some.inj h1)
      rw [show (if os.exits n = true then How.gone else How.on) = .gone from if_pos h8] at this
      cases this
  | _ => cases h1

/-- What a call exchanges. -/
theorem shown_by (H : Hosted img os hw) (h3 : s.threads k = some t) (hc : img.decl.ctxOf t.entry = some c) (h8 : n ≠ 8)
    (args : List Nat) (r : Nat) : shownBy img (s, .call k n args r []) =
      match S.genericContract.io.output n args, S.genericContract.io.input n args with
      | some (ch, q, v), _ => some (c, true, ch, q, v, S.sentBytes img s k n args)
      | none, some q => some (c, false, 0, q, S.word r, [])
      | none, none => none := by
  have h1 : (s.threads k).bind (fun t => img.decl.ctxOf t.entry) = some c := by
    rw [h3]
    exact hc
  have h2 : ¬ (img.io.stops n = true ∧ args.getD 0 0 ≠ k ∧ args.getD 0 0 ∉ s.stopping.map Prod.fst ∧
      (s.threads (args.getD 0 0)).map S.Thread.done = some false) := fun h => by
    have h := h.1
    rw [H.io] at h
    exact h8 ((decide_eq_true_iff (p := n = 8)).mp h)
  simp only [shownBy, h1]
  rw [if_neg h2, H.io]
  rfl

/-- A call with a mark that exchanges nothing. -/
theorem Asks.plain {m : Option S.SOp} (H : Hosted img os hw) (h : Asks img σ m n a)
    (hn : n = 2 ∨ n = 3 ∨ n = 10 ∨ n = 11 ∨ n = commitCall) :
    Reveals img os hw σ τ .on c [] ((m.map fun o => o.read σ.t).bind sMarkOf).toList := by
  intro s e s' k t t' hs hσ _ hc
  obtain ⟨r, rfl, _, _, _, h4, _⟩ := h.called hs hσ
  refine ⟨?_, fun d => ?_⟩
  · rw [shown_by H hs.before hc (by rcases hn with rfl | rfl | rfl | rfl | rfl <;> exact nofun)]
    rcases hn with rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [mark_at rfl rfl hs.before hc, h4, hσ]
    cases m with
    | none => rfl
    | some o =>
      show _ = if d = c then ((some (o.read (norm t))).bind sMarkOf).toList else []
      rw [read_norm]
      rfl

theorem Asks.sends (H : Hosted img os hw) (h : Asks img σ none 1 q) (h1 : σ.t.reg .rsi = q) (h2 : σ.t.reg .rdx = a)
    (h3 : σ.t.reg .r8 = 0) : Reveals img os hw σ τ .on c [(c, true, q, q, a, [])] [] := by
  intro s e s' k t t' hs hσ _ hc
  obtain ⟨r, rfl, _, _, h5, h4, _⟩ := h.called hs hσ
  have hreg : σ.t.reg = t.reg := by rw [hσ]; rfl
  rw [hreg] at h1 h2 h3
  refine ⟨?_, fun d => ?_⟩
  · rw [shown_by H hs.before hc (by decide)]
    show [(c, true, t.reg .rdi, t.reg .rsi, t.reg .rdx, S.sentBytes img s k 1 t.args)] = _
    have : S.sentBytes img s k 1 t.args = [] := by
      rw [S.sentBytes, hs.before, H.io]
      show (List.range (t.reg .r8)).map _ = _
      rw [h3]
      rfl
    rw [this, h1, h2, h5]
  · rw [mark_at rfl rfl hs.before hc, h4]
    rfl

/-- An answer that comes. -/
theorem Asks.hears (H : Hosted img os hw) (h : Asks img σ none n q) (hn : n = 0 ∨ n = 9 ∧ σ.t.reg .rdx = 1) :
    Reveals img os hw σ τ .on c [(c, false, 0, q, τ.t.reg .rax, [])] [] := by
  intro s e s' k t t' hs hσ hτ hc
  obtain ⟨r, rfl, _, h6, h5, h4, _, rfl, _⟩ := h.called hs hσ
  have hreg : σ.t.reg = t.reg := by rw [hσ]; rfl
  rw [hreg] at hn
  have hin : S.genericContract.io.output n t.args = none ∧ S.genericContract.io.input n t.args = some (t.reg .rdi) := by
    rcases hn with rfl | ⟨rfl, hn⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, if_pos ⟨rfl, by show t.reg .rdx ≠ 0; rw [hn]; exact nofun⟩⟩
  have hrax : τ.t.reg .rax = S.word r := by
    have hm : os.maps (t.reg .rax) t.args r = none := by
      rw [h6]
      exact H.maps_other (by rcases hn with rfl | ⟨rfl, _⟩ <;> exact nofun)
        (by rcases hn with rfl | ⟨rfl, _⟩ <;> exact nofun) _ _
    obtain ⟨u, h7, _, h8, _⟩ := S.Ledger.call_self (hw := hw) (s := s) (k := k) hm
    cases h7.symm.trans hs.behind
    rw [hτ nofun, h8]
    rfl
  refine ⟨?_, fun d => ?_⟩
  · rw [shown_by H hs.before hc (by rcases hn with rfl | ⟨rfl, _⟩ <;> exact nofun), hin.1, hin.2, h5, hrax]
    rfl
  · rw [mark_at rfl rfl hs.before hc, h4]
    rfl

/-- A look or a wait without an answer, and the call that ends a thread. -/
theorem Asks.quiet (H : Hosted img os hw) (h : Asks img σ none n a) (hw' : w = .miss ∨ w = .intr ∨ w = .gone) :
    Reveals img os hw σ τ w c [] [] := by
  intro s e s' k t t' hs hσ _ hc
  have hrip : σ.t.rip = t.rip := by rw [hσ]; rfl
  have hann : img.ann t.rip = none := hrip ▸ h.ann
  have mark : S.STrace.thread [(s, e)] 0 = some k → S.STrace.op [(s, e)] img 0 =
      ((s.threads k).bind fun t => (img.ann t.rip).map fun o => o.read t) → ∀ d,
      (markBy img d (s, e)).toList = if d = c then [] else [] := fun h1 h2 d => by
    rw [mark_at h1 h2 hs.before hc, hann]
    rfl
  obtain ⟨h1, h2, h3, h4, _⟩ := hs
  cases e with
  | miss => cases h1; exact ⟨rfl, mark rfl rfl⟩
  | intr => cases h1; exact ⟨rfl, mark rfl rfl⟩
  | exec => cases h1; rcases hw' with h | h | h <;> cases h
  | call k' nn args r ps =>
    cases (congrArg Prod.fst (Option.some.inj h1) : k' = k)
    cases (h2 : ps = [])
    have h5 : nn = 4 := by
      refine (H.exits nn).mp ?_
      cases h6 : os.exits nn with
      | true => rfl
      | false =>
        have := congrArg Prod.snd (Option.some.inj h1)
        rw [show (if os.exits nn = true then How.gone else How.on) = .on from if_neg (by rw [h6]; exact nofun)] at this
        cases this
        rcases hw' with h | h | h <;> cases h
    cases h5
    exact ⟨by rw [shown_by H h4 hc (by decide)]; rfl, mark rfl rfl⟩
  | _ => cases h1

end Gabbro.Core.Lang.M0a.OnS
