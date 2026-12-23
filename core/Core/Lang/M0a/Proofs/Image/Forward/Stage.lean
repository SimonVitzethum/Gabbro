module

public import Core.Lang.M0a.Proofs.Image.Forward.Twin
public import Core.Lang.M0a.Proofs.Image.Forward.Does

/-
  Where a run of machine A is, for whoever follows its lines (`Follower`): it has ended, it is on the way to a line, or
  an answer has arrived that the program is about to look at, and the follower has looked already (`Stage`). An answer
  arrives only where the program looks for it and only to an open question (`Asked`), so there is never a second one.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Forward

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

/-- Whoever follows the lines from `o`: after the deeds `l` it may be at the line `u` if `Q l u`. A room it places
    itself; everything else is as the lines say. -/
structure Follower (crashes : Bool) (o : Mid) (Q : List (Option Deed) → Mid → Prop) : Prop where
  first : Q [] o
  quiet : ∀ {l u v}, Q l u → u.Step none v → Q l v
  deed : ∀ {l u v e}, Q l u → u.Step (some e) v → (∀ b n, e ≠ .room b n) → Q (l ++ [some e]) v
  room : ∀ {l R B L g s w k K}, Q l ⟨R, B, L, .atom (.allocS g s w) k, K, false⟩ → R.num w ≠ 0 →
    ∃ b, Q (l ++ [some (.room b (R.num w))])
      ⟨(R.setArr g (some (List.replicate (R.num w) 0))).set s 1, upd B g b, (b, R.num w) :: L, k, K, false⟩
  crash : ∀ {l u}, crashes = true → Q l u → Q (l ++ [none]) o
  sound : ∀ {l R B L a k K}, Q l ⟨R, B, L, .atom a k, K, false⟩ → ¬ a.Breaks R
  fresh : ∀ {l u v q w}, Q l u → u.Step (some (.look q w)) v → q ∉ Lang.M0a.answered [] (exs l)
  asks : ∀ {l R B L z k K}, Q l ⟨R, B, L, .atom (.ask z) k, K, false⟩ → R.num z ≠ 0
  closes : ∀ {l R B L}, ¬ Q l ⟨R, B, L, .done, [], false⟩

/-- Whether context 0 asked the question and has no answer since. -/
def openStep (q : Nat) (b : Bool) : Step → Bool
  | .ask c q' => if c = 0 ∧ q' = q then true else b
  | .recv c m => if c = 0 ∧ m.qid = q then false else b
  | .crash | .crashWarm => false
  | _ => b

/-- The question is open after the steps. -/
def Opened (q : Nat) (r : Ref.Run) : Bool := r.foldl (openStep q) false

/-- An answer comes only to an open question, and where the program looks for it. -/
def Asked (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) (es : List (Option CEv)) : Prop :=
  ∀ es₁ m es₂, es = es₁ ++ some (.env (.recv 0 m)) :: es₂ → Opened m.qid (emitted CEv.emit es₁) = true ∧
    ∃ v i q, ReachesBy (CStep code decl hw) u₀ es₁ v ∧ code.instr (v.ctl 0).pc = some i ∧ i.answerRead = some q ∧
      (v.ctl 0).reg q = m.qid

variable {q : Nat} {r r' : Ref.Run} {b : Bool} {l l' : List (Option Deed)} {s : State}

theorem open_keep (h : ∀ c q', Step.ask c q' ∉ r) : r.foldl (openStep q) b = true → b = true := by
  induction r generalizing b with
  | nil => exact id
  | cons x r ih =>
    intro h1
    have h2 := ih (fun c q' hm => h c q' (.tail _ hm)) h1
    cases x with
    | ask c q' => exact absurd (.head _) (h c q')
    | recv c m =>
      replace h2 : (if c = 0 ∧ m.qid = q then false else b) = true := h2
      split at h2
      · cases h2
      · exact h2
    | crash | crashWarm => cases h2
    | _ => exact h2

theorem open_ask : r.foldl (openStep q) b = true → b = true ∨ Step.ask 0 q ∈ r := by
  induction r generalizing b with
  | nil => exact .inl
  | cons x r ih =>
    intro h1
    rcases ih h1 with h2 | h2
    · cases x with
      | ask c q' =>
        replace h2 : (if c = 0 ∧ q' = q then true else b) = true := h2
        split at h2
        · next h => rw [h.1, h.2]; exact .inr (.head _)
        · exact .inl h2
      | recv c m =>
        replace h2 : (if c = 0 ∧ m.qid = q then false else b) = true := h2
        split at h2
        · cases h2
        · exact .inl h2
      | crash | crashWarm => cases h2
      | _ => exact .inl h2
    · exact .inr (.tail _ h2)

theorem opened_shut (h : Opened q r = false) (h' : ∀ c q', Step.ask c q' ∉ r') : Opened q (r ++ r') = false := by
  cases hb : Opened q (r ++ r') with
  | false => rfl
  | true =>
    rw [Opened, List.foldl_append] at hb
    exact absurd (open_keep h' hb) (by rw [show r.foldl _ _ = _ from h]; exact nofun)

theorem newest_none (h : ∀ x ∈ s.received, x.2.qid ≠ q) : newestReceived s 0 q = none := by
  rw [newestReceived, List.filter_eq_nil_iff.mpr fun x hx hd => h x hx (decide_eq_true_eq.mp hd).2]
  rfl

theorem newest_last {l : List (Ctx × Msg)} {m : Msg} (h : s.received = l ++ [(0, m)]) :
    newestReceived s 0 m.qid = some m := by
  have h1 : [((0 : Ctx), m)].filter (fun p => decide (p.1 = 0 ∧ p.2.qid = m.qid)) = [(0, m)] :=
    List.filter_eq_self.mpr fun x hx => by rw [List.mem_singleton.mp hx]; exact decide_eq_true ⟨rfl, rfl⟩
  rw [newestReceived, h, List.filter_append, h1, List.getLast?_concat]
  rfl

theorem newest_eq {t : State} (h : t.received = s.received) : newestReceived t 0 q = newestReceived s 0 q := by
  rw [newestReceived, newestReceived, h]

theorem answered_go {d : Deed} (h : q ∈ Lang.M0a.answered [] (exs l)) :
    q ∈ Lang.M0a.answered [] (exs (l ++ [some d])) := by
  rw [exs_snoc]
  show q ∈ Lang.M0a.answered [] (exs l ++ d.ex)
  rw [answered_append]
  exact answered_sub h

variable {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {u v : CSys}
  {Q : List (Option Deed) → Mid → Prop} {o : Mid} {P : CSys → Prop} {es : List (Option CEv)} {e : Option CEv}

theorem Soon.world (h : Soon code decl hw P u) (h' : ∀ u, P u → World decl hw.pageWords u.ref) :
    World decl hw.pageWords u.ref := by
  cases h with
  | here h => exact h' _ h
  | act h => exact h

/-- What the program does not notice does not lead it away. -/
theorem Soon.near (h : Soon code decl hw P u) (h' : ∀ u v, P u → Calmly decl hw u v → (v.ctl 0).pc = (u.ctl 0).pc → P v)
    (h1 : Calmly decl hw u v) (h2 : (v.ctl 0).pc = (u.ctl 0).pc) : Soon code decl hw P v := by
  cases h with
  | here h => exact .here (h' _ _ h h1 h2)
  | act _ g2 g3 g4 =>
    refine .act h1.world (h1.ended.trans g2) (by rw [h2]; exact g3) fun i u' tr w hi hn hp ha => ?_
    exact g4 i u' tr w (by rw [← h2]; exact hi) (h1.trans hn (fun _ => id) fun _ => id) (hp.trans h2) ha

/-- Where the run is after the events `es`, for a follower after the deeds `l`. -/
inductive Stage (code : Code) (decl : Decl) (hw : Hw) (ρ : Nat → Reg) (t : Reg) (W : List Nat)
    (Q : List (Option Deed) → Mid → Prop) (l : List (Option Deed)) (r : Ref.Run) (u : CSys) : Prop where
  | over {m : Mid} : u.ref.ended 0 = true → World decl hw.pageWords u.ref → (∀ q, (u.ctl 0).reg q = 0) → Q l m →
      m.over = true → Stage code decl hw ρ t W Q l r u
  | going {m : Mid} : Q l m → m.over = false → Soon code decl hw (Line code decl hw ρ t W m) u →
      (∀ x ∈ u.ref.received, x.2.qid ∈ Lang.M0a.answered [] (exs l)) → Stage code decl hw ρ t W Q l r u
  | ahead {R B L m p w k K} : Q l ⟨R.setMsg m (some w), B, L, k, K, false⟩ →
      Line code decl hw ρ t W ⟨R, B, L, .atom (.take m p) k, K, false⟩ u →
      (newestReceived u.ref 0 (R.num p)).map Msg.payload = some w →
      (∀ x ∈ u.ref.received, x.2.qid ∈ Lang.M0a.answered [] (exs l)) → Opened (R.num p) r = false →
      Stage code decl hw ρ t W Q l r u

/-- The next stage, after the steps `r'`. -/
def Onward (code : Code) (decl : Decl) (hw : Hw) (ρ : Nat → Reg) (t : Reg) (W : List Nat)
    (Q : List (Option Deed) → Mid → Prop) (l : List (Option Deed)) (r r' : Ref.Run) (v : CSys) : Prop :=
  ∃ l', Tells decl r' l' ∧ Stage code decl hw ρ t W Q (l ++ l') (r ++ r') v ∧ ∀ c q, Step.ask c q ∈ r' → q ≠ 0

theorem Stage.world (h : Stage code decl hw ρ t W Q l r u) : World decl hw.pageWords u.ref := by
  cases h with
  | over _ h => exact h
  | going _ _ h => exact h.world fun _ h => h.world
  | ahead _ h => exact h.world

/-- Only a `stop` ends the program. -/
theorem quiet_over {m n : Mid} (h : m.Step none n) (hn : ∀ s k, m.now ≠ .atom s k) : n.over = false := by
  cases h <;> first | rfl | exact absurd rfl (hn _ _)

/-- The program computes, or it is at an instruction line. -/
theorem poised {c : Bool} (F : Follower c o Q) (hn : Names ρ t W) : ∀ {m : Mid}, Q l m → m.over = false →
    Soon code decl hw (Line code decl hw ρ t W m) u → ∃ m, Q l m ∧ m.over = false ∧
      (Turns code decl hw (Soon code decl hw (Line code decl hw ρ t W m)) u ∨
        ∃ R B L a k K, m = ⟨R, B, L, .atom a k, K, false⟩ ∧ Line code decl hw ρ t W m u) := by
  intro ⟨R, B, L, k, K, o'⟩
  induction K generalizing k with
  | nil =>
    intro hq (hv : o' = false) h
    subst hv
    cases h with
    | act g1 g2 g3 g4 => exact ⟨_, hq, rfl, .inl ⟨g1, g2, g3, g4⟩⟩
    | here h =>
      cases k with
      | done => exact absurd hq F.closes
      | atom a k => exact ⟨_, hq, rfl, .inr ⟨_, _, _, _, _, _, rfl, h⟩⟩
      | _ => exact let ⟨_, h1, h2⟩ := quiet_line hn h nofun nofun; ⟨_, F.quiet hq h1, quiet_over h1 nofun, .inl h2⟩
  | cons k' K ih =>
    intro hq (hv : o' = false) h
    subst hv
    cases h with
    | act g1 g2 g3 g4 => exact ⟨_, hq, rfl, .inl ⟨g1, g2, g3, g4⟩⟩
    | here h =>
      cases k with
      | done => exact ih k' (F.quiet hq .pop) rfl (pop_line hn h)
      | atom a k => exact ⟨_, hq, rfl, .inr ⟨_, _, _, _, _, _, rfl, h⟩⟩
      | _ => exact let ⟨_, h1, h2⟩ := quiet_line hn h nofun nofun; ⟨_, F.quiet hq h1, quiet_over h1 nofun, .inl h2⟩

/-- The registers a line reads. -/
theorem line_reads {R : Regs} {B : Nat → Nat} {L : List (Nat × Nat)} {a : Atom} {k : KCode} {K : List KCode}
    (h : Line code decl hw ρ t W ⟨R, B, L, .atom a k, K, false⟩ u) {r : Nat} (h1 : (false, r) ∈ a.gets)
    (h2 : r ∈ a.reads) : (u.ctl 0).reg (ρ r) = R.num r := by
  obtain ⟨_, hl, R', L', hc, hs, hf⟩ := h
  exact (hc.num r (hl.atom.2.1 r (List.mem_append_right _ h2))).trans (hs.num r (hf.1.1 h1))

end Gabbro.Core.Lang.M0a.OnS.Forward
