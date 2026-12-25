module

public import Core.Lang.M0a.Proofs.Image.Live.Down
public import Core.Lang.M0a.Proofs.Image.Run.Program
public import Core.Lang.M0a.Proofs.Live.Body

/-
  Every way of the thread through an accepted program is finite. Between two lines it steps the lines or goes to a
  later instruction, the lines end, and so does the code: only the end of the program is left.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref

variable {I : Img} {P : Plan I} {M N : Nat} {T T' : Mid → Due → Pt → Prop} {u v : Mid} {d : Due} {p : Pt} {p' : Prog}

/-- Nothing: a way to it ends in the end of the program. -/
abbrev Nowhere : Mid → Due → Pt → Prop := fun _ _ _ => False

/-- The lines end on every way, and wait for no answer on it. -/
structure Quits (I : Img) (o : Mid) (d₀ : Due) : Prop extends Runs I Nowhere o d₀ where
  never : ¬ I.waits

theorem Leads.mono (h : Leads I T u d p) (ht : ∀ u d p, T u d p → T' u d p) : Leads I T' u d p :=
  h.trans fun _ _ _ h => .here (ht _ _ _ h)

/-- The lines are at `u` or behind it. -/
abbrev Behinds (v u : Mid) : Prop := v = u ∨ Relation.TransGen Down v u

theorem Takes.along (hy : I.yard = none) (h : Takes I T u d p) :
    Takes I (fun v d q => T v d q ∧ Behinds v u) u d p := by
  have one : ∀ {e v}, u.Step e v → Behinds v u := fun h => .inr (.single ⟨_, h⟩)
  cases h with
  | go h1 h2 h3 h4 => exact .go h1 h2 h3 fun fr => ⟨h4 fr, .inl rfl⟩
  | held h1 h2 h3 h4 => exact .held h1 h2 h3 ⟨h4, one h3⟩
  | drop h1 h2 h3 h4 h5 h6 h7 h8 => exact .drop h1 h2 h3 h4 h5 h6 ⟨h7, one h3⟩ h8
  | given h1 h2 h3 h4 => exact .given h1 h2 h3 ⟨h4, .inl rfl⟩
  | enter h1 h2 h3 h4 h5 => exact .enter h1 h2 h3 h4 ⟨h5, .inl rfl⟩
  | leave h1 h2 h3 h4 => exact .leave h1 h2 h3 ⟨h4, .inl rfl⟩
  | map h1 h2 h3 h4 h5 h6 h7 =>
    exact .map h1 h2 h3 h4 h5 (fun b c e hm hq => let ⟨v, h8, h9⟩ := h6 b c e hm hq; ⟨v, h8, h9, one h8⟩)
      (let ⟨v, h8, h9⟩ := h7; ⟨v, h8, fun r c e hr hb => ⟨h9 r c e hr hb, one h8⟩⟩)
  | unmap h1 h2 h3 h4 h5 h6 =>
    exact .unmap h1 h2 h3 h4 (fun r c e hr => ⟨h5 r c e hr, .inl rfl⟩) fun c e => ⟨h6 c e, .inl rfl⟩
  | send h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact .send h1 h2 h3 h4 h5 h6 h7 h8 fun r c e hr => ⟨h9 r c e hr, one h8⟩
  | look h1 h2 h3 h4 h5 h6 =>
    exact .look h1 h2 h3 h4 (fun w hw => let ⟨v, h7, h8⟩ := h5 w hw; ⟨v, h7, fun c e => ⟨h8 c e, one h7⟩⟩)
      (let ⟨v, h7, h8⟩ := h6; ⟨v, h7, fun c e => ⟨h8 c e, one h7⟩⟩)
  | wait h1 h2 h3 h4 h5 h6 =>
    exact .wait h1 h2 h3 h4 (fun w hw => let ⟨v, h7, h8⟩ := h5 w hw; ⟨v, h7, fun c e => ⟨h8 c e, one h7⟩⟩)
      (let ⟨v, h7, h8⟩ := h6; ⟨v, h7, fun c e => ⟨h8 c e, one h7⟩⟩)
  | exit h1 h2 h3 h4 h5 h6 h7 => exact .exit h1 h2 h3 h4 h5 h6 h7
  | lent h1 | noted h1 => exact absurd hy h1

theorem Behinds.trans {w : Mid} (h : Behinds w v) (h' : Behinds v u) : Behinds w u := by
  rcases h with rfl | h
  · exact h'
  · rcases h' with rfl | h'
    · exact .inr h
    · exact .inr (h.trans h')

/-- A way goes along the lines. -/
theorem Leads.along (hy : I.yard = none) (h : Leads I T u d p) :
    Leads I (fun v d q => T v d q ∧ Behinds v u) u d p := by
  induction h with
  | here h => exact .here ⟨h, .inl rfl⟩
  | quiet h1 h2 _ ih =>
    exact .quiet h1 h2 (ih.mono fun _ _ _ h => ⟨h.1, h.2.trans (.inr (.single ⟨_, h1⟩))⟩)
  | move T' h _ ih =>
    exact .move _ (h.along hy) fun v d q h1 => (ih v d q h1.1).mono fun _ _ _ h => ⟨h.1, h.2.trans h1.2⟩

/-- The next cut of a way: a step of the lines is behind the thread, or it is at a later instruction. -/
def Later (P : Plan I) (M : Nat) (u : Mid) (p : Pt) (v : Mid) (d : Due) (q : Pt) : Prop :=
  Rel P M v d q ∧ (Relation.TransGen Down v u ∨ v = u ∧ p.rip < q.rip)

theorem Leads.later (hy : I.yard = none) (h : Leads I (Next P M p.rip) u d p) : Leads I (Later P M u p) u d p :=
  (h.along hy).mono fun _ _ _ ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h3.elim (fun h => .inr ⟨h, h2⟩) .inl⟩

/-- From every line the thread comes to such a cut. -/
theorem Rel.way (hy : I.yard = none) (h : Rel P M u d p) : Leads I (Later P M u p) u d p := by
  obtain ⟨R, B, L, k, K, o⟩ := u
  cases o with
  | true => exact absurd h.over nofun
  | false =>
  cases k with
  | set => exact (set_form h).later hy
  | cond => exact (cond_form h).later hy
  | alt => exact (alt_form h).later hy
  | loop => exact (loop_form h).later hy
  | done =>
    cases K with
    | nil =>
      obtain ⟨_, hF, _⟩ := h.at_
      exact hF.2.elim
    | cons m K =>
      obtain ⟨rfl, _, hf, ⟨o, hF, _⟩, hH⟩ := h
      obtain ⟨_, l', hj, hF⟩ := hF
      have hs : (⟨R, B, L, .done, m :: K, false⟩ : Mid).Step none ⟨R, B, L, m, K, false⟩ := .pop
      have hf := hs.fine hf rfl
      rcases hj with hj | hj
      · exact .quiet hs trivial (.here ⟨⟨rfl, rfl, hf, ⟨.no, by rw [show p.rip = l' from hj]; exact hF, trivial⟩, hH⟩,
          .inl (.single ⟨_, hs⟩)⟩)
      · refine .take (.go (i := .jmp l') hj rfl trivial fun _ => .quiet hs trivial (.here ⟨?_, .inl (.single ⟨_, hs⟩)⟩))
        exact ⟨rfl, rfl, hf, ⟨.no, hF, trivial⟩, hH.frame (.of (fun _ _ => rfl) rfl rfl)⟩
  | atom a k =>
    cases a with
    | more x on => exact (h.fine.here.2.2 hy).elim
    | load => exact (load_form h).later hy
    | store => exact (store_form h).later hy
    | allocS => exact (alloc_form h).later hy
    | free => exact (free_form (Img.cell_none hy _) h).later hy
    | send => exact (send_form h).later hy
    | ask =>
      obtain ⟨e, h1, h2, h3⟩ := ask_form h
      exact .quiet h1 h2 (.here ⟨h3, .inl (.single ⟨_, h1⟩)⟩)
    | take => exact (take_form h).later hy
    | present => exact (present_form h).later hy
    | payload => exact (payload_form h).later hy
    | assert => exact (assert_form h).later hy
    | stop => exact (stop_form (T := Next P M p.rip) hy h).later hy

theorem Takes.code (h : Takes I T u d p) : ∃ x, I.code p.rip = some x := by
  cases h <;> exact ⟨_, by assumption⟩

/-- Where the lines and the code end, every way does. -/
theorem Rel.ends (hy : I.yard = none) (hN : ∀ l, N ≤ l → I.code l = none) (hu : Acc (Relation.TransGen Down) u) : ∀
    {d p}, Rel P M u d p →
    Leads I Nowhere u d p := by
  induction hu with
  | intro u _ ih =>
    have key : ∀ n d p, N - p.rip = n → Rel P M u d p → Leads I Nowhere u d p := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ihn =>
      intro d p hn h
      refine (h.way hy).trans fun v d' q hq => ?_
      obtain ⟨h1, h2 | ⟨rfl, h2⟩⟩ := hq
      · exact ih v h2 h1
      · refine ihn _ ?_ d' q rfl h1
        have hp : p.rip < N := Nat.lt_of_not_le fun hp => by
          obtain ⟨_, _, h3⟩ := goes_on hy (.here h)
          obtain ⟨_, h4⟩ := h3.code
          rw [hN _ hp] at h4
          cases h4
        omega
    exact fun {d p} h => key _ d p rfl h

/-- Every way from the start of an accepted program ends. -/
theorem prog_ends (hp : p'.Accepted) : Quits (treeImg p'.code) (Mid.first p'.code) (.first p'.code.slots) := by
  obtain ⟨ro, hro, h1⟩ := typed_low p'.number p'.main hp.lockless.main [] 0 (fun _ => .num) nofun ⟨rfl, nofun⟩
  have ht : By ro .no p'.code := by
    rw [p'.code_split hp.no_locks, p'.lowBody_main hp.no_locks]
    exact Typed.app (t := .atom .stop .done) ⟨.no, ⟨rfl, rfl⟩, rfl⟩ h1
  have hf : Fine (Sound none p'.decls.memory) (fun _ => True) Regs.zero p'.code :=
    ⟨fun h => hp.spotSound h, fun _ => trivial⟩
  have hc : Closes p'.code := by
    rw [p'.code_split hp.no_locks]
    exact closes_app (.atom .stop .done) (Or.inl rfl) p'.lowBody.1
  have hl : Slack p'.code ro := fun r h => absurd h (hro.2 (fun _ => nofun) r)
  refine ⟨⟨fun q hq => ?_, fun u d p h => ?_, nofun, rfl, fun b n => ?_⟩, prog_awake hp.lockless⟩
  · have hu := (OnS.KCode.Stops.ends hp.stopsEntry (R := Regs.zero) (B := fun _ => 0) (L := [])).transGen
    refine ((start_leads hp.small.2.1 ht hf hc hl hq).along rfl).trans fun v d p ⟨h1, h2⟩ => ?_
    refine h1.ends rfl (N := p'.code.fullImage.length) (fun l hl => List.getElem?_eq_none hl) ?_
    rcases h2 with rfl | h2
    · exact hu
    · exact hu.inv h2
  · exact h.moves fun _ _ h => h
  · rw [Due.first]
    split <;> exact ⟨nofun, nofun⟩

end Gabbro.Core.Lang.M0a.OnS
