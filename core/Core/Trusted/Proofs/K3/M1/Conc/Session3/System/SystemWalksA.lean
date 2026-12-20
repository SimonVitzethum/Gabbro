module

public import Core.Trusted.Proofs.K3.M1.Conc.Session.SystemA
public import Core.Trusted.Proofs.K3.M1.Conc.Session.ProgressA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The session-walks clause of `SystemKept` over machine A for the session pair
  (assignment K3-W5b, task 1): the session automaton is the two self-loops from
  state `0`, every delivered step of the pair over the one link is `(false, 0)`
  or `(true, 0)`, so every stretch walks it. Shared characterisations used by
  the stuck-group and group-extension clauses (the delivery of a session send
  and the shape of a `WaitsOn` of the pair) are proved here as well.
-/

/-- The session transitions declared by both session texts. -/
def sessTs : List (Nat × Bool × Nat × Nat) := [(0, false, 0, 0), (0, true, 0, 0)]

/-- Steps that are `(false, 0)` or `(true, 0)` walk the session automaton. -/
theorem walksSession_sess_steps {ss : List (Bool × Nat)}
    (hss : ∀ p ∈ ss, p = (false, 0) ∨ p = (true, 0)) :
    walksSession sessTs 0 ss = true := by
  induction ss with
  | nil => rfl
  | cons p rest ih =>
    rcases hss p List.mem_cons_self with rfl | rfl
    · have hstep : walksSession sessTs 0 ((false, 0) :: rest) =
          walksSession sessTs 0 rest := rfl
      rw [hstep]
      exact ih (fun q hq => hss q (List.mem_cons_of_mem (false, 0) hq))
    · have hstep : walksSession sessTs 0 ((true, 0) :: rest) =
          walksSession sessTs 0 rest := rfl
      rw [hstep]
      exact ih (fun q hq => hss q (List.mem_cons_of_mem (true, 0) hq))

/-- Dropping a prefix of its own length from an append leaves the suffix. -/
theorem drop_append_length {α : Type} (xs ys : List α) :
    (xs ++ ys).drop xs.length = ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.drop_cons, List.cons_append]
    exact ih

/-- The link trace over a later interval is the earlier trace followed by the
    steps of the interval. -/
theorem linkTrace_add (l : Link) (label : Nat → Nat → Option CEv) (a b : Nat) :
    linkTrace l label (a + b) =
      linkTrace l label a ++
        (List.range b).flatMap (fun i => linkStep l (label (a + i))) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, List.range_zero, List.flatMap_nil, List.append_nil]
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    rw [h1]
    show linkTrace l label (a + b) ++ linkStep l (label (a + b)) = _
    rw [ih, List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [List.append_assoc]

/-- One step of the pair over the one link makes no session step, or the
    `false` self-loop, or the `true` self-loop. -/
theorem linkStep_sess_form {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hs : Nat → Hw} (hrows : ∀ k, k < 2 → M.rowsHold (sessPair.getD k "") (hs k))
    {state : Nat → (Nat → CSys) × Buffer} {label : Nat → Nat → Option CEv}
    (h0 : state 0 = ((fun k => M.init (sessPair.getD k "")), []))
    (hstep : ∀ t, SysStep (fun k => M.code (sessPair.getD k ""))
      (fun k => M.decl (sessPair.getD k "")) hs 2 sessWiring (state t) (label t)
      (state (t + 1))) (t : Nat) :
    linkStep sessLink (label t) = [] ∨ linkStep sessLink (label t) = [(false, 0)] ∨
      linkStep sessLink (label t) = [(true, 0)] := by
  obtain ⟨-, hforms⟩ := sessSysRun_inv hE hrows h0 hstep
  have hone : label t 0 = none ∨ label t 1 = none := by
    have hlabform : (∃ k e, label t = only k e) ∨ label t = (fun _ => none) := by
      have hs := hstep t
      generalize hst : state t = st at hs
      generalize hst1 : state (t + 1) = st1 at hs
      generalize hlab : label t = lb at hs
      cases hs
      · exact Or.inl ⟨_, _, rfl⟩
      · exact Or.inl ⟨_, _, rfl⟩
      · exact Or.inl ⟨_, _, rfl⟩
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
    rcases hlabform with ⟨k, e, hlab2⟩ | hlab2
    · rw [hlab2]
      by_cases hk : k = 0
      · right
        simp only [only, hk]
        exact if_neg (by omega)
      · left
        simp only [only]
        exact if_neg (fun h => hk h.symm)
    · rw [hlab2]
      exact Or.inl rfl
  have h0f := hforms t 0 (show (0 : Nat) < 2 by omega)
  have h1f := hforms t 1 (show (1 : Nat) < 2 by omega)
  rcases h0f with h0n | h0form <;> rcases h1f with h1n | h1form
  · left
    simp only [linkStep, sessLink, h0n, h1n, List.nil_append]
  · rcases h1form with (⟨d, cell, w, hev, -⟩ | ⟨d, cell, w, hev, -⟩ |
      ⟨d, cell, w, hev, -⟩ | ⟨v, d, cell, w, hev, -, -⟩ | ⟨d, cell, w, hev, -⟩ |
      ⟨m, hev, -, -⟩ | hev | ⟨l, hev⟩ | ⟨pc, n, cell, w, sc, ds, hev, -⟩ |
      ⟨cell, w, hev⟩) <;>
      simp only [linkStep, sessLink, h0n, hev, List.nil_append, List.append_nil] <;>
      first
        | exact Or.inl True.intro
        | exact Or.inr (Or.inl True.intro)
        | exact True.intro
        | exact rfl
        | exact Or.inl rfl
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr rfl)
  · rcases h0form with (⟨d, cell, w, hev, -⟩ | ⟨d, cell, w, hev, -⟩ |
      ⟨d, cell, w, hev, -⟩ | ⟨v, d, cell, w, hev, -, -⟩ | ⟨d, cell, w, hev, -⟩ |
      ⟨m, hev, -, -⟩ | hev | ⟨l, hev⟩ | ⟨pc, n, cell, w, sc, ds, hev, -⟩ |
      ⟨cell, w, hev⟩) <;>
      simp only [linkStep, sessLink, h1n, hev, List.nil_append, List.append_nil] <;>
      first
        | exact Or.inl True.intro
        | exact Or.inr (Or.inl True.intro)
        | exact True.intro
        | exact rfl
        | exact Or.inl rfl
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr rfl)
  · rcases hone with h0n | h1n
    · rcases h1form with (⟨d', cell', w', hev', -⟩ | ⟨d', cell', w', hev', -⟩ |
        ⟨d', cell', w', hev', -⟩ | ⟨v', d', cell', w', hev', -, -⟩ |
        ⟨d', cell', w', hev', -⟩ | ⟨m', hev', -, -⟩ | hev' | ⟨l', hev'⟩ |
        ⟨pc', n', cell', w', sc', ds', hev', -⟩ | ⟨cell', w', hev'⟩) <;>
        simp only [linkStep, sessLink, h0n, hev', List.nil_append, List.append_nil] <;>
        first
          | exact Or.inl True.intro
          | exact Or.inr (Or.inl True.intro)
          | exact True.intro
          | exact rfl
          | exact Or.inl rfl
          | exact Or.inr (Or.inl rfl)
          | exact Or.inr (Or.inr rfl)
    · rcases h0form with (⟨d, cell, w, hev, -⟩ | ⟨d, cell, w, hev, -⟩ |
        ⟨d, cell, w, hev, -⟩ | ⟨v, d, cell, w, hev, -, -⟩ | ⟨d, cell, w, hev, -⟩ |
        ⟨m, hev, -, -⟩ | hev | ⟨l, hev⟩ | ⟨pc, n, cell, w, sc, ds, hev, -⟩ |
        ⟨cell, w, hev⟩) <;>
        simp only [linkStep, sessLink, h1n, hev, List.nil_append, List.append_nil] <;>
        first
          | exact Or.inl True.intro
          | exact Or.inr (Or.inl True.intro)
          | exact True.intro
          | exact rfl
          | exact Or.inl rfl
          | exact Or.inr (Or.inl rfl)
          | exact Or.inr (Or.inr rfl)

/-- The session-walks clause of `SystemKept` for the session pair over A: over
    every stretch, the delivered steps of the pair walk the session from `0`. -/
theorem k3m1_sess_sysWalks {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hs : Nat → Hw} (hrows : ∀ k, k < 2 → M.rowsHold (sessPair.getD k "") (hs k))
    {state : Nat → (Nat → CSys) × Buffer} {label : Nat → Nat → Option CEv}
    (h0 : state 0 = ((fun k => M.init (sessPair.getD k "")), []))
    (hstep : ∀ t, SysStep (fun k => M.code (sessPair.getD k ""))
      (fun k => M.decl (sessPair.getD k "")) hs 2 sessWiring (state t) (label t)
      (state (t + 1))) :
    ∀ l ∈ sessWiring, (hs l.a).authenticLink = true → (hs l.b).authenticLink = true →
      ∀ q ts t0 t,
      ((fun k => M.decl (sessPair.getD k "")) l.a).session l.ch₁ = some (q, false, ts) →
      t0 ≤ t →
      (t0 = 0 ∨ ∃ sa sb, sa < t0 ∧ sb < t0 ∧
        label sa l.a = some (.env .crash) ∧ label sb l.b = some (.env .crash) ∧
        ∀ s, Nat.max sa sb ≤ s → s < t0 → linkStep l (label s) = []) →
      (∀ x ∈ (state t0).2, ¬ (x.2.1 = l.b ∧ x.2.2.1 = l.c₂ ∧ x.2.2.2.qid = l.q₂) ∧
        ¬ (x.2.1 = l.a ∧ x.2.2.1 = l.c₁ ∧ x.2.2.2.qid = l.q₁)) →
      (∀ s, t0 ≤ s → s < t → label s l.a ≠ some (.env .crash) ∧
        label s l.b ≠ some (.env .crash)) →
      walksSession ts 0 ((linkTrace l label t).drop (linkTrace l label t0).length) =
        true := by
  intro l hl _ _ q ts t0 t hsession ht0 _ _ _
  simp only [sessWiring, List.mem_singleton] at hl
  subst hl
  have hts : ts = sessTs := by
    have hsess : (Decl.ofText p_sessA).session 0 = some (q, false, ts) := hsession
    rw [pSessA_decl] at hsess
    have h2 := Option.some.inj hsess
    simp only [Prod.mk.injEq] at h2
    exact h2.2.2.symm
  subst hts
  have htrace : linkTrace sessLink label t =
      linkTrace sessLink label t0 ++
        (List.range (t - t0)).flatMap (fun i => linkStep sessLink (label (t0 + i))) := by
    have h := linkTrace_add sessLink label t0 (t - t0)
    rwa [Nat.add_sub_cancel' ht0] at h
  rw [htrace, drop_append_length]
  apply walksSession_sess_steps
  intro p hp
  simp only [List.mem_flatMap, List.mem_range] at hp
  obtain ⟨i, -, hp⟩ := hp
  rcases linkStep_sess_form hE hrows h0 hstep (t0 + i) with hstep' | hstep' | hstep'
  · rw [hstep'] at hp
    cases hp
  · rw [hstep'] at hp
    simp only [List.mem_singleton] at hp
    exact Or.inl hp
  · rw [hstep'] at hp
    simp only [List.mem_singleton] at hp
    exact Or.inr hp

/-- The delivery of a session send out of program `0` is to program `1`,
    context `0`, question `0`, payload unchanged. -/
theorem deliver_sess_send0 {v d cell w : Nat} :
    deliver (sessWiring.out 0)
        (some (.act 0 (some (.send 0 ⟨0, 0, v⟩ 0 false none)) true d cell w false)) =
      some (1, 0, ⟨0, 0, v⟩) := rfl

/-- The delivery of a session send out of program `1` is to program `0`,
    context `0`, question `0`, payload unchanged. -/
theorem deliver_sess_send1 {v d cell w : Nat} :
    deliver (sessWiring.out 1)
        (some (.act 0 (some (.send 0 ⟨0, 0, v⟩ 0 false none)) true d cell w false)) =
      some (0, 0, ⟨0, 0, v⟩) := rfl

/-- A `WaitsOn` of the pair: the waiting program is one of the two, the context
    is `0` standing at the loop head `take`, and the fed-from program differs. -/
theorem sess_waitsOn_char {M : CodeModel} (hE : M.elaborate = elaborateText)
    {u : CSys} (hu : SessInv pSessAD.length u) {k k' c : Nat}
    (hw : WaitsOn sessWiring (M.code (sessPair.getD k "")) k k' u c) :
    k < 2 ∧ c = 0 ∧ (u.ctl 0).pc = pSessAD.length + 1 ∧ k' ≠ k ∧ (u.ctl 0).reg 0 = 0 ∧ k' < 2 := by
  obtain ⟨mreg, q, hstarted, -, hinstr, -, hfeeds⟩ := hw
  obtain ⟨x, hx, hprog, hdst, hqid⟩ := hfeeds
  have hk2 : k < 2 ∧ k' < 2 ∧ ((k = 0 ∧ k' = 1) ∨ (k = 1 ∧ k' = 0)) := by
    rcases sessWiring_out k' x hx with ⟨hkx, rfl⟩ | ⟨hkx, rfl⟩
    · have hk1 : k = 1 := hprog.symm
      exact ⟨by omega, by omega, Or.inr ⟨hk1, hkx⟩⟩
    · have hk0 : k = 0 := hprog.symm
      exact ⟨by omega, by omega, Or.inl ⟨hk0, hkx⟩⟩
  have hk : k < 2 := hk2.1
  have hc0 : c = 0 := by
    have h1 : u.ref.started c = decide (c = 0) := hu.1.1 c
    rw [h1] at hstarted
    simp only [decide_eq_true_eq] at hstarted
    exact hstarted
  obtain ⟨FA, FB⟩ := sessPair_facts hE
  have hpc2 : (u.ctl c).pc = pSessAD.length + 1 ∧ mreg = 1 ∧ q = 0 := by
    have hpcInv := hu.2.1
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · obtain (hpc | hpc | hpc | hpc | hpc) := hpcInv
      · rw [hc0, hpc] at hinstr
        rw [FA.instrAsk] at hinstr
        cases hinstr
      · have hinstr2 : (M.code (sessPair.getD 0 "")).instr pSessAD.length + 1 = some (.take mreg q) := by
          rw [hc0, hpc] at hinstr
          exact hinstr
        rw [FA.instrTake] at hinstr2
        have hinj := Option.some.inj hinstr2
        simp only [Instr.take.injEq] at hinj
        exact ⟨by rw [hc0]; exact hpc, hinj.1.symm, hinj.2.symm⟩
      · rw [hc0, hpc] at hinstr
        rw [FA.instrMsg] at hinstr
        cases hinstr
      · rw [hc0, hpc] at hinstr
        rw [FA.instrSend] at hinstr
        cases hinstr
      · rw [hc0, hpc] at hinstr
        rw [FA.instrJump] at hinstr
        cases hinstr
    · obtain (hpc | hpc | hpc | hpc | hpc) := hpcInv
      · rw [hc0, hpc] at hinstr
        rw [FB.instrAsk] at hinstr
        cases hinstr
      · have hinstr2 : (M.code (sessPair.getD 1 "")).instr pSessAD.length + 1 = some (.take mreg q) := by
          rw [hc0, hpc] at hinstr
          exact hinstr
        rw [FB.instrTake] at hinstr2
        have hinj := Option.some.inj hinstr2
        simp only [Instr.take.injEq] at hinj
        exact ⟨by rw [hc0]; exact hpc, hinj.1.symm, hinj.2.symm⟩
      · rw [hc0, hpc] at hinstr
        rw [FB.instrMsg] at hinstr
        cases hinstr
      · rw [hc0, hpc] at hinstr
        rw [FB.instrSend] at hinstr
        cases hinstr
      · rw [hc0, hpc] at hinstr
        rw [FB.instrJump] at hinstr
        cases hinstr
  obtain ⟨hpc2', hmreg, hq⟩ := hpc2
  subst hmreg
  subst hq
  rw [hc0] at hpc2'
  refine ⟨hk, hc0, hpc2', ?_, ?_, hk2.2.1⟩
  · rcases hk2.2.2 with ⟨-, hkk'⟩ | ⟨-, hkk'⟩ <;> omega
  · rcases sessWiring_out k' x hx with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · have hreg0 : (u.ctl c).reg 0 = 0 := hqid.symm
      rwa [hc0] at hreg0
    · have hreg0 : (u.ctl c).reg 0 = 0 := hqid.symm
      rwa [hc0] at hreg0

end Gabbro.Core.Goal.M1.Session
