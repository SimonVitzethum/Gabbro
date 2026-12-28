module

import Core.Trusted.Proofs.Code
public import Core.Lang.M0a.Proofs.NonVacuous.Race.Breaks

/-
  What an outside party writes into a cell shared with it is no behaviour of the program, and what the program does is
  told apart from it.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.Axiomatic

/-- A cell of one word, shared with the party `1`. -/
def windowHead : List DeclLine := [.outside 1 0, .deterministic]
def windowText : List Stmt := [.const (.num 1) 1, .allocS (.num 0) (.num 2) (.num 1) 0 0 0 false,
  .share (.num 0) (.num 1), .stop]

/-- What the party writes. -/
def partyEvent (v : Nat) : Event :=
  { ctx := 1, kind := .write, loc := 0, order := .rlx, value := v, rf := none, width := 1, ty := 0 }

/-- Hardware of the text on which every row holds, the confinement of every party among them. -/
noncomputable abbrev windowHw : Hw := refHw (refText windowHead windowText) false

abbrev OpenRun (es : List (Option CEv)) : Prop :=
  (∃ u, TestRun windowHead windowText windowHw (beginAt windowHead) es u) ∧
    Axiomatic.Confined (readOf windowHead es) ∧ Axiomatic.SharesConfined (readOf windowHead es)

/-- The events of context `0` in the runs below. -/
def calmEvent : Axiomatic.Ev → Bool
  | .alloc c .. | .share c .. | .tick c .. | .touch c .. => c == 0
  | _ => false

/-- Two runs that differ in the word the party writes. -/
theorem open_runs {v w : Nat} (hv : v < 2 ^ 64) (hw : w < 2 ^ 64) : ∃ es es', OpenRun es ∧ OpenRun es' ∧
    (readOf windowHead es).event 8 = some (.access ⟨0, 0, true⟩ (partyEvent v) none 0) ∧
    (readOf windowHead es').event 8 = some (.access ⟨0, 0, true⟩ (partyEvent w) none 0) ∧
    (∀ i, i ≠ 8 → (readOf windowHead es).event i = (readOf windowHead es').event i) ∧
    (∀ i e, (readOf windowHead es).event i = some e → i < 9) ∧
    (∀ i e, i ≠ 8 → (readOf windowHead es).event i = some e → calmEvent e = true) := by
  have S : Solo windowHead windowText := solo_of rfl rfl
  have hout : (stage.decl (refText windowHead windowText)).outside 1 = true := by
    unfold CodeModel.decl Decl.ofText; dsimp only; rw [S.lines]; rfl
  refine ⟨_, _, ⟨⟨_, S.goes (refHw_steady _ _) rfl rfl rfl rfl (.const ..) (stepMild rfl) <|
      S.goes (refHw_steady _ _) rfl rfl rfl rfl
        (.allocS _ _ _ _ _ _ _ _ 0 Nat.one_pos (fun _ _ => rfl) nofun nofun (Nat.le_of_ble_eq_true rfl) nofun
          (Hw.inPool_none rfl))
        (stepKept (kept_alloc (fun _ => rfl) Nat.one_pos (Nat.le_of_ble_eq_true rfl) rfl (slots_ok 1))) <|
      S.goes (refHw_steady _ _) rfl rfl rfl rfl (.share ..)
        (stepKept (kept_share (.head _) rfl rfl rfl)) <|
      .env (r := .access 1 ⟨0, 0, true⟩ (partyEvent v) none 0)
        ⟨hout, fun _ => rfl, fun _ => .inl ⟨.head _, fun _ => rfl, .inl ⟨nofun, _, rfl, rfl, nofun,
          ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩, fun _ _ => .inr rfl⟩⟩, rfl, .inl rfl, rfl, rfl,
          rfl, rfl,
          ⟨rfl, rfl⟩, rfl, rfl, hv, nofun⟩
        ⟨fun h => (by rcases h with h | h <;> cases h), fun _ => rfl⟩
        (kept_access (.head _) rfl rfl rfl rfl nofun rfl (Nat.le_refl _) rfl Nat.one_pos (Nat.le_refl _)
          (Nat.two_pow_pos 64) rfl rfl rfl rfl nofun) (.done _)⟩,
    ⟨fun _ _ _ _ _ _ he => (by cases noEv (p := fun e => e matches .grant ..) rfl he), fun i c d hd shp he => by
        have hi : i = 5 := by
          rcases Nat.lt_trichotomy i 5 with h1 | h1 | h1
          · match i, he with
            | 0, he | 1, he | 2, he | 3, he | 4, he => cases he
          · exact h1
          · cases noEvAfter (p := isPass) (w := 5) rfl h1 he
        subst hi
        cases he
        exact ⟨holds_made (s := 2) (by omega) rfl rfl rfl rfl rfl,
          live_made (s := 2) (by omega) rfl rfl rfl rfl rfl rfl⟩⟩⟩,
    ⟨⟨_, S.goes (refHw_steady _ _) rfl rfl rfl rfl (.const ..) (stepMild rfl) <|
      S.goes (refHw_steady _ _) rfl rfl rfl rfl
        (.allocS _ _ _ _ _ _ _ _ 0 Nat.one_pos (fun _ _ => rfl) nofun nofun (Nat.le_of_ble_eq_true rfl) nofun
          (Hw.inPool_none rfl))
        (stepKept (kept_alloc (fun _ => rfl) Nat.one_pos (Nat.le_of_ble_eq_true rfl) rfl (slots_ok 1))) <|
      S.goes (refHw_steady _ _) rfl rfl rfl rfl (.share ..)
        (stepKept (kept_share (.head _) rfl rfl rfl)) <|
      .env (r := .access 1 ⟨0, 0, true⟩ (partyEvent w) none 0)
        ⟨hout, fun _ => rfl, fun _ => .inl ⟨.head _, fun _ => rfl, .inl ⟨nofun, _, rfl, rfl, nofun,
          ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩, fun _ _ => .inr rfl⟩⟩, rfl, .inl rfl, rfl, rfl,
          rfl, rfl,
          ⟨rfl, rfl⟩, rfl, rfl, hw, nofun⟩
        ⟨fun h => (by rcases h with h | h <;> cases h), fun _ => rfl⟩
        (kept_access (.head _) rfl rfl rfl rfl nofun rfl (Nat.le_refl _) rfl Nat.one_pos (Nat.le_refl _)
          (Nat.two_pow_pos 64) rfl rfl rfl rfl nofun) (.done _)⟩,
    ⟨fun _ _ _ _ _ _ he => (by cases noEv (p := fun e => e matches .grant ..) rfl he), fun i c d hd shp he => by
        have hi : i = 5 := by
          rcases Nat.lt_trichotomy i 5 with h1 | h1 | h1
          · match i, he with
            | 0, he | 1, he | 2, he | 3, he | 4, he => cases he
          · exact h1
          · cases noEvAfter (p := isPass) (w := 5) rfl h1 he
        subst hi
        cases he
        exact ⟨holds_made (s := 2) (by omega) rfl rfl rfl rfl rfl,
          live_made (s := 2) (by omega) rfl rfl rfl rfl rfl rfl⟩⟩⟩, rfl, rfl, ?_, ?_, ?_⟩
  · intro i hi
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    | 8, hi => exact absurd rfl hi
    | _ + 9, _ => rfl
  · intro i e h
    match i, h with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => omega
    | _ + 9, h => cases h
  · intro i e hi h
    match i, hi, h with
    | 0, _, h | 1, _, h | 2, _, h | 3, _, h | 4, _, h | 5, _, h | 6, _, h | 7, _, h => cases h; rfl
    | 8, hi, _ => exact absurd rfl hi
    | _ + 9, _, h => cases h

theorem handle_id (h : Handle) : h.renamed id = h := by
  unfold Handle.renamed instBase instGen
  simp only [id_eq, Nat.unpair_pair]

theorem ev_id {e : Axiomatic.Ev} (h : calmEvent e = true) : e.renamed id = e := by
  cases e with
  | alloc c b s g o l k p d ly shp =>
    simp only [Ev.renamed, instBase, instGen, id_eq, Nat.unpair_pair]
  | share c d h' shp => simp only [Ev.renamed, handle_id]
  | tick => rfl
  | touch => rfl
  | _ => cases h

/-- Two executions that differ in the word the party writes at `8`. -/
structure Alike (x y : Execution) : Prop where
  left : ∃ v, x.event 8 = some (.access ⟨0, 0, true⟩ (partyEvent v) none 0)
  right : ∃ v, y.event 8 = some (.access ⟨0, 0, true⟩ (partyEvent v) none 0)
  same : ∀ i, i ≠ 8 → x.event i = y.event i
  quiet : ∀ i e, i ≠ 8 → x.event i = some e → calmEvent e = true

theorem Alike.symm {x y : Execution} (h : Alike x y) : Alike y x :=
  ⟨h.right, h.left, fun i hi => (h.same i hi).symm, fun i e hi he => h.quiet i e hi ((h.same i hi).trans he)⟩

theorem Alike.start {x y : Execution} (h : Alike x y) (i : Nat) : x.startOf i = 0 := by
  unfold Execution.startOf
  refine List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr fun k _ hk => ?_)
  obtain ⟨v, hv⟩ := h.left
  by_cases h8 : k = 8
  · subst h8
    rcases (@decide_eq_true_iff _ (_)).mp hk |>.1 with h1 | h1 <;> cases hv.symm.trans h1
  · rcases (@decide_eq_true_iff _ (_)).mp hk |>.1 with h1 | h1 <;> cases h.quiet k _ h8 h1

variable {o : Ctx → Bool}

theorem Alike.input {x y : Execution} (h : Alike x y) (h0 : o 0 = false) {i : Nat} (hi : x.InputAt o i) :
    i ≠ 8 ∧ y.InputAt o i := by
  obtain ⟨v, hv⟩ := h.left
  have key : ∀ e, x.event i = some e → i = 8 ∨ calmEvent e = true := fun e he => by
    by_cases h8 : i = 8
    · exact .inl h8
    · exact .inr (h.quiet i e h8 he)
  have at8 : ∀ e, i = 8 → x.event i = some e → e = .access ⟨0, 0, true⟩ (partyEvent v) none 0 := fun e h8 he => by
    subst h8; exact Option.some.inj (he.symm.trans hv)
  rcases hi with (⟨_, _, h1⟩ | ⟨_, _, h1⟩ | ⟨_, _, _, _, _, _, _, h1⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h1⟩ |
      ⟨_, _, _, h1 | h1⟩ |
    ⟨_, _, _, _, h1, h2⟩ | ⟨e, h1, h2, _, h3⟩ | ⟨e, j, h1, h2, _⟩)
  · rcases key _ h1 with h8 | h8
    · cases at8 _ h8 h1
    · cases h8
  · rcases key _ h1 with h8 | h8
    · cases at8 _ h8 h1
    · cases h8
  · rcases h1 with ⟨d, ly, shp, s, h1⟩ | ⟨_, _, _, _, _, h1⟩
    · rcases key _ h1 with h8 | h8
      · cases at8 _ h8 h1
      · have h8 : i ≠ 8 := fun h8 => by cases at8 _ h8 h1
        exact ⟨h8, .inr (.inr (.inl ⟨_, _, _, _, _, _, _,   .inl ⟨d, ly, shp, s, (h.same i h8).symm.trans h1⟩⟩))⟩
    · rcases key _ h1 with h8 | h8
      · cases at8 _ h8 h1
      · cases h8
  · rcases key _ h1 with h8 | h8
    · cases at8 _ h8 h1
    · cases h8
  · rcases key _ h1 with h8 | h8
    · cases at8 _ h8 h1
    · cases h8
  · rcases key _ h1 with h8 | h8
    · cases at8 _ h8 h1
    · cases h8
  · rcases key _ h1 with h8 | h8
    · cases at8 _ h8 h1
      cases h2
    · cases h8
  · rcases key _ h1 with h8 | h8
    · cases at8 _ h8 h1
      exact h3.elim
    · cases e with
      | alloc c | share c | tick c | touch c =>
        cases eq_of_beq (show (c == 0) = true from h8)
        exact nomatch h0.symm.trans h2
      | _ => cases h8
  · rcases key _ h1 with h8 | h8
    · cases at8 _ h8 h1
      exact absurd h2 (by nofun)
    · cases e with
      | alloc | share | tick | touch => exact h2.elim
      | _ => cases h8

theorem Alike.cand {x y : Execution} (h : Alike x y) (h1 : o 1 = true) {c i : Nat} (hi : x.CourseCand o c 0 i) :
    y.CourseCand o c 0 i := by
  obtain ⟨e, he, hc, hw, ht, _⟩ := hi
  by_cases h8 : i = 8
  · subst h8
    obtain ⟨v, hv⟩ := h.left
    obtain ⟨w, hv'⟩ := h.right
    cases hv.symm.trans he
    rcases hc with hc | hc
    · exact ⟨_, hv', .inl hc, rfl, rfl, h.symm.start _⟩
    · exact hc.2.elim
  · exact ⟨e, (h.same i h8).symm.trans he, hc, hw, ht, h.symm.start _⟩

theorem Alike.course {x y : Execution} (h : Alike x y) (h1 : o 1 = true) {c i : Nat} (hi : x.InCourse o c 0 i) :
    y.InCourse o c 0 i := by
  refine ⟨h.cand h1 hi.1, fun j shp hj _ he => ?_⟩
  by_cases h8 : j = 8
  · subst h8
    obtain ⟨w, hv'⟩ := h.right
    cases hv'.symm.trans he
  · cases h.quiet j _ h8 ((h.same j h8).trans he)

open Classical in
/-- What comes from outside agrees. -/
theorem Alike.views {x y : Execution} (h : Alike x y) (h0 : o 0 = false) (h1 : o 1 = true) :
    InputsAgree o x y 0 id := by
  refine ⟨fun _ _ h => h, fun c vs vs' hx hy => .inl ?_⟩
  obtain ⟨is, hp, hm, rfl⟩ := hx
  obtain ⟨js, hq, hn, rfl⟩ := hy
  have e : is = js := Gabbro.Core.Lang.M0a.Port.increasing_unique hp hq fun i => (hm i).trans <| .trans
    ⟨fun ⟨a, b⟩ => ⟨h.cand h1 a, b.imp (h.course h1) fun b => (h.input h0 b).2⟩,
     fun ⟨a, b⟩ => ⟨h.symm.cand h1 a, b.imp (h.symm.course h1) fun b => (h.symm.input h0 b).2⟩⟩ (hn i).symm
  subst e
  rw [List.map_map, List.map_congr_left (g := fun i => if y.InputAt o i then (y.event i).map Ev.untimed else none)]
  intro i _
  by_cases hi : x.InputAt o i
  · obtain ⟨h8, hi'⟩ := h.input h0 hi
    show Option.map _ (if _ then _ else _) = _
    rw [if_pos hi, if_pos hi', ← h.same i h8]
    cases he : x.event i with
    | none => rfl
    | some e =>
      have ht := h.quiet i e h8 he
      refine congrArg some (ev_id ?_)
      cases e with
      | alloc | share | tick | touch => exact ht
      | _ => cases ht
  · have hi' : ¬ y.InputAt o i := fun hi' => hi (h.symm.input h0 hi').2
    show Option.map _ (if _ then _ else _) = _
    rw [if_neg hi, if_neg hi']
    rfl

/-- The party's own course is its write. -/
theorem Alike.party {x y : Execution} (h : Alike x y) {v : Nat}
    (hv : x.event 8 = some (.access ⟨0, 0, true⟩ (partyEvent v) none 0)) (h0 : o 0 = false) :
    x.CourseIn o 1 0 [.access ⟨0, 0, true⟩ (partyEvent v) none 0] := by
  refine ⟨[8], List.pairwise_singleton _ _, fun i => ⟨fun hi => ?_, fun hi => ?_⟩, ?_⟩
  · cases List.mem_singleton.mp hi
    refine ⟨⟨_, hv, .inl rfl, rfl, rfl, h.start _⟩, fun j shp hj _ he => ?_⟩
    cases h.quiet j _ (Nat.ne_of_lt hj) he
  · obtain ⟨⟨e, he, hc, _, _, _⟩, _⟩ := hi
    refine List.mem_singleton.mpr (Classical.byContradiction fun h8 => ?_)
    have ht := h.quiet i e h8 he
    cases e with
    | alloc c | share c | tick c | touch c =>
      cases eq_of_beq (show (c == 0) = true from ht)
      rcases hc with hc | hc
      · cases hc
      · exact nomatch h0.symm.trans hc.1
    | _ => cases ht
  · show [(x.event 8).map Ev.untimed] = _
    rw [hv]; rfl

/-- Two executions in which every context is told the same and the party `1` does two different things. -/
def PartyFree (E : Execution → Prop) (o : Ctx → Bool) : Prop :=
  ∃ x y, E x ∧ E y ∧ InputsAgree o x y 0 id ∧ ∃ es es', x.CourseIn o 1 0 es ∧ y.CourseIn o 1 0 es' ∧
    ∀ θ, ¬ (es.map (Ev.renamed θ) <+: es' ∨ es' <+: es.map (Ev.renamed θ))

theorem partyFree_of {E : Execution → Prop} {o : Ctx → Bool} (h0 : o 0 = false) (h1 : o 1 = true)
    (hE : ∀ es, OpenRun es → E (readOf windowHead es)) : PartyFree E o := by
  obtain ⟨es, es', r, r', hx, hy, hs, _, ht⟩ := open_runs (v := 0) (w := 1) (Nat.two_pow_pos 64)
    (Nat.one_lt_two_pow (by omega))
  have A : Alike (readOf windowHead es) (readOf windowHead es') := ⟨⟨_, hx⟩, ⟨_, hy⟩, hs, ht⟩
  refine ⟨_, _, hE _ r, hE _ r', A.views h0 h1, _, _, A.party hx h0, A.symm.party hy h0, fun θ h => ?_⟩
  rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
    · injection h2 with h2 _
      have h3 := congrArg (fun e : Axiomatic.Ev => match e with | .access _ e _ _ => e.value | _ => 2) h2
      first
        | exact absurd (show (0 : Nat) = 1 from h3) nofun
        | exact absurd (show (1 : Nat) = 0 from h3) nofun

/-- **What a party writes nothing in the text fixes**, on hardware on which every row holds and of a text that declares
    that it acts in one way. So the legs ask nothing of the course of a party. -/
theorem party_free : (stage.decl (refText windowHead windowText)).deterministic = true ∧
    PartyFree (stage.execsA (refText windowHead windowText) windowHw)
      (stage.decl (refText windowHead windowText)).outside ∧
    PartyFree (stage.execsB (refText windowHead windowText) windowHw)
      (stage.decl (refText windowHead windowText)).outside := by
  have S : Solo windowHead windowText := solo_of rfl rfl
  have hout : (stage.decl (refText windowHead windowText)).outside 1 = true := by
    unfold CodeModel.decl Decl.ofText; dsimp only; rw [S.lines]; rfl
  refine ⟨by unfold CodeModel.decl Decl.ofText; dsimp only; rw [S.lines]; rfl,
    partyFree_of S.inside hout fun es r => ?_, partyFree_of S.inside hout fun es r => ?_⟩
  · obtain ⟨⟨u, r⟩, _⟩ := r
    refine ⟨es, u, by rw [S.init]; exact r.run, ?_⟩
    rw [S.start, S.dom, S.durable]
  · obtain ⟨⟨u, r⟩, c1, c2⟩ := r
    have h9 := AB.coupled_fit (hw := windowHw) stage (p := refText windowHead windowText) rfl
      (by rw [S.init]; exact r.run) (by rw [S.start]; exact r.kept.keeps) (by rw [S.dom, S.durable]; exact c1)
      (by rw [S.dom, S.durable]; exact c2)
    rw [S.dom, S.durable] at h9
    exact h9

end Gabbro.Core.Lang.M0a
