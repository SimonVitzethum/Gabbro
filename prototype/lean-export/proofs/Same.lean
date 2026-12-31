import SameBlock
/-! # Every statement and every block does what its Lean text does -/
open Spec Prog Source Means Runs

namespace Same
section
variable {K V : Type} [DecidableEq K] {I : Sem K V} {key : Int → K} {here : (K × K) ⊕ K → List V → V × List V} {D : desk.Desk} {M : Lower.Me}
variable (hk : Texts D key) (hm : ∀ f, here (called key D M f) = I.call (full key D f))

include hk hm in
/-- A loop with a variable of its own, over the values `vs`. -/
theorem for_same {A : Lower.Around} {L : List K} {ls bs : List Name} (hA : Stands key A L ls bs) {b : Block} (ih : BlockOwes_ I key here D M b)
    {x : Option Name} (hx : New key L x) (hb : FitsB key (L ++ added key x) b) (hc : CheckedB key b)
    (hw : ∀ y, x = some y → key y ∉ b.writes.map key) {ρ : Means.Store (Key K) V} {σ : Means.Store K V} (h : Agree ρ σ)
    {α : Type} (g : α → V) (vs : List α) (G : Means.Store K V → Out V) (k : Means.Store (Key K) V → Out V)
    (hG : ∀ ρ' σ', through (fun a ρ => Done.end key (block I key D M.fails b (Store.bind key ρ x (g a))) x ρ) vs σ = .go σ' → Agree ρ' σ' → k ρ' = G σ')
    (hl : through (fun a ρ => Done.end key (block I key D M.fails b (Store.bind key ρ x (g a))) x ρ) vs σ ≠ .lost) :
    (b.leaves = false → k (ρ.sets I.unit (tuple key (Lower.state D b.writes b.makes))
      (Gab'.every vs (valuesOf key (through_ D b.writes b.makes) σ) fun y s => (act I key here (Lower.block D M (Lower.inLoop D A b) b)
        ((ρ.set (binds key (Lower.binder x)) (g y)).sets I.unit (tuple key (Lower.state D b.writes b.makes)) s) fun _ => .wrong).vals)) =
      close key G ls bs (through (fun a ρ => Done.end key (block I key D M.fails b (Store.bind key ρ x (g a))) x ρ) vs σ)) ∧
    (b.leaves = true → after
      (Gab'.everyFlow vs (valuesOf key (through_ D b.writes b.makes) σ) fun y s => (act I key here (Lower.block D M (Lower.inLoop D A b) b)
        ((ρ.set (binds key (Lower.binder x)) (g y)).sets I.unit (tuple key (Lower.state D b.writes b.makes)) s) fun _ => .wrong).flows)
      (fun vs => k (ρ.sets I.unit (tuple key (Lower.state D b.writes b.makes)) vs)) =
      close key G ls bs (through (fun a ρ => Done.end key (block I key D M.fails b (Store.bind key ρ x (g a))) x ρ) vs σ)) := by
  have hn : Named_ key L b.writes b.makes := (block_names b hb).less (List.subset_append_left _ _)
  have h1 : ∀ a σ, Every (Keeps (· ∈ (through_ D b.writes b.makes).map key) σ) (Done.end key (block I key D M.fails b (Store.bind key σ x (g a))) x σ) :=
    fun a σ => keeps_through hn (loop_keeps I key D M.fails x b hb (g a) σ) hk
  have h2 := fun a τ hτ hl => pass_same (I := I) (here := here) (M := M) hk hA ih hx hb hc hw h (g a) τ hτ hl
  have h3 := through_every h1 vs σ
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rw [e] at h2
    have hg : ∀ a τ, Goes (Done.end key (block I key D M.fails b (Store.bind key τ x (g a))) x τ) := fun a τ => goes_end (block_goes I key D M.fails b e _) _ _
    obtain ⟨τ, t1, t2⟩ := every_same (T := valuesOf key (through_ D b.writes b.makes)) (C := (· ∈ (through_ D b.writes b.makes).map key)) (σ0 := σ) hg
      (f' := fun y s => (act I key here (Lower.block D M (Lower.inLoop D A b) b)
        ((ρ.set (binds key (Lower.binder x)) (g y)).sets I.unit (tuple key (Lower.state D b.writes b.makes)) s) fun _ => .wrong).vals)
      (fun a τ υ hτ he => by
        have := h2 a τ hτ (by rw [he]; exact fun e => nomatch e)
        rw [this, he]; rfl) h1 vs σ (Keeps.refl _ σ) hl
    rw [t2, t1, state_tuple]
    rw [t1] at h3 hG
    exact hG _ τ rfl (sets_agree I.unit _ h h3)
  · rw [e] at h2
    rw [everyFlow_same (T := valuesOf key (through_ D b.writes b.makes)) (B := valuesOf key bs) (C := (· ∈ (through_ D b.writes b.makes).map key)) (σ0 := σ)
      (fun a τ hτ he => by rw [h2 a τ hτ he]; exact flows_of he) h1 vs σ (Keeps.refl _ σ) hl, state_tuple]
    exact loop_next h hl (through_passes _ _) h3 hG

omit [DecidableEq K] in
theorem close_leaves {ls bs : List Name} {y : Done K V} (h : Leaves y) (G G' : Means.Store K V → Out V) : close key G ls bs y = close key G' ls bs y := by
  cases y <;> first | exact h.elim | rfl

/-- What is written goes through, for a statement that makes no variable for those behind it. -/
theorem stmt_through (hk : Texts D key) {L : List K} {s : Stmt} (h : FitsS key L s) (hb : s.binds = none) (σ : Means.Store K V) :
    Every (Keeps (· ∈ (through_ D s.writes s.makes).map key) σ) (stmt I key D M.fails s σ) :=
  (stmt_keeps I key D M.fails s h σ).mono fun _ g => g.mono fun k hk' => hk'.elim (changed_through hk (stmt_names s h)) fun h => by
    rw [hb] at h; exact nomatch h

/-- The name that waits for the value of a call that may fail. -/
def waits : Target → Tree
  | .bind x => Lower.binder x
  | _ => leaf pattern.VALUE 0
/-- The line behind a call. -/
def behind (D : desk.Desk) (M : Lower.Me) (A : Lower.Around) (fails : Bool) : Target → List Tree
  | .bind x => if fails then [] else [.node pattern.LET 0 [Lower.binder x, Lower.result]]
  | .to p => [Lower.put D M p (leaf (if fails then pattern.VALUE else pattern.RESULT) 0)]
  | .returned => [Lower.give M A.backs source.RETURN (leaf (if fails then pattern.VALUE else pattern.RESULT) 0)]
  | .nobody => []

theorem effect_text (A : Lower.Around) (t : Target) (f : Item) (as : List Arg) (h : Handler) : Lower.stmt D M A (.effect t f as h) =
    (if as.any Arg.isLent then .node pattern.LET 0 [.node pattern.TUPLE 0 (Lower.result :: Lower.givenBack 0 as), Lower.called D M f as] ::
      Lower.putBack D M 0 as else []) ++
    ((if !h.isNone then [.node pattern.MUST 0 [if as.any Arg.isLent then Lower.result else Lower.called D M f as, Lower.handler D M A h, waits t]]
      else []) ++ behind D M A (!h.isNone) t) := by
  rw [← List.append_assoc]; unfold Lower.stmt; cases t <;> rfl

include hm in
/-- What is done with the value of a call that did not fail. -/
theorem ok_same {A : Lower.Around} {L : List K} {ls bs : List Name} (hA : Stands key A L ls bs) {t : Target} {as : List Arg}
    (hl : Loose key t as) {ρ : Means.Store (Key K) V} {σ0 σ : Means.Store K V} (h : Agree ρ σ)
    (hw : Keeps (fun k => ∃ p ∈ lentOf as, key p.name = k) σ0 σ) (rest : List Tree) (G : Means.Store K V → Out V) (a : V)
    (hG : ∀ ρ' σ', finish I key D M.fails σ0 t a σ = .go σ' → Agree ρ' σ' → run (acts I key here rest) ρ' = G σ') :
    run (acts I key here (behind D M A true t ++ rest)) (ρ.set (binds key (waits t)) a) =
      close key G ls bs (finish I key D M.fails σ0 t a σ) := by
  have h1 : Agree (ρ.set (.value) a) σ := set_other (x := .value) h (fun _ h => nomatch h) a
  have h2 := value_val (I := I) (key := key) (here := here) (ρ.set .value a)
  rw [set_same] at h2
  cases t with
  | nobody => exact hG _ _ rfl h1
  | bind x => exact hG _ _ rfl (binder_agree h x a)
  | «to» p =>
    show run (acts I key here (Lower.put D M p (leaf pattern.VALUE 0) :: rest)) (ρ.set .value a) = _
    rw [run_cons]
    obtain ⟨ρ'', e, b⟩ := finish_same (I := I) hm hA hl h1 hw (leaf pattern.VALUE 0) (run (acts I key here rest))
    rw [e]; rw [h2] at b
    exact hG _ _ rfl b
  | returned =>
    show run (acts I key here (Lower.give M A.backs source.RETURN (leaf pattern.VALUE 0) :: rest)) (ρ.set .value a) = _
    rw [run_cons, return_same hA h1 G, h2]; rfl

include hk hm

mutual
theorem stmt_same : ∀ s : Stmt, StmtOwes I key here D M s
  | .bind x e t => by
    intro A L ls bs hf hc hA ρ σ h rest G hG hl
    unfold stmt at hG ⊢
    have h1 : val I key here ρ (Lower.value D M e) = expr I key D σ e := (value_same h hm e).val
    cases t with
    | none =>
      unfold Lower.stmt; rw [List.singleton_append, run_cons, act_let _ _ _ _ _ (binder_row x), h1]
      exact hG _ _ rfl (binder_agree h x _)
    | some t =>
      unfold Lower.stmt; rw [List.singleton_append, run_cons, act_let_typed _ _ _ _ _ _ (binder_row x), h1]
      exact hG _ _ rfl (binder_agree h x _)
  | .set p e => by
    intro A L ls bs hf hc hA ρ σ h rest G hG hl
    unfold stmt at hG ⊢
    have h1 : val I key here ρ (Lower.value D M e) = expr I key D σ e := (value_same h hm e).val
    unfold Lower.stmt; rw [List.singleton_append, run_cons, put_same h hm, h1]
    exact hG _ _ rfl (set_agree h _ _)
  | .effect t f as h => by
    intro A L ls bs hf hc hA ρ σ ha rest G hG hl
    unfold FitsS at hf; unfold CheckedS at hc
    obtain ⟨-, h2, h3, h4⟩ := hf
    rw [effect_text, List.append_assoc, List.append_assoc]
    obtain ⟨ρ', r1, r2, r3⟩ := call_same (I := I) hm (f := f) h2 (
      (if !h.isNone then [.node pattern.MUST 0 [if as.any Arg.isLent then Lower.result else Lower.called D M f as, Lower.handler D M A h, waits t]]
        else []) ++ (behind D M A (!h.isNone) t ++ rest)) ha
    refine r1.trans ?_
    clear r1
    unfold stmt at hG hl ⊢; dsimp only at hG hl ⊢
    have hw := writeAll_lent (I := I) (key := key) (D := D) (I.call (full key D f) (as.map (arg I key D σ))).2 as σ
    generalize writeAll I _ _ σ = σ1 at r2 hG hl hw ⊢
    generalize I.call (full key D f) (as.map (arg I key D σ)) = got at r3 hG hl ⊢
    cases h with
    | none =>
      show run (acts I key here (behind D M A false t ++ rest)) ρ' = close key G ls bs (finish I key D M.fails σ t got.1 σ1)
      have hn : t ≠ .nobody → as.any Arg.isLent = true := hc.1 rfl
      cases t with
      | nobody => exact hG _ _ rfl r2
      | bind x =>
        rw [hn (fun e => nomatch e), ite_eq_left rfl] at r3
        show run (acts I key here (.node pattern.LET 0 [Lower.binder x, Lower.result] :: rest)) ρ' = _
        rw [run_cons, act_let _ _ _ _ _ (binder_row x), r3]
        exact hG _ _ rfl (binder_agree r2 x _)
      | «to» p =>
        rw [hn (fun e => nomatch e), ite_eq_left rfl] at r3
        show run (acts I key here (Lower.put D M p Lower.result :: rest)) ρ' = _
        rw [run_cons]
        obtain ⟨ρ'', e, a⟩ := finish_same (I := I) hm hA h2 r2 hw Lower.result (run (acts I key here rest))
        rw [e]; rw [r3] at a
        exact hG _ _ rfl a
      | returned =>
        rw [hn (fun e => nomatch e), ite_eq_left rfl] at r3
        show run (acts I key here (Lower.give M A.backs source.RETURN Lower.result :: rest)) ρ' = _
        rw [run_cons, return_same hA r2 G, r3]; rfl
    | pass =>
      show run (acts I key here (.node pattern.MUST 0 [_, .node pattern.HANDLER 0 [Lower.failure, Lower.give M A.backs source.FAIL Lower.failure], _] :: _)) ρ' = _
      rw [run_cons, act_must, r3]
      show Gab'.must (I.either got.1) _ _ = close key G ls bs (match false, I.either got.1 with | true, _ => _ | false, .ok v => _ | false, .error e => _)
      have hG' : ∀ a, I.either got.1 = .ok a → _ := fun a e ρ'' σ'' he hs => hG ρ'' σ'' (by show (match false, I.either got.1 with | true, _ => _ | false, .ok v => _ | false, .error e => _) = _; rw [e]; exact he) hs
      cases e : I.either got.1 with
      | ok a => exact ok_same hm hA h2 r2 hw rest G a (hG' a e)
      | error e1 =>
        show act I key here (Lower.give M A.backs source.FAIL (leaf pattern.FAILURE 0)) (ρ'.set .failure e1) (fun _ => .wrong) = _
        rw [fail_same hA (set_other (x := .failure) r2 (fun _ h => nomatch h) e1) G, failure_val, set_same]; rfl
    | other x b =>
      show run (acts I key here (.node pattern.MUST 0 [_, .node pattern.HANDLER 0 [Lower.binder x, Lower.block D M A b], _] :: _)) ρ' = _
      rw [run_cons, act_must, r3]
      unfold FitsH at h4; obtain ⟨h5, h6, h7⟩ := h4
      show Gab'.must (I.either got.1) _ _ = close key G ls bs (match false, I.either got.1 with | true, _ => _ | false, .ok v => _ | false, .error e => _)
      have hG' : ∀ a, I.either got.1 = .ok a → _ := fun a e ρ'' σ'' he hs => hG ρ'' σ'' (by show (match false, I.either got.1 with | true, _ => _ | false, .ok v => _ | false, .error e => _) = _; rw [e]; exact he) hs
      cases e : I.either got.1 with
      | ok a => exact ok_same hm hA h2 r2 hw rest G a (hG' a e)
      | error e' =>
        show act I key here (Lower.block D M A b) (ρ'.set (binds key (Lower.binder x)) e') _ = close key G ls bs (handler I key D M.fails (.other x b) e' σ1)
        have hl' : block I key D M.fails b (Store.bind key σ1 x e') ≠ .lost := by
          intro h8
          refine hl ?_
          show (match false, I.either got.1 with | true, _ => _ | false, .ok v => _ | false, .error e => _) = _
          rw [e]; show handler I key D M.fails (.other x b) e' σ1 = _
          unfold handler; rw [h8]; cases x <;> rfl
        have hA' := hA.more (List.subset_append_left L (added key x))
        have h8 := block_ends I key D M.fails b h6 h7 (Store.bind key σ1 x e')
        have h9 := block_same b h7 (hc.2 : CheckedB key b) hA' (binder_agree r2 x e') (fun _ => .wrong) (fun _ _ _ => rfl)
          (fun e => by rw [h6] at e; exact nomatch e) hl' fun _ => .wrong
        rw [h9]; unfold handler
        rw [close_leaves (leaves_end h8 x σ1) G fun _ => .wrong, close_end hA (fun _ _ _ => rfl) h5]
  | .ret none => by
    intro A L ls bs hf hc hA ρ σ h rest G hG hl
    unfold stmt Lower.stmt; rw [List.singleton_append, run_cons, return_same hA h G]
    unfold leaf val; rw [mean_node ρ _ _ (by decide)]; rfl
  | .ret (some e) => by
    intro A L ls bs hf hc hA ρ σ h rest G hG hl
    have h1 : val I key here ρ (Lower.value D M e) = expr I key D σ e := (value_same h hm e).val
    unfold stmt Lower.stmt; rw [List.singleton_append, run_cons, return_same hA h G, h1]
  | .fail e => by
    intro A L ls bs hf hc hA ρ σ h rest G hG hl
    have h1 : val I key here ρ (Lower.value D M e) = expr I key D σ e := (value_same h hm e).val
    unfold stmt Lower.stmt; rw [List.singleton_append, run_cons, fail_same hA h G, h1]
  | .stop => by
    intro A L ls bs hf hc hA ρ σ h rest G hG hl
    unfold stmt Lower.stmt; rw [List.singleton_append, run_cons, act_stop, hA.loop]
    show Out.flow (.stop ((ls.map Lower.name).map _)) = _
    rw [names_vals h]; rfl
  | .again => by
    intro A L ls bs hf hc hA ρ σ h rest G hG hl
    unfold stmt Lower.stmt; rw [List.singleton_append, run_cons, act_again, hA.loop]
    show Out.flow (.again ((ls.map Lower.name).map _)) = _
    rw [names_vals h]; rfl
  | .when c a => by
    intro A L ls bs hf hc hA ρ σ h rest G hG hl
    have ht := stmt_through (I := I) (M := M) hk hf rfl σ
    unfold FitsS at hf; unfold CheckedS at hc
    have h1 : val I key here ρ (Lower.plain D M c) = expr I key D σ c := (plain_same h hm c).val
    have hA' : ∀ t, Stands key { A with tail := t } L ls bs := fun _ => ⟨hA.loop, hA.backs, hA.loop_in, hA.backs_in⟩
    unfold Stmt.writes Stmt.makes at ht
    unfold stmt at hG hl ht ⊢; unfold Lower.stmt; dsimp only
    cases he : a.ends with
    | true =>
      rw [ite_eq_left rfl, List.singleton_append, run_cons, act_if_open, h1]
      split
      case isFalse hb => exact hG _ _ (ite_eq_right hb) h
      case isTrue hb =>
        rw [ite_eq_left hb] at hl
        rw [block_same a hf hc (hA' _) h (fun _ => .wrong) (fun _ _ _ => rfl) (fun e => by rw [he] at e; exact nomatch e) hl]
        exact close_leaves (block_ends I key D M.fails a he hf σ) _ _
    | false =>
      have hn := block_names a hf
      have h2 := asks_onward (V := V) (key := key) (L := L) a.leaves (xs := through_ D a.writes a.makes)
        fun x hx => through_known hk hn (block_known a hf) (List.mem_map_of_mem hx)
      have h3 : (if I.isTrue (expr I key D σ c) = true then act I key here (Lower.block D M { A with tail := Lower.onward a.leaves (Lower.state D a.writes a.makes) } a) ρ fun _ => .wrong
          else act I key here (.node pattern.LINES 0 [Lower.onward a.leaves (Lower.state D a.writes a.makes)]) ρ fun _ => .wrong) =
          close key (onwardOf (key := key) a.leaves (through_ D a.writes a.makes)) ls bs
            (if I.isTrue (expr I key D σ c) = true then block I key D M.fails a σ else .go σ) := by
        split
        case isTrue hb =>
          rw [ite_eq_left hb] at hl
          exact block_same a hf hc (hA' _) h _ h2 (fun _ _ _ g => onward_same _ _ _ g) hl _
        case isFalse => rw [act_lines]; exact onward_same _ _ _ h
      rw [ite_eq_right Bool.false_ne_true, List.singleton_append, run_cons]
      cases hv : a.leaves with
      | false =>
        rw [hv] at h3
        rw [ite_eq_right Bool.false_ne_true, act_if, h1, h3, state_tuple]
        exact value_next h (by split <;> first | exact block_goes I key D M.fails a hv σ | trivial) hl ht hG ls bs
      | true =>
        rw [hv] at h3
        rw [ite_eq_left rfl, act_if_next, h1, h3, state_tuple]
        exact flow_next h hl ht hG
  | .choose c a b => by
    intro A L ls bs hf hc hA ρ σ h rest G hG hl
    have ht := stmt_through (I := I) (M := M) hk hf rfl σ
    have hn := stmt_names _ hf
    have hq := stmt_known _ hf
    unfold FitsS at hf; unfold CheckedS at hc
    have h1 : val I key here ρ (Lower.plain D M c) = expr I key D σ c := (plain_same h hm c).val
    have hA' : ∀ t, Stands key { A with tail := t } L ls bs := fun _ => ⟨hA.loop, hA.backs, hA.loop_in, hA.backs_in⟩
    unfold Stmt.writes Stmt.makes at ht hn hq
    unfold stmt at hG hl ht ⊢; unfold Lower.stmt; dsimp only
    cases he : (a.ends && b.ends) with
    | true =>
      have he' := he; rw [Bool.and_eq_true] at he'
      rw [ite_eq_left rfl, List.singleton_append, run_cons, act_if_last, h1]
      split
      case isTrue hb =>
        rw [ite_eq_left hb] at hl
        rw [block_same a hf.1 hc.1 (hA' _) h (fun _ => .wrong) (fun _ _ _ => rfl) (fun e => by rw [he'.1] at e; exact nomatch e) hl]
        exact close_leaves (block_ends I key D M.fails a he'.1 hf.1 σ) _ _
      case isFalse hb =>
        rw [ite_eq_right hb] at hl
        rw [block_same b hf.2 hc.2 (hA' _) h (fun _ => .wrong) (fun _ _ _ => rfl) (fun e => by rw [he'.2] at e; exact nomatch e) hl]
        exact close_leaves (block_ends I key D M.fails b he'.2 hf.2 σ) _ _
    | false =>
      have h2 := asks_onward (V := V) (key := key) (L := L) (a.leaves || b.leaves) (xs := through_ D (a.writes ++ b.writes) (a.makes ++ b.makes))
        fun x hx => through_known hk hn hq (List.mem_map_of_mem hx)
      have h3 : (if I.isTrue (expr I key D σ c) = true
          then act I key here (Lower.block D M { A with tail := Lower.onward (a.leaves || b.leaves) (Lower.state D (a.writes ++ b.writes) (a.makes ++ b.makes)) } a) ρ fun _ => .wrong
          else act I key here (Lower.block D M { A with tail := Lower.onward (a.leaves || b.leaves) (Lower.state D (a.writes ++ b.writes) (a.makes ++ b.makes)) } b) ρ fun _ => .wrong) =
          close key (onwardOf (key := key) (a.leaves || b.leaves) (through_ D (a.writes ++ b.writes) (a.makes ++ b.makes))) ls bs
            (if I.isTrue (expr I key D σ c) = true then block I key D M.fails a σ else block I key D M.fails b σ) := by
        split
        case isTrue hb =>
          rw [ite_eq_left hb] at hl
          exact block_same a hf.1 hc.1 (hA' _) h _ h2 (fun _ _ _ g => onward_same _ _ _ g) hl _
        case isFalse hb =>
          rw [ite_eq_right hb] at hl
          exact block_same b hf.2 hc.2 (hA' _) h _ h2 (fun _ _ _ g => onward_same _ _ _ g) hl _
      rw [ite_eq_right Bool.false_ne_true, List.singleton_append, run_cons]
      cases hv : (a.leaves || b.leaves) with
      | false =>
        rw [hv] at h3
        have hv' := Bool.or_eq_false_iff.mp hv
        rw [ite_eq_right Bool.false_ne_true, act_if, h1, h3, state_tuple]
        exact value_next h (by split <;> first | exact block_goes I key D M.fails a hv'.1 σ | exact block_goes I key D M.fails b hv'.2 σ) hl ht hG ls bs
      | true =>
        rw [hv] at h3
        rw [ite_eq_left rfl, act_if_next, h1, h3, state_tuple]
        exact flow_next h hl ht hG
  | .while c m b => by
    intro A L ls bs hf hc hA ρ σ h rest G hG hl
    have ht := stmt_through (I := I) (M := M) hk hf rfl σ
    unfold FitsS at hf; unfold CheckedS at hc
    unfold Stmt.writes Stmt.makes at ht
    unfold stmt at hG hl ht ⊢; unfold Lower.stmt
    have hn := block_names b hf
    have hS : ∀ τ, Keeps (· ∈ (through_ D b.writes b.makes).map key) σ τ →
        Agree (ρ.sets I.unit (tuple key (Lower.state D b.writes b.makes)) (valuesOf key (through_ D b.writes b.makes) τ)) τ :=
      fun τ hτ => by rw [state_tuple]; exact sets_agree I.unit _ h hτ
    have hC : ∀ τ, Every (Keeps (· ∈ (through_ D b.writes b.makes).map key) τ) (block I key D M.fails b τ) :=
      fun τ => keeps_through hn (block_keeps I key D M.fails b hf τ) hk
    have h2 := fun τ hτ hl => turn_same (I := I) (here := here) (M := M) hk hA (block_same b) hf hc h τ hτ hl
    rw [List.singleton_append, run_cons]
    cases hv : b.leaves with
    | false =>
      rw [hv] at h2
      show act I key here (.node pattern.WHILE 0 _) ρ _ = _
      rw [act_while, state_vals I here h]
      obtain ⟨τ, t1, t2⟩ := while_same (T := valuesOf key (through_ D b.writes b.makes)) (C := (· ∈ (through_ D b.writes b.makes).map key)) (σ0 := σ)
        (m' := fun s => I.toInt (val I key here (ρ.sets I.unit (tuple key (Lower.state D b.writes b.makes)) s) (Lower.plain D M m)))
        (c' := fun s => I.isTrue (val I key here (ρ.sets I.unit (tuple key (Lower.state D b.writes b.makes)) s) (Lower.plain D M c)))
        (f' := fun s => (act I key here (Lower.block D M (Lower.inLoop D A b) b) (ρ.sets I.unit (tuple key (Lower.state D b.writes b.makes)) s) fun _ => .wrong).vals)
        (fun τ hτ => congrArg I.toInt (plain_same (hS τ hτ) hm m).val) (fun τ hτ => congrArg I.isTrue (plain_same (hS τ hτ) hm c).val)
        (block_goes I key D M.fails b hv)
        (fun τ υ hτ he => by
          have := h2 τ hτ (by rw [he]; exact fun e => nomatch e)
          show Out.vals (act I key here _ _ _) = _
          rw [this, he]; rfl) hC σ (Keeps.refl _ σ) hl
      show run (acts I key here rest) (ρ.sets I.unit _ (Gab'.while (valuesOf key _ σ) _ _ _)) = _
      rw [t2, t1, state_tuple]
      rw [t1] at ht hG
      exact hG _ τ rfl (sets_agree I.unit _ h ht)
    | true =>
      rw [hv] at h2
      show act I key here (.node pattern.LOOP 0 _) ρ _ = _
      rw [act_loop, state_vals I here h]
      have h3 := loop_same (T := valuesOf key (through_ D b.writes b.makes)) (B := valuesOf key bs) (C := (· ∈ (through_ D b.writes b.makes).map key)) (σ0 := σ)
        (m' := fun s => I.toInt (val I key here (ρ.sets I.unit (tuple key (Lower.state D b.writes b.makes)) s) (Lower.plain D M m)))
        (c' := fun s => I.isTrue (val I key here (ρ.sets I.unit (tuple key (Lower.state D b.writes b.makes)) s) (Lower.plain D M c)))
        (f' := fun s => (act I key here (Lower.block D M (Lower.inLoop D A b) b) (ρ.sets I.unit (tuple key (Lower.state D b.writes b.makes)) s) fun _ => .wrong).flows)
        (fun τ hτ => congrArg I.toInt (plain_same (hS τ hτ) hm m).val) (fun τ hτ => congrArg I.isTrue (plain_same (hS τ hτ) hm c).val)
        (fun τ hτ he => by show Out.flows (act I key here _ _ _) = _; rw [h2 τ hτ he]; exact flows_of he) hC σ (Keeps.refl _ σ) hl
      refine (congrArg (fun x => after x _) h3).trans ?_
      rw [state_tuple]
      exact loop_next h hl (repeated_passes _) ht hG
  | .for x a z b => by
    intro A L ls bs hf hc hA ρ σ h rest G hG hl
    unfold FitsS at hf; unfold CheckedS at hc
    unfold stmt at hG hl ⊢; unfold Lower.stmt
    have h1 : val I key here ρ (Lower.plain D M a) = expr I key D σ a := (plain_same h hm a).val
    have h2 : val I key here ρ (Lower.plain D M z) = expr I key D σ z := (plain_same h hm z).val
    obtain ⟨f1, f2⟩ := for_same (I := I) (here := here) (M := M) hk hm hA (block_same b) hf.1 hf.2 hc.2 hc.1 h I.int
      (upTo (I.toInt (expr I key D σ a)) (I.toInt (expr I key D σ z))) G (run (acts I key here rest)) hG hl
    rw [List.singleton_append, run_cons]
    cases hv : b.leaves with
    | false =>
      show act I key here (.node pattern.FOR 0 _) ρ _ = _
      rw [act_for, state_vals I here h, h1, h2, each_every]; exact f1 hv
    | true =>
      show act I key here (.node pattern.FOR_NEXT 0 _) ρ _ = _
      rw [act_for_next, state_vals I here h, h1, h2, eachFlow_every]; exact f2 hv
  | .each x xs b => by
    intro A L ls bs hf hc hA ρ σ h rest G hG hl
    unfold FitsS at hf; unfold CheckedS at hc
    unfold stmt at hG hl ⊢; unfold Lower.stmt
    have h1 : val I key here ρ (Lower.plain D M xs) = expr I key D σ xs := (plain_same h hm xs).val
    obtain ⟨f1, f2⟩ := for_same (I := I) (here := here) (M := M) hk hm hA (block_same b) hf.1 hf.2 hc.2 hc.1 h id
      (I.elems (expr I key D σ xs)) G (run (acts I key here rest)) hG hl
    rw [List.singleton_append, run_cons]
    cases hv : b.leaves with
    | false =>
      show act I key here (.node pattern.EACH 0 _) ρ _ = _
      rw [act_each, state_vals I here h, h1]; exact f1 hv
    | true =>
      show act I key here (.node pattern.EACH_NEXT 0 _) ρ _ = _
      rw [act_each_next, state_vals I here h, h1]; exact f2 hv
theorem block_same : ∀ b : Block, BlockOwes_ I key here D M b
  | .of ss => by
    intro A L ls bs hf hc hA ρ σ h G hG ht hl k
    unfold FitsB at hf; unfold CheckedB at hc; obtain ⟨E, hf⟩ := hf
    unfold block at hl ⊢; unfold Lower.block; rw [act_lines]
    exact stmts_same ss hf hc hA (fun _ hk => hk) h G hG ht hl
theorem stmts_same : ∀ (ss : List Stmt) {A : Lower.Around} {O L E : List K} {ls bs : List Name}, FitsL key O L ss E → CheckedL key ss →
    Stands key A O ls bs → O ⊆ L → ∀ {ρ : Means.Store (Key K) V} {σ : Means.Store K V}, Agree ρ σ → ∀ (G : Means.Store K V → Out V), Asks O G →
    (lastEnds ss = false → ∀ ρ' σ', Agree ρ' σ' → run (acts I key here [A.tail]) ρ' = G σ') → stmts I key D M.fails ss σ ≠ .lost →
    run (acts I key here (Lower.stmts D M A ss ++ if lastEnds ss then [] else [A.tail])) ρ = close key G ls bs (stmts I key D M.fails ss σ)
  | [], A, O, L, E, ls, bs, hf, hc, hA, hO, ρ, σ, h, G, hG, ht, hl => by
    unfold Lower.stmts stmts lastEnds; exact ht (by unfold lastEnds; rfl) ρ σ h
  | s :: ss, A, O, L, E, ls, bs, hf, hc, hA, hO, ρ, σ, h, G, hG, ht, hl => by
    unfold FitsL at hf; unfold CheckedL at hc
    obtain ⟨L', h0, -, h2, h3⟩ := hf
    unfold Lower.stmts; unfold stmts at hl ⊢; rw [List.append_assoc]
    have hb : New key O s.binds := by
      intro y hy
      have : y < desk.TOKENS ∧ key y ∉ L' := by
        cases s with
        | bind x e t => unfold FitsS at h2; exact h2 y hy
        | effect t f as h' =>
          unfold FitsS at h2
          cases t with
          | bind x => exact h2.2.2.1 y hy
          | _ => exact nomatch hy
        | _ => exact nomatch hy
      exact ⟨this.1, fun e => this.2 (h0 e)⟩
    rw [close_end hA hG hb]
    have hl' : ∀ σ', stmt I key D M.fails s σ = .go σ' → stmts I key D M.fails ss σ' ≠ .lost := by
      intro σ' e e'
      rw [e] at hl
      refine hl ?_
      show Done.end key (stmts I key D M.fails ss σ') _ _ = _
      rw [e']; cases s.binds <;> rfl
    have hs : stmt I key D M.fails s σ ≠ .lost := by
      intro e; rw [e] at hl; refine hl ?_
      show Done.end key .lost _ _ = _
      cases s.binds <;> rfl
    cases ss with
    | nil =>
      cases he : s.ends with
      | true =>
        have h4 := stmt_ends I key D M.fails s he h2 σ
        rw [stmt_same s h2 hc.1 (hA.more h0) h _ (fun _ => .wrong) (fun ρ' σ' e => by rw [e] at h4; exact h4.elim) hs]
        generalize stmt I key D M.fails s σ = y at h4
        cases y <;> first | exact h4.elim | rfl
      | false =>
        have h5 : lastEnds [s] = false := by unfold lastEnds; exact he
        rw [h5] at ht ⊢
        rw [stmt_same s h2 hc.1 (hA.more h0) h _ G (fun ρ' σ' e a => by
          unfold Lower.stmts; exact ht rfl ρ' σ' a) hs]
        generalize stmt I key D M.fails s σ = y
        cases y <;> first | (unfold Done.then stmts; rfl) | rfl
    | cons t ss =>
      have h5 : lastEnds (s :: t :: ss) = lastEnds (t :: ss) := by rw [lastEnds]; exact fun h => nomatch h
      rw [h5] at ht ⊢
      rw [stmt_same s h2 hc.1 (hA.more h0) h _ (fun σ' => close key G ls bs (stmts I key D M.fails (t :: ss) σ')) (fun ρ' σ' e a =>
        stmts_same (t :: ss) h3 hc.2 hA (fun k hk => List.mem_append_left _ (h0 hk)) a G hG ht (hl' σ' e)) hs]
      generalize stmt I key D M.fails s σ = y
      cases y <;> rfl
end
end
end Same
