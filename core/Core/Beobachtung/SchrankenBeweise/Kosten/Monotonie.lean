module

public import Core.Beobachtung.SchrankenBeweise.Kosten.AufrufEbenen

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

private def deckt (small large : Option Nat) : Prop :=
  ∀ {a}, small = some a → ∃ b, large = some b ∧ a ≤ b

private theorem deckt_refl (cost : Option Nat) : deckt cost cost :=
  fun same => ⟨_, same, le_rfl⟩

private theorem deckt_some (larger : a ≤ b) : deckt (some a) (some b) := by
  intro n found
  cases found
  exact ⟨b, rfl, larger⟩

private theorem deckt_bind {small large : Option Nat} {f g : Nat → Option Nat}
    (first : deckt small large) (rest : ∀ a b, a ≤ b → deckt (f a) (g b)) :
    deckt (small.bind f) (large.bind g) := by
  intro n cost
  cases lower : small with
  | none => rw [lower, Option.bind_none] at cost; cases cost
  | some a =>
    obtain ⟨b, upper, le⟩ := first lower
    rw [lower, Option.bind_some] at cost
    rw [upper, Option.bind_some]
    exact rest a b le cost

variable {klein gross : Identifier → Nat → Option Nat}

private theorem braced_deckt (oracle : ∀ name site, deckt (klein name site) (gross name site))
    (tree : BracedBlock result before) :
    deckt (schaetzeBracedBlock klein tree) (schaetzeBracedBlock gross tree) := by
  refine @BracedBlock.rec result
    (fun _ _ t => deckt (schaetzeStmt klein t) (schaetzeStmt gross t))
    (fun _ _ t => deckt (schaetzeBlock klein t) (schaetzeBlock gross t))
    (fun _ t => deckt (schaetzeBracedBlock klein t) (schaetzeBracedBlock gross t))
    (fun _ _ _ _ t => deckt (schaetzeArme klein t) (schaetzeArme gross t))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ before tree
  all_goals
    intros
    simp only [schaetzeStmt, schaetzeBlock, schaetzeBracedBlock, schaetzeArme,
      Option.bind_eq_bind, Option.pure_def]
  all_goals first | exact deckt_refl _ | apply oracle | assumption | skip
  · rename_i yesBudget noBudget
    apply deckt_bind yesBudget
    intro y y' hy
    apply deckt_bind noBudget
    intro n n' hn
    refine deckt_some ?_
    omega
  · rename_i bound _ _ _ _ bodyBudget
    apply deckt_bind bodyBudget
    intro n n' le
    have lower := Nat.mul_le_mul_left (boundSchranke bound)
      (Nat.add_le_add_right le Wirkungsklasse.lokal.kostenZeile.kosten)
    intro ticks found
    cases found
    refine ⟨_, rfl, ?_⟩
    omega
  · rename_i lo hi _ _ _ bodyBudget
    apply deckt_bind bodyBudget
    intro n n' le
    have lower := Nat.mul_le_mul_left (forSchranke lo hi)
      (Nat.add_le_add_right le Wirkungsklasse.lokal.kostenZeile.kosten)
    intro ticks found
    cases found
    refine ⟨_, rfl, ?_⟩
    omega
  · rename_i armsBudget
    apply deckt_bind armsBudget
    intro _ _ le
    exact deckt_some (Nat.add_le_add_left le _)
  · rename_i firstBudget restBudget
    apply deckt_bind firstBudget
    intro a a' ha
    apply deckt_bind restBudget
    intro b b' hb
    exact deckt_some (Nat.add_le_add ha hb)
  · rename_i bodyBudget
    apply deckt_bind bodyBudget
    intro a b le
    exact deckt_some
      (Nat.add_le_add_right le Wirkungsklasse.lokal.kostenZeile.kosten)
  · rename_i bodyBudget restBudget
    apply deckt_bind bodyBudget
    intro a a' ha
    apply deckt_bind restBudget
    intro b b' hb
    refine deckt_some ?_
    omega
  · rename_i bodyBudget restBudget
    apply deckt_bind bodyBudget
    intro a a' ha
    apply deckt_bind restBudget
    intro b b' hb
    refine deckt_some ?_
    omega

/-- Enlarging the call oracle preserves defined body costs and only increases
    their numeric results, including costs under branches and loop multipliers. -/
theorem schaetzeBracedBlock_monoton
    (oracle : ∀ name site a, klein name site = some a →
      ∃ b, gross name site = some b ∧ a ≤ b)
    (tree : BracedBlock result before) (cost : schaetzeBracedBlock klein tree = some a) :
    ∃ b, schaetzeBracedBlock gross tree = some b ∧ a ≤ b :=
  braced_deckt (fun name site _ found => oracle name site _ found) tree cost


private theorem aufrufebene_deckt {u : Ast.Unit} {small large low high : KostenTabelle}
    (oracle : ∀ name, deckt (small.lookup name) (large.lookup name))
    (first : schaetzeAufrufebene (funktionsKerne u.2) small = some low)
    (second : schaetzeAufrufebene (funktionsKerne u.2) large = some high)
    (name : Identifier) : deckt (low.lookup name) (high.lookup name) := by
  rw [schaetzeAufrufebene_lookup first, schaetzeAufrufebene_lookup second]
  cases found : findeKern u.2 name with
  | none => exact deckt_refl _
  | some kern =>
    simp only [Option.bind_some]
    intro a cost
    cases body : schaetzeBracedBlock
        (fun callee site => (small.lookup callee).map (site + ·)) kern.koerper.2.2 with
    | none => simp only [body, Option.map_none, reduceCtorEq] at cost
    | some b =>
      simp only [body, Option.map_some, Option.some.injEq] at cost
      subst a
      have larger (callee : Identifier) (site x : Nat)
          (lookup : (small.lookup callee).map (site + ·) = some x) :
          ∃ y, (large.lookup callee).map (site + ·) = some y ∧ x ≤ y := by
        cases read : small.lookup callee with
        | none => simp only [read, Option.map_none, reduceCtorEq] at lookup
        | some y =>
          simp only [read, Option.map_some, Option.some.injEq] at lookup
          subst x
          obtain ⟨z, upper, le⟩ := oracle callee read
          exact ⟨site + z, by rw [upper]; rfl, Nat.add_le_add_left le _⟩
      obtain ⟨better, defined, upper⟩ := schaetzeBracedBlock_monoton larger kern.koerper.2.2 body
      rw [defined, Option.map_some]
      exact ⟨_, rfl, by omega⟩

private theorem lookup_definiert {left right : KostenTabelle} {name : Identifier}
    (names : left.map Prod.fst = right.map Prod.fst) (found : left.lookup name = some ticks) :
    ∃ budget, right.lookup name = some budget := by
  unfold KostenTabelle.lookup at found ⊢
  cases entry : left.find? (fun row => row.1.val == name.val) with
  | none => rw [entry] at found; cases found
  | some source =>
    have hit := beq_iff_eq.mp
      (List.find?_some (p := fun row : Identifier × Nat => row.1.val == name.val) entry)
    have mem : source.1 ∈ right.map Prod.fst :=
      names ▸ List.mem_map_of_mem (List.mem_of_find?_eq_some entry)
    obtain ⟨target, present, same⟩ := List.mem_map.mp mem
    cases next : right.find? (fun row => row.1.val == name.val) with
    | none =>
      have skipped := List.find?_eq_none.mp next target present
      rw [same, hit, beq_self_eq_true] at skipped
      exact False.elim (skipped rfl)
    | some row => exact ⟨row.2, rfl⟩

private theorem prolog_deckt {u : Ast.Unit} {next : KostenTabelle}
    (computed : schaetzeAufrufebene (funktionsKerne u.2)
      ((funktionsKerne u.2).map (fun (id, kern) => (id, kern.prologKosten))) = some next)
    (name : Identifier) :
    deckt (KostenTabelle.lookup ((funktionsKerne u.2).map (fun (id, kern) => (id, kern.prologKosten))) name)
      (next.lookup name) := by
  intro ticks cost
  have keys :
      ((funktionsKerne u.2).map (fun (id, kern) => (id, kern.prologKosten))).map Prod.fst =
        next.map Prod.fst := by
    rw [schaetzeAufrufebene_namen computed, List.map_map]
    rfl
  obtain ⟨budget, lookup⟩ := lookup_definiert keys cost
  rw [prologTabelle_lookup] at cost
  refine ⟨budget, lookup, ?_⟩
  rw [schaetzeAufrufebene_lookup computed] at lookup
  cases found : findeKern u.2 name with
  | none => simp only [found, Option.map_none, reduceCtorEq] at cost
  | some kern =>
    simp only [found, Option.map_some, Option.bind_some, Option.some.injEq] at cost lookup
    subst ticks
    let prolog : KostenTabelle := (funktionsKerne u.2).map (fun (id, kern) => (id, kern.prologKosten))
    change (schaetzeBracedBlock (fun callee site => (prolog.lookup callee).map (site + ·))
      kern.koerper.2.2).map (fun k => kern.prologKosten + k + befehlKosten .rueckVoid) =
        some budget at lookup
    cases evaluated : schaetzeBracedBlock (fun callee site => (prolog.lookup callee).map (site + ·))
      kern.koerper.2.2 with
    | none => simp only [evaluated, Option.map_none, reduceCtorEq] at lookup
    | some body =>
      simp only [evaluated, Option.map_some, Option.some.injEq] at lookup
      omega

private theorem folge_deckt_schritt {u : Ast.Unit} {basis first last : KostenTabelle}
    (initial : ∀ next, schaetzeAufrufebene (funktionsKerne u.2) basis = some next →
      ∀ name, deckt (basis.lookup name) (next.lookup name))
    (n : Nat) (low : volleAufrufEbenen (funktionsKerne u.2) n basis = some first)
    (high : volleAufrufEbenen (funktionsKerne u.2) (n + 1) basis = some last) :
    ∀ name, deckt (first.lookup name) (last.lookup name) := by
  induction n generalizing basis first last with
  | zero =>
    have same : basis = first := Option.some.inj low
    subst first
    intro name
    cases next : schaetzeAufrufebene (funktionsKerne u.2) basis with
    | none => simp only [volleAufrufEbenen, next, Option.bind_none, reduceCtorEq] at high
    | some table =>
      simp only [volleAufrufEbenen, next, Option.bind_some, Option.some.injEq] at high
      subst last
      exact initial table next name
  | succ n ih =>
    cases next : schaetzeAufrufebene (funktionsKerne u.2) basis with
    | none => simp only [volleAufrufEbenen, next, Option.bind_none, reduceCtorEq] at low
    | some table =>
      simp only [volleAufrufEbenen, next, Option.bind_some] at low
      have high' : volleAufrufEbenen (funktionsKerne u.2) (n + 1) table = some last := by
        simpa only [volleAufrufEbenen, next, Option.bind_some] using high
      exact ih (fun nextTable step => aufrufebene_deckt (initial table next) next step) low high'

private theorem folge_deckt {u : Ast.Unit} {basis first last : KostenTabelle}
    (initial : ∀ next, schaetzeAufrufebene (funktionsKerne u.2) basis = some next →
      ∀ name, deckt (basis.lookup name) (next.lookup name))
    (n k : Nat) (low : volleAufrufEbenen (funktionsKerne u.2) n basis = some first)
    (high : volleAufrufEbenen (funktionsKerne u.2) (n + k) basis = some last)
    (name : Identifier) : deckt (first.lookup name) (last.lookup name) := by
  induction k generalizing last with
  | zero =>
    rw [Nat.add_zero, low] at high
    cases high
    exact deckt_refl _
  | succ k ih =>
    cases before : volleAufrufEbenen (funktionsKerne u.2) (n + k) basis with
    | none =>
      rw [Nat.add_succ, Nat.succ_eq_add_one, volleAufrufEbenen_add _ (n + k) 1, before,
        Option.bind_none] at high
      cases high
    | some prior =>
      intro a read
      obtain ⟨mid, lookup, le⟩ := ih before read
      obtain ⟨b, done, ordered⟩ := folge_deckt_schritt initial (n + k) before high name lookup
      exact ⟨b, done, le.trans ordered⟩

/-- The derived table dominates the budget at any depth within the checked
    activation limit, including depth zero for a refused re-entry prologue. -/
theorem berechneKostenTabelle_frueheEbene_le {u : Ast.Unit} {table smaller : KostenTabelle}
    (computed : berechneKostenTabelle u = some table) (n : Nat)
    (within : n ≤ (funktionsKerne u.2).foldl (fun acc (_, kern) => acc + kern.aktivierungen) 0)
    (early : volleAufrufEbenen (funktionsKerne u.2) n
      ((funktionsKerne u.2).map (fun (name, kern) => (name, kern.prologKosten))) = some smaller)
    {name : Identifier} {a : Nat} (budget : smaller.lookup name = some a) :
    ∃ b, table.lookup name = some b ∧ a ≤ b := by
  obtain ⟨_, full⟩ := berechneKostenTabelle_eq_volleAufrufEbenen computed
  have depth := Nat.add_sub_of_le within
  exact folge_deckt (fun next found => prolog_deckt found) n (_ - n) early
    (depth.symm ▸ full) name budget

/-- A function budget computed at any permissible earlier depth fits the
    finite estimate of the unit. -/
theorem schaetzeEinheit_frueheEbene_le {u : Ast.Unit} {z : Wirkungsklasse → KlassenKostenzeile}
    {tab smaller : KostenTabelle} {E : Nat} (estimated : schaetzeEinheit z tab u = some E)
    (n : Nat) (within : n ≤ (funktionsKerne u.2).foldl (fun acc (_, kern) => acc + kern.aktivierungen) 0)
    (early : volleAufrufEbenen (funktionsKerne u.2) n
      ((funktionsKerne u.2).map (fun (name, kern) => (name, kern.prologKosten))) = some smaller)
    {name : Identifier} {a : Nat} (budget : smaller.lookup name = some a) : a ≤ E := by
  obtain ⟨_, _, computed, _, _, bounded⟩ := schaetzeEinheit_teilgrenzen estimated
  obtain ⟨_, lookup, le⟩ := berechneKostenTabelle_frueheEbene_le computed n within early budget
  exact le.trans (bounded name _ lookup)

end Gabbro.Core.Beobachtung
