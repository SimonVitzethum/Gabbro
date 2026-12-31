import SameStatements
/-! # A block and its Lean text do the same -/
open Spec Prog Source Means Runs

namespace Same
section
variable {K V : Type} [DecidableEq K] {I : Sem K V} {key : Int → K} {here : (K × K) ⊕ K → List V → V × List V} {D : desk.Desk} {M : Lower.Me}

omit [DecidableEq K] in
theorem asks_onward {L : List K} (leaves : Bool) {xs : List Name} (h : ∀ x ∈ xs, key x ∈ L) :
    Asks L (onwardOf (V := V) (key := key) leaves xs) := by
  intro σ τ g
  have : valuesOf key xs σ = valuesOf key xs τ := values_eq fun x hx => g _ (h x hx)
  unfold onwardOf; rw [this]

/-- The call itself: afterwards all places have their values, and its own value has a name. -/
theorem call_same (hm : ∀ f, here (called key D M f) = I.call (full key D f)) {t : Target} {f : Item} {as : List Arg} (hl : Loose key t as)
    (rest : List Tree) {ρ : Means.Store (Key K) V} {σ : Means.Store K V} (h : Agree ρ σ) :
    ∃ ρ', run (acts I key here ((if as.any Arg.isLent then .node pattern.LET 0 [.node pattern.TUPLE 0 (Lower.result :: Lower.givenBack 0 as),
          Lower.called D M f as] :: Lower.putBack D M 0 as else []) ++ rest)) ρ = run (acts I key here rest) ρ' ∧
      Agree ρ' (writeAll I ((lentOf as).map (spot I key D σ)) (I.call (full key D f) (as.map (arg I key D σ))).2 σ) ∧
      val I key here ρ' (if as.any Arg.isLent then Lower.result else Lower.called D M f as) = (I.call (full key D f) (as.map (arg I key D σ))).1 := by
  cases hb : as.any Arg.isLent with
  | true =>
    obtain ⟨ρ', a, b, c⟩ := lend_same (I := I) hm (f := f) hl rest h
    refine ⟨ρ', a, b, ?_⟩
    rw [ite_eq_left rfl, ← c]
    unfold Lower.result leaf val; rw [mean_node ρ' _ _ (by decide)]; rfl
  | false => exact ⟨ρ, rfl, by rw [not_lent hb]; exact h, called_val h hm f as⟩

theorem writeAll_lent (f : List V) (as : List Arg) (σ : Means.Store K V) :
    Keeps (fun k => ∃ p ∈ lentOf as, key p.name = k) σ (writeAll I ((lentOf as).map (spot I key D σ)) f σ) :=
  writeAll_keeps I _ f σ fun w hw => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw; exact ⟨p, hp, rfl⟩

theorem value_val (ρ : Means.Store (Key K) V) : val I key here ρ (leaf pattern.VALUE 0) = ρ .value := by
  unfold leaf val; rw [mean_node ρ _ _ (by decide)]; rfl
theorem result_val (ρ : Means.Store (Key K) V) : val I key here ρ (leaf pattern.RESULT 0) = ρ .result := by
  unfold leaf val; rw [mean_node ρ _ _ (by decide)]; rfl
theorem failure_val (ρ : Means.Store (Key K) V) : val I key here ρ (leaf pattern.FAILURE 0) = ρ .failure := by
  unfold leaf val; rw [mean_node ρ _ _ (by decide)]; rfl
theorem set_same {N : Type} [DecidableEq N] (ρ : Means.Store N V) (x : N) (v : V) : ρ.set x v x = v := by
  unfold Means.Store.set; rw [ite_eq_left rfl]

section
variable (hk : Texts D key) (hm : ∀ f, here (called key D M f) = I.call (full key D f))

/-- What a statement owes. -/
def StmtOwes (I : Sem K V) (key : Int → K) (here : (K × K) ⊕ K → List V → V × List V) (D : desk.Desk) (M : Lower.Me) (s : Stmt) : Prop :=
  ∀ ⦃A : Lower.Around⦄ ⦃L : List K⦄ ⦃ls bs : List Name⦄, FitsS key L s → CheckedS key s → Stands key A L ls bs →
    ∀ ⦃ρ : Means.Store (Key K) V⦄ ⦃σ : Means.Store K V⦄, Agree ρ σ → ∀ (rest : List Tree) (G : Means.Store K V → Out V),
      (∀ ρ' σ', stmt I key D M.fails s σ = .go σ' → Agree ρ' σ' → run (acts I key here rest) ρ' = G σ') → stmt I key D M.fails s σ ≠ .lost →
      run (acts I key here (Lower.stmt D M A s ++ rest)) ρ = close key G ls bs (stmt I key D M.fails s σ)
def BlockOwes_ (I : Sem K V) (key : Int → K) (here : (K × K) ⊕ K → List V → V × List V) (D : desk.Desk) (M : Lower.Me) (b : Block) : Prop :=
  ∀ ⦃A : Lower.Around⦄ ⦃L : List K⦄ ⦃ls bs : List Name⦄, FitsB key L b → CheckedB key b → Stands key A L ls bs →
    ∀ ⦃ρ : Means.Store (Key K) V⦄ ⦃σ : Means.Store K V⦄, Agree ρ σ → ∀ (G : Means.Store K V → Out V), Asks L G →
      (b.ends = false → ∀ ρ' σ', Agree ρ' σ' → run (acts I key here [A.tail]) ρ' = G σ') → block I key D M.fails b σ ≠ .lost →
      ∀ k, act I key here (Lower.block D M A b) ρ k = close key G ls bs (block I key D M.fails b σ)

variable {L : List K} {ls bs : List Name} {A : Lower.Around} (hA : Stands key A L ls bs)

/-- What a block changes goes through it. -/
theorem keeps_through {w m : List Name} (h : Named_ key L w m) {σ : Means.Store K V} {y : Done K V} (g : Every (Keeps (Changed key L w) σ) y)
    (hk : Texts D key) : Every (Keeps (· ∈ (through_ D w m).map key) σ) y :=
  g.mono fun _ h' => h'.mono fun _ => changed_through hk h

include hk hA in
/-- What stands around the block of a loop. -/
theorem stands_loop {b : Block} {x : Option Name} (hb : FitsB key (L ++ added key x) b) :
    Stands key (Lower.inLoop D A b) (L ++ added key x) (through_ D b.writes b.makes) bs :=
  ⟨rfl, hA.backs, fun x hx => through_known hk (block_names b hb) (block_known b hb) (List.mem_map_of_mem hx),
    fun x hx => List.mem_append_left _ (hA.backs_in x hx)⟩

include hk hA in
/-- One pass of a loop over the variables that go through it; `x` is new in each. -/
theorem pass_same {b : Block} (ih : BlockOwes_ I key here D M b) {x : Option Name} (hx : New key L x) (hb : FitsB key (L ++ added key x) b)
    (hc : CheckedB key b) (hw : ∀ y, x = some y → key y ∉ b.writes.map key) {ρ : Means.Store (Key K) V} {σ0 : Means.Store K V} (h : Agree ρ σ0)
    (v : V) (σ : Means.Store K V) (hs : Keeps (· ∈ (through_ D b.writes b.makes).map key) σ0 σ)
    (hl : Done.end key (block I key D M.fails b (Store.bind key σ x v)) x σ ≠ .lost) :
    act I key here (Lower.block D M (Lower.inLoop D A b) b)
        ((ρ.set (binds key (Lower.binder x)) v).sets I.unit (tuple key (Lower.state D b.writes b.makes)) (valuesOf key (through_ D b.writes b.makes) σ))
        (fun _ => .wrong) =
      close key (onwardOf (key := key) b.leaves (through_ D b.writes b.makes)) (through_ D b.writes b.makes) bs
        (Done.end key (block I key D M.fails b (Store.bind key σ x v)) x σ) := by
  have hn := block_names b hb
  have hS := stands_loop hk hA hb
  have hxs : ∀ y ∈ through_ D b.writes b.makes, ∀ z, x = some z → key y ≠ key z := fun y hy z hz e => by
    have h1 := (before_mem hk (fun x hx => (hn.2 x hx).1) b.writes [] hn.1 (fun _ h => nomatch h) (key y)).mp (List.mem_map_of_mem hy)
    exact hw z hz (e ▸ h1.1)
  have hv : valuesOf key (through_ D b.writes b.makes) σ = (through_ D b.writes b.makes).map fun y => Store.bind key σ x v (key y) := by
    refine List.map_congr_left fun y hy => ?_
    cases x with
    | none => rfl
    | some z => unfold Store.bind Means.Store.set; dsimp only; rw [ite_eq_right (hxs y hy z rfl)]
  have ha : Agree ((ρ.set (binds key (Lower.binder x)) v).sets I.unit (tuple key (Lower.state D b.writes b.makes))
      (valuesOf key (through_ D b.writes b.makes) σ)) (Store.bind key σ x v) := by
    rw [hv, state_tuple]
    refine sets_agree I.unit _ (binder_agree h x v) fun k hk' => ?_
    cases x with
    | none => exact hs k hk'
    | some z => unfold Store.bind Means.Store.set; dsimp only; split <;> first | rfl | exact hs k hk'
  have hl' : block I key D M.fails b (Store.bind key σ x v) ≠ .lost := by
    intro e; rw [e] at hl; cases x <;> exact hl rfl
  have h1 := ih hb hc hS ha (onwardOf (key := key) b.leaves (through_ D b.writes b.makes)) (asks_onward _ hS.loop_in)
    (fun _ ρ' σ' h' => onward_same _ _ _ h') hl' fun _ => .wrong
  rw [h1]
  -- what `x` was before counts again; nobody asks
  generalize block I key D M.fails b (Store.bind key σ x v) = y
  cases x with
  | none => rfl
  | some z =>
    have h2 : ∀ (τ : Means.Store K V) (u : V), valuesOf key (through_ D b.writes b.makes) (τ.set (key z) u) = valuesOf key (through_ D b.writes b.makes) τ :=
      fun τ u => values_eq fun y hy => by unfold Means.Store.set; rw [ite_eq_right (hxs y hy z rfl)]
    have h3 : ∀ (τ : Means.Store K V) (u : V), valuesOf key bs (τ.set (key z) u) = valuesOf key bs τ :=
      fun τ u => values_eq fun y hy => by
        unfold Means.Store.set; rw [ite_eq_right fun e : key y = key z => (hx z rfl).2 (e ▸ hA.backs_in y hy)]
    cases y with
    | go τ => show onwardOf _ _ _ = onwardOf _ _ _; unfold onwardOf; rw [h2]
    | stop τ => show Out.flow (.stop _) = Out.flow (.stop _); rw [h2]
    | again τ => show Out.flow (.again _) = Out.flow (.again _); rw [h2]
    | ret u τ => show Out.flow (.ret (u :: _)) = Out.flow (.ret (u :: _)); rw [h3]
    | lost => rfl

include hk hA in
/-- The same for a loop without a variable of its own. -/
theorem turn_same {b : Block} (ih : BlockOwes_ I key here D M b) (hb : FitsB key L b) (hc : CheckedB key b)
    {ρ : Means.Store (Key K) V} {σ0 : Means.Store K V} (h : Agree ρ σ0)
    (σ : Means.Store K V) (hs : Keeps (· ∈ (through_ D b.writes b.makes).map key) σ0 σ) (hl : block I key D M.fails b σ ≠ .lost) :
    act I key here (Lower.block D M (Lower.inLoop D A b) b)
        (ρ.sets I.unit (tuple key (Lower.state D b.writes b.makes)) (valuesOf key (through_ D b.writes b.makes) σ)) (fun _ => .wrong) =
      close key (onwardOf (key := key) b.leaves (through_ D b.writes b.makes)) (through_ D b.writes b.makes) bs (block I key D M.fails b σ) := by
  have hS : Stands key (Lower.inLoop D A b) L (through_ D b.writes b.makes) bs :=
    ⟨rfl, hA.backs, fun x hx => through_known hk (block_names b hb) (block_known b hb) (List.mem_map_of_mem hx), hA.backs_in⟩
  exact ih hb hc hS (by rw [state_tuple]; exact sets_agree I.unit _ h hs) (onwardOf (key := key) b.leaves (through_ D b.writes b.makes))
    (asks_onward _ hS.loop_in) (fun _ ρ' σ' h' => onward_same _ _ _ h') hl fun _ => .wrong
end
end
end Same
