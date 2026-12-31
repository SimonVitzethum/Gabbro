import SameFunction
import Defines
/-! # The Lean definitions compute what the program computes -/
open Spec Prog Source Means Runs

namespace Same
section
variable {K V : Type} [DecidableEq K] (I : Sem K V) (key : Int → K) (D : desk.Desk)

section
variable (c : K × K → List V → V × List V) (here : (K × K) ⊕ K → List V → V × List V)

mutual
theorem mean_calls (ρ : Means.Store (Key K) V) : ∀ t : Tree, mean { I with call := c } key here ρ t = mean I key here ρ t
  | .node r v ks => by unfold mean; rw [means_calls ρ ks]; rfl
theorem means_calls (ρ : Means.Store (Key K) V) : ∀ ts : List Tree, means { I with call := c } key here ρ ts = means I key here ρ ts
  | [] => by unfold means; rfl
  | t :: ts => by unfold means; rw [mean_calls ρ t, means_calls ρ ts]
end
theorem val_calls : val { I with call := c } key here = val I key here := by
  funext ρ t; unfold val; rw [mean_calls]; rfl
theorem results_calls : results { I with call := c } key here = results I key here := by
  funext ρ t; obtain ⟨r, v, ks⟩ := t
  show applied _ here (means { I with call := c } key here ρ ks) = applied _ here (means I key here ρ ks)
  rw [means_calls]; rfl
theorem rowAct_calls (r : Int) (ks : List Tree) (as : List (Act K V)) :
    rowAct { I with call := c } key here r ks as = rowAct I key here r ks as := by
  unfold rowAct; rw [val_calls, results_calls]
mutual
theorem act_calls : ∀ t : Tree, act { I with call := c } key here t = act I key here t
  | .node r _ ks => by rw [act, act, acts_calls ks, rowAct_calls]
theorem acts_calls : ∀ ts : List Tree, acts { I with call := c } key here ts = acts I key here ts
  | [] => by rw [acts, acts]
  | t :: ts => by rw [acts, acts, act_calls t, acts_calls ts]
end
/-- The text says by itself which functions it calls. -/
theorem body_calls (xs : List K) (t : Tree) (vs : List V) : bodyOf { I with call := c } key here xs t vs = bodyOf I key here xs t vs := by
  unfold bodyOf; rw [act_calls]
end

theorem declared_path (f : Item) : pathOf key (Lower.global D f pattern.DECLARED) = full key D f := rfl
theorem params_names (ps : List Param) : paramsOf key (.node pattern.SPACED 0 (Lower.parameters D ps)) = ps.map fun p => key p.name := by
  unfold paramsOf Lower.parameters kids; rw [List.map_map]; rfl
theorem names_names (ps : List Param) : paramsOf key (.node pattern.SPACED 0 (Lower.names ps)) = ps.map fun p => key p.name := by
  unfold paramsOf Lower.names kids; rw [List.map_map]; rfl

variable {I key D}

/-- A function that does not call itself. -/
theorem defined_same (hk : Texts D key) (f : Function) (hf : FitsF key f) (hc : CheckedB key f.body) (hd : Defines I key (Lower.function D f))
    (vs : List V) {r : V × List V} (h : Runs.function I key D f vs = some r) : I.call (full key D f.item) vs = r := by
  have h1 := hd vs
  have h2 := function_same (I := I) (here := outer I) hk f false (fun g => by
    have : Lower.isMember D (Lower.self f false) g = false := decide_eq_false fun h => nomatch h.1
    unfold called; rw [this]; rfl) hf hc vs h
  rw [← h2]
  exact h1.trans (by rw [show child 1 (Lower.function D f) = .node pattern.SPACED 0 (Lower.parameters D f.params) from rfl, params_names]; rfl)

/-- The measure of a function that calls itself. -/
def measureOf (I : Sem K V) (key : Int → K) (D : desk.Desk) (f : Function) (vs : List V) : Nat :=
  (I.toInt ((f.measure.map (expr I key D (Means.Store.sets I.unit (fun _ => I.unit) (f.params.map fun p => key p.name) vs))).getD I.unit)).toNat

/-- The calls in a run of `f` inside its group `fs` have a smaller measure and are not lost: other values elsewhere change
nothing. This is what `decreases` says, and the checker proves it. -/
def Falls (I : Sem K V) (key : Int → K) (D : desk.Desk) (fs : List Function) (f : Function) (vs : List V) : Prop :=
  ∀ c : K × K → List V → V × List V,
    (∀ g ∈ fs, ∀ ws, measureOf I key D g ws < measureOf I key D f vs → Runs.function I key D g ws ≠ none → c (full key D g.item) ws = I.call (full key D g.item) ws) →
    (∀ p, (∀ g ∈ fs, full key D g.item ≠ p) → c p = I.call p) →
    Runs.function { I with call := c } key D f vs = Runs.function I key D f vs

theorem zip_lookup {F : Type} : ∀ (names : List K) (fs : List F) (n : Nat) (k : K) (f : F), names.Nodup → names[n]? = some k → fs[n]? = some f →
    (names.zip fs).lookup k = some f
  | [], _, n, _, _, _, h, _ => by rw [List.getElem?_nil] at h; exact nomatch h
  | _ :: _, [], n, _, _, _, _, h => by rw [List.getElem?_nil] at h; exact nomatch h
  | a :: as, b :: bs, 0, k, f, _, h, g => by
    obtain rfl := Option.some.inj h; obtain rfl := Option.some.inj g
    rw [List.zip_cons_cons, List.lookup_cons_self]
  | a :: as, b :: bs, n + 1, k, f, hd, h, g => by
    rw [List.nodup_cons] at hd
    have h1 : as[n]? = some k := h
    rw [List.zip_cons_cons, List.lookup_cons]
    have : (k == a) = false := beq_eq_false_iff_ne.mpr fun e => hd.1 (e ▸ List.mem_of_getElem? h1)
    rw [this]; exact zip_lookup as bs n k f hd.2 h1 g

theorem eachTied_mem (first : Item) : ∀ (fs : List Function) (m n : Nat) (f : Function), fs[n]? = some f →
    ∃ l, Lower.tied D first (m + n) l f ∈ Lower.eachTied D first m fs
  | [], _, n, _, h => by rw [List.getElem?_nil] at h; exact nomatch h
  | f :: fs, m, 0, g, h => by
    obtain rfl := Option.some.inj h; unfold Lower.eachTied; exact ⟨_, List.mem_cons_self⟩
  | f :: fs, m, n + 1, g, h => by
    obtain ⟨l, h1⟩ := eachTied_mem first fs (m + 1) n g h
    unfold Lower.eachTied
    exact ⟨l, List.mem_cons_of_mem _ (by rw [show m + (n + 1) = m + 1 + n by omega]; exact h1)⟩

theorem position_at (n : Nat) (l : Bool) :
    position (.node pattern.PLACE 0 (List.replicate n (leaf pattern.SECOND 0) ++ if l then [] else [leaf pattern.FIRST 0])) = n := by
  unfold position kids
  rw [List.countP_append, List.countP_replicate, ite_eq_left (by decide)]
  cases l <;> rfl

/-- Functions that call each other. -/
theorem group_same (hk : Texts D key) (first : Item) (fs : List Function) (hf : ∀ f ∈ fs, FitsF key f) (hc : ∀ f ∈ fs, CheckedB key f.body)
    (hm : ∀ f ∈ fs, f.measure.isSome = true)
    (hn : (fs.map fun f => key D.t.item[f.item]!).Nodup)
    (hg : ∀ f ∈ fs, ∀ g, Lower.isMember D (Lower.self f true) g = true ↔ ∃ f' ∈ fs, full key D f'.item = full key D g)
    (hd : DefinesGroup I key (Lower.tie D first fs :: Lower.eachTied D first 0 fs))
    (hw : ∀ f ∈ fs, ∀ vs, Runs.function I key D f vs ≠ none → Falls I key D fs f vs) :
    ∀ f ∈ fs, ∀ vs r, Runs.function I key D f vs = some r → I.call (full key D f.item) vs = r := by
  classical
  obtain ⟨T, ⟨h0, hT⟩, ht⟩ := hd
  have hT : ∀ n, T (n + 1) = fs.map fun f => bodyOf I key (inner I (fs.map fun f => key D.t.item[f.item]!) (T n)) (f.params.map fun p => key p.name)
      (Lower.body D f true) := by
    intro n
    rw [hT n]
    show (fs.map _).map _ = _
    rw [List.map_map]
    refine List.map_congr_left fun f _ => ?_
    show bodyOf I key (inner I (paramsOf key (.node pattern.TUPLE 0 (fs.map fun f => leaf pattern.MEMBER D.t.item[f.item]!))) (T n))
      (paramsOf key (.node pattern.SPACED 0 (Lower.names f.params))) (Lower.body D f true) = _
    rw [names_names]; unfold paramsOf kids; rw [List.map_map]; rfl
  have hlen : ∀ n, (T n).length = fs.length := by
    intro n
    cases n with
    | zero => rw [h0]; show (fs.map _).length = _; rw [List.length_map]
    | succ n => rw [hT n, List.length_map]
  -- what each of them takes out of `tie'`
  have hI : ∀ (n : Nat) (f : Function), fs[n]? = some f → ∀ vs, I.call (full key D f.item) vs = ((T (measureOf I key D f vs + 1))[n]?.getD fun _ => (I.unit, [])) vs := by
    intro n f hf' vs
    obtain ⟨l, h1⟩ := eachTied_mem (D := D) first fs 0 n f hf'
    rw [Nat.zero_add] at h1
    have h2 := ht _ h1 vs
    obtain ⟨m, hm'⟩ := Option.isSome_iff_exists.mp (hm f (List.mem_of_getElem? hf'))
    have h3 : (I.toInt (val I key (outer I) (Means.Store.sets I.unit (fun _ => I.unit) ((paramsOf key (child 1 (Lower.tied D first n l f))).map .named) vs)
        (child 5 (Lower.tied D first n l f)))).toNat = measureOf I key D f vs := by
      rw [show child 1 (Lower.tied D first n l f) = .node pattern.SPACED 0 (Lower.parameters D f.params) from rfl, params_names]
      rw [show child 5 (Lower.tied D first n l f) = (f.measure.map (Lower.plain D (Lower.self f false))).getD (leaf 0 0) from rfl]
      unfold measureOf; rw [hm']
      exact congrArg (fun v => (I.toInt v).toNat) (plain_same (M := Lower.self f false) (sets_named I.unit _ vs fun _ => rfl) (fun g => by
        have : Lower.isMember D (Lower.self f false) g = false := decide_eq_false fun h => nomatch h.1
        unfold called; rw [this]; rfl) m).val
    rw [h3] at h2
    rw [show child 6 (Lower.tied D first n l f) = .node pattern.PLACE 0 (List.replicate n (leaf pattern.SECOND 0) ++ if l then [] else [leaf pattern.FIRST 0]) from rfl,
      position_at] at h2
    exact h2
  have main : ∀ (n i : Nat) (f : Function), fs[i]? = some f → ∀ vs r, measureOf I key D f vs < n → Runs.function I key D f vs = some r →
      ((T n)[i]?.getD fun _ => (I.unit, [])) vs = r := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro i f hi vs r hlt hr
      cases n with
      | zero => omega
      | succ n =>
        have hmem := List.mem_of_getElem? hi
        rw [hT n, List.getElem?_map, hi]
        show bodyOf I key _ _ _ vs = r
        let c : K × K → List V → V × List V := fun p => if ∃ g ∈ fs, full key D g.item = p then
          ((fs.map fun f => key D.t.item[f.item]!).zip (T n)).lookup p.2 |>.getD fun _ => (I.unit, []) else I.call p
        have h1 : Runs.function { I with call := c } key D f vs = some r := by
          rw [hw f hmem vs (by rw [hr]; exact fun e => nomatch e) c ?_ ?_, hr]
          · intro g hg' ws hl hne
            obtain ⟨j, hj⟩ := List.getElem?_of_mem hg'
            obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hne
            have hc1 : c (full key D g.item) = ((T n)[j]?.getD fun _ => (I.unit, [])) := by
              show (if _ then _ else _) = _
              rw [ite_eq_left ⟨g, hg', rfl⟩]
              cases hx : (T n)[j]? with
              | some x => rw [zip_lookup _ _ j (full key D g.item).2 x hn (by rw [List.getElem?_map, hj]; rfl) hx]
              | none =>
                have h4 := List.getElem?_eq_none_iff.mp hx
                have h5 := (List.getElem?_eq_some_iff.mp hj).1
                rw [hlen n] at h4; omega
            rw [hc1, ih n (by omega) j g hj ws q (by omega) hq, hI j g hj ws]
            exact (ih _ (by omega) j g hj ws q (by omega) hq).symm
          · intro p hp
            show (if _ then _ else _) = _
            rw [ite_eq_right fun ⟨g, h1, h2⟩ => hp g h1 h2]
        have h2 := function_same (I := { I with call := c }) (here := inner I (fs.map fun f => key D.t.item[f.item]!) (T n)) hk f true (fun g => by
          show _ = (if _ then _ else _)
          unfold called
          by_cases hb : Lower.isMember D (Lower.self f true) g = true
          · rw [ite_eq_left hb, ite_eq_left ((hg f hmem g).mp hb)]; rfl
          · rw [ite_eq_right hb, ite_eq_right fun h => hb ((hg f hmem g).mpr h)]; rfl) (hf f hmem) (hc f hmem) vs h1
        rw [body_calls] at h2; exact h2
  intro f hf' vs r hr
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hf'
  rw [hI i f hi vs]
  exact main _ i f hi vs r (Nat.lt_succ_self _) hr
end
end Same
