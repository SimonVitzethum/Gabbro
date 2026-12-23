module

public import Core.Lang.M0a.Proofs.Flow.Sets
public import Core.Lang.M0a.Proofs.Decls.Program

/-
  The instructions of a tree that is `Fed` write every register before they read it, on every way through its text.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {ρ : Nat → Reg} {t : Reg} {S : Nat → List Cell}

/-- The table of a block with a branch and a jump before it, and a jump after it. -/
theorem block_flows {r : Nat} {x : KCode} {a q w : Nat} {L : List Cell} {l : List (Instr × Option Nat)}
    (h0 : S a = L.map (cell ρ)) (h1 : S (a + 1) = L.map (cell ρ)) (hr : (false, r) ∈ L)
    (hx : Tabled ρ t S x (a + 2) (L.map (cell ρ)))
    (he : S (a + 2 + x.size) = L.map (cell ρ)) (hn : S (a + x.size + 3) ⊆ L.map (cell ρ))
    (hq : S q ⊆ L.map (cell ρ)) (hw : S w ⊆ L.map (cell ρ))
    (hl : l.length = x.size) (hb : AllAt (Flows S) (a + 2) l) :
    AllAt (Flows S) a ((.branch (ρ r) (a + 2), none) :: (.jump q, none) :: l ++ [(.jump w, none)]) := by
  rw [AllAt.append, List.length_cons, List.length_cons, hl]
  refine ⟨⟨flows_branch ?_ ?_ ?_, flows_jump ?_ ?_, hb⟩, flows_jump ?_ ?_, trivial⟩
  · rw [h0]
    exact List.mem_map.mpr ⟨_, hr, rfl⟩
  · rw [h0]
    exact hx.start
  · rw [h0, h1]
  · rw [h1]
    exact hq
  · rw [h1]
    exact hx.start
  · rw [show a + (x.size + 1 + 1) = a + 2 + x.size by omega, he]
    exact hw
  · rw [show a + (x.size + 1 + 1) = a + 2 + x.size by omega, he,
      show a + 2 + x.size + 1 = a + x.size + 3 by omega]
    exact hn

theorem code_flows (k : KCode) : ∀ {j a L}, Tabled ρ t S k a (L.map (cell ρ)) → k.Fed L →
    AllAt (Flows S) a (k.instrs ρ t j a) := by
  induction k with
  | done => exact fun _ _ => trivial
  | set r e k ih =>
    intro j a L h hf
    have he := e.size_pos
    have hk : Tabled ρ t S k (a + e.size) (((false, r) :: L).map (cell ρ)) := by
      refine ⟨fun b hb hc => ?_, ?_⟩
      · rw [h.here b (by omega) (by rw [KCode.size]; omega), KCode.sets, if_neg (by omega)]
        rfl
      · have := h.after
        rw [KCode.size, ← Nat.add_assoc] at this
        exact List.subset_cons_of_subset _ this
    rw [KCode.instrs, AllAt.append, List.length_map, length_instrs]
    refine ⟨expr_flows e (fun b hb hc => ?_) hk.start fun r hr => List.mem_map.mpr ⟨_, hf.1 r hr, rfl⟩, ih hk hf.2⟩
    rw [h.here b hb (by rw [KCode.size]; omega), KCode.sets, if_pos hc]
  | atom s k ih =>
    intro j a L h hf
    have ha : S a = L.map (cell ρ) := by
      rw [h.here a (Nat.le_refl a) (by rw [KCode.size]; omega), KCode.sets_start]
    have hk : Tabled ρ t S k (a + 1) ((s.puts ++ L).map (cell ρ)) := by
      refine ⟨fun b hb hc => ?_, ?_⟩
      · rw [h.here b (by omega) (by rw [KCode.size]; omega), KCode.sets, if_neg (by omega), List.map_append]
      · have := h.after
        rw [KCode.size, Nat.add_comm k.size, ← Nat.add_assoc] at this
        rw [List.map_append]
        exact fun _ hx => List.mem_append_right _ (this hx)
    refine ⟨flows_next (atom_succs ρ s a) ?_ ?_, ih hk hf.2⟩
    · rw [atom_gets, ha]
      exact List.map_subset _ hf.1
    · have := hk.start
      rwa [List.map_append, ← atom_puts, ← ha] at this
  | cond r x k ihx ihk | loop r x k ihx ihk =>
    intro j a L h hf
    have hs := h.here
    rw [KCode.size] at hs
    have h0 : S a = L.map (cell ρ) := by rw [hs a (Nat.le_refl a) (by omega), KCode.sets_start]
    have h1 : S (a + 1) = L.map (cell ρ) := by
      rw [hs _ (by omega) (by omega), KCode.sets, if_pos (by omega)]
    have h2 : S (a + 2 + x.size) = L.map (cell ρ) := by
      rw [hs _ (by omega) (by omega), KCode.sets, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have hx : Tabled ρ t S x (a + 2) (L.map (cell ρ)) := by
      refine ⟨fun b hb hc => ?_, by rw [h2]⟩
      rw [hs b (by omega) (by omega), KCode.sets, if_neg (by omega), if_pos hc]
    have hk : Tabled ρ t S k (a + x.size + 3) (L.map (cell ρ)) := by
      refine ⟨fun b hb hc => ?_, ?_⟩
      · rw [hs b (by omega) (by omega), KCode.sets, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      · have := h.after
        rwa [KCode.size, show a + (x.size + k.size + 3) = a + x.size + 3 + k.size by omega] at this
    rw [KCode.instrs, List.append_cons, AllAt.append]
    refine ⟨block_flows h0 h1 hf.1 hx h2 hk.start hk.start ?_ (length_instrs_code ..) (ihx hx hf.2.1), ?_⟩
    · first | exact hk.start | rw [h0]
    · rw [List.length_append, List.length_cons, List.length_cons, length_instrs_code, List.length_singleton,
        show a + (x.size + 1 + 1 + 1) = a + x.size + 3 by omega]
      exact ihk hk hf.2.2
  | alt r x e k ihx ihe ihk =>
    intro j a L h hf
    have hs := h.here
    rw [KCode.size] at hs
    have h0 : S a = L.map (cell ρ) := by rw [hs a (Nat.le_refl a) (by omega), KCode.sets_start]
    have h1 : S (a + 1) = L.map (cell ρ) := by
      rw [hs _ (by omega) (by omega), KCode.sets, if_pos (by omega)]
    have h2 : S (a + 2 + x.size) = L.map (cell ρ) := by
      rw [hs _ (by omega) (by omega), KCode.sets, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have h3 : S (a + x.size + 3 + e.size) = L.map (cell ρ) := by
      rw [hs _ (by omega) (by omega), KCode.sets, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_pos (by omega)]
    have hx : Tabled ρ t S x (a + 2) (L.map (cell ρ)) := by
      refine ⟨fun b hb hc => ?_, by rw [h2]⟩
      rw [hs b (by omega) (by omega), KCode.sets, if_neg (by omega), if_pos hc]
    have he : Tabled ρ t S e (a + x.size + 3) (L.map (cell ρ)) := by
      refine ⟨fun b hb hc => ?_, by rw [h3]⟩
      rw [hs b (by omega) (by omega), KCode.sets, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hc]
    have hk : Tabled ρ t S k (a + x.size + e.size + 4) (L.map (cell ρ)) := by
      refine ⟨fun b hb hc => ?_, ?_⟩
      · rw [hs b (by omega) (by omega), KCode.sets, if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega)]
      · have := h.after
        rwa [KCode.size, show a + (x.size + e.size + k.size + 4) = a + x.size + e.size + 4 + k.size by omega] at this
    have hl : (KCode.alt r x e k).instrs ρ t j a = ((.branch (ρ r) (a + 2), none) :: (.jump (a + x.size + 3), none) ::
        x.instrs ρ t (j + 1) (a + 2) ++ [(.jump (a + x.size + e.size + 3), none)]) ++
        (e.instrs ρ t (j + x.len + 2) (a + x.size + 3) ++ (.jump (a + x.size + e.size + 4), none) ::
          k.instrs ρ t (j + x.len + e.len + 3) (a + x.size + e.size + 4)) := by
      simp only [KCode.instrs, List.append_assoc, List.cons_append, List.nil_append]
    rw [hl, AllAt.append]
    refine ⟨block_flows h0 h1 hf.1 hx h2 he.start he.start (by
      rw [show a + x.size + e.size + 3 = a + x.size + 3 + e.size by omega, h3]) (length_instrs_code ..) (ihx hx hf.2.1), ?_⟩
    rw [List.length_append, List.length_cons, List.length_cons, length_instrs_code, List.length_singleton,
        show a + (x.size + 1 + 1 + 1) = a + x.size + 3 by omega, AllAt.append, length_instrs_code]
    refine ⟨ihe he hf.2.2.1, flows_jump ?_ ?_, ?_⟩
    · rw [h3]
      exact hk.start
    · rw [h3, show a + x.size + 3 + e.size + 1 = a + x.size + e.size + 4 by omega]
      exact hk.start
    · rw [show a + x.size + 3 + e.size + 1 = a + x.size + e.size + 4 by omega]
      exact ihk hk hf.2.2.2

/-- The table of trees one after the other, each of which begins with nothing written. -/
def chainSets (ρ : Nat → Reg) (t : Reg) : List KCode → Nat → Nat → List Cell
  | [], _, _ => []
  | k :: ks, a, b => if b < a + k.size then k.sets ρ t a [] b else chainSets ρ t ks (a + k.size) b

theorem chainSets_start : ∀ (ks : List KCode) (a : Nat), chainSets ρ t ks a a = []
  | [], _ => rfl
  | k :: ks, a => by
    rw [chainSets]
    split
    · exact k.sets_start ρ t a []
    · rename_i h
      rw [show a + k.size = a by omega]
      exact chainSets_start ks a

theorem chainSets_at : ∀ (ks : List KCode) (i a : Nat), chainSets ρ t ks a (a + (chain (ks.take i)).size) = []
  | ks, 0, a => by
    rw [List.take_zero]
    exact chainSets_start ks a
  | [], _ + 1, _ => rfl
  | k :: ks, i + 1, a => by
    rw [List.take_succ_cons, show chain (k :: ks.take i) = k.app (chain (ks.take i)) from rfl, size_app, chainSets,
      if_neg (by omega), ← Nat.add_assoc]
    exact chainSets_at ks i _

theorem chain_flow : ∀ (ks : List KCode) {j a : Nat}, (∀ k ∈ ks, k.Fed []) → (∀ b, a ≤ b → S b = chainSets ρ t ks a b) →
    AllAt (Flows S) a ((chain ks).instrs ρ t j a)
  | [], _, _, _, _ => trivial
  | k :: ks, j, a, hf, hS => by
    rw [show chain (k :: ks) = k.app (chain ks) from rfl, instrs_app, AllAt.append, length_instrs_code]
    refine ⟨code_flows k (L := []) ⟨fun b hb hc => ?_, ?_⟩ (hf k List.mem_cons_self),
      chain_flow ks (fun k hk => hf k (List.mem_cons_of_mem _ hk)) fun b hb => ?_⟩
    · rw [hS b hb, chainSets, if_pos hc]
      rfl
    · rw [hS _ (Nat.le_add_right _ _), chainSets, if_neg (Nat.lt_irrefl _), chainSets_start]
      exact List.nil_subset _
    · rw [hS b (by omega), chainSets, if_neg (by omega)]

theorem KCode.Points.fed : ∀ {k : KCode} {L : List Cell}, k.Points → k.Fed L
  | .done, _, _ => trivial
  | .atom (.more x _) _, _, h => ⟨by cases x <;> first | exact List.nil_subset _ | exact h.1.elim, h.2.fed⟩

/-- The text of a program in order, the bodies of whose contexts are fed, writes every register before it reads it. -/
theorem Prog.Ok.writesFirst_of {p : Prog} (hf : ∀ c ∈ p.contexts, ((p.bodyOf c).low p.number [] 0).1.Fed []) :
    (elaborateText p.text).WritesFirst := by
  have hw : ∀ k ∈ p.code :: p.crew.map p.crewCode, k.Fed [] := by
    have h : ∀ c ∈ p.contexts, (p.codeOf c).Fed [] := fun c hc => by
      obtain ⟨a, ⟨ha, _⟩, he⟩ := p.codeOf_eq c
      rw [he]
      exact ha.fed.app ((hf c hc).app ⟨List.nil_subset _, trivial⟩)
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · rw [← p.codeOf_zero]
      exact h 0 (p.mem_contexts.mpr (.inl rfl))
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hk
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hb
      rw [← p.codeOf_started hi]
      exact h _ (p.mem_contexts.mpr (.inr ⟨i, b, hi, rfl⟩))
  let ρ := wordReg (coreText p.headLines p.whole)
  let t := tempBase (coreText p.headLines p.whole)
  let S : Nat → List Cell := chainSets ρ t (p.code :: p.crew.map p.crewCode) p.headLines.length
  refine Gabbro.Core.Lang.M0a.writesFirst_of S (fun c => ?_) fun pc i hi => ?_
  · by_cases hc : c = 0 ∨ c ∉ p.contexts
    · rw [p.entry_other hc]
      exact chainSets_start _ _
    · obtain ⟨h0, hc⟩ := not_or.mp hc
      obtain ⟨i, b, hb, rfl⟩ := (p.mem_contexts.mp (not_not.mp hc)).resolve_left h0
      rw [p.entry_crew hb, Prog.before, List.map_take]
      exact chainSets_at (p.code :: p.crew.map p.crewCode) (i + 1) _
  · rw [show p.text = coreText p.headLines p.whole from rfl, instr_core headLines_ne] at hi
    split at hi
    · cases hi
    · rename_i hl
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hi
      have := (chain_flow (S := S) (p.code :: p.crew.map p.crewCode) hw fun _ _ => rfl).get _ x hx
      rwa [Nat.add_sub_cancel' (Nat.not_lt.mp hl)] at this

end Gabbro.Core.Lang.M0a
