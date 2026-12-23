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

/-- Every context begins at the first instruction. -/
theorem Prog.Ok.entry {p : Prog} (hp : p.Ok) (c : Ctx) : (elaborateText p.text).entry c = p.headLines.length := by
  have hh : p.headLines ≠ [] := headerLines_ne
  have h : (((entriesOfText p.text).find? (fun e => e.1 == c)).map Prod.snd).getD (headerLen p.text) =
      p.headLines.length := by
    cases hf : (entriesOfText p.text).find? (fun e => e.1 == c) with
    | none => exact headerLen_core hh _
    | some e =>
      obtain ⟨d, hd, hc⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some hf)
      have hs := hp.headed d hd
      cases d with
      | entry c' l' =>
        cases hc
        exact hs.2
      | _ => cases hc
  exact (congrArg (addrOfText p.text) h).trans (addrOfText_core hh _)

/-- The text of a program in order whose lines are fed writes every register before it reads it. -/
theorem Prog.Ok.writesFirst_of {p : Prog} (hp : p.Ok) (hf : p.lowBody.1.Fed []) :
    (elaborateText p.text).WritesFirst := by
  have hh : p.headLines ≠ [] := headerLines_ne
  have hw : p.code.Fed [] := hf.app ⟨List.nil_subset _, trivial⟩
  let ρ := wordReg (coreText p.headLines p.code)
  let t := tempBase (coreText p.headLines p.code)
  let S : Nat → List Cell := fun b => if b < p.headLines.length + p.code.size then
    p.code.sets ρ t p.headLines.length [] b else []
  have hS : Tabled ρ t S p.code p.headLines.length ([].map (cell ρ)) :=
    ⟨fun b _ h => if_pos h, by rw [show S _ = [] from if_neg (Nat.lt_irrefl _)]; exact List.nil_subset _⟩
  refine Gabbro.Core.Lang.M0a.writesFirst_of S (fun c => ?_) fun pc i hi => ?_
  · rw [hp.entry c]
    exact List.subset_nil.mp hS.start
  · rw [show p.text = coreText p.headLines p.code from rfl, instr_core hh] at hi
    split at hi
    · cases hi
    · rename_i hl
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hi
      have := (code_flows p.code hS hw).get _ x hx
      rwa [Nat.add_sub_cancel' (Nat.not_lt.mp hl)] at this

end Gabbro.Core.Lang.M0a
