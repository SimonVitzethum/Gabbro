module

public import Core.Lang.M0a.Proofs.Flow.Check
public import Core.Lang.M0a.Proofs.Decls.Contexts

/-
  The first lines of a context read only registers they wrote, and write the handle registers of its locks: so the whole
  text writes every register before it reads it.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {k : KCode} {n : Nat} {p : Prog}

/-- The handle registers of the locks are written. -/
def Named (ks : List Nat) (L : List Cell) : Prop := ∀ l ∈ ks, (true, l) ∈ L

theorem Named.mono {ks : List Nat} {L M : List Cell} (h : Named ks L) (hs : L ⊆ M) : Named ks M := fun l hl =>
    hs (h l hl)

theorem Named.more {ks : List Nat} {L : List Cell} {l : Nat} (h : Named ks L) (hl : (true, l) ∈ L) : Named (ks ++ [l])
    L :=
  fun i hi => (List.mem_append.mp hi).elim (h i) fun hi => List.mem_singleton.mp hi ▸ hl

theorem placeAll_fed : ∀ (ls : List (Nat × Nat)) (d : List Nat) {L : List Cell}, 0 ∉ ls.map Prod.fst → Named d L →
    (∀ L', Named (d ++ ls.map Prod.fst) L' → k.Fed L') → (placeAll n ls d k).Fed L
  | [], d, _, _, h, hk => hk _ (by rw [List.map_nil, List.append_nil]; exact h)
  | (l, v) :: ls, d, L, h0, h, hk => by
    rw [placeAll, lineOf, dif_pos (alloc_on fun h => h0 (h ▸ List.mem_cons_self))]
    -- the registers written after the allocation
    let M : List Cell := (false, n + 1) :: (true, l) :: (false, n) :: L
    have hM : L ⊆ M := fun x hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
    have hl : (true, l) ∈ M := List.mem_cons_of_mem _ List.mem_cons_self
    refine ⟨List.nil_subset _, KExpr.Fed.lit, one_sub List.mem_cons_self, KExpr.Fed.isZero (.reg List.mem_cons_self),
      List.mem_cons_self, ⟨List.nil_subset _, close_fed fun i hi => ?_⟩, KExpr.Fed.lit, KExpr.Fed.lit, ?_,
        List.nil_subset _,
      placeAll_fed ls (d ++ [l]) (fun h => h0 (List.mem_cons_of_mem _ h)) ?_ ?_⟩
    · rw [show (madeOf d).drops ++ (madeOf d).backs = d ++ [] from rfl, List.append_nil] at hi
      exact List.mem_cons_of_mem _ (hM (h i hi))
    · exact List.cons_subset.mpr ⟨List.mem_cons_of_mem _ List.mem_cons_self, two_sub List.mem_cons_self
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl)))⟩
    · exact ((h.mono hM).more hl).mono fun x hx =>
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
    · rw [List.append_assoc]
      exact hk

theorem pickAll_fed : ∀ (ls : List Nat) (i : Nat) (d : List Nat) {L : List Cell}, Named d L →
    (∀ L', Named (d ++ ls) L' → k.Fed L') → (pickAll n i ls k).Fed L
  | [], _, d, _, h, hk => hk _ (by rw [List.append_nil]; exact h)
  | l :: ls, i, d, L, h, hk => by
    refine ⟨KExpr.Fed.lit, one_sub List.mem_cons_self, pickAll_fed ls (i + 1) (d ++ [l]) ?_ ?_⟩
    · exact (h.mono fun x hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)).more List.mem_cons_self
    · rw [List.append_assoc]
      exact hk

/-- The code of a context is fed where the lines of its body are, with the handles of its locks. -/
theorem Prog.codeOf_fed {c : Ref.Ctx} (h : ∀ L, Named (p.numberAt c).locks L →
    (p.linesOf (p.numberAt c) (p.bodyOf c)).Fed L) :
    (p.codeOf c).Fed [] := by
  by_cases hc : c = 0
  · subst hc
    rw [p.codeOf_zero, Prog.code]
    obtain ⟨a, ⟨ha, _⟩, he⟩ := openLines_eq p.point (placeAll (p.locks.length + 1) p.places []
      (p.linesOf p.number p.main)) 1 p.statics p.statics_on
    rw [he]
    refine ha.fed.app (placeAll_fed _ [] p.places_pos nofun fun L hL => ?_)
    rw [p.numberAt_zero, p.bodyOf_zero] at h
    rw [p.places_fst] at hL
    exact h L hL
  · rw [Prog.codeOf, if_neg hc, Prog.crewCode]
    rw [Prog.numberAt, if_neg hc] at h
    have hk : ∀ L, Named (p.giftsOf (p.bodyOf c)) L → (requireAll ((List.range p.statics.length).map (· + 1))
        (p.linesOf (p.crewNumber (p.bodyOf c)) (p.bodyOf c))).Fed L := fun L hL => by
      obtain ⟨a, ⟨ha, _⟩, he⟩ := requireAll_eq (p.linesOf (p.crewNumber (p.bodyOf c)) (p.bodyOf c))
        ((List.range p.statics.length).map (· + 1)) p.points_on
      rw [he]
      exact ha.fed.app (h L hL)
    unfold pickLines
    split
    · rename_i h0
      exact hk _ (by rw [List.isEmpty_iff.mp h0]; exact nofun)
    · exact ⟨List.nil_subset _, pickAll_fed _ 0 [] nofun fun L hL => ⟨List.nil_subset _, hk L hL⟩⟩

/-- The code of a context writes every register before it reads it. -/
theorem Prog.Ok.codeFed (hp : p.Ok) {c : Ref.Ctx} (hc : c ∈ p.contexts) : (p.codeOf c).Fed [] := by
  refine p.codeOf_fed fun L hL => ?_
  obtain ⟨_, ws, h, _, rfl⟩ := hp.contextChecked hc
  exact ((body_low (hp.declsFit hc) _ _ _ [] h .nil).1 p.base L ⟨fun _ hv => (by cases hv), hL⟩).app
    ⟨List.nil_subset _, trivial⟩

/-- The text of a program in order writes every register before it reads it. -/
theorem Prog.Ok.writesFirst (hp : p.Ok) : (elaborateText p.text).WritesFirst :=
  Prog.Ok.writesFirst_of fun _ hc => hp.codeFed hc

/-- Every accepted text writes every register before it reads it. -/
theorem accepts_writesFirst {text : String} (h : accepts text = true) : (elaborateText text).WritesFirst := by
  obtain ⟨p, hp, rfl⟩ := accepts_program h
  exact hp.writesFirst

end Gabbro.Core.Lang.M0a
