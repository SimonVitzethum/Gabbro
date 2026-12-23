module

public import Core.Lang.M0a.Proofs.Image.Taint.Blank
public import Core.Lang.M0a.Proofs.Image.Legs.Bare

/-
  The labels along a run of an image: a start leaves its label on the registers and the flags, the first instructions
  take it off, and from then on nothing has a label.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal

variable {τ : S.Taint} {I : Img} {img : S.SImage} {os : S.Os} {hw : S.SHw} {t t' : S.Thread} {s s' : S.SState}
  {reg : S.GReg → Nat} {flag rip : Nat} {o u v : Mid} {d d' d₀ : Due} {e : S.SEv}

/-- From `rip` on the text writes every register with a label, and the flags, from constants. -/
inductive Wipes (I : Img) : (S.GReg → Nat) → Nat → Nat → Prop where
  | clean {reg : S.GReg → Nat} {flag rip : Nat} : (∀ q, reg q = 0) → flag = 0 → Wipes I reg flag rip
  | const {reg : S.GReg → Nat} {flag rip v : Nat} {d : S.GReg} : I.code rip = some (.movRI d v, none) →
      Wipes I (fun q => if q = d then 0 else reg q) flag (rip + 1) → Wipes I reg flag rip
  | cmp {reg : S.GReg → Nat} {flag rip : Nat} {a b : S.GReg} : I.code rip = some (.cmp a b, none) →
      reg a = 0 → reg b = 0 → Wipes I reg 0 (rip + 1) → Wipes I reg flag rip

/-- The labels of a thread at `rip`. -/
structure Wiping (I : Img) (τ : S.Taint) (rip : Nat) : Prop extends Unmarked τ where
  wipes : Wipes I (τ.reg 0) (τ.flag 0) rip

theorem Blank.wiping (h : Blank τ) : Wiping I τ rip := ⟨h.toUnmarked, .clean h.reg h.flag⟩

/-- Where another instruction stands, everything is written. -/
theorem Wiping.blank (h : Wiping I τ rip) {i : S.SInstr} {m : Option S.SOp} (hc : I.code rip = some (i, m))
    (h1 : ∀ d v, i = .movRI d v → m ≠ none) (h2 : ∀ a b, i ≠ .cmp a b) : Blank τ := by
  refine ⟨h.toUnmarked, ?_, ?_⟩
  all_goals
    cases h.wipes with
    | clean h3 h4 => first | exact h3 | exact h4
    | const h3 =>
      cases hc.symm.trans h3
      exact absurd rfl (h1 _ _ rfl)
    | cmp h3 =>
      cases hc.symm.trans h3
      exact absurd rfl (h2 _ _)

theorem Wipes.clears (hc : ∀ l, img.code l = (I.code l).map Prod.fst) (h : Wipes I reg flag rip) :
    img.ClearsFirst reg flag rip := by
  induction h with
  | clean h1 h2 => exact .clean (fun q => by rw [h1]; rfl) (by rw [h2]; rfl)
  | const h1 _ ih => exact .const (by rw [hc, h1]; rfl) ih
  | cmp h1 h2 h3 _ ih => exact .cmp (by rw [hc, h1]; rfl) (by rw [h2]; rfl) (by rw [h3]; rfl) ih

/-- An instruction without a mark. -/
theorem Wiping.exec (h : Wiping I τ t.rip) (H : Host I img os hw) (ht : s.threads 0 = some t) {i : S.SInstr}
    (hc : I.code t.rip = some (i, none)) (hs : simple i = true) (fr : S.Flags) {p : Pt} (hp : p.rip = t.rip) :
    Wiping I (S.Taint.step0 img τ (s, .exec 0 t.rip)) (p.after fr i).rip := by
  have hi : img.code t.rip = some i := by rw [H.code, hc]; rfl
  have ha : img.ann t.rip = none := by rw [H.ann, hc]; rfl
  have hp1 : ∀ e ∈ (τ.pcs 0).filter (fun e => e.2.2.1 != some t.rip), e.1 = 0 := fun e he =>
    h.pcs e (List.mem_of_mem_filter he)
  have hpc : ∀ {τ' : S.Taint}, τ'.pcs 0 = (τ.pcs 0).filter (fun e => e.2.2.1 != some t.rip) → τ'.pc 0 = 0 := fun e =>
    pc_blank (by rw [e]; exact hp1)
  cases hw : h.wipes with
  | clean h1 h2 => exact (Blank.exec ⟨h.toUnmarked, h1, h2⟩ ht hi hs).wiping
  | @const _ _ _ v d h1 h2 =>
    cases hc.symm.trans h1
    simp only [S.Taint.step0, ht, hi, ha]
    refine ⟨⟨hp1, h.buf, h.mem, h.dur, or_zero h.shape rfl⟩, ?_⟩
    show Wipes I _ _ (p.rip + 1)
    rw [hp]
    refine cast (congrArg (Wipes I · _ _) (funext fun q => ?_)) h2
    by_cases hq : q = d
    · subst hq
      dsimp only
      rw [if_pos rfl, if_pos ⟨rfl, rfl⟩]
      exact (hpc rfl).symm
    · dsimp only
      rw [if_neg hq, if_neg fun h => hq h.2]
  | @cmp _ _ _ a b h1 h2 h3 h4 =>
    cases hc.symm.trans h1
    simp only [S.Taint.step0, ht, hi, ha]
    refine ⟨⟨hp1, h.buf, h.mem, h.dur, or_zero h.shape rfl⟩, ?_⟩
    show Wipes I _ _ (p.rip + 1)
    rw [hp]
    refine cast (congrArg (fun f => Wipes I (τ.reg 0) f (t.rip + 1)) ?_) h4
    dsimp only
    rw [if_pos rfl]
    exact (or_zero (or_zero h2 h3) (hpc rfl)).symm

/-- A step the thread does not see. -/
theorem Wiping.still (h : Wiping I τ rip) (he : Still e) : Wiping I (S.Taint.step0 img τ (s, e)) rip := by
  cases e <;> first | cases he; done | skip
  case drain k p =>
    obtain rfl : k = 0 := he
    refine ⟨⟨h.pcs, fun l hl => h.buf l (List.mem_of_mem_tail hl), fun x => ite_blank ?_ (h.mem x), h.dur, h.shape⟩,
      h.wipes⟩
    cases hb : τ.buf 0 with
    | nil => rfl
    | cons a l => exact h.buf a (hb ▸ List.mem_cons_self)
  case spec k sc obs =>
    show Wiping I (if _ then _ else _) rip
    split
    · exact ⟨⟨h.pcs, h.buf, h.mem, h.dur, h.shape⟩, h.wipes⟩
    · exact h
  all_goals first
    | exact h
    | exact ⟨⟨h.pcs, h.buf, h.mem, fun x => ite_blank (h.mem x) (h.dur x), h.shape⟩, h.wipes⟩

/-- An answered call. -/
theorem Blank.called (h : Blank τ) (hl : ∀ q, img.decl.qlabel q = 0) (ht : s.threads 0 = some t) (n r : Nat)
    (args : List Nat) : Blank (S.Taint.step0 img τ (s, .call 0 n args r [])) := by
  have hz : ∀ q ∈ t.buf.zip (τ.buf 0), q.2 = 0 := fun q hq => h.buf _ (List.of_mem_zip hq).2
  have hq : ((img.io.input n args).map img.decl.qlabel).getD 0 = 0 := by
    cases img.io.input n args with
    | none => rfl
    | some q => exact hl q
  have hb : (match (some t : Option S.Thread), img.io.reads n args with
      | some t, some (a, len) => τ.range t 0 a len
      | _, _ => 0) = 0 := by
    split
    · exact h.range _ _
    · rfl
  have hs := h.shape
  have hr := h.reg
  have hf := h.flag
  have hp := pc_blank h.pcs
  have ha := h.args
  have hw := h.whole
  simp only [S.Taint.step0, ht]
  refine ⟨⟨?_, ?_, fun x => ?_, h.dur, ?_⟩, fun q => ?_, ?_⟩
  · dsimp only
    rw [ht]
    exact h.pcs
  · dsimp only
    rw [if_pos rfl]
    split
    · exact nofun
    · rw [show S.wordPendings [] = [] from rfl, List.map_nil, List.append_nil]
      exact h.buf
  · dsimp only
    cases img.io.maps n args r with
    | some x' =>
      dsimp only
      split
      · rfl
      · exact laid_blank hz h.mem x
    | none =>
      dsimp only
      split
      · exact laid_blank hz h.mem x
      · exact h.mem x
  all_goals
    dsimp only
    repeat' first
      | exact hs
      | exact ha
      | exact hp
      | exact hw
      | exact hf
      | exact hq
      | exact hb
      | exact hr _
      | rfl
      | refine or_zero ?_ ?_
      | split

/-- A look that finds nothing. -/
theorem Blank.missed (h : Blank τ) : Blank (S.Taint.step0 img τ (s, .miss 0)) := by
  refine ⟨⟨h.pcs, h.buf, h.mem, h.dur, h.shape⟩, fun q => ?_, h.flag⟩
  exact ite_blank h.args (ite_blank (pc_blank h.pcs) (ite_blank (or_zero h.flag (pc_blank h.pcs)) (h.reg q)))

/-- A signal that ends a wait. -/
theorem Blank.broken (h : Blank τ) (ht : s.threads 0 = some t) : Blank (S.Taint.step0 img τ (s, .intr 0)) := by
  simp only [S.Taint.step0, ht]
  refine ⟨⟨h.pcs, h.buf, h.mem, h.dur, h.shape⟩, fun q => ?_, h.flag⟩
  exact ite_blank h.args (ite_blank (pc_blank h.pcs) (ite_blank (or_zero h.flag (pc_blank h.pcs)) (h.reg q)))

/-- A start. -/
theorem Wiping.begin (h : Wiping I τ rip) (h0 : Wiping I S.Taint.start 0) :
    Wiping I (S.Taint.step0 img τ (s, .crash)) 0 :=
  ⟨⟨h0.pcs, h0.buf, fun x => ite_blank (h.dur x) rfl, h.dur, h.shape⟩, h0.wipes⟩

end Gabbro.Core.Lang.M0a.OnS
