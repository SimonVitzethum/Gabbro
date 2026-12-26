module

public import Core.Lang.M0a.Proofs.Image.Forward.Quiet
public import Core.Lang.M0a.Proofs.Flow.Check

/-
  Machine A before a line of a program between two lines. After a crash the registers of A hold any words, those of S
  and
  of the lines are zero: they agree on the registers `L` written so far, and the lines read no others (`KCode.Fed`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Forward

open Gabbro.Core Gabbro.Core.Ref

/-- Two contents of the registers agree but for numbers nobody wrote. -/
structure Same (L : List M0a.Cell) (R S : Regs) : Prop where
  arr : R.arr = S.arr
  msg : R.msg = S.msg
  num : ∀ r, (false, r) ∈ L → R.num r = S.num r
  mine : R.mine = S.mine
  key : R.key = S.key
  given : R.given = S.given

variable {L : List M0a.Cell} {R S R' : Regs} {k : KCode}

theorem Same.refl (L : List M0a.Cell) (R : Regs) : Same L R R := ⟨rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl⟩

theorem Same.val (h : Same L R S) : ∀ {e : KExpr}, (∀ x ∈ e.regs, (false, x) ∈ L) → e.val R = e.val S
  | .lit _, _ => rfl
  | .reg r, he => h.num r (he r (.head _))
  | .bin o x y, he => by
    rw [KExpr.val, KExpr.val, h.val (e := x) fun r hr => he r (List.mem_append_left _ hr),
      h.val (e := y) fun r hr => he r (List.mem_append_right _ hr)]

theorem Same.set (h : Same L R S) (r x : Nat) : Same ((false, r) :: L) (R.set r x) (S.set r x) := by
  refine ⟨h.arr, h.msg, fun s hs => ?_, h.mine, h.key, h.given⟩
  show upd R.num r _ s = upd S.num r _ s
  rw [upd, upd]
  split
  · rfl
  · next hn =>
    exact h.num s ((List.mem_cons.mp hs).resolve_left fun he => hn (Prod.mk.inj he).2)

theorem Same.setArr (h : Same L R S) (a : Nat) (ws : Option (List Nat)) : Same L (R.setArr a ws) (S.setArr a ws) :=
  ⟨congrArg (fun f => upd f a ws) h.arr, h.msg, h.num, h.mine, by
    show (match ws with | none => _ | some _ => _) = (match ws with | none => _ | some _ => _)
    rw [h.arr, h.key], h.given⟩

theorem Same.keyed (h : Same L R S) (l : Nat) (b : Bool) :
    Same L { R with key := upd R.key l b } { S with key := upd S.key l b } :=
  ⟨h.arr, h.msg, h.num, h.mine, congrArg (fun f => upd f l b) h.key, h.given⟩

theorem Same.back (h : Same L R S) (l : Nat) : Same L (R.back l) (S.back l) :=
  ⟨h.arr, h.msg, h.num, h.mine, congrArg (fun f => upd f l false) h.key, rfl⟩

theorem Same.setMsg (h : Same L R S) (m : Nat) (w : Option Nat) : Same L (R.setMsg m w) (S.setMsg m w) :=
  ⟨h.arr, congrArg (fun f => upd f m w) h.msg, h.num, h.mine, h.key, h.given⟩

theorem Same.took (h : Same L R S) (l n : Nat) (w : Option Nat) : Same L (R.took l n w) (S.took l n w) :=
  ⟨by cases w <;> simp only [Regs.took, h.arr], h.msg, h.num, congrArg (fun f => upd f l (some n)) h.mine, h.key,
    h.given⟩

theorem Same.gave (h : Same L R S) (l : Nat) (w : Option Nat) : Same L (R.gave l w) (S.gave l w) :=
  ⟨by cases w <;> simp only [Regs.gave, h.arr], h.msg, h.num, congrArg (fun f => upd f l none) h.mine, h.key, h.given⟩

theorem Same.leaves (h : Same L R S) {l : Nat} {w : Option Nat} (hl : R.Leaves l w) : S.Leaves l w := by
  cases w <;> simp only [Regs.Leaves, ← h.arr, ← h.key] <;> exact hl

theorem Same.symm (h : Same L R S) : Same L S R :=
  ⟨h.arr.symm, h.msg.symm, fun r hr => (h.num r hr).symm, h.mine.symm, h.key.symm, h.given.symm⟩

theorem Same.sub {M : List M0a.Cell} (h : Same L R S) (hs : M ⊆ L) : Same M R S :=
  ⟨h.arr, h.msg, fun r hr => h.num r (hs hr), h.mine, h.key, h.given⟩

/-- The lines and those behind them read only the registers `L` and those they write before. -/
def FedOn (L : List M0a.Cell) (k : KCode) (K : List KCode) : Prop := k.Fed L ∧ ∀ m ∈ K, m.Fed L

theorem FedOn.mono {M : List M0a.Cell} {K : List KCode} (h : FedOn L k K) (hs : L ⊆ M) : FedOn M k K :=
  ⟨h.1.mono hs, fun m hm => (h.2 m hm).mono hs⟩

/-- Context `me` of machine A stands before the line of `u`. Where it is one of many, its cells are those behind its
    handles. -/
structure Line (code : Code) (decl : Decl) (hw : Hw) (ρ : Nat → Reg) (t : Reg) (W : List Nat) (u : Mid) (a : CSys)
    (me : Ctx := 0) (mo : Crowd := .alone) (M : Nat := 0) : Prop where
  over : u.over = false
  lies : Lies code ρ t W (a.ctl me).pc u.now u.rest
  regs : ∃ R L, Carries decl hw ρ W R a me mo ∧ (mo = .many → Covers ρ W M R a me) ∧ Same L R u.regs
    ∧ FedOn L u.now u.rest

variable {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {u v : Mid} {a b : CSys}
  {me : Ctx} {mo : Crowd} {M : Nat}

theorem Line.world (h : Line code decl hw ρ t W u a me mo M) : World decl hw.pageWords a.ref mo :=
  let ⟨_, _, h, _⟩ := h.regs; h.world

theorem Line.ended (h : Line code decl hw ρ t W u a me mo M) : a.ref.ended me = false :=
  let ⟨_, _, h, _⟩ := h.regs; h.ended

theorem Line.near (hn : Names ρ t W) (h : Line code decl hw ρ t W u a me mo M) (h1 : Calmly decl hw a b me mo)
    (h2 : (b.ctl me).pc = (a.ctl me).pc) : Line code decl hw ρ t W u b me mo M :=
  let ⟨R, L, h3, h5, h4⟩ := h.regs
  ⟨h.over, by rw [h2]; exact h.lies, R, L, h3.near hn h1 fun _ => False.elim,
    fun hm => (h5 hm).near h1, h4⟩


/-- From a line that is no instruction line the program computes until the next line. -/
theorem quiet_line (hn : Names ρ t W) (h : Line code decl hw ρ t W u a me mo M) (ha : ∀ s k, u.now ≠ .atom s k)
    (hd : u.now ≠ .done) : ∃ v, u.Step none v ∧
      Turns code decl hw (Soon code decl hw me mo (Line code decl hw ρ t W v · me mo M)) a me mo := by
  obtain ⟨R', B, L', m, K, o⟩ := u
  obtain ⟨rfl, hl, R, L, hc, hv, hs, hf⟩ := h
  dsimp only at hl hs hf ha hd
  -- a branch into a block or past it
  have opens : ∀ {r q : Nat} {m' : KCode} {K' : List KCode},
      code.instr (a.ctl me).pc = some (.branch (ρ r) ((a.ctl me).pc + 2)) →
      code.instr ((a.ctl me).pc + 1) = some (.jump q) → r ∈ W → (false, r) ∈ L →
      Lies code ρ t W (if R'.num r = 0 then q else (a.ctl me).pc + 2) m' K' → FedOn L m' K' →
      Turns code decl hw (Soon code decl hw me mo (Line code decl hw ρ t W ⟨R', B, L', m', K', false⟩ · me mo M))
        a me mo := by
    intro r q m' K' h1 h2 h3 h4 h5 h6
    obtain ⟨g1, g2, g3, g4⟩ := turns_open hc h3 rfl h1 h2
    refine ⟨g1, g2, g3, fun i u' tr w hi hn' hp ha => (g4 i u' tr w hi hn' hp ha).mono fun x hx => ?_⟩
    exact ⟨rfl, by rw [hx.2, hs.num r h4]; exact h5, R, L, hc.near hn hx.1 fun _ => False.elim,
      fun hm => (hv hm).near hx.1, hs, h6⟩
  cases m with
  | done => exact absurd rfl hd
  | atom s k => exact absurd rfl (ha s k)
  | set r e k =>
    obtain ⟨h1, h2, h3, h4⟩ := hl.set
    refine ⟨_, .set, ?_⟩
    have h5 := (soon_expr (R := R) (dst := ρ r) hn e h1 h3 (Nat.le_refl t) hc rfl).turns fun h => by
      have h6 := h.2.1
      have h7 : 0 < e.size := by cases e <;> exact Nat.succ_pos _
      omega
    refine ⟨h5.world, h5.ended, h5.next, fun i u' tr w hi hn' hp ha => (h5.leads i u' tr w hi hn' hp ha).mono
      fun x hx => ?_⟩
    have h6 : Carries decl hw ρ W (R.set r (e.val R)) x me mo := hc.set (x := e.val R) hn hx.1 h2 (fun _ => id)
      (by rw [hx.2.2, Nat.mod_eq_of_lt (val_lt hc.word e)])
    refine ⟨rfl, by rw [hx.2.1]; exact h4, _, (false, r) :: L, h6, fun hm => ((hv hm).near hx.1).same
      (fun _ _ => id) (fun _ _ => id) fun _ _ _ => rfl, ?_, hf.1.2, fun m hm =>
      (hf.2 m hm).mono (List.subset_cons_self _ _)⟩
    rw [hs.val hf.1.1]
    exact hs.set r _
  | cond r x k =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := hl.cond
    by_cases hz : R'.num r = 0
    · exact ⟨_, .skip hz, opens h1 h2 h3 hf.1.1 (by rw [if_pos hz]; exact h4) ⟨hf.1.2.2, hf.2⟩⟩
    · exact ⟨_, .enter hz, opens h1 h2 h3 hf.1.1 (by rw [if_neg hz]; exact h5) ⟨hf.1.2.1,
        List.forall_mem_cons.mpr ⟨hf.1.2.2, hf.2⟩⟩⟩
  | alt r x e k =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := hl.alt
    by_cases hz : R'.num r = 0
    · exact ⟨_, .other hz, opens h1 h2 h3 hf.1.1 (by rw [if_pos hz]; exact h5) ⟨hf.1.2.2.1,
        List.forall_mem_cons.mpr ⟨hf.1.2.2.2, hf.2⟩⟩⟩
    · exact ⟨_, .one hz, opens h1 h2 h3 hf.1.1 (by rw [if_neg hz]; exact h4) ⟨hf.1.2.1,
        List.forall_mem_cons.mpr ⟨hf.1.2.2.2, hf.2⟩⟩⟩
  | loop r x k =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := hl.loop
    by_cases hz : R'.num r = 0
    · exact ⟨_, .leave hz, opens h1 h2 h3 hf.1.1 (by rw [if_pos hz]; exact h4) ⟨hf.1.2.2, hf.2⟩⟩
    · exact ⟨_, .again hz, opens h1 h2 h3 hf.1.1 (by rw [if_neg hz]; exact h5) ⟨hf.1.2.1,
        List.forall_mem_cons.mpr ⟨hf.1, hf.2⟩⟩⟩

/-- Behind a block the program goes on with the blocks around it. -/
theorem pop_line (hn : Names ρ t W) {R' : Regs} {B : Nat → Nat} {L' : List (Nat × Nat)} {K : List KCode}
    (h : Line code decl hw ρ t W ⟨R', B, L', .done, k :: K, false⟩ a me mo M) :
    Soon code decl hw me mo (Line code decl hw ρ t W ⟨R', B, L', k, K, false⟩ · me mo M) a := by
  obtain ⟨_, hl, R, L, hc, hv, hs, hf⟩ := h
  obtain ⟨_, _, q, h1, h2⟩ := hl
  exact (soon_hops h1 hc.world hc.ended rfl).mono fun x hx => ⟨rfl, by rw [hx.2]; exact h2, R, L,
    hc.near hn hx.1 fun _ => False.elim, fun hm => (hv hm).near hx.1, hs, hf.2 k (.head _),
      fun m hm => hf.2 m (.tail _ hm)⟩

end Gabbro.Core.Lang.M0a.OnS.Forward
