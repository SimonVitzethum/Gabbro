module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Labels
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Seg14

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Thread classification for `p_big` over machine B (assignment K3-BB1, step
  2): the obligations of all 110 body instructions, dispatched by
  `PBigFacts.instrCases`, and the classification of every event of a thread
  starting from an invariant control, by induction on the thread derivation.
  The facts are read from `PBigFacts` alone, so the classification stands
  when the text of `p_big` changes its header or its grant and share lines.
-/

/-- The instruction obligations at every address of `p_big`. -/
theorem obl_all {M : CodeModel} (F : PBigFacts M)
    {x : Execution} {hw : Hw} {dur : Instr → Nat}
    (hcell0 : ∀ h lb, x.CellLabel h lb → lb = 0)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) :
    ∀ (t : TCtl) (ins : Instr) (n i : Nat) (c : Ctx),
      BInv (M.code p_big) PBigPcFacts t →
      (M.code p_big).instr t.pc = some ins →
      SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hw.hash) (c := c) (n := n)
        t ins ∧
      EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
        (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t ins := by
  intro t ins n i c ht hins
  rcases F.instrCases t.pc ins hins with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
  · exact obl_b0 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_b1 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_b2 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_b3 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_c4 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_c5 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_c6 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_c7 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_c8 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_c9 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_c10 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_c11 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_c12 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_c13 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_c14 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_c15 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_c16 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_c17 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_a18 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_a19 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_a20 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_a21 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_a22 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_a23 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_a24 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_s25 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_s26 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_s27 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_s28 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_s29 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_s30 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_s31 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_c32 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_c33 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_c34 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_c35 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_c36 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_c37 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_c38 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_c39 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_c40 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_e41 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_e42 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_e43 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_e44 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_e45 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_e46 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_e47 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_p48 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_p49 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_p50 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_p51 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_p52 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_p53 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_p54 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_q55 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_q56 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_q57 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_q58 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_q59 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_q60 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_q61 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_q62 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_q63 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_q64 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_q65 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_q66 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_g67 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_g68 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_g69 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_g70 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_g71 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_g72 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_g73 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_g74 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_g75 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_k76 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_k77 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_k78 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_k79 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_k80 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_k81 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_k82 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_k83 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_k84 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_k85 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_r86 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_r87 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_r88 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_r89 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_r90 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_r91 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_r92 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_r93 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_r94 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_f95 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_f96 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_f97 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_f98 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_f99 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_f100 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_f101 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_f102 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_f103 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_f104 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_t105 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_t106 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_t107 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_t108 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins
  · exact obl_t109 F.elaborateEq hcell0 hrecv0 hpw0 ht hpc hins


/-- Ticking the owed instruction keeps the pc-indexed facts. -/
theorem pcFacts_tick {t : TCtl} {pd : Pending} (hf : PBigPcFacts t.pc t)
    (hown : t.owed = some pd) :
    PBigPcFacts ({ t with owed := some { pd with ticked := true } } : TCtl).pc
      { t with owed := some { pd with ticked := true } } := by
  obtain ⟨hlabA, hcapLabA, hmsgLabA, hctlA, hrelA, hrel6A, h0zA, h0sA, h0tA, h2A, h30A,
    h31A, h5A, hc1aA, hc1bA, hc4A, hc2A, hc3A, hmsgA, howedA, hcapallA⟩ := hf
  refine ⟨hlabA, hcapLabA, hmsgLabA, hctlA, hrelA, hrel6A, h0zA, h0sA, h0tA, h2A, h30A,
    h31A, h5A, hc1aA, hc1bA, hc4A, hc2A, hc3A, hmsgA, ?_, hcapallA⟩
  intro q hq
  have hq2 : q = { pd with ticked := true } := (Option.some.inj hq).symm
  subst hq2
  exact howedA pd hown

/-- Touching the owed instruction keeps the pc-indexed facts. -/
theorem pcFacts_touch {t : TCtl} (hf : PBigPcFacts t.pc t) :
    PBigPcFacts ({ t with owed := none } : TCtl).pc { t with owed := none } := by
  obtain ⟨hlabA, hcapLabA, hmsgLabA, hctlA, hrelA, hrel6A, h0zA, h0sA, h0tA, h2A, h30A,
    h31A, h5A, hc1aA, hc1bA, hc4A, hc2A, hc3A, hmsgA, howedA, hcapallA⟩ := hf
  refine ⟨hlabA, hcapLabA, hmsgLabA, hctlA, hrelA, hrel6A, h0zA, h0sA, h0tA, h2A, h30A,
    h31A, h5A, hc1aA, hc1bA, hc4A, hc2A, hc3A, hmsgA, ?_, hcapallA⟩
  intro q hq
  cases hq


/-- The silent step of the thread classification for `p_big`. -/
theorem thread_big_silent {M : CodeModel} (F : PBigFacts M)
    {x : Execution} {hw : Hw}
    (hcell0 : ∀ h lb, x.CellLabel h lb → lb = 0)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) {c : Ctx} {t t' : TCtl} {ins : Instr}
    {evs : List (Nat × Ev)} {dm w : Nat}
    (ht : BInv (M.code p_big) PBigPcFacts t)
    (hins : (M.code p_big).instr t.pc = some ins)
    (hs : Silent x hw.hash c (nextIndex x evs) (t.atJoin (M.code p_big).joinAt) ins t')
    (ih : BInv (M.code p_big) PBigPcFacts
      { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell dm, w, false⟩ } →
      ∀ q ∈ evs, AllowedBEvBig hw.pageWords c q.2) :
    ∀ q ∈ evs, AllowedBEvBig hw.pageWords c q.2 := by
  intro q hq
  have hobl := (obl_all (dur := fun _ => 0) F hcell0 hrecv0 hpw0 t ins
    (nextIndex x evs) 0 c ht hins).1
  exact ih (bInv_silent_step hs hobl (t.view ins) (t.touchOf t' ins)
    (hw.timingCell dm) w rfl) q hq

/-- The emitting step of the thread classification for `p_big`. -/
theorem thread_big_emit {M : CodeModel} (F : PBigFacts M)
    {x : Execution} {hw : Hw}
    (hcell0 : ∀ h lb, x.CellLabel h lb → lb = 0)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) {c : Ctx} {t t' : TCtl} {ins : Instr}
    {i : Nat} {e : Ev} {evs : List (Nat × Ev)} {dm w : Nat}
    (ht : BInv (M.code p_big) PBigPcFacts t)
    (hins : (M.code p_big).instr t.pc = some ins)
    (hem : Emits x hw (fun ins' => hw.dur ins' w (t.view ins')) c i
      (t.atJoin (M.code p_big).joinAt) ins e t')
    (ih : BInv (M.code p_big) PBigPcFacts
      { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell dm, w, false⟩ } →
      ∀ q ∈ evs, AllowedBEvBig hw.pageWords c q.2) :
    AllowedBEvBig hw.pageWords c e ∧
    ∀ q ∈ evs, AllowedBEvBig hw.pageWords c q.2 := by
  have hobl := (obl_all (dur := fun ins' => hw.dur ins' w (t.view ins')) F
    hcell0 hrecv0 hpw0 t ins (nextIndex x evs) i c ht hins).2
  have hstep := bInv_emit_step hem hobl
  exact ⟨hstep.1, fun q hq => ih
    (hstep.2 (t.view ins) (t.touchOf t' ins) (hw.timingCell dm) w rfl) q hq⟩



/-- A tick event is allowed. -/
theorem allowed_tick {pw : Nat} {c : Ctx} {d : Nat} {rd : Bool} :
    AllowedBEvBig pw c (.tick c d rd) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨d, rd, rfl⟩))))))))))))))))))))))))))))

/-- A touch event is allowed. -/
theorem allowed_touch {pw : Nat} {c : Ctx} {cell w : Nat} :
    AllowedBEvBig pw c (.touch c cell w) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inl ⟨cell, w, rfl⟩)))))))))))))))))))))))))))))

/-- A received answer is allowed. -/
theorem allowed_recv {pw : Nat} {c : Ctx} {m : Message} :
    AllowedBEvBig pw c (.recv c m) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inl ⟨m, rfl⟩))))))))))))))))))))))))))))))

/-- A crash is allowed. -/
theorem allowed_crash {pw : Nat} {c : Ctx} :
    AllowedBEvBig pw c .crash :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))

/-- A transient run in the body is allowed. -/
theorem allowed_spec {pw : Nat} {c : Ctx} {pc n cell w : Nat} {sc : List TChoice}
    {ds : Nat} (hrange : pBigBase ≤ pc ∧ pc ≤ pBigBase + 147) :
    AllowedBEvBig pw c (.spec c pc n cell w sc ds) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pc, n, cell, w, sc, ds, rfl, hrange⟩))))))))))))))))))))))))))))))))

/-- The last seventeen allowed forms, ending a context among them. -/
theorem allowed_endCtx_tail {pw : Nat} {c : Ctx} :
    (  Ev.endCtx c = .fence c .sc ∨
  Ev.endCtx c = .lockAcquire c 0 0 ∨
  Ev.endCtx c = .lockWait c 0 ∨
  Ev.endCtx c = .lockRelease c 0 ∨
  Ev.endCtx c = .mark c 0 ∨
  Ev.endCtx c = .require c 0 ∨
  Ev.endCtx c = .clause c true ∨
  (∃ d, Ev.endCtx c = .switchDomain c d ∧ (d = 0 ∨ d = 1)) ∨
  Ev.endCtx c = .ask c 0 ∨
  (∃ v, Ev.endCtx c = .send c ⟨512, 0, v⟩ 0 true none ∧ v < 2 ^ 64) ∨
  (∃ v, Ev.endCtx c = .send c ⟨0, 0, v⟩ 0 false none) ∨
  (∃ d rd, Ev.endCtx c = .tick c d rd) ∨
  (∃ cell w, Ev.endCtx c = .touch c cell w) ∨
  (∃ m, Ev.endCtx c = .recv c m) ∨
  Ev.endCtx c = .crash ∨
  (∃ pc n cell w sc ds, Ev.endCtx c = .spec c pc n cell w sc ds ∧
    pBigBase ≤ pc ∧ pc ≤ pBigBase + 147) ∨
  Ev.endCtx c = .endCtx c) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
  (Or.inr (Or.inr (rfl))))))))))))))))

/-- Ending a context is allowed. -/
theorem allowed_endCtx {pw : Nat} {c : Ctx} :
    AllowedBEvBig pw c (.endCtx c) :=
  (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (allowed_endCtx_tail (pw := pw)))))))))))))))))))

/-- The tick step of the thread classification for `p_big`. -/
theorem thread_big_tick {M : CodeModel} {x : Execution} {hw : Hw} {c : Ctx}
    {t : TCtl} {pd : Pending} {i : Nat} {evs : List (Nat × Ev)}
    (ht : BInv (M.code p_big) PBigPcFacts t) (hown : t.owed = some pd)
    (ih : BInv (M.code p_big) PBigPcFacts
      { t with owed := some { pd with ticked := true } } →
      ∀ q ∈ evs, AllowedBEvBig hw.pageWords c q.2) :
    ∀ q ∈ (i, .tick c (hw.dur pd.ins pd.w pd.view) pd.ins.readsArrival) :: evs,
      AllowedBEvBig hw.pageWords c q.2 := by
  have htick : BInv (M.code p_big) PBigPcFacts
      { t with owed := some { pd with ticked := true } } :=
    bInv_tick ht hown (pcFacts_tick (bInv_facts ht) hown)
  intro q hq
  simp only [List.mem_cons] at hq
  rcases hq with rfl | hq
  · exact allowed_tick
  · exact ih htick q hq

/-- The touch step of the thread classification for `p_big`. -/
theorem thread_big_touch {M : CodeModel} {x : Execution} {hw : Hw} {c : Ctx}
    {t : TCtl} {pd : Pending} {i : Nat} {evs : List (Nat × Ev)}
    (ht : BInv (M.code p_big) PBigPcFacts t) (hown : t.owed = some pd)
    (ih : BInv (M.code p_big) PBigPcFacts { t with owed := none } →
      ∀ q ∈ evs, AllowedBEvBig hw.pageWords c q.2) :
    ∀ q ∈ (i, .touch c pd.cell (hw.touch (x.uarchAt i pd.cell) pd.ins pd.touch)) :: evs,
      AllowedBEvBig hw.pageWords c q.2 := by
  have htoch : BInv (M.code p_big) PBigPcFacts { t with owed := none } :=
    bInv_touch ht hown (pcFacts_touch (bInv_facts ht))
  intro q hq
  simp only [List.mem_cons] at hq
  rcases hq with rfl | hq
  · exact allowed_touch
  · exact ih htoch q hq

/-- The transient-run step of the thread classification for `p_big`. -/
theorem thread_big_spec {M : CodeModel} (F : PBigFacts M)
    {x : Execution} {hw : Hw} {c : Ctx}
    {t : TCtl} {i pc n w ds : Nat} {sc : List TChoice} {evs : List (Nat × Ev)}
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpcEq : pc = t.pc)
    (ih : BInv (M.code p_big) PBigPcFacts t →
      ∀ q ∈ evs, AllowedBEvBig hw.pageWords c q.2) :
    ∀ q ∈ (i, .spec c pc n (hw.timingCell dm) w sc ds) :: evs,
      AllowedBEvBig hw.pageWords c q.2 := by
  intro q hq
  simp only [List.mem_cons] at hq
  rcases hq with rfl | hq
  · obtain ⟨hlo, hhi⟩ := pBigBInv_pc_range F.elaborateEq ht
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pc, n, hw.timingCell dm, w, sc, ds, rfl, by rw [hpcEq]; exact
    ⟨hlo, hhi⟩⟩))))))))))))))))))))))))))))))))
  · exact ih ht q hq


/-- The stop step of the thread classification for `p_big`. -/
theorem thread_big_stop {x : Execution} {hw : Hw} {c : Ctx}
    {t : TCtl} {i : Nat} {evs : List (Nat × Ev)} {dm : Nat}
    (htail : StopTail x hw c dm t evs) :
    ∀ q ∈ (i, .endCtx c) :: evs, AllowedBEvBig hw.pageWords c q.2 := by
  intro q hq
  simp only [List.mem_cons] at hq
  rcases hq with rfl | hq
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))))))))))))))
  · rcases htail.1 q hq with ⟨m, hm⟩ | hm | hm
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, hm⟩))))))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inl ⟨_, _, hm⟩))))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inl ⟨_, _, hm⟩)))))))))))))))))))))))))))))

/-- The stop-then-crash step of the thread classification for `p_big`. -/
theorem thread_big_stopCrash {M : CodeModel} (F : PBigFacts M)
    {x : Execution} {hw : Hw} {c : Ctx}
    {t : TCtl} {i k : Nat} {evs rest : List (Nat × Ev)} {dm : Nat}
    (htail : StopTail x hw c dm t evs)
    (ih : BInv (M.code p_big) PBigPcFacts (TCtl.init (M.code p_big) c) →
      ∀ q ∈ rest, AllowedBEvBig hw.pageWords c q.2) :
    ∀ q ∈ (i, .endCtx c) :: (evs ++ (k, .crash) :: rest),
      AllowedBEvBig hw.pageWords c q.2 := by
  intro q hq
  simp only [List.mem_cons] at hq
  rcases hq with rfl | hq
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))))))))))))))
  · rcases List.mem_append.mp hq with hq | hq
    · rcases htail.1 q hq with ⟨m, hm⟩ | hm | hm
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, hm⟩))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inl ⟨_, _, hm⟩))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inl ⟨_, _, hm⟩)))))))))))))))))))))))))))))
    · simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))
      · exact ih (pBigBInv_init F.elaborateEq c) q hq

/-- The answer step of the thread classification for `p_big`. -/
theorem thread_big_answer {M : CodeModel} {x : Execution} {hw : Hw} {c : Ctx}
    {t : TCtl} {i : Nat} {m : Message} {evs : List (Nat × Ev)}
    (ht : BInv (M.code p_big) PBigPcFacts t)
    (ih : BInv (M.code p_big) PBigPcFacts t →
      ∀ q ∈ evs, AllowedBEvBig hw.pageWords c q.2) :
    ∀ q ∈ (i, .recv c m) :: evs, AllowedBEvBig hw.pageWords c q.2 := by
  intro q hq
  simp only [List.mem_cons] at hq
  rcases hq with rfl | hq
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl⟩))))))))))))))))))))))))))))))
  · exact ih ht q hq

/-- The crash step of the thread classification for `p_big`. -/
theorem thread_big_crash {M : CodeModel} (F : PBigFacts M)
    {x : Execution} {hw : Hw} {c : Ctx}
    {i : Nat} {evs : List (Nat × Ev)}
    (ih : BInv (M.code p_big) PBigPcFacts (TCtl.init (M.code p_big) c) →
      ∀ q ∈ evs, AllowedBEvBig hw.pageWords c q.2) :
    ∀ q ∈ (i, .crash) :: evs, AllowedBEvBig hw.pageWords c q.2 := by
  intro q hq
  simp only [List.mem_cons] at hq
  rcases hq with rfl | hq
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))
  · exact ih (pBigBInv_init F.elaborateEq c) q hq

/-- Thread classification for `p_big` over machine B: every event of a thread
    starting from an invariant control is allowed, under hardware whose
    registers do not fault, whose page size is nonzero, and in an execution
    whose cells all have label `0` and whose answers all have label `0` and a
    word payload. -/
theorem thread_big_class {M : CodeModel} (F : PBigFacts M)
    {x : Execution} {hw : Hw} (hc : hw.cpuFaults = false) (hpw0 : hw.pageWords ≠ 0)
    (hcell0 : ∀ h lb, x.CellLabel h lb → lb = 0)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    {c : Ctx} :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x (M.code p_big) hw c t evs →
      BInv (M.code p_big) PBigPcFacts t →
      ∀ q ∈ evs, AllowedBEvBig hw.pageWords c q.2 := by
  intro t evs hth
  induction hth with
  | done t =>
    intro _ q hq
    cases hq
  | @silent t t' ins evs dm w hown hins hs hdm _ ih =>
    intro ht q hq
    exact thread_big_silent F hcell0 hrecv0 hpw0 ht hins hs ih q hq
  | @emit t t' ins i e evs dm w hown hins hem hdm _ ih =>
    intro ht q hq
    have hobl := (obl_all (dur := fun ins' => hw.dur ins' w (t.view ins')) F hcell0 hrecv0 hpw0 t ins (nextIndex x
    evs) i c ht hins).2
    have hstep := bInv_emit_step hem hobl
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact hstep.1
    · exact ih (hstep.2 (t.view ins) (t.touchOf t' ins) (hw.timingCell dm) w rfl) q hq
  | @tick t pd i evs hown htk hu _ ih =>
    intro ht q hq
    exact thread_big_tick (x := x) ht hown ih q hq
  | @touch t pd i evs hown htk _ ih =>
    intro ht q hq
    exact thread_big_touch (x := x) ht hown ih q hq
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htr _ ih =>
    intro ht q hq
    exact thread_big_spec (x := x) F ht hpcEq ih q hq
  | @stop t i evs dm hown hins hdom htail =>
    intro _ q hq
    exact thread_big_stop htail q hq
  | @stopCrash t i k evs rest dm hown hins hdom htail _ ih =>
    intro _ q hq
    exact thread_big_stopCrash F htail ih q hq
  | @answer t i m evs _ ih =>
    intro ht q hq
    exact thread_big_answer (x := x) ht ih q hq
  | @crash t i evs _ ih =>
    intro _ q hq
    exact thread_big_crash (x := x) F ih q hq
  | @glitch t i r v h evs hg hown _ ih =>
    rw [hc] at hg
    cases hg

end Gabbro.Core.Goal.M1.BigB
