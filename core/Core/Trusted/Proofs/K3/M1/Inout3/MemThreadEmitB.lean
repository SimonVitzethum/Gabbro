module

public import Core.Trusted.Proofs.K3.M1.Inout3.MemUpToHelpersB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The emitting step of the B thread classification for `p_mem` (assignment K3-W2b,
  extracted from `MemThreadB.lean`, revised in r3): the allocation (its failure
  excluded by the classification before `i`, the empty handle register and the
  past-allocation fact), the sequential store and load, and the send, each
  leaving the next instruction owed; the returned facts are the successor
  invariant, the allocation-before-access fact at the head event, and the
  classification of the head event.
-/

/-- Emitting step of the `p_mem` thread classification, at the head event. -/
theorem thread_mem_emit {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {x : Execution} {hw : Hw} {c : Ctx}
    {t t' : TCtl} {ins : Instr} {i : Nat} {e : Ev} {evs : List (Nat × Ev)} {dm w : Nat}
    (hown : t.owed = none) (hins : (M.code txt).instr t.pc = some ins)
    (hem : Emits x hw (fun ins' => hw.dur ins' w (t.view ins')) c i
      (t.atJoin (M.code txt).joinAt) ins e t')
    (hdm : x.DomainAt c i dm)
    (hc0 : c = 0) (hdur : x.durRegion = none)
    (hup : ∀ j ev, j < i → x.event j = some ev → BEventFormMem base ev)
    (ht : MemBInv base t) (ht2 : t.pc ≤ base + 1 → t.cap 1 = noHandle)
    (hpast : ∀ a b g owner d shp,
      x.event a = some (.alloc c b 512 g owner 0 .data 0 d (fun _ => some (0, 1)) shp) →
      a < i → (∀ k, x.event k = some .crash → k ≤ a ∨ i ≤ k) →
      t.cap 1 = ⟨b, g, true⟩)
    (hsince : ∀ b g, t.cap 1 = ⟨b, g, true⟩ → base + 2 ≤ t.pc → ∃ a owner d shp,
      x.event a = some (.alloc c b 512 g owner 0 .data 0 d (fun _ => some (0, 1)) shp) ∧
      a < i ∧ b + 512 ≤ 2 ^ 64 ∧
      ∀ k, x.event k = some .crash → k ≤ a ∨ i ≤ k)
    : MemBInv base { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
        hw.timingCell dm, w, false⟩ } ∧
      ({ t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
        hw.timingCell dm, w, false⟩ }.pc ≤ base + 1 →
        ({ t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
          hw.timingCell dm, w, false⟩ }).cap 1 = noHandle) ∧
      (∀ b g, ((∃ rf v d, e = .access ⟨b, g, true⟩ ⟨c, .read, b, .sc, v, rf, 1, 0, 0⟩
          none d) ∨
        (∃ d, e = .access ⟨b, g, true⟩ ⟨c, .write, b, .sc, 7, none, 1, 0, 0⟩ none d)) →
        ∃ a owner d shp, x.event a = some (.alloc c b 512 g owner 0 .data 0 d
          (fun _ => some (0, 1)) shp) ∧ a < i ∧ b + 512 ≤ 2 ^ 64 ∧
          ∀ k, x.event k = some .crash → k ≤ a ∨ i ≤ k) ∧
      AllowedBEvMem base c e := by
  obtain ⟨hlab, hrel, hcapLab, hmsgLab, hmsg, hctl, hcap, howed, hregp⟩ := ht
  obtain ⟨hpcbase, hreg0ge, hreg2le, hreg2ge, hreg3le, hreg4, hcapge, hreg3lt⟩ := hregp
  have hctlA : (t.atJoin (M.code txt).joinAt).ctl = [] := by
    simp only [TCtl.atJoin, hctl, List.filter_nil]
  have hctlLabA : (t.atJoin (M.code txt).joinAt).ctlLab = 0 := by
    simp only [TCtl.ctlLab, hctlA, List.foldl_nil]
  rcases howed with ⟨-, hpcDisj⟩ | ⟨p0, h0, hcorr⟩
  · obtain (⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ |
      ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩) := F.instrCases _ _ hins
    · cases hem
    · cases hem with
      | @alloc _ _ _ _ _ _ _ ba gen owner hdom hpos hpage hbound hdur hgen =>
        have hreg0A : (t.atJoin (M.code txt).joinAt).reg 0 = 512 := hreg0ge (by omega)
        have hlabA0 : (t.atJoin (M.code txt).joinAt).lab 0 = 0 := hlab 0 (by intro h; cases h)
        have hbound512 : ba + 512 ≤ 2 ^ 64 := by
          have hb2 : ba + (t.atJoin (M.code txt).joinAt).reg 0 ≤ 2 ^ 64 := hbound
          rwa [hreg0A] at hb2
        have hsucc : MemBInv base
            { { (t.atJoin (M.code txt).joinAt) with
                cap := fun r => if r = 1 then ⟨ba, gen, true⟩
                  else (t.atJoin (M.code txt).joinAt).cap r,
                capLab := fun r => if r = 1 then
                  joinLabel ((t.atJoin (M.code txt).joinAt).lab 0)
                    ((t.atJoin (M.code txt).joinAt).ctlLab)
                  else (t.atJoin (M.code txt).joinAt).capLab r,
                pc := (t.atJoin (M.code txt).joinAt).pc + 1 } with
              owed := some ⟨.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false,
                t.view (.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false),
                t.touchOf ({ (t.atJoin (M.code txt).joinAt) with
                  cap := fun r => if r = 1 then ⟨ba, gen, true⟩
                    else (t.atJoin (M.code txt).joinAt).cap r,
                  capLab := fun r => if r = 1 then
                    joinLabel ((t.atJoin (M.code txt).joinAt).lab 0)
                      ((t.atJoin (M.code txt).joinAt).ctlLab)
                    else (t.atJoin (M.code txt).joinAt).capLab r,
                  pc := (t.atJoin (M.code txt).joinAt).pc + 1 })
                  (.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false),
                hw.timingCell dm, w, false⟩ } := by
          refine ⟨hlab, hrel, ?_, hmsgLab, hmsg, hctlA, ?_,
            Or.inr ⟨_, rfl, Or.inr (Or.inl ⟨rfl, by
              show t.pc + 1 = base + 2
              omega⟩)⟩, ?_, ?_, ?_, ?_, ?_, hreg4, ?_, ?_⟩
          · intro r
            show (if r = 1 then joinLabel ((t.atJoin (M.code txt).joinAt).lab 0)
                ((t.atJoin (M.code txt).joinAt).ctlLab)
              else (t.atJoin (M.code txt).joinAt).capLab r) = 0
            by_cases hr1 : r = 1
            · subst hr1
              rw [if_pos rfl, hlabA0, hctlLabA]
              simp only [joinLabel_zero_zero]
            · rw [if_neg hr1]
              exact hcapLab r
          · intro r hr
            show (if r = 1 then ⟨ba, gen, true⟩
              else (t.atJoin (M.code txt).joinAt).cap r) = noHandle
            rw [if_neg hr]
            exact hcap r hr
          · intro hbad
            exfalso
            have h1 : t.pc + 1 = base := hbad
            rw [hpc] at h1
            omega
          · intro _
            exact hreg0A
          · intro _
            exact hreg2le (Or.inr (Or.inl hpc))
          · intro hle
            exfalso
            have h1 : base + 3 ≤ t.pc + 1 := hle
            omega
          · intro _
            exact hreg3le (by omega)
          · intro _
            refine ⟨ba, gen, ?_, hbound512⟩
            show (if 1 = 1 then ⟨ba, gen, true⟩
              else (t.atJoin (M.code txt).joinAt).cap 1) = ⟨ba, gen, true⟩
            rw [if_pos rfl]
          · intro hbad
            exfalso
            rcases hbad with hbad | hbad | hbad
            · have h1 : t.pc + 1 = base + 6 := hbad
              rw [hpc] at h1
              omega
            · have h1 : t.pc + 1 = base + 7 := hbad
              rw [hpc] at h1
              omega
            · have h1 : t.pc + 1 = base + 8 := hbad
              rw [hpc] at h1
              omega
        refine ⟨hsucc, ?_, ?_, ?_⟩
        · intro hle
          exfalso
          have h1 : t.pc + 1 ≤ base + 1 := hle
          omega
        · intro b2 g2 hform
          rcases hform with ⟨rf, v, d, heq⟩ | ⟨d, heq⟩ <;> cases heq
        · refine Or.inl ⟨ba, gen, owner,
            hw.dur (.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false) w
              (t.view (.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false)),
            joinLabel ((t.atJoin (M.code txt).joinAt).lab 0)
              ((t.atJoin (M.code txt).joinAt).ctlLab),
            by simp only [hreg0A, cellKindOf, CellKind.withExec], hbound512⟩
      | @allocFail _ _ _ _ _ _ _ hfail =>
        exfalso
        have hreg0A : (t.atJoin (M.code txt).joinAt).reg 0 = 512 := hreg0ge (by omega)
        rw [hreg0A] at hfail
        rcases hfail with h0 | hfail
        · omega
        · exact mem_allocFail_absurd hdur hc0 hfail hup (by
            intro b g owner d a ha hai hnc
            have hcap : t.cap 1 = ⟨b, g, true⟩ := hpast a b g owner d ha hai (fun k hk => by
              by_cases hka : k ≤ a
              · exact Or.inl hka
              · by_cases hik : i ≤ k
                · exact Or.inr hik
                · exfalso
                  exact hnc k (by omega) (by omega) hk)
            have hno : t.cap 1 = noHandle := ht2 (by omega)
            rw [hcap] at hno
            have h3 : (true : Bool) = false := congrArg Handle.write hno
            cases h3)
    · cases hem
    · cases hem
    · cases hem with
      | @store _ _ _ _ _ _ _ _ hA =>
        have hreg2A : (t.atJoin (M.code txt).joinAt).reg 2 = 7 := hreg2ge (by omega)
        have hreg4A : (t.atJoin (M.code txt).joinAt).reg 4 = 0 := hreg4
        obtain ⟨b, g, hcap1, hbound⟩ := hcapge (by omega)
        have hcap1A : (t.atJoin (M.code txt).joinAt).cap 1 = ⟨b, g, true⟩ := hcap1
        have haddr : (t.atJoin (M.code txt).joinAt).addr 1 4 = b := by
          show wrapLoc (((t.atJoin (M.code txt).joinAt).cap 1).base +
            (t.atJoin (M.code txt).joinAt).reg 4) = b
          rw [hcap1A, hreg4A]
          show (b + 0) % 2 ^ 64 = b
          rw [Nat.add_zero]
          exact Nat.mod_eq_of_lt
            (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (show (0 : Nat) < 512 by omega))
              hbound)
        have hlabEq : joinLabel (joinLabel ((t.atJoin (M.code txt).joinAt).lab 2)
            ((t.atJoin (M.code txt).joinAt).lab 4))
            (joinLabel ((t.atJoin (M.code txt).joinAt).capLab 1)
              ((t.atJoin (M.code txt).joinAt).ctlLab)) = 0 := by
          have hlab2 : (t.atJoin (M.code txt).joinAt).lab 2 = 0 := hlab 2 (by intro h; cases h)
          have hlab4 : (t.atJoin (M.code txt).joinAt).lab 4 = 0 := hlab 4 (by intro h; cases h)
          have hcapLabA : (t.atJoin (M.code txt).joinAt).capLab 1 = 0 := hcapLab 1
          rw [hlab2, hlab4, hcapLabA, hctlLabA]
          simp only [joinLabel_zero_zero]
        have hai : _ = none := hA
        have hsucc : MemBInv base
            { ((t.atJoin (M.code txt).joinAt).next) with
              owed := some ⟨.store 1 4 2 .sc 0 1 none, t.view (.store 1 4 2 .sc 0 1 none),
                t.touchOf ((t.atJoin (M.code txt).joinAt).next)
                  (.store 1 4 2 .sc 0 1 none), hw.timingCell dm, w, false⟩ } := by
          refine ⟨hlab, hrel, hcapLab, hmsgLab, hmsg, hctlA, hcap,
            Or.inr ⟨_, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by
              show t.pc + 1 = base + 5
              omega⟩))))⟩, ?_, ?_, ?_, ?_, ?_, hreg4, ?_, ?_⟩
          · intro hbad
            exfalso
            have h1 : t.pc + 1 = base := hbad
            rw [hpc] at h1
            omega
          · intro _
            exact hreg0ge (by omega)
          · intro hbad
            exfalso
            rcases hbad with hbad | hbad | hbad
            · have h1 : t.pc + 1 = base := hbad
              rw [hpc] at h1
              omega
            · have h1 : t.pc + 1 = base + 1 := hbad
              rw [hpc] at h1
              omega
            · have h1 : t.pc + 1 = base + 2 := hbad
              rw [hpc] at h1
              omega
          · intro _
            exact hreg2A
          · intro _
            exact hreg3le (by omega)
          · intro _
            exact ⟨b, g, hcap1, hbound⟩
          · intro hbad
            exfalso
            rcases hbad with hbad | hbad | hbad
            · have h1 : t.pc + 1 = base + 6 := hbad
              rw [hpc] at h1
              omega
            · have h1 : t.pc + 1 = base + 7 := hbad
              rw [hpc] at h1
              omega
            · have h1 : t.pc + 1 = base + 8 := hbad
              rw [hpc] at h1
              omega
        refine ⟨hsucc, ?_, ?_, ?_⟩
        · intro hle
          exfalso
          have h1 : t.pc + 1 ≤ base + 1 := hle
          omega
        · intro b2 g2 hform
          rcases hform with ⟨rf, v, d, heq⟩ | ⟨d, heq⟩
          · have hkind : AccessKind.write = .read :=
              congrArg (fun ev : Ev => match ev with
                | .access _ e _ _ => e.kind | _ => .read) heq
            cases hkind
          · have hcap1eq : (t.atJoin (M.code txt).joinAt).cap 1 = ⟨b2, g2, true⟩ := by
              have heq2 : _ = Ev.access ⟨b2, g2, true⟩ ⟨c, .write, b2, .sc, 7, none, 1, 0, 0⟩
                  none d := heq
              have h2 := congrArg (fun ev : Ev => match ev with
                | .access h _ _ _ => h | _ => (⟨0, 0, false⟩ : Handle)) heq2
              exact h2
            have hcap1t : t.cap 1 = ⟨b2, g2, true⟩ := hcap1eq
            exact hsince b2 g2 hcap1t (by omega)
        · exact Or.inr (Or.inl ⟨b, g, _, by rw [hcap1A, haddr, hreg2A, hlabEq, hai]⟩)
    · cases hem with
      | @load _ _ _ _ _ _ _ v lb hRead _ _ =>
        have hreg4A : (t.atJoin (M.code txt).joinAt).reg 4 = 0 := hreg4
        obtain ⟨b, g, hcap1, hbound⟩ := hcapge (by omega)
        have hcap1A : (t.atJoin (M.code txt).joinAt).cap 1 = ⟨b, g, true⟩ := hcap1
        have haddr : (t.atJoin (M.code txt).joinAt).addr 1 4 = b := by
          show wrapLoc (((t.atJoin (M.code txt).joinAt).cap 1).base +
            (t.atJoin (M.code txt).joinAt).reg 4) = b
          rw [hcap1A, hreg4A]
          show (b + 0) % 2 ^ 64 = b
          rw [Nat.add_zero]
          exact Nat.mod_eq_of_lt
            (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (show (0 : Nat) < 512 by omega))
              hbound)
        have hsucc : MemBInv base
            { (((t.atJoin (M.code txt).joinAt).put 3 v
                (joinLabel (joinLabel lb ((t.atJoin (M.code txt).joinAt).lab 4))
                  (joinLabel ((t.atJoin (M.code txt).joinAt).capLab 1)
                    ((t.atJoin (M.code txt).joinAt).ctlLab)))).next) with
              owed := some ⟨.load 3 1 4 .sc 0 1, t.view (.load 3 1 4 .sc 0 1),
                t.touchOf (((t.atJoin (M.code txt).joinAt).put 3 v
                  (joinLabel (joinLabel lb ((t.atJoin (M.code txt).joinAt).lab 4))
                    (joinLabel ((t.atJoin (M.code txt).joinAt).capLab 1)
                      ((t.atJoin (M.code txt).joinAt).ctlLab)))).next)
                  (.load 3 1 4 .sc 0 1), hw.timingCell dm, w, false⟩ } := by
          refine ⟨?_, ?_, hcapLab, hmsgLab, hmsg, hctlA, hcap,
            Or.inr ⟨_, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by
              show t.pc + 1 = base + 6
              omega⟩)))))⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro r hr
            show (if r = 3 then joinLabel (joinLabel lb
                ((t.atJoin (M.code txt).joinAt).lab 4))
                (joinLabel ((t.atJoin (M.code txt).joinAt).capLab 1)
                  ((t.atJoin (M.code txt).joinAt).ctlLab))
              else (t.atJoin (M.code txt).joinAt).lab r) = 0
            rw [if_neg hr]
            exact hlab r hr
          · intro r
            show (if r = 3 then false
              else (t.atJoin (M.code txt).joinAt).rel r) = false
            by_cases hr3 : r = 3
            · subst hr3
              rw [if_pos rfl]
            · rw [if_neg hr3]
              exact hrel r
          · intro hbad
            exfalso
            have h1 : t.pc + 1 = base := hbad
            rw [hpc] at h1
            omega
          · intro _
            show (if 0 = 3 then v % 2 ^ 64
              else (t.atJoin (M.code txt).joinAt).reg 0) = 512
            rw [if_neg (by omega)]
            exact hreg0ge (by omega)
          · intro hbad
            exfalso
            rcases hbad with hbad | hbad | hbad
            · have h1 : t.pc + 1 = base := hbad
              rw [hpc] at h1
              omega
            · have h1 : t.pc + 1 = base + 1 := hbad
              rw [hpc] at h1
              omega
            · have h1 : t.pc + 1 = base + 2 := hbad
              rw [hpc] at h1
              omega
          · intro _
            show (if 2 = 3 then v % 2 ^ 64
              else (t.atJoin (M.code txt).joinAt).reg 2) = 7
            rw [if_neg (by omega)]
            exact hreg2ge (by omega)
          · intro hle
            exfalso
            have h1 : t.pc + 1 ≤ base + 5 := hle
            omega
          · show (if 4 = 3 then v % 2 ^ 64
              else (t.atJoin (M.code txt).joinAt).reg 4) = 0
            rw [if_neg (by omega)]
            exact hreg4
          · intro _
            exact ⟨b, g, hcap1, hbound⟩
          · intro _
            show (if 3 = 3 then v % 2 ^ 64
              else (t.atJoin (M.code txt).joinAt).reg 3) < 2 ^ 64
            rw [if_pos rfl]
            exact Nat.mod_lt _ (pow_pos (show (0 : Nat) < 2 by omega) 64)
        refine ⟨hsucc, ?_, ?_, ?_⟩
        · intro hle
          exfalso
          have h1 : t.pc + 1 ≤ base + 1 := hle
          omega
        · intro b2 g2 hform
          rcases hform with ⟨rf, v, d, heq⟩ | ⟨d, heq⟩
          · have hcap1eq : (t.atJoin (M.code txt).joinAt).cap 1 = ⟨b2, g2, true⟩ := by
              have heq2 : _ = Ev.access ⟨b2, g2, true⟩ ⟨c, .read, b2, .sc, v, rf, 1, 0, 0⟩
                  none d := heq
              have h2 := congrArg (fun ev : Ev => match ev with
                | .access h _ _ _ => h | _ => (⟨0, 0, false⟩ : Handle)) heq2
              exact h2
            have hcap1t : t.cap 1 = ⟨b2, g2, true⟩ := hcap1eq
            exact hsince b2 g2 hcap1t (by omega)
          · have hkind : AccessKind.read = .write :=
              congrArg (fun ev : Ev => match ev with
                | .access _ e _ _ => e.kind | _ => .read) heq
            cases hkind
        · exact Or.inr (Or.inr (Or.inl ⟨b, g, _, _, _, by rw [hcap1A, haddr]⟩))
    · cases hem
    · cases hem with
      | @send _ _ _ _ _ _ _ hA =>
        have hreg0A : (t.atJoin (M.code txt).joinAt).reg 0 = 512 := hreg0ge (by omega)
        have hlabA0 : (t.atJoin (M.code txt).joinAt).lab 0 = 0 := hlab 0 (by intro h; cases h)
        have hrelA0 : (t.atJoin (M.code txt).joinAt).rel 0 = false := hrel 0
        have hai : _ = none := hA
        have hsucc : MemBInv base
            { ((t.atJoin (M.code txt).joinAt).next) with
              owed := some ⟨.send 0 0 0 0 false none,
                t.view (.send 0 0 0 0 false none),
                t.touchOf ((t.atJoin (M.code txt).joinAt).next)
                  (.send 0 0 0 0 false none), hw.timingCell dm, w, false⟩ } := by
          refine ⟨hlab, hrel, hcapLab, hmsgLab, hmsg, hctlA, hcap,
            Or.inr ⟨_, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨rfl, by
                show t.pc + 1 = base + 8
                omega⟩)))))))⟩, ?_, ?_, ?_, ?_, ?_, hreg4, ?_, ?_⟩
          · intro hbad
            exfalso
            have h1 : t.pc + 1 = base := hbad
            rw [hpc] at h1
            omega
          · intro _
            exact hreg0A
          · intro hbad
            exfalso
            rcases hbad with hbad | hbad | hbad
            · have h1 : t.pc + 1 = base := hbad
              rw [hpc] at h1
              omega
            · have h1 : t.pc + 1 = base + 1 := hbad
              rw [hpc] at h1
              omega
            · have h1 : t.pc + 1 = base + 2 := hbad
              rw [hpc] at h1
              omega
          · intro _
            exact hreg2ge (by omega)
          · intro hle
            exfalso
            have h1 : t.pc + 1 ≤ base + 5 := hle
            omega
          · intro _
            exact hcapge (by omega)
          · intro _
            exact hreg3lt (Or.inr (Or.inl (by omega)))
        refine ⟨hsucc, ?_, ?_, ?_⟩
        · intro hle
          exfalso
          have h1 : t.pc + 1 ≤ base + 1 := hle
          omega
        · intro b2 g2 hform
          rcases hform with ⟨rf, v, d, heq⟩ | ⟨d, heq⟩ <;> cases heq
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
          simp only [hreg0A, hlabA0, hrelA0, hctlLabA, hai, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, joinLabel_zero_zero]
    · cases hem
  · rw [h0] at hown
    cases hown

end Gabbro.Core.Goal.M1.Inout
