module

public import Core.Lang.M0a.Proofs.Image.Sim.Expr
public import Core.Lang.M0a.Proofs.Run.Expr

/-
  An expression: its instructions leave its value in `rax`, and use only the private words from their first one on.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref

variable {I : Img} {T : Mid → Due → Pt → Prop} {u : Mid} {p q : Pt} {t : Nat} {R : Regs}

/-- The registers of an expression hold their numbers, in places before the `t`-th private word. -/
def Kept (p : Pt) (R : Regs) (t : Nat) (e : KExpr) : Prop :=
  ∀ r ∈ e.regs, (∀ i, cellOf r = .slot i → i < t) ∧ seat p r = R.num r

theorem Kept.frame {e : KExpr} (h : Kept p R t e) (hf : Frame I t p q) : Kept q R t e :=
  fun r hr => ⟨(h r hr).1, (hf.seat (h r hr).1).trans (h r hr).2⟩

theorem Kept.mono {e : KExpr} {t' : Nat} (h : Kept p R t e) (ht : t ≤ t') : Kept p R t' e :=
  fun r hr => ⟨fun i hi => Nat.lt_of_lt_of_le ((h r hr).1 i hi) ht, (h r hr).2⟩

/-- A register of the text into a free register. -/
theorem fetch_leads {g : S.GReg} {r v : Nat} (h : Fixed I p) (hr : Placed I r) (hg : scratch g = true)
    (hv : seat p r = v) (hv' : v < 2 ^ 64) (hc : I.code p.rip = some (getI g r, none))
    (hl : ∀ q, Frame I t p q → q.rip = p.rip + 1 → q.reg g = v → (∀ h, h ≠ g → q.reg h = p.reg h) →
      Leads I T u .no q) : Leads I T u .no p := by
  subst hv
  exact get_leads h hr hc (hl _ ((frame_set hg _).trans (.of (fun _ _ => rfl) rfl rfl)) rfl
    ((if_pos rfl).trans (word_small hv')) fun _ hh => if_neg hh)

/-- An expression of one instruction. -/
theorem leaf_leads (hR : ∀ r, R.num r < wordBound) {e : KExpr} {g : S.GReg} {i : S.SInstr} (hg : scratch g = true)
    (h : Fixed I p) (hk : Kept p R t e) (ht : t ≤ I.own) (hi : e.leafI g = some i) (hc : I.code p.rip = some (i, none))
    (hl : ∀ q, Frame I t p q → q.rip = p.rip + 1 → q.reg g = e.val R → (∀ h, h ≠ g → q.reg h = p.reg h) →
      Leads I T u .no q) : Leads I T u .no p := by
  cases e with
  | lit n =>
    cases hi
    exact num_leads hg hc fun q h1 h2 h3 h4 => hl q h1 h2 (h3.trans (word_word n)) h4
  | reg r =>
    cases hi
    obtain ⟨h1, h2⟩ := hk r List.mem_cons_self
    exact fetch_leads h (fun i hi => Nat.lt_of_lt_of_le (h1 i hi) ht) hg h2 (hR r) hc hl
  | bin => cases hi

/-- A word into the next private word. -/
theorem keep_leads {g : S.GReg} {v : Nat} (h : Fixed I p) (ht : t < I.own) (hv : p.reg g = v) (hv' : v < 2 ^ 64)
    (hc : I.code p.rip = some (.store (slotMem t) g, none))
    (hl : ∀ q, Frame I t p q → q.rip = p.rip + 1 → S.wordOf q.view (I.base + t) = v → Leads I T u .no q) :
    Leads I T u .no p := by
  subst hv
  refine .take (.go hc rfl (slot_reaches h ht) fun _ => ?_)
  show Leads I T u .no { p.next with view := S.Pending.apply ⟨p.addr (slotMem t), S.bytesOf (p.reg g)⟩ p.view }
  rw [slot_addr h ht]
  refine hl _ ⟨fun _ _ => rfl, fun l hl => S.wordOf_other fun he => ?_, rfl⟩ rfl (S.wordOf_store hv')
  subst he
  rw [h.first] at hl
  exact hl.elim (Nat.lt_irrefl _) (Nat.not_le.mpr (Nat.add_lt_add_left ht _))

/-- And back. -/
theorem back_leads {g : S.GReg} {v : Nat} (h : Fixed I p) (ht : t < I.own) (hg : scratch g = true)
    (hv : S.wordOf p.view (I.base + t) = v) (hv' : v < 2 ^ 64) (hc : I.code p.rip = some (.load g (slotMem t), none))
    (hl : ∀ q, Frame I t p q → q.rip = p.rip + 1 → q.reg g = v → (∀ h, h ≠ g → q.reg h = p.reg h) →
      Leads I T u .no q) : Leads I T u .no p := by
  subst hv
  refine .take (.go hc rfl (slot_reaches h ht) fun _ => ?_)
  show Leads I T u .no (p.set g (S.read64 p.view (p.addr (slotMem t)))).next
  rw [slot_addr h ht]
  exact hl _ ((frame_set hg _).trans (.of (fun _ _ => rfl) rfl rfl)) rfl ((if_pos rfl).trans (word_small hv'))
    fun _ hh => if_neg hh

theorem mayZero_word {e : KExpr} (h : e.mayZero = false) : e.val R ≠ 0 := by
  cases e with
  | lit n => exact ne_of_beq_false h
  | reg | bin => cases h

/-- The instructions of an expression. -/
theorem eval_leads (hR : ∀ r, R.num r < wordBound) : ∀ (e : KExpr) {t : Nat} {p : Pt}, Fixed I p → Kept p R t e →
    t + e.depth ≤ I.own → Stand I p.rip (plain (e.evalI t)) →
    (∀ q, Frame I t p q → q.rip = p.rip + (e.evalI t).length → q.reg .rax = e.val R → Leads I T u .no q) →
    Leads I T u .no p
  | .lit n, t, p, h, hk, ht, hc, hl =>
    leaf_leads hR rfl h hk ht (e := .lit n) rfl hc.1 fun q h1 h2 h3 _ => hl q h1 h2 h3
  | .reg r, t, p, h, hk, ht, hc, hl =>
    leaf_leads hR rfl h hk ht (e := .reg r) rfl hc.1 fun q h1 h2 h3 _ => hl q h1 h2 h3
  | .bin o a b, t, p, h, hk, ht, hc, hl => by
    rw [KExpr.depth] at ht
    have hka : Kept p R t a := fun r hr => hk r (List.mem_append_left _ hr)
    have hkb : Kept p R t b := fun r hr => hk r (List.mem_append_right _ hr)
    rw [KExpr.evalI] at hc hl
    obtain ⟨hc, h3⟩ := stand_plain.mp hc
    obtain ⟨h1, h2⟩ := stand_plain.mp hc
    refine eval_leads hR a h hka (by omega) h1 fun q hq h4 h5 => ?_
    have hf := h.frame hq
    -- both sides are there
    have last : ∀ s, Frame I t q s → s.rip = p.rip + (a.evalI t ++ (match b.leafI .rcx with
        | some i => [i]
        | none => .store (slotMem t) .rax :: b.evalI (t + 1) ++ [.movRR .rcx .rax, .load .rax (slotMem t)])).length →
        s.reg .rax = a.val R → s.reg .rcx = b.val R → Leads I T u .no s := fun s h6 h7 h8 h9 =>
      op_leads o b.mayZero h8 h9 (val_lt hR a) (val_lt hR b) (hf.frame h6).zero8 mayZero_word (by rw [h7]; exact h3)
        fun w h10 h11 h12 => hl w ((hq.trans h6).trans h10) (by
          rw [h11, h7, List.length_append (bs := opI o _)]
          exact Nat.add_assoc _ _ _) h12
    cases hb : b.leafI .rcx with
    | some i =>
      simp only [hb] at h2 last
      refine leaf_leads hR rfl hf (hkb.frame hq) (by omega) hb (by rw [h4]; exact h2.1) fun s h6 h7 h8 h9 =>
        last s h6 ?_ ((h9 .rax nofun).trans h5) h8
      rw [h7, h4, List.length_append, Nat.add_assoc]
      rfl
    | none =>
      simp only [hb] at h2 last
      obtain ⟨h2, h6⟩ := stand_plain.mp h2
      have hto : t < I.own := by omega
      refine keep_leads hf hto h5 (val_lt hR a) (by rw [h4]; exact h2.1) fun s h7 hrip hw => ?_
      rw [h4] at hrip
      refine eval_leads hR b (hf.frame h7) (((hkb.frame hq).frame h7).mono (Nat.le_succ t)) (by omega)
        (by rw [hrip]; exact h2.2) fun w h8 h9 h10 => ?_
      have hr : w.rip = p.rip + (a.evalI t).length + (.store (slotMem t) .rax :: b.evalI (t + 1)).length := by
        rw [h9, hrip, List.length_cons, Nat.add_assoc _ 1, Nat.add_comm 1]
      have hg := (hf.frame h7).frame h8
      refine copy_leads (t := t + 1) rfl (by rw [hr]; exact h6.1) fun x k0 r1 e1 _ => ?_
      have k1 := k0.mono (Nat.le_succ t)
      have h12 : S.wordOf x.view (I.base + t) = a.val R :=
        (k0.word _ (.inl (by rw [hg.first]; exact Nat.lt_succ_self _))).trans ((h8.word _
            (.inl (by rw [(hf.frame h7).first]; exact Nat.lt_succ_self _))).trans hw)
      refine back_leads (hg.frame k1) hto rfl h12 (val_lt hR a) (by rw [r1, hr]; exact h6.2.1) fun y k2 r2 e2 f2 => ?_
      refine last y (((h7.trans (h8.mono (Nat.le_succ t))).trans k1).trans k2) ?_ e2 ?_
      · rw [r2, r1, hr]
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_assoc, Nat.zero_add]
      · rw [f2 .rcx nofun, e1, h10]
        exact word_small (val_lt hR b)

end Gabbro.Core.Lang.M0a.OnS
