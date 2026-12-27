module

public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Script
public import Core.Lang.M0a.Proofs.NonVacuous.Steer.Text

/-
  On hardware without row 24 an undeclared party leads one thread to a load and another one, which it had started, to
  the allocation of the region the load reads. Nothing stands between the two steps, so the units of the first thread
  are not whole against the steps that make regions: the text does not refine the ideal machine.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

/-- The state with thread `k` as `t`. -/
def putAt (s : S.SState) (k : Nat) (t : S.Thread) : S.SState :=
  { s with threads := fun j => if j = k then some t else s.threads j }

/-- Two threads run in the state. -/
structure Abreast (s : S.SState) (t u : S.Thread) : Prop where
  first : s.threads 0 = some t
  second : s.threads 1 = some u
  runs : t.done = false ∧ u.done = false
  awake : t.blocked = false ∧ u.blocked = false
  empty : t.buf = [] ∧ u.buf = []
  quiet : s.stopping = []

section both

variable {img : S.SImage} {os : S.Os} {hw : S.SHw} {s : S.SState} {t u : S.Thread}

theorem Abreast.calm (B : Abreast s t u) (k : Nat) : k ∉ s.stopping.map Prod.fst := by
  rw [B.quiet]
  exact List.not_mem_nil

/-- An undeclared party sets the address and a register of a running thread. -/
theorem pull_at {k : Nat} (hk : s.threads k = some t) (hr : t.done = false) (hq : k ∉ s.stopping.map Prod.fst)
    (r : S.GReg) {v b : Nat} (hv : v < 2 ^ 64) (hh : hw.noUndeclaredAccess = false) {tr : S.STrace} {s' : S.SState}
    (h : S.SRun img os hw (putAt s k (pulled t r v b)) tr s') :
    S.SRun img os hw s ((s, .undRip k b) :: (putAt s k { t with rip := b }, .undSet k r v) :: tr) s' := by
  refine .cons (.undRip hh hk hr hq) (.cons ?_ h)
  have h1 := S.SStep.undSet (code := img.code) (os := os) (r := r) hh hv (s := putAt s k { t with rip := b }) (k := k)
    (if_pos rfl) hr hq
  have e : putAt s k (pulled t r v b) = ⟨fun j => if j = k then some (S.Thread.set { t with rip := b } r v)
      else (putAt s k { t with rip := b }).threads j, s.mem, s.durable, s.stale, s.starts, s.quot, s.flushing, s.mapped,
      s.offer, s.hist, s.stopping, s.aliases⟩ := by
    unfold putAt
    congr 1
    funext j
    dsimp only
    split <;> rfl
  rw [e]
  exact h1

theorem Abreast.left (B : Abreast s t u) (r : S.GReg) (v b : Nat) :
    Abreast (putAt s 0 (pulled t r v b)) (pulled t r v b) u :=
  ⟨rfl, B.second, B.runs, B.awake, B.empty, B.quiet⟩

theorem Abreast.right (B : Abreast s t u) (r : S.GReg) (v b : Nat) :
    Abreast (putAt s 1 (pulled u r v b)) t (pulled u r v b) :=
  ⟨B.first, rfl, B.runs, B.awake, B.empty, B.quiet⟩

theorem Abreast.on (B : Abreast s t u) : On s t t.rip :=
  ⟨B.first, B.runs.1, B.awake.1, rfl, B.quiet, by rw [B.empty.1]; exact Nat.zero_le _⟩

/-- The second thread executes an instruction that sets a register, whatever the first one did. -/
theorem Abreast.mark (B : Abreast s t u) (hl : hw.bufLimit = some 7) (t' : S.Thread) {a w : Nat}
    {d : S.GReg} (hr : u.rip = a) (hc : img.code a = some (.movRI d w)) (he : (S.SInstr.movRI d w).encodable = true) :
    ∃ s', S.SStep img.code os hw (putT s t') (.exec 1 a) s' := by
  subst hr
  refine ⟨_, .exec (k := 1) (s := putT s t') (show (putT s t').threads 1 = some u from B.second) B.runs.2 B.awake.2 hc
    he (.movRI d w) (fun _ => room_fits ?_ hl) nofun nofun (B.calm 1)⟩
  show u.buf.length ≤ 8
  rw [B.empty.2]
  exact Nat.zero_le _

end both

/-- After the call that starts it a second thread runs. -/
theorem On.both {p : String} {s : S.SState} {t : S.Thread} {a : Nat} {cr fa cp un re : Bool} (U : On s t a)
    (hn : t.reg .rax = 3) (hb : t.buf = []) (hs : ∀ j, s.threads (j + 1) = none) :
    ∃ t' u, Abreast (S.callState (textHost p) (someHw cr fa cp un re) s 0 t 1 []) t' u := by
  obtain ⟨u, h1, -, h2, h3, h4⟩ := U.second (p := p) (cr := cr) (fa := fa) (cp := cp) (un := un) (re := re) hn hs
  have e3 : (textHost p).exits (t.reg .rax) = false := by rw [hn]; rfl
  have e4 : s.stopped (textHost p) 0 t = none := by
    unfold S.SState.stopped
    rw [hn]
    rfl
  have e5 : ((textHost p).maps (t.reg .rax) t.args 1).isSome = false := by rw [hn]; rfl
  have e6 : ((textHost p).unmaps (t.reg .rax) t.args).isSome = false := by rw [hn]; rfl
  obtain ⟨t', h5, h6, h7, h8⟩ : ∃ t',
      (S.callState (textHost p) (someHw cr fa cp un re) s 0 t 1 []).threads 0 = some t' ∧ t'.done = false ∧
        t'.blocked = false ∧ t'.buf = [] := by
    unfold S.callState
    refine ⟨_, rfl, e3, rfl, ?_⟩
    dsimp only
    rw [e5, e6, hb]
    rfl
  refine ⟨t', u, h5, h1, ⟨h6, h2⟩, ⟨h7, h3⟩, ⟨h8, h4⟩, ?_⟩
  unfold S.callState
  dsimp only
  rw [e4]
  exact U.quiet

/-- An undeclared party has the text start a thread, and leads the two to a load and to an allocation. -/
theorem shaped {p : String} (T : Steered p) : ∃ (tr : S.STrace) (s₀ s₁ : S.SState) (t u : S.Thread),
    (S.Runs (stage.simage p) (textHost p) (someHw false false false true false) tr ∧ S.faultsIn tr = 0) ∧
      (tr[11]? = some (s₀, S.SEv.exec 0 34) ∧ s₀.threads 0 = some t ∧ t.reg .rbp = 0) ∧
      tr[12]? = some (s₁, S.SEv.exec 1 57) ∧ s₁.threads 1 = some u ∧ u.reg .rax = 0 ∧ u.reg .rdi = 8 := by
  have small : ∀ {n}, n ≤ 63 → n < 2 ^ 64 := small_word
  have U := (on_start (textHost p)).pulled .rdi 57 43
  have V := U.pulled .rax 3 43
  have hn : (pulled (pulled (first p) .rdi 57 43) .rax 3 43).reg .rax = 3 := Nat.mod_eq_of_lt (small (by omega))
  have hc : (stage.simage p).code 43 = some .syscall := (T.at_line rfl).1
  obtain ⟨t', u', B⟩ := V.both (p := p) (cr := false) (fa := false) (cp := false) (un := true) (re := false) hn rfl
    fun _ => rfl
  have B1 := B.left .rbp 0 34
  have B2 := B1.right .rdi 8 57
  have B3 := B2.right .rax 0 57
  have h1 := B3.on.ran (img := (stage.simage p)) (os := textHost p) (hw := someHw false false false true false) rfl
    (T.at_line (a := 34) rfl).1 rfl (.load _ _) rfl rfl
  obtain ⟨s', h2⟩ := B3.mark (img := (stage.simage p)) (os := textHost p)
    (hw := someHw false false false true false) rfl ((pulled t' .rbp 0 34).set .rdi _).next rfl
    (T.at_line (a := 57) rfl).1 rfl
  have R := (on_start (textHost p)).pull (img := stage.simage p) (os := textHost p)
    (hw := someHw false false false true false) .rdi (small (by omega)) rfl
    (U.pull .rax (small (by omega)) rfl (.cons (V.spawn hc hn rfl fun _ => rfl)
      (pull_at B.first B.runs.1 (B.calm 0) .rbp (small (by omega)) rfl
        (pull_at B1.second B1.runs.2 (B1.calm 1) .rdi (small (by omega)) rfl
          (pull_at B2.second B2.runs.2 (B2.calm 1) .rax (small (by omega)) rfl
            (.cons h1 (.cons h2 (.nil _))))))))
  exact ⟨_, _, _, _, _, ⟨runs_inner R rfl, rfl⟩, ⟨rfl, B3.first, Nat.mod_eq_of_lt (small (by omega))⟩, rfl, B3.second,
    Nat.mod_eq_of_lt (small (by omega)), Nat.mod_eq_of_lt (small (by omega))⟩

/-- The region a thread makes covers the word another one has just read. -/
theorem Steered.no_ideal {p : String} (T : Steered p) : WRefuted 10 := by
  refine .of_not (someHw false false false true false) T.well ?_ nofun fun h => ?_
  · refine some_ok stage T.rows ?_ _ _ _ _ _
    rw [show stage.srules.code p = _ from T.code]
    exact Nat.le_of_ble_eq_true rfl
  · obtain ⟨tr, s₀, s₁, t, u, ⟨hr, h0⟩, ⟨h1, h2, h3⟩, h4, h5, h6, h7⟩ := shaped T
    have c1 := T.at_line (a := 34) rfl
    have c2 := T.at_line (a := 57) rfl
    have ha := access_load h1 h2 c1.1 c1.2
    have ho := op_exec (img := stage.simage p) h4 h5
    rw [c2.2] at ho
    have ho : tr.op (stage.simage p) 12 = some (.alloc (u.reg .rax) (u.reg .rdi) _ _ _ _) := ho
    rw [h6, h7] at ho
    have hz : t.addr ⟨.rbp, 0⟩ = 0 := by
      unfold S.Thread.addr
      rw [h3]
      rfl
    have hv : S.SEv.visibleB (stage.simage p) (.exec 0 34) = false := by
      unfold S.SEv.visibleB
      dsimp only
      rw [c1.1, c1.2]
      rfl
    have ht : tr.thread 12 ≠ some 0 := by
      unfold S.STrace.thread
      rw [h4]
      exact nofun
    obtain ⟨m, _, _, h8, _⟩ := ((show S.RefinesIdealS _ _ _ from h) tr
      ⟨hr, fun k pt _ => by rw [h0]; exact Nat.zero_le _⟩).2 11 12 12 0 34 0 0 8 0 s₀ _ h1 hv ha (Nat.le_of_eq hz)
      (by show 0 < t.addr ⟨.rbp, 0⟩ + 8; rw [hz]; exact Nat.succ_pos 7) (.inl rfl) ⟨_, _, _, ho⟩ (Nat.le_refl 0)
      (Nat.succ_pos 7) ht
    omega

end Gabbro.Core.Lang.M0a
