module

public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Script

/-
  A fault sets the byte zero of memory, and faults of the processor lead the small text to a message that sends it. No
  run without a fault of memory sends it: the text stores nothing, so its memory stays zero. This rests on faults of the
  processor, which row 7 excludes.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

/-- Where memory is zero, a message sends zeros. -/
theorem Zeroed.sends {img : S.SImage} {s : S.SState} (B : Zeroed s) {k n : Nat} {args : List Nat} :
    ∀ b ∈ S.sentBytes img s k n args, b = 0 := by
  intro b hb
  unfold S.sentBytes at hb
  split at hb
  · rename_i t a l h1 h2
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hb
    unfold S.Thread.view
    rw [B.buf k t h1]
    exact B.mem _
  · cases hb

/-- A trace without a counted fault has none. -/
theorem no_fault {tr : S.STrace} (h : S.faultsIn tr = 0) : ∀ q ∈ tr, ∀ a v, q.2 ≠ .fault a v := by
  intro q hq a v e
  exact List.eq_nil_iff_forall_not_mem.mp (List.length_eq_zero_iff.mp h) (a / 8)
    (List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨q, hq, by rw [e]⟩))

/-- A message of context `c` shows in what it exchanged. -/
theorem sent_mem {img : S.SImage} {tr : S.STrace} {i k n r c : Nat} {s : S.SState} {t : S.Thread} {args : List Nat}
    {ps : List S.Pending} {o : Nat × Nat × Nat} (h : tr[i]? = some (s, .call k n args r ps)) (ht : s.threads k = some t)
    (hc : img.decl.ctxOf t.entry = some c) (ho : img.io.output n args = some o) :
    (true, o.1, o.2.1, o.2.2, S.sentBytes img s k n args) ∈ S.exchanges img tr c := by
  refine List.mem_filterMap.mpr ⟨i, List.mem_range.mpr (List.getElem?_eq_some_iff.mp h).1, ?_⟩
  rw [h]
  dsimp only
  rw [if_pos (by rw [ht]; exact hc), ho]

theorem sent_of {img : S.SImage} {tr : S.STrace} {c ch q v : Nat} {l : List Nat}
    (h : (true, ch, q, v, l) ∈ S.exchanges img tr c) : ∃ x ∈ tr, ∃ k n args, l = S.sentBytes img x.1 k n args := by
  obtain ⟨i, -, h⟩ := List.mem_filterMap.mp h
  split at h
  · rename_i h1
    split at h
    · split at h <;> cases h
      exact ⟨_, List.mem_of_getElem? h1, _, _, _, rfl⟩
    · cases h
  · cases h

/-- The state after the fault. -/
def struck (p : String) : S.SState :=
  { S.SState.start (textHost p) with
    mem := S.setByte (S.SState.start (textHost p)).mem 0 1,
    durable := if (textHost p).persistent 0 then S.setByte (S.SState.start (textHost p)).durable 0 1
      else (S.SState.start (textHost p)).durable,
    stale := (none, 0, S.read64 (S.SState.start (textHost p)).mem 0, []) :: (S.SState.start (textHost p)).stale }

namespace Spins

variable {p : String} (T : Spins p)

include T

/-- The thread at the call that sends one byte. -/
def teller (p : String) : S.Thread := jumped ((first p).set .r8 1) .rax 1 27

theorem tells : ∃ r ps, S.RunsWithin (stage.simage p) (textHost p) (someHw false true true false false)
    [(S.SState.start (textHost p), .fault 0 1), (struck p, .glitch 0 .r8 1),
      (putT (struck p) ((first p).set .r8 1), .glitchPc 0 .rax 1 27 flat),
      (putT (putT (struck p) ((first p).set .r8 1)) (teller p), .call 0 1 (teller p).args r ps)] := by
  have h1 : 1 < 2 ^ 64 := small_word (Nat.le_of_ble_eq_true rfl)
  have h27 : 27 < 2 ^ 64 := small_word (Nat.le_of_ble_eq_true rfl)
  have U : On (struck p) (first p) 0 := ⟨rfl, rfl, rfl, rfl, rfl, Nat.zero_le _⟩
  have U1 := U.turned .r8 1
  obtain ⟨r, ps, h⟩ := (U1.jumped .rax 1 27).call (cr := false) (fa := true) (cp := true) (un := false) (re := false)
    T.call (n := 1) (Nat.mod_eq_of_lt h1) (by omega) (by omega) (by omega) (by omega)
  refine ⟨r, ps, runs_inner (.cons (.fault (.inl rfl) (Nat.le_of_ble_eq_true rfl)) (.cons (U.turn .r8 h1)
    (.cons (U1.jump .rax h1 h27) (.cons h (.nil _))))) rfl, fun k pt h => ?_⟩
  rw [T.envelope] at h
  cases h
  exact Nat.le_refl 1

/-- What it sends holds the byte the fault wrote. -/
theorem told_all : ∃ tr, S.RunsWithin (stage.simage p) (textHost p) (someHw false true true false false) tr ∧
    (∀ q a v, S.SEv.outside q a v ∉ S.envMasked tr) ∧
    ∃ ch q v l, (true, ch, q, v, l) ∈ S.exchanges (stage.simage p) tr 0 ∧ 1 ∈ l := by
  obtain ⟨r, ps, h⟩ := T.tells
  refine ⟨_, h, fun q a v h => ?_, _, _, _, _,
    sent_mem (c := 0) (i := 3) rfl rfl T.starts (image_output p (teller p).args), ?_⟩
  · rcases List.mem_cons.mp h with h | h
    · cases h
    · cases List.mem_singleton.mp h
  · unfold S.sentBytes
    rw [image_reads]
    exact .head _

/-- Without a fault of memory and without a party it sends zeros. -/
theorem sends_zero {hw : S.SHw} (hu : hw.noUndeclaredAccess = true) (hn : hw.noRestore = true) {tr : S.STrace}
    (hr : S.Runs (stage.simage p) (textHost p) hw tr) (h0 : S.faultsIn tr = 0)
    (h1 : ∀ q a v, S.SEv.outside q a v ∉ S.envMasked tr) {c ch q v : Nat} {l : List Nat}
    (h : (true, ch, q, v, l) ∈ S.exchanges (stage.simage p) tr c) : ∀ b ∈ l, b = 0 := by
  obtain ⟨x, hx, k, n, args, rfl⟩ := sent_of h
  obtain ⟨s', hs⟩ := hr.1
  refine (zeroed_run T.stores_nothing T.keeps_nothing hs T.starts_zero (fun q hq => ?_) x hx).sends
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hq
  obtain ⟨s, e⟩ := q
  obtain ⟨s'', hx⟩ := step_of hs j s e hj
  cases hx with
  | fault => exact (no_fault h0 _ hq _ _ rfl).elim
  | undWrite h =>
    rw [hu] at h
    cases h
  | restore h =>
    rw [hn] at h
    cases h
  | outside => exact (h1 _ _ _ (List.mem_filterMap.mpr ⟨_, hq, rfl⟩)).elim
  | _ => exact trivial

/-- No run without a fault of memory sends what the fault wrote. -/
theorem no_mask : WRefuted 12 := by
  refine T.refuted false true true false false nofun fun h => ?_
  obtain ⟨tr, hr, h1, ch, q, v, l, h2, h3⟩ := T.told_all
  obtain ⟨tr', h4, h5, h6, h7⟩ := (show S.FaultsMasked _ _ _ from h).2 1 none T.envelope _ hr.1 (hr.2 1 none T.envelope)
  have h6 : S.envMasked tr' = S.envMasked tr := h6
  have h7 : S.exchanges (stage.simage p) tr 0 = S.exchanges (stage.simage p) tr' 0 := h7 0
  rw [← h6] at h1
  rw [h7] at h2
  cases T.sends_zero rfl rfl h4 h5 h1 h2 1 h3

end Spins

end Gabbro.Core.Lang.M0a
