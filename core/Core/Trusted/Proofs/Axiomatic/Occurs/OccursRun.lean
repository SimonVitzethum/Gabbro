module

public import Core.Trusted.Axiomatic
import Mathlib.Tactic.IntervalCases

/-
  The witness run for `EveryEventOccurs`: one sequential run of machine B that contains every kind of
  event. All allocations have pairwise disjoint extents of size one, every handle use follows its
  allocation in the same context, synchronisation edges go forward in the list, and the crash is first
  so no write happens before it. This file fixes the run and proves that every list position holds a
  unique, fully concrete event; well-formedness and consistency follow in later modules.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The handle used for the plain read and the persist. -/
def occursH0 : Handle := ⟨100, 0, true, 0⟩

/-- The handle that is granted away. -/
def occursH1 : Handle := ⟨116, 0, true, 0⟩

/-- The handle that is quarantined. -/
def occursHq : Handle := ⟨132, 0, true, 0⟩

/-- The handle that is freed. -/
def occursHf : Handle := ⟨148, 0, true, 0⟩

/-- The handle that is revoked. -/
def occursHr : Handle := ⟨164, 0, true, 0⟩

/-- The handle that is erased. -/
def occursHe : Handle := ⟨180, 0, true, 0⟩

/-- The handle that is taken back. -/
def occursHtb : Handle := ⟨196, 0, true, 0⟩

/-- The handle whose rights shrink. -/
def occursHp : Handle := ⟨212, 0, true, 0⟩

/-- The key handle for the cryptographic operation and the wrap. -/
def occursHkey : Handle := ⟨300, 0, true, 0⟩

/-- The device handle for the phase change. -/
def occursHdev : Handle := ⟨500, 0, true, 0⟩

/-- The single read of the witness run. -/
def occursRead : Event := ⟨0, .read, 100, .na, 0, none⟩

/-- The witness event list: index 0 is the crash, 1-10 the allocations, then one event of every
    remaining kind that needs no further setup. -/
def occursEvs : List Ev :=
  [.crash,
    .alloc 0 100 1 0 0 0 .data 0 0,
    .alloc 0 116 1 0 0 0 .data 0 0,
    .alloc 0 132 1 0 0 0 .data 0 0,
    .alloc 0 148 1 0 0 0 .data 0 0,
    .alloc 0 164 1 0 0 0 .data 0 0,
    .alloc 0 180 1 0 0 0 .data 0 0,
    .alloc 0 196 1 0 0 0 .data 0 0,
    .alloc 0 212 1 0 0 0 .data 0 0,
    .alloc 0 300 1 0 0 0 .key 5 0,
    .alloc 0 500 1 0 0 0 .device 0 0,
    .access occursH0 occursRead none 0,
    .persist 0 occursH0,
    .erase 0 occursHe,
    .grant 0 3 occursH1 none,
    .wrap 0 occursHkey 100,
    .crypto 0 occursHkey none 5 none 0,
    .devicePhase 0 500 1,
    .protect 0 occursHp 0,
    .quarantine 0 occursHq,
    .free 0 occursHf 0,
    .revoke 0 occursHr,
    .takeBack 0 occursHtb,
    .send 0 ⟨0, 0, 0⟩ 0 false none,
    .ask 0 11,
    .spawn 0 1 7,
    .recv 1 ⟨11, 0, 0⟩,
    .endCtx 2,
    .join 0 2,
    .endCtx 99,
    .switchDomain 0 1,
    .clockRead 0 0,
    .lockAcquire 0 0 5,
    .lockRelease 0 0,
    .ctEq 0 100 100 0,
    .barrier 5 7 0,
    .declare 0 3,
    .jump 0 3,
    .fence 0 .na,
    .suspend 6,
    .resume 6 0,
    .stopCore 6 0,
    .arrive 5 7 1]

/-- The barrier groups of the witness run: only group 7 is used, by context 5 alone. -/
def occursMembers : Nat → List Ctx := fun g => if g = 7 then [5] else []

/-- The witness run: the event list read as an event graph. -/
def occursX : Execution := Execution.ofList occursEvs (fun _ => 0) occursMembers

theorem occursLen : occursEvs.length = 43 := rfl

theorem occursMembers7 : occursMembers 7 = [5] := rfl

theorem occursMembersOther : ∀ g, g ≠ 7 → occursMembers g = [] := fun g hg => if_neg hg

/-- Every event of the list lies below its length. -/
theorem occursEvLt : ∀ i e, occursEvs[i]? = some e → i < 43 := by
  intro i e h
  have hb : i < occursEvs.length := by
    by_contra hc
    have hle : occursEvs.length ≤ i := by omega
    have hn : occursEvs[i]? = none := List.getElem?_eq_none_iff.mpr hle
    rw [h] at hn
    cases hn
  have hb2 : i < 43 := by rw [← occursLen]; exact hb
  exact hb2

theorem uniqCrash : ∀ i, occursEvs[i]? = some .crash → i = 0 := by
  intro i h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> rfl

theorem allocCases : ∀ i c b s g o l k p d,
    occursEvs[i]? = some (.alloc c b s g o l k p d) →
    c = 0 ∧ s = 1 ∧ g = 0 ∧ o = 0 ∧ l = 0 ∧ d = 0 ∧
    ((i = 1 ∧ b = 100 ∧ k = .data ∧ p = 0) ∨ (i = 2 ∧ b = 116 ∧ k = .data ∧ p = 0) ∨
      (i = 3 ∧ b = 132 ∧ k = .data ∧ p = 0) ∨ (i = 4 ∧ b = 148 ∧ k = .data ∧ p = 0) ∨
      (i = 5 ∧ b = 164 ∧ k = .data ∧ p = 0) ∨ (i = 6 ∧ b = 180 ∧ k = .data ∧ p = 0) ∨
      (i = 7 ∧ b = 196 ∧ k = .data ∧ p = 0) ∨ (i = 8 ∧ b = 212 ∧ k = .data ∧ p = 0) ∨
      (i = 9 ∧ b = 300 ∧ k = .key ∧ p = 5) ∨ (i = 10 ∧ b = 500 ∧ k = .device ∧ p = 0)) := by
  intro i c b s g o l k p d h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))))⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))))⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))))))⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))))))⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, rfl, rfl, rfl⟩)))))))))⟩

theorem uniqAccess : ∀ i h e a d, occursEvs[i]? = some (.access h e a d) →
    i = 11 ∧ h = occursH0 ∧ e = occursRead ∧ a = none ∧ d = 0 := by
  intro i h e a d h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem uniqPersist : ∀ i c h, occursEvs[i]? = some (.persist c h) → i = 12 ∧ c = 0 ∧ h = occursH0 := by
  intro i c h h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> exact ⟨rfl, rfl, rfl⟩

theorem uniqErase : ∀ i c h, occursEvs[i]? = some (.erase c h) → i = 13 ∧ c = 0 ∧ h = occursHe := by
  intro i c h h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> exact ⟨rfl, rfl, rfl⟩

theorem uniqGrant : ∀ i c d h a, occursEvs[i]? = some (.grant c d h a) →
    i = 14 ∧ c = 0 ∧ d = 3 ∧ h = occursH1 ∧ a = none := by
  intro i c d h a h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem uniqWrap : ∀ i c key dest, occursEvs[i]? = some (.wrap c key dest) →
    i = 15 ∧ c = 0 ∧ key = occursHkey ∧ dest = 100 := by
  intro i c key dest h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem uniqCrypto : ∀ i c key nonce purpose algo d,
    occursEvs[i]? = some (.crypto c key nonce purpose algo d) →
    i = 16 ∧ c = 0 ∧ key = occursHkey ∧ nonce = none ∧ purpose = 5 ∧ algo = none ∧ d = 0 := by
  intro i c key nonce purpose algo d h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem uniqDevicePhase : ∀ i c dev phase, occursEvs[i]? = some (.devicePhase c dev phase) →
    i = 17 ∧ c = 0 ∧ dev = 500 ∧ phase = 1 := by
  intro i c dev phase h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem uniqProtect : ∀ i c h r, occursEvs[i]? = some (.protect c h r) →
    i = 18 ∧ c = 0 ∧ h = occursHp ∧ r = 0 := by
  intro i c h r h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem uniqQuarantine : ∀ i c h, occursEvs[i]? = some (.quarantine c h) →
    i = 19 ∧ c = 0 ∧ h = occursHq := by
  intro i c h h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> exact ⟨rfl, rfl, rfl⟩

theorem uniqFree : ∀ i c h d, occursEvs[i]? = some (.free c h d) →
    i = 20 ∧ c = 0 ∧ h = occursHf ∧ d = 0 := by
  intro i c h d h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem uniqRevoke : ∀ i c h, occursEvs[i]? = some (.revoke c h) → i = 21 ∧ c = 0 ∧ h = occursHr := by
  intro i c h h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> exact ⟨rfl, rfl, rfl⟩

theorem uniqTakeBack : ∀ i c h, occursEvs[i]? = some (.takeBack c h) →
    i = 22 ∧ c = 0 ∧ h = occursHtb := by
  intro i c h h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> exact ⟨rfl, rfl, rfl⟩

theorem uniqSend : ∀ i c m ch r a, occursEvs[i]? = some (.send c m ch r a) →
    i = 23 ∧ c = 0 ∧ m = ⟨0, 0, 0⟩ ∧ ch = 0 ∧ r = false ∧ a = none := by
  intro i c m ch r a h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem uniqAsk : ∀ i c q, occursEvs[i]? = some (.ask c q) → i = 24 ∧ c = 0 ∧ q = 11 := by
  intro i c q h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> exact ⟨rfl, rfl, rfl⟩

theorem uniqSpawn : ∀ i c c' d, occursEvs[i]? = some (.spawn c c' d) →
    i = 25 ∧ c = 0 ∧ c' = 1 ∧ d = 7 := by
  intro i c c' d h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem uniqRecv : ∀ i c m, occursEvs[i]? = some (.recv c m) → i = 26 ∧ c = 1 ∧ m = ⟨11, 0, 0⟩ := by
  intro i c m h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> exact ⟨rfl, rfl, rfl⟩

theorem uniqEndCtx : ∀ i c, occursEvs[i]? = some (.endCtx c) → (i = 27 ∧ c = 2) ∨ (i = 29 ∧ c = 99) := by
  intro i c h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> decide

theorem uniqJoin : ∀ i c c', occursEvs[i]? = some (.join c c') → i = 28 ∧ c = 0 ∧ c' = 2 := by
  intro i c c' h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> exact ⟨rfl, rfl, rfl⟩

theorem uniqSwitchDomain : ∀ i c d, occursEvs[i]? = some (.switchDomain c d) →
    i = 30 ∧ c = 0 ∧ d = 1 := by
  intro i c d h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> exact ⟨rfl, rfl, rfl⟩

theorem uniqClockRead : ∀ i c o, occursEvs[i]? = some (.clockRead c o) → i = 31 ∧ c = 0 ∧ o = 0 := by
  intro i c o h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> exact ⟨rfl, rfl, rfl⟩

theorem uniqLockAcquire : ∀ i c l rank, occursEvs[i]? = some (.lockAcquire c l rank) →
    i = 32 ∧ c = 0 ∧ l = 0 ∧ rank = 5 := by
  intro i c l rank h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem uniqLockRelease : ∀ i c l, occursEvs[i]? = some (.lockRelease c l) → i = 33 ∧ c = 0 ∧ l = 0 := by
  intro i c l h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> exact ⟨rfl, rfl, rfl⟩

theorem uniqCtEq : ∀ i c a b dur, occursEvs[i]? = some (.ctEq c a b dur) →
    i = 34 ∧ c = 0 ∧ a = 100 ∧ b = 100 ∧ dur = 0 := by
  intro i c a b dur h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem uniqBarrier : ∀ i c g k, occursEvs[i]? = some (.barrier c g k) → i = 35 ∧ c = 5 ∧ g = 7 ∧ k = 0 := by
  intro i c g k h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem uniqArrive : ∀ i c g k, occursEvs[i]? = some (.arrive c g k) → i = 42 ∧ c = 5 ∧ g = 7 ∧ k = 1 := by
  intro i c g k h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem uniqDeclare : ∀ i c s, occursEvs[i]? = some (.declare c s) → i = 36 ∧ c = 0 ∧ s = 3 := by
  intro i c s h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> exact ⟨rfl, rfl, rfl⟩

theorem uniqJump : ∀ i c s, occursEvs[i]? = some (.jump c s) → i = 37 ∧ c = 0 ∧ s = 3 := by
  intro i c s h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> exact ⟨rfl, rfl, rfl⟩

theorem uniqFence : ∀ i c o, occursEvs[i]? = some (.fence c o) → i = 38 ∧ c = 0 ∧ o = .na := by
  intro i c o h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> exact ⟨rfl, rfl, rfl⟩

theorem uniqSuspend : ∀ i c, occursEvs[i]? = some (.suspend c) → i = 39 ∧ c = 6 := by
  intro i c h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> exact ⟨rfl, rfl⟩

theorem uniqResume : ∀ i c k, occursEvs[i]? = some (.resume c k) → i = 40 ∧ c = 6 ∧ k = 0 := by
  intro i c k h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> exact ⟨rfl, rfl, rfl⟩

theorem uniqStopCore : ∀ i c k, occursEvs[i]? = some (.stopCore c k) → i = 41 ∧ c = 6 ∧ k = 0 := by
  intro i c k h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> exact ⟨rfl, rfl, rfl⟩

end Gabbro.Core.Axiomatic
