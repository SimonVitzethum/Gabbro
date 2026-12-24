module

public import Core.Staged.Axiomatic
import Mathlib.Tactic.IntervalCases

/-
  The witness run for `EveryEventOccurs`: one sequential run of machine B that contains every kind of
  event. All allocations have pairwise disjoint extents of size one, every handle use follows its
  allocation in the same context, and synchronisation edges go forward in the list. Positions without a
  kind of their own hold a fence, so the positions of the other events stay fixed. This file fixes the run and proves that every list position holds a
  unique, fully concrete event; well-formedness and consistency follow in later modules.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The handle used for the plain read and the persist. -/
def occursH0 : Handle := ⟨100, 0, true⟩

/-- The handle that is granted away. -/
def occursH1 : Handle := ⟨116, 0, true⟩

/-- The handle that is quarantined. -/
def occursHq : Handle := ⟨132, 0, true⟩

/-- The handle that is freed. -/
def occursHf : Handle := ⟨148, 0, true⟩

/-- The handle that is revoked. -/
def occursHr : Handle := ⟨164, 0, true⟩

/-- The handle that is erased. -/
def occursHe : Handle := ⟨180, 0, true⟩

/-- The handle that is protected. -/
def occursHp : Handle := ⟨212, 0, true⟩

/-- The key handle for the cryptographic operation and the wrap. -/
def occursHkey : Handle := ⟨300, 0, true⟩

/-- The handle of the cell at 196, freed before the domain switch. -/
def occursH196 : Handle := ⟨196, 0, true⟩

/-- The handle of the cell at 500, freed before the domain switch. -/
def occursH500 : Handle := ⟨500, 0, true⟩

/-- The read-only handle the protect at 18 gives for the cell at 212. -/
def occursHpR : Handle := ⟨212, 0, false⟩

/-- The single read of the witness run. -/
def occursRead : Event := ⟨0, .read, 100, .na, 0, none, 1, 0, 0, {}, none, none⟩

/-- The witness event list: 0 the crash (so no write comes before it), 1-10 the allocations, then one event of every remaining kind that needs no
    further setup. -/
def occursEvs : List Ev :=
  [.crash,
    .alloc 0 100 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0,
    .alloc 0 116 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0,
    .alloc 0 132 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0,
    .alloc 0 148 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0,
    .alloc 0 164 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0,
    .alloc 0 180 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0,
    .alloc 0 196 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0,
    .alloc 0 212 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0,
    .alloc 0 300 1 0 0 0 .key 5 0 (fun _ => none) 0,
    .alloc 0 500 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0,
    .access occursH0 occursRead none 0,
    .persist 0 occursH0,
    .erase 0 occursHe,
    .grant 0 0 occursH1 none 0,
    .wrap 0 occursHkey 100,
    .crypto 0 occursHkey none 5 none 0 none,
    .fence 0 .na,
    .protect 0 occursHp 0,
    .quarantine 0 occursHq 0,
    .free 0 occursHf 0 0,
    .revoke 0 occursHr 0,
    .fence 0 .na,
    .send 0 ⟨0, 0, 0⟩ 0 false none,
    .ask 0 11,
    .spawn 0 1 0,
    .recv 0 ⟨11, 0, 0⟩,
    .endCtx 2 0,
    .join 0 2,
    .endCtx 99 0,
    .lockWait 0 0,
    .clockRead 0 0,
    .lockAcquire 0 0 5,
    .lockRelease 0 0,
    .ctEq 0 occursH0 occursH0 0 none none none,
    .fence 0 .na,
    .fence 0 .na,
    .clause 0 true,
    .tick 0 0 false,
    .mark 0 9,
    .require 0 9,
    .fault 1000 0,
    .free 0 occursH0 0 0,
    .free 0 occursH1 0 0,
    .free 0 occursHe 0 0,
    .free 0 occursH196 0 0,
    .quarantine 0 occursHpR 0,
    .free 0 occursHkey 0 0,
    .free 0 occursH500 0 0,
    .switchDomain 0 1 0,
    .touch 0 0 0,
    .spec 0 0 0 0 0 [] 0,
    .noise 0 0,
    .writeBack 1000,
    .glitch 0 0 0 0 ⟨0, 0, false⟩,
    .preempt 0 1 [] 0]

/-- The witness run: the event list read as an event graph. -/
def occursX : Execution := Execution.ofList occursEvs (fun _ => 0)

theorem occursLen : occursEvs.length = 56 := rfl

/-- Every event of the list lies below its length. -/
theorem occursEvLt : ∀ i e, occursEvs[i]? = some e → i < 56 := by
  intro i e h
  have hb : i < occursEvs.length := by
    by_contra hc
    have hle : occursEvs.length ≤ i := by omega
    have hn : occursEvs[i]? = none := List.getElem?_eq_none_iff.mpr hle
    rw [h] at hn
    cases hn
  have hb2 : i < 56 := by rw [← occursLen]; exact hb
  exact hb2

theorem allocCases : ∀ i c b s g o l k p d ly shp,
    occursEvs[i]? = some (.alloc c b s g o l k p d ly shp) →
    c = 0 ∧ s = 1 ∧ g = 0 ∧ o = 0 ∧ l = 0 ∧ d = 0 ∧
    ((i = 1 ∧ b = 100 ∧ k = .data ∧ p = 0) ∨ (i = 2 ∧ b = 116 ∧ k = .data ∧ p = 0) ∨
      (i = 3 ∧ b = 132 ∧ k = .data ∧ p = 0) ∨ (i = 4 ∧ b = 148 ∧ k = .data ∧ p = 0) ∨
      (i = 5 ∧ b = 164 ∧ k = .data ∧ p = 0) ∨ (i = 6 ∧ b = 180 ∧ k = .data ∧ p = 0) ∨
      (i = 7 ∧ b = 196 ∧ k = .data ∧ p = 0) ∨ (i = 8 ∧ b = 212 ∧ k = .data ∧ p = 0) ∨
      (i = 9 ∧ b = 300 ∧ k = .key ∧ p = 5) ∨ (i = 10 ∧ b = 500 ∧ k = .data ∧ p = 0)) := by
  intro i c b s g o l k p d ly shp h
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

theorem allocFreshCases : ∀ (i : Nat) c b s g o l (k : CellKind) p d (ly : Nat → Option (Nat × Nat)) shp (content : Nat → Nat),
    occursEvs[i]? = some (Ev.allocFresh c b s g o l k p d ly shp content) → False := by
  intro i c b s g o l k p d ly shp content h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h

theorem uniqAccess : ∀ i h e a d, occursEvs[i]? = some (.access h e a d) →
    i = 11 ∧ h = occursH0 ∧ e = occursRead ∧ a = none ∧ d = 0 := by
  intro i h e a d h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem uniqErase : ∀ i c h, occursEvs[i]? = some (.erase c h) → i = 13 ∧ c = 0 ∧ h = occursHe := by
  intro i c h h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> exact ⟨rfl, rfl, rfl⟩

theorem uniqGrant : ∀ i c d h a shp, occursEvs[i]? = some (.grant c d h a shp) →
    i = 14 ∧ c = 0 ∧ d = 0 ∧ h = occursH1 ∧ a = none ∧ shp = 0 := by
  intro i c d h a shp h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem uniqWrap : ∀ i c key dest, occursEvs[i]? = some (.wrap c key dest) →
    i = 15 ∧ c = 0 ∧ key = occursHkey ∧ dest = 100 := by
  intro i c key dest h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem uniqCrypto : ∀ i c key nonce purpose algo d nf,
    occursEvs[i]? = some (.crypto c key nonce purpose algo d nf) →
    i = 16 ∧ c = 0 ∧ key = occursHkey ∧ nonce = none ∧ purpose = 5 ∧ algo = none ∧ d = 0 ∧ nf = none := by
  intro i c key nonce purpose algo d nf h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem uniqProtect : ∀ i c h shp, occursEvs[i]? = some (.protect c h shp) →
    i = 18 ∧ c = 0 ∧ h = occursHp := by
  intro i c h shp h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> exact ⟨rfl, rfl, rfl⟩

theorem uniqQuarantine : ∀ i c h shp, occursEvs[i]? = some (.quarantine c h shp) →
    (i = 19 ∧ c = 0 ∧ h = occursHq) ∨ (i = 46 ∧ c = 0 ∧ h = occursHpR) := by
  intro i c h shp h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;>
    first
      | exact Or.inl ⟨rfl, rfl, rfl⟩
      | exact Or.inr ⟨rfl, rfl, rfl⟩

theorem uniqFree : ∀ i c h d shp, occursEvs[i]? = some (.free c h d shp) →
    (i = 20 ∧ c = 0 ∧ h = occursHf ∧ d = 0) ∨ (i = 42 ∧ c = 0 ∧ h = occursH0 ∧ d = 0) ∨
    (i = 43 ∧ c = 0 ∧ h = occursH1 ∧ d = 0) ∨ (i = 44 ∧ c = 0 ∧ h = occursHe ∧ d = 0) ∨
    (i = 45 ∧ c = 0 ∧ h = occursH196 ∧ d = 0) ∨
    (i = 47 ∧ c = 0 ∧ h = occursHkey ∧ d = 0) ∨ (i = 48 ∧ c = 0 ∧ h = occursH500 ∧ d = 0) := by
  intro i c h d shp h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;>
    first
      | exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
      | exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
      | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)))))

theorem uniqRevoke : ∀ i c h shp, occursEvs[i]? = some (.revoke c h shp) → i = 21 ∧ c = 0 ∧ h = occursHr := by
  intro i c h shp h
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
    i = 25 ∧ c = 0 ∧ c' = 1 ∧ d = 0 := by
  intro i c c' d h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem uniqRecv : ∀ i c m, occursEvs[i]? = some (.recv c m) → i = 26 ∧ c = 0 ∧ m = ⟨11, 0, 0⟩ := by
  intro i c m h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> exact ⟨rfl, rfl, rfl⟩

theorem uniqEndCtx : ∀ i c shp, occursEvs[i]? = some (.endCtx c shp) → (i = 27 ∧ c = 2) ∨ (i = 29 ∧ c = 99) := by
  intro i c shp h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> decide

theorem uniqJoin : ∀ i c c', occursEvs[i]? = some (.join c c') → i = 28 ∧ c = 0 ∧ c' = 2 := by
  intro i c c' h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> exact ⟨rfl, rfl, rfl⟩

theorem uniqSwitchDomain : ∀ i c d shp, occursEvs[i]? = some (.switchDomain c d shp) →
    i = 49 ∧ c = 0 ∧ d = 1 := by
  intro i c d shp h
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

theorem uniqCtEq : ∀ i c a b dur fa fb t, occursEvs[i]? = some (.ctEq c a b dur fa fb t) →
    i = 34 ∧ c = 0 ∧ a = occursH0 ∧ b = occursH0 ∧ dur = 0 ∧ fa = none ∧ fb = none ∧ t = none := by
  intro i c a b dur fa fb told h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem uniqCrash : ∀ i, occursEvs[i]? = some .crash → i = 0 := by
  intro i h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> rfl

theorem uniqCrashWarm : ∀ i, occursEvs[i]? = some .crashWarm → i = 0 := by
  intro i h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> rfl

theorem uniqResetDev : ∀ (i : Nat) (d : Ctx), occursEvs[i]? = some (Ev.resetDev d) → False := by
  intro i d h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h

theorem uniqPreempt : ∀ (i : Nat) (c c' : Ctx) (hs : List Handle) shp, occursEvs[i]? = some (Ev.preempt c c' hs shp) →
    i = 55 ∧ c = 0 ∧ c' = 1 ∧ hs = [] := by
  intro i c c' hs shp h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem uniqPersist : ∀ i c h, occursEvs[i]? = some (.persist c h) → i = 12 ∧ c = 0 ∧ h = occursH0 := by
  intro i c h hh
  have hb := occursEvLt i _ hh
  interval_cases i <;> cases hh <;> exact ⟨rfl, rfl, rfl⟩

theorem uniqMark : ∀ i c p, occursEvs[i]? = some (.mark c p) → i = 39 ∧ c = 0 ∧ p = 9 := by
  intro i c p h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> exact ⟨rfl, rfl, rfl⟩

theorem uniqRequire : ∀ i c p, occursEvs[i]? = some (.require c p) → i = 40 ∧ c = 0 ∧ p = 9 := by
  intro i c p h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> exact ⟨rfl, rfl, rfl⟩

theorem uniqClause : ∀ i c holds, occursEvs[i]? = some (.clause c holds) → i = 37 ∧ c = 0 ∧ holds = true := by
  intro i c holds h
  have hb := occursEvLt i _ h
  interval_cases i <;> cases h <;> exact ⟨rfl, rfl, rfl⟩

end Gabbro.Core.Axiomatic
