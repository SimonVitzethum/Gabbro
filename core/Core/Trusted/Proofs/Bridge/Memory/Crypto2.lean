module

public import Core.Trusted.Proofs.Bridge.Memory.Crypto

/-
  `CInv` across admitted steps.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Model (Book admitted admittedStep Program Sys holds_of_decide BookInv)

theorem cInv_step {P : List Ev} {rd : Reader} {k : Book} {r : Step} {d0 : Nat} {budget : Domain → Option Nat}
    (hci : CInv P rd) (hc : CellInv P rd k) (hg : stepGuarantees d0 budget rd.state r)
    (hadm : admitted k rd.state r = true) : CInv (P ++ [rd.event r]) (rd.next P.length r) := by
  have hlast : (P ++ [rd.event r])[P.length]? = some (rd.event r) := get_append_len
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a c b sz g o l pu du kd ha
    rcases get_append_cases ha with ⟨_, ha'⟩ | ⟨_, heq⟩
    · exact hci.allocPos a c b sz g o l pu du kd ha'
    · obtain ⟨label, kind, purpose, rfl, _⟩ := event_eq_alloc heq.symm
      exact (adm_alloc hadm).2.2
  · intro i c key nonce purpose algo d hi
    rcases get_append_cases hi with ⟨_, hi'⟩ | ⟨_, heq⟩
    · obtain ⟨⟨n, size, owner, label, c', du, hn⟩, ha, hnon⟩ := hci.keyOk i c key nonce purpose algo d hi'
      refine ⟨⟨n, size, owner, label, c', du, get_append_of_some hn⟩, ha, fun nl v hnv => ?_⟩
      obtain ⟨n', size', owner', label', p', g', c'', du', hn'⟩ := hnon nl v hnv
      exact ⟨n', size', owner', label', p', g', c'', du', get_append_of_some hn'⟩
    · obtain ⟨k0, n0, af, rfl, rfl, rfl, rfl⟩ := event_eq_crypto heq.symm
      obtain ⟨⟨cell, hcell, hkind, hpur⟩, haf, hnon⟩ := hg.2.2.2.2.1
      obtain ⟨_, cellU, hcU, _, hgen⟩ := (hg.1 : Usable rd.state c k0)
      rw [hcell] at hcU
      cases hcU
      obtain ⟨a, c', du, _, hev⟩ := hc.toEvent k0.loc cell hcell
      refine ⟨⟨a, cell.size, cell.owner, cell.label, c', du, ?_⟩, by rw [haf]; rfl, ?_⟩
      · rw [get_append_lt (lt_of_get_some hev)]
        show P[a]? = some (Ev.alloc c' k0.loc cell.size k0.gen cell.owner cell.label .key purpose du)
        have hk : toKind cell.kind = CellKind.key := by rw [hkind]; rfl
        rw [hgen, ← hk, ← hpur]
        exact hev
      · intro nl v hnv
        cases hn0 : n0 with
        | none =>
            rw [hn0] at hnv
            cases hnv
        | some n =>
            rw [hn0] at hnv
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hnv
            obtain ⟨rfl, _⟩ := hnv
            obtain ⟨⟨cellN, hcN, hkN⟩, _⟩ := hnon n hn0
            obtain ⟨a', c'', du', _, hev'⟩ := hc.toEvent n cellN hcN
            refine ⟨a', cellN.size, cellN.owner, cellN.label, cellN.purpose, cellN.gen, c'', du', ?_⟩
            rw [get_append_lt (lt_of_get_some hev')]
            have hk : toKind cellN.kind = CellKind.nonce := by rw [hkN]; rfl
            rw [← hk]
            exact hev'
  · intro i c key nl v purpose algo d hi
    rcases get_append_cases hi with ⟨_, hi'⟩ | ⟨_, heq⟩
    · exact seen_apply (hci.seen i c key nl v purpose algo d hi')
    · obtain ⟨k0, n0, af, rfl, rfl, hnv, _⟩ := event_eq_crypto heq.symm
      cases hn0 : n0 with
      | none =>
          rw [hn0] at hnv
          cases hnv
      | some n =>
          rw [hn0] at hnv
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hnv
          obtain ⟨rfl, rfl⟩ := hnv
          show (k0.loc, rd.state.word nl) ∈ (Step.apply rd.state (.crypto c k0 (some nl) purpose af d)).noncesSeen
          exact List.Mem.head _
  · intro i j c c' key key' nl nl' v purpose purpose' algo algo' d d' hij hi hj hkb
    have newCase : ∀ (j c c' : Nat) (key key' : Handle) (nl nl' v purpose purpose' : Nat) (algo algo' : Option Nat)
        (d d' : Nat), j < P.length → P[j]? = some (Ev.crypto c' key' (some (nl', v)) purpose' algo' d') →
        rd.event r = Ev.crypto c key (some (nl, v)) purpose algo d → key'.base = key.base → False := by
      intro j c c' key key' nl nl' v purpose purpose' algo algo' d d' _ hj heq hkb
      obtain ⟨k0, n0, af, rfl, rfl, hnv, _⟩ := event_eq_crypto heq
      cases hn0 : n0 with
      | none =>
          rw [hn0] at hnv
          cases hnv
      | some n =>
          rw [hn0] at hnv
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hnv
          obtain ⟨rfl, rfl⟩ := hnv
          have hs := hci.seen j c' key' nl' (rd.state.word nl) purpose' algo' d' hj
          rw [hkb] at hs
          exact (hg.2.2.2.2.1.2.2 nl hn0).2 hs
    rcases get_append_cases hi with ⟨hil, hi'⟩ | ⟨rfl, heq⟩ <;>
      rcases get_append_cases hj with ⟨hjl, hj'⟩ | ⟨rfl, heq'⟩
    · exact hci.distinct i j c c' key key' nl nl' v purpose purpose' algo algo' d d' hij hi' hj' hkb
    · exact newCase i c' c key' key nl' nl v purpose' purpose algo' algo d' d hil hi' heq'.symm hkb.symm
    · exact newCase j c c' key key' nl nl' v purpose purpose' algo algo' d d' hjl hj' heq.symm hkb
    · exact hij rfl
  · intro i c key dest hi
    rcases get_append_cases hi with ⟨_, hi'⟩ | ⟨_, heq⟩
    · obtain ⟨n, size, owner, label, purpose, c', du, hn⟩ := hci.wrapKey i c key dest hi'
      exact ⟨n, size, owner, label, purpose, c', du, get_append_of_some hn⟩
    · obtain ⟨k0, rfl, rfl⟩ := event_eq_wrap' heq.symm
      obtain ⟨cell, hcell, hkind⟩ := hg.2.2.2.2.1
      obtain ⟨_, cellU, hcU, _, hgen⟩ := (hg.1.1 : Usable rd.state c k0)
      rw [hcell] at hcU
      cases hcU
      obtain ⟨a, c', du, _, hev⟩ := hc.toEvent k0.loc cell hcell
      refine ⟨a, cell.size, cell.owner, cell.label, cell.purpose, c', du, ?_⟩
      rw [get_append_lt (lt_of_get_some hev)]
      show P[a]? = some (Ev.alloc c' k0.loc cell.size k0.gen cell.owner cell.label .key cell.purpose du)
      have hk : toKind cell.kind = CellKind.key := by rw [hkind]; rfl
      rw [hgen, ← hk]
      exact hev

end Gabbro.Core.Bridge
