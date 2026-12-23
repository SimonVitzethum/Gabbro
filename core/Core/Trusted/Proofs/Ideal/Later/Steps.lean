module

public import Core.Trusted.Proofs.Ideal.Later.Reads
public import Core.Trusted.Proofs.Ideal.Later.Carry

/-
  A step of an execution of B is a step of every execution that goes on after it with ticks and touches: the two agree
  below the end of the first in all an instruction reads (`Later.carries`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

theorem Later.carries {x y : Execution} (L : Later x y) (hx : x.WellFormed) : Carries x y x.size where
  img0 := L.img0
  ua0 := L.ua0
  domain0 := L.domain0
  durRegion := L.durRegion
  event := L.event
  po j k hj hk := (L.at_ k hk).po j hj
  hb j k hk := ⟨fun h => ((L.at_ k hk).hb j (Nat.lt_trans (L.forward _ _ h) hk)).mp h,
    fun h => ((L.at_ k hk).hb j (Nat.lt_trans (hx.hbForward _ _ h) hk)).mpr h⟩
  free := L.free
  domainAt hi h := (L.domainAt (L.at_ _ hi)).mpr h
  domainDet _ _ hi := L.domainAtDet hi
  wordLabel _ _ _ := by rw [L.wordLabel]
  cellLabel _ h := by rw [L.cellLabel]; exact h
  made := L.created
  authIdx hi h := (L.authIdx hi).mpr h
  readsAt hi h := (L.readsAt hi).mpr h
  silent hj h := L.silent (L.at_ _ hj) h
  late {_ _ j _ _ _ _} h hd := by
    obtain ⟨j', hj⟩ := L.late j
    exact ⟨j', L.silent hj h, (L.domainAt hj).mpr hd⟩

end Gabbro.Core.Axiomatic
