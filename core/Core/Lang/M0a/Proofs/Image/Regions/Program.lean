module

public import Core.Lang.M0a.Proofs.Image.Legs.Program
public import Core.Lang.M0a.Proofs.Image.Regions.Lent
public import Core.Lang.M0a.Proofs.Image.Regions.Reach

/-
  The guarantees on machine S about regions, reach and erasure, for the image of every accepted text, in the wording of
  `S.ImageKept`.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

/-- The guarantees of a run on S that follow from its walk. -/
structure WalkKept (tr : S.STrace) (img : S.SImage) (hw : S.SHw) (s : S.SState) : Prop where
  memSafe : S.MemSafe tr img
  disjoint : S.Disjoint tr img
  confined : S.Confined tr img hw
  noLeak : S.NoLeak tr img s
  memoryWithin : S.MemoryWithin tr img
  reachKept : S.ReachKept tr img
  typed : S.Typed tr img

theorem simage_memLimit (M : CodeModel) (t : String) : (M.simage t).decl.memLimit = (Decl.ofText t).memLimit := rfl
theorem simage_channel (M : CodeModel) (t : String) : (M.simage t).decl.channel = channelOfText t := rfl
theorem simage_reach (M : CodeModel) (t : String) : (M.simage t).decl.reach = (Decl.ofText t).reach := rfl

variable (M : CodeModel) (hr : M.srules = srules) (ho : M.ownMemory = ownMemory) {p : Prog} (hp : p.Accepted)
    {os : S.Os}
  {hw : S.SHw} {tr : S.STrace} {s : S.SState}

include hr ho hp

/-- **Every run of the image of a program as a walk through its lines**, with the ledger of its regions. -/
theorem prog_traced (hos : S.OsOk (M.scontract p.text) os) (hh : M.hwOkS p.text hw)
    (hrun : S.SRun (M.simage p.text) os hw (S.SState.start os) tr s)
    (hout : S.OutsideKeeps tr (M.simage p.text) hw hw.confined) : ∃ T f, Traced (treeImg p.code) T (.first p.code)
      (.first p.code.slots) (M.simage p.text) os hw tr s f := by
  have H := prog_host M hr ho hp hos hh
  have hs := prog_seen M hr ho hp hos hh hrun hout
  obtain ⟨T, R⟩ := prog_runs hp
  obtain ⟨f, W⟩ := walk_of R H hrun hs.own
  have h0 : hand (treeImg p.code) (.first p.code) (.first p.code.slots) = [] := by
    rw [Due.first]
    split
    · rename_i h0
      show (treeImg p.code).mine ++ [] = []
      rw [Img.mine, if_pos (show (treeImg p.code).own = 0 from h0)]
      rfl
    · rfl
  have hl : (M.simage p.text).loaded = os.loaded := hos.loads.symm
  refine ⟨T, f, W, H, hs, fun i hi => (W.ledger H hl h0 rfl R.plain i hi).1, fun i => ?_⟩
  obtain ⟨h1, h2⟩ := step_on hrun
  induction i with
  | zero => exact fun _ => by rw [h1]; rfl
  | succ i ih =>
    intro hi
    have hq : tr[i]? = some (tr[i].1, tr[i].2) := List.getElem?_eq_getElem hi
    have h3 := ih (Nat.le_of_succ_le hi)
    rw [state_at hq] at h3
    exact no_alias (h2 hq) (hs.own _ (List.mem_of_getElem? hq)) h3

omit hr in
/-- The pages the image is loaded with hold its private memory. -/
theorem loadedWords_text (d : Nat) : S.loadedWords (M.simage p.text) d ≤ wholePages p.code.slots := by
  rw [S.loadedWords]
  split
  · have h1 : (M.simage p.text).loaded = _ := loaded_text M ho hp
    have h2 : (M.simage p.text).io = (contractOf p.text).io := by
      rw [CodeModel.simage, image_io, CodeModel.scontract]
    rw [h2]
    by_cases h0 : p.code.slots = 0
    · rw [h1, if_pos h0]
      exact Nat.zero_le _
    · rw [h1, if_neg h0, List.map_singleton, List.sum_singleton]
      rw [mapped_wholePages (contractOf_page _)]
  · exact Nat.zero_le _

/-- The memory of a program at every place of its walk. -/
theorem prog_rooms {T : Mid → Due → Pt → Prop} {f : Nat → Place} (K : Traced (treeImg p.code) T (.first p.code)
      (.first p.code.slots) (M.simage p.text) os hw tr s f) : S.MemoryWithin tr (M.simage p.text) := by
  have rooms := fun i hi => (K.walk.always (within_first hp) (fun _ _ _ h h' => h'.step h) i hi).sum
  have fits : ∀ d lim, (M.simage p.text).decl.memLimit d = some lim →
      wholePages p.code.slots + p.decls.memory ≤ lim := fun d lim h => by
    rw [simage_memLimit] at h
    exact limit_fits hp hp.headed (R := d) h
  refine ⟨K.hostWithin (M := p.decls.memory) ?_ rooms fun d lim h =>
      Nat.le_trans (Nat.add_le_add_right (loadedWords_text M ho hp d) _) (fits d lim h),
    K.marksWithin (M := p.decls.memory) (fun i hi => Nat.le_trans (sum_wholePages _ _) (rooms i hi)) fun d lim h =>
      Nat.le_trans (Nat.add_le_add_right (le_wholePages _) _) (fits d lim h)⟩
  rw [Due.first]
  split <;> rfl

omit hp

variable (ha : ∀ t, M.accepts t = accepts t)

include ha

/-- Every run of the image of an accepted text keeps the guarantees above. -/
theorem image_walked (hk : M.lockMemory = lockMemory) {t : String} (ht : M.accepts t)
    (hos : S.OsOk (M.scontract t) os) (hh : M.hwOkS t hw)
    (hrun : S.SRun (M.simage t) os hw (S.SState.start os) tr s)
    (hout : S.OutsideKeeps tr (M.simage t) hw hw.confined) : WalkKept tr (M.simage t) hw s := by
  rw [ha] at ht
  obtain ⟨p, hp, rfl⟩ := accepts_program ht
  obtain ⟨T, f, K⟩ := prog_traced M hr ho hp hos hh hrun hout
  have b : Bare (M.simage p.text).decl := by
    rw [simage_decl]
    exact sdecl_bare M hp.headed
  exact ⟨K.memSafe b, K.disjoint ((congrFun hk _).trans (lockMemory_text hp)), K.confined b, K.noLeak,
    prog_rooms M hr ho hp K, K.reachKept hp (fun _ => by rw [simage_channel]) fun _ => by rw [simage_reach], K.typed⟩

/-- **Erasure** for the image of every accepted text, from what its taint says. -/
theorem image_erased {t : String} (ht : M.accepts t) (hos : S.OsOk (M.scontract t) os) (hh : M.hwOkS t hw)
    (hrun : S.SRun (M.simage t) os hw (S.SState.start os) tr s)
    (hout : S.OutsideKeeps tr (M.simage t) hw hw.confined)
    (hs : ∀ i a, tr.access (M.simage t) i = some a → a.writes = true → tr.writeLabel (M.simage t) i = 0)
    (hc : ∀ {i : Nat} {s : S.SState} {k n : Nat} {args : List Nat} {r : Nat} {ps : List S.Pending},
      tr[i]? = some (s, .call k n args r ps) →
        (∀ q, (tr.taint (M.simage t) i).reg k q = 0) ∧ (tr.taint (M.simage t) i).flag k = 0) :
    S.Erasure tr (M.simage t) s := by
  rw [ha] at ht
  obtain ⟨p, hp, rfl⟩ := accepts_program ht
  obtain ⟨T, f, K⟩ := prog_traced M hr ho hp hos hh hrun hout
  exact K.erasure hs hc

end Gabbro.Core.Lang.M0a.OnS
