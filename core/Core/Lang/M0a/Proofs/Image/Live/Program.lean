module

public import Core.Lang.M0a.Proofs.Image.Live.Goes
public import Core.Lang.M0a.Proofs.Image.Live.Fair
public import Core.Lang.M0a.Proofs.Image.Compare.Program
public import Core.Trusted.Proofs.Platform.S.Stalls

/-
  The legs on S that follow runs without end, for the image of every accepted text.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal

variable (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t) (hr : M.srules = srules) (ho : M.ownMemory = ownMemory)
include ha hr ho

/-- The thread of the image of an accepted text advances again and again until it ends or looks for an answer, and
    from every state it reaches the run can go on to an advance. -/
theorem image_goes_on {t : String} (ht : M.accepts t) {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M.scontract t) os)
    (hh : M.hwOkS t hw) : S.Progresses (M.simage t) os hw ∧ S.Continues (M.simage t) os hw := by
  rw [ha] at ht
  obtain ⟨p, hp, rfl⟩ := accepts_program ht
  have H := prog_host M hr ho hp hos hh
  have R := prog_ends hp
  have seen : ∀ {tr s}, S.SRun (M.simage p.text) os hw (S.SState.start os) tr s →
      S.OutsideKeeps tr (M.simage p.text) hw hw.confined → Seen (M.simage p.text) tr s := prog_seen M hr ho hp hos hh
  have bound : ∀ {tr s k t}, S.SRun (M.simage p.text) os hw (S.SState.start os) tr s →
      S.OutsideKeeps tr (M.simage p.text) hw hw.confined → s.threads k = some t →
      k = 0 ∧ ∃ u d, Bound (treeImg p.code) u d t s := fun h1 h2 hk => by
    obtain ⟨u, d, t', h3, _⟩ := (tells_run R.toRuns H h1 (tells_start R.toRuns H) h2).1.on
    obtain ⟨rfl, rfl⟩ := h3.unique hk
    exact ⟨rfl, u, d, h3⟩
  refine ⟨fun st lb h _ hf _ n k t hk hd => ?_, fun tr s k t h1 h2 hk hd _ => .inr ?_⟩
  · have run : ∀ m, S.SRun (M.simage p.text) os hw (S.SState.start os) (S.prefixOf st lb m) (st m) := fun m => by
      induction m with
      | zero => rw [h.1]; exact .nil _
      | succ m ih => rw [S.prefixOf_succ]; exact ih.snoc (h.2.1 m)
    obtain ⟨rfl, u, d, hb⟩ := bound (run n) (h.2.2 n) hk
    by_cases hc : ∃ m, n ≤ m ∧ lb m = .crash
    · obtain ⟨m, h1, h2⟩ := hc
      exact ⟨m, h1, .inr (.inr (.inr (.inl h2)))⟩
    have L : Lone (M.simage p.text) os hw st lb n := ⟨h.2.1,
      fun m => (seen (run (m + 1)) (h.2.2 _)).own (st m, lb m) (by
      rw [S.prefixOf_succ]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)), fun m h1 h2 => hc ⟨m, h1, h2⟩⟩
    obtain ⟨m, h1, h2⟩ := L.speaks hf R H (hb.on hd) (Nat.le_refl _) hb hd rfl
    refine ⟨m, h1, h2.imp (fun h2 => ?_) .inl⟩
    obtain ⟨a, args, r, ps, h3, h4⟩ := h2
    exact .inl ⟨a, args, r, ps, h3, h4.imp id fun h => h.imp id .inr⟩
  · obtain ⟨rfl, u, d, hb⟩ := bound h1 h2.1.2 hk
    exact hb.continues R H hd h1 (seen h1 h2.1.2).own

end Gabbro.Core.Lang.M0a.OnS
