module

public import Core.Lang.M0a.Proofs.Image.Regions.Spoken

/-
  The program stays within its declared reach, and leaves no secret behind.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal Gabbro.Core.Ref

variable {I : Img} {T : Mid → Due → Pt → Prop} {o : Mid} {d₀ : Due} {img : S.SImage} {os : S.Os} {hw : S.SHw}
  {tr : S.STrace} {fin : S.SState} {f : Nat → Place} {i j k : Nat} {p : Prog}

/-- No thread is started. -/
theorem Seen.no_start (h : Seen img tr fin) : ¬ tr.starts i j := fun ⟨s, k, n, args, r, ps, hq, h1, h2⟩ => by
  obtain ⟨t, h3, _⟩ := h.alone _ (List.mem_of_getElem? hq)
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h2
  obtain ⟨q, hq', hu⟩ := Option.bind_eq_some_iff.mp hu
  cases ((h.alone q (List.mem_of_getElem? hq')).unique hu).1
  rw [show s.threads = _ from h3] at h1
  cases h1

/-- **Reach.** -/
theorem Traced.reachKept (K : Traced I T (.first p.code) d₀ img os hw tr fin f) (hp : p.Lone)
    (hc : ∀ c, img.decl.channel c = channelOfText p.text c)
    (hr : ∀ c, img.decl.reach c = (Decl.ofText p.text).reach c) : S.ReachKept tr img := by
  refine ⟨fun i k c q v h => by rw [hc]; exact (K.sent hp h).1, fun i k q h _ => by rw [hc]; exact (K.looked hp h).1,
    fun i k c chs qs _ _ h => ?_⟩
  have hc0 : c = 0 := Classical.byContradiction fun h0 => by
    rw [hr, hp.noReach h0] at h
    cases h
  rw [hr, hc0, hp.reach] at h
  cases h
  exact ⟨fun _ _ _ h => (K.sent hp h).2, fun _ h => (K.looked hp h).2, fun _ _ _ _ h => absurd h (K.seen.not_op rfl),
    fun _ _ h => absurd h K.seen.no_start⟩

/-- **Erasure**, where no secret is written and none is in the registers at a call. -/
theorem Traced.erasure (K : Traced I T o d₀ img os hw tr fin f)
    (hs : ∀ i a, tr.access img i = some a → a.writes = true → tr.writeLabel img i = 0)
    (hc : ∀ {i : Nat} {s : S.SState} {k n : Nat} {args : List Nat} {r : Nat} {ps : List S.Pending},
      tr[i]? = some (s, .call k n args r ps) → (∀ q, (tr.taint img i).reg k q = 0) ∧ (tr.taint img i).flag k = 0) :
    S.Erasure tr img fin := by
  have clean : ∀ {w k a}, ¬ S.StoresSecret tr img w k a := by
    rintro w k a (⟨x, h1, h2, _, _, h3⟩ | ⟨s, n, args, r, ps, p, h1, _, h2, _⟩)
    · rw [hs w x h1 h2] at h3
      exact Nat.lt_irrefl 0 h3
    · obtain ⟨_, _, _, rfl, _⟩ := (K.at_ h1).2.2.called rfl
      cases h2
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => absurd h clean, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq =>
      (K.seen.own_at hq).elim, fun i s k n args r ps hq _ => ?_,
    fun _ _ _ _ hq => (K.seen.own_at hq).elim, fun _ _ _ _ h => absurd h (K.seen.not_op rfl)⟩
  obtain ⟨h1, h2⟩ := hc hq
  exact ⟨fun q => by rw [h1 q], by rw [h2]⟩

end Gabbro.Core.Lang.M0a.OnS
