module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Images.ImagesP
public import Core.Trusted.Proofs.Ideal.IdealSound

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  Relations and step classifications for the `RefinesIdealS` refuter
  (NV:235, index `10`, gadget in `ImagesP`): transitivity of the register
  and memory relations, the classification of environment steps, the
  impossibility of a nonempty counted path of any context but `0`, and the
  characterization of `Done` for the gadget thread.
-/

/-- The address of a gadget thread is at most `4`. -/
theorem phase10_rip_le {s : S.SState} (hs : Phase10 s) {t : S.Thread}
    (ht : s.threads 0 = some t) : t.rip ≤ 4 := by
  obtain ⟨t0, b0, hthreads, hbuf0, hdone0, hblocked0, hentry0, hflushing0, -, -, hphase⟩ := hs
  have ht0 : t = t0 := Option.some.inj (ht.symm.trans ((hthreads 0).trans (by simp)))
  subst ht0
  rcases hphase with ⟨hrip, -⟩ | ⟨hrip, -⟩ | ⟨hrip, -⟩ | ⟨hrip, -⟩ | ⟨hrip, -⟩ <;> omega

/-- The word at `60` of a gadget memory is its byte `b`. -/
theorem read64_memR10 {m : S.Bytes} {b : Nat} (hm : MemR10 m b) (hb : b < 256) :
    S.read64 m 60 = b := by
  obtain ⟨h60, hrest⟩ := hm
  simp only [S.read64]
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, h60,
    hrest 61 (by omega) (by omega), hrest 62 (by omega) (by omega),
    hrest 63 (by omega) (by omega), hrest 64 (by omega) (by omega),
    hrest 65 (by omega) (by omega), hrest 66 (by omega) (by omega),
    hrest 67 (by omega) (by omega), Nat.mod_eq_of_lt hb, Nat.zero_mod, zero_mul,
    pow_zero, mul_one, Nat.add_zero]

/-- A thread with empty buffer reads memory unchanged. -/
theorem view_nil10 {t : S.Thread} (hbuf : t.buf = []) (m : S.Bytes) : t.view m = m := by
  simp only [S.Thread.view, hbuf, List.foldl_nil]

/-- The register relation is reflexive. -/
theorem regRel10_refl {s : S.SState} (hs : Phase10 s) : RegRel10 s s := by
  intro ts tt h1 h2
  have htt : tt = ts := Option.some.inj (h2.symm.trans h1)
  rw [htt]
  refine ⟨Nat.le_refl _, ?_, ?_⟩ <;>
    simp only [show ¬ (ts.rip ≤ 1 ∧ 2 ≤ ts.rip) by omega,
      show ¬ (ts.rip ≤ 2 ∧ 3 ≤ ts.rip) by omega, ↓reduceIte]

/-- The memory relation is reflexive. -/
theorem memRel10_refl {s : S.SState} : MemRel10 s s := by
  intro ts tt h1 h2
  have htt : tt = ts := Option.some.inj (h2.symm.trans h1)
  subst htt
  refine ⟨fun _ => rfl, fun _ => ⟨fun _ => rfl, fun hle => by omega⟩⟩

/-- The register and memory relations compose. -/
theorem rel10_trans {s u t : S.SState} (hs : Phase10 s) (hu : Phase10 u) (ht : Phase10 t)
    (h1 : RegRel10 s u) (h2 : RegRel10 u t) (hm1 : MemRel10 s u) (hm2 : MemRel10 u t) :
    RegRel10 s t ∧ MemRel10 s t := by
  have hu2 := hu
  obtain ⟨tu, -, huthreads, -, -, -, -, -, -, -, -⟩ := hu
  have htu : u.threads 0 = some tu := by
    have h := huthreads 0
    simp only [↓reduceIte] at h
    exact h
  have htu4 : tu.rip ≤ 4 := phase10_rip_le hu2 htu
  refine ⟨fun ts tt hts htt => ?_, fun ts tt hts htt => ?_⟩
  · obtain ⟨hmono1, hrdx1, hrcx1⟩ := h1 ts tu hts htu
    obtain ⟨hmono2, hrdx2, hrcx2⟩ := h2 tu tt htu htt
    obtain ⟨hmem1a, -⟩ := hm1 ts tu hts htu
    have hmono : ts.rip ≤ tt.rip := Nat.le_trans hmono1 hmono2
    have htt4 : tt.rip ≤ 4 := phase10_rip_le ht htt
    have hts4 : ts.rip ≤ 4 := phase10_rip_le hs hts
    refine ⟨hmono, ?_, ?_⟩
    · by_cases hc : ts.rip ≤ 1 ∧ 2 ≤ tt.rip
      · rw [if_pos hc]
        by_cases hc2 : tu.rip ≤ 1 ∧ 2 ≤ tt.rip
        · rw [if_pos hc2] at hrdx2
          rw [hrdx2]
          exact hmem1a (by omega)
        · rw [if_neg hc2] at hrdx2
          rw [hrdx2]
          rw [if_pos ⟨hc.1, by omega⟩] at hrdx1
          exact hrdx1
      · rw [if_neg hc]
        by_cases hc2 : tu.rip ≤ 1 ∧ 2 ≤ tt.rip
        · exfalso
          omega
        · rw [if_neg hc2] at hrdx2
          rw [hrdx2]
          by_cases hc1 : ts.rip ≤ 1 ∧ 2 ≤ tu.rip
          · exfalso
            omega
          · rw [if_neg hc1] at hrdx1
            exact hrdx1
    · by_cases hc : ts.rip ≤ 2 ∧ 3 ≤ tt.rip
      · rw [if_pos hc]
        by_cases hc2 : tu.rip ≤ 2 ∧ 3 ≤ tt.rip
        · rw [if_pos hc2] at hrcx2
          rw [hrcx2]
          exact hmem1a (by omega)
        · rw [if_neg hc2] at hrcx2
          rw [hrcx2]
          rw [if_pos ⟨hc.1, by omega⟩] at hrcx1
          exact hrcx1
      · rw [if_neg hc]
        by_cases hc2 : tu.rip ≤ 2 ∧ 3 ≤ tt.rip
        · exfalso
          omega
        · rw [if_neg hc2] at hrcx2
          rw [hrcx2]
          by_cases hc1 : ts.rip ≤ 2 ∧ 3 ≤ tu.rip
          · exfalso
            omega
          · rw [if_neg hc1] at hrcx1
            exact hrcx1
  · obtain ⟨hmono1, -, -⟩ := h1 ts tu hts htu
    obtain ⟨hmono2, -, -⟩ := h2 tu tt htu htt
    obtain ⟨hmem1a, hmem1b⟩ := hm1 ts tu hts htu
    obtain ⟨hmem2a, hmem2b⟩ := hm2 tu tt htu htt
    have htt4 : tt.rip ≤ 4 := phase10_rip_le ht htt
    have hts4 : ts.rip ≤ 4 := phase10_rip_le hs hts
    constructor
    · intro hle
      have hu3 : tu.rip ≤ 3 := by omega
      rw [hmem2a hle, hmem1a hu3]
    · intro h4
      constructor
      · intro hts4'
        have htu4' : tu.rip = 4 := by omega
        rw [(hmem2b h4).1 htu4']
        exact (hmem1b htu4').1 hts4'
      · intro hle
        by_cases htu4' : tu.rip = 4
        · rw [(hmem2b h4).1 htu4', (hmem1b htu4').2 hle]
        · exact (hmem2b h4).2 (by omega)

/-- The actor of an execution label is its thread. -/
theorem actor_exec10 {img : S.SImage} {os : S.Os} {hw : S.SHw} {s : S.SState} {k rip : Nat} :
    (S.implS img os hw).actor s
      (some (S.SEv.exec k rip, S.touchedWords img os s (S.SEv.exec k rip))) = some k := rfl

/-- The actor of a call label is its thread. -/
theorem actor_call10 {img : S.SImage} {os : S.Os} {hw : S.SHw} {s : S.SState}
    {k n r : Nat} {args : List Nat} {ps : List S.Pending} :
    (S.implS img os hw).actor s
      (some (S.SEv.call k n args r ps, S.touchedWords img os s (S.SEv.call k n args r ps))) =
      some k := rfl

/-- The actor of a flush label is its thread. -/
theorem actor_flush10 {img : S.SImage} {os : S.Os} {hw : S.SHw} {s : S.SState} {k a : Nat} :
    (S.implS img os hw).actor s
      (some (S.SEv.flush k a, S.touchedWords img os s (S.SEv.flush k a))) = some k := rfl

/-- The actor of a trap label is its thread. -/
theorem actor_trap10 {img : S.SImage} {os : S.Os} {hw : S.SHw} {s : S.SState} {k : Nat} :
    (S.implS img os hw).actor s
      (some (S.SEv.trap k, S.touchedWords img os s (S.SEv.trap k))) = some k := rfl

/-- The actor of a wait label is its thread. -/
theorem actor_wait10 {img : S.SImage} {os : S.Os} {hw : S.SHw} {s : S.SState} {k : Nat} :
    (S.implS img os hw).actor s
      (some (S.SEv.wait k, S.touchedWords img os s (S.SEv.wait k))) = some k := rfl

/-- The environment steps of S from a weak gadget state, with the hardware
    faults off and no buffer sampling: a transient run, an outside write, an
    eviction, an outside read, or an offer. -/
theorem step10_env {img : S.SImage} {os : S.Os} {hw : S.SHw}
    (hcrash : hw.crashes = false) (hfault : hw.faults = false) (hcpu : hw.cpuFaults = false)
    (hsamp : hw.sampling = false) (hspecf : hw.specFollowsCode = true)
    {s : S.SState} {e : S.SEv} {u : S.SState}
    (hstep : S.SStep img.code os hw s e u) (hs : Weak10 s)
    (hactor : (S.implS img os hw).actor s (some (e, S.touchedWords img os s e)) = none) :
    Weak10 u ∧ u.threads 0 = s.threads 0 ∧ u.flushing = s.flushing ∧
      ((∃ k sc obs, e = .spec k sc obs) ∨ (∃ party a v, e = .outside party a v) ∨
        (∃ w, e = .evict w) ∨ (∃ party a, e = .outsideRead party a) ∨
        (∃ k n, e = .offer k n)) ∧ (u.mem = s.mem ∨ ∃ party a v, e = .outside party a v ∧
        u.mem = S.setByte s.mem a v) := by
  obtain ⟨t, hthreads, hbuf, hdone, hblocked, hentry, hrip, hflushing⟩ := hs
  have hweak : ∀ {u : S.SState}, u.threads = s.threads → u.flushing = s.flushing →
      Weak10 u := by
    intro u' hth hfl
    refine ⟨t, fun j => ?_, hbuf, hdone, hblocked, hentry, hrip, ?_⟩
    · rw [hth]
      exact hthreads j
    · rw [hfl]
      exact hflushing
  cases hstep with
  | exec hk _ _ _ _ _ _ _ _ =>
      rw [actor_exec10] at hactor
      cases hactor
  | drain hk hbufd =>
      rename_i k tpd pd rest
      by_cases hk0 : k = 0
      · subst hk0
        rw [hthreads 0] at hk
        simp only [↓reduceIte] at hk
        have hteq : t = tpd := Option.some.inj hk
        subst hteq
        rw [hbuf] at hbufd
        cases hbufd
      · have hkn := hthreads k
        rw [if_neg hk0] at hkn
        rw [hkn] at hk
        cases hk
  | call _ _ _ _ _ _ _ _ _ _ =>
      rw [actor_call10] at hactor
      cases hactor
  | flush _ _ _ _ _ =>
      rw [actor_flush10] at hactor
      cases hactor
  | evict =>
      exact ⟨hweak rfl rfl, rfl, rfl, Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)), Or.inl rfl⟩
  | crash hcr =>
      rw [hcr] at hcrash
      cases hcrash
  | fault hf _ =>
      rw [hf] at hfault
      cases hfault
  | glitch hg _ _ _ _ =>
      rw [hg] at hcpu
      cases hcpu
  | spec _ _ _ _ =>
      exact ⟨hweak rfl rfl, rfl, rfl, Or.inl ⟨_, _, _, rfl⟩, Or.inl rfl⟩
  | outside _ =>
      exact ⟨hweak rfl rfl, rfl, rfl, Or.inr (Or.inl ⟨_, _, _, rfl⟩),
        Or.inr ⟨_, _, _, rfl, rfl⟩⟩
  | outsideRead =>
      exact ⟨hweak rfl rfl, rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))),
        Or.inl rfl⟩
  | sampled h1 _ _ _ =>
      rw [hsamp, hspecf] at h1
      rcases h1 with h | h
      · cases h
      · cases h.1
  | trap _ _ _ _ _ =>
      rw [actor_trap10] at hactor
      cases hactor
  | flushDone hmem =>
      rw [hflushing] at hmem
      cases hmem
  | wait _ _ _ _ _ =>
      rw [actor_wait10] at hactor
      cases hactor
  | splitTrap _ _ _ _ _ _ _ =>
      rw [actor_trap10] at hactor
      cases hactor
  | outsideOffer _ _ _ _ =>
      exact ⟨hweak rfl rfl, rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩))),
        Or.inl rfl⟩
  | udTrap _ _ _ _ =>
      rw [actor_trap10] at hactor
      cases hactor

end Gabbro.Core.Goal.M1.RefS
