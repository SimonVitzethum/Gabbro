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
  have ht0 : t = t0 := Option.some.inj (ht.symm.trans ((hthreads 0).trans (by simp only [↓reduceIte])))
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

/-- The actor of a stopNow label is its target thread. -/
theorem actor_stopNow10 {img : S.SImage} {os : S.Os} {hw : S.SHw} {s : S.SState} {j k : Nat} :
    (S.implS img os hw).actor s
      (some (S.SEv.stopNow j k, S.touchedWords img os s (S.SEv.stopNow j k))) = some j := rfl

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
  obtain ⟨t, hthreads, hbuf, hdone, hblocked, hentry, hrip, hflushing, hstopping⟩ := hs
  have hweak : ∀ {u : S.SState}, u.threads = s.threads → u.flushing = s.flushing →
      u.stopping = s.stopping → Weak10 u := by
    intro u' hth hfl hst
    refine ⟨t, fun j => ?_, hbuf, hdone, hblocked, hentry, hrip, ?_, ?_⟩
    · rw [hth]
      exact hthreads j
    · rw [hfl]
      exact hflushing
    · rw [hst]
      exact hstopping
  cases hstep with
  | exec hk _ _ _ _ _ _ _ _ _ =>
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
  | call _ _ _ _ _ _ _ _ _ _ _ =>
      rw [actor_call10] at hactor
      cases hactor
  | flush _ _ _ _ _ _ =>
      rw [actor_flush10] at hactor
      cases hactor
  | evict =>
      exact ⟨hweak rfl rfl rfl, rfl, rfl, Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)), Or.inl rfl⟩
  | crash hcr =>
      rw [hcr] at hcrash
      cases hcrash
  | fault hf _ =>
      rw [hf] at hfault
      cases hfault
  | glitch hg _ _ _ _ _ =>
      rw [hg] at hcpu
      cases hcpu
  | spec _ _ _ _ _ =>
      exact ⟨hweak rfl rfl rfl, rfl, rfl, Or.inl ⟨_, _, _, rfl⟩, Or.inl rfl⟩
  | outside _ =>
      exact ⟨hweak rfl rfl rfl, rfl, rfl, Or.inr (Or.inl ⟨_, _, _, rfl⟩),
        Or.inr ⟨_, _, _, rfl, rfl⟩⟩
  | outsideRead =>
      exact ⟨hweak rfl rfl rfl, rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))),
        Or.inl rfl⟩
  | sampled h1 _ _ _ =>
      rw [hsamp, hspecf] at h1
      rcases h1 with h | h
      · cases h
      · cases h.1
  | trap _ _ _ _ _ _ =>
      rw [actor_trap10] at hactor
      cases hactor
  | flushDone hmem =>
      rw [hflushing] at hmem
      cases hmem
  | wait _ _ _ _ _ _ =>
      rw [actor_wait10] at hactor
      cases hactor
  | splitTrap _ _ _ _ _ _ _ _ =>
      rw [actor_trap10] at hactor
      cases hactor
  | outsideOffer _ _ _ _ =>
      exact ⟨hweak rfl rfl rfl, rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩))),
        Or.inl rfl⟩
  | udTrap _ _ _ _ _ =>
      rw [actor_trap10] at hactor
      cases hactor
  | stopNow _ _ _ _ =>
      rw [actor_stopNow10] at hactor
      cases hactor

/-- The actor of an S label is the thread of its event. -/
theorem actor_thread10 {img : S.SImage} {os : S.Os} {hw : S.SHw}
    {s : (S.implS img os hw).State}
    {e : S.SEv} {ws : List (Nat × Nat × Nat)} :
    (S.implS img os hw).actor s (some (e, ws)) = e.thread := rfl

/-- Only fault and glitch labels are errors. -/
theorem error10 {img : S.SImage} {os : S.Os} {hw : S.SHw}
    {s : (S.implS img os hw).State}
    {e : S.SEv} {ws : List (Nat × Nat × Nat)}
    (h1 : ∀ a v, e ≠ S.SEv.fault a v) (h2 : ∀ k r v, e ≠ S.SEv.glitch k r v) :
    (S.implS img os hw).error (some (e, ws)) = false := by
  cases e with
  | fault a v => exact absurd rfl (h1 a v)
  | glitch k r v => exact absurd rfl (h2 k r v)
  | exec k rip => rfl
  | call k n args r ps => rfl
  | drain k p => rfl
  | flush k a => rfl
  | evict w => rfl
  | crash => rfl
  | spec k sc obs => rfl
  | outside party a v => rfl
  | outsideRead party a => rfl
  | sampled src v => rfl
  | trap k => rfl
  | flushDone k a => rfl
  | wait k => rfl
  | offer k n => rfl
  | stopNow j k => rfl

/-- Only spec and buffer/register/flags sample labels are probes. -/
theorem probe10 {img : S.SImage} {os : S.Os} {hw : S.SHw}
    {s : (S.implS img os hw).State}
    {e : S.SEv} {ws : List (Nat × Nat × Nat)}
    (h1 : ∀ k sc obs, e ≠ S.SEv.spec k sc obs)
    (h2 : ∀ j r v, e ≠ S.SEv.sampled (S.Src.reg j r) v)
    (h3 : ∀ j p o v, e ≠ S.SEv.sampled (S.Src.buf j p o) v)
    (h4 : ∀ j v, e ≠ S.SEv.sampled (S.Src.flags j) v) :
    (S.implS img os hw).probe (some (e, ws)) = none := by
  cases e with
  | spec k sc obs => exact absurd rfl (h1 k sc obs)
  | sampled src v =>
      cases src with
      | reg j r => exact absurd rfl (h2 j r v)
      | buf j p o => exact absurd rfl (h3 j p o v)
      | flags j => exact absurd rfl (h4 j v)
      | stale i => rfl
      | key a st => rfl
      | zero => rfl
      | env v => rfl
      | quot => rfl
      | rem => rfl
      | mem a => rfl
  | exec k rip => rfl
  | call k n args r ps => rfl
  | drain k p => rfl
  | flush k a => rfl
  | evict w => rfl
  | crash => rfl
  | fault a v => rfl
  | glitch k r v => rfl
  | outside party a v => rfl
  | outsideRead party a => rfl
  | trap k => rfl
  | flushDone k a => rfl
  | wait k => rfl
  | offer k n => rfl
  | stopNow j k => rfl

/-- Only memory and stale sample labels are peeks. -/
theorem peek10 {img : S.SImage} {os : S.Os} {hw : S.SHw}
    {s : (S.implS img os hw).State}
    {e : S.SEv} {ws : List (Nat × Nat × Nat)}
    (h1 : ∀ a v, e ≠ S.SEv.sampled (S.Src.mem a) v)
    (h2 : ∀ i v, e ≠ S.SEv.sampled (S.Src.stale i) v) :
    (S.implS img os hw).peek (some (e, ws)) = false := by
  cases e with
  | sampled src v =>
      cases src with
      | mem a => exact absurd rfl (h1 a v)
      | stale i => exact absurd rfl (h2 i v)
      | buf j p o => rfl
      | reg j r => rfl
      | key a st => rfl
      | zero => rfl
      | env v => rfl
      | quot => rfl
      | rem => rfl
      | flags j => rfl
  | exec k rip => rfl
  | call k n args r ps => rfl
  | drain k p => rfl
  | flush k a => rfl
  | evict w => rfl
  | crash => rfl
  | fault a v => rfl
  | glitch k r v => rfl
  | spec k sc obs => rfl
  | outside party a v => rfl
  | outsideRead party a => rfl
  | trap k => rfl
  | flushDone k a => rfl
  | wait k => rfl
  | offer k n => rfl
  | stopNow j k => rfl

/-- The mid-run test of S is false outside drains, samples and evictions. -/
theorem midCan10 {img : S.SImage} {os : S.Os} {hw : S.SHw} {s : S.SState}
    {e : S.SEv} {ws : List (Nat × Nat × Nat)} {c : Nat}
    (h1 : ∀ k p, e ≠ S.SEv.drain k p) (h2 : ∀ src v, e ≠ S.SEv.sampled src v)
    (h3 : ∀ w, e ≠ S.SEv.evict w) :
    S.midSCan img os hw s (some (e, ws)) c = false := by
  cases e with
  | drain k p => exact absurd rfl (h1 k p)
  | sampled src v => exact absurd rfl (h2 src v)
  | evict w => exact absurd rfl (h3 w)
  | exec k rip => rfl
  | call k n args r ps => rfl
  | flush k a => rfl
  | crash => rfl
  | fault a v => rfl
  | glitch k r v => rfl
  | spec k sc obs => rfl
  | outside party a v => rfl
  | outsideRead party a => rfl
  | trap k => rfl
  | flushDone k a => rfl
  | wait k => rfl
  | offer k n => rfl
  | stopNow j k => rfl

/-- `Done` for the gadget thread characterizes address `3`: at every other
    gadget address its next step is silent. -/
theorem done10_rip {img : S.SImage} {os : S.Os} {hw : S.SHw}
    (hcode0 : img.code 0 = some (.movRI .rbx 60))
    (hcode1 : img.code 1 = some (.load .rdx ⟨.rbx, 0⟩))
    (hcode2 : img.code 2 = some (.load .rcx ⟨.rbx, 0⟩))
    (hcode4 : img.code 4 = some (.jmp 4))
    (hann : ∀ a, img.ann a = none)
    {s : S.SState} (hs : Weak10 s)
    (hdone : IdealRun.Done (S.implS img os hw) 0 s) :
    ∃ t, s.threads 0 = some t ∧ t.rip = 3 := by
  obtain ⟨t, hthreads, hbuf, hdone_t, hblocked, hentry, hrip4, -, hstopping⟩ := hs
  have ht0 : s.threads 0 = some t := by
    have h := hthreads 0
    simp only [↓reduceIte] at h
    exact h
  rcases (show t.rip = 0 ∨ t.rip = 1 ∨ t.rip = 2 ∨ t.rip = 3 ∨ t.rip = 4 by omega) with
    hrip | hrip | hrip | hrip | hrip
  · exfalso
    have hstep := step_movRI (img := img) (os := os) (hw := hw) ht0 hdone_t hblocked
      (by rw [hrip]; exact hcode0) (by omega)
      (fun m hm => by
        have hb : ((t.set .rbx 60).next).buf = [] := hbuf
        rw [hb]
        simp only [List.length_nil]
        omega) (by rw [hstopping]; exact List.not_mem_nil)
    have hvis := hdone (some (S.SEv.exec 0 t.rip, S.touchedWords img os s (S.SEv.exec 0 t.rip)))
      (execSucc s 0 (t.set .rbx 60).next s.mem) ⟨S.SEv.exec 0 t.rip, rfl, hstep⟩ actor_exec10
    rw [hrip] at hvis
    have hvf : (S.implS img os hw).visible
        (some (S.SEv.exec 0 0, S.touchedWords img os s (S.SEv.exec 0 0))) = false := by
      show S.SEv.visibleB img (S.SEv.exec 0 0) = false
      simp only [S.SEv.visibleB, hcode0]
    rw [hvf] at hvis
    cases hvis
  · exfalso
    have hstep := step_load (img := img) (os := os) (hw := hw) ht0 hdone_t hblocked
      (by rw [hrip]; exact hcode1)
      (by simp only [S.Mem.encodable, decide_eq_true_eq]; exact Or.inl (by omega))
      (fun m hm => by
        have hb : ((t.set .rdx (S.read64 (t.view s.mem) (t.addr ⟨.rbx, 0⟩))).next).buf =
            [] := hbuf
        rw [hb]
        simp only [List.length_nil]
        omega) (by rw [hstopping]; exact List.not_mem_nil)
    have hvis := hdone (some (S.SEv.exec 0 t.rip, S.touchedWords img os s (S.SEv.exec 0 t.rip)))
      (execSucc s 0 (t.set .rdx (S.read64 (t.view s.mem) (t.addr ⟨.rbx, 0⟩))).next s.mem)
      ⟨S.SEv.exec 0 t.rip, rfl, hstep⟩ actor_exec10
    rw [hrip] at hvis
    have hvf : (S.implS img os hw).visible
        (some (S.SEv.exec 0 1, S.touchedWords img os s (S.SEv.exec 0 1))) = false := by
      show S.SEv.visibleB img (S.SEv.exec 0 1) = false
      simp only [S.SEv.visibleB, hcode1, hann]
      rfl
    rw [hvf] at hvis
    cases hvis
  · exfalso
    have hstep := step_load (img := img) (os := os) (hw := hw) ht0 hdone_t hblocked
      (by rw [hrip]; exact hcode2)
      (by simp only [S.Mem.encodable, decide_eq_true_eq]; exact Or.inl (by omega))
      (fun m hm => by
        have hb : ((t.set .rcx (S.read64 (t.view s.mem) (t.addr ⟨.rbx, 0⟩))).next).buf =
            [] := hbuf
        rw [hb]
        simp only [List.length_nil]
        omega) (by rw [hstopping]; exact List.not_mem_nil)
    have hvis := hdone (some (S.SEv.exec 0 t.rip, S.touchedWords img os s (S.SEv.exec 0 t.rip)))
      (execSucc s 0 (t.set .rcx (S.read64 (t.view s.mem) (t.addr ⟨.rbx, 0⟩))).next s.mem)
      ⟨S.SEv.exec 0 t.rip, rfl, hstep⟩ actor_exec10
    rw [hrip] at hvis
    have hvf : (S.implS img os hw).visible
        (some (S.SEv.exec 0 2, S.touchedWords img os s (S.SEv.exec 0 2))) = false := by
      show S.SEv.visibleB img (S.SEv.exec 0 2) = false
      simp only [S.SEv.visibleB, hcode2, hann]
      rfl
    rw [hvf] at hvis
    cases hvis
  · exact ⟨t, ht0, hrip⟩
  · exfalso
    have hstep := step_jmp (img := img) (os := os) (hw := hw) ht0 hdone_t hblocked
      (by rw [hrip]; exact hcode4)
      (fun m hm => by
        have hb : ({ t with rip := 4 } : S.Thread).buf = [] := hbuf
        rw [hb]
        simp only [List.length_nil]
        omega) (by rw [hstopping]; exact List.not_mem_nil)
    have hvis := hdone (some (S.SEv.exec 0 t.rip, S.touchedWords img os s (S.SEv.exec 0 t.rip)))
      (execSucc s 0 { t with rip := 4 } s.mem) ⟨S.SEv.exec 0 t.rip, rfl, hstep⟩ actor_exec10
    rw [hrip] at hvis
    have hvf : (S.implS img os hw).visible
        (some (S.SEv.exec 0 4, S.touchedWords img os s (S.SEv.exec 0 4))) = false := by
      show S.SEv.visibleB img (S.SEv.exec 0 4) = false
      simp only [S.SEv.visibleB, hcode4]
    rw [hvf] at hvis
    cases hvis

end Gabbro.Core.Goal.M1.RefS
