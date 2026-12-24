module

public import Core.Trusted.Proofs.Asked
public import Core.Trusted.Proofs.Solo.Safe
public import Core.Trusted.Axiomatic.Reach

/-
  The bounds of a solo execution whose program context does its duty: memory within the declared limit
  (`Dutiful.memory`), typed accesses, outside parties cleared, and the guarantees about forms the text does not have.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x : Execution} {hw : Hw} {B : Nat} {outside : Ctx → Bool}

theorem latest : ∀ {cs : List Nat}, cs ≠ [] → ∃ a ∈ cs, ∀ b ∈ cs, b ≤ a
  | [], h => absurd rfl h
  | [a], _ => ⟨a, List.mem_cons_self, fun b hb => Nat.le_of_eq (List.mem_singleton.mp hb)⟩
  | a :: b :: cs, _ => by
    obtain ⟨m, h1, h2⟩ := latest (List.cons_ne_nil b cs)
    rcases Nat.le_total a m with h | h
    · exact ⟨m, List.mem_cons_of_mem _ h1, fun c hc => (List.mem_cons.mp hc).elim (fun e => e ▸ h) (h2 c)⟩
    · exact ⟨a, List.mem_cons_self, fun c hc => (List.mem_cons.mp hc).elim (fun e => Nat.le_of_eq e) fun hc =>
        Nat.le_trans (h2 c hc) h⟩

theorem slot_fits {b l m : Nat} (h1 : b ≤ l) (h2 : l < b + m) : l - b < m ∧ l - b + 1 ≤ m := by omega

variable (D : Dutiful x hw B)
include D

/-- The cells of the program context in use never take more than the limit. -/
theorem Dutiful.memory {limit : Nat → Option Nat} (hl : ∀ d lim, limit d = some lim → d = 0 ∧ B ≤ lim)
    (hd : ∀ i e, x.event i = some e → e.ofHw = false → e.ctx ≠ 0 → x.domain0 e.ctx ≠ 0) : MemoryWithin x limit := by
  have S := D.solo
  intro i d lim hlim cs hn hcs
  obtain ⟨rfl, hB⟩ := hl _ _ hlim
  by_cases hne : cs = []
  · subst hne; exact Nat.zero_le _
  have mine : ∀ a ∈ cs, ∃ b m g, x.Mine a b m g ∧ (x.LiveAt i b g ∨ a = i) ∧ ¬ x.CrashBetween a i := fun a ha => by
    obtain ⟨c, b, m, g, l, k, pu, du, ly, shp, h1, -, h2, h3⟩ := hcs a ha
    refine ⟨b, m, g, ?_, h2, h3⟩
    rcases h1 with h1 | ⟨_, h1⟩
    · rcases S.ev _ _ h1 with h' | h' | h'
      · cases h'; exact ⟨_, _, _, h1⟩
      · generalize ho : (0 : Nat) = o at h1 h'
        cases h' with
        | alloc _ _ _ _ _ _ hc => exact absurd ho.symm (hd _ _ h1 rfl hc)
      · cases h'
    · exact False.elim (S.usual h1)
  obtain ⟨a, ha, hmax⟩ := latest hne
  obtain ⟨b, m, g, h1, h2, h3⟩ := mine a ha
  obtain ⟨o, du, shp, he⟩ := id h1
  obtain ⟨-, z, hz, h4⟩ := D.own _ _ he rfl rfl
  have hai : a = i ∨ Hb x a i := h2.symm.imp_right fun ⟨a', _, _, _, _, _, h5, h6, _⟩ => by
    obtain ⟨_, hc⟩ := h1.created S
    cases S.same hc h5
    exact h6
  have hle : a ≤ i := hai.elim Nat.le_of_eq fun h => Nat.le_of_lt (S.wf.hbForward _ _ h)
  have h5 := h4 (cs.erase a) (hn.erase a) fun a' ha' => by
    obtain ⟨hne', ha'⟩ := (hn.mem_erase_iff).mp ha'
    obtain ⟨b', m', g', h5, h6, h7⟩ := mine a' ha'
    have hlt := Nat.lt_of_le_of_ne (hmax a' ha') hne'
    have up : ∀ k, a' < k → k < a → ¬ x.Down k := fun k hk hk' hdn => by
      refine h7 ⟨k, hdn, S.wf.hbDown hdn hk, ?_⟩
      have := S.wf.downHb hdn he hk'
      exact hai.elim (fun h => h ▸ this) this.trans
    refine ⟨hz.within hlt h5.up up, b', m', g', h5, hlt, up, fun f hf hfr => ?_⟩
    rcases h6 with ⟨_, _, _, _, _, _, _, -, -, hl⟩ | rfl
    · rcases hl f (S.ends.mpr hfr) with rfl | hl
      · exact Nat.not_lt.mpr hle hf
      · exact Nat.not_lt.mpr hle (Nat.lt_trans (S.wf.hbForward _ _ hl) hf)
    · exact Nat.not_lt.mpr hle hlt
  have h6 : x.allocSize a = m := by rw [Execution.allocSize, he]
  have h7 := ((List.perm_cons_erase ha).map x.allocSize).sum_nat
  rw [List.map_cons, List.sum_cons, h6, Nat.add_comm] at h7
  rw [h7]
  exact Nat.le_trans h5 hB

theorem Dutiful.stores : StoresWithinLabel x :=
  ⟨fun _ _ _ _ _ he _ _ _ => by rw [(D.reached he).2.1]; exact Nat.zero_and _,
    fun _ _ _ he => False.elim (D.solo.usual he)⟩

theorem Dutiful.clauses : ClausesKept x := fun i c b he => by
  rcases D.solo.ev _ _ he with h' | h' | h' <;> cases h'
  obtain ⟨-, _, -, h⟩ := D.own _ _ he rfl rfl
  exact h

theorem Dutiful.cleared {clearance : Ctx → Nat} {device : Ctx → Bool} {level : Nat → Nat}
    (ho : ∀ i e, x.event i = some e → e.ofHw = false → e.ctx ≠ 0 → outside e.ctx = true) :
    OutsideCleared x hw outside clearance device level := by
  have S := D.solo
  have no : ∀ {i c d h}, ((∃ a shp, x.event i = some (.grant c d h a shp)) ∨ ∃ shp,
    x.event i = some (.share c d h shp)) →
      ¬ outside c = false := fun h h' => by
    have hc := (S.grants h).1
    rcases h with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases (ho _ _ h rfl hc).symm.trans h'
  refine ⟨fun i c d h he hc _ => ?_, fun i c d h he hc _ _ => (no he hc).elim, fun _ _ _ _ he => False.elim (S.usual he),
    fun _ _ _ _ _ he => False.elim (S.usual he)⟩
  rcases he with he | he | ⟨-, _, _, _, _, he, -⟩
  · exact (no (.inl he) hc).elim
  · exact (no (.inr he) hc).elim
  · exact False.elim (S.usual he)

theorem Dutiful.typed : Typed x := by
  have S := D.solo
  have none_ : ∀ {b n : Nat} {P : Prop}, x.durRegion = some (b, n) → P := fun h => by cases S.dur.symm.trans h
  refine ⟨fun i h e a d he => ?_, fun i c h d shp he => .inl (D.freed he).2.1, fun _ _ _ he => False.elim (S.usual he),
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => none_ h, fun _ _ _ _ _ _ _ _ _ _ _ _ _ he => False.elim (S.usual he),
    fun _ _ _ he => S.usual he, fun _ _ _ he => S.usual he, fun _ _ _ _ _ _ _ he => S.usual he,
    fun _ _ _ _ he => S.usual he, fun _ _ _ _ he => S.usual he, fun _ _ _ _ _ _ _ _ _ _ he => False.elim (S.usual he),
    fun _ _ _ he => False.elim (S.usual he), fun _ _ he => False.elim (S.usual he),
    fun _ _ _ _ he => False.elim (S.usual he), fun _ _ _ he => S.usual he, fun _ _ _ he => S.usual he,
    fun _ _ _ _ he => S.usual he, fun _ _ _ he => False.elim (S.usual he), fun i c b m g o l k pu du ly shp he => ?_,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ he => False.elim (S.usual he), fun _ _ _ he => S.usual he⟩
  · obtain ⟨-, -, -, n, m, h1, h2, h3, h4, h5, h6, h7⟩ := D.reached he
    have hlt := S.wf.hbForward _ _ h2
    obtain ⟨hoff, fit⟩ := slot_fits h6 h7
    rcases h1 with ⟨hc, _, _, _, h1⟩ | ⟨hc, _, _, _, hk, -, h1, -⟩
    · refine ⟨n, _, m, _, _, _, _, _, _, _, .inl h1, hlt, h6, ?_, ?_, ?_, fun _ h => by cases h⟩ <;>
        rcases S.ev _ _ he with h' | h' | h'
      · cases h' <;> rfl
      · cases h'; exact absurd hc ‹_›
      · cases h'
      · cases h' <;> exact Nat.one_pos
      · cases h'; exact absurd hc ‹_›
      · cases h'
      · cases h' <;> exact fit
      · cases h'; exact absurd hc ‹_›
      · cases h'
    · have ht : (0, 1) = (e.ty, e.width) := by
        rcases S.ev _ _ he with h' | h' | h'
        · cases h' <;> exact absurd rfl hc
        · cases h' with
          | access _ _ _ _ _ _ _ _ _ _ h8 _ _ =>
            obtain ⟨n', _, _, _, _, _, _, _, _, _, h8, -, h9⟩ := h8
            cases S.same (.inl ⟨_, _, _, _, h8⟩) (.inl ⟨_, _, _, _, h1⟩)
            injection Option.some.inj (h8.symm.trans h1) with _ _ h10 _ _ _ _ _ _ h11
            subst h10 h11
            have hlive : ¬ x.EndedBefore h.base h.gen i := fun ⟨r, hr, h10⟩ => by
              obtain ⟨_, _, _, _, _, _, _, -, -, hl⟩ := h5
              rcases hl r h10 with rfl | hl
              · exact Nat.lt_irrefl _ hr
              · exact Nat.lt_asymm hr (S.wf.hbForward _ _ hl)
            have h12 := h9 hlive h6 h7
            rw [rawLayout, if_pos hoff] at h12
            rcases h12 with h12 | h12
            · cases h12
            · exact Option.some.inj h12
        · cases h'
      have hty : e.ty = 0 := (congrArg Prod.fst ht).symm
      have hwd : e.width = 1 := (congrArg Prod.snd ht).symm
      refine ⟨n, _, m, _, _, _, _, _, _, _, .inl h1, hlt, h6, ?_, ?_, ?_,
        fun _ h => by rcases hk with hk | hk <;> cases hk.symm.trans h⟩
      · rw [rawLayout, if_pos hoff, hty, hwd]
      · rw [hwd]; exact Nat.one_pos
      · rw [hwd]; exact fit
  · rcases S.ev _ _ he with h' | h' | h'
    · cases h'
      intro off ty w h1 h2
      cases h2
      exact ⟨Nat.one_pos, h1⟩
    · cases h'
      intro off ty w h1 h2
      rw [rawLayout, if_pos h1] at h2
      cases h2
      exact ⟨Nat.one_pos, h1⟩
    · cases h'

theorem Dutiful.protocols {protocol : Nat → Option (List (Nat × Nat × Nat))} (h : ∀ ch, protocol ch = none) :
    x.ProtocolsKept protocol := fun ch _ h' => by cases (h ch).symm.trans h'

theorem Dutiful.releases {release : Ctx → Nat → Bool} {reveal : Ctx → Nat} : x.ReleasesDeclared release reveal := by
  have S := D.solo
  refine ⟨fun i c m ch a he => ?_, fun c i j _ => ?_⟩
  · rcases S.ev _ _ he with h' | h' | h' <;> cases h'
  · refine Nat.le_trans (Nat.le_of_eq (List.countP_eq_zero.mpr fun k _ h => ?_)) (Nat.zero_le _)
    obtain ⟨-, h⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨e, he, h⟩ := (Option.any_eq_true ..).mp h
    have := S.usual he
    cases e <;> first | exact False.elim this | cases h

theorem Dutiful.askOnce : AskOnce x := fun j c q he => by
  have S := D.solo
  have hc : c = 0 := by rcases S.ev _ _ he with h' | h' | h' <;> cases h'; rfl
  subst hc
  obtain ⟨-, z, hz, h1⟩ := D.own _ _ he rfl rfl
  refine Nat.le_trans (Nat.le_of_eq (List.countP_eq_zero.mpr fun k hk h => ?_)) (Nat.zero_le _)
  have hk := List.mem_range.mp hk
  split at h
  · rename_i c' q' he'
    obtain ⟨h, h2⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.mp h
    cases beq_iff_eq.mp h3
    cases beq_iff_eq.mp h4
    rw [Bool.not_eq_true', decide_eq_false_iff_not, S.wf.cutBefore ((S.wf.domain _).mp (Option.isSome_iff_exists.mpr
      ⟨_, he⟩)), S.wf.crash_iff he] at h2
    exact h1 k (hz.within hk (S.not_down he' rfl) fun u h5 h6 h7 => h2 ⟨u, h7, h5, h6⟩) hk he'
  · cases h

theorem Dutiful.scoped (ho : ∀ i e, x.event i = some e → e.ofHw = false → e.ctx ≠ 0 → outside e.ctx = true) :
    CrashScoped x outside none := by
  have S := D.solo
  refine ⟨fun i e c h he hu hc a m g l k pu hcr => ?_, fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h⟩
  rcases hu with hu | ⟨d, a', shp, rfl⟩ | ⟨d, shp, rfl⟩
  · obtain ⟨-, -, -, -, n, m', h1, h2, h3⟩ := D.uses he hu
    obtain ⟨_, _, _, _, hcr'⟩ := S.cell (h1.imp And.right And.right)
    cases S.same hcr hcr'
    exact S.no_crash h3
  · cases (ho _ _ he rfl (S.grants (.inl ⟨_, _, he⟩)).1).symm.trans hc
  · cases (ho _ _ he rfl (S.grants (.inr ⟨_, he⟩)).1).symm.trans hc

theorem Dutiful.faithful : FaithfulB x := by
  have S := D.solo
  refine ⟨fun j h e a d he hk hr => ⟨?_, S.rt.fresh j h e a d he (by rw [hk]; exact fun h => by cases h) hr⟩,
    fun j h e a d w he hw' => S.rt.coherent j h e a d w he hw', S.rt.partsInLine⟩
  have key : ReadValue x e.loc e.rf e.value := by
    rcases S.ev _ _ he with h' | h' | h'
    · cases h' with
      | load _ _ _ _ _ h => exact h
      | store => cases hk
    · cases h' with
      | access _ _ _ _ _ _ h => exact h hk
    · cases h'
  rw [hr] at key
  rw [(S.whole he).1, Bytes.keep_whole]
  exact key

/-- The program context speaks on declared channels within its declared reach. -/
theorem Dutiful.reach {reach : Ctx → Option (List Nat × List Nat)} {channel : Nat → Option (Ctx × Nat)}
    {random : Nat → List Nat} (hr : ∀ c, c ≠ 0 → reach c = none)
    (h1 : ∀ i m ch, x.event i = some (.send 0 m ch false none) → (channel ch).isSome = true ∧
      ∀ r, reach 0 = some r → ch ∈ r.1)
    (h2 : ∀ i q, x.event i = some (.ask 0 q) → (channel q).isSome = true ∧ ∀ r, reach 0 = some r → q ∈ r.2) :
    x.ReachKept reach outside channel random := fun i e he => by
  have none_ : ∀ {c : Ctx} {P : Prop}, c ≠ 0 → ∀ r, reach c = some r → P := fun hc r h => by
    cases (hr _ hc).symm.trans h
  rcases D.solo.ev _ _ he with h' | h' | h'
  · cases h' with
    | send m ch => exact ⟨fun _ => (h1 i m ch he).1, (h1 i m ch he).2⟩
    | ask q => exact ⟨fun _ _ => (h2 i q he).1, (h2 i q he).2⟩
    | _ => exact trivial
  · cases h' with
    | grant _ _ _ hc => exact none_ hc
    | share _ _ _ hc => exact none_ hc
    | _ => exact trivial
  · cases h' <;> exact trivial

theorem Dutiful.silent (h : ∀ c, outside c = false → ∃ evs, x.EventsOf c evs) : PreemptSilent x outside := fun c hc =>
    by
  obtain ⟨evs, h⟩ := h c hc
  exact ⟨evs, h, fun _ _ _ _ he => False.elim (D.solo.usual he), fun _ _ _ _ he => False.elim (D.solo.usual he)⟩

/-- No program context reads and writes in one access, and there is no device. -/
theorem Dutiful.registers {device : Ctx → Bool} (hd : ∀ c, device c = false) : RegistersKept x device outside :=
  fun i _ e _ _ he => ⟨fun h => absurd ((hd e.ctx).symm.trans h) Bool.false_ne_true, fun _ _ hk => by
    rcases D.solo.ev i _ he with h | h | h
    · cases h <;> rcases hk with hk | hk <;> cases hk
    · cases h with
      | access _ _ _ hk' _ _ _ _ _ _ _ _ _ hx =>
        rcases hk with hk | hk
        · rcases hk' with h | h <;> cases h.symm.trans hk
        · rw [hx] at hk
          cases hk
    · cases h⟩

theorem Dutiful.unlocked {holdLimit : Nat → Option Nat} : HoldWithin x holdLimit ∧ LockRanked x ∧ LockFifo x := by
  have S := D.solo
  exact ⟨fun _ _ _ _ _ he => False.elim (S.usual he), fun _ _ _ _ _ _ _ he => False.elim (S.usual he),
    fun _ _ _ _ _ he => False.elim (S.usual he), fun _ _ _ _ _ _ _ he => False.elim (S.usual he),
    fun _ _ _ _ he => False.elim (S.usual he), fun _ _ _ _ he => False.elim (S.usual he)⟩

theorem Dutiful.alone {device : Ctx → Bool} {sw : Nat → Nat → Bool} : SpawnsConfined x device ∧ x.SwitchesDeclared sw ∧
    JoinEnded x := by
  have S := D.solo
  exact ⟨⟨fun _ _ _ he => S.usual he, fun _ _ _ _ _ _ _ he => False.elim (S.usual he),
    fun _ _ _ _ _ he => False.elim (S.usual he)⟩, ⟨fun _ _ _ _ he => False.elim (S.usual he),
    fun _ _ _ _ he => False.elim (S.usual he)⟩, fun _ _ _ he => False.elim (S.usual he)⟩

theorem Dutiful.erases : ErasesOrdered x := by
  have S := D.solo
  exact ⟨fun _ _ _ _ _ _ _ _ _ he => False.elim (S.usual he), fun _ _ _ _ _ _ _ _ he h =>
      (h.elim (S.memory he).1 (S.memory he).2).elim, fun _ _ _ _ _ he _ h => ((S.memory he).2 h).elim,
    fun _ _ _ _ _ _ _ _ he => False.elim (S.usual he), fun _ _ _ _ _ _ he => False.elim (S.usual he),
    fun _ _ _ _ _ _ _ _ he => False.elim (S.usual he), fun _ _ _ _ _ _ _ _ he => False.elim (S.usual he)⟩

end Gabbro.Core.Axiomatic
