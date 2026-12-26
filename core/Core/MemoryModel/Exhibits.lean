module

public import Core.MemoryModel.DRFSc

/-
  Allowed outcomes of the classic litmus shapes (PERFECT-MODEL §2.3, §8.6 item 3): concrete executions
  satisfying `Rc11ConsistentB`, exhibited here so that the prohibitions of `MemoryModel` have
  their allowed counterparts. The store-buffering execution below is consistent at relaxed
  orders: both reads read the initial write, no `sw` edge exists at `rlx`, and happens-before
  stays inside the two threads, so coherence has no backward `eco` edge to refuse. At `sc`
  orders the same shape is forbidden (`sb_sc_forbidden`, whose `psc` cycle the initial-read
  clause of `Rb` feeds). All events are accesses; handles point at the two locations 0 and 1.
-/

@[expose] public section

namespace Gabbro.Core.Ref

open Gabbro.Core.Axiomatic

/-- The four accesses of the store-buffering execution. -/
def sbEv0 : Ev := .access ⟨0, 0, true⟩
  { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
    ty := 0 } none 0

def sbEv1 : Ev := .access ⟨1, 0, false⟩
  { ctx := 0, kind := .read, loc := 1, order := .rlx, value := 0, rf := none, width := 1,
    ty := 0 } none 0

def sbEv2 : Ev := .access ⟨1, 0, true⟩
  { ctx := 1, kind := .write, loc := 1, order := .rlx, value := 1, rf := none, width := 1,
    ty := 0 } none 0

def sbEv3 : Ev := .access ⟨0, 0, false⟩
  { ctx := 1, kind := .read, loc := 0, order := .rlx, value := 0, rf := none, width := 1,
    ty := 0 } none 0

/-- The store-buffering execution: thread 0 writes location 0 then reads location 1, thread 1
    writes location 1 then reads location 0, all relaxed; both reads read the initial write
    (`rf = none`, value 0). Program order is inside each thread; there are no hand-overs. -/
def sbEx : Execution where
  size := 4
  event := fun i => match i with
    | 0 => some sbEv0
    | 1 => some sbEv1
    | 2 => some sbEv2
    | 3 => some sbEv3
    | _ + 4 => none
  po := fun i j => (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3)
  handoff := fun _ _ => False
  domain0 := fun _ => 0

theorem sbEx_event_cases {i : Nat} {e : Ev} (h : sbEx.event i = some e) :
    (i = 0 ∧ e = sbEv0) ∨ (i = 1 ∧ e = sbEv1) ∨ (i = 2 ∧ e = sbEv2) ∨
      (i = 3 ∧ e = sbEv3) := by
  cases i with
  | zero => exact Or.inl ⟨rfl, by cases h; rfl⟩
  | succ i =>
      cases i with
      | zero => exact Or.inr (Or.inl ⟨rfl, by cases h; rfl⟩)
      | succ i =>
          cases i with
          | zero => exact Or.inr (Or.inr (Or.inl ⟨rfl, by cases h; rfl⟩))
          | succ i =>
              cases i with
              | zero => exact Or.inr (Or.inr (Or.inr ⟨rfl, by cases h; rfl⟩))
              | succ i => cases h

theorem sbEx_lt {i : Nat} {e : Ev} (h : sbEx.event i = some e) : i < 4 := by
  cases sbEx_event_cases h with
  | inl h1 => rw [h1.1]; decide
  | inr h1 =>
      cases h1 with
      | inl h1 => rw [h1.1]; decide
      | inr h1 =>
          cases h1 with
          | inl h1 => rw [h1.1]; decide
          | inr h1 => rw [h1.1]; decide

theorem sbEx_domain : ∀ i, (sbEx.event i).isSome = true ↔ i < sbEx.size := by
  intro i
  cases i with
  | zero => exact ⟨fun _ => by decide, fun _ => rfl⟩
  | succ i =>
      cases i with
      | zero => exact ⟨fun _ => by decide, fun _ => rfl⟩
      | succ i =>
          cases i with
          | zero => exact ⟨fun _ => by decide, fun _ => rfl⟩
          | succ i =>
              cases i with
              | zero => exact ⟨fun _ => by decide, fun _ => rfl⟩
              | succ i =>
                  constructor
                  · intro h
                    cases h
                  · intro h
                    exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 4 _))

theorem sbEx_po_cases {i j : Nat} (h : sbEx.po i j) :
    (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) :=
  h

theorem sbEx_sw_false {i j : Nat} (h : Sw sbEx i j) : False := by
  cases h with
  | inl h =>
      obtain ⟨h1, e1, a1, d1, h2, e2, a2, d2, ha, hb, _hw, hrel, _hacq, _hrf⟩ := h
      rcases sbEx_event_cases ha with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;>
        cases h2 <;>
        exact (Bool.false_ne_true hrel).elim
  | inr h =>
      cases h with
      | inl hho => exact hho.elim
      | inr h =>
          cases h with
          | inl hsp =>
              obtain ⟨c, c', d, e, _hlt, hev, _hctx, _hcrash⟩ := hsp
              rcases sbEx_event_cases hev with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;>
                cases h2
          | inr h =>
              cases h with
              | inl hjo =>
                  obtain ⟨c, c', _shp, hev, _hjoin, _hcrash⟩ := hjo
                  rcases sbEx_event_cases hev with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ |
                    ⟨rfl, h2⟩ <;> cases h2
              | inr hpre =>
                  rcases hpre with ⟨_hlt, hp1 | hp2⟩ | hrv | hrv | hrv | hrv | hrv | hrv
                  · obtain ⟨c, c', hs, e, _shp, hev, _hpre, _hcrash⟩ := hp1
                    rcases sbEx_event_cases hev with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ |
                      ⟨rfl, h2⟩ <;> cases h2
                  · obtain ⟨c, c', hs, c'', _shp, hev, _hpre⟩ := hp2
                    rcases sbEx_event_cases hev with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ |
                      ⟨rfl, h2⟩ <;> cases h2
                  · obtain ⟨_, _, _, _, _, _, _, _, hev, -⟩ := hrv
                    rcases sbEx_event_cases hev with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ |
                      ⟨rfl, h2⟩ <;> cases h2
                  · obtain ⟨_, _, _, _, _, _, hev, -⟩ := hrv
                    rcases sbEx_event_cases hev with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ |
                      ⟨rfl, h2⟩ <;> cases h2
                  · obtain ⟨_, _, _, _, _, _, _, _, hev, -⟩ := hrv
                    rcases sbEx_event_cases hev with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ |
                      ⟨rfl, h2⟩ <;> cases h2
                  · obtain ⟨_, _, _, _, _, _, _, hev, -⟩ := hrv
                    rcases sbEx_event_cases hev with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ |
                      ⟨rfl, h2⟩ <;> cases h2
                  · obtain ⟨hh, ee, ll, hpdr, hj⟩ := hrv
                    rcases sbEx_event_cases hpdr.1 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ |
                      ⟨rfl, h2⟩ <;> cases h2
                  · rcases hrv with ⟨_, _, _, hi, -, -⟩ | ⟨_, _, _, _, _, _, hi, -, -, -⟩ |
                      ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, ⟨_, _, _, _, _, _, _, _, _, -, hi | ⟨_, hi⟩⟩,
                          -⟩ <;>
                      rcases sbEx_event_cases hi with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;> cases h2

theorem sbEx_hb_cases {i j : Nat} (h : Hb sbEx i j) :
    (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) := by
  induction h with
  | po hpo => exact sbEx_po_cases hpo
  | sw hsw => exact (sbEx_sw_false hsw).elim
  | trans _ _ ih1 ih2 =>
      cases ih1 with
      | inl h1 =>
          cases ih2 with
          | inl h2 =>
              rw [h1.2] at h2
              cases h2.1
          | inr h2 =>
              rw [h1.2] at h2
              cases h2.1
      | inr h1 =>
          cases ih2 with
          | inl h2 =>
              rw [h1.2] at h2
              cases h2.1
          | inr h2 => exact Or.inr ⟨h1.1, h2.2⟩

theorem sbEx_wellFormed : sbEx.WellFormed := by
  refine ⟨sbEx_domain, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j e1 e2 hpo hev1 hev2
    cases sbEx_po_cases hpo with
    | inl hp =>
        obtain ⟨rfl, rfl⟩ := hp
        cases hev1
        cases hev2
        rfl
    | inr hp =>
        obtain ⟨rfl, rfl⟩ := hp
        cases hev1
        cases hev2
        rfl
  · intro i hi
    cases sbEx_po_cases hi with
    | inl hp =>
        obtain ⟨rfl, h2⟩ := hp
        cases h2
    | inr hp =>
        obtain ⟨rfl, h2⟩ := hp
        cases h2
  · intro i j k hij hjk
    cases sbEx_po_cases hij with
    | inl hp =>
        obtain ⟨rfl, rfl⟩ := hp
        cases sbEx_po_cases hjk with
        | inl hp2 => cases hp2.1
        | inr hp2 => cases hp2.1
    | inr hp =>
        obtain ⟨rfl, rfl⟩ := hp
        cases sbEx_po_cases hjk with
        | inl hp2 => cases hp2.1
        | inr hp2 => cases hp2.1
  · intro i j e1 e2 hne hev1 hev2 hctx _hof1 _hof2
    rcases sbEx_event_cases hev1 with ⟨hc1, he1⟩ | ⟨hc1, he1⟩ | ⟨hc1, he1⟩ | ⟨hc1, he1⟩ <;>
      rcases sbEx_event_cases hev2 with ⟨hc2, he2⟩ | ⟨hc2, he2⟩ | ⟨hc2, he2⟩ | ⟨hc2, he2⟩ <;>
      cases hc1 <;> cases he1 <;> cases hc2 <;> cases he2 <;>
      first
        | exact absurd rfl hne
        | exact Or.inl (Or.inl ⟨rfl, rfl⟩)
        | exact Or.inl (Or.inr ⟨rfl, rfl⟩)
        | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        | exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        | cases hctx
  · intro i j e1 e2 _hpo hev1 hev2
    refine ⟨?_, ?_⟩
    · cases sbEx_event_cases hev1 with
      | inl hc => cases hc.2; rfl
      | inr hc =>
          cases hc with
          | inl hc => cases hc.2; rfl
          | inr hc =>
              cases hc with
              | inl hc => cases hc.2; rfl
              | inr hc => cases hc.2; rfl
    · cases sbEx_event_cases hev2 with
      | inl hc => cases hc.2; rfl
      | inr hc =>
          cases hc with
          | inl hc => cases hc.2; rfl
          | inr hc =>
              cases hc with
              | inl hc => cases hc.2; rfl
              | inr hc => cases hc.2; rfl
  · intro i j h
    exact h.elim
  · intro k i hk _
    rcases hk with hk | hk <;> rcases sbEx_event_cases hk with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;> cases h2
  · intro k j hk _ _
    rcases hk with hk | hk <;> rcases sbEx_event_cases hk with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;> cases h2
  · intro i j h
    induction h with
    | po hpo =>
        cases sbEx_po_cases hpo with
        | inl hp => obtain ⟨rfl, rfl⟩ := hp; decide
        | inr hp => obtain ⟨rfl, rfl⟩ := hp; decide
    | sw hsw => exact (sbEx_sw_false hsw).elim
    | trans _ _ ih1 ih2 => exact Nat.lt_trans ih1 ih2
  · intro i j h
    change (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) at h
    change i < 4 ∧ j < 4
    omega

theorem sbEx_rf_false {w r : Nat} (h : Rf sbEx w r) : False := by
  obtain ⟨h1, e1, a1, d1, hev, hrf⟩ := h
  rcases sbEx_event_cases hev with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;>
    cases h2 <;>
    cases hrf

theorem sbEx_readsFromReal : ReadsFromReal sbEx := by
  intro j h e a d i hev hrf
  exact (sbEx_rf_false ⟨h, e, a, d, hev, hrf⟩).elim

theorem sbEx_sourcesWrite : ∀ w r, Rf sbEx w r → IsWrite sbEx w :=
  fun _w _r hrf => (sbEx_rf_false hrf).elim

theorem sbEx_locOf_cases {i l : Nat} (h : LocOf sbEx i l) :
    (i = 0 ∧ l = 0) ∨ (i = 1 ∧ l = 1) ∨ (i = 2 ∧ l = 1) ∨ (i = 3 ∧ l = 0) := by
  obtain ⟨h1, e1, a1, d1, hev, hloc⟩ := h
  rcases sbEx_event_cases hev with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;>
    cases h2
  · exact Or.inl ⟨rfl, hloc.symm⟩
  · exact Or.inr (Or.inl ⟨rfl, hloc.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, hloc.symm⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, hloc.symm⟩))

theorem sbEx_isWrite_cases {i : Nat} (h : IsWrite sbEx i) :
    (i = 0 ∧ LocOf sbEx i 0) ∨ (i = 2 ∧ LocOf sbEx i 1) := by
  obtain ⟨h1, e1, a1, d1, hev, hkind⟩ := h
  rcases sbEx_event_cases hev with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;>
    cases h2
  · exact Or.inl ⟨rfl, ⟨_, _, _, _, hev, rfl⟩⟩
  · cases hkind with
    | inl h => cases h
    | inr h => cases h
  · exact Or.inr ⟨rfl, ⟨_, _, _, _, hev, rfl⟩⟩
  · cases hkind with
    | inl h => cases h
    | inr h => cases h

theorem sbEx_coWellFormed : CoWellFormed sbEx (fun _ _ => False) where
  writes _a _b h := h.elim
  sameLoc _a _b h := h.elim
  trans _a _b _c h := h.elim
  irrefl _ h := h.elim
  total a b l hla hlb hwa hwb hne := by
    rcases sbEx_locOf_cases hla with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;>
      rcases sbEx_locOf_cases hlb with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ <;>
      cases ha1 <;> cases ha2 <;> cases hb1 <;> cases hb2 <;>
      rcases sbEx_isWrite_cases hwa with ⟨hwa1, -⟩ | ⟨hwa1, -⟩ <;>
      rcases sbEx_isWrite_cases hwb with ⟨hwb1, -⟩ | ⟨hwb1, -⟩ <;>
      cases hwa1 <;> cases hwb1 <;>
      exact absurd rfl hne

theorem sbEx_rb_cases {r w : Nat} (h : Rb sbEx (fun _ _ => False) r w) :
    (r = 1 ∧ w = 2) ∨ (r = 3 ∧ w = 0) := by
  cases h with
  | inl h =>
      obtain ⟨w', hrf, _hco, _hne⟩ := h
      exact (sbEx_rf_false hrf).elim
  | inr h =>
      obtain ⟨hinit, hwrite, hloc, _hne⟩ := h
      obtain ⟨h1, e1, a1, d1, hev1, hkind1, _hf1⟩ := hinit
      rcases sbEx_event_cases hev1 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;>
        cases h2 <;>
        rcases sbEx_isWrite_cases hwrite with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · cases hkind1 with
        | inl h => cases h
        | inr h => cases h
      · cases hkind1 with
        | inl h => cases h
        | inr h => cases h
      · obtain ⟨l, hlr, hlw⟩ := hloc
        rcases sbEx_locOf_cases hlr with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rcases sbEx_locOf_cases hlw with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
          cases h1 <;> cases h2 <;> cases h3 <;> cases h4
      · exact Or.inl ⟨rfl, rfl⟩
      · cases hkind1 with
        | inl h => cases h
        | inr h => cases h
      · cases hkind1 with
        | inl h => cases h
        | inr h => cases h
      · exact Or.inr ⟨rfl, rfl⟩
      · obtain ⟨l, hlr, hlw⟩ := hloc
        rcases sbEx_locOf_cases hlr with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rcases sbEx_locOf_cases hlw with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
          cases h1 <;> cases h2 <;> cases h3 <;> cases h4

theorem sbEx_eco_cases {i j : Nat} (h : Eco sbEx (fun _ _ => False) i j) :
    (i = 1 ∧ j = 2) ∨ (i = 3 ∧ j = 0) := by
  induction h with
  | step hstep =>
      cases hstep with
      | inl hrf => exact (sbEx_rf_false hrf).elim
      | inr h =>
          cases h with
          | inl hco => exact hco.elim
          | inr hrb => exact sbEx_rb_cases hrb
  | trans _ _ ih1 ih2 =>
      cases ih1 with
      | inl h1 =>
          cases ih2 with
          | inl h2 =>
              rw [h1.2] at h2
              cases h2.1
          | inr h2 =>
              rw [h1.2] at h2
              cases h2.1
      | inr h1 =>
          cases ih2 with
          | inl h2 =>
              rw [h1.2] at h2
              cases h2.1
          | inr h2 => exact Or.inr ⟨h1.1, h2.2⟩

theorem sbEx_coherent : ∀ a b, Hb sbEx a b → ¬ Eco sbEx (fun _ _ => False) b a := by
  intro a b hhb heco
  cases sbEx_hb_cases hhb with
  | inl hh =>
      obtain ⟨rfl, rfl⟩ := hh
      cases sbEx_eco_cases heco with
      | inl he => cases he.2
      | inr he => cases he.1
  | inr hh =>
      obtain ⟨rfl, rfl⟩ := hh
      cases sbEx_eco_cases heco with
      | inl he => cases he.1
      | inr he => cases he.2

theorem sbEx_not_isSc {i : Nat} (h : IsSc sbEx i) : False := by
  obtain ⟨h1, e1, a1, d1, hev, hsc⟩ := h
  rcases sbEx_event_cases hev with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;>
    cases h2 <;>
    cases hsc

theorem sbEx_psc_acyclic : Acyclic (Psc sbEx (fun _ _ => False)) := by
  have key : ∀ {u v : Nat}, Reach (Psc sbEx (fun _ _ => False)) u v → IsSc sbEx u := by
    intro u v huv
    induction huv with
    | step hstep => exact hstep.1
    | trans _ _ ih1 _ih2 => exact ih1
  intro a ha
  exact sbEx_not_isSc (key ha)

theorem sbEx_porf_cases {i j : Nat} (h : Reach (PoRf sbEx) i j) :
    (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) := by
  induction h with
  | step hstep =>
      cases hstep with
      | inl hpo => exact sbEx_po_cases hpo
      | inr hrf => exact (sbEx_rf_false hrf).elim
  | trans _ _ ih1 ih2 =>
      cases ih1 with
      | inl h1 =>
          cases ih2 with
          | inl h2 =>
              rw [h1.2] at h2
              cases h2.1
          | inr h2 =>
              rw [h1.2] at h2
              cases h2.1
      | inr h1 =>
          cases ih2 with
          | inl h2 =>
              rw [h1.2] at h2
              cases h2.1
          | inr h2 => exact Or.inr ⟨h1.1, h2.2⟩

theorem sbEx_noLoadBuffering : Acyclic (PoRf sbEx) := by
  intro a ha
  cases sbEx_porf_cases ha with
  | inl h => cases h.1; cases h.2
  | inr h => cases h.1; cases h.2

theorem sbEx_wholeNormal : ∀ i h e a d, sbEx.event i = some (.access h e a d) →
    e.part = {} ∧ ¬ DeviceAt sbEx.event i h := by
  intro i h e a d hev
  refine ⟨?_, ?_⟩
  · rcases sbEx_event_cases hev with ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ <;> cases h2 <;> rfl
  · rintro ⟨_, _, _, _, _, _, _, _, _, -, h | ⟨_, h⟩⟩ <;>
      rcases sbEx_event_cases h with ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ <;> cases h2

/-- The store-buffering execution at relaxed orders satisfies the RC11-shaped consistency of
    machine B at the empty write order: the allowed outcome dual to `sb_sc_forbidden`. -/
theorem sbEx_consistent : Rc11ConsistentB sbEx (fun _ _ => False) :=
  ⟨sbEx_wellFormed, sbEx_readsFromReal, sbEx_sourcesWrite, sbEx_coWellFormed,
    sbEx_coherent, fun _w _u _w' hrf _h => (sbEx_rf_false hrf).elim, sbEx_psc_acyclic,
    sbEx_noLoadBuffering, sbEx_wholeNormal⟩

end Gabbro.Core.Ref
