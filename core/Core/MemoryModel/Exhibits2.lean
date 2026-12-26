module

public import Core.MemoryModel.Exhibits
public import Core.MemoryModel.Arch

/-
  The message-passing execution at relaxed orders (PERFECT-MODEL §2.3, §8.6 item 3): thread 0 writes
  the data (location 0) then the flag (location 1); thread 1 reads the flag from thread 0's
  write then reads the data location initially. At `rlx` the flag read-from carries no
  synchronisation (`SwR` needs release/acquire), so happens-before does not cross threads and
  the initial data read stands before the data write in reads-before without coherence
  refusing it: the execution satisfies `Rc11ConsistentB` at the empty write order. With a
  release flag write and an acquire flag read the same shape is forbidden (`mp_forbidden`,
  and through an initial read `mp_init_forbidden`).
-/

@[expose] public section

namespace Gabbro.Core.Ref

open Gabbro.Core.Axiomatic

/-- The four accesses of the message-passing execution. -/
def mpEv0 : Ev := .access ⟨0, 0, true⟩
  { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
    ty := 0 } none 0

def mpEv1 : Ev := .access ⟨1, 0, true⟩
  { ctx := 0, kind := .write, loc := 1, order := .rlx, value := 1, rf := none, width := 1,
    ty := 0 } none 0

def mpEv2 : Ev := .access ⟨1, 0, false⟩
  { ctx := 1, kind := .read, loc := 1, order := .rlx, value := 1, rf := some 1, width := 1,
    ty := 0 } none 0

def mpEv3 : Ev := .access ⟨0, 0, false⟩
  { ctx := 1, kind := .read, loc := 0, order := .rlx, value := 0, rf := none, width := 1,
    ty := 0 } none 0

/-- The message-passing execution at relaxed orders. -/
def mpEx : Execution where
  size := 4
  event := fun i => match i with
    | 0 => some mpEv0
    | 1 => some mpEv1
    | 2 => some mpEv2
    | 3 => some mpEv3
    | _ + 4 => none
  po := fun i j => (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3)
  handoff := fun _ _ => False
  domain0 := fun _ => 0

theorem mpEx_event_cases {i : Nat} {e : Ev} (h : mpEx.event i = some e) :
    (i = 0 ∧ e = mpEv0) ∨ (i = 1 ∧ e = mpEv1) ∨ (i = 2 ∧ e = mpEv2) ∨
      (i = 3 ∧ e = mpEv3) := by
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

theorem mpEx_domain : ∀ i, (mpEx.event i).isSome = true ↔ i < mpEx.size := by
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

theorem mpEx_po_cases {i j : Nat} (h : mpEx.po i j) :
    (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) :=
  h

theorem mpEx_sw_false {i j : Nat} (h : Sw mpEx i j) : False := by
  cases h with
  | inl h =>
      obtain ⟨h1, e1, a1, d1, h2, e2, a2, d2, ha, hb, _hw, hrel, _hacq, _hrf⟩ := h
      rcases mpEx_event_cases ha with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;>
        cases h2 <;>
        exact (Bool.false_ne_true hrel).elim
  | inr h =>
      cases h with
      | inl hho => exact hho.elim
      | inr h =>
          cases h with
          | inl hsp =>
              obtain ⟨c, c', d, e, _hlt, hev, _hctx, _hcrash⟩ := hsp
              rcases mpEx_event_cases hev with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;>
                cases h2
          | inr h =>
              cases h with
              | inl hjo =>
                  obtain ⟨c, c', _shp, hev, _hjoin, _hcrash⟩ := hjo
                  rcases mpEx_event_cases hev with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ |
                    ⟨rfl, h2⟩ <;> cases h2
              | inr hpre =>
                  rcases hpre with ⟨_hlt, hp1 | hp2⟩ | hrv | hrv | hrv | hrv | hrv | hrv
                  · obtain ⟨c, c', hs, e, _shp, hev, _hpre, _hcrash⟩ := hp1
                    rcases mpEx_event_cases hev with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ |
                      ⟨rfl, h2⟩ <;> cases h2
                  · obtain ⟨c, c', hs, c'', _shp, hev, _hpre⟩ := hp2
                    rcases mpEx_event_cases hev with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ |
                      ⟨rfl, h2⟩ <;> cases h2
                  · obtain ⟨_, _, _, _, _, _, _, _, hev, -⟩ := hrv
                    rcases mpEx_event_cases hev with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ |
                      ⟨rfl, h2⟩ <;> cases h2
                  · obtain ⟨_, _, _, _, _, _, hev, -⟩ := hrv
                    rcases mpEx_event_cases hev with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ |
                      ⟨rfl, h2⟩ <;> cases h2
                  · obtain ⟨_, _, _, _, _, _, _, _, _, hev, -⟩ := hrv
                    rcases mpEx_event_cases hev with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ |
                      ⟨rfl, h2⟩ <;> cases h2
                  · obtain ⟨_, _, _, _, _, _, _, _, hev, -⟩ := hrv
                    rcases mpEx_event_cases hev with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ |
                      ⟨rfl, h2⟩ <;> cases h2

                  · obtain ⟨_, _, _, _, hev⟩ := hrv
                    rcases mpEx_event_cases hev with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ |
                      ⟨rfl, h2⟩ <;> cases h2
                  · rcases hrv with ⟨_, _, _, hev, -, -⟩ | ⟨_, _, _, _, _, _, hev, -, -, -⟩ |
                      ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, ⟨_, _, _, _, _, _, _, _, _, -, hev | ⟨_,
                          hev⟩⟩, -⟩ <;>
                      rcases mpEx_event_cases hev with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;> cases h2

theorem mpEx_hb_cases {i j : Nat} (h : Hb mpEx i j) :
    (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) := by
  induction h with
  | po hpo => exact mpEx_po_cases hpo
  | sw hsw => exact (mpEx_sw_false hsw).elim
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

theorem mpEx_wellFormed : mpEx.WellFormed := by
  refine ⟨mpEx_domain, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j e1 e2 hpo hev1 hev2
    cases mpEx_po_cases hpo with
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
    cases mpEx_po_cases hi with
    | inl hp =>
        obtain ⟨rfl, h2⟩ := hp
        cases h2
    | inr hp =>
        obtain ⟨rfl, h2⟩ := hp
        cases h2
  · intro i j k hij hjk
    cases mpEx_po_cases hij with
    | inl hp =>
        obtain ⟨rfl, rfl⟩ := hp
        cases mpEx_po_cases hjk with
        | inl hp2 => cases hp2.1
        | inr hp2 => cases hp2.1
    | inr hp =>
        obtain ⟨rfl, rfl⟩ := hp
        cases mpEx_po_cases hjk with
        | inl hp2 => cases hp2.1
        | inr hp2 => cases hp2.1
  · intro i j e1 e2 hne hev1 hev2 hctx _hof1 _hof2
    rcases mpEx_event_cases hev1 with ⟨hc1, he1⟩ | ⟨hc1, he1⟩ | ⟨hc1, he1⟩ | ⟨hc1, he1⟩ <;>
      rcases mpEx_event_cases hev2 with ⟨hc2, he2⟩ | ⟨hc2, he2⟩ | ⟨hc2, he2⟩ | ⟨hc2, he2⟩ <;>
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
    · cases mpEx_event_cases hev1 with
      | inl hc => cases hc.2; rfl
      | inr hc =>
          cases hc with
          | inl hc => cases hc.2; rfl
          | inr hc =>
              cases hc with
              | inl hc => cases hc.2; rfl
              | inr hc => cases hc.2; rfl
    · cases mpEx_event_cases hev2 with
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
    rcases hk with hk | hk <;> rcases mpEx_event_cases hk with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;> cases h2
  · intro k j hk _ _
    rcases hk with hk | hk <;> rcases mpEx_event_cases hk with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;> cases h2
  · intro i j h
    induction h with
    | po hpo =>
        cases mpEx_po_cases hpo with
        | inl hp => obtain ⟨rfl, rfl⟩ := hp; decide
        | inr hp => obtain ⟨rfl, rfl⟩ := hp; decide
    | sw hsw => exact (mpEx_sw_false hsw).elim
    | trans _ _ ih1 ih2 => exact Nat.lt_trans ih1 ih2
  · intro i j h
    change (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) at h
    change i < 4 ∧ j < 4
    omega

theorem mpEx_rf_cases {w r : Nat} (h : Rf mpEx w r) : w = 1 ∧ r = 2 := by
  obtain ⟨h1, e1, a1, d1, hev, hrf⟩ := h
  rcases mpEx_event_cases hev with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;>
    cases h2
  · cases hrf
  · cases hrf
  · exact ⟨(Option.some.inj hrf).symm, rfl⟩
  · cases hrf

theorem mpEx_readsFromReal : ReadsFromReal mpEx := by
  intro j h e a d i hev hrf
  have hcases := mpEx_rf_cases ⟨h, e, a, d, hev, hrf⟩
  obtain ⟨rfl, rfl⟩ := hcases
  rcases mpEx_event_cases hev with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    cases h1 <;> cases h2
  refine Or.inl ⟨⟨1, 0, true⟩,
    { ctx := 0, kind := .write, loc := 1, order := .rlx, value := 1, rf := none, width := 1,
      ty := 0 }, none, 0, rfl, rfl, rfl, rfl, by decide, ?_, fun _ => rfl⟩
  intro hhb
  cases mpEx_hb_cases hhb with
  | inl hh => cases hh.1
  | inr hh => cases hh.2

theorem mpEx_sourcesWrite : ∀ w r, Rf mpEx w r → IsWrite mpEx w := by
  intro w r hrf
  have hcases := mpEx_rf_cases hrf
  obtain ⟨hwi, _hrj⟩ := hcases
  subst hwi
  exact ⟨⟨1, 0, true⟩,
    { ctx := 0, kind := .write, loc := 1, order := .rlx, value := 1, rf := none, width := 1,
      ty := 0 }, none, 0, rfl, Or.inl rfl⟩

theorem mpEx_locOf_cases {i l : Nat} (h : LocOf mpEx i l) :
    (i = 0 ∧ l = 0) ∨ (i = 1 ∧ l = 1) ∨ (i = 2 ∧ l = 1) ∨ (i = 3 ∧ l = 0) := by
  obtain ⟨h1, e1, a1, d1, hev, hloc⟩ := h
  rcases mpEx_event_cases hev with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;>
    cases h2
  · exact Or.inl ⟨rfl, hloc.symm⟩
  · exact Or.inr (Or.inl ⟨rfl, hloc.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, hloc.symm⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, hloc.symm⟩))

theorem mpEx_isWrite_cases {i : Nat} (h : IsWrite mpEx i) :
    (i = 0 ∧ LocOf mpEx i 0) ∨ (i = 1 ∧ LocOf mpEx i 1) := by
  obtain ⟨h1, e1, a1, d1, hev, hkind⟩ := h
  rcases mpEx_event_cases hev with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;>
    cases h2
  · exact Or.inl ⟨rfl, ⟨_, _, _, _, hev, rfl⟩⟩
  · exact Or.inr ⟨rfl, ⟨_, _, _, _, hev, rfl⟩⟩
  · cases hkind with
    | inl h => cases h
    | inr h => cases h
  · cases hkind with
    | inl h => cases h
    | inr h => cases h

theorem mpEx_coWellFormed : CoWellFormed mpEx (fun _ _ => False) where
  writes _a _b h := h.elim
  sameLoc _a _b h := h.elim
  trans _a _b _c h := h.elim
  irrefl _ h := h.elim
  total a b l hla hlb hwa hwb hne := by
    rcases mpEx_locOf_cases hla with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;>
      rcases mpEx_locOf_cases hlb with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ <;>
      cases ha1 <;> cases ha2 <;> cases hb1 <;> cases hb2 <;>
      rcases mpEx_isWrite_cases hwa with ⟨hwa1, -⟩ | ⟨hwa1, -⟩ <;>
      rcases mpEx_isWrite_cases hwb with ⟨hwb1, -⟩ | ⟨hwb1, -⟩ <;>
      cases hwa1 <;> cases hwb1 <;>
      exact absurd rfl hne

theorem mpEx_rb_cases {r w : Nat} (h : Rb mpEx (fun _ _ => False) r w) :
    r = 3 ∧ w = 0 := by
  cases h with
  | inl h =>
      obtain ⟨w', _hrf, hco, _hne⟩ := h
      exact hco.elim
  | inr h =>
      obtain ⟨hinit, hwrite, hloc, _hne⟩ := h
      obtain ⟨h1, e1, a1, d1, hev1, hkind1, hf1⟩ := hinit
      rcases mpEx_event_cases hev1 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;>
        cases h2 <;>
        rcases mpEx_isWrite_cases hwrite with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · cases hkind1 with
        | inl h => cases h
        | inr h => cases h
      · cases hkind1 with
        | inl h => cases h
        | inr h => cases h
      · cases hkind1 with
        | inl h => cases h
        | inr h => cases h
      · cases hkind1 with
        | inl h => cases h
        | inr h => cases h
      · cases hf1
      · cases hf1
      · exact ⟨rfl, rfl⟩
      · obtain ⟨l, hlr, hlw⟩ := hloc
        rcases mpEx_locOf_cases hlr with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rcases mpEx_locOf_cases hlw with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
          cases h1 <;> cases h2 <;> cases h3 <;> cases h4

theorem mpEx_eco_cases {i j : Nat} (h : Eco mpEx (fun _ _ => False) i j) :
    (i = 1 ∧ j = 2) ∨ (i = 3 ∧ j = 0) := by
  induction h with
  | step hstep =>
      cases hstep with
      | inl hrf =>
          have hcases := mpEx_rf_cases hrf
          exact Or.inl ⟨hcases.1, hcases.2⟩
      | inr h =>
          cases h with
          | inl hco => exact hco.elim
          | inr hrb =>
              have hcases := mpEx_rb_cases hrb
              exact Or.inr ⟨hcases.1, hcases.2⟩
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

theorem mpEx_coherent : ∀ a b, Hb mpEx a b → ¬ Eco mpEx (fun _ _ => False) b a := by
  intro a b hhb heco
  cases mpEx_hb_cases hhb with
  | inl hh =>
      obtain ⟨rfl, rfl⟩ := hh
      cases mpEx_eco_cases heco with
      | inl he => cases he.2
      | inr he => cases he.1
  | inr hh =>
      obtain ⟨rfl, rfl⟩ := hh
      cases mpEx_eco_cases heco with
      | inl he => cases he.1
      | inr he => cases he.2

theorem mpEx_not_isSc {i : Nat} (h : IsSc mpEx i) : False := by
  obtain ⟨h1, e1, a1, d1, hev, hsc⟩ := h
  rcases mpEx_event_cases hev with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;>
    cases h2 <;>
    cases hsc

theorem mpEx_psc_acyclic : Acyclic (Psc mpEx (fun _ _ => False)) := by
  have key : ∀ {u v : Nat}, Reach (Psc mpEx (fun _ _ => False)) u v → IsSc mpEx u := by
    intro u v huv
    induction huv with
    | step hstep => exact hstep.1
    | trans _ _ ih1 _ih2 => exact ih1
  intro a ha
  exact mpEx_not_isSc (key ha)

theorem mpEx_porf_lt {i j : Nat} (h : Reach (PoRf mpEx) i j) : i < j := by
  induction h with
  | step hstep =>
      cases hstep with
      | inl hpo =>
          cases mpEx_po_cases hpo with
          | inl hp => obtain ⟨rfl, rfl⟩ := hp; decide
          | inr hp => obtain ⟨rfl, rfl⟩ := hp; decide
      | inr hrf =>
          have hcases := mpEx_rf_cases hrf
          rw [hcases.1, hcases.2]
          decide
  | trans _ _ ih1 ih2 => exact Nat.lt_trans ih1 ih2

theorem mpEx_noLoadBuffering : Acyclic (PoRf mpEx) := by
  intro a ha
  exact absurd (mpEx_porf_lt ha) (Nat.lt_irrefl a)

theorem mpEx_atom : ∀ (w u w' : Nat), Rf mpEx w u → IsRmw mpEx u →
    (fun _ _ => False) w w' → ¬ (fun _ _ => False) w' u := by
  intro w u w' hrf hrmw _hco
  obtain ⟨-, hrj⟩ := mpEx_rf_cases hrf
  obtain ⟨h1, e1, a1, d1, hev, hkind⟩ := hrmw
  subst hrj
  rcases mpEx_event_cases hev with ⟨h1c, h2⟩ | ⟨h1c, h2⟩ | ⟨h1c, h2⟩ | ⟨h1c, h2⟩ <;>
    cases h1c <;> cases h2 <;> cases hkind

theorem mpEx_wholeNormal : ∀ i h e a d, mpEx.event i = some (.access h e a d) →
    e.part = {} ∧ ¬ DeviceAt mpEx.event i h := by
  intro i h e a d hev
  refine ⟨?_, ?_⟩
  · rcases mpEx_event_cases hev with ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ <;> cases h2 <;> rfl
  · rintro ⟨_, _, _, _, _, _, _, _, _, -, h | ⟨_, h⟩⟩ <;>
      rcases mpEx_event_cases h with ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ <;> cases h2

/-- The message-passing execution at relaxed orders satisfies the RC11-shaped consistency of
    machine B at the empty write order: the allowed outcome dual to `mp_forbidden` (and to
    `mp_init_forbidden` for the initial data read). -/
theorem mpEx_consistent : Rc11ConsistentB mpEx (fun _ _ => False) :=
  ⟨mpEx_wellFormed, mpEx_readsFromReal, mpEx_sourcesWrite, mpEx_coWellFormed,
    mpEx_coherent, mpEx_atom, mpEx_psc_acyclic, mpEx_noLoadBuffering, mpEx_wholeNormal⟩

end Gabbro.Core.Ref
