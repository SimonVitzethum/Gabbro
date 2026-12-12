module

public import Core.Trusted.Platform.MemoryModelExhibits

/-
  TSO against the exhibits (PERFECT-MODEL §8 step M3): the store-buffering execution satisfies
  TSO consistency (its only TSO steps are the two initial reads-before edges, which do not
  cycle), while the WRC execution below — thread 0 writes `x`, thread 1 reads `x` then writes
  `y`, thread 2 reads `y` then reads `x` initially, all relaxed — satisfies RC11-shaped
  consistency but not TSO: the write-read-from chain and the initial reads-before edge close a
  cycle in the TSO order through program-order edges that are not write-to-read. That cycle is
  the multi-copy-atomicity gap between RC11 and TSO, exhibited concretely.
-/

@[expose] public section

namespace Gabbro.Core.Ref

open Gabbro.Core.Axiomatic

theorem sbEx_tsoStep_cases {a b : Nat} (h : TsoStep sbEx (fun _ _ => False) a b) :
    (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 0) := by
  cases h with
  | inl h =>
      obtain ⟨hpo, hnot⟩ := h
      cases sbEx_po_cases hpo with
      | inl hp =>
          obtain ⟨rfl, rfl⟩ := hp
          exact absurd ⟨⟨_, _, _, _, rfl, Or.inl rfl⟩, ⟨_, _, _, _, rfl, Or.inl rfl⟩⟩ hnot
      | inr hp =>
          obtain ⟨rfl, rfl⟩ := hp
          exact absurd ⟨⟨_, _, _, _, rfl, Or.inl rfl⟩, ⟨_, _, _, _, rfl, Or.inl rfl⟩⟩ hnot
  | inr h =>
      cases h with
      | inl hrf => exact (sbEx_rf_false hrf).elim
      | inr h =>
          cases h with
          | inl hco => exact hco.elim
          | inr hrb => exact sbEx_rb_cases hrb

theorem sbEx_tso : TsoConsistentB sbEx (fun _ _ => False) := by
  refine ⟨sbEx_consistent, ?_⟩
  have key : ∀ {u v : Nat}, Reach (TsoStep sbEx (fun _ _ => False)) u v →
      (u = 1 ∧ v = 2) ∨ (u = 3 ∧ v = 0) := by
    intro u v huv
    induction huv with
    | step hstep => exact sbEx_tsoStep_cases hstep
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
  intro a ha
  cases key ha with
  | inl h => cases h.1.symm.trans h.2
  | inr h => cases h.1.symm.trans h.2

/-- The five accesses of the WRC execution. -/
def wrcEv0 : Ev := .access ⟨0, 0, true⟩
  { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
    ty := 0 } none 0

def wrcEv1 : Ev := .access ⟨0, 0, false⟩
  { ctx := 1, kind := .read, loc := 0, order := .rlx, value := 1, rf := some 0, width := 1,
    ty := 0 } none 0

def wrcEv2 : Ev := .access ⟨1, 0, true⟩
  { ctx := 1, kind := .write, loc := 1, order := .rlx, value := 1, rf := none, width := 1,
    ty := 0 } none 0

def wrcEv3 : Ev := .access ⟨1, 0, false⟩
  { ctx := 2, kind := .read, loc := 1, order := .rlx, value := 1, rf := some 2, width := 1,
    ty := 0 } none 0

def wrcEv4 : Ev := .access ⟨0, 0, false⟩
  { ctx := 2, kind := .read, loc := 0, order := .rlx, value := 0, rf := none, width := 1,
    ty := 0 } none 0

/-- The WRC execution at relaxed orders: thread 0 writes location 0; thread 1 reads it and
    writes location 1; thread 2 reads location 1 and then location 0 initially. -/
def wrcEx : Execution where
  size := 5
  event := fun i => match i with
    | 0 => some wrcEv0
    | 1 => some wrcEv1
    | 2 => some wrcEv2
    | 3 => some wrcEv3
    | 4 => some wrcEv4
    | _ + 5 => none
  po := fun i j => (i = 1 ∧ j = 2) ∨ (i = 3 ∧ j = 4)
  handoff := fun _ _ => False
  domain0 := fun _ => 0

theorem wrcEx_event_cases {i : Nat} {e : Ev} (h : wrcEx.event i = some e) :
    (i = 0 ∧ e = wrcEv0) ∨ (i = 1 ∧ e = wrcEv1) ∨ (i = 2 ∧ e = wrcEv2) ∨
      (i = 3 ∧ e = wrcEv3) ∨ (i = 4 ∧ e = wrcEv4) := by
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
              | zero => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by cases h; rfl⟩)))
              | succ i =>
                  cases i with
                  | zero =>
                      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by cases h; rfl⟩)))
                  | succ i => cases h

theorem wrcEx_domain : ∀ i, (wrcEx.event i).isSome = true ↔ i < wrcEx.size := by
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
                  cases i with
                  | zero => exact ⟨fun _ => by decide, fun _ => rfl⟩
                  | succ i =>
                      constructor
                      · intro h
                        cases h
                      · intro h
                        exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 5 _))

theorem wrcEx_po_cases {i j : Nat} (h : wrcEx.po i j) :
    (i = 1 ∧ j = 2) ∨ (i = 3 ∧ j = 4) :=
  h

theorem wrcEx_sw_false {i j : Nat} (h : Sw wrcEx i j) : False := by
  cases h with
  | inl h =>
      obtain ⟨h1, e1, a1, d1, h2, e2, a2, d2, ha, hb, _hw, hrel, _hacq, _hrf⟩ := h
      rcases wrcEx_event_cases ha with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ |
        ⟨rfl, h2⟩ <;>
        cases h2 <;>
        exact (Bool.false_ne_true hrel).elim
  | inr h =>
      cases h with
      | inl hho => exact hho.elim
      | inr h =>
          cases h with
          | inl hsp =>
              obtain ⟨c, c', d, e, _hlt, hev, _hctx, _hcrash⟩ := hsp
              rcases wrcEx_event_cases hev with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ |
                ⟨rfl, h2⟩ <;> cases h2
          | inr h =>
              cases h with
              | inl hjo =>
                  obtain ⟨c, c', hev, _hjoin, _hcrash⟩ := hjo
                  rcases wrcEx_event_cases hev with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ |
                    ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;> cases h2
              | inr hpre =>
                  obtain ⟨_hlt, hpre⟩ := hpre
                  cases hpre with
                  | inl hp1 =>
                      obtain ⟨c, c', hs, e, hev, _hpre, _hcrash⟩ := hp1
                      rcases wrcEx_event_cases hev with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ |
                        ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;> cases h2
                  | inr hp2 =>
                      obtain ⟨c, c', hs, c'', hev, _hpre, _hcrash⟩ := hp2
                      rcases wrcEx_event_cases hev with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ |
                        ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;> cases h2

theorem wrcEx_hb_cases {i j : Nat} (h : Hb wrcEx i j) :
    (i = 1 ∧ j = 2) ∨ (i = 3 ∧ j = 4) := by
  induction h with
  | po hpo => exact wrcEx_po_cases hpo
  | sw hsw => exact (wrcEx_sw_false hsw).elim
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

theorem wrcEx_wellFormed : wrcEx.WellFormed := by
  refine ⟨wrcEx_domain, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j e1 e2 hpo hev1 hev2
    cases wrcEx_po_cases hpo with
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
    cases wrcEx_po_cases hi with
    | inl hp =>
        obtain ⟨rfl, h2⟩ := hp
        cases h2
    | inr hp =>
        obtain ⟨rfl, h2⟩ := hp
        cases h2
  · intro i j k hij hjk
    cases wrcEx_po_cases hij with
    | inl hp =>
        obtain ⟨rfl, rfl⟩ := hp
        cases wrcEx_po_cases hjk with
        | inl hp2 => cases hp2.1
        | inr hp2 => cases hp2.1
    | inr hp =>
        obtain ⟨rfl, rfl⟩ := hp
        cases wrcEx_po_cases hjk with
        | inl hp2 => cases hp2.1
        | inr hp2 => cases hp2.1
  · intro i j e1 e2 hne hev1 hev2 hctx _hof1 _hof2
    rcases wrcEx_event_cases hev1 with ⟨hc1, he1⟩ | ⟨hc1, he1⟩ | ⟨hc1, he1⟩ | ⟨hc1, he1⟩ |
      ⟨hc1, he1⟩ <;>
      rcases wrcEx_event_cases hev2 with ⟨hc2, he2⟩ | ⟨hc2, he2⟩ | ⟨hc2, he2⟩ | ⟨hc2, he2⟩ |
        ⟨hc2, he2⟩ <;>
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
    · cases wrcEx_event_cases hev1 with
      | inl hc => cases hc.2; rfl
      | inr hc =>
          cases hc with
          | inl hc => cases hc.2; rfl
          | inr hc =>
              cases hc with
              | inl hc => cases hc.2; rfl
              | inr hc =>
                  cases hc with
                  | inl hc => cases hc.2; rfl
                  | inr hc => cases hc.2; rfl
    · cases wrcEx_event_cases hev2 with
      | inl hc => cases hc.2; rfl
      | inr hc =>
          cases hc with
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
  · intro i j h
    induction h with
    | po hpo =>
        cases wrcEx_po_cases hpo with
        | inl hp => obtain ⟨rfl, rfl⟩ := hp; decide
        | inr hp => obtain ⟨rfl, rfl⟩ := hp; decide
    | sw hsw => exact (wrcEx_sw_false hsw).elim
    | trans _ _ ih1 ih2 => exact Nat.lt_trans ih1 ih2

theorem wrcEx_rf_cases {w r : Nat} (h : Rf wrcEx w r) :
    (w = 0 ∧ r = 1) ∨ (w = 2 ∧ r = 3) := by
  obtain ⟨h1, e1, a1, d1, hev, hrf⟩ := h
  rcases wrcEx_event_cases hev with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ |
    ⟨rfl, h2⟩ <;>
    cases h2
  · cases hrf
  · exact Or.inl ⟨(Option.some.inj hrf).symm, rfl⟩
  · cases hrf
  · exact Or.inr ⟨(Option.some.inj hrf).symm, rfl⟩
  · cases hrf

theorem wrcEx_readsFromReal : ReadsFromReal wrcEx := by
  intro j h e a d i hev hrf
  have hcases := wrcEx_rf_cases ⟨h, e, a, d, hev, hrf⟩
  cases hcases with
  | inl hcases =>
      obtain ⟨rfl, rfl⟩ := hcases
      rcases wrcEx_event_cases hev with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ <;>
        cases h1 <;> cases h2
      refine Or.inl ⟨⟨0, 0, true⟩,
        { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none,
          width := 1, ty := 0 }, none, 0, rfl, rfl, rfl, ?_, fun _ => rfl⟩
      intro hhb
      cases wrcEx_hb_cases hhb with
      | inl hh => exact absurd hh.2 (by decide)
      | inr hh => exact absurd hh.1 (by decide)
  | inr hcases =>
      obtain ⟨rfl, rfl⟩ := hcases
      rcases wrcEx_event_cases hev with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ <;>
        cases h1 <;> cases h2
      refine Or.inl ⟨⟨1, 0, true⟩,
        { ctx := 1, kind := .write, loc := 1, order := .rlx, value := 1, rf := none,
          width := 1, ty := 0 }, none, 0, rfl, rfl, rfl, ?_, fun _ => rfl⟩
      intro hhb
      cases wrcEx_hb_cases hhb with
      | inl hh => exact absurd hh.1 (by decide)
      | inr hh => exact absurd hh.2 (by decide)

theorem wrcEx_sourcesWrite : ∀ w r, Rf wrcEx w r → IsWrite wrcEx w := by
  intro w r hrf
  cases wrcEx_rf_cases hrf with
  | inl hcases =>
      obtain ⟨rfl, rfl⟩ := hcases
      exact ⟨⟨0, 0, true⟩,
        { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none,
          width := 1, ty := 0 }, none, 0, rfl, Or.inl rfl⟩
  | inr hcases =>
      obtain ⟨rfl, rfl⟩ := hcases
      exact ⟨⟨1, 0, true⟩,
        { ctx := 1, kind := .write, loc := 1, order := .rlx, value := 1, rf := none,
          width := 1, ty := 0 }, none, 0, rfl, Or.inl rfl⟩

theorem wrcEx_locOf_cases {i l : Nat} (h : LocOf wrcEx i l) :
    (i = 0 ∧ l = 0) ∨ (i = 1 ∧ l = 0) ∨ (i = 2 ∧ l = 1) ∨ (i = 3 ∧ l = 1) ∨
      (i = 4 ∧ l = 0) := by
  obtain ⟨h1, e1, a1, d1, hev, hloc⟩ := h
  rcases wrcEx_event_cases hev with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ |
    ⟨rfl, h2⟩ <;>
    cases h2
  · exact Or.inl ⟨rfl, hloc.symm⟩
  · exact Or.inr (Or.inl ⟨rfl, hloc.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, hloc.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hloc.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hloc.symm⟩)))

theorem wrcEx_isWrite_cases {i : Nat} (h : IsWrite wrcEx i) :
    (i = 0 ∧ LocOf wrcEx i 0) ∨ (i = 2 ∧ LocOf wrcEx i 1) := by
  obtain ⟨h1, e1, a1, d1, hev, hkind⟩ := h
  rcases wrcEx_event_cases hev with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ |
    ⟨rfl, h2⟩ <;>
    cases h2
  · exact Or.inl ⟨rfl, ⟨_, _, _, _, hev, rfl⟩⟩
  · cases hkind with
    | inl h => cases h
    | inr h => cases h
  · exact Or.inr ⟨rfl, ⟨_, _, _, _, hev, rfl⟩⟩
  · cases hkind with
    | inl h => cases h
    | inr h => cases h
  · cases hkind with
    | inl h => cases h
    | inr h => cases h

theorem wrcEx_coWellFormed : CoWellFormed wrcEx (fun _ _ => False) where
  writes _a _b h := h.elim
  sameLoc _a _b h := h.elim
  trans _a _b _c h := h.elim
  irrefl _ h := h.elim
  total a b l hla hlb hwa hwb hne := by
    rcases wrcEx_locOf_cases hla with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ |
      ⟨ha1, ha2⟩ <;>
      rcases wrcEx_locOf_cases hlb with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ |
        ⟨hb1, hb2⟩ <;>
      cases ha1 <;> cases ha2 <;> cases hb1 <;> cases hb2 <;>
      rcases wrcEx_isWrite_cases hwa with ⟨hwa1, -⟩ | ⟨hwa1, -⟩ <;>
      rcases wrcEx_isWrite_cases hwb with ⟨hwb1, -⟩ | ⟨hwb1, -⟩ <;>
      cases hwa1 <;> cases hwb1 <;>
      exact absurd rfl hne

theorem wrcEx_rb_cases {r w : Nat} (h : Rb wrcEx (fun _ _ => False) r w) :
    r = 4 ∧ w = 0 := by
  cases h with
  | inl h =>
      obtain ⟨w', _hrf, hco, _hne⟩ := h
      exact hco.elim
  | inr h =>
      obtain ⟨hinit, hwrite, hloc, _hne⟩ := h
      obtain ⟨h1, e1, a1, d1, hev1, hkind1, hf1⟩ := hinit
      rcases wrcEx_event_cases hev1 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ |
        ⟨rfl, h2⟩ <;>
        cases h2 <;>
        rcases wrcEx_isWrite_cases hwrite with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · cases hkind1 with
        | inl h => cases h
        | inr h => cases h
      · cases hkind1 with
        | inl h => cases h
        | inr h => cases h
      · cases hf1
      · cases hf1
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
        rcases wrcEx_locOf_cases hlr with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          ⟨h1, h2⟩ <;>
          rcases wrcEx_locOf_cases hlw with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ |
            ⟨h3, h4⟩ <;>
          cases h1 <;> cases h2 <;> cases h3 <;> cases h4

theorem wrcEx_eco_cases {i j : Nat} (h : Eco wrcEx (fun _ _ => False) i j) :
    (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 4 ∧ j = 0) ∨ (i = 4 ∧ j = 1) := by
  induction h with
  | step hstep =>
      cases hstep with
      | inl hrf =>
          cases wrcEx_rf_cases hrf with
          | inl hc => exact Or.inl ⟨hc.1, hc.2⟩
          | inr hc => exact Or.inr (Or.inl ⟨hc.1, hc.2⟩)
      | inr h =>
          cases h with
          | inl hco => exact hco.elim
          | inr hrb =>
              have hcases := wrcEx_rb_cases hrb
              exact Or.inr (Or.inr (Or.inl ⟨hcases.1, hcases.2⟩))
  | trans _ _ ih1 ih2 =>
      cases ih1 with
      | inl h1 =>
          cases ih2 with
          | inl h2 =>
              rw [h1.2] at h2
              exact absurd h2.1 (by decide)
          | inr h2 =>
              cases h2 with
              | inl h2 =>
                  rw [h1.2] at h2
                  exact absurd h2.1 (by decide)
              | inr h2 =>
                  cases h2 with
                  | inl h2 =>
                      rw [h1.2] at h2
                      exact absurd h2.1 (by decide)
                  | inr h2 =>
                      rw [h1.2] at h2
                      exact absurd h2.1 (by decide)
      | inr h1 =>
          cases h1 with
          | inl h1 =>
              cases ih2 with
              | inl h2 =>
                  rw [h1.2] at h2
                  exact absurd h2.1 (by decide)
              | inr h2 =>
                  cases h2 with
                  | inl h2 =>
                      rw [h1.2] at h2
                      exact absurd h2.1 (by decide)
                  | inr h2 =>
                      cases h2 with
                      | inl h2 =>
                          rw [h1.2] at h2
                          exact absurd h2.1 (by decide)
                      | inr h2 =>
                          rw [h1.2] at h2
                          exact absurd h2.1 (by decide)
          | inr h1 =>
              cases h1 with
              | inl h1 =>
                  cases ih2 with
                  | inl h2 =>
                      rw [h1.2] at h2
                      exact Or.inr (Or.inr (Or.inr ⟨h1.1, h2.2⟩))
                  | inr h2 =>
                      cases h2 with
                      | inl h2 =>
                          rw [h1.2] at h2
                          exact absurd h2.1 (by decide)
                      | inr h2 =>
                          cases h2 with
                          | inl h2 =>
                              rw [h1.2] at h2
                              exact absurd h2.1 (by decide)
                          | inr h2 =>
                              rw [h1.2] at h2
                              exact absurd h2.1 (by decide)
              | inr h1 =>
                  cases ih2 with
                  | inl h2 =>
                      rw [h1.2] at h2
                      exact absurd h2.1 (by decide)
                  | inr h2 =>
                      cases h2 with
                      | inl h2 =>
                          rw [h1.2] at h2
                          exact absurd h2.1 (by decide)
                      | inr h2 =>
                          cases h2 with
                          | inl h2 =>
                              rw [h1.2] at h2
                              exact absurd h2.1 (by decide)
                          | inr h2 =>
                              rw [h1.2] at h2
                              exact absurd h2.1 (by decide)

theorem wrcEx_kohaerent : ∀ a b, Hb wrcEx a b → ¬ Eco wrcEx (fun _ _ => False) b a := by
  intro a b hhb heco
  cases wrcEx_hb_cases hhb with
  | inl hh =>
      obtain ⟨rfl, rfl⟩ := hh
      cases wrcEx_eco_cases heco with
      | inl he => cases he.1
      | inr he =>
          cases he with
          | inl he => cases he.2
          | inr he =>
              cases he with
              | inl he => cases he.1
              | inr he => cases he.1
  | inr hh =>
      obtain ⟨rfl, rfl⟩ := hh
      cases wrcEx_eco_cases heco with
      | inl he => cases he.1
      | inr he =>
          cases he with
          | inl he => cases he.1
          | inr he =>
              cases he with
              | inl he => cases he.2
              | inr he => cases he.2

theorem wrcEx_not_isSc {i : Nat} (h : IsSc wrcEx i) : False := by
  obtain ⟨h1, e1, a1, d1, hev, hsc⟩ := h
  rcases wrcEx_event_cases hev with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ |
    ⟨rfl, h2⟩ <;>
    cases h2 <;>
    cases hsc

theorem wrcEx_psc_acyclic : Acyclic (Psc wrcEx (fun _ _ => False)) := by
  have key : ∀ {u v : Nat}, Reach (Psc wrcEx (fun _ _ => False)) u v → IsSc wrcEx u := by
    intro u v huv
    induction huv with
    | step hstep => exact hstep.1
    | trans _ _ ih1 _ih2 => exact ih1
  intro a ha
  exact wrcEx_not_isSc (key ha)

theorem wrcEx_porf_lt {i j : Nat} (h : Reach (PoRf wrcEx) i j) : i < j := by
  induction h with
  | step hstep =>
      cases hstep with
      | inl hpo =>
          cases wrcEx_po_cases hpo with
          | inl hp => obtain ⟨rfl, rfl⟩ := hp; decide
          | inr hp => obtain ⟨rfl, rfl⟩ := hp; decide
      | inr hrf =>
          cases wrcEx_rf_cases hrf with
          | inl hc => rw [hc.1, hc.2]; decide
          | inr hc => rw [hc.1, hc.2]; decide
  | trans _ _ ih1 ih2 => exact Nat.lt_trans ih1 ih2

theorem wrcEx_ohneLB : Acyclic (PoRf wrcEx) := by
  intro a ha
  exact absurd (wrcEx_porf_lt ha) (Nat.lt_irrefl a)

theorem wrcEx_atom : ∀ (w u w' : Nat), Rf wrcEx w u → IsRmw wrcEx u →
    (fun _ _ => False) w w' → ¬ (fun _ _ => False) w' u := by
  intro w u w' hrf hrmw _hco
  obtain ⟨h1, e1, a1, d1, hev, hkind⟩ := hrmw
  cases wrcEx_rf_cases hrf with
  | inl hc =>
      obtain ⟨-, rfl⟩ := hc
      rcases wrcEx_event_cases hev with ⟨h1c, h2⟩ | ⟨h1c, h2⟩ | ⟨h1c, h2⟩ | ⟨h1c, h2⟩ |
        ⟨h1c, h2⟩ <;>
        cases h1c <;> cases h2 <;> cases hkind
  | inr hc =>
      obtain ⟨-, rfl⟩ := hc
      rcases wrcEx_event_cases hev with ⟨h1c, h2⟩ | ⟨h1c, h2⟩ | ⟨h1c, h2⟩ | ⟨h1c, h2⟩ |
        ⟨h1c, h2⟩ <;>
        cases h1c <;> cases h2 <;> cases hkind

/-- The WRC execution at relaxed orders satisfies the RC11-shaped consistency of machine B at
    the empty write order. -/
theorem wrcEx_consistent : Rc11ConsistentB wrcEx (fun _ _ => False) :=
  ⟨wrcEx_wellFormed, wrcEx_readsFromReal, wrcEx_sourcesWrite, wrcEx_coWellFormed,
    wrcEx_kohaerent, wrcEx_atom, wrcEx_psc_acyclic, wrcEx_ohneLB⟩

/-- But the WRC execution is not TSO-consistent: reads-from (0→1, 2→3), program order (1→2,
    3→4, neither write-to-read) and the initial reads-before edge (4→0) close a TSO cycle. -/
theorem wrcEx_not_tso : ¬ TsoConsistentB wrcEx (fun _ _ => False) := by
  rintro ⟨_, hacyc⟩
  apply hacyc 0
  apply Reach.trans (b := 1)
  · exact Reach.step (Or.inr (Or.inl ⟨_, _, _, _, rfl, rfl⟩))
  · apply Reach.trans (b := 2)
    · exact Reach.step (Or.inl ⟨Or.inl ⟨rfl, rfl⟩, by
        rintro ⟨⟨h1, e1, a1, d1, hev, hkind⟩, -⟩
        rcases wrcEx_event_cases hev with ⟨h1c, h2⟩ | ⟨h1c, h2⟩ | ⟨h1c, h2⟩ | ⟨h1c, h2⟩ |
          ⟨h1c, h2⟩ <;>
          cases h1c <;> cases h2 <;> cases hkind with
        | inl h => cases h
        | inr h => cases h⟩)
    · apply Reach.trans (b := 3)
      · exact Reach.step (Or.inr (Or.inl ⟨_, _, _, _, rfl, rfl⟩))
      · apply Reach.trans (b := 4)
        · exact Reach.step (Or.inl ⟨Or.inr ⟨rfl, rfl⟩, by
            rintro ⟨⟨h1, e1, a1, d1, hev, hkind⟩, -⟩
            rcases wrcEx_event_cases hev with ⟨h1c, h2⟩ | ⟨h1c, h2⟩ | ⟨h1c, h2⟩ | ⟨h1c, h2⟩ |
              ⟨h1c, h2⟩ <;>
              cases h1c <;> cases h2 <;> cases hkind with
            | inl h => cases h
            | inr h => cases h⟩)
        · refine Reach.step (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_⟩))))
          · exact ⟨_, _, _, _, rfl, Or.inl rfl, rfl⟩
          · exact ⟨_, _, _, _, rfl, Or.inl rfl⟩
          · exact ⟨0, ⟨_, _, _, _, rfl, rfl⟩, ⟨_, _, _, _, rfl, rfl⟩⟩
          · decide

end Gabbro.Core.Ref
