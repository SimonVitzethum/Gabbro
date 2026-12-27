module

public import Core.Lang.M0a.Proofs.Front.Tells
public import Core.Lang.M0a.Proofs.Keep.Program
public import Core.Lang.M0a.Proofs.Sound.Loop

/-
  How a context begins: the points of the order, and the places of the locks, which context `0` makes and each other
  takes up at the gate.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {G : Atom → Regs → Prop} {Q : List Exchange → End → Prop} {R S : Regs} {k : KCode} {a : Atom} {n M : Nat}
  {me c : Ctx} {gs : List Nat} {p : Prog} {tr : List Exchange} {e : End} {o : Outcome}

/-- The lines for the order go by, one exchange each. -/
theorem tells_points : ∀ {a : KCode} {Q : List Exchange → End → Prop}, a.Points → (∀ t, t <+: a.said → Q t .cut) →
    Tells (InHand M me) (fun t e => Q (a.said ++ t) e) R k → Tells (InHand M me) Q R (a.app k)
  | .done, _, _, _, h => h
  | .atom (.more x on) a, Q, ha, hc, h => by
    cases x <;> first
      | exact ha.1.elim
      | exact tells_atom nofun trivial (fun h => h) (hc _ List.nil_prefix) fun ev S hd => by
          cases hd with
          | more hd =>
          cases hd
          exact tells_points ha.2 (fun t ht => hc _ ((List.prefix_append_right_inj [_]).mpr ht)) h

/-- A context at the gate that has the places of the locks `ds` and looks for those of `ls`. -/
structure Regs.Waits (R : Regs) (ds ls : List Nat) : Prop where
  words : R.Words
  bare : ∀ a, R.arr a = none
  mine : ∀ l, l ≠ 0 → R.mine l = none
  gate : R.mine 0 ≠ none
  key : ∀ l, R.key l = true ↔ l ∈ ds
  given : R.given = ds ++ ls

/-- One more place is taken up. -/
theorem Regs.Waits.pick {ds ls : List Nat} {l x : Nat} (h : R.Waits ds (l :: ls)) :
    Regs.Waits { R.set n x with key := upd R.key l true } (ds ++ [l]) ls := by
  refine ⟨h.words.set n _ |> fun h => ⟨h.num, h.arr, h.msg⟩, h.bare, h.mine, h.gate, fun i => ?_, by
    rw [List.append_assoc]
    exact h.given⟩
  show upd R.key l true i = true ↔ _
  by_cases hi : i = l
  · exact ⟨fun _ => List.mem_append_right _ (List.mem_singleton.mpr hi), fun _ => if_pos hi⟩
  · rw [show upd R.key l true i = R.key i from if_neg hi, h.key, List.mem_append, List.mem_singleton]
    exact ⟨.inl, fun h => h.resolve_right hi⟩

theorem pickAll_tells (hc : Q [] .cut) (hk : ∀ S, S.Waits gs [] → Tells (InHand M me) Q S k) :
    ∀ {ls ds : List Nat} {R : Regs}, R.Waits ds ls → ds ++ ls = gs → gs.Nodup → gs.length < wordBound →
      Tells (InHand M me) Q R (pickAll n ds.length ls k)
  | [], ds, R, h, he, _, _ => hk R (by rwa [← he, List.append_nil])
  | l :: ls, ds, R, h, he, hn, hl => by
    have hi : ds.length < wordBound := by
      rw [← he, List.length_append, List.length_cons] at hl
      omega
    have h1 : (R.set n ((KExpr.lit ds.length).val R)).num n = ds.length := set_lit hi
    have hd : l ∉ ds := fun hm => (List.nodup_append.mp (he ▸ hn)).2.2 l hm l List.mem_cons_self rfl
    have hk1 : R.key l = false := Bool.eq_false_iff.mpr fun h' => hd ((h.key l).mp h')
    refine tells_set (tells_atom nofun trivial (fun hb => ?_) hc fun ev S hs => ?_)
    · rcases hb with hb | hb | ⟨b, hb⟩
      · refine hb ?_
        rw [h1]
        exact h.given ▸ List.getElem?_append_right (Nat.le_refl _) |>.trans (by rw [Nat.sub_self]; rfl)
      · exact nomatch hk1.symm.trans hb
      · exact hb (h.bare b)
    · cases hs with
      | more hs =>
      cases hs
      rw [show ds.length + 1 = (ds ++ [l]).length from (List.length_append (as := ds) (bs := [l])).symm]
      exact pickAll_tells hc hk h.pick (by rw [List.append_assoc]; exact he) hn hl

/-- The exchanges of a context that gets the places of the locks `gs`, at the gate. -/
def gateOf (gs : List Nat) : List Exchange := if gs.isEmpty then [] else [.lock 0 none, .unlock 0 none]

theorem gateOf_end (ls : List Nat) : ∀ x ∈ gateOf ls, x.OfEnd := fun x hx => by
  unfold gateOf at hx
  split at hx
  · cases hx
  · rcases List.mem_cons.mp hx with rfl | hx
    · trivial
    · rw [List.mem_singleton.mp hx]
      trivial

theorem pickLines_tells (hR : R.New gs) (hn : gs.Nodup) (h0 : 0 ∉ gs) (hl : gs.length < wordBound)
    (hc : ∀ t, t <+: gateOf gs → Q t .cut)
    (h : ∀ S, S.Ready gs → Tells (InHand M me) (fun t e => Q (gateOf gs ++ t) e) S k) :
    Tells (InHand M me) Q R (pickLines n gs k) := by
  unfold pickLines
  unfold gateOf at hc h
  split
  · rename_i hg
    rw [if_pos hg] at h
    rw [List.isEmpty_iff.mp hg] at h
    exact h R (.of hR.words.num hR.words.msg hR.bare hR.mine fun l => by rw [hR.key]; exact ⟨nofun, nofun⟩)
  · rename_i hg
    rw [if_neg hg] at h hc
    refine tells_atom nofun ⟨fun h => (nomatch (hR.key 0).symm.trans h), .inr (.inr rfl)⟩
      (fun hb => hb.elim (fun h => h (hR.mine 0)) fun h => h fun i r hi => nomatch (hR.mine i).symm.trans hi)
      (hc _ List.nil_prefix) fun ev S hd => ?_
    cases hd with
    | more hd =>
    cases hd with
    | @lock _ _ w _ _ hf =>
    have hw : w = none := by
      cases w with
      | none => rfl
      | some _ => exact nomatch hf.1.trans (hR.key 0)
    subst hw
    refine pickAll_tells (ds := []) (hc [_] ⟨[_], rfl⟩) (fun S hS => ?_) ⟨⟨hR.words.num, hR.words.arr, hR.words.msg⟩,
      hR.bare, fun l hl => (if_neg hl).trans (hR.mine l), ?_, fun l => ?_, hR.given⟩ rfl hn hl
    · have hk : S.key 0 = false := Bool.eq_false_iff.mpr fun h' => h0 ((hS.key 0).mp h')
      refine tells_atom nofun (.inr (.inr rfl)) (fun hb => hb.elim hS.gate fun hb => hb none hk) (hc [_] ⟨[_], rfl⟩)
        fun ev T hd => ?_
      cases hd with
      | more hd =>
      cases hd with
      | @unlock _ w _ hw =>
      cases w with
      | some w => exact nomatch hk.symm.trans hw.1
      | none =>
        refine h _ (.of hS.words.num hS.words.msg hS.bare (fun l => ?_) hS.key)
        by_cases hl : l = 0
        · exact if_pos hl
        · exact (if_neg hl).trans (hS.mine l hl)
    · show upd R.mine 0 (some 0) 0 ≠ none
      rw [upd_at]
      exact nofun
    · rw [show (R.took 0 0 none).key l = R.key l from rfl, hR.key]
      exact ⟨nofun, nofun⟩

/-- The runs of the first lines of a context: context `0` reaches the points of the order and makes the places of the
    locks, each other gets those of its locks at the gate and then relies on the points. -/
def Prog.Lead (p : Prog) (c : Ctx) (tr : List Exchange) (o : Outcome) : Prop :=
  if c = 0 then (o = .cut [] ∧ tr <+: p.opening) ∨ ∃ t, tr = p.opening ++ t ∧ Placing p.places [] t o
  else (o = .cut [] ∧ tr <+: gateOf (p.numberAt c).locks ++ p.preface c) ∨
    (o = .fin [] ∧ tr = gateOf (p.numberAt c).locks ++ p.preface c)

/-- The first lines end the run, or are watched up to one of their exchanges, or `B` follows them. -/
def Prog.Leads (p : Prog) (c : Ctx) (B : List Exchange → End → Prop) (tr : List Exchange) (e : End) : Prop :=
  (e = .cut ∧ p.Lead c tr (.cut [])) ∨ (e = .ret ∧ p.Lead c tr .ret) ∨ ∃ t t', tr = t ++ t' ∧ p.Lead c t (.fin []) ∧
    B t' e

/-- A started context is given the places of the locks its body names. -/
theorem Prog.giftsTo_locks (hc : c ∈ p.contexts) (h0 : c ≠ 0) : p.giftsTo c = (p.numberAt c).locks := by
  obtain hc | ⟨i, b, hb, rfl⟩ := p.mem_contexts.mp hc
  · exact absurd hc h0
  · rw [p.numberAt_started hb, Prog.giftsTo, if_neg (Nat.not_lt.mpr (Nat.le_add_right _ _)), Nat.add_sub_cancel_left,
    hb]
    rfl

theorem Prog.Ok.lead_tells (hp : p.Ok) {B : List Exchange → End → Prop} (hR : R.New (p.giftsTo c)) (hc : c ∈ p.contexts)
    (h : ∀ S, S.Ready (p.numberAt c).locks → Tells (InHand (roomWith M (p.numberAt c)) c) B S k) :
    Tells (InHand (roomWith M (p.numberAt c)) c) (p.Leads c B) R ((p.leadOf c).app k) := by
  by_cases h0 : c = 0
  · subst h0
    rw [Prog.leadOf, if_pos rfl, Prog.mainLead, openLines_app, placeAll_app]
    obtain ⟨a, ⟨ha, hs⟩, he⟩ := openLines_eq p.point (placeAll (p.locks.length + 1) p.places [] k)
      1 p.statics p.statics_on
    rw [show KCode.app .done k = k from rfl, he]
    have hs : a.said = p.opening := hs
    have hl : ∀ {t o}, Placing p.places [] t o → p.Lead 0 (a.said ++ t) o := fun h => by
      rw [Prog.Lead, if_pos rfl, hs]
      exact .inr ⟨_, rfl, h⟩
    refine tells_points ha (fun t ht => .inl ⟨rfl, ?_⟩)
      (placeAll_tells _ _ (fun hn => ?_) (.of hR.words.num hR.words.msg
      hR.bare hR.mine fun l => by rw [hR.key]; exact ⟨nofun, nofun⟩) ?_ p.places_pos (fun x hx => ?_)
      (fun h => .inr (.inl ⟨rfl, hl h⟩)) (fun h => .inl ⟨rfl, hl h⟩) fun h' hS => ?_)
    · rw [Prog.Lead, if_pos rfl, ← hs]
      exact .inl ⟨rfl, ht⟩
    · refine Nat.le_trans (Nat.le_mul_of_pos_right _ ?_) (Nat.le_add_left _ _)
      rw [p.numberAt_zero]
      show 0 < (p.latches.map Prod.snd).length
      rw [← p.places_fst, List.length_map]
      exact List.length_pos_iff.mpr hn
    · rw [List.nil_append, p.places_fst]
      exact p.latches_nodup
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact hp.ordered.values _ (Prog.latch_decl hy)
    · rw [List.nil_append, p.places_fst] at hS
      refine (h _ (by rw [p.numberAt_zero]; exact hS)).mono fun t e hq => .inr (.inr ⟨_, _, ?_, hl h', hq⟩)
      rw [List.append_assoc]
  · have hg : p.giftsTo c = (p.numberAt c).locks := Prog.giftsTo_locks hc h0
    rw [hg] at hR
    have hb : (p.numberAt c).locks = p.giftsOf (p.bodyOf c) := by rw [Prog.numberAt, if_neg h0]; rfl
    rw [Prog.leadOf, if_neg h0, Prog.crewLead, pickLines_app, requireAll_app, ← hb]
    obtain ⟨a, ⟨ha, hs⟩, he⟩ := requireAll_eq k ((List.range p.statics.length).map (· + 1)) p.points_on
    have hs : a.said = p.preface c := by rw [hs, Prog.preface, if_neg h0]
    have hl : ∀ {t}, t <+: gateOf (p.numberAt c).locks ++ a.said → p.Lead c t (.cut []) := fun h => by
      rw [Prog.Lead, if_neg h0, ← hs]
      exact .inl ⟨rfl, h⟩
    rw [show KCode.app .done k = k from rfl, he]
    refine pickLines_tells hR (by rw [hb]; exact p.gifts_nodup _) (fun h => Prog.numberAt_pos h rfl) ?_
      (fun t ht => .inl ⟨rfl, hl (ht.trans (List.prefix_append _ _))⟩) fun S hS => tells_points ha
        (fun t ht => .inl ⟨rfl, hl ((List.prefix_append_right_inj _).mpr ht)⟩) ((h S hS).mono fun t e hq =>
          .inr (.inr ⟨_, t, (List.append_assoc _ _ _).symm, ?_, hq⟩))
    · rw [hb]
      have h1 := p.gifts_length (p.bodyOf c)
      have h2 := hp.locks_short
      have h3 := textLimit_word
      omega
    · rw [Prog.Lead, if_neg h0, hs]
      exact .inr ⟨rfl, rfl⟩

end Gabbro.Core.Lang.M0a
