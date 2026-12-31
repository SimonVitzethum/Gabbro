import Base
import Floats
import Scalars
import self
import Wp
import Spec
import Words
import Print
import PageSpec
import PageNode
import Book
import BookWrite

/-! # The book crate: the order, in what it keeps

`put` (Tarjan over the links of a program) only appends declarations
to the order: it never rewrites a slot that stands, every slot it
writes names a declaration (`order < ITEMS`), the count stays within
`ITEMS`, and the links it reads are untouched. That is `SafeFrom`
below, and it is preservable step by step through `put`, hence
through `order`, with the types placed first (some book between
the start and the result has the types-first count). That the
order is complete, that its groups are the strongly connected
pieces and that nothing is placed twice are not proved here;
they need a waiting-stack and clock invariant over `put`.
-/
open Gab' Spec

theorem next_assoc {α β γ σ ρ : Type} {x : Gab'.Flow α σ ρ} {f : α → Gab'.Flow β σ ρ}
    {g : β → Gab'.Flow γ σ ρ} {G : γ → Prop} {S A : σ → Prop} {R : ρ → Prop} :
    (Gab'.next (Gab'.next x f) g).wp G S A R ↔
      (Gab'.next x (fun a => Gab'.next (f a) g)).wp G S A R := by
  cases x <;> exact Iff.rfl

theorem items_pos : 0 < ITEMS := by
  show 0 < Prog.«.scratch-syntax/lean-export/crates/book.book».«ITEMS»
  unfold Prog.«.scratch-syntax/lean-export/crates/book.book».«ITEMS»
  unfold Prog.«.scratch-syntax/lean-export/crates/program.tables».«ITEMS»
  rw [show (1 : Int) <<< 21 = 2097152 from rfl]
  omega

/-- Replacing entry `i` (inside the book) keeps every field that the
new entry keeps, everywhere. -/
theorem upd_keep_lt {α : Type} (get : OfT → α) (b : BookT) (hb : b.«of».len = ITEMS)
    {i : Int} (v : OfT) (hv : get v = get b.«of»[i]!) (hi0 : 0 ≤ i) (hi1 : i < ITEMS) :
    ∀ j, 0 ≤ j → j < ITEMS →
      get (b.«set'of» (Gab'.set b.«of» i v)).«of»[j]! = get b.«of»[j]! := by
  intro j hj0 hj1
  by_cases hji : j = i
  · subst hji
    rw [entry_self b hb v hi0 hi1]
    exact hv
  · rw [entry_ne b hb v hi0 hi1 hj0 hji]

/-- Replacing entry `i` (outside the book) keeps every field everywhere in the book. -/
theorem upd_keep_ge {α : Type} (get : OfT → α) (b : BookT) (_hb : b.«of».len = ITEMS)
    {i : Int} (v : OfT) (hi : ITEMS ≤ i) :
    ∀ j, 0 ≤ j → j < ITEMS →
      get (b.«set'of» (Gab'.set b.«of» i v)).«of»[j]! = get b.«of»[j]! := by
  intro j hj0 hj1
  have hi0 : 0 ≤ i := by omega
  have hji : j ≠ i := by omega
  have e : (b.«set'of» (Gab'.set b.«of» i v)).«of»[j]! = b.«of»[j]! :=
    set_get_ne b.«of» v hi0 hj0 hji
  exact congrArg get e

/-- What `put` and `order` keep of a book: earlier slots stand,
new slots name declarations, the count is in bounds, links stand. -/
def SafeFrom (b0 b : BookT) : Prop :=
  0 ≤ b0.«count» ∧ b0.«count» ≤ b.«count» ∧ b.«count» ≤ ITEMS ∧
  (∀ slot, 0 ≤ slot → slot < b0.«count» →
    b.«of»[slot]!.«order» = b0.«of»[slot]!.«order» ∧ b.«of»[slot]!.«ends» = b0.«of»[slot]!.«ends») ∧
  (∀ slot, b0.«count» ≤ slot → slot < b.«count» →
    0 ≤ b.«of»[slot]!.«order» ∧ b.«of»[slot]!.«order» < ITEMS) ∧
  b.«of».len = ITEMS ∧ b.«link» = b0.«link» ∧
  (∀ j, 0 ≤ j → j < ITEMS →
    b.«of»[j]!.«link_from» = b0.«of»[j]!.«link_from» ∧ b.«of»[j]!.«link_to» = b0.«of»[j]!.«link_to»)

theorem safe_refl (b : BookT) (hb : b.«of».len = ITEMS) (hc0 : 0 ≤ b.«count»)
    (hc : b.«count» ≤ ITEMS) :
    SafeFrom b b :=
  ⟨hc0, Int.le_refl _, hc, fun _ _ _ => ⟨rfl, rfl⟩, fun _ h1 h2 => by omega, hb, rfl,
    fun _ _ _ => ⟨rfl, rfl⟩⟩

theorem safe_trans {b0 b1 b2 : BookT} (h1 : SafeFrom b0 b1) (h2 : SafeFrom b1 b2) :
    SafeFrom b0 b2 := by
  obtain ⟨hc0, c01, c1, p1, s1, l1, k1, f1⟩ := h1
  obtain ⟨-, c12, c2, p2, s2, l2, k2, f2⟩ := h2
  refine ⟨hc0, Int.le_trans c01 c12, c2, ?_, ?_, l2, k2.trans k1, ?_⟩
  · intro slot hs0 hs1
    obtain ⟨o1, e1⟩ := p1 slot hs0 hs1
    obtain ⟨o2, e2⟩ := p2 slot hs0 (by omega)
    exact ⟨o2.trans o1, e2.trans e1⟩
  · intro slot hs1 hs2
    by_cases hlt : slot < b1.«count»
    · obtain ⟨o2, -⟩ := p2 slot (by omega) hlt
      rw [o2]
      exact s1 slot hs1 hlt
    · exact s2 slot (by omega) hs2
  · intro j hj0 hj1
    obtain ⟨a1, a2⟩ := f2 j hj0 hj1
    obtain ⟨a0, a20⟩ := f1 j hj0 hj1
    exact ⟨a1.trans a0, a2.trans a20⟩

/-- `put` on a declaration already found does nothing. -/
theorem put_of_found (b : BookT) (clock first : Int)
    (h : b.«of»[first]!.«found» ≠ 0) :
    Prog.«.scratch-syntax/lean-export/crates/book.book».«put» b clock first = ((), b, clock) := by
  unfold Prog.«.scratch-syntax/lean-export/crates/book.book».«put»
  rw [ite_eq_left h]
  simp only [Gab'.body, Gab'.next]

#print axioms put_of_found

/-- One field update inside the book keeps `SafeFrom`, if it keeps
the order, the ends and the links at its own index. -/
theorem safe_upd {b0 b : BookT} (h : SafeFrom b0 b) (hb : b.«of».len = ITEMS)
    {i : Int} (v : OfT)
    (hvo : v.«order» = b.«of»[i]!.«order») (hve : v.«ends» = b.«of»[i]!.«ends»)
    (hvf : v.«link_from» = b.«of»[i]!.«link_from») (hvt : v.«link_to» = b.«of»[i]!.«link_to»)
    (hi0 : 0 ≤ i) (hi1 : i < ITEMS) :
    SafeFrom b0 (b.«set'of» (Gab'.set b.«of» i v)) := by
  obtain ⟨hc0, cle, cge, hpref, hslots, hlen, hlink, hlf⟩ := h
  refine ⟨hc0, cle, cge, ?_, ?_, ?_, hlink, ?_⟩
  · intro slot hs0 hs1
    exact ⟨(upd_keep_lt (fun e : OfT => e.«order») b hb v hvo hi0 hi1 slot hs0 (by omega)).trans
      (hpref slot hs0 hs1).1,
      (upd_keep_lt (fun e : OfT => e.«ends») b hb v hve hi0 hi1 slot hs0 (by omega)).trans
      (hpref slot hs0 hs1).2⟩
  · intro slot hs1 hs2
    change slot < b.«count» at hs2
    have e := upd_keep_lt (fun e : OfT => e.«order») b hb v hvo hi0 hi1 slot
      (by omega) (by omega)
    rw [e]
    exact hslots slot hs1 hs2
  · rw [upd_len]; exact hlen
  · intro j hj0 hj1
    exact ⟨(upd_keep_lt (fun e : OfT => e.«link_from») b hb v hvf hi0 hi1 j hj0 hj1).trans
      (hlf j hj0 hj1).1,
      (upd_keep_lt (fun e : OfT => e.«link_to») b hb v hvt hi0 hi1 j hj0 hj1).trans
      (hlf j hj0 hj1).2⟩

/-- One field update at or after the counted slots keeps `SafeFrom`
even for `ends` (the counted prefix cannot be that index). -/
theorem safe_upd_at_ge {b0 b : BookT} (h : SafeFrom b0 b) (hb : b.«of».len = ITEMS)
    {i : Int} (v : OfT)
    (hvo : v.«order» = b.«of»[i]!.«order»)
    (hvf : v.«link_from» = b.«of»[i]!.«link_from») (hvt : v.«link_to» = b.«of»[i]!.«link_to»)
    (hi0 : 0 ≤ i) (hi1 : i < ITEMS) (hge : b0.«count» ≤ i) :
    SafeFrom b0 (b.«set'of» (Gab'.set b.«of» i v)) := by
  obtain ⟨hc0, cle, cge, hpref, hslots, hlen, hlink, hlf⟩ := h
  refine ⟨hc0, cle, cge, ?_, ?_, ?_, hlink, ?_⟩
  · intro slot hs0 hs1
    have hne : slot ≠ i := by omega
    have e1 : (b.«set'of» (Gab'.set b.«of» i v)).«of»[slot]! = b.«of»[slot]! :=
      entry_ne b hb v hi0 hi1 hs0 hne
    rw [e1]
    exact hpref slot hs0 hs1
  · intro slot hs1 hs2
    change slot < b.«count» at hs2
    have e := upd_keep_lt (fun e : OfT => e.«order») b hb v hvo hi0 hi1 slot
      (by omega) (by omega)
    rw [e]
    exact hslots slot hs1 hs2
  · rw [upd_len]; exact hlen
  · intro j hj0 hj1
    exact ⟨(upd_keep_lt (fun e : OfT => e.«link_from») b hb v hvf hi0 hi1 j hj0 hj1).trans
      (hlf j hj0 hj1).1,
      (upd_keep_lt (fun e : OfT => e.«link_to») b hb v hvt hi0 hi1 j hj0 hj1).trans
      (hlf j hj0 hj1).2⟩

/-- Writing the order at the count slot keeps `SafeFrom` (the slot
is new, behind the counted prefix). -/
theorem safe_set_order {b0 b : BookT} (h : SafeFrom b0 b) (hb : b.«of».len = ITEMS)
    (hc : b.«count» < ITEMS) {v : Int} (hv0 : 0 ≤ v) (hv1 : v < ITEMS) :
    SafeFrom b0 (b.«set'of» (Gab'.set b.«of» b.«count»
      (b.«of»[b.«count»]!.«set'order» v))) := by
  obtain ⟨hc0, cle, cge, hpref, hslots, hlen, hlink, hlf⟩ := h
  have hc0' : 0 ≤ b.«count» := Int.le_trans hc0 cle
  refine ⟨hc0, cle, cge, ?_, ?_, ?_, hlink, ?_⟩
  · intro slot hs0 hs1
    have hne : slot ≠ b.«count» := by omega
    have e1 : (b.«set'of» (Gab'.set b.«of» b.«count»
        (b.«of»[b.«count»]!.«set'order» v))).«of»[slot]! = b.«of»[slot]! :=
      entry_ne b hb _ hc0' hc hs0 hne
    rw [e1]
    exact hpref slot hs0 hs1
  · intro slot hs1 hs2
    change slot < b.«count» at hs2
    by_cases hlt : slot < b.«count»
    · have hs0 : 0 ≤ slot := by omega
      have hne : slot ≠ b.«count» := by omega
      have e1 : (b.«set'of» (Gab'.set b.«of» b.«count»
          (b.«of»[b.«count»]!.«set'order» v))).«of»[slot]! = b.«of»[slot]! :=
        entry_ne b hb _ hc0' hc hs0 hne
      rw [e1]
      exact hslots slot hs1 hlt
    · have heq : slot = b.«count» := by omega
      subst heq
      have e1 : (b.«set'of» (Gab'.set b.«of» b.«count»
          (b.«of»[b.«count»]!.«set'order» v))).«of»[b.«count»]!.«order» = v := by
        rw [entry_self b hb _ hc0' hc]
      rw [e1]
      exact ⟨hv0, hv1⟩
  · rw [upd_len]; exact hlen
  · intro j hj0 hj1
    exact ⟨(upd_keep_lt (fun e : OfT => e.«link_from») b hb (b.«of»[b.«count»]!.«set'order» v) rfl hc0' hc j hj0 hj1).trans
      (hlf j hj0 hj1).1,
      (upd_keep_lt (fun e : OfT => e.«link_to») b hb (b.«of»[b.«count»]!.«set'order» v) rfl hc0' hc j hj0 hj1).trans
      (hlf j hj0 hj1).2⟩

/-- Counting the slot just written keeps `SafeFrom`. -/
theorem safe_set_count {b0 b : BookT} (h : SafeFrom b0 b)
    (hc : b.«count» < ITEMS) (hv : 0 ≤ b.«of»[b.«count»]!.«order» ∧ b.«of»[b.«count»]!.«order» < ITEMS) :
    SafeFrom b0 (b.«set'count» (b.«count» + 1)) := by
  obtain ⟨hc0, cle, cge, hpref, hslots, hlen, hlink, hlf⟩ := h
  refine ⟨hc0, by show b0.«count» ≤ b.«count» + 1; omega,
    by show b.«count» + 1 ≤ ITEMS; omega, ?_, ?_, hlen, hlink, hlf⟩
  · intro slot hs0 hs1
    exact hpref slot hs0 hs1
  · intro slot hs1 hs2
    change slot < b.«count» + 1 at hs2
    by_cases hlt : slot < b.«count»
    · exact hslots slot hs1 hlt
    · have heq : slot = b.«count» := by omega
      subst heq
      exact hv

/-- The link list holds no negative places. -/
def LinkNN (b : BookT) : Prop := ∀ m, 0 ≤ m → m < b.«link».len → 0 ≤ b.«link»[m]!

theorem safe_linkNN {b0 b : BookT} (h : SafeFrom b0 b) (h0 : LinkNN b0) : LinkNN b := by
  intro m hm0 hm1
  have e : b.«link» = b0.«link» := h.2.2.2.2.2.2.1
  rw [e] at hm1 ⊢
  exact h0 m hm0 hm1

theorem getElem_neg (xs : List Int) (i : Int) (h : i < 0) : xs[i]! = 0 := by
  show (if 0 ≤ i then xs[i.toNat]? else none).getD default = 0
  rw [ite_eq_right (by omega)]
  rfl

/-- The path places up to `dd` name declarations. -/
def PathOK (b : BookT) (dd : Int) : Prop :=
  ∀ d, 0 ≤ d → d ≤ dd → 0 ≤ b.«of»[d]!.«path» ∧ b.«of»[d]!.«path» < ITEMS

/-- The waiting places before `ww` name declarations. -/
def WaitOK (b : BookT) (ww : Int) : Prop :=
  ∀ j, 0 ≤ j → j < ww → 0 ≤ b.«of»[j]!.«waiting» ∧ b.«of»[j]!.«waiting» < ITEMS

/-- One iteration state of `put` is safe. -/
def Inv4 (b0 : BookT) (st : Int × BookT × Int × Int) : Prop :=
  SafeFrom b0 st.2.1 ∧ PathOK st.2.1 st.2.2.2 ∧ WaitOK st.2.1 st.2.2.1 ∧
    0 ≤ st.2.2.2 ∧ 0 ≤ st.2.2.1

/-- One pass of the pop loop of `put`: take one waiting declaration
off the stack, put it in the order, and stop at `now`. -/
def popBody (cc nn : Int) (st : Int × BookT) :
    Gab'.Flow (Int × BookT) (Int × BookT) (Unit × BookT × Int) :=
  let ww := st.1 - 1
  Gab'.next (if ww ≥ ITEMS then .ret ((), st.2, cc) else .go ()) fun () =>
  Gab'.next (if st.2.«of»[ww]!.«waiting» ≥ ITEMS ∨ st.2.«count» ≥ ITEMS then
      .ret ((), st.2, cc) else .go ()) fun () =>
  let b1 := st.2.«set'of» (Gab'.set st.2.«of» st.2.«of»[ww]!.«waiting»
    (st.2.«of»[st.2.«of»[ww]!.«waiting»]!.«set'waits» false))
  let c := b1.«count»
  let b2 := b1.«set'of» (Gab'.set b1.«of» c (b1.«of»[c]!.«set'order» st.2.«of»[ww]!.«waiting»))
  let b3 := b2.«set'of» (Gab'.set b2.«of» c
    (b2.«of»[c]!.«set'ends» (Gab'.dec (st.2.«of»[ww]!.«waiting» = nn))))
  let b4 := b3.«set'count» (c + 1)
  Gab'.next (if st.2.«of»[ww]!.«waiting» = nn then .stop (ww, b4) else .go ()) fun () =>
    .go (ww, b4)

/-- After the edges of `now` are exhausted: perhaps pop its group,
then step the depth down. -/
def exhFlow (cc nn dd : Int) (st : Int × BookT) :
    Gab'.Flow (Int × BookT × Int × Int) (Int × BookT × Int × Int) (Unit × BookT × Int) :=
  Gab'.next (if st.2.«of»[nn]!.«low» = st.2.«of»[nn]!.«found» then
      Gab'.next (Gab'.loop st (fun s => Gab'.dec (s.1 > 0)) (popBody cc nn)) (fun s => .go s)
    else .go st)
    (fun s => Gab'.next (if dd = 0 then .ret ((), s.2, cc) else .go ()) fun () =>
      .go (cc, s.2, s.1, dd - 1))

/-- The edge step of `put` at `nn`: a fresh target descends, a seen
target lowers `low`, and both go on; a new target is placed. -/
def atFlow (cc ww dd nn : Int) (bb : BookT) :
    Gab'.Flow (Int × BookT × Int × Int) (Int × BookT × Int × Int) (Unit × BookT × Int) :=
  Gab'.next (if bb.«of»[nn]!.«next» < bb.«of»[nn]!.«link_to» ∧
        bb.«of»[nn]!.«next» < bb.«link».len then
    (fun to => Gab'.next (if to ≥ ITEMS then
        .again (cc, bb.«set'of» (Gab'.set bb.«of» nn
          (bb.«of»[nn]!.«set'next» (Gab'.wrap Gab'.u32 (bb.«of»[nn]!.«next» + 1)))), ww, dd)
      else .go bb) (fun bb => Gab'.next (if bb.«of»[to]!.«found» = 0 then
        Gab'.next (if dd + 1 ≥ ITEMS then .ret ((), bb, cc) else .go ()) fun () =>
          .again (cc, bb.«set'of» (Gab'.set bb.«of» (dd + 1)
            (bb.«of»[dd + 1]!.«set'path» to)), ww, dd + 1)
        else .go (dd, bb)) (fun (dd, bb) =>
          let bb1 := bb.«set'of» (Gab'.set bb.«of» nn
            (bb.«of»[nn]!.«set'next» (Gab'.wrap Gab'.u32 (bb.«of»[nn]!.«next» + 1))))
          let bb2 := if bb1.«of»[to]!.«waits» ∧ bb1.«of»[to]!.«low» < bb1.«of»[nn]!.«low» then
            bb1.«set'of» (Gab'.set bb1.«of» nn (bb1.«of»[nn]!.«set'low» bb1.«of»[to]!.«low»))
            else bb1
          .again (cc, bb2, ww, dd))))
    (bb.«link»[bb.«of»[nn]!.«next»]!)
  else .go (bb, dd))
  (fun (bb, dd) => exhFlow cc nn dd (ww, bb))

theorem depth_tail {b0 : BookT} {cc : Int} {bb : BookT} {ww dd : Int}
    (hSafe : SafeFrom b0 bb) (hpath : PathOK bb dd) (hW : WaitOK bb ww)
    (hww0 : 0 ≤ ww) (hdd0 : 0 ≤ dd) :
    (Gab'.next (if dd = 0 then .ret ((), bb, cc) else .go ())
      (fun () => .go (cc, bb, ww, dd - 1))).wp
      (Inv4 b0) (Inv4 b0) (Inv4 b0) (fun r => SafeFrom b0 r.2.1) := by
  rw [Gab'.wp_next_ite]
  refine ⟨fun hd => ?_, fun hd => ?_⟩
  · simp only [Gab'.wp_next, Gab'.wp_ret]
    exact hSafe
  · simp only [Gab'.wp_next_go, Gab'.wp_go]
    dsimp only [Inv4]
    exact ⟨hSafe, fun d hd1 hd2 => hpath d hd1 (by omega), hW, by omega, hww0⟩

theorem pop_loop {b0 : BookT} {cc nn ww dd : Int} {bb : BookT} {τ : Type} {S A : τ → Prop}
    (hSafe : SafeFrom b0 bb) (hpath : PathOK bb dd) (hW : WaitOK bb ww)
    (hww0 : 0 ≤ ww) (hww1 : ww ≤ ITEMS) (hdd1 : dd < ITEMS)
    (hnn0 : 0 ≤ nn) (hnn1 : nn < ITEMS) :
    (Gab'.loop (ww, bb) (fun s => Gab'.dec (s.1 > 0)) (popBody cc nn)).wp
      (fun s => SafeFrom b0 s.2 ∧ PathOK s.2 dd ∧ WaitOK s.2 s.1 ∧ 0 ≤ s.1) S A
      (fun r => SafeFrom b0 r.2.1) := by
  refine Gab'.loop_wp (m := fun s : Int × BookT => s.1)
    (fun s => SafeFrom b0 s.2 ∧ PathOK s.2 dd ∧ WaitOK s.2 s.1 ∧ 0 ≤ s.1 ∧ s.1 ≤ ITEMS)
    ⟨hSafe, hpath, hW, hww0, hww1⟩ ?_ ?_
  · rintro ⟨ww, bb⟩ ⟨hSafe, hpath, hW, hww0, hww1⟩ hc
    dsimp only at hc
    have hwwpos : 0 < ww := of_decide_eq_true hc
    have hlenb : bb.«of».len = ITEMS := hSafe.2.2.2.2.2.1
    have hc0b : 0 ≤ bb.«count» := Int.le_trans hSafe.1 hSafe.2.1
    have hone : 0 ≤ bb.«of»[ww - 1]!.«waiting» ∧ bb.«of»[ww - 1]!.«waiting» < ITEMS :=
      hW (ww - 1) (by omega) (by omega)
    unfold popBody
    dsimp only
    rw [Gab'.wp_next_ite]
    refine ⟨fun hg => ?_, fun hg => ?_⟩
    · simp only [Gab'.wp_next, Gab'.wp_ret]
      exact hSafe
    · simp only [Gab'.wp_next_go]
      rw [Gab'.wp_next_ite]
      refine ⟨fun hg2 => ?_, fun hg2 => ?_⟩
      · simp only [Gab'.wp_next, Gab'.wp_ret]
        exact hSafe
      · simp only [Gab'.wp_next_go]
        have hcb : bb.«count» < ITEMS := by omega
        let pb1 : BookT := bb.«set'of» (Gab'.set bb.«of» bb.«of»[ww - 1]!.«waiting»
          (bb.«of»[bb.«of»[ww - 1]!.«waiting»]!.«set'waits» false))
        let pb2 : BookT := pb1.«set'of» (Gab'.set pb1.«of» pb1.«count»
          (pb1.«of»[pb1.«count»]!.«set'order» bb.«of»[ww - 1]!.«waiting»))
        let pb3 : BookT := pb2.«set'of» (Gab'.set pb2.«of» pb2.«count»
          (pb2.«of»[pb2.«count»]!.«set'ends» (Gab'.dec (bb.«of»[ww - 1]!.«waiting» = nn))))
        let pb4 : BookT := pb3.«set'count» (pb1.«count» + 1)
        have hcnt1 : pb1.«count» = bb.«count» := rfl
        have hcnt2 : pb2.«count» = pb1.«count» := rfl
        have hcnt3 : pb3.«count» = pb2.«count» := rfl
        have hcnt10 : 0 ≤ pb1.«count» := by rw [hcnt1]; exact hc0b
        have hcnt1lt : pb1.«count» < ITEMS := by rw [hcnt1]; exact hcb
        have hcnt20 : 0 ≤ pb2.«count» := by rw [hcnt2]; exact hcnt10
        have hcnt2lt : pb2.«count» < ITEMS := by rw [hcnt2]; exact hcnt1lt
        have hlen1 : pb1.«of».len = ITEMS := (upd_len bb _).trans hlenb
        have hlen2 : pb2.«of».len = ITEMS := (upd_len pb1 _).trans hlen1
        have hlen3 : pb3.«of».len = ITEMS := (upd_len pb2 _).trans hlen2
        have hs1 : SafeFrom b0 pb1 := safe_upd hSafe hlenb
          (bb.«of»[bb.«of»[ww - 1]!.«waiting»]!.«set'waits» false) rfl rfl rfl rfl hone.1 hone.2
        have hs2 : SafeFrom b0 pb2 := safe_set_order hs1 hlen1 hcnt1lt hone.1 hone.2
        have hs3 : SafeFrom b0 pb3 := safe_upd_at_ge hs2 hlen2
          (pb2.«of»[pb2.«count»]!.«set'ends» (Gab'.dec (bb.«of»[ww - 1]!.«waiting» = nn)))
          rfl rfl rfl hcnt20 hcnt2lt (by rw [hcnt2, hcnt1]; exact hSafe.2.1)
        have hord3 : 0 ≤ pb3.«of»[pb3.«count»]!.«order» ∧
            pb3.«of»[pb3.«count»]!.«order» < ITEMS := by
          have e2 : pb2.«of»[pb1.«count»]!.«order» = bb.«of»[ww - 1]!.«waiting» := by
            rw [show pb2 = pb1.«set'of» (Gab'.set pb1.«of» pb1.«count»
                (pb1.«of»[pb1.«count»]!.«set'order» bb.«of»[ww - 1]!.«waiting»)) from rfl,
              entry_self pb1 hlen1 _ hcnt10 hcnt1lt]
          have e3 : pb3.«of»[pb1.«count»]!.«order» = pb2.«of»[pb1.«count»]!.«order» := by
            rw [show pb3 = pb2.«set'of» (Gab'.set pb2.«of» pb2.«count»
                (pb2.«of»[pb2.«count»]!.«set'ends» (Gab'.dec (bb.«of»[ww - 1]!.«waiting» = nn)))) from rfl]
            exact upd_keep_lt (fun e : OfT => e.«order») pb2 hlen2
              (pb2.«of»[pb2.«count»]!.«set'ends» (Gab'.dec (bb.«of»[ww - 1]!.«waiting» = nn)))
              rfl hcnt20 hcnt2lt pb1.«count» hcnt10 hcnt1lt
          rw [hcnt3, hcnt2, e3, e2]
          exact hone
        have hs4 : SafeFrom b0 pb4 :=
          safe_set_count hs3 (by rw [hcnt3, hcnt2]; exact hcnt1lt) hord3
        have hpath1 : PathOK pb1 dd := fun d hd0 hd1 => by
          rw [show pb1 = bb.«set'of» (Gab'.set bb.«of» bb.«of»[ww - 1]!.«waiting»
              (bb.«of»[bb.«of»[ww - 1]!.«waiting»]!.«set'waits» false)) from rfl]
          have e := upd_keep_lt (fun e : OfT => e.«path») bb hlenb
            (bb.«of»[bb.«of»[ww - 1]!.«waiting»]!.«set'waits» false) rfl
            hone.1 hone.2 d hd0 (by omega)
          rw [e]
          exact hpath d hd0 hd1
        have hpath2 : PathOK pb2 dd := fun d hd0 hd1 => by
          rw [show pb2 = pb1.«set'of» (Gab'.set pb1.«of» pb1.«count»
              (pb1.«of»[pb1.«count»]!.«set'order» bb.«of»[ww - 1]!.«waiting»)) from rfl]
          have e := upd_keep_lt (fun e : OfT => e.«path») pb1 hlen1
            (pb1.«of»[pb1.«count»]!.«set'order» bb.«of»[ww - 1]!.«waiting») rfl
            hcnt10 hcnt1lt d hd0 (by omega)
          rw [e]
          exact hpath1 d hd0 hd1
        have hpath3 : PathOK pb3 dd := fun d hd0 hd1 => by
          rw [show pb3 = pb2.«set'of» (Gab'.set pb2.«of» pb2.«count»
              (pb2.«of»[pb2.«count»]!.«set'ends» (Gab'.dec (bb.«of»[ww - 1]!.«waiting» = nn)))) from rfl]
          have e := upd_keep_lt (fun e : OfT => e.«path») pb2 hlen2
            (pb2.«of»[pb2.«count»]!.«set'ends» (Gab'.dec (bb.«of»[ww - 1]!.«waiting» = nn))) rfl
            hcnt20 hcnt2lt d hd0 (by omega)
          rw [e]
          exact hpath2 d hd0 hd1
        have hpath4 : PathOK pb4 dd := fun d hd0 hd1 => by
          rw [show pb4 = pb3.«set'count» (pb1.«count» + 1) from rfl]
          exact hpath3 d hd0 hd1
        have hW1 : WaitOK pb1 (ww - 1) := fun j hj0 hj1 => by
          rw [show pb1 = bb.«set'of» (Gab'.set bb.«of» bb.«of»[ww - 1]!.«waiting»
              (bb.«of»[bb.«of»[ww - 1]!.«waiting»]!.«set'waits» false)) from rfl]
          have e := upd_keep_lt (fun e : OfT => e.«waiting») bb hlenb
            (bb.«of»[bb.«of»[ww - 1]!.«waiting»]!.«set'waits» false) rfl
            hone.1 hone.2 j hj0 (by omega)
          rw [e]
          exact hW j hj0 (by omega)
        have hW2 : WaitOK pb2 (ww - 1) := fun j hj0 hj1 => by
          rw [show pb2 = pb1.«set'of» (Gab'.set pb1.«of» pb1.«count»
              (pb1.«of»[pb1.«count»]!.«set'order» bb.«of»[ww - 1]!.«waiting»)) from rfl]
          have e := upd_keep_lt (fun e : OfT => e.«waiting») pb1 hlen1
            (pb1.«of»[pb1.«count»]!.«set'order» bb.«of»[ww - 1]!.«waiting») rfl
            hcnt10 hcnt1lt j hj0 (by omega)
          rw [e]
          exact hW1 j hj0 hj1
        have hW3 : WaitOK pb3 (ww - 1) := fun j hj0 hj1 => by
          rw [show pb3 = pb2.«set'of» (Gab'.set pb2.«of» pb2.«count»
              (pb2.«of»[pb2.«count»]!.«set'ends» (Gab'.dec (bb.«of»[ww - 1]!.«waiting» = nn)))) from rfl]
          have e := upd_keep_lt (fun e : OfT => e.«waiting») pb2 hlen2
            (pb2.«of»[pb2.«count»]!.«set'ends» (Gab'.dec (bb.«of»[ww - 1]!.«waiting» = nn))) rfl
            hcnt20 hcnt2lt j hj0 (by omega)
          rw [e]
          exact hW2 j hj0 hj1
        have hW4 : WaitOK pb4 (ww - 1) := fun j hj0 hj1 => by
          rw [show pb4 = pb3.«set'count» (pb1.«count» + 1) from rfl]
          exact hW3 j hj0 hj1
        rw [Gab'.wp_next_ite]
        refine ⟨fun honeq => ?_, fun honeq => ?_⟩
        · simp only [Gab'.wp_next, Gab'.wp_stop]
          exact ⟨hs4, hpath4, hW4, by omega⟩
        · simp only [Gab'.wp_next_go, Gab'.wp_go]
          exact ⟨⟨hs4, hpath4, hW4, by omega, by omega⟩, by omega⟩
  · intro s hs _
    obtain ⟨h1, h2, h3, h4, -⟩ := hs
    exact ⟨h1, h2, h3, h4⟩

theorem exhausted_wp {b0 : BookT} {cc ww dd nn : Int} {bb : BookT}
    (hSafe : SafeFrom b0 bb) (hpath : PathOK bb dd) (hW : WaitOK bb ww)
    (hdd0 : 0 ≤ dd) (hdd1 : dd < ITEMS) (hww0 : 0 ≤ ww) (hww1 : ww ≤ ITEMS)
    (hnn0 : 0 ≤ nn) (hnn1 : nn < ITEMS) :
    (exhFlow cc nn dd (ww, bb)).wp (Inv4 b0) (Inv4 b0) (Inv4 b0)
      (fun r => SafeFrom b0 r.2.1) := by
  unfold exhFlow
  dsimp only
  refine Gab'.next_of (fun s : Int × BookT =>
    SafeFrom b0 s.2 ∧ PathOK s.2 dd ∧ WaitOK s.2 s.1 ∧ 0 ≤ s.1) ?_ ?_
  · rw [Gab'.wp_ite]
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · refine Gab'.next_of (fun s : Int × BookT =>
        SafeFrom b0 s.2 ∧ PathOK s.2 dd ∧ WaitOK s.2 s.1 ∧ 0 ≤ s.1) ?_ ?_
      · exact pop_loop hSafe hpath hW hww0 hww1 hdd1 hnn0 hnn1
      · intro s hs
        simp only [Gab'.wp_go]
        exact hs
    · simp only [Gab'.wp_go]
      exact ⟨hSafe, hpath, hW, hww0⟩
  · rintro ⟨ww, bb⟩ ⟨hSafe, hpath, hW, hww0⟩
    exact depth_tail hSafe hpath hW hww0 hdd0

theorem at_wp {b0 : BookT} {cc ww dd nn : Int} {bb : BookT}
    (hSafe : SafeFrom b0 bb) (hpath : PathOK bb dd) (hW : WaitOK bb ww)
    (hdd0 : 0 ≤ dd) (hdd1 : dd < ITEMS) (hww0 : 0 ≤ ww) (hww1 : ww ≤ ITEMS)
    (hnn0 : 0 ≤ nn) (hnn1 : nn < ITEMS) (hlinknn : LinkNN bb) :
    (atFlow cc ww dd nn bb).wp (Inv4 b0) (Inv4 b0) (Inv4 b0)
      (fun r => SafeFrom b0 r.2.1) := by
  have hlenb : bb.«of».len = ITEMS := hSafe.2.2.2.2.2.1
  unfold atFlow
  dsimp only
  rw [Gab'.wp_next_ite]
  refine ⟨fun hat => ?_, fun hat => ?_⟩
  · generalize hto_def : bb.«link»[bb.«of»[nn]!.«next»]! = to
    have hto0 : 0 ≤ to := by
      by_cases hat0 : 0 ≤ bb.«of»[nn]!.«next»
      · rw [← hto_def]
        exact hlinknn _ hat0 hat.2
      · have e : to = 0 := by
          rw [← hto_def]
          exact getElem_neg _ _ (by omega)
        omega
    rw [next_assoc, Gab'.wp_next_ite]
    refine ⟨fun hto => ?_, fun hto => ?_⟩
    · simp only [Gab'.wp_next, Gab'.wp_again]
      dsimp only [Inv4]
      refine ⟨?_, ?_, ?_, hdd0, hww0⟩
      · exact safe_upd hSafe hlenb _ rfl rfl rfl rfl hnn0 hnn1
      · intro d hd0 hd1
        have e := upd_keep_lt (fun e : OfT => e.«path») bb hlenb
          (bb.«of»[nn]!.«set'next» (Gab'.wrap Gab'.u32 (bb.«of»[nn]!.«next» + 1)))
          rfl hnn0 hnn1 d hd0 (by omega)
        rw [e]
        exact hpath d hd0 hd1
      · intro j hj0 hj1
        have e := upd_keep_lt (fun e : OfT => e.«waiting») bb hlenb
          (bb.«of»[nn]!.«set'next» (Gab'.wrap Gab'.u32 (bb.«of»[nn]!.«next» + 1)))
          rfl hnn0 hnn1 j hj0 (by omega)
        rw [e]
        exact hW j hj0 hj1
    · simp only [Gab'.wp_next_go]
      refine Gab'.next_of (fun s : BookT × Int =>
        Inv4 b0 (cc, s.1, ww, s.2) ∧ s.2 < ITEMS) ?_ ?_
      · refine Gab'.next_of (fun s : Int × BookT =>
          SafeFrom b0 s.2 ∧ PathOK s.2 s.1 ∧ WaitOK s.2 ww ∧ 0 ≤ s.1 ∧ s.1 < ITEMS ∧ 0 ≤ ww) ?_ ?_
        · rw [Gab'.wp_ite]
          refine ⟨fun hfoundto => ?_, fun hfoundto => ?_⟩
          · rw [Gab'.wp_next_ite]
            refine ⟨fun hdg => ?_, fun hdg => ?_⟩
            · simp only [Gab'.wp_next, Gab'.wp_ret]
              exact hSafe
            · simp only [Gab'.wp_next_go, Gab'.wp_again]
              dsimp only [Inv4]
              refine ⟨?_, ?_, ?_, by omega, hww0⟩
              · exact safe_upd hSafe hlenb _ rfl rfl rfl rfl (by omega) (by omega)
              · intro d hd0 hd1
                by_cases hdeq : d = dd + 1
                · subst hdeq
                  rw [entry_self bb hlenb _ (by omega) (by omega)]
                  show 0 ≤ to ∧ to < ITEMS
                  exact ⟨hto0, by omega⟩
                · have e : (bb.«set'of» (Gab'.set bb.«of» (dd + 1)
                      (bb.«of»[dd + 1]!.«set'path» to))).«of»[d]!.«path» =
                      bb.«of»[d]!.«path» :=
                    congrArg (fun e : OfT => e.«path»)
                      (entry_ne bb hlenb _ (by omega) (by omega) hd0 hdeq)
                  rw [e]
                  exact hpath d hd0 (by omega)
              · intro j hj0 hj1
                have e := upd_keep_lt (fun e : OfT => e.«waiting») bb hlenb
                    (bb.«of»[dd + 1]!.«set'path» to) rfl
                    (by omega) (by omega) j hj0 (by omega)
                rw [e]
                exact hW j hj0 hj1
          · simp only [Gab'.wp_go]
            exact ⟨hSafe, hpath, hW, hdd0, hdd1, hww0⟩
        · rintro ⟨dd', bb'⟩ ⟨hSafe', hpath', hW', hdd'0, hdd'1, hww'0⟩
          dsimp only
          simp only [Gab'.wp_again]
          let bb1 : BookT := bb'.«set'of» (Gab'.set bb'.«of» nn
            (bb'.«of»[nn]!.«set'next» (Gab'.wrap Gab'.u32 (bb'.«of»[nn]!.«next» + 1))))
          have hlenb' : bb'.«of».len = ITEMS := hSafe'.2.2.2.2.2.1
          have hlen1 : bb1.«of».len = ITEMS := (upd_len bb' _).trans hlenb'
          have hs1 : SafeFrom b0 bb1 := safe_upd hSafe' hlenb'
            (bb'.«of»[nn]!.«set'next» (Gab'.wrap Gab'.u32 (bb'.«of»[nn]!.«next» + 1)))
            rfl rfl rfl rfl hnn0 hnn1
          have hpath1 : PathOK bb1 dd' := fun d hd0 hd1 => by
            rw [show bb1 = bb'.«set'of» (Gab'.set bb'.«of» nn
                (bb'.«of»[nn]!.«set'next» (Gab'.wrap Gab'.u32 (bb'.«of»[nn]!.«next» + 1)))) from rfl]
            have e := upd_keep_lt (fun e : OfT => e.«path») bb' hlenb'
              (bb'.«of»[nn]!.«set'next» (Gab'.wrap Gab'.u32 (bb'.«of»[nn]!.«next» + 1)))
              rfl hnn0 hnn1 d hd0 (by omega)
            rw [e]
            exact hpath' d hd0 hd1
          have hW1 : WaitOK bb1 ww := fun j hj0 hj1 => by
            rw [show bb1 = bb'.«set'of» (Gab'.set bb'.«of» nn
                (bb'.«of»[nn]!.«set'next» (Gab'.wrap Gab'.u32 (bb'.«of»[nn]!.«next» + 1)))) from rfl]
            have e := upd_keep_lt (fun e : OfT => e.«waiting») bb' hlenb'
              (bb'.«of»[nn]!.«set'next» (Gab'.wrap Gab'.u32 (bb'.«of»[nn]!.«next» + 1)))
              rfl hnn0 hnn1 j hj0 (by omega)
            rw [e]
            exact hW' j hj0 hj1
          dsimp only [Inv4]
          split
          · refine ⟨?_, ?_, ?_, hdd'0, hww'0⟩
            · exact safe_upd hs1 hlen1
                (bb1.«of»[nn]!.«set'low» bb1.«of»[to]!.«low») rfl rfl rfl rfl hnn0 hnn1
            · intro d hd0 hd1
              show 0 ≤ (bb1.«set'of» (Gab'.set bb1.«of» nn
                  (bb1.«of»[nn]!.«set'low» bb1.«of»[to]!.«low»))).«of»[d]!.«path» ∧
                (bb1.«set'of» (Gab'.set bb1.«of» nn
                  (bb1.«of»[nn]!.«set'low» bb1.«of»[to]!.«low»))).«of»[d]!.«path» < ITEMS
              have e := upd_keep_lt (fun e : OfT => e.«path») bb1 hlen1
                (bb1.«of»[nn]!.«set'low» bb1.«of»[to]!.«low») rfl hnn0 hnn1
                d hd0 (by omega)
              rw [e]
              exact hpath1 d hd0 hd1
            · intro j hj0 hj1
              show 0 ≤ (bb1.«set'of» (Gab'.set bb1.«of» nn
                  (bb1.«of»[nn]!.«set'low» bb1.«of»[to]!.«low»))).«of»[j]!.«waiting» ∧
                (bb1.«set'of» (Gab'.set bb1.«of» nn
                  (bb1.«of»[nn]!.«set'low» bb1.«of»[to]!.«low»))).«of»[j]!.«waiting» < ITEMS
              have e := upd_keep_lt (fun e : OfT => e.«waiting») bb1 hlen1
                (bb1.«of»[nn]!.«set'low» bb1.«of»[to]!.«low») rfl hnn0 hnn1
                j hj0 (by omega)
              rw [e]
              exact hW1 j hj0 hj1
          · exact ⟨hs1, hpath1, hW1, hdd'0, hww'0⟩
      · intro s hs
        exact exhausted_wp hs.1.1 hs.1.2.1 hs.1.2.2.1 hs.1.2.2.2.1 hs.2 hs.1.2.2.2.2
          hww1 hnn0 hnn1
  · simp only [Gab'.wp_next_go]
    exact exhausted_wp hSafe hpath hW hdd0 hdd1 hww0 hww1 hnn0 hnn1

/-- `put` keeps the book safe: it only appends slots that name
declarations, earlier slots stand, and the links stand. -/
theorem put_safety (b0 : BookT) (clock first : Int)
    (hb : b0.«of».len = ITEMS) (hc0 : 0 ≤ b0.«count») (hc : b0.«count» ≤ ITEMS)
    (hf0 : 0 ≤ first) (hf1 : first < ITEMS)
    (hlinknn : LinkNN b0) :
    SafeFrom b0 (Prog.«.scratch-syntax/lean-export/crates/book.book».«put» b0 clock first).2.1 := by
  have hinit : SafeFrom b0 (b0.«set'of» (Gab'.set b0.«of» 0 (b0.«of»[0]!.«set'path» first))) := by
    refine ⟨hc0, Int.le_refl _, hc, ?_, ?_, ?_, rfl, ?_⟩
    · intro slot hs0 hs1
      exact ⟨upd_keep_lt (fun e : OfT => e.«order») b0 hb (b0.«of»[0]!.«set'path» first) rfl (Int.le_refl 0) items_pos slot hs0 (by omega),
        upd_keep_lt (fun e : OfT => e.«ends») b0 hb (b0.«of»[0]!.«set'path» first) rfl (Int.le_refl 0) items_pos slot hs0 (by omega)⟩
    · intro slot hs1 hs2
      change slot < b0.«count» at hs2
      omega
    · rw [upd_len]; exact hb
    · intro j hj0 hj1
      exact ⟨upd_keep_lt (fun e : OfT => e.«link_from») b0 hb (b0.«of»[0]!.«set'path» first) rfl (Int.le_refl 0) items_pos j hj0 hj1,
        upd_keep_lt (fun e : OfT => e.«link_to») b0 hb (b0.«of»[0]!.«set'path» first) rfl (Int.le_refl 0) items_pos j hj0 hj1⟩
  unfold Prog.«.scratch-syntax/lean-export/crates/book.book».«put»
  refine Gab'.body_of (Q := fun (r : Unit × BookT × Int) => SafeFrom b0 r.2.1) ?_
  rw [Gab'.wp_next_ite]
  refine ⟨fun _ => ?_, fun hfound0 => ?_⟩
  · simp only [Gab'.wp_next, Gab'.wp_ret]
    exact safe_refl b0 hb hc0 hc
  · simp only [Gab'.wp_next_go]
    refine Gab'.next_of (Inv4 b0) ?_ ?_
    · refine Gab'.eachFlow_wp (fun _t st => Inv4 b0 st) ?_ ?_ ?_
      · dsimp only [Inv4]
        refine ⟨hinit, ?_, ?_, Int.le_refl 0, Int.le_refl 0⟩
        · intro d hd0 hd1
          change d ≤ 0 at hd1
          have hd2 : d = 0 := by omega
          subst hd2
          rw [entry_self b0 hb _ (Int.le_refl 0) items_pos]
          exact ⟨hf0, hf1⟩
        · intro j hj0 hj1
          omega
      · intro t ⟨clock, b, waiting, depth⟩ ht1 ht2 hI
        have hsafe := hI.1
        have hpath := hI.2.1
        have hW := hI.2.2.1
        have hdepth0 := hI.2.2.2.1
        have hwait0 := hI.2.2.2.2
        dsimp only at hsafe hpath hW hdepth0 hwait0
        have hlenb : b.«of».len = ITEMS := hsafe.2.2.2.2.2.1
        have hnow : 0 ≤ b.«of»[depth]!.«path» ∧ b.«of»[depth]!.«path» < ITEMS :=
          hpath depth hdepth0 (Int.le_refl depth)
        have hnow0 : 0 ≤ b.«of»[depth]!.«path» := hnow.1
        have hnow1' : b.«of»[depth]!.«path» < ITEMS := hnow.2
        dsimp only
        rw [Gab'.wp_next_ite]
        refine ⟨fun _ => ?_, fun hg1 => ?_⟩
        · simp only [Gab'.wp_next, Gab'.wp_ret]
          exact hsafe
        · simp only [Gab'.wp_next_go]
          rw [Gab'.wp_next_ite]
          refine ⟨fun _ => ?_, fun _ => ?_⟩
          · simp only [Gab'.wp_next, Gab'.wp_ret]
            exact hsafe
          · simp only [Gab'.wp_next_go]
            have hdepth1 : depth < ITEMS := Int.lt_of_not_ge (fun h => hg1 (Or.inl h))
            have hwait1 : waiting < ITEMS := Int.lt_of_not_ge (fun h => hg1 (Or.inr h))
            by_cases hfound0 : b.«of»[b.«of»[depth]!.«path»]!.«found» = 0
            · have hs1 := safe_upd hsafe hlenb
                (b.«of»[b.«of»[depth]!.«path»]!.«set'found» (Gab'.wrap Gab'.u32 (clock + 1))) rfl rfl rfl rfl hnow0 hnow1'
              have hb1 : (b.«set'of» (Gab'.set b.«of» b.«of»[depth]!.«path»
                  (b.«of»[b.«of»[depth]!.«path»]!.«set'found» (Gab'.wrap Gab'.u32 (clock + 1))))).«of».len = ITEMS :=
                (upd_len b _).trans hlenb
              let b1t : BookT := b.«set'of» (Gab'.set b.«of» b.«of»[depth]!.«path»
                (b.«of»[b.«of»[depth]!.«path»]!.«set'found» (Gab'.wrap Gab'.u32 (clock + 1))))
              have hb1' : b1t.«of».len = ITEMS := hb1
              have hs2 := safe_upd hs1 hb1'
                (b1t.«of»[b.«of»[depth]!.«path»]!.«set'low» (Gab'.wrap Gab'.u32 (clock + 1))) rfl rfl rfl rfl hnow0 hnow1'
              let b2t : BookT := b1t.«set'of» (Gab'.set b1t.«of» b.«of»[depth]!.«path»
                (b1t.«of»[b.«of»[depth]!.«path»]!.«set'low» (Gab'.wrap Gab'.u32 (clock + 1))))
              have hb2 : b2t.«of».len = ITEMS := (upd_len b1t _).trans hb1'
              have hs3 := safe_upd hs2 hb2
                (b2t.«of»[b.«of»[depth]!.«path»]!.«set'waits» true) rfl rfl rfl rfl hnow0 hnow1'
              let b3t : BookT := b2t.«set'of» (Gab'.set b2t.«of» b.«of»[depth]!.«path»
                (b2t.«of»[b.«of»[depth]!.«path»]!.«set'waits» true))
              have hb3 : b3t.«of».len = ITEMS := (upd_len b2t _).trans hb2
              have hs4 := safe_upd hs3 hb3
                (b3t.«of»[waiting]!.«set'waiting» b.«of»[depth]!.«path») rfl rfl rfl rfl hwait0 hwait1
              let b4t : BookT := b3t.«set'of» (Gab'.set b3t.«of» waiting
                (b3t.«of»[waiting]!.«set'waiting» b.«of»[depth]!.«path»))
              have hb4 : b4t.«of».len = ITEMS := (upd_len b3t _).trans hb3
              have hs5 := safe_upd hs4 hb4
                (b4t.«of»[b.«of»[depth]!.«path»]!.«set'next» b4t.«of»[b.«of»[depth]!.«path»]!.«link_from») rfl rfl rfl rfl hnow0 hnow1'
              let b5t : BookT := b4t.«set'of» (Gab'.set b4t.«of» b.«of»[depth]!.«path»
                (b4t.«of»[b.«of»[depth]!.«path»]!.«set'next» b4t.«of»[b.«of»[depth]!.«path»]!.«link_from»))
              have hb5 : b5t.«of».len = ITEMS := (upd_len b4t _).trans hb4
              have hp5 : ∀ d, 0 ≤ d → d ≤ depth → b5t.«of»[d]!.«path» = b.«of»[d]!.«path» := by
                intro d hd0 hd1
                exact (upd_keep_lt (fun e : OfT => e.«path») b4t hb4
                  (b4t.«of»[b.«of»[depth]!.«path»]!.«set'next» b4t.«of»[b.«of»[depth]!.«path»]!.«link_from»)
                  rfl hnow0 hnow1' d hd0 (by omega)).trans
                  ((upd_keep_lt (fun e : OfT => e.«path») b3t hb3
                    (b3t.«of»[waiting]!.«set'waiting» b.«of»[depth]!.«path»)
                    rfl hwait0 hwait1 d hd0 (by omega)).trans
                  ((upd_keep_lt (fun e : OfT => e.«path») b2t hb2
                    (b2t.«of»[b.«of»[depth]!.«path»]!.«set'waits» true)
                    rfl hnow0 hnow1' d hd0 (by omega)).trans
                  ((upd_keep_lt (fun e : OfT => e.«path») b1t hb1'
                    (b1t.«of»[b.«of»[depth]!.«path»]!.«set'low» (Gab'.wrap Gab'.u32 (clock + 1)))
                    rfl hnow0 hnow1' d hd0 (by omega)).trans
                   (upd_keep_lt (fun e : OfT => e.«path») b hlenb
                    (b.«of»[b.«of»[depth]!.«path»]!.«set'found» (Gab'.wrap Gab'.u32 (clock + 1)))
                    rfl hnow0 hnow1' d hd0 (by omega)))))
              have hW5 : ∀ j, 0 ≤ j → j < waiting + 1 →
                  0 ≤ b5t.«of»[j]!.«waiting» ∧ b5t.«of»[j]!.«waiting» < ITEMS := by
                intro j hj0 hj1
                by_cases hjeq : j = waiting
                · rw [hjeq]
                  have e5 := upd_keep_lt (fun e : OfT => e.«waiting») b4t hb4
                    (b4t.«of»[b.«of»[depth]!.«path»]!.«set'next» b4t.«of»[b.«of»[depth]!.«path»]!.«link_from»)
                    rfl hnow0 hnow1' waiting hwait0 hwait1
                  have e4 : b4t.«of»[waiting]!.«waiting» = b.«of»[depth]!.«path» := by
                    rw [show b4t = b3t.«set'of» (Gab'.set b3t.«of» waiting
                      (b3t.«of»[waiting]!.«set'waiting» b.«of»[depth]!.«path»)) from rfl,
                      entry_self b3t hb3 _ hwait0 hwait1]
                  rw [e5, e4]
                  exact ⟨hnow0, hnow1'⟩
                · have hlt : j < waiting := by omega
                  have e : b5t.«of»[j]!.«waiting» = b.«of»[j]!.«waiting» :=
                    (upd_keep_lt (fun e : OfT => e.«waiting») b4t hb4
                      (b4t.«of»[b.«of»[depth]!.«path»]!.«set'next» b4t.«of»[b.«of»[depth]!.«path»]!.«link_from»)
                      rfl hnow0 hnow1' j hj0 (by omega)).trans
                    ((congrArg (fun e : OfT => e.«waiting»)
                      (entry_ne b3t hb3 _ hwait0 hwait1 hj0 (by omega))).trans
                    ((upd_keep_lt (fun e : OfT => e.«waiting») b2t hb2
                      (b2t.«of»[b.«of»[depth]!.«path»]!.«set'waits» true)
                      rfl hnow0 hnow1' j hj0 (by omega)).trans
                    ((upd_keep_lt (fun e : OfT => e.«waiting») b1t hb1'
                      (b1t.«of»[b.«of»[depth]!.«path»]!.«set'low» (Gab'.wrap Gab'.u32 (clock + 1)))
                      rfl hnow0 hnow1' j hj0 (by omega)).trans
                     (upd_keep_lt (fun e : OfT => e.«waiting») b hlenb
                      (b.«of»[b.«of»[depth]!.«path»]!.«set'found» (Gab'.wrap Gab'.u32 (clock + 1)))
                      rfl hnow0 hnow1' j hj0 (by omega)))))
                  rw [e]
                  exact hW j hj0 hlt
              have hp5' : PathOK b5t depth := fun d hd0 hd1 => by
                rw [hp5 d hd0 hd1]
                exact hpath d hd0 hd1
              have hW5' : WaitOK b5t (waiting + 1) := hW5
              rw [ite_eq_left hfound0]
              dsimp only
              rw [Gab'.wp_next_ite]
              refine ⟨fun hat => ?_, fun hat => ?_⟩
              · rw [next_assoc, Gab'.wp_next_ite]
                refine ⟨fun hto => ?_, fun hto => ?_⟩
                · simp only [Gab'.wp_next, Gab'.wp_again]
                  refine ⟨?_, ?_, ?_, hdepth0, by change (0 : Int) ≤ waiting + 1; omega⟩
                  · exact safe_upd hs5 hb5 _ rfl rfl rfl rfl hnow0 hnow1'
                  · intro d hd0 hd1
                    change d ≤ depth at hd1
                    have e := upd_keep_lt (fun e : OfT => e.«path») b5t hb5
                      (b5t.«of»[b.«of»[depth]!.«path»]!.«set'next»
                        (Gab'.wrap Gab'.u32 (b5t.«of»[b.«of»[depth]!.«path»]!.«next» + 1)))
                      rfl hnow0 hnow1' d hd0 (by omega)
                    rw [e, hp5 d hd0 hd1]
                    exact hpath d hd0 hd1
                  · intro j hj0 hj1
                    change j < waiting + 1 at hj1
                    have e := upd_keep_lt (fun e : OfT => e.«waiting») b5t hb5
                      (b5t.«of»[b.«of»[depth]!.«path»]!.«set'next»
                        (Gab'.wrap Gab'.u32 (b5t.«of»[b.«of»[depth]!.«path»]!.«next» + 1)))
                      rfl hnow0 hnow1' j hj0 (by omega)
                    rw [e]
                    exact hW5 j hj0 hj1
                · simp only [Gab'.wp_next_go]
                  rw [next_assoc, Gab'.wp_next_ite]
                  refine ⟨fun hfoundto => ?_, fun hfoundto => ?_⟩
                  · rw [next_assoc, Gab'.wp_next_ite]
                    refine ⟨fun _ => ?_, fun hdg => ?_⟩
                    · simp only [Gab'.wp_next, Gab'.wp_ret]
                      exact hs5
                    · simp only [Gab'.wp_next_go]
                      refine ⟨?_, ?_, ?_, by show (0 : Int) ≤ depth + 1; omega,
                        by show (0 : Int) ≤ waiting + 1; omega⟩
                      · exact safe_upd hs5 hb5 _ rfl rfl rfl rfl (by omega)
                          (Int.lt_of_not_ge hdg)
                      · intro d hd0 hd1
                        change d ≤ depth + 1 at hd1
                        have hto2 : b5t.«link»[b5t.«of»[b.«of»[depth]!.«path»]!.«next»]! < ITEMS :=
                          Int.lt_of_not_ge hto
                        have hto0 : 0 ≤ b5t.«link»[b5t.«of»[b.«of»[depth]!.«path»]!.«next»]! := by
                          by_cases hat0 : 0 ≤ b5t.«of»[b.«of»[depth]!.«path»]!.«next»
                          · exact safe_linkNN hs5 hlinknn _ hat0 hat.2
                          · have e0 : b5t.«link»[b5t.«of»[b.«of»[depth]!.«path»]!.«next»]! = 0 :=
                              getElem_neg _ _ (by omega)
                            omega
                        by_cases hdeq : d = depth + 1
                        · subst hdeq
                          have e : (b5t.«set'of» (Gab'.set b5t.«of» (depth + 1)
                              (b5t.«of»[depth + 1]!.«set'path»
                                b5t.«link»[b5t.«of»[b.«of»[depth]!.«path»]!.«next»]!))).«of»[depth + 1]!.«path» =
                              b5t.«link»[b5t.«of»[b.«of»[depth]!.«path»]!.«next»]! := by
                            rw [entry_self b5t hb5 _ (by omega) (Int.lt_of_not_ge hdg)]
                          erw [e]
                          exact ⟨hto0, hto2⟩
                        · have hdle : d ≤ depth := by omega
                          have e : (b5t.«set'of» (Gab'.set b5t.«of» (depth + 1)
                              (b5t.«of»[depth + 1]!.«set'path»
                                b5t.«link»[b5t.«of»[b.«of»[depth]!.«path»]!.«next»]!))).«of»[d]!.«path» =
                              b5t.«of»[d]!.«path» :=
                            congrArg (fun e : OfT => e.«path»)
                              (entry_ne b5t hb5 _ (by omega) (Int.lt_of_not_ge hdg) hd0 hdeq)
                          erw [e, hp5 d hd0 hdle]
                          exact hpath d hd0 hdle
                      · intro j hj0 hj1
                        change j < waiting + 1 at hj1
                        have e := upd_keep_lt (fun e : OfT => e.«waiting») b5t hb5
                          (b5t.«of»[depth + 1]!.«set'path»
                            b5t.«link»[b5t.«of»[b.«of»[depth]!.«path»]!.«next»]!) rfl
                          (by omega) (Int.lt_of_not_ge hdg) j hj0 (by omega)
                        erw [e]
                        exact hW5 j hj0 hj1
                  · simp only [Gab'.wp_next_go]
                    have hsNt := safe_upd hs5 hb5
                      (b5t.«of»[b.«of»[depth]!.«path»]!.«set'next»
                        (Gab'.wrap Gab'.u32 (b5t.«of»[b.«of»[depth]!.«path»]!.«next» + 1)))
                      rfl rfl rfl rfl hnow0 hnow1'
                    let bNt : BookT := b5t.«set'of» (Gab'.set b5t.«of» b.«of»[depth]!.«path»
                      (b5t.«of»[b.«of»[depth]!.«path»]!.«set'next»
                        (Gab'.wrap Gab'.u32 (b5t.«of»[b.«of»[depth]!.«path»]!.«next» + 1))))
                    have hbNt : bNt.«of».len = ITEMS := (upd_len b5t _).trans hb5
                    have hpNt : ∀ d, 0 ≤ d → d ≤ depth →
                        bNt.«of»[d]!.«path» = b.«of»[d]!.«path» := by
                      intro d hd0 hd1
                      exact (upd_keep_lt (fun e : OfT => e.«path») b5t hb5
                        (b5t.«of»[b.«of»[depth]!.«path»]!.«set'next»
                          (Gab'.wrap Gab'.u32 (b5t.«of»[b.«of»[depth]!.«path»]!.«next» + 1)))
                        rfl hnow0 hnow1' d hd0 (by omega)).trans
                        (hp5 d hd0 hd1)
                    have hWNt : ∀ j, 0 ≤ j → j < waiting + 1 →
                        0 ≤ bNt.«of»[j]!.«waiting» ∧ bNt.«of»[j]!.«waiting» < ITEMS := by
                      intro j hj0 hj1
                      have e := upd_keep_lt (fun e : OfT => e.«waiting») b5t hb5
                        (b5t.«of»[b.«of»[depth]!.«path»]!.«set'next»
                          (Gab'.wrap Gab'.u32 (b5t.«of»[b.«of»[depth]!.«path»]!.«next» + 1)))
                        rfl hnow0 hnow1' j hj0 (by omega)
                      rw [e]
                      exact hW5 j hj0 hj1
                    split
                    · refine ⟨?_, ?_, ?_, hdepth0, by show (0 : Int) ≤ waiting + 1; omega⟩
                      · exact safe_upd hsNt hbNt _ rfl rfl rfl rfl hnow0 hnow1'
                      · intro d hd0 hd1
                        change d ≤ depth at hd1
                        have e := upd_keep_lt (fun e : OfT => e.«path») bNt hbNt
                          (bNt.«of»[b.«of»[depth]!.«path»]!.«set'low»
                            bNt.«of»[b5t.«link»[b5t.«of»[b.«of»[depth]!.«path»]!.«next»]!]!.«low»)
                          rfl hnow0 hnow1' d hd0 (by omega)
                        erw [e]
                        have hb2 := hpNt d hd0 hd1
                        rw [hb2]
                        exact hpath d hd0 hd1
                      · intro j hj0 hj1
                        change j < waiting + 1 at hj1
                        have e := upd_keep_lt (fun e : OfT => e.«waiting») bNt hbNt
                          (bNt.«of»[b.«of»[depth]!.«path»]!.«set'low»
                            bNt.«of»[b5t.«link»[b5t.«of»[b.«of»[depth]!.«path»]!.«next»]!]!.«low»)
                          rfl hnow0 hnow1' j hj0 (by omega)
                        erw [e]
                        exact hWNt j hj0 hj1
                    · exact ⟨hsNt, fun d hd0 hd1 => by
                        change d ≤ depth at hd1
                        have hb2 := hpNt d hd0 hd1
                        rw [hb2]
                        exact hpath d hd0 hd1, hWNt, hdepth0,
                        by show (0 : Int) ≤ waiting + 1; omega⟩
              · simp only [Gab'.wp_next_go]
                refine Gab'.next_of (fun s : Int × BookT =>
                  SafeFrom b0 s.2 ∧ PathOK s.2 depth ∧ WaitOK s.2 s.1 ∧ 0 ≤ s.1) ?_ ?_
                · rw [Gab'.wp_ite]
                  refine ⟨fun _ => ?_, fun _ => ?_⟩
                  · refine Gab'.next_of (fun s : Int × BookT =>
                      SafeFrom b0 s.2 ∧ PathOK s.2 depth ∧ WaitOK s.2 s.1 ∧ 0 ≤ s.1) ?_ ?_
                    · exact pop_loop hs5 hp5' hW5' (by omega) (by omega) hdepth1 hnow0 hnow1'
                    · intro s hs
                      simp only [Gab'.wp_go]
                      exact hs
                  · simp only [Gab'.wp_go]
                    exact ⟨hs5, hp5', hW5', by omega⟩
                · rintro ⟨ww, bb⟩ ⟨hSafe, hpath, hW, hww0⟩
                  exact depth_tail hSafe hpath hW hww0 hdepth0
            · rw [ite_eq_right hfound0]
              dsimp only
              exact at_wp hsafe hpath hW hdepth0 hdepth1 hwait0 (Int.le_of_lt hwait1) hnow0 hnow1'
                (safe_linkNN hsafe hlinknn)
      · intro st hs
        exact hs
    · intro st hs
      simp only [Gab'.wp_ret]
      exact hs.1

/-- `order` keeps the book safe, and its types-first count is the
count of a book that stands between the start and the result. -/
theorem order_safety (b0 : BookT) (p : ProgT)
    (hb : b0.«of».len = ITEMS) (hc0 : 0 ≤ b0.«count») (hc : b0.«count» ≤ ITEMS)
    (hlinknn : LinkNN b0) :
    SafeFrom b0 (Prog.«.scratch-syntax/lean-export/crates/book.book».«order» b0 p).2 ∧
    ∃ bt, SafeFrom b0 bt ∧
      SafeFrom bt (Prog.«.scratch-syntax/lean-export/crates/book.book».«order» b0 p).2 ∧
      (Prog.«.scratch-syntax/lean-export/crates/book.book».«order» b0 p).1 = bt.«count» := by
  have h1 : SafeFrom b0 (Gab'.each 0 p.«items» (b0, 0)
        (fun i (b, clock) =>
          let (b, clock) := if i < ITEMS ∧
              Prog.«.scratch-syntax/lean-export/crates/book.book».«is_type» p i then
            let (t0', b, clock) := Prog.«.scratch-syntax/lean-export/crates/book.book».«put» b clock i
            (b, clock) else (b, clock)
          (b, clock))).1 ∧
      LinkNN (Gab'.each 0 p.«items» (b0, 0)
        (fun i (b, clock) =>
          let (b, clock) := if i < ITEMS ∧
              Prog.«.scratch-syntax/lean-export/crates/book.book».«is_type» p i then
            let (t0', b, clock) := Prog.«.scratch-syntax/lean-export/crates/book.book».«put» b clock i
            (b, clock) else (b, clock)
          (b, clock))).1 := by
    refine Gab'.each_wp (G := fun st : BookT × Int => SafeFrom b0 st.1 ∧ LinkNN st.1)
      (fun _ st => SafeFrom b0 st.1 ∧ LinkNN st.1)
      ⟨safe_refl b0 hb hc0 hc, hlinknn⟩ ?_ ?_
    · intro i ⟨b, clock⟩ hi0 hi1 ⟨hSafe, hlink⟩
      have hlenb : b.«of».len = ITEMS := hSafe.2.2.2.2.2.1
      have hc0b : 0 ≤ b.«count» := Int.le_trans hSafe.1 hSafe.2.1
      have hcb : b.«count» ≤ ITEMS := hSafe.2.2.1
      dsimp only
      by_cases hcond : i < ITEMS ∧ Prog.«.scratch-syntax/lean-export/crates/book.book».«is_type» p i
      · rw [ite_eq_left hcond]
        cases hput : Prog.«.scratch-syntax/lean-export/crates/book.book».«put» b clock i with
        | mk u bc =>
          cases bc with
          | mk b' clock' =>
            have hputS : SafeFrom b
                (Prog.«.scratch-syntax/lean-export/crates/book.book».«put» b clock i).2.1 :=
              put_safety b clock i hlenb hc0b hcb hi0 hcond.1 hlink
            rw [hput] at hputS
            dsimp only at hputS
            dsimp only
            exact ⟨safe_trans hSafe hputS, safe_linkNN hputS hlink⟩
      · rw [ite_eq_right hcond]
        exact ⟨hSafe, hlink⟩
    · intro st hst
      exact hst
  have h2 : SafeFrom (Gab'.each 0 p.«items» (b0, 0)
        (fun i (b, clock) =>
          let (b, clock) := if i < ITEMS ∧
              Prog.«.scratch-syntax/lean-export/crates/book.book».«is_type» p i then
            let (t0', b, clock) := Prog.«.scratch-syntax/lean-export/crates/book.book».«put» b clock i
            (b, clock) else (b, clock)
          (b, clock))).1
      (Gab'.each 0 p.«items» (Gab'.each 0 p.«items» (b0, 0)
        (fun i (b, clock) =>
          let (b, clock) := if i < ITEMS ∧
              Prog.«.scratch-syntax/lean-export/crates/book.book».«is_type» p i then
            let (t0', b, clock) := Prog.«.scratch-syntax/lean-export/crates/book.book».«put» b clock i
            (b, clock) else (b, clock)
          (b, clock)))
        (fun i (b, clock) =>
          let (b, clock) := if i < ITEMS then
            let (t1', b, clock) := Prog.«.scratch-syntax/lean-export/crates/book.book».«put» b clock i
            (b, clock) else (b, clock)
          (b, clock))).1 ∧
    SafeFrom b0 (Gab'.each 0 p.«items» (Gab'.each 0 p.«items» (b0, 0)
        (fun i (b, clock) =>
          let (b, clock) := if i < ITEMS ∧
              Prog.«.scratch-syntax/lean-export/crates/book.book».«is_type» p i then
            let (t0', b, clock) := Prog.«.scratch-syntax/lean-export/crates/book.book».«put» b clock i
            (b, clock) else (b, clock)
          (b, clock)))
        (fun i (b, clock) =>
          let (b, clock) := if i < ITEMS then
            let (t1', b, clock) := Prog.«.scratch-syntax/lean-export/crates/book.book».«put» b clock i
            (b, clock) else (b, clock)
          (b, clock))).1 ∧
    LinkNN (Gab'.each 0 p.«items» (Gab'.each 0 p.«items» (b0, 0)
        (fun i (b, clock) =>
          let (b, clock) := if i < ITEMS ∧
              Prog.«.scratch-syntax/lean-export/crates/book.book».«is_type» p i then
            let (t0', b, clock) := Prog.«.scratch-syntax/lean-export/crates/book.book».«put» b clock i
            (b, clock) else (b, clock)
          (b, clock)))
        (fun i (b, clock) =>
          let (b, clock) := if i < ITEMS then
            let (t1', b, clock) := Prog.«.scratch-syntax/lean-export/crates/book.book».«put» b clock i
            (b, clock) else (b, clock)
          (b, clock))).1 := by
    refine Gab'.each_wp (G := fun st : BookT × Int =>
        SafeFrom (Gab'.each 0 p.«items» (b0, 0)
          (fun i (b, clock) =>
            let (b, clock) := if i < ITEMS ∧
                Prog.«.scratch-syntax/lean-export/crates/book.book».«is_type» p i then
              let (t0', b, clock) := Prog.«.scratch-syntax/lean-export/crates/book.book».«put» b clock i
              (b, clock) else (b, clock)
            (b, clock))).1 st.1 ∧
        SafeFrom b0 st.1 ∧ LinkNN st.1)
      (fun _ st => SafeFrom (Gab'.each 0 p.«items» (b0, 0)
          (fun i (b, clock) =>
            let (b, clock) := if i < ITEMS ∧
                Prog.«.scratch-syntax/lean-export/crates/book.book».«is_type» p i then
              let (t0', b, clock) := Prog.«.scratch-syntax/lean-export/crates/book.book».«put» b clock i
              (b, clock) else (b, clock)
            (b, clock))).1 st.1 ∧
        SafeFrom b0 st.1 ∧ LinkNN st.1)
      ⟨safe_refl _ h1.1.2.2.2.2.2.1 (Int.le_trans hc0 h1.1.2.1) h1.1.2.2.1, h1.1, h1.2⟩ ?_ ?_
    · intro i ⟨b, clock⟩ hi0 hi1 ⟨hSafe1, hSafe, hlink⟩
      have hlenb : b.«of».len = ITEMS := hSafe.2.2.2.2.2.1
      have hc0b : 0 ≤ b.«count» := Int.le_trans hSafe.1 hSafe.2.1
      have hcb : b.«count» ≤ ITEMS := hSafe.2.2.1
      dsimp only
      by_cases hcond : i < ITEMS
      · rw [ite_eq_left hcond]
        cases hput : Prog.«.scratch-syntax/lean-export/crates/book.book».«put» b clock i with
        | mk u bc =>
          cases bc with
          | mk b' clock' =>
            have hputS : SafeFrom b
                (Prog.«.scratch-syntax/lean-export/crates/book.book».«put» b clock i).2.1 :=
              put_safety b clock i hlenb hc0b hcb hi0 hcond hlink
            rw [hput] at hputS
            dsimp only at hputS
            dsimp only
            exact ⟨safe_trans hSafe1 hputS, safe_trans hSafe hputS, safe_linkNN hputS hlink⟩
      · rw [ite_eq_right hcond]
        exact ⟨hSafe1, hSafe, hlink⟩
    · intro st hst
      exact hst
  exact ⟨h2.2.1, _, h1.1, h2.1, rfl⟩

#print axioms put_safety
#print axioms order_safety
