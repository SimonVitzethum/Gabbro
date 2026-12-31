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

open Gab' Spec

abbrev OfT := Prog.«.scratch-syntax/lean-export/crates/book.book».«Of»
abbrev ProgT := Prog.«.scratch-syntax/lean-export/crates/program.tables».«Program»
abbrev WordsT := Prog.«.scratch-syntax/lean-export/crates/tree.tree».«Words»
abbrev ITEMS := Prog.«.scratch-syntax/lean-export/crates/book.book».«ITEMS»

theorem set_get_self {α : Type} [Inhabited α] (xs : List α) {i : Int} (v : α)
    (h0 : 0 ≤ i) (h1 : i < xs.len) : (Gab'.set xs i v)[i]! = v := by
  have hi : i.toNat < xs.length := by simp only [List.len] at h1 ⊢; omega
  rw [get_eq _ h0, List.getD_eq_getElem?_getD]
  unfold Gab'.set
  rw [List.getElem?_set_self hi]
  rfl

theorem set_get_ne {α : Type} [Inhabited α] (xs : List α) {i j : Int} (v : α)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (h : j ≠ i) : (Gab'.set xs i v)[j]! = xs[j]! := by
  have hne : j.toNat ≠ i.toNat := by
    intro hh; apply h; omega
  rw [get_eq _ hj, get_eq _ hj, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  unfold Gab'.set
  rw [List.getElem?_set_ne (Ne.symm hne)]

/-- Replacing entry `i` of the book: at `i` the new entry, elsewhere the old. -/
theorem upd_of (b : BookT) {i : Int} (v : OfT) (hi : 0 ≤ i) (hilen : i < b.«of».len)
    (j : Int) (hj : 0 ≤ j) :
    (b.«set'of» (Gab'.set b.«of» i v)).«of»[j]! = if j = i then v else b.«of»[j]! := by
  by_cases hji : j = i
  · subst hji
    simp only [ite_true]
    show (Gab'.set b.«of» j v)[j]! = v
    exact set_get_self _ _ hj (by simp only [List.len] at hilen ⊢; exact hilen)
  · simp only [hji, ite_false]
    show (Gab'.set b.«of» i v)[j]! = b.«of»[j]!
    exact set_get_ne _ _ hi hj hji

theorem next_wp_iff {α β σ ρ : Type} {x : Gab'.Flow α σ ρ} {f : α → Gab'.Flow β σ ρ}
    {G : β → Prop} {S A : σ → Prop} {R : ρ → Prop} :
    (Gab'.next x f).wp G S A R ↔ x.wp (fun a => (f a).wp G S A R) S A R := by
  cases x <;> exact Iff.rfl

theorem blocked_ne : Prog.«.scratch-syntax/lean-export/crates/book.book».«BLOCKED» ≠ 0 := by
  unfold Prog.«.scratch-syntax/lean-export/crates/book.book».«BLOCKED»; omega

theorem trees_ne : Prog.«.scratch-syntax/lean-export/crates/book.book».«TREES» ≠ 0 := by
  unfold Prog.«.scratch-syntax/lean-export/crates/book.book».«TREES»; omega

theorem recursive_ne : Prog.«.scratch-syntax/lean-export/crates/book.book».«RECURSIVE» ≠ 0 := by
  unfold Prog.«.scratch-syntax/lean-export/crates/book.book».«RECURSIVE»; omega

/-- The fields the scan and the marking read, the same in two books. -/
def Fields (x y : BookT) : Prop :=
  ∀ j, 0 ≤ j → j < ITEMS →
    x.«of»[j]!.«from» = y.«of»[j]!.«from» ∧ x.«of»[j]!.«to» = y.«of»[j]!.«to» ∧
    x.«of»[j]!.«done» = y.«of»[j]!.«done» ∧ x.«of»[j]!.«why» = y.«of»[j]!.«why» ∧
    x.«of»[j]!.«order» = y.«of»[j]!.«order» ∧
    x.«of»[j]!.«link_from» = y.«of»[j]!.«link_from» ∧ x.«of»[j]!.«link_to» = y.«of»[j]!.«link_to» ∧
    x.«of»[j]!.«ends» = y.«of»[j]!.«ends»

theorem fields_refl (b : BookT) : Fields b b := fun _j _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- After `write`: every declaration of the group that has a tree is done or has a reason. -/
def Msg (b0 b1 : BookT) (lo stop : Int) : Prop :=
  ∀ n, lo ≤ n → n < stop → ∀ i, b0.«of»[n]!.«order» = i →
    b1.«of»[i]!.«from» ≠ b1.«of»[i]!.«to» →
    b1.«of»[i]!.«done» = true ∨ b1.«of»[i]!.«why» ≠ 0

/-- After `write`: declarations outside the group are untouched in what the driver counts. -/
def Pres (b0 b1 : BookT) (lo stop : Int) : Prop :=
  ∀ j, 0 ≤ j → j < ITEMS → (∀ n, lo ≤ n → n < stop → b0.«of»[n]!.«order» ≠ j) →
    b1.«of»[j]!.«done» = b0.«of»[j]!.«done» ∧ b1.«of»[j]!.«why» = b0.«of»[j]!.«why» ∧
    b1.«of»[j]!.«from» = b0.«of»[j]!.«from» ∧ b1.«of»[j]!.«to» = b0.«of»[j]!.«to»

/-- What `write` keeps of every entry. -/
def Kept (b0 b1 : BookT) : Prop :=
  ∀ j, 0 ≤ j → j < ITEMS →
    b1.«of»[j]!.«from» = b0.«of»[j]!.«from» ∧ b1.«of»[j]!.«to» = b0.«of»[j]!.«to» ∧
    b1.«of»[j]!.«order» = b0.«of»[j]!.«order» ∧ b1.«of»[j]!.«ends» = b0.«of»[j]!.«ends»

#print axioms upd_of

theorem fields_trans {x y z : BookT} (h1 : Fields x y) (h2 : Fields y z) : Fields x z :=
  fun j hj0 hj1 => by
    obtain ⟨a1, b1, c1, d1, e1, f1, g1, h1'⟩ := h1 j hj0 hj1
    obtain ⟨a2, b2, c2, d2, e2, f2, g2, h2'⟩ := h2 j hj0 hj1
    exact ⟨a1.trans a2, b1.trans b2, c1.trans c2, d1.trans d2, e1.trans e2, f1.trans f2, g1.trans g2, h1'.trans h2'⟩

theorem fields_missing (b : BookT) (hb : b.«of».len = ITEMS) {i : Int} (to : Int)
    (hi0 : 0 ≤ i) (hi1 : i < ITEMS) :
    Fields (b.«set'of» (Gab'.set b.«of» i (b.«of»[i]!.«set'missing» to))) b := by
  intro j hj0 hj1
  rw [upd_of b _ hi0 (by omega) j hj0]
  by_cases hji : j = i
  · subst hji; simp only [ite_true]; exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  · simp only [hji, ite_false]; exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem entry_ne (b : BookT) (hb : b.«of».len = ITEMS) {i : Int} (v : OfT)
    (hi0 : 0 ≤ i) (hi1 : i < ITEMS) {j : Int} (hj0 : 0 ≤ j) (hji : j ≠ i) :
    (b.«set'of» (Gab'.set b.«of» i v)).«of»[j]! = b.«of»[j]! := by
  rw [upd_of b v hi0 (by omega) j hj0]; simp only [hji, ite_false]

theorem entry_self (b : BookT) (hb : b.«of».len = ITEMS) {i : Int} (v : OfT)
    (hi0 : 0 ≤ i) (hi1 : i < ITEMS) :
    (b.«set'of» (Gab'.set b.«of» i v)).«of»[i]! = v := by
  rw [upd_of b v hi0 (by omega) i hi0]; simp only [ite_true]

theorem upd_len (b : BookT) {i : Int} (v : OfT) :
    (b.«set'of» (Gab'.set b.«of» i v)).«of».len = b.«of».len := by
  show (Gab'.set b.«of» i v).len = b.«of».len
  unfold Gab'.set
  simp only [List.len, List.length_set]

theorem write_msg (b : BookT) (p : ProgT) (o : WordsT) (lo stop : Int) (sheet : List Int) (used : Int)
    (hb : b.«of».len = ITEMS) (hlo : 0 ≤ lo) (hat : lo < stop) (hstop : stop ≤ ITEMS)
    (hord : ∀ n, lo ≤ n → n < stop → 0 ≤ b.«of»[n]!.«order» ∧ b.«of»[n]!.«order» < ITEMS)
    (hnd : ∀ n, lo ≤ n → n < stop → b.«of»[b.«of»[n]!.«order»]!.«done» = false) :
    Msg b (Prog.«.scratch-syntax/lean-export/crates/book.book».«write» b p o lo stop sheet used).2.1 lo stop ∧
    Pres b (Prog.«.scratch-syntax/lean-export/crates/book.book».«write» b p o lo stop sheet used).2.1 lo stop ∧
    Kept b (Prog.«.scratch-syntax/lean-export/crates/book.book».«write» b p o lo stop sheet used).2.1 ∧
    (Prog.«.scratch-syntax/lean-export/crates/book.book».«write» b p o lo stop sheet used).2.1.«of».len = ITEMS ∧
    ((∀ n, lo ≤ n → n < stop → (Prog.«.scratch-syntax/lean-export/crates/book.book».«write» b p o lo stop sheet used).2.1.«of»[b.«of»[n]!.«order»]!.«done» = true) ∨
      (Prog.«.scratch-syntax/lean-export/crates/book.book».«write» b p o lo stop sheet used).1 = used) := by
  unfold Prog.«.scratch-syntax/lean-export/crates/book.book».«write»
  refine Gab'.body_of (Q := fun (r : Int × BookT × WordsT × List Int) => Msg b r.2.1 lo stop ∧ Pres b r.2.1 lo stop ∧ Kept b r.2.1 ∧
    r.2.1.«of».len = ITEMS ∧ ((∀ n, lo ≤ n → n < stop → r.2.1.«of»[b.«of»[n]!.«order»]!.«done» = true) ∨ r.1 = used)) ?_
  have hmark : ∀ (wn : Int) (ba : BookT) (ea : Int) (sa : List Int) (oa : WordsT)
      {G S A : Empty → Prop},
      Fields ba b → ba.«of».len = ITEMS → (wn ≠ 0 → ea = used) →
      (Gab'.next (Gab'.eachFlow (τ := Empty) lo stop ba (fun n bb =>
        let i1 := bb.«of»[n]!.«order»
        Gab'.next (if i1 ≥ ITEMS then Gab'.Flow.stop bb else Gab'.Flow.go ()) (fun () =>
        let bb2 := if wn = 0 then bb.«set'of» (Gab'.set bb.«of» i1 (bb.«of»[i1]!.«set'done» true))
          else if (bb.«of»[i1]!.«why» = 0 ∧ bb.«of»[i1]!.«from» ≠ bb.«of»[i1]!.«to») then
            bb.«set'of» (Gab'.set bb.«of» i1 (bb.«of»[i1]!.«set'why» wn)) else bb
        Gab'.Flow.go bb2))) (fun bb => @Gab'.Flow.ret Empty Empty _ (ea, bb, oa, sa))).wp G S A
        (fun r => Msg b r.2.1 lo stop ∧ Pres b r.2.1 lo stop ∧ Kept b r.2.1 ∧
          r.2.1.«of».len = ITEMS ∧ ((∀ n, lo ≤ n → n < stop → r.2.1.«of»[b.«of»[n]!.«order»]!.«done» = true) ∨ r.1 = used)) := by
    intro wn ba ea sa oa G S A hFba hlenba hea
    have hD0 : ∀ j, 0 ≤ j → j < ITEMS →
        ba.«of»[j]!.«order» = ba.«of»[j]!.«order» ∧ ba.«of»[j]!.«from» = ba.«of»[j]!.«from» ∧
        ba.«of»[j]!.«to» = ba.«of»[j]!.«to» ∧ ba.«of»[j]!.«ends» = ba.«of»[j]!.«ends» :=
      fun j _ _ => ⟨rfl, rfl, rfl, rfl⟩
    refine Gab'.next_of (fun bb =>
      (∀ k, lo ≤ k → k < stop → ∀ i, b.«of»[k]!.«order» = i →
        bb.«of»[i]!.«from» ≠ bb.«of»[i]!.«to» →
        bb.«of»[i]!.«done» = true ∨ bb.«of»[i]!.«why» ≠ 0) ∧
      (wn = 0 → ∀ k, lo ≤ k → k < stop → ∀ i, b.«of»[k]!.«order» = i →
        bb.«of»[i]!.«done» = true) ∧
      (∀ j, 0 ≤ j → j < ITEMS → (∀ k, lo ≤ k → k < stop → b.«of»[k]!.«order» ≠ j) →
        bb.«of»[j]!.«done» = ba.«of»[j]!.«done» ∧ bb.«of»[j]!.«why» = ba.«of»[j]!.«why» ∧
        bb.«of»[j]!.«from» = ba.«of»[j]!.«from» ∧ bb.«of»[j]!.«to» = ba.«of»[j]!.«to») ∧
      (∀ j, 0 ≤ j → j < ITEMS →
        bb.«of»[j]!.«order» = ba.«of»[j]!.«order» ∧ bb.«of»[j]!.«from» = ba.«of»[j]!.«from» ∧
        bb.«of»[j]!.«to» = ba.«of»[j]!.«to» ∧ bb.«of»[j]!.«ends» = ba.«of»[j]!.«ends») ∧
      bb.«of».len = ITEMS) ?_ ?_
    · refine Gab'.eachFlow_wp (fun (n : Int) (bb : BookT) =>
        (∀ k, lo ≤ k → k < n → ∀ i, b.«of»[k]!.«order» = i →
          bb.«of»[i]!.«from» ≠ bb.«of»[i]!.«to» →
          bb.«of»[i]!.«done» = true ∨ bb.«of»[i]!.«why» ≠ 0) ∧
        (wn = 0 → ∀ k, lo ≤ k → k < n → ∀ i, b.«of»[k]!.«order» = i →
          bb.«of»[i]!.«done» = true) ∧
        (∀ j, 0 ≤ j → j < ITEMS → (∀ k, lo ≤ k → k < n → b.«of»[k]!.«order» ≠ j) →
          bb.«of»[j]!.«done» = ba.«of»[j]!.«done» ∧ bb.«of»[j]!.«why» = ba.«of»[j]!.«why» ∧
          bb.«of»[j]!.«from» = ba.«of»[j]!.«from» ∧ bb.«of»[j]!.«to» = ba.«of»[j]!.«to») ∧
        (∀ j, 0 ≤ j → j < ITEMS →
          bb.«of»[j]!.«order» = ba.«of»[j]!.«order» ∧ bb.«of»[j]!.«from» = ba.«of»[j]!.«from» ∧
          bb.«of»[j]!.«to» = ba.«of»[j]!.«to» ∧ bb.«of»[j]!.«ends» = ba.«of»[j]!.«ends») ∧
        bb.«of».len = ITEMS) ?_ ?_ ?_
      · exact ⟨fun k hk1 hk2 => by omega, fun _ k hk1 hk2 => by omega,
          fun j _ _ _ => ⟨rfl, rfl, rfl, rfl⟩, hD0, hlenba⟩
      · intro n bb hnlo hnhi hI
        obtain ⟨hA, hB, hC, hD, hlenbb⟩ := hI
        have hnITEMS : n < ITEMS := by omega
        have hn0 : 0 ≤ n := by omega
        have hi1eq : bb.«of»[n]!.«order» = b.«of»[n]!.«order» :=
          (hD n hn0 hnITEMS).1.trans (hFba n hn0 hnITEMS).2.2.2.2.1
        obtain ⟨hi0, hi1⟩ := hord n hnlo hnhi
        have hi1_0 : 0 ≤ bb.«of»[n]!.«order» := by rw [hi1eq]; exact hi0
        have hi1_1 : bb.«of»[n]!.«order» < ITEMS := by rw [hi1eq]; exact hi1
        dsimp only
        rw [Gab'.wp_next_ite]
        refine ⟨fun hge => ?_, fun _ => ?_⟩
        · exfalso; exact (Int.not_le_of_gt hi1_1) hge
        · simp only [Gab'.wp_next_go]
          by_cases hwn0 : wn = 0
          · rw [ite_eq_left hwn0]
            simp only [Gab'.wp_go]
            have hself : (bb.«set'of» (Gab'.set bb.«of» bb.«of»[n]!.«order»
                (bb.«of»[bb.«of»[n]!.«order»]!.«set'done» true))).«of»[bb.«of»[n]!.«order»]! =
                bb.«of»[bb.«of»[n]!.«order»]!.«set'done» true :=
              entry_self bb hlenbb _ hi1_0 hi1_1
            have hne : ∀ j, 0 ≤ j → j ≠ bb.«of»[n]!.«order» →
                (bb.«set'of» (Gab'.set bb.«of» bb.«of»[n]!.«order»
                  (bb.«of»[bb.«of»[n]!.«order»]!.«set'done» true))).«of»[j]! = bb.«of»[j]! :=
              fun j hj0 hji => entry_ne bb hlenbb _ hi1_0 hi1_1 hj0 hji
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · intro k hklo hkn i hik hft
              by_cases hii : i = bb.«of»[n]!.«order»
              · subst hii
                refine Or.inl ?_
                rw [hself]
              · have hi0k : 0 ≤ i := hik.symm ▸ (hord k hklo (by omega)).1
                have h1 : (bb.«set'of» (Gab'.set bb.«of» bb.«of»[n]!.«order»
                    (bb.«of»[bb.«of»[n]!.«order»]!.«set'done» true))).«of»[i]! = bb.«of»[i]! :=
                  hne i hi0k hii
                by_cases hkn' : k < n
                · rw [h1] at hft ⊢
                  exact hA k hklo hkn' i hik hft
                · have hkn2 : k = n := by omega
                  rw [hkn2] at hik
                  exfalso
                  exact hii (hik.symm.trans hi1eq.symm)
            · intro _ k hklo hkn i hik
              by_cases hii : i = bb.«of»[n]!.«order»
              · subst hii
                rw [hself]
              · have hi0k : 0 ≤ i := hik.symm ▸ (hord k hklo (by omega)).1
                by_cases hkn' : k < n
                · rw [hne i hi0k hii]
                  exact hB hwn0 k hklo hkn' i hik
                · have hkn2 : k = n := by omega
                  rw [hkn2] at hik
                  exfalso
                  exact hii (hik.symm.trans hi1eq.symm)
            · intro j hj0 hj1 hjne
              have hji : j ≠ bb.«of»[n]!.«order» := by
                have h2 := hjne n hnlo (by omega)
                exact fun h => h2 (hi1eq.symm.trans h.symm)
              rw [hne j hj0 hji]
              exact hC j hj0 hj1 (fun k hk1 hk2 => hjne k hk1 (by omega))
            · intro j hj0 hj1
              by_cases hji : j = bb.«of»[n]!.«order»
              · subst hji
                rw [hself]
                exact hD _ hj0 hj1
              · rw [hne j hj0 hji]
                exact hD j hj0 hj1
            · rw [upd_len]; exact hlenbb
          · rw [ite_eq_right hwn0]
            by_cases hcond : (bb.«of»[bb.«of»[n]!.«order»]!.«why» = 0 ∧
                bb.«of»[bb.«of»[n]!.«order»]!.«from» ≠ bb.«of»[bb.«of»[n]!.«order»]!.«to»)
            · rw [ite_eq_left hcond]
              simp only [Gab'.wp_go]
              have hself : (bb.«set'of» (Gab'.set bb.«of» bb.«of»[n]!.«order»
                  (bb.«of»[bb.«of»[n]!.«order»]!.«set'why» wn))).«of»[bb.«of»[n]!.«order»]! =
                  bb.«of»[bb.«of»[n]!.«order»]!.«set'why» wn :=
                entry_self bb hlenbb _ hi1_0 hi1_1
              have hne : ∀ j, 0 ≤ j → j ≠ bb.«of»[n]!.«order» →
                  (bb.«set'of» (Gab'.set bb.«of» bb.«of»[n]!.«order»
                    (bb.«of»[bb.«of»[n]!.«order»]!.«set'why» wn))).«of»[j]! = bb.«of»[j]! :=
                fun j hj0 hji => entry_ne bb hlenbb _ hi1_0 hi1_1 hj0 hji
              refine ⟨?_, ?_, ?_, ?_, ?_⟩
              · intro k hklo hkn i hik hft
                by_cases hii : i = bb.«of»[n]!.«order»
                · subst hii
                  refine Or.inr ?_
                  rw [hself]
                  exact hwn0
                · have hi0k : 0 ≤ i := hik.symm ▸ (hord k hklo (by omega)).1
                  have h1 : (bb.«set'of» (Gab'.set bb.«of» bb.«of»[n]!.«order»
                      (bb.«of»[bb.«of»[n]!.«order»]!.«set'why» wn))).«of»[i]! = bb.«of»[i]! :=
                    hne i hi0k hii
                  by_cases hkn' : k < n
                  · rw [h1] at hft ⊢
                    exact hA k hklo hkn' i hik hft
                  · have hkn2 : k = n := by omega
                    rw [hkn2] at hik
                    exfalso
                    exact hii (hik.symm.trans hi1eq.symm)
              · intro hw0
                exact absurd hw0 hwn0
              · intro j hj0 hj1 hjne
                have hji : j ≠ bb.«of»[n]!.«order» := by
                  have h2 := hjne n hnlo (by omega)
                  exact fun h => h2 (hi1eq.symm.trans h.symm)
                rw [hne j hj0 hji]
                exact hC j hj0 hj1 (fun k hk1 hk2 => hjne k hk1 (by omega))
              · intro j hj0 hj1
                by_cases hji : j = bb.«of»[n]!.«order»
                · subst hji
                  rw [hself]
                  exact hD _ hj0 hj1
                · rw [hne j hj0 hji]
                  exact hD j hj0 hj1
              · rw [upd_len]; exact hlenbb
            · rw [ite_eq_right hcond]
              simp only [Gab'.wp_go]
              refine ⟨?_, ?_, ?_, ?_, hlenbb⟩
              · intro k hklo hkn i hik hft
                by_cases hkn' : k < n
                · exact hA k hklo hkn' i hik hft
                · have hkn2 : k = n := by omega
                  rw [hkn2] at hik
                  have hii : i = bb.«of»[n]!.«order» := hik.symm.trans hi1eq.symm
                  subst hii
                  refine Or.inr ?_
                  by_cases hw0 : bb.«of»[bb.«of»[n]!.«order»]!.«why» = 0
                  · exact absurd ⟨hw0, hft⟩ hcond
                  · exact hw0
              · intro hw0
                exact absurd hw0 hwn0
              · intro j hj0 hj1 hjne
                exact hC j hj0 hj1 (fun k hk1 hk2 => hjne k hk1 (by omega))
              · exact hD
      · intro bb hbb
        rw [show max lo stop = stop by omega] at hbb
        exact hbb
    · intro bb hbb
      obtain ⟨hA, hB, hC, hD, hlenbb⟩ := hbb
      simp only [Gab'.wp_ret]
      refine ⟨?_, ?_, ?_, hlenbb, ?_⟩
      · intro n hnlo hnst i hik hft
        exact hA n hnlo hnst i hik hft
      · intro j hj0 hj1 hjne
        obtain ⟨c1, c2, c3, c4⟩ := hC j hj0 hj1 hjne
        obtain ⟨f1, f2, f3, f4, -, -, -, -⟩ := hFba j hj0 hj1
        exact ⟨c1.trans f3, c2.trans f4, c3.trans f1, c4.trans f2⟩
      · intro j hj0 hj1
        obtain ⟨d1, d2, d3, d4⟩ := hD j hj0 hj1
        obtain ⟨f1, f2, -, -, f5, -, -, f8⟩ := hFba j hj0 hj1
        exact ⟨d2.trans f1, d3.trans f2, d1.trans f5, d4.trans f8⟩
      · by_cases hwn0 : wn = 0
        · refine Or.inl ?_
          intro n hnlo hnst
          exact hB hwn0 n hnlo hnst _ rfl
        · exact Or.inr (hea hwn0)
  refine Gab'.next_of (fun st : Int × BookT =>
    (st.1 = 0 ∨ st.1 = Prog.«.scratch-syntax/lean-export/crates/book.book».«BLOCKED») ∧
    Fields st.2 b ∧ st.2.«of».len = ITEMS ∧ st.2.«word» = b.«word» ∧ st.2.«link» = b.«link») ?_ ?_
  · refine Gab'.eachFlow_wp (fun (n : Int) (st : Int × BookT) =>
      (st.1 = 0 ∨ st.1 = Prog.«.scratch-syntax/lean-export/crates/book.book».«BLOCKED») ∧
      Fields st.2 b ∧ st.2.«of».len = ITEMS ∧ st.2.«word» = b.«word» ∧ st.2.«link» = b.«link») ?_ ?_ ?_
    · exact ⟨Or.inl rfl, fields_refl b, hb, rfl, rfl⟩
    · intro n ⟨wn, bn⟩ hnlo hnhi hI
      obtain ⟨hwn, hF, hlen, hword, hlink⟩ := hI
      have hnITEMS : n < ITEMS := by omega
      have hn0 : 0 ≤ n := by omega
      have hi_eq : bn.«of»[n]!.«order» = b.«of»[n]!.«order» := (hF n hn0 hnITEMS).2.2.2.2.1
      obtain ⟨hi0, hi1⟩ := hord n hnlo hnhi
      have hi_bn : bn.«of»[n]!.«order» < ITEMS := by rw [hi_eq]; exact hi1
      have hi_bn0 : 0 ≤ bn.«of»[n]!.«order» := by rw [hi_eq]; exact hi0
      dsimp only
      rw [Gab'.wp_next_ite]
      refine ⟨fun hge => ?_, fun _ => ?_⟩
      · exfalso; exact (Int.not_le_of_gt hi_bn) hge
      · simp only [Gab'.wp_next_go]
        rw [Gab'.wp_next_ite]
        refine ⟨fun _ => ?_, fun _ => ?_⟩
        · simp only [Gab'.wp_next, Gab'.wp_again]
          exact ⟨Or.inr trivial, hF, hlen, hword, hlink⟩
        · simp only [Gab'.wp_next_go]
          rw [Gab'.wp_next_ite]
          refine ⟨fun _ => ?_, fun _ => ?_⟩
          · simp only [Gab'.wp_next, Gab'.wp_again]
            exact ⟨Or.inr trivial, hF, hlen, hword, hlink⟩
          · simp only [Gab'.wp_next_go]
            refine Gab'.next_of (fun (st : Int × BookT) => (st.1 = 0 ∨ st.1 = Prog.«.scratch-syntax/lean-export/crates/book.book».«BLOCKED») ∧ Fields st.2 b ∧ st.2.«of».len = ITEMS ∧ st.2.«word» = b.«word» ∧ st.2.«link» = b.«link») ?_ ?_
            · refine Gab'.eachFlow_wp (fun (m : Int) (st : Int × BookT) =>
                (st.1 = 0 ∨ st.1 = Prog.«.scratch-syntax/lean-export/crates/book.book».«BLOCKED») ∧
                Fields st.2 b ∧ st.2.«of».len = ITEMS ∧ st.2.«word» = b.«word» ∧ st.2.«link» = b.«link») ?_ ?_ ?_
              · exact ⟨hwn, hF, hlen, hword, hlink⟩
              · intro m ⟨wm, bm⟩ hm1 hm2 hI2
                obtain ⟨hwm, hFm, hlenm, hwordm, hlinkm⟩ := hI2
                have hm_eq : bm.«of»[n]!.«order» = bn.«of»[n]!.«order» := by
                  rw [(hFm n hn0 hnITEMS).2.2.2.2.1, hi_eq]
                dsimp only
                rw [Gab'.wp_next_ite]
                refine ⟨fun _ => ?_, fun _ => ?_⟩
                · simp only [Gab'.wp_next, Gab'.wp_stop]
                  exact ⟨hwm, hFm, hlenm, hwordm, hlinkm⟩
                · simp only [Gab'.wp_next_go]
                  rw [Gab'.wp_next_ite]
                  refine ⟨fun _ => ?_, fun _ => ?_⟩
                  · simp only [Gab'.wp_next, Gab'.wp_again]
                    exact ⟨hwm, hFm, hlenm, hwordm, hlinkm⟩
                  · simp only [Gab'.wp_next_go]
                    by_cases hins : (!Gab'.each lo stop false fun l inside =>
                        if bm.«of»[l]!.«order» = bm.«link»[m]! then true else inside) = true
                    · rw [ite_eq_left hins, ← hm_eq]
                      simp only [Gab'.wp_go]
                      have hi_bm0 : 0 ≤ bm.«of»[n]!.«order» := by rw [hm_eq]; exact hi_bn0
                      have hi_bm1 : bm.«of»[n]!.«order» < ITEMS := by rw [hm_eq]; exact hi_bn
                      refine ⟨Or.inr trivial, ?_, ?_, hwordm, hlinkm⟩
                      · exact fields_trans (fields_missing bm hlenm _ hi_bm0 hi_bm1) hFm
                      · rw [upd_len]; exact hlenm
                    · rw [ite_eq_right hins]
                      simp only [Gab'.wp_go]
                      exact ⟨hwm, hFm, hlenm, hwordm, hlinkm⟩
              · intro st hs; exact hs
            · intro st hs
              simp only [Gab'.wp_go]
              exact hs
    · intro st hs; exact hs
  · intro ⟨wn, b1⟩ hscan
    obtain ⟨hwnc, hF1, hlen1, hword1, hlink1⟩ := hscan
    have hfirst_eq : b1.«of»[lo]!.«order» = b.«of»[lo]!.«order» :=
      (hF1 lo hlo (by omega)).2.2.2.2.1
    obtain ⟨hf0b, hf1b⟩ := hord lo (Int.le_refl lo) hat
    have hf0 : 0 ≤ b1.«of»[lo]!.«order» := by rw [hfirst_eq]; exact hf0b
    have hf1 : b1.«of»[lo]!.«order» < ITEMS := by rw [hfirst_eq]; exact hf1b
    dsimp only
    rw [Gab'.wp_next_ite]
    refine ⟨fun hcond => ?_, fun _ => ?_⟩
    · exfalso
      rcases hcond with hge | hdone
      · exact (Int.not_le_of_gt hf1) hge
      · have hd1 : b1.«of»[b1.«of»[lo]!.«order»]!.«done» = b.«of»[b1.«of»[lo]!.«order»]!.«done» :=
          (hF1 _ hf0 hf1).2.2.1
        rw [hfirst_eq] at hd1 hdone
        rw [hd1] at hdone
        have hd0 := hnd lo (Int.le_refl lo) hat
        rw [hd0] at hdone
        cases hdone
    · simp only [Gab'.wp_next_go]
      rw [Gab'.wp_next_ite]
      refine ⟨fun hwn0 => ?_, fun hwn0ne => ?_⟩
      · simp only [Gab'.wp_next, Gab'.wp_ite]
        refine ⟨fun hcond1 => ?_, fun hcond1 => ?_⟩
        · obtain ⟨hsize, -⟩ := hcond1
          cases halone : Prog.«.scratch-syntax/lean-export/crates/book.book».«alone» b1 p b1.«of»[lo]!.«order» sheet used with
          | mk r q =>
            cases r with
            | error e =>
              simp only [Gab'.wp_ret]
              refine ⟨?_, ?_, ?_, ?_, Or.inr trivial⟩
              · intro n hnlo hnst i hik hft
                have hn_eq : n = lo := by omega
                rw [hn_eq] at hik
                have hfi : i = b1.«of»[lo]!.«order» := hik.symm.trans hfirst_eq.symm
                subst hfi
                refine Or.inr ?_
                rw [entry_self b1 hlen1 _ hf0 hf1]
                exact trees_ne
              · intro j hj0 hj1 hjne
                have hji : j ≠ b1.«of»[lo]!.«order» :=
                  fun h => hjne lo (Int.le_refl lo) (by omega) (hfirst_eq.symm.trans h.symm)
                rw [entry_ne b1 hlen1 _ hf0 hf1 hj0 hji]
                obtain ⟨f1, f2, f3, f4, -, -, -, -⟩ := hF1 j hj0 hj1
                exact ⟨f3, f4, f1, f2⟩
              · intro j hj0 hj1
                by_cases hji : j = b1.«of»[lo]!.«order»
                · subst hji
                  rw [entry_self b1 hlen1 _ hf0 hf1]
                  obtain ⟨f1, f2, -, -, f5, -, -, f8⟩ := hF1 _ hf0 hf1
                  exact ⟨f1, f2, f5, f8⟩
                · rw [entry_ne b1 hlen1 _ hf0 hf1 hj0 hji]
                  obtain ⟨f1, f2, -, -, f5, -, -, f8⟩ := hF1 j hj0 hj1
                  exact ⟨f1, f2, f5, f8⟩
              · rw [upd_len]; exact hlen1
            | ok v =>
              simp only [Gab'.wp_go]
              refine next_wp_iff.mp ?_
              exact hmark wn b1 v q o hF1 hlen1 (fun hne => absurd hwn0 hne)
        · cases hgroup : Prog.«.scratch-syntax/lean-export/crates/book.book».«group» b1 p o lo stop sheet used with
          | mk r y =>
            cases y with
            | mk o2 s2 =>
              cases r with
              | error e =>
                have heach : Msg b (Gab'.each lo stop b1 fun n'1 bb =>
                    if bb.«of»[n'1]!.«order» < ITEMS then
                      bb.«set'of» (Gab'.set bb.«of» bb.«of»[n'1]!.«order»
                        (bb.«of»[bb.«of»[n'1]!.«order»]!.«set'why»
                          Prog.«.scratch-syntax/lean-export/crates/book.book».«RECURSIVE»)) else bb) lo stop ∧
                  Pres b (Gab'.each lo stop b1 fun n'1 bb =>
                    if bb.«of»[n'1]!.«order» < ITEMS then
                      bb.«set'of» (Gab'.set bb.«of» bb.«of»[n'1]!.«order»
                        (bb.«of»[bb.«of»[n'1]!.«order»]!.«set'why»
                          Prog.«.scratch-syntax/lean-export/crates/book.book».«RECURSIVE»)) else bb) lo stop ∧
                  Kept b (Gab'.each lo stop b1 fun n'1 bb =>
                    if bb.«of»[n'1]!.«order» < ITEMS then
                      bb.«set'of» (Gab'.set bb.«of» bb.«of»[n'1]!.«order»
                        (bb.«of»[bb.«of»[n'1]!.«order»]!.«set'why»
                          Prog.«.scratch-syntax/lean-export/crates/book.book».«RECURSIVE»)) else bb) ∧
                  (Gab'.each lo stop b1 fun n'1 bb =>
                    if bb.«of»[n'1]!.«order» < ITEMS then
                      bb.«set'of» (Gab'.set bb.«of» bb.«of»[n'1]!.«order»
                        (bb.«of»[bb.«of»[n'1]!.«order»]!.«set'why»
                          Prog.«.scratch-syntax/lean-export/crates/book.book».«RECURSIVE»)) else bb).«of».len = ITEMS := by
                  refine Gab'.each_wp (G := fun bb : BookT => Msg b bb lo stop ∧ Pres b bb lo stop ∧ Kept b bb ∧ bb.«of».len = ITEMS) (fun (l : Int) (bb : BookT) =>
                    (∀ k, lo ≤ k → k < l → ∀ i, b.«of»[k]!.«order» = i →
                      bb.«of»[i]!.«why» = Prog.«.scratch-syntax/lean-export/crates/book.book».«RECURSIVE») ∧
                    (∀ j, 0 ≤ j → j < ITEMS → (∀ k, lo ≤ k → k < l → b.«of»[k]!.«order» ≠ j) →
                      bb.«of»[j]!.«done» = b1.«of»[j]!.«done» ∧ bb.«of»[j]!.«why» = b1.«of»[j]!.«why» ∧
                      bb.«of»[j]!.«from» = b1.«of»[j]!.«from» ∧ bb.«of»[j]!.«to» = b1.«of»[j]!.«to») ∧
                    (∀ j, 0 ≤ j → j < ITEMS →
                      bb.«of»[j]!.«order» = b1.«of»[j]!.«order» ∧ bb.«of»[j]!.«from» = b1.«of»[j]!.«from» ∧
                      bb.«of»[j]!.«to» = b1.«of»[j]!.«to» ∧ bb.«of»[j]!.«ends» = b1.«of»[j]!.«ends») ∧
                    bb.«of».len = ITEMS) ?_ ?_ ?_
                  · exact ⟨fun k hk1 hk2 => by omega, fun j _ _ _ => ⟨rfl, rfl, rfl, rfl⟩,
                      fun j _ _ => ⟨rfl, rfl, rfl, rfl⟩, hlen1⟩
                  · intro n bb hnlo hnhi hI
                    obtain ⟨hA, hC, hD, hlenbb⟩ := hI
                    have hnITEMS : n < ITEMS := by omega
                    have hn0 : 0 ≤ n := by omega
                    have hi_eq : bb.«of»[n]!.«order» = b.«of»[n]!.«order» :=
                      (hD n hn0 hnITEMS).1.trans (hF1 n hn0 hnITEMS).2.2.2.2.1
                    obtain ⟨hi0, hi1⟩ := hord n hnlo hnhi
                    have hi0' : 0 ≤ bb.«of»[n]!.«order» := by rw [hi_eq]; exact hi0
                    have hi1' : bb.«of»[n]!.«order» < ITEMS := by rw [hi_eq]; exact hi1
                    rw [ite_eq_left hi1']
                    have hself : (bb.«set'of» (Gab'.set bb.«of» bb.«of»[n]!.«order»
                        (bb.«of»[bb.«of»[n]!.«order»]!.«set'why»
                          Prog.«.scratch-syntax/lean-export/crates/book.book».«RECURSIVE»))).«of»[bb.«of»[n]!.«order»]! =
                        bb.«of»[bb.«of»[n]!.«order»]!.«set'why»
                          Prog.«.scratch-syntax/lean-export/crates/book.book».«RECURSIVE» :=
                      entry_self bb hlenbb _ hi0' hi1'
                    have hne : ∀ j, 0 ≤ j → j ≠ bb.«of»[n]!.«order» →
                        (bb.«set'of» (Gab'.set bb.«of» bb.«of»[n]!.«order»
                          (bb.«of»[bb.«of»[n]!.«order»]!.«set'why»
                            Prog.«.scratch-syntax/lean-export/crates/book.book».«RECURSIVE»))).«of»[j]! = bb.«of»[j]! :=
                      fun j hj0 hji => entry_ne bb hlenbb _ hi0' hi1' hj0 hji
                    refine ⟨?_, ?_, ?_, ?_⟩
                    · intro k hklo hkn i hik
                      by_cases hii : i = bb.«of»[n]!.«order»
                      · subst hii
                        rw [hself]
                      · have hi0k : 0 ≤ i := hik.symm ▸ (hord k hklo (by omega)).1
                        by_cases hkn' : k < n
                        · rw [hne i hi0k hii]
                          exact hA k hklo hkn' i hik
                        · have hkn2 : k = n := by omega
                          rw [hkn2] at hik
                          exfalso
                          exact hii (hik.symm.trans hi_eq.symm)
                    · intro j hj0 hj1 hjne
                      have hji : j ≠ bb.«of»[n]!.«order» :=
                        fun h => hjne n hnlo (by omega) (hi_eq.symm.trans h.symm)
                      rw [hne j hj0 hji]
                      exact hC j hj0 hj1 (fun k hk1 hk2 => hjne k hk1 (by omega))
                    · intro j hj0 hj1
                      by_cases hji : j = bb.«of»[n]!.«order»
                      · subst hji
                        rw [hself]
                        exact hD _ hj0 hj1
                      · rw [hne j hj0 hji]
                        exact hD j hj0 hj1
                    · rw [upd_len]; exact hlenbb
                  · intro bb hI
                    rw [show max lo stop = stop by omega] at hI
                    obtain ⟨hA, hC, hD, hlenbb⟩ := hI
                    refine ⟨?_, ?_, ?_, hlenbb⟩
                    · intro n hnlo hnst i hik hft
                      refine Or.inr ?_
                      rw [hA n hnlo hnst i hik]
                      exact recursive_ne
                    · intro j hj0 hj1 hjne
                      obtain ⟨c1, c2, c3, c4⟩ := hC j hj0 hj1 hjne
                      obtain ⟨f1, f2, f3, f4, -, -, -, -⟩ := hF1 j hj0 hj1
                      exact ⟨c1.trans f3, c2.trans f4, c3.trans f1, c4.trans f2⟩
                    · intro j hj0 hj1
                      obtain ⟨d1, d2, d3, d4⟩ := hD j hj0 hj1
                      obtain ⟨f1, f2, -, -, f5, -, -, f8⟩ := hF1 j hj0 hj1
                      exact ⟨d2.trans f1, d3.trans f2, d1.trans f5, d4.trans f8⟩
                simp only [Gab'.wp_ret]
                exact ⟨heach.1, heach.2.1, heach.2.2.1, heach.2.2.2, Or.inr trivial⟩
              | ok v =>
                simp only [Gab'.wp_go]
                refine next_wp_iff.mp ?_
                exact hmark wn b1 v s2 o2 hF1 hlen1 (fun hne => absurd hwn0 hne)
      · simp only [Gab'.wp_next_go]
        exact hmark wn b1 used sheet o hF1 hlen1 (fun _ => rfl)

theorem every_msg (b : BookT) (p : ProgT) (o : WordsT) (lo stop : Int) (sheet : List Int) (used : Int)
    (hb : b.«of».len = ITEMS) (hlo : 0 ≤ lo) (hle : lo ≤ stop) (hstop : stop ≤ ITEMS)
    (hord : ∀ n, lo ≤ n → n < stop → 0 ≤ b.«of»[n]!.«order» ∧ b.«of»[n]!.«order» < ITEMS)
    (hinj : ∀ n1 n2, lo ≤ n1 → n1 < stop → lo ≤ n2 → n2 < stop →
      b.«of»[n1]!.«order» = b.«of»[n2]!.«order» → n1 = n2)
    (hnd0 : ∀ n, lo ≤ n → n < stop → b.«of»[b.«of»[n]!.«order»]!.«done» = false)
    (hendslast : stop = lo ∨ b.«of»[stop - 1]!.«ends» = true) :
    Msg b (Prog.«.scratch-syntax/lean-export/crates/book.book».«every» b p o lo stop sheet used).2.1 lo stop ∧
    Pres b (Prog.«.scratch-syntax/lean-export/crates/book.book».«every» b p o lo stop sheet used).2.1 lo stop ∧
    Kept b (Prog.«.scratch-syntax/lean-export/crates/book.book».«every» b p o lo stop sheet used).2.1 ∧
    (Prog.«.scratch-syntax/lean-export/crates/book.book».«every» b p o lo stop sheet used).2.1.«of».len = ITEMS := by
  unfold Prog.«.scratch-syntax/lean-export/crates/book.book».«every»
  refine Gab'.body_of (Q := fun (r : Int × BookT × WordsT × List Int) => Msg b r.2.1 lo stop ∧
    Pres b r.2.1 lo stop ∧ Kept b r.2.1 ∧ r.2.1.«of».len = ITEMS) ?_
  refine Gab'.next_of (fun (st : BookT × WordsT × List Int × Int × Int) =>
    (∀ k, lo ≤ k → k < st.2.2.2.2 → ∀ i, b.«of»[k]!.«order» = i →
      st.1.«of»[i]!.«from» ≠ st.1.«of»[i]!.«to» →
      st.1.«of»[i]!.«done» = true ∨ st.1.«of»[i]!.«why» ≠ 0) ∧
    (∀ k, st.2.2.2.2 ≤ k → k < stop → st.1.«of»[b.«of»[k]!.«order»]!.«done» = false) ∧
    (∀ j, 0 ≤ j → j < ITEMS →
      st.1.«of»[j]!.«order» = b.«of»[j]!.«order» ∧ st.1.«of»[j]!.«ends» = b.«of»[j]!.«ends» ∧
      st.1.«of»[j]!.«from» = b.«of»[j]!.«from» ∧ st.1.«of»[j]!.«to» = b.«of»[j]!.«to») ∧
    (∀ j, 0 ≤ j → j < ITEMS → (∀ k, lo ≤ k → k < st.2.2.2.2 → b.«of»[k]!.«order» ≠ j) →
      st.1.«of»[j]!.«done» = b.«of»[j]!.«done» ∧ st.1.«of»[j]!.«why» = b.«of»[j]!.«why») ∧
    (∀ k, lo ≤ k → k < stop → b.«of»[k]!.«ends» = true → k < st.2.2.2.2) ∧
    st.1.«of».len = ITEMS ∧ lo ≤ st.2.2.2.2 ∧ st.2.2.2.2 ≤ stop) ?_ ?_
  · refine Gab'.eachFlow_wp (fun (n : Int) (st : BookT × WordsT × List Int × Int × Int) =>
      (∀ k, lo ≤ k → k < st.2.2.2.2 → ∀ i, b.«of»[k]!.«order» = i →
        st.1.«of»[i]!.«from» ≠ st.1.«of»[i]!.«to» →
        st.1.«of»[i]!.«done» = true ∨ st.1.«of»[i]!.«why» ≠ 0) ∧
      (∀ k, st.2.2.2.2 ≤ k → k < stop → st.1.«of»[b.«of»[k]!.«order»]!.«done» = false) ∧
      (∀ j, 0 ≤ j → j < ITEMS →
        st.1.«of»[j]!.«order» = b.«of»[j]!.«order» ∧ st.1.«of»[j]!.«ends» = b.«of»[j]!.«ends» ∧
        st.1.«of»[j]!.«from» = b.«of»[j]!.«from» ∧ st.1.«of»[j]!.«to» = b.«of»[j]!.«to») ∧
      (∀ j, 0 ≤ j → j < ITEMS → (∀ k, lo ≤ k → k < st.2.2.2.2 → b.«of»[k]!.«order» ≠ j) →
        st.1.«of»[j]!.«done» = b.«of»[j]!.«done» ∧ st.1.«of»[j]!.«why» = b.«of»[j]!.«why») ∧
      (∀ k, lo ≤ k → k < n → b.«of»[k]!.«ends» = true → k < st.2.2.2.2) ∧
      st.1.«of».len = ITEMS ∧ lo ≤ st.2.2.2.2 ∧ st.2.2.2.2 ≤ n) ?_ ?_ ?_
    · refine ⟨?_, ?_, fun j _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun j _ _ _ => ⟨rfl, rfl⟩,
        ?_, hb, Int.le_refl lo, Int.le_refl lo⟩
      · intro k hk1 hk2
        dsimp only at hk2
        omega
      · intro k hk1 hk2
        exact hnd0 k hk1 hk2
      · intro k hk1 hk2 h3
        show k < lo
        omega
    · intro n ⟨bc, oc, sc, uc, atp⟩ hnlo hnhi hI
      obtain ⟨hA, hB, hC, hH, hE, hlenbc, hlo_at, hatn⟩ := hI
      dsimp only at hA hB hC hH hE hlo_at hatn
      have hnITEMS : n < ITEMS := by omega
      have hn0 : 0 ≤ n := by omega
      dsimp only
      rw [Gab'.wp_next_ite]
      refine ⟨fun hnotends => ?_, fun hends0 => ?_⟩
      · simp only [Gab'.wp_next, Gab'.wp_again]
        refine ⟨?_, hB, hC, hH, ?_, hlenbc, hlo_at, by omega⟩
        · intro k hklo hkat i hik hft
          exact hA k hklo (by omega) i hik hft
        · intro k hklo hkn hend
          by_cases hkn' : k < n
          · have h1 := hE k hklo hkn' hend
            omega
          · have hkn2 : k = n := by omega
            subst hkn2
            exfalso
            have h1 : bc.«of»[k]!.«ends» = true := by
              rw [(hC k (by omega) (by omega)).2.1]
              exact hend
            have h2 : (!bc.«of»[k]!.«ends») = false := congrArg Bool.not h1
            rw [h2] at hnotends
            cases hnotends
      · have hends : bc.«of»[n]!.«ends» = true := by
          cases h1 : bc.«of»[n]!.«ends» with
          | true => rfl
          | false => exact absurd ((congrArg Bool.not h1).trans rfl) hends0
        simp only [Gab'.wp_next_go]
        have hw := write_msg bc p oc atp (n + 1) sc uc hlenbc (by omega) (by omega) (by omega)
          (fun m hm1 hm2 => by
            have h1 := hC m (by omega) (by omega)
            rw [h1.1]
            exact hord m (by omega) (by omega))
          (fun m hm1 hm2 => by
            have h1 := hC m (by omega) (by omega)
            rw [h1.1]
            exact hB m hm1 (by omega))
        obtain ⟨hwmsg, hwpres, hwkept, hwlen, -⟩ := hw
        simp only [Gab'.wp_go]
        refine ⟨?_, ?_, ?_, ?_, ?_, hwlen, by omega, Int.le_refl _⟩
        · intro k hklo hknlt i hik hft
          by_cases hkat : k < atp
          · have hkstop : k < stop := by omega
            obtain ⟨hi0, hi1⟩ := hord k hklo hkstop
            have hi0i : 0 ≤ i := by rw [← hik]; exact hi0
            have hi1i : i < ITEMS := by rw [← hik]; exact hi1
            have hpres := hwpres i hi0i hi1i (fun m hm1 hm2 heq => by
              have hm_eq : b.«of»[m]!.«order» = b.«of»[k]!.«order» := by
                rw [← (hC m (by omega) (by omega)).1, heq, hik]
              have hmk := hinj m k (by omega) (by omega) hklo hkstop hm_eq
              omega)
            obtain ⟨pd, pw, pf, pt⟩ := hpres
            rw [pf, pt] at hft
            rw [pd, pw]
            exact hA k hklo hkat i hik hft
          · have hkat2 : atp ≤ k := by omega
            have heq : bc.«of»[k]!.«order» = i := by
              rw [(hC k (by omega) (by omega)).1]
              exact hik
            exact hwmsg k hkat2 hknlt i heq hft
        · intro k hk1 hk2
          obtain ⟨hi0, hi1⟩ := hord k (by omega) hk2
          have hpres := hwpres _ hi0 hi1 (fun m hm1 hm2 heq => by
            have hm_eq : b.«of»[m]!.«order» = b.«of»[k]!.«order» := by
              rw [← (hC m (by omega) (by omega)).1, heq]
            have hmk := hinj m k (by omega) (by omega) (by omega) hk2 hm_eq
            omega)
          rw [hpres.1]
          exact hB k (by omega) hk2
        · intro j hj0 hj1
          obtain ⟨kf1, kf2, kf3, kf4⟩ := hwkept j hj0 hj1
          obtain ⟨c1, c2, c3, c4⟩ := hC j hj0 hj1
          exact ⟨kf3.trans c1, kf4.trans c2, kf1.trans c3, kf2.trans c4⟩
        · intro j hj0 hj1 hjne
          have hpres := hwpres j hj0 hj1 (fun m hm1 hm2 => by
            have h1 := (hC m (by omega) (by omega)).1
            rw [h1]
            exact hjne m (by omega) hm2)
          obtain ⟨hh1, hh2⟩ := hH j hj0 hj1 (fun k hk1 hk2 => hjne k hk1 (by omega))
          exact ⟨hpres.1.trans hh1, hpres.2.1.trans hh2⟩
        · intro k hklo hknlt hend
          exact hknlt
    · intro st hI
      obtain ⟨hA, hB, hC, hH, hE, hlenbc, hlo_at, hatn⟩ := hI
      rw [show max lo stop = stop by omega] at hE hatn
      have hatstop : st.2.2.2.2 = stop := by
        rcases hendslast with h | h
        · omega
        · by_cases hstop1 : stop = lo
          · omega
          · have h1 := hE (stop - 1) (by omega) (by omega) h
            omega
      refine ⟨?_, ?_, hC, ?_, ?_, hlenbc, hlo_at, hatn⟩
      · intro k hklo hkat i hik hft
        exact hA k hklo (by omega) i hik hft
      · intro k hk1 hk2
        exact hB k hk1 hk2
      · intro j hj0 hj1 hjne
        obtain ⟨hh1, hh2⟩ := hH j hj0 hj1 (fun k hk1 hk2 => hjne k hk1 (by omega))
        exact ⟨hh1, hh2⟩
      · intro k hk1 hk2 hend
        exact hE k hk1 hk2 hend
  · intro st hI
    obtain ⟨hA, hB, hC, hH, hE, hlenbc, hlo_at, hatle⟩ := hI
    have hatstop : st.2.2.2.2 = stop := by
      rcases hendslast with h | h
      · omega
      · by_cases hstop1 : stop = lo
        · omega
        · have h1 := hE (stop - 1) (by omega) (by omega) h
          omega
    simp only [Gab'.wp_ret]
    refine ⟨?_, ?_, ?_, hlenbc⟩
    · intro k hklo hnst i hik hft
      exact hA k hklo (by omega) i hik hft
    · intro j hj0 hj1 hjne
      obtain ⟨hh1, hh2⟩ := hH j hj0 hj1 (fun k hk1 hk2 => hjne k hk1 (by omega))
      obtain ⟨c1, c2, c3, c4⟩ := hC j hj0 hj1
      exact ⟨hh1, hh2, c3, c4⟩
    · intro j hj0 hj1
      obtain ⟨c1, c2, c3, c4⟩ := hC j hj0 hj1
      exact ⟨c3, c4, c1, c2⟩

#print axioms write_msg
#print axioms every_msg
