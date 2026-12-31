import Meaning
/-!
# What the pages of a program say

Every page that any worker writes is made of pieces, and each declaration of its file is in one of them. A piece is
either comments about declarations that are left out, or the definitions of a group; and these compute what the program computes.
-/
open Gab' Spec Prog Source Grammar

namespace Same

inductive Piece
  /-- Declarations that are left out, for what stands in this line. -/
  | out (text : List Int) (line : Int) (items : List Int)
  /-- Definitions, and whether they call each other. -/
  | group (text : List Int) (d : desk.Desk) (circle : Bool) (ds : List Decl)

def Piece.text : Piece → List Int
  | .out t _ _ => t
  | .group t _ _ _ => t

/-- Declaration `i` is in this piece. -/
def Piece.has : Piece → Int → Prop
  | .out _ _ xs, i => i ∈ xs
  | .group _ d _ ds, i => ∃ x ∈ ds, DeclAt d d.t.begins[i]! i x

/-- **A piece is right.** Its text is that of the Lean trees; and under every reading of the signs that Lean and the program
share, if its definitions hold then its functions compute what those of the program compute. -/
def Piece.Right (D : desk.Desk) : Piece → Prop
  | .out t line xs => textOf D (xs.map (leftOut D line)) = some t
  | .group t d c ds => OnlyReady D d ∧ textOf d (leanOf d c ds) = some t ∧
      ∀ (V : Type) (I : Means.Sem (List Int) V), Checked I d c ds → Holds I d c ds → Computes I d ds

def textsOfPieces (ps : List Piece) : List Int := (ps.map Piece.text).flatten

theorem body_means {D : desk.Desk} {file first last : Int} (hs : Spelt D.t) (ho : Ordered D first last) (he : InFile D file first last) {k : Int}
    {b : List Int} (h : Body D last k b) : first ≤ k → Cut D first last k →
    ∃ ps : List Piece, b = textsOfPieces ps ∧ (∀ p ∈ ps, p.Right D) ∧ ∀ q, k ≤ q → q < last → ∃ p ∈ ps, p.has D.order[q]! := by
  induction h with
  | done h => exact fun _ _ => ⟨[], rfl, (fun _ h => nomatch h), fun q _ _ => by omega⟩
  | @group k m d c ds t ts h1 h2 h3 h4 h5 h6 h7 h8 h9 ih =>
    intro h0 hc
    have hcut := Cut.next ho h0 (by omega) (h3 ▸ h1)
    rw [← h3] at hcut
    obtain ⟨ps, p1, p2, p3⟩ := ih (by omega) hcut
    refine ⟨.group t d c ds :: ps, by rw [p1]; rfl, fun p hp => ?_, fun q q0 q1 => ?_⟩
    · cases hp with
      | head =>
        refine ⟨h5, h8, fun V I hw h => ?_⟩
        obtain ⟨v, h5⟩ := h5
        subst h5
        exact written_same (D := D.set'ready v) (file := file) hs ⟨⟨ho.inside, ho.once, ho.all⟩, ho.rising, ho.few⟩ ⟨he.bound, he.begins, he.stops, he.of⟩ h0 h1 h2 h3 hc h4 h7 h6 hw h
      | tail _ hp => exact p2 p hp
    · by_cases hq : q < m
      · refine ⟨_, List.mem_cons_self, ?_⟩
        have h10 : (q - k).toNat < ds.length := by omega
        have h11 := h7 _ _ (List.getElem?_eq_getElem h10)
        rw [show k + ((q - k).toNat : Int) = q by omega] at h11
        obtain ⟨v, h5⟩ := h5
        subst h5
        exact ⟨_, List.getElem_mem h10, h11⟩
      · obtain ⟨p, a, b⟩ := p3 q (by omega) q1
        exact ⟨p, List.mem_cons_of_mem _ a, b⟩
  | @out k m line t ts h1 h2 h3 h4 h5 ih =>
    intro h0 hc
    have hcut := Cut.next ho h0 (by omega) (h3 ▸ h1)
    rw [← h3] at hcut
    obtain ⟨ps, p1, p2, p3⟩ := ih (by omega) hcut
    refine ⟨.out t line ((List.range (m - k).toNat).map fun n : Nat => D.order[k + (n : Int)]!) :: ps, by rw [p1]; rfl, fun p hp => ?_, fun q q0 q1 => ?_⟩
    · cases hp with
      | head => show textOf D _ = some t; rw [List.map_map]; exact h4
      | tail _ hp => exact p2 p hp
    · by_cases hq : q < m
      · refine ⟨_, List.mem_cons_self, List.mem_map.mpr ⟨(q - k).toNat, List.mem_range.mpr (by omega), ?_⟩⟩
        rw [show k + ((q - k).toNat : Int) = q by omega]
      · obtain ⟨p, a, b⟩ := p3 q (by omega) q1
        exact ⟨p, List.mem_cons_of_mem _ a, b⟩

/-- **A page.** Behind its first lines it is pieces, each right, and each declaration of the file is in one. -/
theorem page_means {T : desk.Tables} {missing : List Bool} {file : Int} {page : List Int} (h : PageOf T missing file page) (hs : Spelt T)
    (hf : file < desk.FILES) (hd : DeclaredAt T file) :
    ∃ D a ps, D.t = T ∧ textOf D [headOf D file] = some a ∧ page = a ++ textsOfPieces ps ∧ (∀ p ∈ ps, p.Right D) ∧
      ∀ i, T.first[file]! ≤ i → i < lastOf T file → ∃ p ∈ ps, p.has i := by
  obtain ⟨D, a, b, -, h1, -, h2, h3, h4, h5⟩ := h
  subst h1
  obtain ⟨ds, j, -, -, h6, h7⟩ := hd.read
  have he : InFile D file D.t.first[file]! (lastOf D.t file) := ⟨hf, rfl, rfl, fun i i0 i1 => by
    have h8 : (i - D.t.first[file]!).toNat < ds.length := by omega
    have := (h7 _ _ (List.getElem?_eq_getElem h8)).file
    rwa [show D.t.first[file]! + ((i - D.t.first[file]!).toNat : Int) = i by omega] at this⟩
  obtain ⟨ps, p1, p2, p3⟩ := body_means hs h2 he h4 (Int.le_refl _) fun p q _ _ _ _ => by omega
  refine ⟨D, a, ps, rfl, h3, by rw [h5, p1], p2, fun i i0 i1 => ?_⟩
  obtain ⟨n, g⟩ := List.mem_iff_getElem?.mp (h2.all i i0 i1)
  have g1 := (List.getElem?_eq_some_iff.mp g).1
  have g2 : n < (lastOf D.t file - D.t.first[file]!).toNat := by unfold _root_.part at g1; rwa [List.length_map, List.length_range] at g1
  have g3 := part_at D.order (show D.t.first[file]! ≤ D.t.first[file]! + (n : Int) by omega) (show D.t.first[file]! + (n : Int) < lastOf D.t file by omega)
  rw [show (D.t.first[file]! + (n : Int) - D.t.first[file]!).toNat = n by omega, g] at g3
  have g4 := p3 (D.t.first[file]! + n) (by omega) (by omega)
  rwa [← Option.some.inj g3] at g4

/-- **The program.** Once it has begun, however many workers there are and however the files fall to them, every page that they
write says of each declaration of its file what the program says, or that it is left out. -/
theorem program_means {T : desk.Tables} (hT : Laid T) {r : desk.Reading} (hr : Bare r) {d : desk.Tables} {r' : desk.Reading}
    (e : translate.begin T r = (.ok (), d, r')) (hf : T.files ≤ desk.FILES) (missing : List Bool) (taken : List (Nat × Int))
    (hin : ∀ x ∈ taken, 0 ≤ x.2 ∧ x.2 < T.files) (w : Nat → Worker) (hw : ∀ i, (w i).For d missing) (pages : List (Int × List Int))
    (h : passOf w taken = some pages) :
    pages.map Prod.fst = taken.map Prod.snd ∧ ∀ p ∈ pages, ∃ D a ps, D.t = d ∧ textOf D [headOf D p.1] = some a ∧
      p.2 = a ++ textsOfPieces ps ∧ (∀ q ∈ ps, q.Right D) ∧ ∀ i, d.first[p.1]! ≤ i → i < lastOf d p.1 → ∃ q ∈ ps, q.has i := by
  obtain ⟨h1, h2⟩ := program_right hT hr e
  obtain ⟨h3, h4⟩ := h2 missing taken w hw pages h
  have hs : Spelt d := by have := (begin_right hT hr (by rw [e])).1.spelt; rwa [e] at this
  refine ⟨h3, fun p hp => ?_⟩
  obtain ⟨x, hx, hx'⟩ := List.mem_map.mp (h3 ▸ List.mem_map_of_mem (f := Prod.fst) hp)
  obtain ⟨k0, k1⟩ := hin x hx
  rw [hx'] at k0 k1
  exact page_means (h4 p hp) hs (by omega) (h1 p.1 k0 k1).2

#print axioms program_means
end Same
