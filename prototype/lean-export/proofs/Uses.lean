import Called
/-!
# What a file takes from others

The paths behind `use`, one after the other, and for each what it brings: a short name for a module, or for a declaration
of one and for its module too.
-/
open Gab' Spec Source Grammar

/-- The short names of a file and what they mean: a file, or `FILES` and a declaration. -/
def usesOf (d : Desk) : List (Int × Int) := (List.range d.taken.toNat).map fun k : Nat => (d.short[(k : Int)]!, d.meant[(k : Int)]!)

/-- Declaration `k` is one of file `f` with the name of token `n`. -/
def Declares (T : Tables') (f n k : Int) : Prop := 0 ≤ k ∧ k < T.items ∧ T.file_of[k]! = f ∧ SameName T T.item[k]! n

/-- `n` calls a module by its short name. -/
def ShortFor (T : Tables') (L : List (Int × Int)) (n : Int) : Prop := ∃ x ∈ L, x.2 < Prog.desk.FILES ∧ SameName T x.1 n

section
variable (T : Tables') (h : Int)

/-- A path of `n + 1` names from token `i` on. -/
structure PathAt (i : Int) (n : Nat) : Prop where
  names : ∀ m : Nat, m ≤ n → kind T (i + 2 * m) = Prog.desk.NAME
  dots : ∀ m : Nat, m < n → kind T (i + 2 * m + 1) = 46
  ends : ¬ (kind T (i + 2 * n + 1) = 46 ∧ kind T (i + 2 * n + 2) = Prog.desk.NAME)

/-- The short name: the last of the path at `l`, or what stands behind `as`. -/
inductive ShortAt (l : Int) : Int → Int → Prop
  | own : kind T (l + 1) ≠ Prog.desk.AS → ShortAt l l (l + 1)
  | renamed : kind T (l + 1) = Prog.desk.AS → kind T (l + 2) = Prog.desk.NAME → ShortAt l (l + 2) (l + 3)

/-- What the path of `n + 1` names from `i` on brings, where `L` is there already and `s` is its short name. -/
inductive Brings (L : List (Int × Int)) (i : Int) (n : Nat) (s : Int) : List (Int × Int) → Prop
  | module {f} : MeansFile T h T.start[i]! T.stop[i + 2 * n]! f → Brings L i n s [(s, f)]
  | inside {f E F} : (∀ g, ¬ MeansFile T h T.start[i]! T.stop[i + 2 * n]! g) → 0 < n →
      MeansFile T h T.start[i]! T.stop[i + 2 * (n - 1 : Nat)]! f →
      ((∃ k, Declares T f (i + 2 * n) k ∧ E = [(s, Prog.desk.FILES + k)]) ∨ (∀ k, ¬ Declares T f (i + 2 * n) k) ∧ E = []) →
      (ShortFor T (L ++ E) (i + 2 * (n - 1 : Nat)) ∧ F = [] ∨
        ¬ ShortFor T (L ++ E) (i + 2 * (n - 1 : Nat)) ∧ F = [(i + 2 * (n - 1 : Nat), f)]) → Brings L i n s (E ++ F)
  | nothing : (AtHome T h → (∀ g, ¬ MeansFile T h T.start[i]! T.stop[i + 2 * n]! g) ∧
      (n = 0 ∨ ∀ g, ¬ MeansFile T h T.start[i]! T.stop[i + 2 * (n - 1 : Nat)]! g)) → Brings L i n s []

/-- The paths behind a `use`. -/
inductive PathsAt : Int → List (Int × Int) → Int → List (Int × Int) → Prop
  | done {i L} : kind T i ≠ Prog.desk.NAME → PathsAt i L i L
  | path {i L n s k E m j M} : PathAt T i n → ShortAt T (i + 2 * n) s k → Brings T h L i n s E → May (over T) (code [',']) k m →
      PathsAt m (L ++ E) j M → PathsAt i L j M

/-- Every `use` from token `i` up to the end of the file. -/
inductive UsesAt : Int → List (Int × Int) → Int → List (Int × Int) → Prop
  | done {i L} : Ends (kind T i) → UsesAt i L i L
  | other {i L j M} : ¬ Ends (kind T i) → kind T i ≠ Prog.desk.USE → UsesAt (i + 1) L j M → UsesAt i L j M
  | use {i L k K j M} : kind T i = Prog.desk.USE → PathsAt T h (i + 1) L k K → UsesAt k K j M → UsesAt i L j M
end

/-- The reading is at token `i`. -/
structure IsAt (i : Int) (r : Reading) : Prop where
  place : r.at = i
  from0 : 0 ≤ i

section
variable {i : Int} {r : Reading} (h : IsAt i r) (T : Tables')
include h

theorem IsAt.peek : Prog.«parse.read».peek T r 0 = kind T i := by
  unfold Prog.«parse.read».peek
  rw [ite_eq_right (of_decide_eq_true rfl), h.place, Int.add_zero]; rfl

theorem IsAt.peek1 : Prog.«parse.read».peek T r 1 = kind T (i + 1) := by
  unfold Prog.«parse.read».peek
  rw [ite_eq_right (of_decide_eq_true rfl), h.place]; rfl

theorem step_at : Owes (Prog.«parse.read».step T r) fun v r' => v = i ∧ IsAt (i + 1) r' := by
  unfold Prog.«parse.read».step
  refine owes_body ?_
  rw [wp_ite]; refine ⟨fun _ => by done, fun _ => ?_⟩
  done; have h0 := h.from0
  exact ⟨h.place, by show r.at + 1 = _; rw [h.place], by omega⟩

theorem take_at (t : Int) : Owes (Prog.«parse.read».take T r t) fun v r' => v = i ∧ kind T i = t ∧ IsAt (i + 1) r' := by
  unfold Prog.«parse.read».take
  refine owes_body ?_
  rw [h.peek T, wp_ite]; refine ⟨fun _ => by done, fun h1 => ?_⟩
  read step_at h T with v r1 ⟨h2, h3⟩
  done; exact ⟨h2, Decidable.not_not.1 h1, h3⟩

theorem may_at (t : Int) : Owes (Prog.«parse.read».may T r t) fun b r' =>
    (b = true ∧ kind T i = t ∧ IsAt (i + 1) r') ∨ (b = false ∧ kind T i ≠ t ∧ IsAt i r') := by
  unfold Prog.«parse.read».may
  refine owes_body ?_
  rw [h.peek T, wp_ite]; refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · done; exact .inr ⟨rfl, h1, h⟩
  read step_at h T with v r1 ⟨h2, h3⟩
  done; exact .inl ⟨rfl, Decidable.not_not.1 h1, h3⟩
end

/-- The desk of file `h` while its uses are found out: `L` so far. -/
structure Taking (T : Tables') (h : Int) (L : List (Int × Int)) (d : Desk) : Prop where
  tables : d.t = T
  home : d.home = h
  from0 : 0 ≤ d.taken
  few : d.taken ≤ Prog.desk.USES
  short : d.short.len = Prog.desk.USES
  meant : d.meant.len = Prog.desk.USES
  uses : usesOf d = L

theorem add_right {T : Tables'} {h : Int} {L : List (Int × Int)} {d : Desk} (H : Taking T h L d) (s w : Int) :
    Owes (Prog.«parse.takes».add d s w) fun (_ : Unit) d' => Taking T h (L ++ [(s, w)]) d' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := H
  unfold Prog.«parse.takes».add
  refine owes_body ?_
  dsimp only
  rw [wp_ite]; refine ⟨fun _ => by done, fun h8 => ?_⟩
  done
  refine ⟨h1, h2, by show 0 ≤ d.taken + 1; omega, by show d.taken + 1 ≤ _; omega, (set_len ..).trans h5, (set_len ..).trans h6, ?_⟩
  rw [← h7]
  show (List.range (d.taken + 1).toNat).map (fun k : Nat => ((Gab'.set d.short d.taken s)[(k : Int)]!, (Gab'.set d.meant d.taken w)[(k : Int)]!)) = _
  rw [show (d.taken + 1).toNat = d.taken.toNat + 1 by omega, List.range_succ, List.map_append]
  unfold usesOf
  congr 1
  · refine List.map_congr_left fun k hk => ?_
    have := List.mem_range.mp hk
    rw [set_other _ _ h3 (by omega) (by omega), set_other _ _ h3 (by omega) (by omega)]
  · rw [List.map_cons, List.map_nil, show ((d.taken.toNat : Nat) : Int) = d.taken by omega, set_same _ _ h3 (by omega), set_same _ _ h3 (by omega)]

/-- The search for a module by its short name. -/
theorem file_named_right {T : Tables'} {h : Int} {L : List (Int × Int)} {d : Desk} (H : Taking T h L d) (n : Int) :
    (Prog.«parse.names».file_named d n < Prog.desk.FILES → ∃ s, (s, Prog.«parse.names».file_named d n) ∈ L ∧ SameName T s n) ∧
      (¬ Prog.«parse.names».file_named d n < Prog.desk.FILES → ¬ ShortFor T L n) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := H
  unfold Prog.«parse.names».file_named
  refine body_of (Q := fun y => (y < Prog.desk.FILES → ∃ s, (s, y) ∈ L ∧ SameName T s n) ∧ (¬ y < Prog.desk.FILES → ¬ ShortFor T L n)) ?_
  rw [h1]
  have hm : ∀ {x}, x ∈ L → ∃ k : Nat, (k : Int) < d.taken ∧ x = (d.short[(k : Int)]!, d.meant[(k : Int)]!) := fun {x} hx => by
    rw [← h7] at hx
    obtain ⟨k, k1, k2⟩ := List.mem_map.mp hx
    exact ⟨k, by have := List.mem_range.mp k1; omega, k2.symm⟩
  refine next_of (fun _ => ¬ ShortFor T L n) (eachFlow_wp (fun (i : Int) _ => ∀ k : Nat, (k : Int) < i →
    ¬ (d.meant[(k : Int)]! < Prog.desk.FILES ∧ SameName T d.short[(k : Int)]! n)) (fun k hk => by omega) ?_ fun _ g => ?_) fun _ g =>
      ⟨fun h => absurd h (Int.lt_irrefl _), fun _ => g⟩
  · intro i _ i0 i1 g
    rw [wp_ite]; refine ⟨fun g1 => ⟨fun _ => ⟨d.short[i]!, ?_, (same_iff _ _ _).mp g1.2.2⟩, fun g2 => absurd g1.2.1 g2⟩, fun g1 k hk => ?_⟩
    · rw [← h7]
      exact List.mem_map.mpr ⟨i.toNat, List.mem_range.mpr (by omega), by rw [show ((i.toNat : Nat) : Int) = i by omega]⟩
    · by_cases k1 : (k : Int) = i
      · rw [k1]; exact fun ⟨a, b⟩ => g1 ⟨by omega, a, (same_iff _ _ _).mpr b⟩
      · exact g k (by omega)
  · intro ⟨x, hx, a, b⟩
    obtain ⟨k, k1, k2⟩ := hm hx
    subst k2
    exact g k (by omega) ⟨a, b⟩

theorem is_module_iff {T : Tables'} {h : Int} {L : List (Int × Int)} {d : Desk} (H : Taking T h L d) (n : Int) :
    Prog.«parse.names».is_module d n = true ↔ ShortFor T L n := by
  have h1 := file_named_right H n
  show decide (Prog.«parse.names».file_named d n < Prog.desk.FILES) = true ↔ _
  rw [decide_eq_true_iff]
  constructor
  · intro h2; obtain ⟨s, h3, h4⟩ := h1.1 h2; exact ⟨_, h3, h2, h4⟩
  · intro h2; exact Classical.byContradiction fun h3 => h1.2 h3 h2

theorem of_file_right {T : Tables'} (hm : Modules T) (f n : Int) :
    (Prog.«parse.names».of_file T f n < Prog.desk.ITEMS → Declares T f n (Prog.«parse.names».of_file T f n)) ∧
      (¬ Prog.«parse.names».of_file T f n < Prog.desk.ITEMS → ∀ k, ¬ Declares T f n k) := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := of_file_sound (fun a => (hm.slots a).1) f n h
    refine ⟨h1, ?_, h2, h3⟩
    revert h
    unfold Prog.«parse.names».of_file
    refine body_of (Q := fun y => y < Prog.desk.ITEMS → y < T.items) ?_
    refine next_of (fun _ => True) (eachFlow_wp (fun _ _ => True) trivial ?_ fun _ _ => trivial) fun _ _ h => absurd h (Int.lt_irrefl _)
    intro i a _ _ _
    dsimp only
    rw [wp_ite]; refine ⟨fun _ h => absurd h (Int.lt_irrefl _), fun h1 => ?_⟩
    rw [wp_ite]; exact ⟨fun _ _ => by have := hm.filled a; show _ - 1 < _; omega, fun _ => trivial⟩
  · intro h k ⟨k0, k1, k2, k3⟩
    have := of_file_finds hm.slots k0 (hm.all k k0 k1) k3
    rw [k2] at this
    exact h this

theorem one_right {T : Tables'} {h : Int} {L : List (Int × Int)} {d : Desk} (H : Taking T h L d) (hm : Modules T) {i : Int} {r : Reading}
    (hr : IsAt i r) : Owes (Prog.«parse.takes».one d r) fun (_ : Unit) y => ∃ n s j E, PathAt T i n ∧ ShortAt T (i + 2 * n) s j ∧
      Brings T h L i n s E ∧ IsAt j y.2 ∧ Taking T h (L ++ E) y.1 := by
  have ha := fun (L : List (Int × Int)) (d : Desk) (H : Taking T h L d) s w => add_right H s w
  have hf : ∀ {a b : Int}, a < Prog.desk.TOKENS → b < Prog.desk.TOKENS →
      (Prog.«parse.takes».file_of d a b < Prog.desk.FILES → AtHome T h ∧ MeansFile T h T.start[a]! T.stop[b]! (Prog.«parse.takes».file_of d a b)) ∧
      (AtHome T h → ¬ Prog.«parse.takes».file_of d a b < Prog.desk.FILES → ∀ f, ¬ MeansFile T h T.start[a]! T.stop[b]! f) := fun a b => by
    have := file_of_right (d := d) (by rw [H.tables]; exact hm) a b
    rwa [H.tables, H.home] at this
  have hi := of_file_right hm
  have hn := fun (L : List (Int × Int)) (d : Desk) (H : Taking T h L d) => is_module_iff H
  have hh := And.intro ha hn
  clear ha hn
  unfold Prog.«parse.takes».one
  cover add := Prog.«parse.takes».add at hh
  cover file_of := Prog.«parse.takes».file_of at hf
  cover of_file := Prog.«parse.names».of_file at hi
  cover is_module := Prog.«parse.names».is_module at hh
  obtain ⟨ha, hn⟩ := hh
  refine owes_body ?_
  dsimp only
  rw [H.tables, hr.place]
  read take_at hr T Prog.desk.NAME with v r1 ⟨-, h1, hr1⟩
  let I := fun y : Int × Int × Reading × Int => ∃ n : Nat, y.1 = n + 1 ∧ y.2.1 = i + 2 * (n - 1 : Nat) ∧ y.2.2.2 = i + 2 * n ∧
    IsAt (i + 2 * n + 1) y.2.2.1 ∧ (∀ m : Nat, m ≤ n → kind T (i + 2 * m) = Prog.desk.NAME) ∧ ∀ m : Nat, m < n → kind T (i + 2 * m + 1) = 46
  refine wp_of (fun y => I y ∧ ¬ (Prog.«parse.read».peek T y.2.2.1 0 = 46 ∧ Prog.«parse.read».peek T y.2.2.1 1 = Prog.desk.NAME))
    (loop_wp I ⟨0, rfl, by show i = i + 2 * ((0 - 1 : Nat) : Int); omega, by show i = i + 2 * ((0 : Nat) : Int); omega, by rw [show i + 2 * ((0 : Nat) : Int) + 1 = i + 1 by omega]; exact hr1, fun m hm => ?_,
      fun m hm => by omega⟩ ?_ fun y a b => ⟨a, of_decide_eq_false b⟩) ?_
  · rw [show i + 2 * (m : Int) = i by omega]; exact h1
  · intro ⟨l, b, r, e⟩ ⟨n, a1, a2, a3, a4, a5, a6⟩ hc
    have hc := of_decide_eq_true hc
    dsimp only at a1 a2 a3 a4 a5 a6 hc ⊢
    have p0 : Prog.«parse.read».peek T r 0 = kind T (i + 2 * n + 1) := a4.peek T
    have p1 : Prog.«parse.read».peek T r 1 = kind T (i + 2 * n + 1 + 1) := a4.peek1 T
    rw [p0, p1] at hc
    rw [wp_ite]; refine ⟨fun _ => by done, fun _ => ?_⟩
    read step_at a4 T with u r2 ⟨-, b1⟩
    rw [b1.place]
    read step_at b1 T with u r3 ⟨-, b2⟩
    refine ⟨⟨n + 1, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ?_, fun m hm => ?_, fun m hm => ?_⟩, by omega⟩
    · rw [show i + 2 * ((n + 1 : Nat) : Int) + 1 = i + 2 * n + 1 + 1 + 1 by omega]; exact b2
    · by_cases m1 : m ≤ n
      · exact a5 m m1
      · rw [show i + 2 * (m : Int) = i + 2 * n + 1 + 1 by omega]; exact hc.2
    · by_cases m1 : m < n
      · exact a6 m m1
      · rw [show m = n by omega]; exact hc.1
  intro ⟨l, b, r, e⟩ ⟨⟨n, a1, a2, a3, a4, a5, a6⟩, hc⟩
  dsimp only at a1 a2 a3 a4 a5 a6 hc ⊢
  have p0 : Prog.«parse.read».peek T r 0 = kind T (i + 2 * n + 1) := a4.peek T
  have p1 : Prog.«parse.read».peek T r 1 = kind T (i + 2 * n + 1 + 1) := a4.peek1 T
  rw [p0, p1] at hc
  have hP : PathAt T i n := ⟨a5, a6, by rw [show i + 2 * (n : Int) + 2 = i + 2 * n + 1 + 1 by omega]; exact hc⟩
  subst a2; subst a3
  rw [wp_ite]; refine ⟨fun _ => by done, fun h2 => ?_⟩
  read may_at a4 T Prog.desk.AS with v r2 h3
  refine wp_of (fun y : Int × Reading => ∃ j, ShortAt T (i + 2 * n) y.1 j ∧ IsAt j y.2) ?_ fun ⟨s, r3⟩ ⟨j, h4, hr3⟩ => ?_
  · rcases h3 with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
    · subst c1
      rw [ite_eq_left rfl]
      read take_at c3 T Prog.desk.NAME with v r4 ⟨c4, c5, c6⟩
      subst c4
      refine ⟨_, ?_, c6⟩
      rw [show i + 2 * (n : Int) + 1 + 1 = i + 2 * n + 2 by omega] at c5 ⊢
      rw [show i + 2 * (n : Int) + 2 + 1 = i + 2 * n + 3 by omega]
      exact .renamed c2 c5
    · subst c1
      rw [ite_eq_right (fun h => nomatch h)]
      exact ⟨_, .own c2, c3⟩
  dsimp only at h4 hr3 ⊢
  clear h3 hc p0 p1 a5 a6 h1
  have f1 := hf (a := i) (b := i + 2 * n) (by omega) (by omega)
  have f2 := hf (a := i) (b := i + 2 * (n - 1 : Nat)) (by omega) (by omega)
  generalize file_of d i (i + 2 * n) = whole at f1 ⊢
  generalize file_of d i (i + 2 * (n - 1 : Nat)) = near at f2 ⊢
  rw [wp_ite]; refine ⟨fun h5 => ?_, fun h5 => ?_⟩
  · read ha L d H s whole with u e h6
    done; exact ⟨n, s, j, _, hP, h4, .module (f1.1 h5).2, hr3, h6⟩
  rw [wp_ite]; refine ⟨fun h6 => ?_, fun h6 => ?_⟩
  · done
    exact ⟨n, s, j, [], hP, h4, .nothing fun hA => ⟨f1.2 hA h5, .inl (by omega)⟩, hr3, by rw [List.append_nil]; exact H⟩
  rw [wp_ite]; refine ⟨fun h7 => ?_, fun h7 => ?_⟩
  · done
    exact ⟨n, s, j, [], hP, h4, .nothing fun hA => ⟨f1.2 hA h5, .inr (f2.2 hA (by omega))⟩, hr3, by rw [List.append_nil]; exact H⟩
  obtain ⟨hA, h8⟩ := f2.1 (by omega)
  refine next_of (fun e => ∃ E, Taking T h (L ++ E) e ∧ ((∃ k, Declares T near (i + 2 * n) k ∧ E = [(s, Prog.desk.FILES + k)]) ∨
    (∀ k, ¬ Declares T near (i + 2 * n) k) ∧ E = [])) ?_ fun e ⟨E, h9, h10⟩ => ?_
  · rw [wp_ite]; refine ⟨fun h9 => ?_, fun h9 => ⟨[], by rw [List.append_nil]; exact H, .inr ⟨(hi _ _).2 h9, rfl⟩⟩⟩
    read ha L d H s _ with u e h10
    exact ⟨_, h10, .inl ⟨_, (hi _ _).1 h9, rfl⟩⟩
  refine next_of (fun e => ∃ F, Taking T h (L ++ E ++ F) e ∧ (ShortFor T (L ++ E) (i + 2 * (n - 1 : Nat)) ∧ F = [] ∨
    ¬ ShortFor T (L ++ E) (i + 2 * (n - 1 : Nat)) ∧ F = [(i + 2 * (n - 1 : Nat), near)])) ?_ fun e' ⟨F, h11, h12⟩ => ?_
  · rw [wp_ite]; refine ⟨fun h11 => ?_, fun h11 => ⟨[], by rw [List.append_nil]; exact h9, .inl ⟨?_, rfl⟩⟩⟩
    · read ha _ e h9 _ near with u e h12
      exact ⟨_, h12, .inr ⟨fun g => h11 ((hn _ _ h9 _).mpr g), rfl⟩⟩
    · exact (hn _ _ h9 _).mp (Classical.not_not.mp h11)
  done
  exact ⟨n, s, j, E ++ F, hP, h4, .inside (f1.2 hA h5) (by omega) h8 h10 h12, hr3, by rw [← List.append_assoc]; exact h11⟩

theorem go_right {j : Int} {r : Reading} (hj : 0 ≤ j) : Owes (Prog.«parse.read».go r j) fun (_ : Unit) r' => IsAt j r' := by
  unfold Prog.«parse.read».go
  refine owes_body ?_
  rw [wp_ite]; refine ⟨fun _ => by done, fun _ => ?_⟩
  done; exact ⟨rfl, hj⟩

/-- What a file takes from others is what its `use`s say, all of them, in their order. -/
theorem uses_right {T : Tables'} (hm : Modules T) {h : Int} {d : Desk} (ht : d.t = T) (hh : d.home = h) (h0 : 0 ≤ T.module[h]!)
    {r : Reading} : Owes (Prog.«parse.takes».all d r) fun (_ : Unit) y =>
      ∃ M j, UsesAt T h (T.module[h]! + 1) [] j M ∧ Taking T h M y.1 := by
  have ho := fun (L : List (Int × Int)) (d : Desk) (H : Taking T h L d) (i : Int) (r : Reading) (hr : IsAt i r) => one_right H hm hr
  unfold Prog.«parse.takes».all
  cover one := Prog.«parse.takes».one at ho
  refine owes_body ?_
  have H0 : ∀ e : Desk, e = d.set'taken 0 → d.short.len = Prog.desk.USES → d.meant.len = Prog.desk.USES → Taking T h [] e := fun e he a b => by
    subst he
    exact ⟨ht, hh, Int.le_refl 0, by show (0 : Int) ≤ _; decide, a, b, rfl⟩
  generalize he : d.set'taken 0 = e at H0 ⊢
  dsimp only
  have e1 : e.t = T := by rw [← he]; exact ht
  have e2 : e.home = h := by rw [← he]; exact hh
  have e3 : e.short = d.short := by rw [← he]
  have e4 : e.meant = d.meant := by rw [← he]
  rw [wp_ite]; refine ⟨fun _ => by done, fun h1 => ?_⟩
  rw [e3, e4] at h1
  have H := H0 e rfl (by omega) (by omega)
  clear H0
  rw [e1, e2]
  read go_right h0 with u r1 h2
  read step_at h2 T with u r2 ⟨-, h3⟩
  let I := fun y : Int × Reading × Desk => ∃ L i, Taking T h L y.2.2 ∧ IsAt i y.2.1 ∧
    ∀ j M, UsesAt T h i L j M → UsesAt T h (T.module[h]! + 1) [] j M
  refine wp_of (fun y => ∃ M j, UsesAt T h (T.module[h]! + 1) [] j M ∧ Taking T h M y.2.2)
    (loop_wp I ⟨[], _, H, h3, fun _ _ h => h⟩ ?_ fun ⟨n, r, e⟩ ⟨L, i, g1, g2, g3⟩ hc => ?_) fun ⟨n, r, e⟩ h4 => by done; exact h4
  rotate_left
  · have hc := of_decide_eq_false hc
    dsimp only at g1 g2 hc
    rw [g1.tables, show Prog.«parse.read».peek T r 0 = kind T i from g2.peek T] at hc
    exact ⟨L, i, g3 _ _ (.done (by unfold Ends; omega)), g1⟩
  intro ⟨n, r, e⟩ ⟨L, i, g1, g2, g3⟩ hc
  have hc := of_decide_eq_true hc
  dsimp only at g1 g2 hc ⊢
  rw [g1.tables, show Prog.«parse.read».peek T r 0 = kind T i from g2.peek T] at hc
  rw [wp_ite]; refine ⟨fun _ => by done, fun h5 => ?_⟩
  rw [g1.tables]
  read may_at g2 T Prog.desk.USE with v r2 h6
  rcases h6 with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
  rotate_left
  · subst c1
    rw [ite_eq_left (fun h => nomatch h)]
    read step_at c3 T with u r3 ⟨-, c4⟩
    exact ⟨⟨L, _, g1, c4, fun j M h => g3 _ _ (.other (by unfold Ends; omega) c2 h)⟩, by omega⟩
  subst c1
  rw [ite_eq_right (fun h => h rfl)]
  let J := fun y : Int × Desk × Reading => ∃ L k, Taking T h L y.2.1 ∧ IsAt k y.2.2 ∧
    ∀ j M, PathsAt T h k L j M → ∀ l N, UsesAt T h j M l N → UsesAt T h (T.module[h]! + 1) [] l N
  refine next_of (fun y : Int × Desk × Reading => ∃ L i, Taking T h L y.2.1 ∧ IsAt i y.2.2 ∧
      ∀ j M, UsesAt T h i L j M → UsesAt T h (T.module[h]! + 1) [] j M)
    (loop_wp J ⟨L, _, g1, c3, fun j M a l N b => g3 _ _ (.use c2 a b)⟩ ?_ fun ⟨m, e, r⟩ ⟨L, k, k1, k2, k3⟩ hd => ?_)
    fun ⟨m, e, r⟩ h => ⟨h, by dsimp only; omega⟩
  rotate_left
  · have hd := of_decide_eq_false hd
    dsimp only at k1 k2 hd
    rw [k1.tables, show Prog.«parse.read».peek T r 0 = kind T k from k2.peek T] at hd
    exact ⟨L, k, k1, k2, k3 _ _ (.done hd)⟩
  intro ⟨m, e, r⟩ ⟨L, k, k1, k2, k3⟩ hd
  dsimp only at k1 k2 ⊢
  rw [wp_ite]; refine ⟨fun _ => by done, fun h7 => ?_⟩
  read ho L e k1 k r k2 with u ⟨e', r3⟩ ⟨n, s, j, E, l1, l2, l3, l4, l5⟩
  dsimp only at l4 l5 ⊢
  rw [l5.tables]
  read may_at l4 T 44 with v r4 h8
  refine (?_ : ∃ q, May (over T) (code [',']) j q ∧ IsAt q r4).elim fun q ⟨q1, q2⟩ =>
    ⟨⟨L ++ E, q, l5, q2, fun j' M a => k3 _ _ (.path l1 l2 l3 q1 a)⟩, by omega⟩
  rcases h8 with ⟨-, c4, c5⟩ | ⟨-, c4, c5⟩
  · exact ⟨_, .inl ⟨c4, rfl⟩, c5⟩
  · exact ⟨_, .inr ⟨c4, rfl⟩, c5⟩

theorem Apart.taking {T : Tables'} {h : Int} {L : List (Int × Int)} {d e : Desk} (g : Apart d e) (H : Taking T h L d) : Taking T h L e := by
  have g : e.apart = d.apart := g
  have g1 : e.t = d.t := by have q : e.apart.t = d.apart.t := by { rw [g] }; exact q
  have g2 : e.home = d.home := by have q : e.apart.home = d.apart.home := by { rw [g] }; exact q
  have g3 : e.taken = d.taken := by have q : e.apart.taken = d.apart.taken := by { rw [g] }; exact q
  have g4 : e.short = d.short := by have q : e.apart.short = d.apart.short := by { rw [g] }; exact q
  have g5 : e.meant = d.meant := by have q : e.apart.meant = d.apart.meant := by { rw [g] }; exact q
  exact ⟨g1.trans H.tables, g2.trans H.home, g3 ▸ H.from0, g3 ▸ H.few, g4 ▸ H.short, g5 ▸ H.meant, by rw [← H.uses]; unfold usesOf; rw [g3, g4, g5]⟩

/-- The turn of file `k` begins with what it takes from others. -/
theorem file_uses (d : Desk) (r : Reading) (k : Int) (hm : Modules d.t) (h0 : 0 ≤ d.t.module[k]!) :
    Owes (Prog.parse.file d r k) fun _ y => ∃ M j, UsesAt d.t k (d.t.module[k]! + 1) [] j M ∧ Taking d.t k M y.1 := by
  have h1 := uses_right hm (d := d.set'home k) rfl rfl h0 (r := r)
  have h2 := sort_apart
  unfold Prog.parse.file
  cover uses := Prog.«parse.takes».all at h1
  cover sort := Prog.«parse.order».sort at h2
  refine owes_body ?_
  dsimp only
  read h1 with u ⟨e, r1⟩ ⟨M, j, h3, h4⟩
  dsimp only at h4 ⊢
  rw [wp_ite]; refine ⟨fun _ => by done, fun _ => ?_⟩
  rw [wp_must]; refine ⟨fun _ _ => by done, fun _ _ => ?_⟩
  done
  exact ⟨M, j, h3, (h2 _ _ _).taking h4⟩

#print axioms file_uses

/-- A name alone means a declaration of the own file, and only if there is none, what a `use` brings. -/
theorem alone_right {T : Tables'} (hm : Modules T) {h : Int} {L : List (Int × Int)} {d : Desk} (H : Taking T h L d) (n : Int) :
    Prog.«parse.names».alone d n < Prog.desk.ITEMS → Declares T h n (Prog.«parse.names».alone d n) ∨
      (∀ k, ¬ Declares T h n k) ∧ ∃ x ∈ L, Prog.desk.FILES ≤ x.2 ∧ Prog.«parse.names».alone d n = x.2 - Prog.desk.FILES ∧ SameName T x.1 n := by
  have h0 := of_file_right hm h n
  unfold Prog.«parse.names».alone
  rw [H.tables, H.home]
  cover of_file := Prog.«parse.names».of_file at h0
  refine body_of (Q := fun y => y < Prog.desk.ITEMS → Declares T h n y ∨
    (∀ k, ¬ Declares T h n k) ∧ ∃ x ∈ L, Prog.desk.FILES ≤ x.2 ∧ y = x.2 - Prog.desk.FILES ∧ SameName T x.1 n) ?_
  rw [wp_ite]; refine ⟨fun _ h => absurd h (Int.lt_irrefl _), fun _ => ?_⟩
  dsimp only
  rw [wp_ite]; refine ⟨fun h1 _ => .inl (h0.1 h1), fun h1 => ?_⟩
  refine next_of (fun _ => True) (eachFlow_wp (fun _ _ => True) trivial ?_ fun _ _ => trivial) fun _ _ h => absurd h (Int.lt_irrefl _)
  intro i _ i0 i1 _
  refine next_of (fun _ => True) ?_ fun _ _ => trivial
  rw [wp_ite]; refine ⟨fun h2 => ?_, fun _ => trivial⟩
  rw [wp_ite]; refine ⟨fun _ _ => .inr ⟨h0.2 h1, (d.short[i]!, d.meant[i]!), ?_, h2.2.1, rfl, (same_iff _ _ _).mp h2.2.2⟩, fun _ => trivial⟩
  rw [← H.uses]
  exact List.mem_map.mpr ⟨i.toNat, List.mem_range.mpr (by omega), by rw [show ((i.toNat : Nat) : Int) = i by omega]⟩

/-- A name behind a module means a declaration of the file that a `use` gave this short name. -/
theorem inside_right {T : Tables'} (hm : Modules T) {h : Int} {L : List (Int × Int)} {d : Desk} (H : Taking T h L d) (m n : Int) :
    Prog.«parse.names».inside d m n < Prog.desk.ITEMS → ∃ x ∈ L, x.2 < Prog.desk.FILES ∧ SameName T x.1 m ∧
      Declares T x.2 n (Prog.«parse.names».inside d m n) := by
  have h0 := file_named_right H m
  unfold Prog.«parse.names».inside
  rw [H.tables]
  generalize Prog.«parse.names».file_named d m = f at h0 ⊢
  refine body_of (Q := fun y => y < Prog.desk.ITEMS → ∃ x ∈ L, x.2 < Prog.desk.FILES ∧ SameName T x.1 m ∧ Declares T x.2 n y) ?_
  dsimp only
  rw [wp_ite]; refine ⟨fun _ h => absurd h (Int.lt_irrefl _), fun h1 h2 => ?_⟩
  obtain ⟨s, h3, h4⟩ := h0.1 (Int.not_le.mp h1)
  exact ⟨_, h3, Int.not_le.mp h1, h4, (of_file_right hm f n).1 h2⟩

#print axioms alone_right
#print axioms inside_right
