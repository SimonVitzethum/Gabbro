module

public import Core.Lang.M0a.Proofs.Image.Regions.Path

/-
  The regions of a run of an image: at every place those the trace shows made and not ended are the private memory and
  the rooms of the line, they have no common word, and each lies in memory that was mapped before it.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal Gabbro.Core.S

variable {I : Img} {T : Mid → Due → Pt → Prop} {o u u' v : Mid} {d d' d₀ : Due} {t t' : S.Thread} {s s' : S.SState}
  {img : S.SImage} {os : S.Os} {hw : S.SHw} {e : S.SEv} {tr : S.STrace} {fin : S.SState} {i : Nat} {p q : Pt}

/-- The private memory of the image. -/
def Img.mine (I : Img) : List (Nat × Nat) := if I.own = 0 then [] else [(ownWord, I.own)]

/-- The private memory whose mark is made and not ended. -/
def Img.used (I : Img) : Due → List (Nat × Nat)
  | .before | .left => []
  | _ => I.mine

/-- The rooms whose mark is made and not ended. -/
def Mid.used (u : Mid) : Due → List (Nat × Nat)
  | .room _ _ => u.rooms.tail
  | _ => u.rooms

/-- The regions of a line. -/
def hand (I : Img) (u : Mid) (d : Due) : List (Nat × Nat) := I.used d ++ u.used d

/-- The mapping a call made for `n` words at word `b`, still there at step `i`. -/
def MappedBy (tr : STrace) (img : SImage) (b n i : Nat) : Prop :=
  ∃ m s c args r ps, tr[m]? = some (s, SEv.call 0 c args r ps) ∧ img.io.maps c args r = some (8 * b, 8 * n) ∧ m < i ∧
    ¬ CrashBetween tr m i ∧ ∀ u, m < u → u < i → ¬ Unmaps tr img u (8 * b, 8 * n)

/-- What holds of the regions before step `i`, at the line `u` with the thread `p`. -/
structure Ledger (I : Img) (tr : STrace) (img : SImage) (i : Nat) (u : Mid) (d : Due) (p : Pt) : Prop where
  apart : (I.mine ++ u.rooms).Pairwise Off
  large : ∀ c ∈ I.mine ++ u.rooms, 0 < c.2
  made : ∀ c ∈ hand I u d, ∃ m, Allocates tr img m (8 * c.1) (8 * c.2) 0 ∧ Open tr img m (8 * c.1) i ∧ S.Mapped tr img m
  only : ∀ m b n l, Allocates tr img m b n l → Open tr img m b i → ∃ c ∈ hand I u d, b = 8 * c.1 ∧ n = 8 * c.2
  room : ∀ b n, d = .room b n → (∃ L, u.rooms = (b, n) :: L) ∧ (∀ x, 8 * b ≤ x → x < 8 * b + 8 * n → p.view x = 0) ∧
    MappedBy tr img b n i
  before : d = .before → ∀ x, p.view x = 0
  gone : ∀ b n, d = .gone b n → 0 < n ∧ (8 * b, 8 * n) ∈ p.mapped ∧ ∀ c ∈ I.mine ++ u.rooms, Off (b, n) c

theorem off_ne {c e : Nat × Nat} (h : Off c e) (h1 : 0 < c.2) (h2 : 0 < e.2) : c.1 ≠ e.1 := by
  intro he
  rcases h with h | h
  · rw [he] at h; exact absurd h (Nat.not_le_of_lt (Nat.lt_add_of_pos_right h1))
  · rw [← he] at h; exact absurd h (Nat.not_le_of_lt (Nat.lt_add_of_pos_right h2))

theorem Img.used_sub (I : Img) (d : Due) : ∀ c ∈ I.used d, c ∈ I.mine := by
  intro c hc
  cases d <;> first | exact hc | cases hc

theorem Mid.used_sub (u : Mid) (d : Due) : ∀ c ∈ u.used d, c ∈ u.rooms := by
  intro c hc
  cases d <;> first | exact hc | exact List.mem_of_mem_tail hc

theorem hand_sub {c : Nat × Nat} (hc : c ∈ hand I u d) : c ∈ I.mine ++ u.rooms :=
  (List.mem_append.mp hc).elim (fun h => List.mem_append_left _ (I.used_sub d c h))
    fun h => List.mem_append_right _ (u.used_sub d c h)

theorem Img.mem_mine {c : Nat × Nat} (h : c ∈ I.mine) : I.own ≠ 0 ∧ c = (ownWord, I.own) := by
  rw [Img.mine] at h
  split at h
  · cases h
  · exact ⟨by assumption, List.mem_singleton.mp h⟩

theorem Img.mine_mem (h : I.own ≠ 0) : (ownWord, I.own) ∈ I.mine := by
  rw [Img.mine, if_neg h]
  exact List.mem_singleton.mpr rfl

theorem open_next {c b : Nat} (h : Open tr img c b i) (h1 : ∀ s, tr[i]? ≠ some (s, .crash))
    (h2 : ¬ EndsRegion tr img i b) : Open tr img c b (i + 1) := by
  refine ⟨Nat.lt_succ_of_lt h.lt, fun ⟨k, s, h3, h4, h5⟩ => ?_, fun f h3 h4 h5 => ?_⟩
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h4) with h4 | rfl
    · exact h.calm ⟨k, s, h3, h4, h5⟩
    · exact h1 s h5
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h4) with h4 | rfl
    · exact h.whole f h3 h4 h5
    · exact h2 h5

theorem open_new (b : Nat) : Open tr img i b (i + 1) :=
  ⟨Nat.lt_succ_self i, fun ⟨_, _, h3, h4, _⟩ => absurd h3 (Nat.not_lt_of_le (Nat.le_of_lt_succ h4)),
    fun _ h3 h4 => absurd h3 (Nat.not_lt_of_le (Nat.le_of_lt_succ h4))⟩

theorem MappedBy.next {b n : Nat} (h : MappedBy tr img b n i) (h1 : ∀ s, tr[i]? ≠ some (s, .crash))
    (h2 : ¬ Unmaps tr img i (8 * b, 8 * n)) : MappedBy tr img b n (i + 1) := by
  obtain ⟨m, s, c, args, r, ps, h3, h4, h5, h6, h7⟩ := h
  refine ⟨m, s, c, args, r, ps, h3, h4, Nat.lt_succ_of_lt h5, fun ⟨k, s, h8, h9, h10⟩ => ?_, fun u h8 h9 h10 => ?_⟩
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h9) with h9 | rfl
    · exact h6 ⟨k, s, h8, h9, h10⟩
    · exact h1 s h10
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h9) with h9 | rfl
    · exact h7 u h8 h9 h10
    · exact h2 h10

/-- A step that makes and ends no region. -/
theorem Ledger.keep (L : Ledger I tr img i u d p) (h1 : ∀ s, tr[i]? ≠ some (s, .crash))
    (h2 : ∀ b n l, ¬ Allocates tr img i b n l) (h3 : ∀ b, ¬ EndsRegion tr img i b) (hr : u'.rooms = u.rooms)
    (hh : hand I u' d' = hand I u d) (h4 : ∀ b n, d' = .room b n → d = .room b n ∧ q.view = p.view ∧
      ¬ Unmaps tr img i (8 * b, 8 * n)) (h5 : d' = .before → d = .before ∧ q.view = p.view)
    (h6 : ∀ b n, d' = .gone b n → d = .gone b n ∧ q.mapped = p.mapped) : Ledger I tr img (i + 1) u' d' q where
  apart := by rw [hr]; exact L.apart
  large := by rw [hr]; exact L.large
  made c hc := by
    rw [hh] at hc
    obtain ⟨m, h7, h8, h9⟩ := L.made c hc
    exact ⟨m, h7, open_next h8 h1 (h3 _), h9⟩
  only m b n l h7 h8 := by
    rw [hh]
    refine L.only m b n l h7 (h8.earlier ?_ (Nat.le_succ i))
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h8.lt) with h9 | rfl
    · exact h9
    · exact absurd h7 (h2 _ _ _)
  room b n hd := by
    obtain ⟨h7, h8, h9⟩ := h4 b n hd
    obtain ⟨h10, h11, h12⟩ := L.room b n h7
    exact ⟨by rw [hr]; exact h10, by rw [h8]; exact h11, h12.next h1 h9⟩
  before hd := by
    obtain ⟨h7, h8⟩ := h5 hd
    rw [h8]
    exact L.before h7
  gone b n hd := by
    obtain ⟨h7, h8⟩ := h6 b n hd
    rw [hr, h8]
    exact L.gone b n h7

/-- A start: nothing is made. -/
theorem Ledger.start (h0 : hand I o d₀ = []) (hr : o.rooms = []) (hp : ∀ b n, d₀ ≠ .room b n ∧ d₀ ≠ .gone b n)
    (hv : ∀ x, q.view x = 0) (hn : ∀ m b n l, Allocates tr img m b n l → ¬ Open tr img m b i) :
    Ledger I tr img i o d₀ q where
  apart := by
    rw [hr, List.append_nil, Img.mine]
    split
    · exact .nil
    · exact List.pairwise_singleton _ _
  large c hc := by
    rw [hr, List.append_nil] at hc
    obtain ⟨h1, rfl⟩ := Img.mem_mine hc
    exact Nat.pos_of_ne_zero h1
  made c hc := by rw [h0] at hc; cases hc
  only m b n l h1 h2 := absurd h2 (hn m b n l h1)
  room b n h := absurd h (hp b n).1
  before _ := hv
  gone b n h := absurd h (hp b n).2

/-- A mapping: the room is there, and its mark is due. -/
theorem Ledger.map (L : Ledger I tr img i u .no p) {b n : Nat} (h1 : ∀ s, tr[i]? ≠ some (s, .crash))
    (h2 : ∀ b n l, ¬ Allocates tr img i b n l) (h3 : ∀ b, ¬ EndsRegion tr img i b) (hr : u'.rooms = (b, n) :: u.rooms)
    (hn : 0 < n) (ho : ∀ c ∈ I.mine ++ u.rooms, Off (b, n) c)
    (hv : ∀ x, 8 * b ≤ x → x < 8 * b + 8 * n → q.view x = 0) (hm : MappedBy tr img b n (i + 1)) :
    Ledger I tr img (i + 1) u' (.room b n) q where
  apart := by
    rw [hr]
    obtain ⟨h4, h5, h6⟩ := List.pairwise_append.mp L.apart
    refine List.pairwise_append.mpr ⟨h4, List.pairwise_cons.mpr ⟨fun c hc => ho c (List.mem_append_right _ hc), h5⟩,
      fun c hc e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact (ho c (List.mem_append_left _ hc)).symm
    · exact h6 c hc e he
  large c hc := by
    rw [hr] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact L.large c (List.mem_append_left _ hc)
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact hn
      · exact L.large c (List.mem_append_right _ hc)
  made c hc := by
    have hc : c ∈ I.mine ++ u'.rooms.tail := hc
    rw [hr] at hc
    obtain ⟨m, h7, h8, h9⟩ := L.made c hc
    exact ⟨m, h7, open_next h8 h1 (h3 _), h9⟩
  only m b' n' l h7 h8 := by
    show ∃ c ∈ I.mine ++ u'.rooms.tail, _
    rw [hr]
    refine L.only m b' n' l h7 (h8.earlier ?_ (Nat.le_succ i))
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h8.lt) with h9 | rfl
    · exact h9
    · exact absurd h7 (h2 _ _ _)
  room b' n' h := by cases h; exact ⟨⟨_, hr⟩, hv, hm⟩
  before h := by cases h
  gone _ _ h := by cases h

/-- The mark of a region. -/
theorem Ledger.mark (L : Ledger I tr img i u d p) {b n : Nat} (h1 : ∀ s, tr[i]? ≠ some (s, .crash))
    (ha : Allocates tr img i (8 * b) (8 * n) 0) (h3 : ∀ b, ¬ EndsRegion tr img i b) (hr : u'.rooms = u.rooms)
    (hh : ∀ c, c ∈ hand I u' .no ↔ c = (b, n) ∨ c ∈ hand I u d) (hm : S.Mapped tr img i) :
    Ledger I tr img (i + 1) u' .no q where
  apart := by rw [hr]; exact L.apart
  large := by rw [hr]; exact L.large
  made c hc := by
    rcases (hh c).mp hc with rfl | hc
    · exact ⟨i, ha, open_new _, hm⟩
    · obtain ⟨m, h7, h8, h9⟩ := L.made c hc
      exact ⟨m, h7, open_next h8 h1 (h3 _), h9⟩
  only m b' n' l h7 h8 := by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h8.lt) with h9 | rfl
    · obtain ⟨c, h10, h11⟩ := L.only m b' n' l h7 (h8.earlier h9 (Nat.le_succ i))
      exact ⟨c, (hh c).mpr (.inr h10), h11⟩
    · obtain ⟨h9, h10, _⟩ := h7.same ha
      exact ⟨(b, n), (hh _).mpr (.inl rfl), h9, h10⟩
  room _ _ h := by cases h
  before h := by cases h
  gone _ _ h := by cases h

/-- The end of a region. -/
theorem Ledger.done (L : Ledger I tr img i u d p) {b n : Nat} (h1 : ∀ s, tr[i]? ≠ some (s, .crash))
    (h2 : ∀ b n l, ¬ Allocates tr img i b n l) (h3 : ∀ b', EndsRegion tr img i b' ↔ b' = 8 * b)
    (hr : ∀ c ∈ u'.rooms, c ∈ u.rooms) (hs : u'.rooms.Sublist u.rooms) (hd : ∀ b n, d' ≠ .room b n)
    (hb : d' ≠ .before) (hin : (b, n) ∈ hand I u d) (hsub : ∀ c ∈ hand I u' d', c ∈ hand I u d ∧ c.1 ≠ b)
    (hh : ∀ c ∈ hand I u d, c ≠ (b, n) → c ∈ hand I u' d')
    (hg : ∀ b n, d' = .gone b n → 0 < n ∧ (8 * b, 8 * n) ∈ q.mapped ∧ ∀ c ∈ I.mine ++ u'.rooms, Off (b, n) c) :
    Ledger I tr img (i + 1) u' d' q where
  apart := L.apart.sublist (List.Sublist.append (.refl _) hs)
  large c hc := L.large c ((List.mem_append.mp hc).elim (List.mem_append_left _) fun h => List.mem_append_right _ (hr c h))
  made c hc := by
    obtain ⟨h4, h5⟩ := hsub c hc
    obtain ⟨m, h7, h8, h9⟩ := L.made c h4
    exact ⟨m, h7, open_next h8 h1 fun h => h5 (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) ((h3 _).mp h)), h9⟩
  only m b' n' l h7 h8 := by
    have h9 : m < i := by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h8.lt) with h9 | rfl
      · exact h9
      · exact absurd h7 (h2 _ _ _)
    obtain ⟨c, h10, h11, h12⟩ := L.only m b' n' l h7 (h8.earlier h9 (Nat.le_succ i))
    refine ⟨c, hh c h10 fun he => ?_, h11, h12⟩
    refine h8.whole i h9 (Nat.lt_succ_self i) ((h3 _).mpr ?_)
    rw [h11, he]
  room b n h := absurd h (hd b n)
  before h := absurd h hb
  gone := hg

end Gabbro.Core.Lang.M0a.OnS
