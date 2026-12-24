module

public import Core.Lang.M0a.Proofs.Image.Regions.Track

/-
  What the walk of a run and its ledger say of single steps: which regions a mark makes and ends, which memory an access
  reaches, what a call maps and gives back, and that a thread that ended takes no step until a crash.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal Gabbro.Core.S

variable {I : Img} {T : Mid → Due → Pt → Prop} {o u u' v : Mid} {d d' d₀ : Due} {t t' : S.Thread} {s s' : S.SState}
  {img : S.SImage} {os : S.Os} {hw : S.SHw} {e : S.SEv} {tr : S.STrace} {fin : S.SState} {i j c c' : Nat}
  {f : Nat → Place} {b l n k p : Nat} {ly : List (Nat × Nat)}

/-- A run of an image with its walk. -/
structure Traced (I : Img) (T : Mid → Due → Pt → Prop) (o : Mid) (d₀ : Due) (img : S.SImage) (os : S.Os) (hw : S.SHw)
    (tr : S.STrace) (fin : S.SState) (f : Nat → Place) : Prop where
  walk : Walk I T o d₀ os tr fin f
  host : Host I img os hw
  seen : Seen img tr fin
  ledger : ∀ i, i ≤ tr.length → Ledger I tr img i (f i).mid (f i).due (ptOf (f i).thr (stateAt tr fin i))
  plain : ∀ i, i ≤ tr.length → (stateAt tr fin i).aliases = []

/-- A step of the thread makes no second name for memory. -/
theorem no_alias (hs : S.SStep img.code os hw s e s') (ho : Own e) (h : s.aliases = []) : s'.aliases = [] := by
  cases hs <;> first | exact ho.elim | exact h | rfl

/-- What a call of the thread is. -/
theorem Does.called (hd : Does I os o d₀ s t e s' t' u d u' d') {a r : Nat} {args : List Nat} {ps : List S.Pending}
    (he : e = .call k a args r ps) : k = 0 ∧ a = t.reg .rax ∧ args = t.args ∧ ps = [] ∧ t.done = false ∧
      t'.done = os.exits (t.reg .rax) ∧ ∃ v, v.rooms = u.rooms ∧ Calls I t s.mapped r v d u' d' := by
  subst he
  cases hd with
  | still hs => exact hs.elim
  | crash he | go he | mark he | miss he | intr _ he => cases he
  | call he h1 h2 _ _ hv hc =>
    cases he
    exact ⟨rfl, rfl, rfl, rfl, h1, h2, _, quiets_rooms hv, hc⟩

/-- A thread that ended stays so until a crash. -/
theorem Does.over (hd : Does I os o d₀ s t e s' t' u d u' d') (h : t.done = true) (he : e ≠ .crash) :
    t'.done = true := by
  cases hd with
  | still _ _ h1 => exact h1.trans h
  | crash h1 => exact absurd h1 he
  | go _ h1 | mark _ h1 | call _ h1 | miss _ h1 | intr _ _ h1 => rw [h] at h1; cases h1

/-- A thread that ended marks nothing. -/
theorem Does.on (hd : Does I os o d₀ s t e s' t' u d u' d') (hq : tr[i]? = some (s, e)) {x : S.SOpV}
    (hx : tr.op img i = some x) : t.done = false := by
  cases hd with
  | go _ h1 | mark _ h1 | call _ h1 | miss _ h1 | intr _ _ h1 => exact h1
  | crash he => subst he; rw [S.STrace.op, hq] at hx; cases hx
  | still hs => rw [S.STrace.op, hq] at hx; cases e <;> first | exact hs.elim | cases hx

/-- What the mark of an end says. -/
theorem Does.ended (hd : Does I os o d₀ s t e s' t' u d u' d') (H : Host I img os hw) (h : Alive I T u d t s)
    (hq : tr[i]? = some (s, e)) (hx : EndsRegion tr img i b) : d = .no ∧ t.done = false ∧ ∃ b₁ n₁, b = 8 * b₁ ∧
      (tr.op img i = some (.finishRegion b true) ∧ (b₁, n₁) ∈ u.rooms ∨
        tr.op img i = some (.finishPrivate b) ∧ b₁ = ownWord ∧ (b₁, n₁) ∈ I.mine) := by
  rcases hx with ⟨r, hx⟩ | hx | hx
  · obtain ⟨g, a, m, v, hv, hm, he, _⟩ := hd.op H h hq hx
    have hn := hd.on hq hx
    cases hm with
    | held | given | enter | leave => cases he
    | drop h1 _ _ h2 _ =>
      cases he
      exact ⟨rfl, hn, _, _, h1, .inl ⟨hx, quiets_rooms hv ▸ h2⟩⟩
  · obtain ⟨g, a, m, v, hv, hm, he, _⟩ := hd.op H h hq hx
    cases hm <;> cases he
  · obtain ⟨g, a, m, v, hv, hm, he, _⟩ := hd.op H h hq hx
    have hn := hd.on hq hx
    cases hm with
    | held | given | enter | drop => cases he
    | leave h1 h2 =>
      cases he
      exact ⟨rfl, hn, _, _, h1, .inr ⟨hx, rfl, Img.mine_mem h2⟩⟩

/-- The access of an instruction. -/
theorem shown_access (H : Host I img os hw) (h : Alive I T u d t s) (hq : tr[i]? = some (s, .exec 0 t.rip))
    {j : S.SInstr} {m : Option S.SOp} (hc : I.code t.rip = some (j, m)) (hs : simple j = true) {a : S.SAccess}
    (ha : tr.access img i = some a) : a.thread = 0 ∧ ∃ x g, a.addr = t.addr x ∧
      (j = .load g x ∧ a.writes = false ∨ j = .store x g ∧ a.writes = true ∧ a.value = t.reg g) := by
  rw [S.STrace.access, hq] at ha
  have ha : (s.threads 0).bind _ = some a := ha
  rw [h.zero] at ha
  have hc : img.code t.rip = some j := by rw [H.code, hc]; rfl
  cases j with
  | load g x =>
    simp only [Option.bind_some, hc] at ha
    cases ha
    exact ⟨rfl, x, g, rfl, .inl ⟨rfl, rfl⟩⟩
  | store x g =>
    simp only [Option.bind_some, hc] at ha
    cases ha
    exact ⟨rfl, x, g, rfl, .inr ⟨rfl, rfl, rfl⟩⟩
  | xchg | cmpxchg => cases hs
  | _ =>
    simp only [Option.bind_some, hc] at ha
    cases ha

/-- What an access of the thread reaches. -/
theorem Does.access (hd : Does I os o d₀ s t e s' t' u d u' d') (H : Host I img os hw) (h : Alive I T u d t s)
    (hq : tr[i]? = some (s, e)) {a : S.SAccess} (ha : tr.access img i = some a) : t.done = false ∧ a.thread = 0 ∧
      d = .no ∧ ∃ l, a.addr = 8 * l ∧ ∃ c ∈ I.mine ++ u.rooms, c.1 ≤ l ∧ l < c.1 + c.2 := by
  have none_ : (∀ r, e ≠ .exec 0 r) → Own e → False := fun h1 h2 => by
    rw [S.STrace.access, hq] at ha
    cases e with
    | exec k r => cases (show k = 0 from h2); exact h1 r rfl
    | _ => cases ha
  cases hd with
  | still hs => exact (none_ (fun r he => by subst he; exact hs) (by cases e <;> first | exact hs.elim | exact hs)).elim
  | crash he => exact (none_ (fun r h1 => by rw [he] at h1; cases h1) (by rw [he]; exact True.intro)).elim
  | call he => exact (none_ (fun r h1 => by rw [he] at h1; cases h1) (by rw [he]; exact rfl)).elim
  | miss he | intr _ he => exact (none_ (fun r h1 => by rw [he] at h1; cases h1) (by rw [he]; exact rfl)).elim
  | mark he _ _ hc =>
    subst he
    obtain ⟨_, x, g, _, h1 | h1⟩ := shown_access H h hq hc rfl ha <;> cases h1.1
  | @go v _ j he h1 _ hc hs hv hal _ =>
    subst he
    have key : ∀ m, Reaches I u' d (t.addr m) → a.thread = 0 → a.addr = t.addr m → t.done = false ∧ a.thread = 0 ∧
        d = .no ∧ ∃ l, a.addr = 8 * l ∧ ∃ c ∈ I.mine ++ u.rooms, c.1 ≤ l ∧ l < c.1 + c.2 := fun m hr h2 h3 => by
      obtain ⟨h4, ⟨l, h5, c, h6, h7, h8⟩ | ⟨x, l, h5, _⟩⟩ := hr
      swap
      · exact nomatch (Img.cell_none H.alone.yard x).symm.trans h5
      refine ⟨h1, h2, h4, l, h3.trans h5, c, ?_, h7, h8⟩
      rw [H.alone.base] at h6
      rcases List.mem_cons.mp h6 with rfl | h6
      · refine List.mem_append_left _ (Img.mine_mem fun h0 => ?_)
        rw [h0] at h8
        exact absurd h8 (Nat.not_lt_of_le h7)
      · exact List.mem_append_right _ (quiets_rooms hv ▸ h6)
    obtain ⟨h2, x, g, h3, h4 | h4⟩ := shown_access H h hq hc hs ha <;> obtain ⟨rfl, _⟩ := h4 <;> exact key x hal h2 h3

namespace Traced

variable (K : Traced I T o d₀ img os hw tr fin f)

include K

/-- The walk at a step. -/
theorem at_ (hq : tr[i]? = some (s, e)) : Alive I T (f i).mid (f i).due (f i).thr s ∧
    Ledger I tr img i (f i).mid (f i).due (ptOf (f i).thr s) ∧
    Does I os o d₀ s (f i).thr e (stateAt tr fin (i + 1)) (f (i + 1)).thr (f i).mid (f i).due (f (i + 1)).mid
      (f (i + 1)).due := by
  have hi : i ≤ tr.length := Nat.le_of_lt (List.getElem?_eq_some_iff.mp hq).1
  have h1 := K.walk.alive i hi
  have h2 := K.ledger i hi
  rw [state_at hq] at h1 h2
  exact ⟨h1, h2, K.walk.does hq⟩

omit K in
theorem of_op {x : S.SOpV} (h : tr.op img i = some x) : ∃ s e, tr[i]? = some (s, e) := by
  cases hq : tr[i]? with
  | none => rw [S.STrace.op, hq] at h; cases h
  | some q => exact ⟨q.1, q.2, rfl⟩

/-- What the mark of a new region says. -/
theorem made (hx : tr.op img i = some (.alloc b n l k p ly)) (hq : tr[i]? = some (s, e)) : ∃ b₁ n₁, b = 8 * b₁ ∧
    n = 8 * n₁ ∧ l = 0 ∧ ly = S.layoutBytes (8 * n₁) ∧ 0 < n₁ ∧ (∀ c ∈ hand I (f i).mid (f i).due, Off (b₁, n₁) c) ∧
    (∀ x, b ≤ x → x < b + n → (f i).thr.view s.mem x = 0) ∧
    (k = 0 ∧ (∀ c ∈ I.mine, c.1 ≠ b₁) ∨ k = S.privateKind ∧ b₁ = ownWord ∧ n₁ = I.own ∧ I.own ≠ 0) := by
  obtain ⟨h, L, hd⟩ := K.at_ hq
  obtain ⟨g, a, m, v, hv, hm, he, _⟩ := hd.op K.host h hq hx
  have hr := quiets_rooms hv
  generalize hdue : (f i).due = d at *
  generalize (f (i + 1)).mid = u' at *
  generalize (f (i + 1)).due = d' at *
  cases hm with
  | held | drop | leave => cases he
  | @given _ r r' b₁ n₁ h1 h2 =>
    cases he
    obtain ⟨⟨R, h3⟩, h4, _⟩ := L.room b₁ n₁ rfl
    have h5 : (b₁, n₁) ∈ (f i).mid.rooms := h3 ▸ List.mem_cons_self
    have hap := List.pairwise_append.mp L.apart
    have hn := L.large _ (List.mem_append_right _ h5)
    refine ⟨b₁, n₁, h1, h2, rfl, by rw [h2], hn, fun c hc => ?_, fun x h6 h7 => h4 x (h1 ▸ h6) (h1 ▸ h2 ▸ h7),
      .inl ⟨rfl, fun c hc => off_ne (hap.2.2 c hc _ h5) (L.large c (List.mem_append_left _ hc)) hn⟩⟩
    rcases List.mem_append.mp hc with hc | hc
    · exact (hap.2.2 c hc _ h5).symm
    · have hc : c ∈ (f i).mid.rooms.tail := hc
      rw [h3] at hc hap
      exact (List.pairwise_cons.mp hap.2.1).1 c hc
  | enter h1 h2 h3 =>
    cases he
    refine ⟨ownWord, I.own, h1, h2, rfl, by rw [h2], Nat.pos_of_ne_zero h3, fun c hc => ?_, fun x _ _ => L.before rfl x,
      .inr ⟨rfl, rfl, rfl, h3⟩⟩
    exact (List.pairwise_append.mp L.apart).2.2 _ (Img.mine_mem h3) c ((List.mem_append.mp hc).elim
        (fun h => by cases h) id)

/-- What the mark of an end says. -/
theorem ended (h : EndsRegion tr img i b) (hq : tr[i]? = some (s, e)) : (f i).due = .no ∧ (f i).thr.done = false ∧
    ∃ b₁ n₁, b = 8 * b₁ ∧ (b₁, n₁) ∈ I.mine ++ (f i).mid.rooms ∧
      (tr.op img i = some (.finishRegion b true) ∧ (∀ c ∈ I.mine, c.1 ≠ b₁) ∨
        tr.op img i = some (.finishPrivate b) ∧ b₁ = ownWord ∧ I.own ≠ 0) := by
  obtain ⟨ha, L, hd⟩ := K.at_ hq
  obtain ⟨h1, h2, b₁, n₁, h3, h4 | h4⟩ := hd.ended K.host ha hq h
  · exact ⟨h1, h2, b₁, n₁, h3, List.mem_append_right _ h4.2, .inl ⟨h4.1, fun c hc =>
      off_ne ((List.pairwise_append.mp L.apart).2.2 c hc _ h4.2) (L.large c (List.mem_append_left _ hc))
        (L.large _ (List.mem_append_right _ h4.2))⟩⟩
  · exact ⟨h1, h2, b₁, n₁, h3, List.mem_append_left _ h4.2.2, .inr ⟨h4.1, h4.2.1, (Img.mem_mine h4.2.2).1⟩⟩

/-- After its end the thread takes no step before a crash. -/
theorem undone (hq : tr[i]? = some (s, e)) (h : (f i).thr.done = false) (h1 : j < i) (h2 : ¬ CrashBetween tr j i) :
    ¬ tr.ends j 0 := by
  intro he
  have hj : (f (j + 1)).thr.done = true := by
    have hi : j + 1 ≤ tr.length := Nat.le_trans h1 (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hq).1)
    have hj : j + 1 < tr.length := Nat.lt_of_le_of_lt h1 (List.getElem?_eq_some_iff.mp hq).1
    have hs : tr[j + 1]? = some (tr[j + 1].1, tr[j + 1].2) := List.getElem?_eq_getElem hj
    have hz := (K.at_ hs).1.zero
    rcases he with ⟨_, _, _, _, _, _, _, _, h3⟩ | ⟨_, _, h3, _⟩ | ⟨_, _, h3, _⟩
    · rw [hs] at h3
      have h3 : (tr[j + 1].1.threads 0).map Thread.done = some true := h3
      rw [hz] at h3
      exact Option.some.inj h3
    · exact (K.seen.own_at h3).elim
    · exact (K.seen.own_at h3).elim
  have go : ∀ m, j + 1 ≤ m → m ≤ i → (f m).thr.done = true := fun m hm => by
    induction hm with
    | refl => exact fun _ => hj
    | @step m hm ih =>
      intro hmi
      have hm' : m < tr.length := Nat.lt_trans hmi (List.getElem?_eq_some_iff.mp hq).1
      have hs : tr[m]? = some (tr[m].1, tr[m].2) := List.getElem?_eq_getElem hm'
      exact (K.at_ hs).2.2.over (ih (Nat.le_of_succ_le hmi)) fun hc => h2 ⟨m, tr[m].1, hm, hmi, hc ▸ hs⟩
  rw [go i h1 (Nat.le_refl i)] at h
  cases h

end Traced

end Gabbro.Core.Lang.M0a.OnS
