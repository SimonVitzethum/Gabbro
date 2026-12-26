module

public import Core.Lang.M0a.Proofs.Image.Cast.Back.Kept
public import Core.Lang.M0a.Proofs.Image.Forward.Crew.Filled
public import Core.Lang.M0a.Proofs.Image.Forward.Crew.Script
public import Core.Lang.M0a.Proofs.Image.Forward.Crew.Host
public import Core.Lang.M0a.Proofs.Image.Forward.Crew.Ties

/-
  A run of machine S that goes with a run of the lines of all contexts (`Mate`): each context that was started has its
  thread, which is at the line of the context but for steps no instruction shows, and S exchanged and marked what the
  lines did. A step of a thread keeps this, where it does what the lines say (`Mate.turn`), and so does an event of no
  thread (`Mate.idle`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Forward

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (How Sites Sight Book Shifts Up Few howOf norm)

/-- The threads that tell `γ` in the state `s` behind the trace `tr` are where the contexts are in `X`, whose lines have
    their rooms in `L`; the contexts exchanged `E` and marked `K`, and `N` times a thread was asked for. -/
structure Mate (Z : Cast) (img : S.SImage) (os : S.Os) (tr : S.STrace) (γ : Nat → Tale) (V : Nat → Sight) (B : Book)
    (s : S.SState) (X : Posture) (L : Nat → Mid) (E : List Shown) (K : Nat → List (Nat × Nat)) (N : Nat) : Prop where
  shown : S.exchangesAll img tr = E
  marks : ∀ c, X.live c = false → sMarksOf img tr c = K c
  told : ∀ k u, s.threads k = some u → sMarksOf img tr (γ k).ctx ++ owe (γ k).due = K (γ k).ctx
  count : begun s.hist = N
  keyed : Keyed γ B s
  left : Left Z B s ⟨fun _ => none, X.left⟩
  housed : Housed γ s
  filled : Filled os γ s
  tied : ∀ k, Up s k → Tied (V k) (γ k)
  mem : ∀ k u, s.threads k = some u → Z.mem (γ k).ctx ∧ img.decl.ctxOf u.entry = some (γ k).ctx
  live : ∀ k u, s.threads k = some u → X.live (γ k).ctx = true
  over : ∀ k u, s.threads k = some u → u.done = (L (γ k).ctx).over
  one : ∀ j k u v, s.threads j = some u → s.threads k = some v → (γ j).ctx = (γ k).ctx → j = k
  each : ∀ c, X.live c = true → ∃ k u, s.threads k = some u ∧ (γ k).ctx = c
  kids : ∀ k u, s.threads k = some u → (γ k).ctx = 0 → ∀ c, X.live c = true ↔ c = 0 ∨ c ∈ (γ k).kids
  alike : ∀ c, Alike (X.lines c) (L c)
  first : ∀ c, X.live c = false → L c = Mid.first (Z.tree c) (Z.regs c)
  meets : ∀ k u, s.threads k = some u → u.done = false → ∃ w, Relation.ReflTransGen Hush (γ k).line w ∧
    Relation.ReflTransGen Hush (L (γ k).ctx) w

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {s s' : S.SState} {e : S.SEv}
  {γ γ' : Nat → Tale} {V V' : Nat → Sight} {B B' : Book} {k N N' : Nat} {o : How} {ν : Sight} {t t' : S.Thread}
  {tr tr₁ : S.STrace} {X X' : Posture} {L L' : Nat → Mid} {E sh : List Shown} {K : Nat → List (Nat × Nat)}
  {mk m0 : List (Nat × Nat)} {st : List Nat} {r : S.GReg → Nat} {fl : S.Flags}

theorem marks_on {c : Nat} (h : ∀ d, (markBy img d (s, e)).toList = if d = c then mk else []) (d : Nat) :
    sMarksOf img (tr ++ [(s, e)]) d = if d = c then sMarksOf img tr c ++ mk else sMarksOf img tr d := by
  rw [marks_snoc, h]
  split
  · rename_i hd
    rw [hd]
  · exact List.append_nil _

theorem shown_on : S.exchangesAll img (tr ++ [(s, e)]) = S.exchangesAll img tr ++ (shownBy img (s, e)).toList := by
  rw [exchangesAll_eq, exchangesAll_eq, List.filterMap_append]
  refine congrArg _ ?_
  rw [List.filterMap_cons]
  cases shownBy img (s, e) <;> rfl

/-- What a step of the thread of context `c` says of the lines: it goes on to where `X'` and `L'` have the context, and
    what it shows and marks is what the lines do. -/
structure Moves (Z : Cast) (img : S.SImage) (os : S.Os) (hw : S.SHw) (s' : S.SState) (X X' : Posture) (L L' : Nat → Mid)
    (c N' : Nat) (g g' : Tale) (σ τ : Sight) (o : How) (sh : List Shown) (m0 : List (Nat × Nat)) (st : List Nat) :
    Prop where
  marks : ∃ mk, Reveals img os hw σ τ o c sh mk ∧ mk ++ owe g'.due = owe g.due ++ m0
  ctx : g'.ctx = c
  kids : g'.kids = g.kids ++ st
  live : ∀ d, X'.live d = true ↔ X.live d = true ∨ d ∈ st
  others : ∀ d, d ≠ c → X'.lines d = X.lines d ∧ L' d = L d
  here : Alike (X'.lines c) (L' c)
  over : (L' c).over = true ↔ o = .gone
  meets : o ≠ .gone → ∃ w, Relation.ReflTransGen Hush g'.line w ∧ Relation.ReflTransGen Hush (L' c) w
  count : begun s'.hist = N'
  left : Passes Z img σ ⟨fun _ => none, X.left⟩ ⟨fun _ => none, X'.left⟩
  back : ∀ a, Asks img σ none 10 a → τ.t.reg .rax = 0

/-- **The step of a thread that does what the lines say.** -/
theorem Mate.turn (O : Z.Ok img os hw Q) (hf : Few s) (hap : S.Ledger.Apart os)
    (hl : ∀ args, os.leavesMapped 10 args = false) (M : Mate Z img os tr γ V B s X L E K N)
    (T : Z.Turn img os hw Q s e s' γ γ' k o (V k) ν t t')
    (hB : Booking tr₁ img os Q tr.length B s e B' s' k o (V k) ν t t')
    (hV : o ≠ .gone → ν = V' k ∧ Shifts img (V k) ν) (hV1 : ∀ j, j ≠ k → Up s j → V' j = V j)
    (hV2 : ∀ j, j ≠ k → s.threads j = none → Up s' j → ∀ l, (V' j).stand l = .out)
    (h : Moves Z img os hw s' X X' L L' (γ k).ctx N' (γ k) (γ' k) (V k) ν o sh m0 st) :
    Mate Z img os (tr ++ [(s, e)]) γ' V' B' s' X' L' (E ++ sh) (upd K (γ k).ctx (K (γ k).ctx ++ m0)) N' := by
  have old := T.stepped.before
  obtain ⟨m1, m2⟩ := M.mem k t old
  obtain ⟨mk, h1, h2⟩ := h.marks
  obtain ⟨h3, h4⟩ := h1 T.stepped T.sees T.saw m2
  have hmk := marks_on (tr := tr) h4
  obtain ⟨n1, n2, n3⟩ := T.news O hf h.kids
  -- a thread behind the step is an old one or a new one
  have which : ∀ {j u}, s'.threads j = some u → (j = k ∧ u = t') ∨
      (j ≠ k ∧ s.threads j = some u ∧ γ' j = γ j ∧ (γ j).ctx ≠ (γ k).ctx) ∨ s.threads j = none := fun {j u} h' => by
    by_cases hj : j = k
    · subst hj
      cases h'.symm.trans T.stepped.behind
      exact .inl ⟨rfl, rfl⟩
    · cases h'' : s.threads j with
      | none => exact .inr (.inr rfl)
      | some u' =>
        obtain ⟨h7, h8⟩ := T.others j hj u' h''
        cases h'.symm.trans h7
        exact .inr (.inl ⟨hj, rfl, h8, fun hc => hj (M.one j k u t h'' old hc)⟩)
  have fresh : ∀ {j u}, s.threads j = none → s'.threads j = some u → ∃ c, γ' j = Z.start c ∧ c ≠ 0 ∧ c ∈ st ∧
      X.live c = false ∧ c ≠ (γ k).ctx ∧ L' c = Mid.first (Z.tree c) (Z.regs c) ∧ Z.mem c ∧ u.done = false ∧
        u.entry = (Z.entry c, 0) ∧ ∀ j' u', s.threads j' = none → s'.threads j' = some u' → j' = j := by
    intro j u h' h''
    obtain ⟨c, rfl, c1, c2, c3, c4, c5, c6, c7, c8⟩ := n3 j u h' h''
    have c9 : X.live c = false := Bool.eq_false_iff.mpr fun h => ((M.kids k t old c3 _).mp h).elim c1 c2
    have c0 : c ≠ (γ k).ctx := c3 ▸ c1
    exact ⟨c, c7, c1, .head _, c9, c0, (h.others c c0).2.trans (M.first c c9), c4, c5, c6, c8⟩
  refine ⟨?_, fun c hc => ?_, fun j u hj => ?_, h.count, M.keyed.turn T hB, M.left.turn O.latched T hB h.left,
    M.housed.turn O hf hap T, M.filled.turn O hap T hl h.back, fun j ⟨u, hj, hd⟩ => ?_, fun j u hj => ?_,
    fun j u hj => ?_, fun j u hj => ?_, fun i j u v hi hj hc => ?_, fun c hc => ?_, fun j u hj h0 c => ?_,
    fun c => ?_, fun c hc => ?_, fun j u hj hd => ?_⟩
  · rw [shown_on, M.shown, h3]
  · have hc' : X.live c = false := Bool.eq_false_iff.mpr fun h' => by
      cases hc.symm.trans ((h.live c).mpr (.inl h'))
    have hne : c ≠ (γ k).ctx := fun h' => by
      subst h'
      cases hc'.symm.trans (M.live k t old)
    rw [hmk, if_neg hne, M.marks c hc']
    exact (if_neg hne).symm
  · rw [hmk]
    rcases which hj with ⟨rfl, rfl⟩ | ⟨_, hj', h5, h6⟩ | hj'
    · rw [h.ctx, if_pos rfl, List.append_assoc, h2, ← List.append_assoc, M.told j t old]
      exact (if_pos rfl).symm
    · rw [h5, if_neg h6, M.told j u hj']
      exact (if_neg h6).symm
    · obtain ⟨c, c1, _, _, c2, c3, _⟩ := fresh hj' hj
      rw [c1]
      show (if c = _ then _ else _) ++ owe (Due.first _) = upd _ _ _ c
      rw [if_neg c3]
      show sMarksOf img tr c ++ _ = _
      rw [M.marks c c2, show upd K _ _ c = K c from if_neg c3]
      unfold Due.first
      split <;> exact List.append_nil _
  · rcases which hj with ⟨rfl, rfl⟩ | ⟨h7, hj', h5, _⟩ | hj'
    · have hg : o ≠ .gone := fun h' => by cases hd.symm.trans (T.done.mpr h')
      obtain ⟨rfl, h6⟩ := hV hg
      exact (M.tied j ⟨t, old, T.runs⟩).turn T h6
    · rw [h5, hV1 j h7 ⟨u, hj', hd⟩]
      exact M.tied j ⟨u, hj', hd⟩
    · obtain ⟨c, c1, _⟩ := fresh hj' hj
      intro l
      rw [c1, hV2 j (fun h' => by subst h'; cases old.symm.trans hj') hj' ⟨u, hj, hd⟩ l]
      exact iff_of_false nofun fun h' => h' rfl
  · rcases which hj with ⟨rfl, rfl⟩ | ⟨_, hj', h5, _⟩ | hj'
    · rw [T.entry, h.ctx]
      exact ⟨m1, m2⟩
    · rw [h5]
      exact M.mem j u hj'
    · obtain ⟨c, c1, c2, _, _, _, _, c3, _, c4, _⟩ := fresh hj' hj
      rw [c1, c4]
      exact ⟨c3, O.context c c3 c2⟩
  · rw [h.live]
    rcases which hj with ⟨rfl, rfl⟩ | ⟨_, hj', h5, _⟩ | hj'
    · rw [h.ctx]
      exact .inl (M.live j t old)
    · rw [h5]
      exact .inl (M.live j u hj')
    · obtain ⟨c, c1, _, c2, _⟩ := fresh hj' hj
      rw [c1]
      exact .inr c2
  · rcases which hj with ⟨rfl, rfl⟩ | ⟨_, hj', h5, h6⟩ | hj'
    · rw [h.ctx]
      exact Bool.eq_iff_iff.mpr (T.done.trans h.over.symm)
    · rw [h5, (h.others _ h6).2]
      exact M.over j u hj'
    · obtain ⟨c, c1, _, _, _, _, c2, _, c3, _⟩ := fresh hj' hj
      rw [c1, c3]
      exact (congrArg Mid.over c2).symm
  · rcases which hi with ⟨rfl, rfl⟩ | ⟨a1, hi', a2, a3⟩ | hi' <;>
      rcases which hj with ⟨rfl, rfl⟩ | ⟨b1, hj', b2, b3⟩ | hj'
    · rfl
    · rw [h.ctx, b2] at hc
      exact absurd hc.symm b3
    · obtain ⟨c, c1, _, _, _, c2, _⟩ := fresh hj' hj
      rw [h.ctx, c1] at hc
      exact absurd hc.symm c2
    · rw [h.ctx, a2] at hc
      exact absurd hc a3
    · rw [a2, b2] at hc
      exact M.one i j u v hi' hj' hc
    · obtain ⟨c, c1, _, _, c2, _⟩ := fresh hj' hj
      rw [a2, c1] at hc
      have := M.live i u hi'
      rw [hc] at this
      cases c2.symm.trans this
    · obtain ⟨c, c1, _, _, _, c2, _⟩ := fresh hi' hi
      rw [h.ctx, c1] at hc
      exact absurd hc c2
    · obtain ⟨c, c1, _, _, c2, _⟩ := fresh hi' hi
      rw [b2, c1] at hc
      have := M.live j v hj'
      rw [← hc] at this
      cases c2.symm.trans this
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, c9⟩ := fresh hj' hj
      exact c9 i u hi' hi
  · rcases (h.live c).mp hc with hc | hc
    · obtain ⟨j, u, c1, c2⟩ := M.each c hc
      by_cases hj : j = k
      · subst hj
        exact ⟨j, t', T.stepped.behind, h.ctx.trans c2⟩
      · obtain ⟨c3, c4⟩ := T.others j hj u c1
        exact ⟨j, u, c3, by rw [c4, c2]⟩
    · exact n2 c hc
  · rw [h.live]
    rcases which hj with ⟨rfl, rfl⟩ | ⟨h7, hj', h5, h6⟩ | hj'
    · rw [h.ctx] at h0
      rw [M.kids j t old h0 c, h.kids, List.mem_append, or_assoc]
    · rw [h5] at h0
      rw [M.kids j u hj' h0 c, h5]
      have h8 : st = [] := Classical.byContradiction fun h8 => h6 (h0.trans (n1 h8).symm)
      rw [h8]
      exact or_iff_left List.not_mem_nil
    · obtain ⟨c, c1, c2, _⟩ := fresh hj' hj
      rw [c1] at h0
      exact absurd h0 c2
  · by_cases hc : c = (γ k).ctx
    · subst hc
      exact h.here
    · obtain ⟨h5, h6⟩ := h.others c hc
      rw [h5, h6]
      exact M.alike c
  · have hc' : X.live c = false := Bool.eq_false_iff.mpr fun h' => by
      cases hc.symm.trans ((h.live c).mpr (.inl h'))
    have hne : c ≠ (γ k).ctx := fun h' => by
      subst h'
      cases hc'.symm.trans (M.live k t old)
    exact (h.others c hne).2.trans (M.first c hc')
  · rcases which hj with ⟨rfl, rfl⟩ | ⟨_, hj', h5, h6⟩ | hj'
    · rw [h.ctx]
      exact h.meets fun h' => by cases hd.symm.trans (T.done.mpr h')
    · rw [h5, (h.others _ h6).2]
      exact M.meets j u hj' hd
    · obtain ⟨c, c1, _, _, _, _, c2, _⟩ := fresh hj' hj
      rw [c1]
      exact ⟨_, .refl, by rw [show (Z.start c).ctx = c from rfl, c2]; exact .refl⟩

theorem idle_hist (hs : S.SStep img.code os hw s e s') (he : S.Ledger.Tame e) (h1 : howOf os e = none) :
    s'.hist = s.hist := by
  cases hs with
  | exec | call | miss | intr => cases h1
  | _ => first | exact he.elim | rfl

/-- **An event of no thread** changes nothing of it. -/
theorem Mate.idle (O : Z.Ok img os hw Q) (M : Mate Z img os tr γ V B s X L E K N)
    (hs : S.SStep img.code os hw s e s') (he : S.Ledger.Tame e) (h1 : howOf os e = none)
    (h2 : ∀ j, Up s' j → V' j = V j) (h3 : tr₁[tr.length]? = some (s, e))
    (h4 : S.Ledger.World tr₁ img Q tr.length B s) (h5 : S.Ledger.Ordered tr₁ img Q tr.length B)
    (h6 : S.Ledger.Act tr₁ img os Q tr.length B s e s' B') (h7 : ∀ k a, e ≠ .flush k a) :
    Mate Z img os (tr ++ [(s, e)]) γ V' B' s' X L E K N := by
  obtain ⟨a1, _, a3⟩ := idle_step hs he h1 h7
  have back : ∀ {j u'}, s'.threads j = some u' → ∃ u, s.threads j = some u ∧ norm u' = norm u := idle_back a3
  obtain ⟨b1, b2⟩ := M.keyed.idle h4 h5 h6 h3 hs he h1 back
  obtain ⟨c1, c2⟩ := idle_shown (img := img) (s := s) he h1
  have hmk : ∀ d, sMarksOf img (tr ++ [(s, e)]) d = sMarksOf img tr d := fun d => by
    rw [marks_snoc, c2]
    exact List.append_nil _
  have entry : ∀ {u u' : S.Thread}, norm u' = norm u → u'.entry = u.entry ∧ u'.done = u.done := fun h =>
    ⟨show (norm _).entry = (norm _).entry from congrArg _ h, show (norm _).done = (norm _).done from congrArg _ h⟩
  refine ⟨?_, fun c hc => (hmk c).trans (M.marks c hc), fun k u hk => ?_, by rw [idle_hist hs he h1]; exact M.count, b1,
    b2 O.latched M.left, M.housed.idle a1 back, M.filled.idle a1 fun h => (a3 _).2 _ h, fun k ⟨u, hk, hd⟩ => ?_,
    fun k u hk => ?_, fun k u hk => ?_, fun k u hk => ?_, fun i j u v hi hj hc => ?_, fun c hc => ?_, fun k u hk => ?_,
    M.alike, M.first, fun k u hk hd => ?_⟩
  · rw [shown_on, c1, M.shown]
    exact List.append_nil _
  · obtain ⟨u', d1, _⟩ := back hk
    rw [hmk]
    exact M.told k u' d1
  · obtain ⟨u', d1, d2⟩ := back hk
    rw [h2 k ⟨u, hk, hd⟩]
    exact M.tied k ⟨u', d1, (entry d2).2.symm.trans hd⟩
  · obtain ⟨u', d1, d2⟩ := back hk
    rw [(entry d2).1]
    exact M.mem k u' d1
  · obtain ⟨u', d1, _⟩ := back hk
    exact M.live k u' d1
  · obtain ⟨u', d1, d2⟩ := back hk
    exact (entry d2).2.trans (M.over k u' d1)
  · obtain ⟨u', d1, _⟩ := back hi
    obtain ⟨v', d2, _⟩ := back hj
    exact M.one i j u' v' d1 d2 hc
  · obtain ⟨k, u, d1, d2⟩ := M.each c hc
    obtain ⟨u', d3, _⟩ := (a3 k).2 u d1
    exact ⟨k, u', d3, d2⟩
  · obtain ⟨u', d1, _⟩ := back hk
    exact M.kids k u' d1
  · obtain ⟨u', d1, d2⟩ := back hk
    exact M.meets k u' d1 ((entry d2).2.symm.trans hd)

/-- Where the contexts are at a start: context 0 is at its first line, and no other one was started. -/
def Cast.dawn (Z : Cast) : Posture :=
  ⟨fun c => Mid.first (Z.tree c) (Z.regs c), fun c => decide (c = 0), fun _ => none⟩

theorem owe_first (n : Nat) : owe (Due.first n) = [] := by
  unfold Due.first
  split <;> rfl

/-- **At a start of the machine**, whatever was shown before. -/
theorem Mate.dawn (h : S.Ledger.Fresh.Alone os Q V s r fl) (hγ : ∀ k, γ k = Z.start 0) (hm : Z.mem 0)
    (h0 : img.decl.ctxOf (0, 0) = some 0) (h1 : s.mapped = os.loaded) (h2 : os.loaded.Nodup)
    (h3 : S.exchangesAll img tr = E) (h4 : ∀ c, sMarksOf img tr c = K c) (h5 : begun s.hist = N) :
    Mate Z img os tr γ V B s (Cast.dawn Z) (Cast.dawn Z).lines E K N := by
  have ctx : ∀ k, (γ k).ctx = 0 := fun k => by rw [hγ]; rfl
  have due : ∀ k, owe (γ k).due = [] := fun k => by rw [hγ]; exact owe_first _
  refine ⟨h3, fun c _ => h4 c, fun k u _ => ?_, h5, fun k u _ _ l hl => ?_, (fun _ _ _ h => nomatch h),
    .start fun k => by rw [hγ]; exact Z.start_rooms 0, .start h1 h2, fun k ⟨u, hk, _⟩ l => ?_, fun k u hk => ?_,
    fun k u _ => ?_, fun k u hk => ?_, fun i j u v hi hj _ => ?_, fun c hc => ?_, fun k u _ _ c => ?_,
    fun c => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, fun k u _ _ => ?_⟩
  · rw [due, List.append_nil]
    exact h4 _
  · rw [hγ] at hl
    exact absurd rfl hl
  · obtain ⟨rfl, _⟩ := h.only k u hk
    rw [h.meets.stand, hγ]
    exact iff_of_false nofun fun h => h rfl
  · obtain ⟨_, rfl⟩ := h.only k u hk
    rw [ctx]
    exact ⟨hm, h0⟩
  · rw [ctx]
    rfl
  · obtain ⟨_, rfl⟩ := h.only k u hk
    rfl
  · exact (h.only i u hi).1.trans (h.only j v hj).1.symm
  · exact ⟨0, _, h.there, (ctx 0).trans (decide_eq_true_iff.mp hc).symm⟩
  · rw [hγ]
    exact decide_eq_true_iff.trans (or_iff_left List.not_mem_nil).symm
  · rw [hγ]
    exact ⟨_, .refl, .refl⟩

end Gabbro.Core.Lang.M0a.OnS.Forward
