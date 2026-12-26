module

public import Core.Lang.M0a.Proofs.Image.Cast.Back.Rings
public import Core.Lang.M0a.Proofs.Image.Cast.Back.Turn
public import Core.Lang.M0a.Proofs.Crew.Shelf

/-
  The locks of machine S and what the threads tell of them, step by step: a thread whose lines hold a lock is the first
  in its queue and holds it there (`Keyed`), and in the place of a free lock lies what was left there last (`Left`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (How Sites Sight Book Ordered Act Sees InWord howOf norm)

/-- The books around a step of thread `k`, and that they say what it sees before and behind it. -/
structure Booking (tr : S.STrace) (img : S.SImage) (os : S.Os) (Q : Sites) (n : Nat) (B : Book) (s : S.SState)
    (e : S.SEv) (B' : Book) (s' : S.SState) (k : Nat) (o : How) (μ ν : Sight) (t t' : S.Thread) : Prop where
  here : tr[n]? = some (s, e)
  world : S.Ledger.World tr img Q n B s
  ordered : Ordered tr img Q n B
  act : Act tr img os Q n B s e s' B'
  near : Sees tr img Q n B s k t μ
  far : o ≠ .gone → Sees tr img Q (n + 1) B' s' k t' ν

/-- A thread whose lines hold a lock holds it in the books. -/
def Keyed (γ : Nat → Tale) (B : Book) (s : S.SState) : Prop := ∀ k u, s.threads k = some u → u.done = false →
  ∀ l, (γ k).line.regs.mine l ≠ none → (B.ring l).First k ∧ (B.ring l).held = true

/-- In the place of a free lock lies what was left there. -/
def Left (Z : Cast) (B : Book) (s : S.SState) (σ : Shelf) : Prop := ∀ l v, (B.ring l).held = false →
  σ.left l = some v → l ∈ Z.locks ∧ S.wordOf s.mem (Z.latch (.cell l)) = v

/-- What an instruction leaves in the places of the locks: where it gives a lock back, what the thread sees there. -/
def Passes (Z : Cast) (img : S.SImage) (μ : Sight) (σ σ' : Shelf) : Prop := ∀ l v, σ'.left l = some v →
  (img.ann μ.t.rip = some (.release l) → l ∈ Z.locks ∧ S.wordOf μ.val (Z.latch (.cell l)) = v) ∧
    (img.ann μ.t.rip ≠ some (.release l) → σ.left l = some v)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {s s' : S.SState} {e : S.SEv} {B B' : Book}
  {γ γ' : Nat → Tale} {k n l : Nat} {o : How} {μ ν : Sight} {t t' : S.Thread} {tr : S.STrace} {m : S.SOp}
  {σ σ' : Shelf} {g g' : Tale}

theorem tame_goes (h : S.Ledger.Tame e) : e ≠ .crash := fun h1 => by subst h1; exact h

/-- The event of an instruction with a mark. -/
theorem Bears.exec (h : Bears img μ m) (hs : Stepped img os hw s e s' k o t t') (hσ : μ.t = norm t) :
    e = .exec k t.rip ∧ o = .on := by
  obtain ⟨h1, _, h3, h4, _⟩ := hs
  have hrip : μ.t.rip = t.rip := by rw [hσ]; rfl
  have hc := h.code
  rw [hrip] at hc
  cases h3 with
  | exec h5 => cases h1; cases h4.symm.trans h5; exact ⟨rfl, rfl⟩
  | call h5 _ h6 => cases congrArg Prod.fst (Option.some.inj h1); cases h4.symm.trans h5; exact absurd h6 hc
  | intr h5 _ _ h6 => cases h1; cases h4.symm.trans h5; exact absurd h6 hc
  | miss h5 _ h6 => cases h1; cases h4.symm.trans h5; exact absurd h6 hc
  | _ => cases h1

theorem Notes.no_release {I : Img} {p : Pt} {u v : Mid} (h : Notes I p u m v) : m ≠ .release l := by
  cases h with
  | more _ hs => cases hs <;> exact nofun
  | free => exact nofun

/-- A lock the lines hold behind an instruction is one it takes, or one they held before and it does not give back. -/
theorem Cast.Acts.mine (h : Z.Acts img Q μ ν o g g') (hm : g'.line.regs.mine l ≠ none) :
    img.ann μ.t.rip = some (.acquire l (Q.rank l)) ∨
      img.ann μ.t.rip ≠ some (.release l) ∧ g.line.regs.mine l ≠ none := by
  have same : ∀ {x : Option S.SOp} {u v : Mid} {d : Option Deed}, img.ann μ.t.rip = x → x ≠ some (.release l) →
      u.Step d v → v.regs.mine l ≠ none → img.ann μ.t.rip ≠ some (.release l) ∧ u.regs.mine l ≠ none :=
    fun h1 h2 h3 h4 => ⟨h1 ▸ h2, h3.mine ▸ h4⟩
  cases h with
  | held h1 _ h2 | drop h1 _ _ h2 => exact .inr (same h1.ann nofun h2 hm)
  | given h1 | enter h1 | leave h1 | lent h1 => exact .inr ⟨by rw [h1.ann]; exact nofun, hm⟩
  | noted h1 _ h2 =>
    refine .inr ⟨?_, h2.keeps.2.1 ▸ hm⟩
    rw [h1.ann]
    exact fun h => h2.no_release (Option.some.inj h)
  | map h1 _ h2 | noRoom h1 _ h2 | send h1 _ _ _ _ h2 | look h1 _ h2 | miss h1 _ h2 | wait h1 h2 | intr h1 h2
  | exit h1 _ _ _ h2 => exact .inr (same h1.ann nofun h2 hm)
  | asked h1 => exact .inr ⟨by rw [h1.ann]; exact nofun, hm⟩
  | denied h1 _ h2 => exact .inr ⟨by rw [h1.ann]; exact nofun, h2.keeps.2.2.1 ▸ hm⟩
  | unmap h1 => exact .inr ⟨by rw [h1.ann]; exact nofun, hm⟩
  | started _ _ _ h1 | refused _ _ _ h1 | joined _ _ _ h1 => exact .inr ⟨by rw [h1.ann]; exact nofun, hm⟩
  | @lock c J R V N L l' w on k K _ h1 h2 =>
    cases h2 with
    | lock h3 h4 h5 =>
      by_cases hl : l = l'
      · subst hl
        exact .inl h1.ann
      · refine .inr ⟨by rw [h1.ann]; exact nofun, ?_⟩
        rwa [show (R.took l' (Q.rank l') w).mine l = R.mine l from if_neg hl] at hm
  | @unlock c J R V N L l' w on k K _ h1 h2 =>
    cases h2 with
    | unlock h3 h4 =>
      by_cases hl : l = l'
      · subst hl
        exact absurd (if_pos rfl) hm
      · refine .inr ⟨by rw [h1.ann]; exact fun h => hl (by cases h; rfl), ?_⟩
        rwa [show (R.gave l' w).mine l = R.mine l from if_neg hl] at hm

/-- **What the lines hold the books say is held, step by step.** -/
theorem Keyed.turn (h : Keyed γ B s) (hT : Z.Turn img os hw Q s e s' γ γ' k o μ ν t t')
    (hB : Booking tr img os Q n B s e B' s' k o μ ν t t') : Keyed γ' B' s' := by
  intro j u hj hd l hm
  have hs := hT.stepped.step
  have hev := S.Ledger.ev_how hT.stepped.how
  have hop := S.Ledger.op_read hB.here hs hT.stepped.before hT.stepped.how
  have hrip : μ.t.rip = t.rip := by rw [hT.sees]; rfl
  have hR := hB.act.rings hB.here hs (tame_goes hT.stepped.tame) l
  -- who held it goes on to hold it, if it is not given back
  have on : (B.ring l).First j → (B.ring l).held = true → (j = k → img.ann t.rip ≠ some (.release l)) →
      (B'.ring l).First j ∧ (B'.ring l).held = true := fun h1 h2 h3 => by
    rcases hR with ⟨i, hG⟩ | ⟨i, hG⟩ | ⟨_, h4, h5⟩
    · cases h2.symm.trans hG.free
    · have hij := S.Ledger.first_one hG.first h1
      subst hij
      have hik : i = k := Option.some.inj (hG.ev.symm.trans hev)
      obtain ⟨q, h6, h7⟩ := Option.map_eq_some_iff.mp (hop.symm.trans hG.op)
      cases S.Ledger.read_release h7
      exact absurd h6 (h3 hik)
    · exact ⟨h4 _ h1, h5.trans h2⟩
  by_cases hjk : j = k
  · subst hjk
    have key : img.ann μ.t.rip = some (.acquire l (Q.rank l)) ∨
        img.ann μ.t.rip ≠ some (.release l) ∧ (γ j).line.regs.mine l ≠ none := by
      rcases hT.tale with ⟨v, hv, ha⟩ | ⟨hx, _, hg⟩
      · refine (ha.mine hm).imp id (And.imp id fun h1 => ?_)
        rwa [show ({ γ j with line := v } : Tale).line.regs.mine = (γ j).line.regs.mine from hushes_mine hv] at h1
      · rw [hg] at hm
        exact .inr ⟨by rw [hx.1.1]; exact nofun, hm⟩
    rw [hrip] at key
    rcases key with h1 | ⟨h1, h2⟩
    · rw [h1] at hop
      rcases hR with ⟨i, hG⟩ | ⟨i, hG⟩ | ⟨h3, _⟩
      · cases Option.some.inj (hG.ev.symm.trans hev)
        exact ⟨hG.still, hG.held⟩
      · cases hop.symm.trans hG.op
      · exact absurd hop (h3.1 _)
    · obtain ⟨h3, h4⟩ := h j t hT.stepped.before hT.runs l h2
      exact on h3 h4 fun _ => h1
  · cases h' : s.threads j with
    | some u' =>
      obtain ⟨h1, h2⟩ := hT.others j hjk u' h'
      cases hj.symm.trans h1
      rw [h2] at hm
      obtain ⟨h3, h4⟩ := h j u h' hd l hm
      exact on h3 h4 fun h => absurd h hjk
    | none =>
      obtain ⟨_, _, _, _, _, _, h1⟩ := hT.born j u h' hj
      rw [h1] at hm
      exact absurd rfl hm

/-- What a thread sees of a word it owns. -/
theorem word_seen {w : Nat} {T : S.Thread} {x : S.Bytes} (hs : Sees tr img Q n B s k T μ)
    (h : ∀ a, InWord w a → B.own a = some k ∧ T.view s.mem a = x a) : S.wordOf μ.val w = S.wordOf x w :=
  S.read64_congr fun a h1 h2 => by
    obtain ⟨h3, h4⟩ := h a ⟨h1, h2⟩
    rw [hs.val, S.Ledger.mask_in ((hs.own a).mpr h3), h4]

theorem word_still {w : Nat} {x y : S.Bytes} (h : ∀ a, InWord w a → x a = y a) : S.wordOf x w = S.wordOf y w :=
  S.read64_congr fun a h1 h2 => h a ⟨h1, h2⟩

/-- **What lies in the places of the free locks is what was left there, step by step.** -/
theorem Left.turn (h : Left Z B s σ) (hL : Z.Latched Q) (hT : Z.Turn img os hw Q s e s' γ γ' k o μ ν t t')
    (hB : Booking tr img os Q n B s e B' s' k o μ ν t t') (hp : Passes Z img μ σ σ') : Left Z B' s' σ' := by
  intro l v hf hv
  have hs := hT.stepped.step
  have hcr := tame_goes hT.stepped.tame
  have hop := S.Ledger.op_read hB.here hs hT.stepped.before hT.stepped.how
  have hrip : μ.t.rip = t.rip := by rw [hT.sees]; rfl
  obtain ⟨h1, h2⟩ := hp l v hv
  rw [hrip] at h1 h2
  rcases hB.act.rings hB.here hs hcr l with ⟨i, hG⟩ | ⟨i, hG⟩ | ⟨h3, _, h4⟩
  · cases hf.symm.trans hG.held
  · obtain ⟨q, h6, h7⟩ := Option.map_eq_some_iff.mp (hop.symm.trans hG.op)
    cases S.Ledger.read_release h7
    cases Option.some.inj (hG.ev.symm.trans (S.Ledger.ev_how hT.stepped.how))
    obtain ⟨h8, h9⟩ := h1 h6
    refine ⟨h8, (word_still fun a ha => ?_).trans ((word_seen (x := s.mem) hB.near fun a ha => ⟨?_, ?_⟩).symm.trans h9)⟩
    · exact hG.stays hB.act hs hcr ((hL.keeps l a).mpr ⟨h8, ha⟩)
    · exact hG.own a ((hL.keeps l a).mpr ⟨h8, ha⟩)
    · rw [S.Thread.view, (S.Ledger.bufOf_some hT.stepped.before).symm.trans hG.empty]
      rfl
  · have hf := h4.symm.trans hf
    have h5 : img.ann t.rip ≠ some (.release l) := fun h5 => by
      rw [h5] at hop
      exact h3.2 hop
    obtain ⟨h6, h7⟩ := h l v hf (h2 h5)
    exact ⟨h6, (word_still fun a ha =>
      hB.act.rests hB.ordered hB.world hs hcr ((hL.keeps l a).mpr ⟨h6, ha⟩) hf).trans h7⟩

/-- Who takes a lock finds it free, and sees in its place what lies in memory. -/
theorem Booking.takes (hB : Booking tr img os Q n B s e B' s' k o μ ν t t') (hs : Stepped img os hw s e s' k o t t')
    (hσ : μ.t = norm t) (h : Bears img μ (.acquire l (Q.rank l))) : (B.ring l).held = false ∧
      ∀ w, (∀ a, InWord w a → Q.keeps l a) → S.wordOf ν.val w = S.wordOf s.mem w := by
  obtain ⟨h1, h2⟩ := h.exec hs hσ
  have hop := S.Ledger.op_read hB.here hs.step hs.before hs.how
  have hrip : μ.t.rip = t.rip := by rw [hσ]; rfl
  rw [← hrip, h.ann] at hop
  rcases hB.act.rings hB.here hs.step (tame_goes hs.tame) l with ⟨i, hG⟩ | ⟨i, hG⟩ | ⟨h3, _⟩
  · cases Option.some.inj (hG.ev.symm.trans (S.Ledger.ev_how hs.how))
    refine ⟨hG.free, fun w hw => word_seen (hB.far (by rw [h2]; exact nofun)) fun a ha => ⟨hG.own a (hw a ha), ?_⟩⟩
    exact hG.view hB.ordered hB.world hB.here hs.step h1 hs.behind (hw a ha)
  · cases hop.symm.trans hG.op
  · exact absurd hop (h3.1 _)

/-- What the threads hold, and what lies in the places of the free locks, after an event of no thread. -/
theorem Keyed.idle (h : Keyed γ B s) (hw' : S.Ledger.World tr img Q n B s) (ho : Ordered tr img Q n B)
    (ha : Act tr img os Q n B s e s' B') (hn : tr[n]? = some (s, e)) (hs : S.SStep img.code os hw s e s')
    (he : S.Ledger.Tame e)
    (h1 : howOf os e = none)
    (h2 : ∀ {j u'}, s'.threads j = some u' → ∃ u, s.threads j = some u ∧ norm u' = norm u) :
    Keyed γ B' s' ∧ ∀ {Z : Cast} {σ : Shelf}, Z.Latched Q → Left Z B s σ → Left Z B' s' σ := by
  have hR : ∀ l, (∀ j, (B.ring l).First j → (B'.ring l).First j) ∧ (B'.ring l).held = (B.ring l).held := fun l => by
    have hop := S.Ledger.op_idle (img := img) hn h1
    rcases ha.rings hn hs (tame_goes he) l with ⟨i, hG⟩ | ⟨i, hG⟩ | ⟨_, h3⟩
    · cases hop.symm.trans hG.op
    · cases hop.symm.trans hG.op
    · exact h3
  refine ⟨fun j u' hj hd l hm => ?_, fun {Z σ} hL hl l v hf hv => ?_⟩
  · obtain ⟨u, h3, h4⟩ := h2 hj
    obtain ⟨h5, h6⟩ := h j u h3 ((show (norm u).done = (norm u').done from h4 ▸ rfl).trans hd) l hm
    exact ⟨(hR l).1 _ h5, (hR l).2.trans h6⟩
  · have hf := (hR l).2.symm.trans hf
    obtain ⟨h6, h7⟩ := hl l v hf hv
    exact ⟨h6, (word_still fun a ha' =>
      ha.rests ho hw' hs (tame_goes he) ((hL.keeps l a).mpr ⟨h6, ha'⟩) hf).trans h7⟩

end Gabbro.Core.Lang.M0a.OnS
