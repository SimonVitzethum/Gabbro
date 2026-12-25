module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Safety.Pure
public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Memory.Lent

/-
  **Memory safety on machine S for a text that starts contexts** (`Cast.memSafe`): every access lies in a live and
  mapped region its thread holds, or works on a lock in the words of that lock.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S (SHb Allocates CrashBetween Unmaps EndsRegion LiveAt HoldsWith FreesFrom)
open Gabbro.Core.S.Ledger (How Sites Sight Few Book Annals howOf Unwritten)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {a b i j k l m n c : Nat} {s s' : S.SState}
  {e : S.SEv} {u t t' : S.Thread} {γ' δ : Nat → Tale} {o : How} {μ ν : Sight}
  {r p : Nat × Nat} {tr : S.STrace} {needs : Nat → List Nat} {x : S.SAccess} {args : List Nat} {ps : List S.Pending}
  {ls : List (Nat × Nat × Nat)}

theorem no_second_name (hs : S.SStep img.code os hw s e s') (he : e = .crash ∨ S.Ledger.Tame e) (h : s.aliases = []) :
    s'.aliases = [] := by
  cases hs <;> first | exact h | rfl | exact (he.elim nofun id).elim

/-- An answer reads nothing of the memory of the program. -/
theorem Cast.Turn.reads (O : Z.Ok img os hw Q)
    (h : Z.Turn img os hw Q s (.call j n args b ps) s' δ γ' k o μ ν t t') (hq : img.io.reads n args = some p) :
    p.2 = 0 := by
  obtain ⟨_, h1, h2, h3⟩ := h.called
  rw [O.host.io] at hq
  have hq : (if n = 1 then some (args.getD 3 0, args.getD 4 0) else none) = some p := hq
  split at hq
  · next hn =>
    subst hn
    have hc : μ.t.reg .r8 = p.2 := by
      have h4 := congrArg Prod.snd (Option.some.inj hq)
      rw [h2] at h4
      rw [h.sees]
      exact h4
    rcases h.tale with ⟨v, hv, ha⟩ | ⟨h7, _⟩
    · generalize ({ δ k with line := v } : Tale) = g at ha
      generalize γ' k = g' at ha
      cases ha with
      | held h1 | drop h1 | given h1 | enter h1 | leave h1 | lent h1 | noted h1 | lock _ h1 | unlock _ h1 =>
        exact absurd h3 h1.code
      | map h4 | noRoom h4 | unmap h4 | look h4 | miss h4 | wait h4 | intr h4 | exit h4 | joined _ _ _ h4
        | started _ _ _ h4 | refused _ _ _ h4 => exact absurd (h1.symm.trans h4.num) (by decide)
      | send _ _ _ _ h5 => exact hc.symm.trans h5
    · exact absurd h3 h7.1.2
  · cases hq

/-- A call that asks to give memory back has no mark. -/
theorem Cast.Turn.silent (O : Z.Ok img os hw Q)
    (h : Z.Turn img os hw Q s (.call j n args b ps) s' δ γ' k o μ ν t t') (hm : img.io.unmaps n args = some p)
    (hq : tr[i]? = some (s, .call j n args b ps)) : tr.op img i = none := by
  obtain ⟨_, h1, h2, h3⟩ := h.called
  have hn : n = 10 := Decidable.byContradiction fun h4 => by
    rw [O.host.img_unmaps, O.host.unmaps_other h4] at hm
    cases hm
  subst hn
  have key : img.ann μ.t.rip = none := by
    rcases h.tale with ⟨v, hv, ha⟩ | ⟨h7, _⟩
    · generalize ({ δ k with line := v } : Tale) = g at ha
      generalize γ' k = g' at ha
      cases ha with
      | held h1 | drop h1 | given h1 | enter h1 | leave h1 | lent h1 | noted h1 | lock _ h1 | unlock _ h1 =>
        exact absurd h3 h1.code
      | map h4 | noRoom h4 | send h4 | look h4 | miss h4 | wait h4 | intr h4 | exit h4 | joined _ _ _ h4
        | started _ _ _ h4 | refused _ _ _ h4 => exact absurd (h1.symm.trans h4.num) (by decide)
      | unmap h4 => exact h4.ann
    · exact absurd h3 h7.1.2
  rw [S.Ledger.op_read hq h.stepped.step h.stepped.before h.stepped.how, show t.rip = μ.t.rip by rw [h.sees]; rfl, key]
  rfl

/-- What is held with the right to write is held with any. -/
theorem holds_less (h : HoldsWith tr img k b i true) : ∀ w, HoldsWith tr img k b i w := by
  generalize hv : true = v at h
  induction h with
  | given h1 h2 h3 h4 h5 =>
    subst hv
    exact fun w => .given h1 h2 h3 (fun _ => h4 rfl) h5
  | stopped h1 h2 h3 h4 _ h5 ih => exact fun w => .stopped h1 h2 h3 h4 (ih hv w) h5

/-- The room a thread is about to give back it has no more. -/
theorem Cast.Estate.gone (E : Z.Estate δ s) (L : Z.Latched Q) (P : Z.Plots ls) (hu : s.threads k = some u)
    (hd : u.done = false) (h : (δ k).due = .gone r.1 r.2) : ¬ Z.Hand (δ k) r := fun h1 => by
  have h2 : (δ k).rooms = r :: (δ k).line.rooms := by rw [Tale.rooms, h]; rfl
  have h3 : r ∈ (δ k).rooms := h2 ▸ .head _
  have h4 := (E.housed.room hu hd r h3).1
  have low : ∀ {c}, Z.mem c → Z.Fixed c r → False := fun hc hf =>
    Nat.not_lt_of_le (Nat.le_trans (hf.below L P hc) (E.high hu hd r h3)) (Nat.lt_add_of_pos_right h4)
  rcases h1 with ⟨h5, h6, _⟩ | h5 | ⟨h5, h6, a, h7, _⟩
  · exact low (E.mem hu) (.inl ⟨h5, h6⟩)
  · rw [h] at h5
    have h6 := E.housed.off hu hd
    rw [h2] at h6
    exact ((List.pairwise_cons.mp h6).1 r h5).not_self h4
  · exact low (E.mem hu) (.inr ⟨h5, h6, a, h7⟩)

section run

variable {γ : Nat → Nat → Tale} {K : Nat → Book} {V : Nat → S.SState} (O : Z.Ok img os hw Q) (R : Z.Orders needs)
  (P : Z.Plots img.decl.locks) (N : Z.Racked) (G : Z.Gives) (hap : S.Ledger.Apart os) (h0 : Z.entry 0 = 0)
  (hz : img.decl.ctxOf (0, 0) = some 0) (h : Annals (Z.trail img os Q) tr img os hw Q (Z.start 0) tr.length γ K V)
  (hp : ∀ i b, tr.op img i ≠ some (.protect b)) (hw' : ∀ i d, tr.op img i ≠ some (.switchDomain d))
  (F : Reticent img) (H : Z.Grounds img.decl.locks) (hE : S.LockExclusive tr img) (hl : img.loaded = os.loaded)
  (hd : ∀ x, S.Taint.inDurable img x = false) (hW : ∀ i, S.LFlows (tr.writeLabel img i) 0)

include h

/-- No memory has a second name. -/
theorem Cast.one_name : ∀ n ≤ tr.length, (V n).aliases = [] := fun n => by
  induction n with
  | zero => exact fun _ => by rw [h.state]; rfl
  | succ n ih =>
    intro hn
    obtain ⟨_, h1, h2⟩ := Cast.went h hn (List.getElem?_eq_getElem hn)
    exact no_second_name h1 (h2.imp And.left And.left) (ih (Nat.le_of_succ_le hn))

/-- No step flushes a line. -/
theorem Cast.no_flush (hq : tr[i]? = some (s, .flush k a)) : False := by
  obtain ⟨_, h2⟩ := h.passed i (List.getElem?_eq_some_iff.mp hq).1 _ _ hq
  rcases h2.goes with ⟨h3, _⟩ | ⟨h3, _, _, h4⟩
  · cases h3
  · rcases Cast.turn h4 h2.step h3 with ⟨_, h5, _⟩ | ⟨_, _, _, _, _, _, T, _⟩
    · exact h5 _ _ rfl
    · cases T.stepped.how

include O R P N hap

/-- What a call gives back is mapped, and each region that lay there ended before. -/
theorem Cast.gave_back (hq : tr[i]? = some (s, .call k n args b ps)) (hm : img.io.unmaps n args = some p) :
    p ∈ s.mapped ∧ ∀ c b a l, Allocates tr img c b a l → c ≤ i → ¬ CrashBetween tr c i → b < p.1 + p.2 → p.1 < b + a →
      ∃ f, FreesFrom tr img c f b ∧ SHb tr img f i := by
  have hi := (List.getElem?_eq_some_iff.mp hq).1
  obtain ⟨rfl, k', o, μ, ν, t, t', y, T, hc, _⟩ := Cast.at_turn O R h hq nofun
  obtain ⟨r, rfl, h2, _⟩ := T.returned O hap hm
  obtain ⟨E, h3⟩ := Cast.fates O R P N hap h i (Nat.le_of_lt hi)
  have h4 : r ∈ (γ i k').rooms := by rw [Tale.rooms, h2]; exact .head _
  refine ⟨(E.housed.room T.stepped.before T.runs r h4).2.1, fun c b a l h5 h6 h7 h8 h9 => ?_⟩
  have hne : c ≠ i := fun he => by
    subst he
    obtain ⟨_, _, _, h⟩ := h5
    cases (T.silent O hm hq).symm.trans h
  obtain ⟨j, q, rfl, rfl, _, h10⟩ := h3 c (Nat.lt_of_le_of_ne h6 hne) _ _ _ h5 h7
  exact h10.behind O.latched P E h7 T.stepped.before T.runs (thread_how hq T.stepped.how) (.inr h4)
    (E.gone O.latched P T.stepped.before T.runs h2) fun h11 => h11.meets h8 h9

include G h0 hz hp hw' F H hE hl hd hW

/-- **Memory safety.** -/
theorem Cast.memSafe (b : Bare img.decl) : S.MemSafe tr img := by
  have dur : ∀ {x}, img.decl.durable ≠ some x := fun h => by rw [b.durable] at h; cases h
  have own : ∀ {i : Nat} {s : S.SState} {e : S.SEv}, tr[i]? = some (s, e) → e = .crash ∨ S.Ledger.Tame e := fun hq =>
    (Cast.went h (List.getElem?_eq_some_iff.mp hq).1 hq).2.2.imp And.left And.left
  have plain : ∀ {i : Nat} {s : S.SState} {e : S.SEv}, tr[i]? = some (s, e) → ∀ x : Nat × Nat × Nat, x ∉ s.aliases :=
    fun hq x hx => by
      have hi := (List.getElem?_eq_some_iff.mp hq).1
      rw [(Cast.went h hi hq).1, Cast.one_name h _ (Nat.le_of_lt hi)] at hx
      cases hx
  have new : ∀ {c b a l s e}, Allocates tr img c b a l → tr[c]? = some (s, e) → ∀ x, b ≤ x → x < b + a →
      Unwritten s x := fun h1 hq x h2 h3 => by
    rw [(Cast.went h (List.getElem?_eq_some_iff.mp hq).1 hq).1]
    exact Cast.fresh O R P N G hap h0 hz h hp hw' F H hE hl hd hW h1 h2 h3
  refine ⟨fun c b n l s e k t h1 hq _ ht x h2 h3 _ _ => ?_, fun _ _ _ _ _ _ _ h => absurd h dur,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => absurd h dur, fun j s k n args r ps a m hq hm => ?_,
    fun j s k n args r ps a m hq hm => ⟨?_, fun _ _ h => absurd h dur, ?_⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => absurd h dur, fun i x hx => ?_, fun i s k n args r ps a m hq w hw h0 => ?_,
    fun _ _ _ _ hq => (Cast.no_flush h hq).elim, fun g k b hk hg => .inr ?_, fun _ _ _ hq => (own hq).elim nofun id,
    fun _ _ _ _ _ hq => (own hq).elim nofun id, fun _ _ _ _ hq => (own hq).elim nofun id,
    fun _ _ _ _ _ hq => (own hq).elim nofun id, fun _ _ _ _ hq => (own hq).elim nofun id,
    fun _ _ _ _ hq => (own hq).elim nofun id, fun _ _ _ _ hq => (own hq).elim nofun id,
    fun _ _ _ _ _ hq => (own hq).elim nofun id, fun _ _ _ _ hq => (own hq).elim nofun id,
    fun _ _ _ _ hq => (own hq).elim nofun id, fun _ _ _ _ _ hq => (own hq).elim nofun id,
    fun _ _ _ _ _ hq => (own hq).elim nofun id, fun _ _ _ _ hq _ _ _ _ hx => absurd hx (plain hq _),
    fun _ _ _ _ hq _ _ _ _ hx => absurd hx (plain hq _), fun _ _ _ _ hq => (own hq).elim nofun id⟩
  · exact ⟨(new h1 hq x h2 h3).view ht, fun j t' hj => (new h1 hq x h2 h3).view hj⟩
  · obtain ⟨rfl, k', o, μ, ν, t, t', y, T, _, _⟩ := Cast.at_turn O R h hq nofun
    obtain ⟨b', n', h1, _, _, h2⟩ := T.mapped_by O hap rfl ((O.host.img_maps _ _ _).symm.trans hm)
    cases h1
    exact h2
  · exact (Cast.gave_back O R P N hap h hq hm).1
  · exact fun c b n l => (Cast.gave_back O R P N hap h hq hm).2 c b n l
  · cases h1 : x.locked with
    | true => exact .inr (Cast.on_lock O R P N hap h H hl hd (hW i) hx h1)
    | false =>
      obtain ⟨m, j, r, h2, h3, h4, ⟨z, h5, h6, h7⟩, _⟩ :=
        Cast.reached O R P N G hap h0 hz h hp hw' F H hE hx h1
      refine .inl ⟨m, _, _, _, h2.alloc, ?_, ?_, h3, Cast.mapped O R P N hap h hl h2.alloc, holds_less h4 _⟩
      · rw [h5]; exact Nat.mul_le_mul_left 8 h6
      · rw [h5]; exact up' h7
  · obtain ⟨rfl, k', o, μ, ν, t, t', y, T, _, _⟩ := Cast.at_turn O R h hq nofun
    rcases hw with ⟨hw, _⟩ | ⟨hw, _⟩
    · exact absurd (T.reads O hw) (Nat.ne_of_gt h0)
    · rw [O.host.io] at hw
      cases hw
  · have hi := S.Ledger.thread_lt hk
    have hop : ∃ q, tr.op img g = some q := by rcases hg with ⟨_, h⟩ | h | h <;> exact ⟨_, h⟩
    obtain ⟨_, hop⟩ := hop
    obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[g]? = some q := ⟨_, List.getElem?_eq_getElem hi⟩
    obtain ⟨rfl, k', o, μ, ν, t, t', y, T, hc, ht⟩ := Cast.at_turn O R h hq (op_how hq hop)
    cases hk.symm.trans (thread_how hq T.stepped.how)
    obtain ⟨_, r, rfl, h2, _⟩ := T.finishes O.latched P O.main N
      (Cast.fates O R P N hap h g (Nat.le_of_lt hi)).1 ht hq hg
    obtain ⟨m, h3, h4, h5⟩ := Cast.own_region O R P N G hap h hp hw' hk T.stepped.before T.runs h2
    exact ⟨holds_less h5 _, fun _ => .inl h5, m, _, _, h3.alloc, h4⟩

end run

end Gabbro.Core.Lang.M0a.OnS
