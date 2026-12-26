module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Leaks.Keyed

/-
  What a step of a thread shows of its exchanges (`Cast.Heard`): where it takes a lock and gives it back, hands a place
  over, gives it back, starts a context and waits for the end of one. The other exchanges of a step are none of these
  (`Loud`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (How Sites Sight Few howOf norm)

/-- The exchanges a step of the trace shows. -/
def Loud : Exchange → Prop
  | .lock .. | .unlock .. | .hand .. | .back _ | .wait _ | .start _ true => True
  | _ => False

theorem starts_dull {y : List Exchange} (h : ∀ x ∈ y, ¬ Loud x) : startsOf y = [] :=
  List.filterMap_eq_nil_iff.mpr fun x hx => by
    cases x with
    | start c b =>
      cases b with
      | true => exact absurd trivial (h _ hx)
      | false => rfl
    | _ => rfl

theorem deed_dull (d : Option Deed) : ∀ x ∈ exOf d, ¬ Loud x := fun x hx h => by
  cases d with
  | none => cases hx
  | some d => cases d <;> first | cases hx; done | (cases List.mem_singleton.mp hx; exact h)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {s s' : S.SState} {e : S.SEv}
  {γ γ' : Nat → Tale} {g g' : Tale} {i j k n : Nat} {o : How} {μ ν : Sight} {t t' : S.Thread} {tr : S.STrace}
  {x : List Exchange} {v : Mid}

/-- Steps nobody sees tell nothing the trace would show. -/
theorem Cast.Tells.dull (N : Z.Racked) (G : Z.Gives) (hc : Z.mem g.ctx) (h : Z.Tells g x)
    (hk : Z.Keyed g.ctx x g.line.regs) (hu : Relation.ReflTransGen Hush g.line v) :
    ∃ y, (∀ e ∈ y, ¬ Loud e) ∧ Z.Tells { g with line := v } (x ++ y) ∧ Z.Keyed g.ctx (x ++ y) v.regs := by
  induction hu with
  | refl => exact ⟨[], nofun, by rw [List.append_nil]; exact ⟨h, hk⟩⟩
  | tail _ hs ih =>
    obtain ⟨y, h1, h2, h3⟩ := ih
    cases hs with
    | @quiet _ _ d hs _ =>
      refine ⟨y ++ exOf d, fun e he => (List.mem_append.mp he).elim (h1 e) (deed_dull d e), ?_⟩
      rw [← List.append_assoc]
      exact ⟨fun hv => hs.told (h2 (hs.source)) hv, h3.step N G hc (h2 hs.source) hs⟩
    | pick hd =>
      obtain ⟨rfl, _⟩ := pick_same hd
      refine ⟨y ++ [], by rw [List.append_nil]; exact h1, ?_⟩
      rw [← List.append_assoc]
      exact ⟨fun _ => (h2 rfl).act (.more hd), h3.act N G hc (h2 rfl).here (.more hd)⟩

/-- What the mark `o`, of a step from the tale `g` to `g'`, shows of an exchange. -/
def Cast.Shown (Z : Cast) (o : Option S.SOpV) (g g' : Tale) : Exchange → Prop
  | .lock l _ => ∃ r, o = some (.acquire l r)
  | .unlock l _ => o = some (.release l)
  | .hand l c => o = some (.give c (S.word (8 * Z.latch (.cell l))) true true) ∧ Z.Hand g (Z.seat l)
  | .back l => o = some (.give 0 (S.word (8 * Z.latch (.cell l))) false true)
  | .start c true => g'.kids = g.kids ++ [c]
  | .wait c => o = some (.join c)
  | _ => True

theorem Cast.shown_dull {o : Option S.SOpV} {e : Exchange} (h : ¬ Loud e) : Z.Shown o g g' e := by
  cases e with
  | start c b =>
    cases b with
    | true => exact absurd trivial h
    | false => trivial
  | lock | unlock | hand | back | wait => exact absurd trivial h
  | _ => trivial

/-- What a step with the mark `o` tells after the exchanges `x`: that it gives a lock back, that it gives a place back,
    and that it makes one, which it makes under the lock the context took for the first time. -/
structure Cast.Hears (Z : Cast) (o : Option S.SOpV) (x y : List Exchange) : Prop where
  frees : ∀ l, o = some (.release l) → ∃ w, .unlock l w ∈ y
  backs : ∀ d b w, o = some (.give d b false w) → ∃ l ∈ Z.locks, b = S.word (8 * Z.latch (.cell l)) ∧
    .back l ∈ y
  makes : ∀ b n q r a z, o = some (.alloc b n q r a z) → a ≠ 0 → ∃ v t e y', y = y' ++ [e] ∧
    x ++ y' = t ++ [.lock a v] ∧ ∀ v, .lock a v ∉ t

/-- The mark is none of those. -/
def Unheard : S.SOp → Prop
  | .release _ | .give _ _ false _ => False
  | .alloc _ _ _ _ a => a = 0
  | _ => True

theorem Cast.hears_mute {o : Option S.SOp} {t : S.Thread} {y : List Exchange} (h : ∀ q ∈ o, Unheard q) :
    Z.Hears (o.map (·.read t)) x y := by
  refine ⟨fun l h1 => ?_, fun d b w h1 => ?_, fun b n q r a z h1 h2 => ?_⟩ <;>
    obtain ⟨p, h3, h4⟩ := Option.map_eq_some_iff.mp h1 <;> have h5 := h p h3 <;> cases p <;> cases h4
  · exact h5.elim
  · exact h5.elim
  · exact absurd h5 h2

/-- A step with the mark `o`, from the tale `g` after the exchanges `x` to `g'`, tells some more. -/
def Cast.Tolls (Z : Cast) (o : Option S.SOpV) (g g' : Tale) (x : List Exchange) : Prop :=
  ∃ y, Z.Tells g' (x ++ y) ∧ Z.Keyed g'.ctx (x ++ y) g'.line.regs ∧ g'.kids = g.kids ++ startsOf y ∧
    (∀ e ∈ y, Z.Shown o g g' e) ∧ Z.Hears o x y

/-- A step whose exchanges the trace does not show. -/
theorem Cast.tolls_quiet {o : Option S.SOp} {t : S.Thread} {y : List Exchange} (h1 : g'.kids = g.kids)
    (h2 : ∀ e ∈ y, ¬ Loud e) (h3 : Z.Tells g' (x ++ y)) (h4 : Z.Keyed g'.ctx (x ++ y) g'.line.regs)
    (h5 : ∀ q ∈ o, Unheard q) : Z.Tolls (o.map (·.read t)) g g' x :=
  ⟨y, h3, h4, by rw [starts_dull h2, List.append_nil]; exact h1, fun e he => Cast.shown_dull (h2 e he),
    Cast.hears_mute h5⟩

/-- A mark of the lines tells its exchanges. -/
theorem Cast.tolls_noted {J : List Nat} {c : Nat} {d : Due} {q : S.SOp} {p : Pt} (O : Z.Ok img os hw Q) (G : Z.Gives)
    (N : Z.Racked) (hc : Z.mem c) (h2 : p.reg = μ.t.reg) (h3 : Notes (Z.img c) p u q v)
    (h : Z.Tells ⟨c, J, u, d⟩ x) (hk : Z.Keyed c x u.regs) :
    Z.Tolls (some (q.read μ.t)) ⟨c, J, u, d⟩ ⟨c, J, v, .no⟩ x := by
  have mark : Unheard q → ∀ q' ∈ some q, Unheard q' := fun h1 _ h2 => Option.some.inj h2 ▸ h1
  cases h3 with
  | more hd hx =>
    have h4 := (h rfl).here
    have h5 := (h rfl).act (.more hd)
    have h6 := hk.act N G hc (h rfl).here (.more hd)
    cases hx with
    | mark | require =>
      exact Cast.tolls_quiet (o := some _) rfl (fun e he h => by cases List.mem_singleton.mp he; exact h)
        (fun _ => h5) h6 (mark trivial)
    | place =>
      refine ⟨_, fun _ => h5, h6, (List.append_nil _).symm, fun e he => ?_, nofun, nofun,
        fun b n q r a' z h7 _ => ?_⟩
      · cases List.mem_singleton.mp he
        trivial
      · cases h7
        obtain ⟨v, t, h8, h9⟩ := G.once hc h4
        exact ⟨v, t, _, [], rfl, by rw [List.append_nil]; exact h8, h9⟩
    | @share a x t b y h7 h8 h9 =>
      obtain ⟨rfl, _, h10, _, h11⟩ := G.hands hc h4
      refine ⟨_, fun _ => h5, h6, (List.append_nil _).symm, fun e he => ?_, Cast.hears_mute (o := some _)
        (mark trivial)⟩
      cases List.mem_singleton.mp he
      cases h7.symm.trans (O.yard 0 hc)
      rw [G.home hc, h2] at h8
      rw [h2] at h9
      refine ⟨?_, .inr (.inr ⟨rfl, rfl, a, (G.seat (G.hands hc h4).2.1 a h10).2, h11⟩)⟩
      rw [← h8, ← h9]
      rfl
    | @grant a x t b y h7 h8 h9 =>
      obtain ⟨_, h10, h12⟩ := G.back hc h4
      cases h7.symm.trans (O.yard _ hc)
      rw [G.home hc, h2] at h8
      rw [h2, h10] at h9
      refine ⟨_, fun _ => h5, h6, (List.append_nil _).symm, fun e he => ?_, nofun, fun d q w h11 => ?_, nofun⟩
      · cases List.mem_singleton.mp he
        show some _ = _
        rw [← h8, ← h9]
        rfl
      · cases h11
        exact ⟨a, (G.seat hc a h12).1, h8, .head _⟩
  | free _ hr _ =>
    exact Cast.tolls_quiet (o := some _) (y := []) rfl nofun (fun _ => (h rfl).act (.free hr))
      (hk.act N G hc (h rfl).here (.free hr)) (mark trivial)

/-- A step of the lines that shows no exchange. -/
theorem Cast.tolls_step {o : Option S.SOp} {t : S.Thread} {d : Option Deed} (G : Z.Gives) (N : Z.Racked)
    (hc : Z.mem g.ctx) (h : Z.Tells g x) (hk : Z.Keyed g.ctx x g.line.regs) (hu : g.line.Step d g'.line)
    (h1 : g'.kids = g.kids) (h2 : g'.ctx = g.ctx) (h5 : ∀ q ∈ o, Unheard q) :
    Z.Tolls (o.map (·.read t)) g g' x :=
  Cast.tolls_quiet h1 (deed_dull d) (fun hv => by rw [h2]; exact hu.told (h hu.source) hv)
    (by rw [h2]; exact hk.step N G hc (h hu.source) hu) h5

/-- An instruction shows its exchanges, and leaves nothing unheard. -/
theorem Cast.Acts.heard (O : Z.Ok img os hw Q) (G : Z.Gives) (N : Z.Racked) (hc : Z.mem g.ctx)
    (ha : Z.Acts img Q μ ν o g g') (h : Z.Tells g x) (hk : Z.Keyed g.ctx x g.line.regs) :
    Z.Tolls ((img.ann μ.t.rip).map (·.read μ.t)) g g' x := by
  have ask : ∀ {m n a}, Asks img μ m n a → (∀ q ∈ m, Unheard q) → ∀ q ∈ img.ann μ.t.rip, Unheard q :=
    fun h1 h2 l h3 => h2 l (h1.ann.symm.trans h3)
  have bare : ∀ {n a}, Asks img μ none n a → ∀ q ∈ img.ann μ.t.rip, Unheard q := fun h1 => ask h1 nofun
  have mark : ∀ {q}, Bears img μ q → Unheard q → ∀ q ∈ img.ann μ.t.rip, Unheard q :=
    fun h1 h2 l h3 => Option.some.inj (h1.ann.symm.trans h3) ▸ h2
  have same : Z.Keyed g.ctx (x ++ []) g.line.regs := by rw [List.append_nil]; exact hk
  cases ha with
  | held h1 _ hu | drop h1 _ _ hu => exact Cast.tolls_step G N hc h hk hu rfl rfl (mark h1 trivial)
  | map h1 _ hu | noRoom h1 _ hu | send h1 _ _ _ _ hu | look h1 _ hu | miss h1 _ hu | wait h1 hu | intr h1 hu
    | exit h1 _ _ _ hu => exact Cast.tolls_step G N hc h hk hu rfl rfl (bare h1)
  | leave h1 | lent h1 =>
    exact Cast.tolls_quiet (y := []) rfl nofun (by rw [List.append_nil]; exact h) same (mark h1 trivial)
  | given h1 | enter h1 =>
    exact Cast.tolls_quiet (y := []) rfl nofun (by rw [List.append_nil]; exact h) same (mark h1 rfl)
  | denied h1 _ hu =>
    cases hu with
    | place _ hd =>
      exact Cast.tolls_quiet rfl (fun e he h => by cases List.mem_singleton.mp he; exact h)
        (fun _ => (h rfl).act (.more hd)) (hk.act N G hc (h rfl).here (.more hd)) (bare h1)
  | unmap h1 | asked h1 => exact Cast.tolls_quiet (y := []) rfl nofun (by rw [List.append_nil]; exact h) same (bare h1)
  | lock _ h1 hd =>
    refine ⟨_, fun _ => (h rfl).act (.more hd), hk.act N G hc (h rfl).here (.more hd), (List.append_nil _).symm,
      fun e he => ?_, Cast.hears_mute (mark h1 trivial)⟩
    cases List.mem_singleton.mp he
    exact ⟨_, by rw [h1.ann]; rfl⟩
  | unlock _ h1 hd =>
    refine ⟨_, fun _ => (h rfl).act (.more hd), hk.act N G hc (h rfl).here (.more hd), (List.append_nil _).symm,
      fun e he => ?_, ?_⟩ <;> rw [h1.ann]
    · cases List.mem_singleton.mp he
      rfl
    · exact ⟨fun l h2 => by cases h2; exact ⟨_, .head _⟩, nofun, nofun⟩
  | started _ _ _ h1 =>
    refine ⟨_, fun _ => (h rfl).act (.more .started), hk.act N G hc (h rfl).here (.more .started), rfl, fun e he => ?_,
      Cast.hears_mute (bare h1)⟩
    cases List.mem_singleton.mp he
    rfl
  | refused _ _ _ h1 =>
    exact Cast.tolls_quiet rfl (fun e he h => by cases List.mem_singleton.mp he; exact h)
      (fun _ => (h rfl).act (.more .notStarted)) (hk.act N G hc (h rfl).here (.more .notStarted)) (bare h1)
  | joined _ _ _ h1 h2 =>
    refine ⟨_, fun _ => (h rfl).act (.more .join), hk.act N G hc (h rfl).here (.more .join), (List.append_nil _).symm,
      fun e he => ?_, Cast.hears_mute (ask h1 fun q hq => by cases hq; trivial)⟩
    cases List.mem_singleton.mp he
    show Option.map _ _ = _
    rw [h1.ann, ← h2]
    rfl
  | noted h1 h2 h3 =>
    rw [h1.ann]
    exact Cast.tolls_noted O G N hc h2 h3 h hk

/-- A step with the mark of a wait asks for the end of the thread of that context. -/
theorem Cast.Acts.awaited {d : Nat} (ha : Z.Acts img Q μ ν o g g')
    (h : (img.ann μ.t.rip).map (·.read μ.t) = some (.join d)) : o = .on ∧ ∃ j N, Asks img μ (some (.join .rcx)) 11 j ∧
      μ.deal.kids j = some N ∧ N.entry = (Z.entry d, 0) ∧ Z.mem d ∧ d ≠ 0 := by
  have ask : ∀ {n a}, ¬ Asks img μ none n a := fun h1 => by rw [h1.ann] at h; cases h
  have mark : ∀ {q}, Bears img μ q → q.read μ.t = .join d := fun h1 => by rw [h1.ann] at h; exact Option.some.inj h
  cases ha with
  | held h1 | drop h1 | given h1 | enter h1 | leave h1 | lent h1 | lock _ h1 | unlock _ h1 => cases mark h1
  | map h1 | noRoom h1 | asked h1 | denied h1 | unmap h1 | send h1 | look h1 | miss h1 | wait h1 | intr h1
    | exit h1 | started _ _ _ h1
    | refused _ _ _ h1 => exact (ask h1).elim
  | joined h1 h2 _ h3 h4 h5 h6 =>
    rw [h3.ann] at h
    cases h4.symm.trans (show μ.t.reg .rcx = d from S.SOpV.join.inj (Option.some.inj h))
    exact ⟨rfl, _, _, h3, h5, h6, h1, h2⟩
  | noted h1 _ h3 =>
    cases h3 with
    | more _ hx => cases hx <;> cases mark h1
    | free => cases mark h1

/-- What a step of thread `k` from `s` to `s'`, with the tales `γ` and `γ'`, shows of an exchange. -/
def Cast.Heard (Z : Cast) (o : Option S.SOpV) (γ γ' : Nat → Tale) (s s' : S.SState) (k : Nat) : Exchange → Prop
  | .start c true => ∃ j u, s.threads j = none ∧ s'.threads j = some u ∧ γ' j = Z.start c
  | .wait c => o = some (.join c) ∧ ∃ j u, s.threads j = some u ∧ u.done = true ∧ u.entry = (Z.entry c, 0) ∧ Z.mem c ∧
      c ≠ 0
  | x => Z.Shown o (γ k) (γ' k) x

theorem Cast.heard_dull {o : Option S.SOpV} {e : Exchange} (h : ¬ Loud e) : Z.Heard o γ γ' s s' k e := by
  cases e with
  | start c b =>
    cases b with
    | true => exact absurd trivial h
    | false => trivial
  | lock | unlock | hand | back | wait => exact absurd trivial h
  | _ => trivial

/-- Where context 0 waited for a context, the thread of that one is over. -/
theorem Cast.Turn.waited {d : Nat} (O : Z.Ok img os hw Q) (T : Z.Turn img os hw Q s e s' γ γ' k o μ ν t t')
    (ha : Z.Acts img Q μ ν o g g') (h : (img.ann μ.t.rip).map (·.read μ.t) = some (.join d)) :
    ∃ j u, s.threads j = some u ∧ u.done = true ∧ u.entry = (Z.entry d, 0) ∧ Z.mem d ∧ d ≠ 0 := by
  obtain ⟨rfl, j, K, h1, h2, h3, h4, h5⟩ := ha.awaited h
  obtain ⟨u, h6, h7⟩ := T.kin j K h2
  obtain ⟨r, h8, _, _, _, h9, _⟩ := h1.answer T.stepped T.sees (T.saw nofun)
  have h10 : os.awaits 11 t.args = some j := by
    obtain ⟨c, hc, hio, _⟩ := O.host.keeps
    rw [hc.awaitsAgree, hio, ← h9]
    rfl
  exact ⟨j, u, h6, S.Ledger.step_await (h8 ▸ T.stepped.step) h10 h6, h7.trans h3, h4, h5⟩

/-- **A step of a thread shows its exchanges**, and nothing is left unheard. -/
theorem Cast.Turn.heard (O : Z.Ok img os hw Q) (G : Z.Gives) (N : Z.Racked) (hf : Few s) (hc : Z.mem (γ k).ctx)
    (T : Z.Turn img os hw Q s e s' γ γ' k o μ ν t t') (hq : tr[n]? = some (s, e)) (ht : Z.Tells (γ k) x)
    (hk : Z.Keyed (γ k).ctx x (γ k).line.regs) :
    ∃ y, Z.Tells (γ' k) (x ++ y) ∧ Z.Keyed (γ' k).ctx (x ++ y) (γ' k).line.regs ∧
      (γ' k).kids = (γ k).kids ++ startsOf y ∧ (∀ e ∈ y, Z.Heard (tr.op img n) γ γ' s s' k e) ∧
        Z.Hears (tr.op img n) x y := by
  have hop : tr.op img n = (img.ann μ.t.rip).map (·.read μ.t) := by
    rw [S.Ledger.op_read hq T.stepped.step T.stepped.before T.stepped.how, T.sees]
    show Option.map _ (img.ann t.rip) = Option.map _ (img.ann t.rip)
    exact congrFun (congrArg _ (funext fun o => by cases o <;> rfl)) _
  rw [hop]
  rcases T.tale with ⟨v, hv, ha⟩ | ⟨h1, _, h2⟩
  · obtain ⟨y, h1, h2, hk⟩ := ht.dull N G hc hk hv
    obtain ⟨z, h3, h3', h4, h5, h6⟩ := Cast.Acts.heard (g := { γ k with line := v }) O G N hc ha h2 hk
    refine ⟨y ++ z, by rw [← List.append_assoc]; exact h3, by rw [← List.append_assoc]; exact h3',
      by rw [startsOf_append, starts_dull h1]; exact h4, fun e he => ?_,
      ⟨fun l h => (h6.frees l h).imp fun _ => List.mem_append_right _,
        fun d b w h => (h6.backs d b w h).imp fun _ h => ⟨h.1, h.2.1, List.mem_append_right _ h.2.2⟩,
        fun b n q r a z' h h0 => ?_⟩⟩
    · rcases List.mem_append.mp he with he | he
      · exact Cast.heard_dull (h1 e he)
      · have h7 := h5 e he
        cases e with
        | start c b =>
          cases b with
          | false => trivial
          | true =>
            have h7 : (γ' k).kids = (γ k).kids ++ [c] := h7
            rcases T.kids O hf with ⟨h8, _⟩ | ⟨c', j, u, h8, _, _, _, _, h9, h10, _, _, h11, _⟩
            · have := congrArg List.length (h8.symm.trans h7)
              rw [List.length_append] at this
              exact absurd this (Nat.ne_of_lt (Nat.lt_succ_self _))
            · cases List.append_cancel_left (h8.symm.trans h7)
              exact ⟨j, u, h9, h10, h11⟩
        | hand l c => exact ⟨h7.1, (Cast.Hand.hush N hc ht hv _).mp h7.2⟩
        | wait c => exact ⟨h7, T.waited O ha h7⟩
        | _ => exact h7
    · obtain ⟨v', t0, e, y', rfl, h7, h8⟩ := h6.makes b n q r a z' h h0
      exact ⟨v', t0, e, y ++ y', (List.append_assoc _ _ _).symm, by rw [← List.append_assoc]; exact h7, h8⟩
  · rw [h2]
    refine ⟨[], by rw [List.append_nil]; exact ht, by rw [List.append_nil]; exact hk, (List.append_nil _).symm,
      nofun, ?_⟩
    exact Cast.hears_mute (fun q hq => by cases h1.1.1.symm.trans hq)

end Gabbro.Core.Lang.M0a.OnS
