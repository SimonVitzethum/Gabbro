module

public import Core.Lang.M0a.Proofs.Refuted.Alone
public import Core.Trusted.Proofs.Memory.Order.Parts

/-
  Executions of machine B from a list of events: steps of the hardware and of outside parties around a few events of
  context `0`. Such a list is an execution of a text of one context as soon as the hardware admits each event and the
  events of context `0` follow the code.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.Axiomatic

variable {ds : List DeclLine} {ss : List Stmt} {es : List Ev} {hw : Hw} {d : Decl}

/-- The execution of a list of events. -/
abbrev listX (ds : List DeclLine) (es : List Ev) : Execution := Execution.ofList es (fun _ => 0) (durableIn ds)

/-- A created range lies outside the durable region, on whole pages and inside the address space. -/
def PagesFree (x : Execution) (hw : Hw) (base size : Nat) : Prop :=
  (∀ b n, x.durRegion = some (b, n) → base + size ≤ b ∨ b + n ≤ base) ∧
    0 < size ∧ base % hw.pageWords = 0 ∧ size % hw.pageWords = 0 ∧ base + size ≤ 2 ^ 64

/-- What the hardware `hw` and the declarations `d` ask of an event at `i`. Context `0` writes, shares and has its
    registers changed; outside parties create cells and queue writes. -/
def Eased (x : Execution) (hw : Hw) (d : Decl) (i : Nat) : Ev → Prop
  | .access _ e _ _ => e.ctx = 0 ∧ e.kind = .write ∧ e.order = .na ∧ e.rf = none ∧ e.part = {} ∧ e.base = none
  | .share c .. => c = 0
  | .glitch c .. => c = 0
  | .glitchPc c .. => c = 0
  | .spec c .. => c = 0
  | .undSet c _ _ v _ npc => c = 0 ∧ hw.noUndeclaredAccess = false ∧ v < 2 ^ 64 ∧ npc < 2 ^ 64
  | .undRead l v => hw.noUndeclaredAccess = false ∧ l < 2 ^ 64 ∧ v < 2 ^ 64
  | .aliasPage vp ps sz => hw.residentPrivate = false ∧ vp ≠ ps ∧ 0 < sz ∧ vp + sz ≤ 2 ^ 64 ∧ ps + sz ≤ 2 ^ 64
  | .copyOut l v => hw.residentPrivate = false ∧ l < 2 ^ 64 ∧ v < 2 ^ 64
  | .physObs l v => hw.noPhysicalObservation = false ∧ l < 2 ^ 64 ∧ v < 2 ^ 64
  | .restore => hw.noRestore = false
  | .fork => hw.noRestore = false
  | .hwFlip .. => hw.stableHw = false
  | .clockJump c t => ∃ s tl, hw.clock s (tl ++ [(c, t)]) < hw.clock s tl
  | .resetDev c => c = 0 ∧ hw.noPartialReset = false
  | .crashWarm => (hw.crashes = true ∨ hw.stableHw = false) ∧ hw.noPartialReset = false
  | .alloc c base size gen owner label kind _ dur ly shp =>
      d.outside c = true ∧ (kind = .data ∨ kind = .device) ∧ dur = 0 ∧ ly = rawLayout size ∧ shp = label ∧
        PagesFree x hw base size ∧ gen = ((x.cellsAt i base).elim 0 fun c => c.2.1 + 1) ∧ label = d.clearance c ∧
        owner = 0 ∧ c < 2 ^ 64 ∧ hw.OffPool base size
  | .allocFresh c base size gen owner label kind _ dur ly shp content =>
      d.outside c = true ∧ (kind = .data ∨ kind = .device) ∧ dur = 0 ∧ ly = rawLayout size ∧ shp = label ∧
        PagesFree x hw base size ∧ gen = ((x.cellsAt i base).elim 0 fun c => c.2.1 + 1) ∧ label = d.clearance c ∧
        owner = 0 ∧ c < 2 ^ 64 ∧ hw.zeroesFresh = false ∧ (∀ l, IsWord (content l)) ∧
        hw.OffPool base size
  | .devWrite _ e => d.outside e.ctx = true ∧ hw.confined e.ctx = false ∧ hw.dmaCoherent = false ∧ e.kind = .write ∧
      e.order = .rlx ∧ e.label = 0 ∧ e.part = {} ∧ e.base = none ∧ e.exch = none ∧ IsWord e.value
  | .drainDev l => hw.dmaCoherent = false ∧ ∃ w h e, newestDevWriteAt x.event l w i h e
  | .drainDevTo h e v => hw.dmaCoherent = false ∧ (∃ w, pendingDevWriteAt x.event e.loc w i h e) ∧ e.kind = .write ∧
      IsWord e.value ∧ hw.persistAtomic8 = true ∧ v = e.value
  | _ => False

/-- `P` holds of each event of the list with its number, counted from `n`. -/
def Every (P : Nat → Ev → Prop) : Nat → List Ev → Prop
  | _, [] => True
  | n, e :: es => P n e ∧ Every P (n + 1) es

theorem Every.at {P : Nat → Ev → Prop} : ∀ {es : List Ev} {n : Nat}, Every P n es → ∀ {i : Nat} {e : Ev},
    es[i]? = some e → P (n + i) e
  | _ :: _, _, h, 0, _, hi => Option.some.inj hi ▸ h.1
  | _ :: _, n, h, i + 1, _, hi => Nat.add_right_comm n 1 i ▸ h.2.at (i := i) hi

/-- The event creates a cell. -/
def creates : Ev → Bool
  | .alloc .. | .allocFresh .. => true
  | _ => false

/-- At most one event creates a cell. -/
def once : List Ev → Bool
  | [] => true
  | e :: es => if creates e then es.all fun e => !creates e else once es

theorem none_at (h : (es.all fun e => !creates e) = true) {k : Nat} {c : Ev} (hk : es[k]? = some c)
    (hc : creates c = true) : False := by
  have h2 := List.all_eq_true.mp h c (List.mem_of_getElem? hk)
  rw [hc] at h2
  cases h2

theorem once_event (h : once es = true) {i j : Nat} {a b : Ev} (hi : es[i]? = some a) (hj : es[j]? = some b)
    (ha : creates a = true) (hb : creates b = true) : i = j := by
  induction es generalizing i j with
  | nil => cases hi
  | cons e es ih =>
    unfold once at h
    by_cases he : creates e = true
    · rw [if_pos he] at h
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j => exact (none_at h hj hb).elim
      | succ i => exact (none_at h hi ha).elim
    · rw [if_neg he] at h
      cases i with
      | zero => exact (he (Option.some.inj hi ▸ ha)).elim
      | succ i =>
        cases j with
        | zero => exact (he (Option.some.inj hj ▸ hb)).elim
        | succ j => exact congrArg (· + 1) (ih h hi hj)

/-- The event is one of context `c` or a restart. -/
def mine (c : Ctx) : Ev → Bool
  | .crash | .crashWarm => true
  | e => e.ctx == c && !e.ofHw

theorem mine_iff {c : Ctx} {e : Ev} : mine c e = true ↔ (e.ctx = c ∧ e.ofHw = false) ∨ e = .crash ∨ e = .crashWarm := by
  constructor
  · intro h
    cases e
    case crash => exact .inr (.inl rfl)
    case crashWarm => exact .inr (.inr rfl)
    all_goals
      have h := Bool.and_eq_true_iff.mp h
      exact .inl ⟨beq_iff_eq.mp h.1, Bool.not_eq_eq_eq_not.mp h.2⟩
  · rintro (⟨h1, h2⟩ | rfl | rfl)
    · have h3 : (e.ctx == c && !e.ofHw) = true := by rw [h2, beq_iff_eq.mpr h1]; rfl
      cases e <;> first | rfl | exact h3
    · rfl
    · rfl

/-- The events of context `c` with their numbers, counted from `n`. -/
def own (c : Ctx) : Nat → List Ev → List (Nat × Ev)
  | _, [] => []
  | n, e :: es => match mine c e with
    | true => (n, e) :: own c (n + 1) es
    | false => own c (n + 1) es

theorem own_cons (c : Ctx) (n : Nat) (e : Ev) (es : List Ev) : own c n (e :: es) = match mine c e with
    | true => (n, e) :: own c (n + 1) es
    | false => own c (n + 1) es := rfl

theorem mem_own {c : Ctx} {p : Nat × Ev} : ∀ {es : List Ev} {n : Nat}, p ∈ own c n es ↔
    n ≤ p.1 ∧ es[p.1 - n]? = some p.2 ∧ mine c p.2 = true
  | [], n => ⟨fun h => (nomatch h), fun h => (nomatch h.2.1)⟩
  | e :: es, n => by
    have ih := mem_own (c := c) (p := p) (es := es) (n := n + 1)
    have step : n ≤ p.1 ∧ (e :: es)[p.1 - n]? = some p.2 ∧ mine c p.2 = true ↔
        (p = (n, e) ∧ mine c e = true) ∨ (n + 1 ≤ p.1 ∧ es[p.1 - (n + 1)]? = some p.2 ∧ mine c p.2 = true) := by
      constructor
      · rintro ⟨h1, h2, h3⟩
        rcases Nat.eq_or_lt_of_le h1 with h4 | h4
        · subst h4
          rw [Nat.sub_self] at h2
          cases Option.some.inj h2
          exact .inl ⟨rfl, h3⟩
        · refine .inr ⟨h4, ?_, h3⟩
          rw [show p.1 - n = (p.1 - (n + 1)) + 1 by omega] at h2
          exact h2
      · rintro (⟨rfl, h3⟩ | ⟨h1, h2, h3⟩)
        · exact ⟨Nat.le_refl _, by rw [Nat.sub_self]; rfl, h3⟩
        · refine ⟨Nat.le_of_succ_le h1, ?_, h3⟩
          rw [show p.1 - n = (p.1 - (n + 1)) + 1 by omega]
          exact h2
    rw [step, ← ih]
    cases hm : mine c e with
    | true =>
      rw [show own c n (e :: es) = (n, e) :: own c (n + 1) es by rw [own_cons, hm], List.mem_cons]
      exact ⟨fun h => h.imp (fun h => ⟨h, rfl⟩) id, fun h => h.imp (fun h => h.1) id⟩
    | false =>
      rw [show own c n (e :: es) = own c (n + 1) es by rw [own_cons, hm]]
      exact ⟨.inr, fun h => h.elim (fun h => (nomatch h.2)) id⟩

theorem own_sorted {c : Ctx} : ∀ {es : List Ev} {n : Nat}, (own c n es).Pairwise fun p q => p.1 < q.1
  | [], _ => .nil
  | e :: es, n => by
    unfold own
    split
    · exact .cons (fun p hp => (mem_own.mp hp).1) own_sorted
    · exact own_sorted

theorem listX_wf : (listX ds es).WellFormed := list_wellFormed _ _

/-- Restarts and the events of one context are ordered as they are listed. -/
theorem own_events (c : Ctx) : (listX ds es).EventsOf c (own c 0 es) := by
  have at_ : ∀ {p}, p ∈ own c 0 es → es[p.1]? = some p.2 ∧ mine c p.2 = true := fun h => (mem_own.mp h).2
  refine ⟨fun i e hi hm => mem_own.mpr ⟨Nat.zero_le _, hi, mine_iff.mpr hm⟩,
    fun p hp => ⟨(at_ hp).1, mine_iff.mp (at_ hp).2⟩, own_sorted.imp_of_mem fun {p q} hp hq h => ?_⟩
  obtain ⟨h1, h2⟩ := at_ hp
  obtain ⟨h3, h4⟩ := at_ hq
  rcases mine_iff.mp h2 with h2 | h2
  · rcases mine_iff.mp h4 with h4 | h4
    · exact .po ⟨h, _, _, h1, h3, h2.1.trans h4.1.symm, h2.2, h4.2⟩
    · exact listX_wf.crashIn _ _ (h4.imp (fun h => h3.trans (congrArg some h)) fun h => h3.trans (congrArg some h)) h
  · exact listX_wf.crashOut _ _ (h2.imp (fun h => h1.trans (congrArg some h)) fun h => h1.trans (congrArg some h))
      ⟨_, h3⟩ h

section played
variable {code : Code} (hx : Every (Eased (listX ds es) hw d) 0 es)
include hx

theorem Eased.at {i : Nat} {e : Ev} (hi : (listX ds es).event i = some e) : Eased (listX ds es) hw d i e :=
  Nat.zero_add i ▸ hx.at hi

/-- What an access of the list is. -/
theorem Eased.write {i : Nat} {h : Handle} {e : Ref.Event} {a : Option Nat} {t : Nat}
    (hi : (listX ds es).event i = some (.access h e a t)) :
    e.ctx = 0 ∧ e.kind = .write ∧ e.order = .na ∧ e.rf = none ∧ e.part = {} ∧ e.base = none := Eased.at hx hi

theorem Eased.noSc (outside : Ctx → Bool) (h0 : outside 0 = false) (i : Nat) :
    ¬ (listX ds es).IsScOrOutside outside i := by
  rintro (⟨_, _, _, _, hi, h1⟩ | ⟨_, _, _, _, hi, _, h1⟩)
  · rw [(Eased.write hx hi).2.2.1] at h1
    cases h1
  · rw [(Eased.write hx hi).1, h0] at h1
    cases h1

theorem Eased.created {a b s g o l p : Nat} {k : CellKind} (h : (listX ds es).Created a b s g o l k p) :
    PagesFree (listX ds es) hw b s ∧ ∃ e, es[a]? = some e ∧ creates e = true := by
  rcases h with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩
  · exact ⟨(Eased.at hx h).2.2.2.2.2.1, _, h, rfl⟩
  · exact ⟨(Eased.at hx h).2.2.2.2.2.1, _, h, rfl⟩

theorem Eased.runtime (ho : once es = true) : Runtime (listX ds es) := by
  have sc := fun i h => Eased.noSc hx (fun _ => false) rfl i (.inl h)
  refine ⟨⟨fun a b s g o l k p hc => ?_, fun a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 hne => ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨⟨-, h1, -, -, h2⟩, -⟩ := Eased.created hx hc
    exact ⟨h1, h2⟩
  · obtain ⟨-, _, h3, h4⟩ := Eased.created hx h1
    obtain ⟨-, _, h5, h6⟩ := Eased.created hx h2
    exact (hne (once_event ho h3 h5 h4 h6)).elim
  · intro a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hne h1 h2
    exact hne (once_event ho h1 h2 rfl rfl)
  · intro j h e a d i hj h1
    rw [(Eased.write hx hj).2.2.2.1] at h1
    cases h1
  · intro j h e a d w hj h1
    rw [(Eased.write hx hj).2.2.2.1] at h1
    cases h1
  · exact fun i j c c' l r r' hi => (Eased.at hx hi).elim
  · intro j h e a d hj h1
    exact absurd (Eased.write hx hj).2.1 h1
  · intro k i hk hi hne
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp ((listX_wf.domain i).mpr hi)
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact .inl (listX_wf.crashIn k i hk h)
    · exact .inr (listX_wf.crashOut k i hk ⟨e, he⟩ h)
  · exact fun i j c c' l hi => (Eased.at hx hi).elim
  · exact fun w₁ w₂ a₂ c₁ c₂ l r₂ hi => (Eased.at hx hi).elim
  · refine ⟨fun i j => i < j, Nat.lt_irrefl, fun _ _ _ => Nat.lt_trans, fun i j hs => (sc i hs).elim,
      fun i j hs => (sc i hs).elim, ?_, ?_⟩
    · exact fun j h e a d w v hj h1 => (sc j ⟨_, _, _, _, hj, h1⟩).elim
    · exact fun j h e a d v hj h1 => (sc j ⟨_, _, _, _, hj, h1⟩).elim
  · intro i j h₁ e₁ a₁ d₁ h₂ e₂ a₂ d₂ hi _ h1
    rw [(Eased.write hx hi).2.1] at h1
    cases h1
  · exact fun j c c' hj => (Eased.at hx hj).elim
  · exact fun a c l r hj => (Eased.at hx hj).elim
  · exact fun w₁ w₂ c l hi => (Eased.at hx hi).elim
  · exact partsInLine_whole fun _ _ _ _ _ hj => (Eased.write hx hj).2.2.2.2
  · refine fun k _ => ⟨_, fun l => .inr ⟨rfl, fun _ _ _ ⟨_, _, _, h, _⟩ => (Eased.at hx h).elim⟩,
      fun j e l r p hj ht _ _ => ?_⟩
    cases e with
    | access =>
      obtain ⟨-, h1, -, h2, h3, h4⟩ := Eased.write hx hj
      obtain ⟨-, ⟨h5, -, h6⟩ | ⟨h5, -, h6⟩⟩ := ht
      · exact absurd (h5.trans h2) (h6 h1)
      · exact absurd (h5.trans h4) (h6 (.inr h3))
    | ctEq => exact (Eased.at hx hj).elim
    | crypto => exact (Eased.at hx hj).elim
    | _ => exact ht.elim

/-- A context that is no party of the outside and not `0` only starts again. -/
theorem Eased.idle {c : Ctx} (hc : c ≠ 0) (ho : d.outside c = false) : ∀ p ∈ own c 0 es, p.2 = .crashWarm := by
  intro p hp
  obtain ⟨-, h1, h2⟩ := mem_own.mp hp
  have h3 := Eased.at hx (i := p.1) h1
  rcases mine_iff.mp h2 with ⟨h4, h5⟩ | h2 | h2
  · generalize p.2 = e at h1 h3 h4 h5
    cases e
    all_goals first
      | exact Bool.noConfusion h5
      | exact h3.elim
      | exact (hc (h4.symm.trans h3)).elim
      | exact (hc (h4.symm.trans h3.1)).elim
      | exact Bool.noConfusion (h3.1.symm.trans ((congrArg d.outside h4).trans ho))
  · rw [h2] at h3
    exact h3.elim
  · exact h2

end played

theorem idle_thread {x : Execution} {code : Code} {c : Ctx} (hf : ∀ i, x.free i = none) : ∀ {evs : List (Nat × Ev)}
    {t : TCtl}, (∀ p ∈ evs, p.2 = .crashWarm) → Thread x code hw c t evs
  | [], _, _ => .done _
  | (i, e) :: evs, t, h => by
    cases h _ (.head _)
    exact .crashWarm ⟨.inr rfl, fun f h => by rw [hf] at h; cases h⟩ (idle_thread hf fun p hp => h p (.tail _ hp))

/-- **Such a list is an execution of machine B** of a text of one context, as soon as the events of context `0` follow
    its code. -/
theorem played (S : Solo ds ss) (hx : Every (Eased (listX ds es) hw (stage.decl (refText ds ss))) 0 es)
    (ho : once es = true) (ht : Thread (listX ds es) (stage.code (refText ds ss)) hw 0
      (TCtl.init (stage.code (refText ds ss)) 0) (own 0 0 es)) : stage.execsB (refText ds ss) hw (listX ds es) := by
  have at_ := fun {i e} (h : (listX ds es).event i = some e) => Eased.at hx h
  refine ⟨?_, S.durable.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [S.dom]
    refine ⟨rfl, rfl, listX_wf, rfl, Eased.runtime hx ho, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · exact fun i l v hi => (at_ hi).elim
    · exact fun i l v hi => at_ hi
    · exact fun i l v hi => (at_ hi).elim
    · intro i c pc r v h npc hi
      obtain ⟨rfl, h1, h2⟩ := at_ hi
      exact ⟨h1, S.inside, h2⟩
    · exact fun i c r v hi => (at_ hi).elim
    · exact fun i vp ps sz hi => at_ hi
    · exact fun i l v hi => at_ hi
    · exact fun i l v hi => at_ hi
    · exact fun i c pc nxt hi => (at_ hi).elim
    · exact fun i hi => at_ hi
    · exact fun i hi => at_ hi
    · exact fun i k v hi => .inl (at_ hi)
    · exact fun i hi => (at_ hi).elim
    · exact fun i hi => at_ hi
    · have sc := Eased.noSc hx _ S.inside
      exact fun _ => ⟨fun i j => i < j, Nat.lt_irrefl, fun _ _ _ => Nat.lt_trans, fun i j hs => (sc i hs).elim,
        fun i j hs => (sc i hs).elim, fun j h e a d w v hj h1 => (sc j (.inl ⟨_, _, _, _, hj, h1⟩)).elim,
        fun j h e a d v hj h1 => (sc j (.inl ⟨_, _, _, _, hj, h1⟩)).elim⟩
    · exact fun i cell w hi => (at_ hi).elim
    · exact fun i l hi => (at_ hi).elim
    · exact fun i c d hi => at_ hi
    · exact fun i d hi => (at_ hi).2
    · exact fun i l hi => at_ hi
    · intro i h e v hi
      obtain ⟨h1, h2, h3, h4, h5, rfl⟩ := at_ hi
      exact ⟨h1, h2, h3, h4, h4, fun _ => rfl, fun h => by rw [h5] at h; cases h⟩
    · intro i h e hi
      obtain ⟨-, -, h1, -, -, -, -, -, -, h2⟩ := at_ hi
      exact ⟨h1, h2⟩
    · intro c
      have silent : ∀ {j c₀ hs shp}, (listX ds es).event j ≠ some (.preempt c₀ c hs shp) := fun hj => (at_ hj).elim
      refine ⟨_, own_events c, fun hc => ⟨?_, fun h0 p hp hn => ?_, fun j _ _ _ hj => absurd hj silent,
        fun j _ _ _ hj => absurd hj silent⟩, fun hc p hp => ?_⟩
      · by_cases h0 : c = 0
        · subst h0
          exact ht
        · exact idle_thread (fun _ => rfl) (Eased.idle hx h0 hc)
      · exact absurd (Eased.idle hx h0 hc p hp) hn.2
      · obtain ⟨-, h1, h2⟩ := mem_own.mp hp
        have h3 := at_ (i := p.1) h1
        have h0 : c ≠ 0 := fun h => by rw [h, S.inside] at hc; cases hc
        rcases mine_iff.mp h2 with ⟨h4, h5⟩ | h2 | h2
        · generalize p.2 = e at h1 h3 h4 h5
          cases e
          case devWrite h e =>
            obtain ⟨-, h6, h7, h8, h9, h10, h11, h12, h13, -⟩ := h3
            refine .inr (.inr (.inl ⟨_, _, rfl, h8, h7, h9, h10, h11, ⟨h12, h13⟩, fun h => ?_⟩))
            rw [show e.ctx = c from h4] at h6
            rw [h6] at h
            cases h
          case alloc =>
            obtain ⟨-, h6, rfl, rfl, rfl, ⟨h7, h8, h9, h10, h11⟩, h12, h13, h14, h15, h16⟩ := h3
            cases h4
            exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, h6, rfl, h7, h16, h8, h9, h10, h11, h12, h13,
              h14, h15⟩)))))
          case allocFresh =>
            obtain ⟨-, h6, rfl, rfl, rfl, ⟨h7, h8, h9, h10, h11⟩, h12, h13, h14, h15, h16, h17, h18⟩ := h3
            cases h4
            exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, _, h6, rfl, h16, h15, h18, h7, h17, h8,
              h9, h10,
              h11, h12, h13, h14⟩))))))
          all_goals first
            | exact Bool.noConfusion h5
            | exact h3.elim
            | exact (h0 (h4.symm.trans h3)).elim
            | exact (h0 (h4.symm.trans h3.1)).elim
        · rw [h2] at h3
          exact h3.elim
        · exact .inr (.inr (.inr (.inr (.inl h2))))
  · exact fun i c m hi => (at_ hi).elim
  · exact fun _ i c m hi => (at_ hi).elim
  · intro i h e' a d hi h1
    rw [(Eased.write hx hi).1, S.inside] at h1
    cases h1
  · exact fun i l v hi => (at_ hi).elim
  · intro i c base size gen owner label kind purpose dur ly shp hi _
    obtain ⟨-, -, -, -, -, -, -, h1, h2, -⟩ := at_ hi
    exact ⟨h1, h2.trans (congrFun S.dom c).symm⟩
  · intro i c base size gen owner label kind purpose dur ly shp content hi _
    obtain ⟨-, -, -, -, -, -, -, h1, h2, -, h3, -⟩ := at_ hi
    exact ⟨h1, h2.trans (congrFun S.dom c).symm, h3⟩
  · exact fun i c d h a shp hi => (at_ hi).elim
  · intro i c d h shp hi h1
    rw [show c = 0 from at_ hi, S.inside] at h1
    cases h1

end Gabbro.Core.Lang.M0a
