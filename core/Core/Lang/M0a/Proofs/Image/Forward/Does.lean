module

public import Core.Lang.M0a.Proofs.Image.Forward.Events

/-
  Machine A does an instruction line: it is before the next line, and what it shows is the deed of the line. The
  registers of A agree with those of the lines only where the text wrote them (`Same`); a line reads no others.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Forward

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

variable {L : List M0a.Cell} {R S R' : Regs} {a : Atom} {ev : List Exchange}

/-- Handles written do not matter for the numbers. -/
theorem Same.skip (h : Same L R S) (g : Nat) : Same ((true, g) :: L) R S :=
  ⟨h.arr, h.msg, fun r hr => h.num r ((List.mem_cons.mp hr).resolve_left nofun), h.mine, h.key,
    h.given⟩

/-- A line does the same in both, and writes the same. -/
theorem same_does (hd : a.Does R ev S) (h : Same L R R') (hg : a.gets ⊆ L) :
    ∃ S', a.Does R' ev S' ∧ Same (a.puts ++ L) S S' := by
  cases hd with
  | @more _ _ x on hx =>
    cases hx with
    | @started s c d =>
      rw [h.num c (hg (.head _))]
      exact ⟨_, .more .started, h.set _ _⟩
    | @notStarted s c d =>
      rw [h.num c (hg (.head _))]
      exact ⟨_, .more .notStarted, h.set _ _⟩
    | @join c =>
      rw [h.num c (hg (.head _))]
      exact ⟨_, .more .join, h⟩
    | mark => exact ⟨_, .more .mark, h⟩
    | require => exact ⟨_, .more .require, h⟩
    | lock h1 h2 h3 =>
      exact ⟨_, .more (.lock (h.mine ▸ h1) (h.mine ▸ h2) ⟨h3.1.trans (congrFun h.key _), h3.2⟩), h.took _ _ _⟩
    | unlock h1 h2 => exact ⟨_, .more (.unlock (h.mine ▸ h1) (h.leaves h2)), h.gave _ _⟩
    | @placed l s w h1 h2 h3 h4 =>
      rw [h.num w (hg (.head _))] at h2
      exact ⟨_, .more (.placed h1 h2 (h.mine ▸ h3) (h.key ▸ h4)), (((h.setArr l _).keyed l true).skip l).set s 1⟩
    | @notPlaced l s w h1 h2 h3 h4 =>
      rw [h.num w (hg (.head _))] at h2
      exact ⟨_, .more (.notPlaced h1 h2 (h.mine ▸ h3) (h.key ▸ h4)), ((h.setArr l _).skip l).set s 0⟩
    | @share l c h1 =>
      rw [h.num c (hg (.head _))]
      exact ⟨_, .more (.share (h.key ▸ h1)), h⟩
    | @pick l i h1 h2 h3 =>
      rw [h.num i (hg (.head _)), h.given] at h1
      exact ⟨_, .more (.pick h1 (h.key ▸ h2) (h.arr ▸ h3)), (h.keyed l true).skip l⟩
    | @give l c h1 h2 h3 =>
      exact ⟨_, .more (.give (h.key ▸ h1) (h.mine ▸ h2) (h.arr ▸ h3)), h.back l⟩
  | @load x g i w ws h1 h2 =>
    have hi := h.num i (hg (.head _))
    exact ⟨_, .load (by rw [← h.arr]; exact h1) (by rw [← hi]; exact h2), h.set _ _⟩
  | @store g i w ws h1 h2 =>
    have hi := h.num i (hg (.head _))
    have hw := h.num w (hg (.tail _ (.head _)))
    refine ⟨_, .store (by rw [← h.arr]; exact h1) (by rw [← hi]; exact h2), ?_⟩
    rw [hi, hw]
    exact h.setArr _ _
  | @granted g s w h1 =>
    have hw := h.num w (hg (.head _))
    rw [hw] at h1 ⊢
    exact ⟨_, .granted h1, ((h.setArr _ _).skip g).set _ _⟩
  | @refused g s w h1 =>
    have hw := h.num w (hg (.head _))
    rw [hw] at h1 ⊢
    exact ⟨_, .refused h1, ((h.setArr _ _).skip g).set _ _⟩
  | free h1 => exact ⟨_, .free (by rw [← h.arr]; exact h1), h.setArr _ _⟩
  | @send z w c h1 =>
    have hz := h.num z (hg (.head _))
    have hw := h.num w (hg (.tail _ (.head _)))
    rw [hw]
    exact ⟨_, .send (by rw [← hz]; exact h1), h⟩
  | @ask z =>
    rw [h.num z (hg (.head _))]
    exact ⟨_, .ask, h⟩
  | @take m p w h1 =>
    rw [h.num p (hg (.head _))]
    exact ⟨_, .take h1, h.setMsg _ _⟩
  | @present g m =>
    rw [h.msg]
    exact ⟨_, .present, h.set _ _⟩
  | @payload x m =>
    rw [h.msg]
    exact ⟨_, .payload, h.set _ _⟩
  | @assert r h1 => exact ⟨_, .assert (by rw [← h.num r (hg (.head _))]; exact h1), h⟩

theorem same_breaks (hb : a.Breaks R) (h : Same L R R') (hg : a.gets ⊆ L) : a.Breaks R' := by
  cases a with
  | load x g i | store g i w =>
    intro ws hw
    rw [← h.num i (hg (.head _))]
    exact hb ws (by rw [h.arr]; exact hw)
  | allocS g s w => exact (h.num w (hg (.head _))).symm.trans hb
  | free g => exact (congrFun h.arr g).symm.trans hb
  | send z w c => exact fun hc => hb ((h.num z (hg (.head _))).trans hc)
  | more x on =>
    rcases Extra.on_cases on with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩
      | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
    · exact hb
    · exact hb
    · exact hb
    · show _ ∨ _
      rw [← h.mine]
      exact hb
    · exact hb.imp (congrFun h.mine _).symm.trans fun h1 w h2 => h1 w (h.symm.leaves h2)
    · exact (congrFun h.key _).symm.trans hb
    · show R'.given[R'.num _]? ≠ some _ ∨ R'.key _ = true ∨ ∃ b, R'.arr b ≠ none
      rw [← h.num _ (hg (.head _)), ← h.given, ← h.key, ← h.arr]
      exact hb
    · show R'.key _ = false ∨ R'.mine _ ≠ none ∨ R'.arr _ ≠ none
      rw [← h.key, ← h.mine, ← h.arr]
      exact hb
    · show _ ∨ _ ∨ _ ∨ _ ∨ R'.num _ ≠ 1 ∨ R'.mine _ = none ∨ R'.key _ = true
      rw [← h.num _ (hg (.head _)), ← h.mine, ← h.key]
      exact hb
  | assert r => exact (h.num r (hg (.head _))).symm.trans hb
  | _ => exact hb

variable {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {x v : CSys} {i : Instr}
  {y : Option Step} {e : Option CEv} {B : Nat → Nat} {L' : List (Nat × Nat)} {k : KCode} {K : List KCode}
  {me : Ctx} {mo : Crowd}

/-- A register a thin form gets is one it reads. -/
theorem extra_reads {x : Extra} (on : x.on = true) {r : Nat} (hr : (false, r) ∈ x.gets) :
    r ∈ (Atom.more x on).reads := by
  rcases Extra.on_cases on with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩
      | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
    simp only [Extra.gets, List.mem_cons, Prod.mk.injEq, true_and, Bool.false_eq_true, false_and, List.not_mem_nil,
      or_false, reduceCtorEq] at hr <;>
    simp only [Atom.reads, Extra.reads, List.mem_cons, List.not_mem_nil, or_false] <;>
    first | exact hr | exact .inr hr

/-- What comes of an instruction line, whatever the rooms are. -/
structure Next' (code : Code) (decl : Decl) (hw : Hw) (ρ : Nat → Reg) (t : Reg) (W : List Nat) (R' : Regs) (a : Atom)
    (k : KCode) (K : List KCode) (x : CSys) (i : Instr) (y : Option Step) (S : Regs) (v : CSys)
    (me : Ctx := 0) (mo : Crowd := .alone) (M : Nat := 0) : Prop where
  instr : i = a.instr ρ
  does : a.Does R' (shown x.ref (x.ctl me) y i me) S
  line : ∀ B L', Line code decl hw ρ t W ⟨S, B, L', k, K, false⟩ v me mo M
  reads : ∀ r, (false, r) ∈ a.gets → (x.ctl me).reg (ρ r) = R'.num r

/-- An instruction line of context `me`, one of many or alone. -/
theorem next_line {M : Nat} (hc : Calm decl hw) (hn : Names ρ t W)
    (h : Line code decl hw ρ t W ⟨R', B, L', .atom a k, K, false⟩ x me mo M)
    (hd : Did code hw x i y e v me) (hs : a ≠ .stop) (hb : ¬ a.Breaks R')
    (hy : i = a.instr ρ → ¬ Waits y) (hme : decl.outside me = false) (hf' : ∀ R, R.arr = R'.arr → R.mine = R'.mine →
      R.key = R'.key →
      (∀ r, (false, r) ∈ a.gets → R.num r = R'.num r) → a.Fit decl mo me R ∧ (mo = .many → InHand M me a R))
    (hp : mo = .alone → a.Plain) :
    ∃ S, Next' code decl hw ρ t W R' a k K x i y S v me mo M := by
  obtain ⟨_, hl, R, L, hcar, hcov, hsame, hf⟩ := h
  dsimp only at hl hsame hf
  obtain ⟨h1, h2, h3⟩ := hl.atom
  have hi : i = a.instr ρ := Option.some.inj (hd.instr.symm.trans h1)
  subst hi
  obtain ⟨hfit, hin⟩ := hf' R hsame.arr hsame.mine hsame.key fun r hr => hsame.num r (hf.1.1 hr)
  have ha := hd.acts' (hy rfl)
  rcases did hc hn hs h2 hcar ha (hf := hfit) (hb0 := fun hq => (hcov (by
    cases mo with
    | alone => exact absurd (hp rfl) hq
    | many => rfl)).bare) with
    ⟨S, h4, h5, h6⟩ | h4
  · obtain ⟨S', h7, h8⟩ := same_does h4 hsame hf.1.1
    refine ⟨S', rfl, h7, fun B L' => ⟨rfl, by rw [h6]; exact h3, S, _, h5, fun hm =>
      did_covers hc hn h2 hcar (hcov hm) (hin hm) h4 ha hfit, h8, hf.1.2, fun m hm =>
      (hf.2 m hm).mono (List.subset_append_right _ _)⟩, fun r hr => ?_⟩
    refine (hcar.num r (h2 r (List.mem_append_right _ ?_))).trans (hsame.num r (hf.1.1 hr))
    cases a with
    | more x on => exact extra_reads on hr
    | load x g j | store g j w | allocS g s w | free g | send z w c | ask z | take m p | assert j =>
      simp only [Atom.gets, List.mem_cons, Prod.mk.injEq, true_and, Bool.false_eq_true, false_and, List.not_mem_nil,
        or_false, reduceCtorEq] at hr <;>
      simp only [Atom.reads, List.mem_cons, List.not_mem_nil, or_false] <;>
      first | exact hr | exact .inr hr | (rcases hr with hr | hr <;> [exact .inr (.inl hr); exact .inr (.inr hr)])
    | present | payload | stop => cases hr
  · exact absurd (same_breaks h4 hsame hf.1.1) hb

theorem line_next (hc : Calm decl hw) (hn : Names ρ t W)
    (h : Line code decl hw ρ t W ⟨R', B, L', .atom a k, K, false⟩ x)
    (hd : Did code hw x i y e v) (hs : a ≠ .stop) (hb : ¬ a.Breaks R')
    (hpl : a.Plain := by exact trivial) :
    ∃ S, Next' code decl hw ρ t W R' a k K x i y S v :=
  next_line hc hn h hd hs hb (fun hi => by subst hi; exact hd.awake hpl) hc.main
    (fun _ _ _ _ _ => ⟨.off hpl, nofun⟩) fun _ => hpl

/-- After the event `e` the program is before the next line, and `d` is what it showed. -/
structure Moved (code : Code) (decl : Decl) (hw : Hw) (ρ : Nat → Reg) (t : Reg) (W : List Nat) (u : Mid) (x : CSys)
    (e : Option CEv) (d : Option Deed) (u' : Mid) (v : CSys) : Prop where
  step : u.Step d u'
  over : u'.over = false
  tells : Tells decl (CEv.emit e) (lineOf d)
  line : Line code decl hw ρ t W u' v
  past : ∀ {A : Tale}, A.Of x.ref → (∀ q, d = some (.ask q) → q ∉ A.asked) → (A.after (exOf d)).Of v.ref

/-- Every instruction line but a request for memory, a look and a `stop`. -/
theorem line_did (hc : Calm decl hw) (hn : Names ρ t W) (h : Line code decl hw ρ t W ⟨R', B, L', .atom a k, K, false⟩ x)
    (hd : Did code hw x i y e v) (hs : a ≠ .stop) (hb : ¬ a.Breaks R') (h1 : ∀ g s w, a ≠ .allocS g s w)
    (h2 : ∀ m p, a ≠ .take m p) (hpl : a.Plain) : ∃ d u', Moved code decl hw ρ t W ⟨R', B, L', .atom a k, K, false⟩ x e
        d u' v ∧
      (∀ b n, d ≠ some (.room b n)) ∧ (∀ q w, d ≠ some (.look q w)) ∧
      ((∀ c q, Step.ask c q ∉ CEv.emit e) ∨ ∃ z, a = .ask z ∧ ∀ c q, Step.ask c q ∈ CEv.emit e → q = R'.num z) := by
  obtain ⟨S, hi, hdo, hl, hr⟩ := line_next hc hn h hd hs hb hpl
  subst hi
  have ht := fun {l} => hd.tells (l := l) hc.main
  have hq := hd.asks
  obtain ⟨d', tl, rd, g1, g2, _⟩ := hd.acts
  generalize v.ctl 0 = m at g1
  have still : ∀ {z : Step}, aExchangesAll [z] = [] → aMarkList z = [] → Tells decl [z] [] :=
    fun h1 h2 => tells_none hc.main h1 (.inr (.inr h2))
  cases a with
  | allocS g s w => exact absurd rfl (h1 g s w)
  | take m p => exact absurd rfl (h2 m p)
  | stop => exact absurd rfl hs
  | load z g j =>
    cases g1
    cases hdo with
    | load h3 h4 =>
      exact ⟨none, _, ⟨.load h3 h4, rfl, ht (still rfl rfl), hl _ _, fun h _ => h.same (by rw [g2]; rfl)
        (by rw [g2]; rfl)⟩, nofun, nofun, .inl (hq nofun)⟩
  | store g j w =>
    cases g1
    cases hdo with
    | store h3 h4 =>
      exact ⟨none, _, ⟨.store h3 h4, rfl, ht (still rfl rfl), hl _ _, fun h _ => h.same (by rw [g2]; rfl)
        (by rw [g2]; rfl)⟩, nofun, nofun, .inl (hq nofun)⟩
  | free g =>
    cases g1
    cases hdo with
    | free h3 =>
      exact ⟨some _, _, ⟨.drop h3, rfl, ht (.of says_drop), hl _ _, fun h _ => h.same (by rw [g2]; rfl)
        (by rw [g2]; rfl)⟩, nofun, nofun, .inl (hq nofun)⟩
  | send z w c =>
    cases g1
    have hz := hr z (.head _)
    have hw' := hr w (.tail _ (.head _))
    have hzc : R'.num z = c := Classical.not_not.mp hb
    generalize hsh : shown _ _ _ _ = sh at hdo
    cases hdo
    refine ⟨some _, _, ⟨.send hzc, rfl, ht (.of ?_), hl _ _, fun h _ => h.same (by rw [g2]; rfl) (by rw [g2]; rfl)⟩,
      nofun, nofun, .inl (hq nofun)⟩
    show Says [Step.send 0 ⟨(x.ctl 0).reg (ρ z), _, (x.ctl 0).reg (ρ w)⟩ c false none] _
    rw [hz, hw', hzc]
    exact says_send
  | ask z =>
    cases g1
    have hz := hr z (.head _)
    generalize hsh : shown _ _ _ _ = sh at hdo
    cases hdo
    refine ⟨some _, _, ⟨.ask, rfl, ht (.of ?_), hl _ _,
      fun h h' => h.ask (h' _ rfl) (by rw [g2]; rfl) (by rw [g2, ← hz]; rfl)⟩, nofun, nofun, .inr ⟨z, rfl,
        fun c q hm => ?_⟩⟩
    · show Says [Step.ask 0 ((x.ctl 0).reg (ρ z))] _
      rw [hz]
      exact says_ask
    · by_contra hne
      refine hd.asks (fun c' q' he => ?_) c q hm
      obtain ⟨b, d, cell, w, rd', he'⟩ := hd.event
      rw [he'] at hm
      rcases List.mem_append.mp hm with hm | hm
      · injection List.mem_singleton.mp hm with _ hm
        exact hne (hm.trans hz)
      · rcases List.mem_cons.mp hm with hm | hm
        · cases hm
        · cases List.mem_singleton.mp hm
  | present g m' =>
    cases g1
    cases hdo
    exact ⟨none, _, ⟨.present, rfl, ht .nil, hl _ _, fun h _ => h.same (by rw [g2]; rfl) (by rw [g2]; rfl)⟩, nofun,
      nofun, .inl (hq nofun)⟩
  | payload z m' =>
    cases g1
    cases hdo
    exact ⟨none, _, ⟨.payload, rfl, ht .nil, hl _ _, fun h _ => h.same (by rw [g2]; rfl) (by rw [g2]; rfl)⟩, nofun,
      nofun, .inl (hq nofun)⟩
  | more x on => exact hpl.elim
  | assert r =>
    cases g1
    have hz := hr r (.head _)
    cases hdo with
    | assert h3 =>
      refine ⟨some _, _, ⟨.held h3, rfl, ht (.of ?_), hl _ _, fun h _ => h.same (by rw [g2]; rfl) (by rw [g2]; rfl)⟩,
        nofun, nofun, .inl (hq nofun)⟩
      show Says [Step.clause 0 (decide ((x.ctl 0).reg (ρ r) ≠ 0))] _
      rw [hz, decide_eq_true h3]
      exact says_one rfl rfl rfl (fun _ _ => rfl) rfl

/-- A request for memory: refused, or granted, and then the lines may have the room at any place. -/
theorem alloc_did {g s w : Nat} (hc : Calm decl hw) (hn : Names ρ t W)
    (h : Line code decl hw ρ t W ⟨R', B, L', .atom (.allocS g s w) k, K, false⟩ x)
    (hd : Did code hw x i y e v) (hb : R'.num w ≠ 0) :
      (v.ref.received = x.ref.received ∧ v.ref.askedBy = x.ref.askedBy) ∧
      (∀ c q, Step.ask c q ∉ CEv.emit e) ∧
      ((∃ u', Moved code decl hw ρ t W ⟨R', B, L', .atom (.allocS g s w) k, K, false⟩ x e
          (some (.noRoom (R'.num w))) u' v) ∨
        ∀ b, Tells decl (CEv.emit e) [some (.room b (R'.num w))] ∧ Line code decl hw ρ t W
          ⟨(R'.setArr g (some (List.replicate (R'.num w) 0))).set s 1, upd B g b, (b, R'.num w) :: L',
            k, K, false⟩ v) := by
  obtain ⟨S, hi, hdo, hl, hr⟩ := line_next hc hn h hd nofun hb
  subst hi
  have ht := fun {l} => hd.tells (l := l) hc.main
  have hq := hd.asks
  obtain ⟨d', tl, rd, g1, g2, _⟩ := hd.acts
  have hw' := hr w (.head _)
  generalize v.ctl 0 = m at g1
  cases g1 with
  | allocSFresh =>
    have hz : hw.zeroesFresh = false := by assumption
    rw [hc.zeroes] at hz
    cases hz
  | allocSFail =>
    replace hdo : Atom.Does R' (.allocS g s w) [.room ((x.ctl 0).reg (ρ w)) false] S := hdo
    rw [hw'] at hdo
    cases hdo with
    | refused h3 =>
      exact ⟨⟨by rw [g2]; rfl, by rw [g2]; rfl⟩, hq nofun, .inl ⟨_, .noRoom h3, rfl, ht (.of (says_one rfl rfl rfl
        (fun _ _ => rfl) rfl)),
        hl _ _, fun h _ => h.same (by rw [g2]; rfl) (by rw [g2]; rfl)⟩⟩
  | allocS _ _ _ _ _ _ _ _ base =>
    replace hdo : Atom.Does R' (.allocS g s w) [.room ((x.ctl 0).reg (ρ w)) true] S := hdo
    rw [hw'] at hdo
    cases hdo with
    | granted h3 =>
      refine ⟨⟨by rw [g2]; rfl, by rw [g2]; rfl⟩, hq nofun, .inr fun b => ⟨ht (.of ?_), hl _ _⟩⟩
      have := says_room (b := base) (n := R'.num w) (d := d') (sh := joinLabel ((x.ctl 0).lab (ρ w))
        ((x.ctl 0).atJoin code).ctlLab)
      show Says [Step.alloc 0 base ((x.ctl 0).reg (ρ w)) 0 (kindOf 0) 0 d' (fun _ => some (0, 1)) false _] _
      rw [hw']
      exact ⟨this.ex, this.marks, this.other, this.asks, this.sound⟩

/-- A look: it finds the newest answer that arrived, unless its question is open. -/
theorem take_did {m p : Nat} (hc : Calm decl hw) (hn : Names ρ t W)
    (h : Line code decl hw ρ t W ⟨R', B, L', .atom (.take m p) k, K, false⟩ x) (hd : Did code hw x i y e v) :
    (v.ref.received = x.ref.received ∧ v.ref.askedBy = x.ref.askedBy) ∧ (∀ c q,
      Step.ask c q ∉ CEv.emit e) ∧ Tells decl (CEv.emit e) [] ∧
      Line code decl hw ρ t W
        ⟨R'.setMsg m ((shownAnswer x.ref 0 (R'.num p)).map Msg.payload), B, L', k, K, false⟩ v := by
  obtain ⟨S, hi, hdo, hl, hr⟩ := line_next hc hn h hd nofun id
  subst hi
  have ht := fun {l} => hd.tells (l := l) hc.main
  have hq := hd.asks
  obtain ⟨d', tl, rd, g1, g2, _⟩ := hd.acts
  have hp := hr p (.head _)
  generalize v.ctl 0 = n at g1
  cases g1
  replace hdo : Atom.Does R' (.take m p) [.look ((x.ctl 0).reg (ρ p)) ((shownAnswer x.ref 0 ((x.ctl 0).reg
    (ρ p))).map Msg.payload)] S := hdo
  rw [hp] at hdo
  cases hdo
  exact ⟨⟨by rw [g2]; rfl, by rw [g2]; rfl⟩, hq nofun, ht .nil, hl _ _⟩

/-- `stop` ends the program, and leaves it without a register. -/
theorem stop_did (hc : Calm decl hw) (h : Line code decl hw ρ t W ⟨R', B, L', .atom .stop k, K, false⟩ x)
    (hd : Did code hw x i y e v) : (∀ c q, Step.ask c q ∉ CEv.emit e) ∧ Tells decl (CEv.emit e) [] ∧
      v.ref.ended 0 = true ∧ World decl hw.pageWords v.ref ∧ ∀ q, (v.ctl 0).reg q = 0 := by
  have hi : i = .stop := Option.some.inj (hd.instr.symm.trans h.lies.atom.1)
  subst hi
  have ht := fun {l} => hd.tells (l := l) hc.main
  have hq := hd.asks
  obtain ⟨_, _, h1, h2, _⟩ := stopped hc h.world (hd.acts' (hd.awake (a := .stop) (ρ := id))) (.refl v)
  obtain ⟨d', tl, rd, g1, g2, _⟩ := hd.acts
  generalize v.ctl 0 = n at g1
  cases g1
  exact ⟨hq nofun, ht (tells_none hc.main rfl (.inr (.inr rfl))), h1, h2, fun _ => rfl⟩

end Gabbro.Core.Lang.M0a.OnS.Forward
