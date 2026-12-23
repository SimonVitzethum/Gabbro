module

public import Core.Lang.M0a.Proofs.A.Done
public import Core.Lang.M0a.Proofs.A.Links
public import Core.Lang.M0a.Proofs.A.Outside
public import Core.Lang.M0a.Proofs.A.Begin
public import Core.Lang.M0a.Proofs.Crew.Step
public import Core.Lang.M0a.Proofs.Live.Stops
public import Core.Trusted.Proofs.AB.Read.Facts

/-
  The invariant of the runs of a program of several contexts on machine A, with everything the outside may do, the
  crashes included: what is decided of the program (`Rig.Ok`), and what holds in every state (`Rig.Alive`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core.AB (allSteps_cons)

/-- A program of the contexts `crew`, the links and questions it declares, and its limit of memory. -/
structure Rig extends Team where
  crew : List Ctx
  links : List Nat
  questions : List Nat
  limit : Nat

/-- What is decided of the whole program: of each context and its starts `Team.Ok`; every link a context uses is
    declared, no context asks a question twice, what the contexts keep together is within the limit, and every loop
    ends. -/
structure Rig.Ok (G : Rig) (code : Code) (decl : Decl) (hw : Hw) (ρ : Nat → Reg) (t : Reg) (W : List Nat) : Prop where
  ok : G.toTeam.Ok (· ∈ G.crew) code decl ρ t W
  calm : Calm decl hw
  reads : code.WritesFirst
  clear : ∀ c, decl.clearance c = 0
  plain : ∀ q, decl.qlabel q = 0
  away : ∀ c, decl.outside c = true → G.dom c ≠ 0
  uses : ∀ c ∈ G.crew, ∀ {R tr o}, R.New → Lines R (G.tree c) tr o →
    (∀ n ∈ sentTo tr, n ∈ G.links) ∧ (∀ q ∈ asksOf tr, q ∈ G.questions) ∧ (asksOf tr).Nodup
  total : (G.crew.map G.room).sum ≤ G.limit
  stops : ∀ c ∈ G.crew, (G.tree c).Stops

/-- The state `u` of a run of the program, in which the contexts know the points `see` to be marked. `seg`: since the
    last start `w` each context did the exchanges `tr c`; where it stands in its lines, with which registers and cells,
    is `Crew.stand`. `tidy`: what holds of the memory. `blank`: which labels the registers carry. -/
structure Rig.Alive (G : Rig) (code : Code) (decl : Decl) (hw : Hw) (see : Ctx → List Nat) (u : CSys) : Prop where
  seg : ∃ w tr, Crew G.toTeam (· ∈ G.crew) code decl hw w u tr see
  tidy : Tidy decl.outside u.ref
  dom : u.ref.dom = G.dom
  blank : ∀ c ∈ G.crew, Blank code (u.ctl c)
  marked : ∀ c, ∀ p ∈ see c, p ∈ u.ref.marked

/-- A property of the steps of one run and of the next holds of both together. -/
theorem allSteps_app {P : State → Step → Prop} : ∀ {s : State} {rs qs : Ref.Run}, AllSteps s rs P → AllSteps
    (s.after rs) qs P →
    AllSteps s (rs ++ qs) P
  | _, [], _, _, h => h
  | s, r :: rs, _, h, h' => by
    rw [allSteps_cons] at h
    rw [List.cons_append, allSteps_cons]
    exact ⟨h.1, allSteps_app h.2 h'⟩

theorem allSteps_none {P : State → Step → Prop} (s : State) : AllSteps s [] P := fun k _ hk => by cases k <;> cases hk

theorem allSteps_one {P : State → Step → Prop} {s : State} {r : Step} (h : P s r) : AllSteps s [r] P :=
  (allSteps_cons s r []).mpr ⟨h, allSteps_none _⟩

theorem live_same {s t : State} {d : Domain} {n : Nat} (h : LiveWithin s d n) (h1 : t.cells = s.cells)
    (h2 : t.sinceStart = s.sinceStart) : LiveWithin t d n := by
  rw [LiveWithin, h1, h2]
  exact h

theorem Mild.dom {outside : Ctx → Bool} {cs qs : List Nat} {s : State} {r : Step} (ht : Tidy outside s)
    (hm : Mild outside cs qs s r) : (r.apply s).dom = s.dom := by
  cases r with
  | crash => exact ht.dom
  | spawn a c d =>
    obtain ⟨_, _, rfl⟩ := hm
    refine funext fun x => ?_
    show upd s.dom c (s.dom c) x = s.dom x
    rw [upd]
    split
    · rename_i h
      rw [h]
    · rfl
  | alloc | access | free | send | ask | grant | share | endCtx | clause | recv | allocFail | tick | touch | flushDev
  | writeBack | spec | noise | clockJump | spawnFail | join | mark | require => rfl
  | _ => exact hm.elim

theorem after_append (s : State) (rs qs : Ref.Run) : s.after (rs ++ qs) = (s.after rs).after qs := List.foldl_append

theorem World.many {decl : Decl} {pw : Nat} {s : State} (h : World decl pw s) (h0 : decl.outside 0 = false) :
    World decl pw s .many :=
  ⟨fun c => by
    show _ = (s.started c && !decl.outside c)
    by_cases hc : c = 0
    · rw [hc, h0]
      exact (Bool.and_true _).symm
    · rw [show s.started c = false from (h.started c).trans (decide_eq_false hc)]
      rfl, h.durable, h.apart, h.inside, h.held, h.cache, h.words⟩

/-- A sum over elements that each belong to one of `cs` is within the bounds of these together. -/
theorem sum_within {α β : Type} [DecidableEq α] {f : α → Nat} {P : β → α → Prop} {room : β → Nat} : ∀ (cs : List β)
    (bs : List α), bs.Nodup →
    (∀ c ∈ cs, ∀ bs' : List α, bs'.Nodup → (∀ b ∈ bs', P c b) → (bs'.map f).sum ≤ room c) →
    (∀ b ∈ bs, ∃ c ∈ cs, P c b) → (bs.map f).sum ≤ (cs.map room).sum
  | [], [], _, _, _ => Nat.le_refl _
  | [], b :: _, _, _, h => by
    obtain ⟨_, h, _⟩ := h b List.mem_cons_self
    cases h
  | c :: cs, bs, hn, hr, h => by
    classical
    have split_ : ∀ l : List α, (l.map f).sum = ((l.filter fun b => decide (P c b)).map f).sum +
        ((l.filter fun b => !decide (P c b)).map f).sum := by
      intro l
      induction l with
      | nil => rfl
      | cons b l ih =>
        rw [List.filter_cons, List.filter_cons]
        by_cases hb : P c b
        · rw [decide_eq_true hb, if_pos rfl, if_neg (by exact Bool.false_ne_true), List.map_cons, List.map_cons,
            List.sum_cons, List.sum_cons, ih, Nat.add_assoc]
        · rw [decide_eq_false hb, if_neg Bool.false_ne_true, if_pos (by rfl), List.map_cons, List.map_cons,
            List.sum_cons, List.sum_cons, ih, Nat.add_left_comm]
    rw [split_ bs, List.map_cons, List.sum_cons]
    refine Nat.add_le_add (hr c List.mem_cons_self _ (hn.filter _) fun b hb => decide_eq_true_eq.mp
        (List.mem_filter.mp hb).2)
      (sum_within cs _ (hn.filter _) (fun e he => hr e (List.mem_cons_of_mem _ he)) fun b hb => ?_)
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hb
    obtain ⟨e, h3, h4⟩ := h b h1
    rcases List.mem_cons.mp h3 with rfl | h3
    · rw [decide_eq_true h4] at h2
      cases h2
    · exact ⟨e, h3, h4⟩

section alive

variable {G : Rig} {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat}
  {see : Ctx → List Nat} {u v : CSys}

variable (hG : G.Ok code decl hw ρ t W)

include hG

/-- The program keeps its declared memory limit: what its contexts keep together. -/
theorem Rig.Alive.within (h : G.Alive code decl hw see u) : LiveWithin u.ref 0 G.limit := by
  obtain ⟨w, tr, hc⟩ := h.seg
  intro bs hn hb
  refine Nat.le_trans (sum_within (P := fun c b => ∃ x, Mine u.ref b x c) (room := G.room) G.crew bs hn
    (fun c hcm bs' hn' hb' => ?_) fun b hm => ?_) hG.total
  · by_cases hs : u.ref.started c = true
    · obtain ⟨_, _, ⟨_, _, h1, _⟩ | ⟨_, h1, _⟩⟩ := hc.stand hG.ok hG.calm hs
      · cases bs' with
        | nil => exact Nat.zero_le _
        | cons b bs =>
          obtain ⟨x, hx⟩ := hb' b List.mem_cons_self
          exact (h1 b x hx).elim
      · exact h1.2.room bs' hn' hb'
    · cases bs' with
      | nil => exact Nat.zero_le _
      | cons b bs =>
        obtain ⟨x, hx⟩ := hb' b List.mem_cons_self
        exact (((hc.idle c (Bool.eq_false_iff.mpr hs)).2 hcm).1.bare b x hx).elim
  · obtain ⟨_, x, h1, h2, h3⟩ := hb b hm
    have h4 := (h.tidy.maker b x h1 h2).resolve_right fun ho => by
      rw [h.tidy.owner b x h1, h.dom] at h3
      exact hG.away _ ho h3
    exact ⟨_, (hc.walk _ h4).1, x, h1, h2, rfl⟩

/-- What a context does is a step of the stage. -/
theorem Rig.Alive.acts (h : G.Alive code decl hw see u) {c : Ctx} {i : Instr} {r : Step} {l : Ctl} {d : Nat}
    {tl : List (Ctx × Nat)} (hs : u.ref.started c = true) (he : u.ref.ended c = false)
    (hi : code.instr (u.ctl c).pc = some i) (hx : Exec hw u.ref c ((u.ctl c).atJoin code) d tl i (some r) l) :
    Mild decl.outside G.links G.questions u.ref r ∧ (∀ d p, r = .require d p → p ∈ see d) ∧
      ∀ d e m, r = .spawn d e m → d ∈ G.crew ∧ e ∈ G.crew := by
  obtain ⟨w, tr, hc⟩ := h.seg
  obtain ⟨hm, hnew, ⟨h3, _⟩ | ⟨S, h3, ⟨⟨j, h4, h5⟩, _⟩ | ⟨a, h4, h5⟩⟩⟩ := hc.stand hG.ok hG.calm hs
  · rw [he] at h3
    cases h3
  · rw [hi] at h4
    cases h4
    cases silent_none h5 hx
  · obtain ⟨⟨h6, h7⟩, _⟩ := hG.ok.lawful c hm hnew h4
    have hsn := (h.blank c hm).seen_ hG.reads hi
    rw [hi] at h5
    cases h5
    have hr : ∀ r ∈ a.writes ++ a.reads, r ∈ W := fun r hr => hG.ok.regs c hm r (h4.regs r hr)
    have hreq : ∀ p on, a = .more (.require p) on → p ∈ see c := fun p on ha => by
      subst ha
      exact hc.known c hs p (hG.ok.ready c hm hnew h4)
    refine ⟨did_mild hG.calm hr h3 h6 h7 h.tidy hsn (fun z x n ha => ?_) (fun z ha => ?_) (fun s x n on ha => ?_)
      (fun p on ha => h.marked c p (hreq p on ha)) (hG.ok.inside c hm) hs hx, fun d p hrp => ?_, fun d e m hrs => ?_⟩
    · subst ha
      refine (hG.uses c hm hnew (h4.cut (.send (Decidable.not_not.mp h6)))).1 n ?_
      rw [sentTo_append]
      exact List.mem_append_right _ (.head _)
    · subst ha
      obtain ⟨_, h8, h9⟩ := hG.uses c hm hnew (h4.cut .ask)
      rw [asksOf_append] at h8 h9
      exact ⟨h8 _ (List.mem_append_right _ (.head _)), fun hm =>
        (List.nodup_append.mp h9).2.2 _ (hc.asked c _ hm) _ (.head _) rfl⟩
    · subst ha
      obtain ⟨h8, h9⟩ := hG.ok.member c hm hnew h4
      exact ⟨hc.unstarted hG.ok hG.calm hm hnew h4, hG.ok.inside _ h8, by rw [h.dom]; exact h9⟩
    · subst hrp
      cases a with
      | more x on =>
        cases x with
        | require q => cases hx; exact hreq _ on rfl
        | _ => first | cases hx | exact (h6 trivial).elim
      | _ => cases hx
    · subst hrs
      cases a with
      | more x on =>
        cases x with
        | spawn s x n =>
          have hz := h3.1.num x (hr x (.tail _ (.head _)))
          have h8 := (hG.ok.member c hm hnew h4).1
          rw [← hz] at h8
          cases hx
          exact ⟨hm, h8⟩
        | _ => first | cases hx | exact (h6 trivial).elim
      | _ => cases hx

end alive

end Gabbro.Core.Lang.M0a
