module

public import Core.Lang.M0a.Proofs.A.Done
public import Core.Lang.M0a.Proofs.A.Links
public import Core.Lang.M0a.Proofs.A.Outside
public import Core.Lang.M0a.Proofs.A.Begin
public import Core.Lang.M0a.Proofs.Crew.Owing
public import Core.Lang.M0a.Proofs.Crew.Step
public import Core.Lang.M0a.Proofs.Live.Crew.Queue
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
  /-- The rank of each lock, and the locks that have a place. -/
  ranks : Nat → Nat := fun _ => 0
  locks : List Nat := []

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
  uses : ∀ c ∈ G.crew, ∀ {R tr o}, R.New (G.gifts c) → Lines R (G.tree c) tr o →
    (∀ n ∈ sentTo tr, n ∈ G.links) ∧ (∀ q ∈ asksOf tr, q ∈ G.questions) ∧ (asksOf tr).Nodup
  ranked : ∀ {n l r}, code.instr n = some (.lock l r) → r = G.ranks l
  placed : ∀ {n a s w lb k l ly ex}, code.instr n = some (.allocS a s w lb k l ly ex) → l ≠ 0 → l ∈ G.locks
  total : (G.crew.map G.room).sum + G.locks.length ≤ G.limit
  stops : ∀ c ∈ G.crew, (G.tree c).Stops

/-- The state `u` of a run of the program, in which the contexts know the points `see` to be marked. `seg`: since the
    last start `w` each context did the exchanges `tr c`; where it stands in its lines, with which registers and cells,
    is `Crew.stand`. `tidy`: what holds of the memory. `blank`: which labels the registers carry. -/
structure Rig.Alive (G : Rig) (code : Code) (decl : Decl) (hw : Hw) (see : Ctx → List Nat) (u : CSys) : Prop where
  seg : ∃ w tr, Crew G.toTeam (· ∈ G.crew) code decl hw w u tr see ∧ Owing G.toTeam u.ref tr
  tidy : Tidy decl.outside u.ref
  dom : u.ref.dom = G.dom
  blank : ∀ c ∈ G.crew, Blank code (u.ctl c)
  marked : ∀ c, ∀ p ∈ see c, p ∈ u.ref.marked
  sealed : Sealed G.ranks G.locks u.ref
  /-- A context waits only for the lock it is at. -/
  ticks : ∀ c l n, u.ref.ticket c l = some n → ∃ k, code.instr (u.ctl c).pc = some (.lock l k)
  queue : Queued G.ranks u.ref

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
  | writeBack | spec | noise | clockJump | spawnFail | join | mark | require | lockAcquire | lockWait | lockRelease =>
    rfl
  | _ => exact hm.elim

theorem after_append (s : State) (rs qs : Ref.Run) : s.after (rs ++ qs) = (s.after rs).after qs := List.foldl_append

theorem World.many {decl : Decl} {pw : Nat} {s : State} (h : World decl pw s) (h0 : decl.outside 0 = false) :
    World decl pw s .many :=
  ⟨h.main, fun c => by
    show _ = (s.started c && !decl.outside c)
    by_cases hc : c = 0
    · rw [hc, h0]
      exact (Bool.and_true _).symm
    · rw [show s.started c = false from (h.started c).trans (decide_eq_false hc)]
      rfl, h.durable, h.apart, h.inside, h.held, h.cache, h.words, h.guard,
      h.single, h.small⟩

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

/-- The cells a context owns are within its room, whether it runs or not. -/
theorem Rig.Ok.room_ {w : CSys} {tr : Ctx → List Exchange} (hc : Crew G.toTeam (· ∈ G.crew) code decl hw w u tr see)
    {c : Ctx} (hcm : c ∈ G.crew) {bs : List Loc} (hn : bs.Nodup) (hb : ∀ b ∈ bs, ∃ x, Mine u.ref b x c) :
    (bs.map fun b => ((u.ref.cells b).elim 0 Ref.Cell.size)).sum ≤ G.room c := by
  have none_ : (∀ b x, ¬ Mine u.ref b x c) → (bs.map fun b => ((u.ref.cells b).elim 0 Ref.Cell.size)).sum ≤ G.room c :=
    fun h => by
      cases bs with
      | nil => exact Nat.zero_le _
      | cons b bs =>
        obtain ⟨x, hx⟩ := hb b List.mem_cons_self
        exact (h b x hx).elim
  by_cases hs : u.ref.started c = true ∧ ¬ G.AtGate tr c
  · obtain ⟨_, _, ⟨_, _, h1, _⟩ | ⟨_, h1, _⟩⟩ := hc.stand hG.ok hG.calm hs.1 hs.2
    · exact none_ h1
    · exact h1.2.room bs hn hb
  · refine none_ (((hc.idle c ?_).2 hcm).1.bare)
    rcases Bool.eq_false_or_eq_true (u.ref.started c) with h | h
    · exact .inr (Classical.byContradiction fun hg => hs ⟨h, hg⟩)
    · exact .inl h

/-- The program keeps its declared memory limit: what its contexts keep together, and a word for each lock. -/
theorem Rig.Alive.within (h : G.Alive code decl hw see u) : LiveWithin u.ref 0 G.limit := by
  obtain ⟨w, tr, hc, _⟩ := h.seg
  intro bs hn hb
  have hsum : (((G.crew.map Owner.ctx) ++ G.locks.map Owner.lock).map fun
      | .ctx c => G.room c
      | .lock _ => 1).sum = (G.crew.map G.room).sum + G.locks.length := by
    rw [List.map_append, List.sum_append, List.map_map, List.map_map]
    refine congrArg (_ + ·) ?_
    induction G.locks with
    | nil => rfl
    | cons l ls ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.add_comm]; rfl
  refine Nat.le_trans (sum_within (P := fun (o : Owner) b => ∃ x, Mine u.ref b x o) _ bs hn
    (fun o ho bs' hn' hb' => ?_) fun b hm => ?_) (Nat.le_trans (Nat.le_of_eq hsum) hG.total)
  · cases o with
    | ctx c =>
      refine hG.room_ hc ?_ hn' hb'
      rcases List.mem_append.mp ho with ho | ho
      · obtain ⟨d, hd, he⟩ := List.mem_map.mp ho
        cases he
        exact hd
      · obtain ⟨d, _, he⟩ := List.mem_map.mp ho
        cases he
    | lock l =>
      cases bs' with
      | nil => exact Nat.zero_le _
      | cons b bs' =>
        obtain ⟨x, hx⟩ := hb' b (.head _)
        have hp : LockPlace u.ref l b x := ⟨hx.1, hx.2.1, (owner_lock hx.2.2).1⟩
        cases bs' with
        | nil =>
          show (u.ref.cells b).elim 0 _ + 0 ≤ 1
          rw [hx.1]
          exact Nat.le_of_eq (hc.world.small l b x hp).1
        | cons d ds =>
          obtain ⟨y, hy⟩ := hb' d (.tail _ (.head _))
          have := hc.world.single l b d x y hp ⟨hy.1, hy.2.1, (owner_lock hy.2.2).1⟩
          exact absurd (this ▸ List.mem_cons_self) (List.nodup_cons.mp hn').1
  · obtain ⟨_, x, h1, h2, h3⟩ := hb b hm
    refine ⟨owner u.ref b x, List.mem_append.mpr ?_, x, h1, h2, rfl⟩
    have h4 := (h.tidy.maker b x h1 h2).resolve_right fun ho => by
      rw [h.tidy.owner b x h1, h.dom] at h3
      exact hG.away _ ho h3
    cases ho : owner u.ref b x with
    | lock l =>
      exact .inr (List.mem_map_of_mem (h.sealed.places l b x ⟨h1, h2, (owner_lock ho).1⟩))
    | ctx c =>
      refine .inl (List.mem_map_of_mem ?_)
      rcases owner_ctx ho with ⟨_, h5⟩ | ⟨l, r, _, h5⟩
      · rw [← h5]
        exact hc.member _ h4.1
      · exact hc.member c (h.sealed.holders l (c, r) h5)

/-- What a line needs of the run around the context is there. -/
theorem Rig.Alive.apt (h : G.Alive code decl hw see u) {w : CSys} {tr : Ctx → List Exchange}
    (hc : Crew G.toTeam (· ∈ G.crew) code decl hw w u tr see) (ho : Owing G.toTeam u.ref tr) {c : Ctx}
    (hs : u.ref.started c = true) (hm : c ∈ G.crew) (hnew : (foundBy ρ w c (G.gifts c)).New (G.gifts c)) {a : Atom}
    {S : Regs} (h3 : Whole decl hw ρ W (G.room c) S u c .many)
    (h4 : Spot (foundBy ρ w c (G.gifts c)) (G.tree c) (tr c) a S)
    (hi : code.instr (u.ctl c).pc = some (a.instr ρ)) (hb : ¬ a.Breaks S) :
    a.Apt decl.outside G.links G.questions u.ref c S := by
  cases a with
  | send z x n =>
    refine (hG.uses c hm hnew (h4.cut (.send (Decidable.not_not.mp hb)))).1 n ?_
    rw [sentTo_append]
    exact List.mem_append_right _ (.head _)
  | ask z =>
    obtain ⟨_, h8, h9⟩ := hG.uses c hm hnew (h4.cut .ask)
    rw [asksOf_append] at h8 h9
    exact ⟨h8 _ (List.mem_append_right _ (.head _)), fun hm =>
      (List.nodup_append.mp h9).2.2 _ (hc.asked c _ hm) _ (.head _) rfl⟩
  | stop =>
    obtain ⟨h8, h9, h10⟩ := hG.ok.leaves c hm hnew h4
    have hL := h3.1.locks rfl
    refine ⟨fun l r hl => ?_, fun l => ?_, fun h0 l => hL.none h0 l (h9 h0 l), fun cap hcap => ?_⟩
    · have := (hL.mine l r).mp hl
      rw [h8] at this
      cases this
    · cases ht : u.ref.ticket c l with
      | none => rfl
      | some n =>
        obtain ⟨k, hk⟩ := h.ticks c l n ht
        rw [hi] at hk
        cases hk
    · obtain ⟨_, _, _, h11 | h11 | h11⟩ := h.tidy.known c cap hcap
      · exact .inl h11
      · exact .inr h11
      · by_cases h0 : c = 0
        · exact .inl (h11.trans h0.symm)
        · obtain ⟨_, _, l, h12, _, h13⟩ := ho c h0 cap hcap h11
          exact absurd (h10 l h12) h13
  | more x on =>
    cases x with
    | spawn s x n =>
      obtain ⟨h8, h9⟩ := hG.ok.member c hm hnew h4
      exact ⟨(hc.unstarted hG.ok hG.calm hm hnew h4).2, hG.ok.inside _ h8, by rw [h.dom]; exact h9⟩
    | require p => exact h.marked c p (hc.known c hs p (hG.ok.ready c hm hnew h4))
    | lock l n => exact fun r hr => (h.sealed.ranks l r hr).trans (hG.ranked hi).symm
    | share l x =>
      obtain ⟨h8, h9, h10, h11, h12⟩ := hG.ok.hands c hm hnew h4
      have h13 := List.ne_nil_of_mem h10
      exact ⟨h12, hc.on h11.started, ((hc.idle _ (.inr ⟨h13, hc.behind c _ h11 h13⟩)).2 h8).1.ended⟩
    | _ => trivial
  | _ => trivial

/-- What a context does is a step of the stage, and of the locks and their places it is in order. -/
theorem Rig.Alive.acts (h : G.Alive code decl hw see u) {w : CSys} {tr : Ctx → List Exchange}
    (hc : Crew G.toTeam (· ∈ G.crew) code decl hw w u tr see) (ho : Owing G.toTeam u.ref tr) {c : Ctx} {i : Instr}
    {r : Step} {l : Ctl} {d : Nat} {tl : List (Ctx × Nat)} (hs : u.ref.started c = true) (he : u.ref.ended c = false)
    (hi : code.instr (u.ctl c).pc = some i) (hx : Exec hw u.ref c ((u.ctl c).atJoin code) d tl i (some r) l) :
    Mild decl.outside G.links G.questions u.ref r ∧ (∀ d p, r = .require d p → p ∈ see d) ∧
      (∀ d e m, r = .spawn d e m → d ∈ G.crew ∧ e ∈ G.crew) ∧ Orderly G.toTeam G.ranks G.locks u.ref tr r := by
  by_cases hg : G.AtGate tr c
  · obtain ⟨n, h1⟩ := hc.at_gate hG.ok hs hg
    rw [hi] at h1
    cases h1
    have hm := hc.member c hs
    have hf := ((hc.idle c (.inr hg)).2 hm).1
    cases hx with
    | lock _ _ g1 g2 =>
      exact ⟨⟨hG.ok.inside c hm, fun l r hl => absurd hl (hf.locks l r), g1, fun r hr =>
        (h.sealed.ranks _ r hr).trans (hG.ranked hi).symm, g2⟩, nofun, nofun, hG.ranked hi, hs⟩
    | lockWait _ _ g1 => exact ⟨⟨hG.ok.inside c hm, g1⟩, nofun, nofun, trivial⟩
  obtain ⟨hm, hnew, ⟨h3, _⟩ | ⟨S, h3, ⟨⟨j, h4, h5⟩, _⟩ | ⟨a, h4, h5⟩⟩⟩ := hc.stand hG.ok hG.calm hs hg
  · rw [he] at h3
    cases h3
  · rw [hi] at h4
    cases h4
    cases silent_none h5 hx
  · obtain ⟨⟨h6, h7⟩, hfit⟩ := hG.ok.lawful c hm hnew h4
    have hsn := (h.blank c hm).seen_ hG.reads hi
    rw [hi] at h5
    cases h5
    have hr : ∀ r ∈ a.writes ++ a.reads, r ∈ W := fun r hr => hG.ok.regs c hm r (h4.regs r hr)
    refine ⟨did_mild hG.calm hr h3 h6 h7 h.tidy hsn hfit (.inl rfl) (h.apt hG hc ho hs hm hnew h3 h4 hi h6)
      (hG.ok.inside c hm) hs hx, fun d p hrp => ?_, fun d e m hrs => ?_, ?_⟩
    · subst hrp
      cases a with
      | more x on =>
        cases x with
        | require q => cases hx; exact hc.known c hs _ (hG.ok.ready c hm hnew h4)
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
    · cases a with
      | free a =>
        cases hx
        intro h0 l x hp d hd hsd
        have hL := h3.1.locks rfl
        have hk := (hL.tied a (hr a (.head _)) h6 l x hp).2
        exact hc.closed hG.ok hG.calm hm hnew h4 hk h0 (fun hdc => hd (hdc.trans h0)) hsd
      | more x on =>
        cases x with
        | share k z =>
          have hz : (u.ctl c).reg (ρ z) = S.num z := h3.1.num z (hr z (.tail _ (.head _)))
          obtain ⟨_, _, h10, h11, _⟩ := hG.ok.hands c hm hnew h4
          have h12 := (h3.1.locks rfl).opens (Bool.not_eq_false _ ▸ h6)
          cases hx
          intro _
          show ∃ l ∈ G.gifts ((u.ctl c).reg (ρ z)), Opens u.ref l ((u.ctl c).cap (ρ k)) ∧
            .back l ∉ tr ((u.ctl c).reg (ρ z))
          rw [hz]
          exact ⟨k, h10, h12, by rw [hc.behind c _ h11 (List.ne_nil_of_mem h10)]; exact nofun⟩
        | lock l n =>
          cases hx with
          | lock => exact ⟨hG.ranked hi, hs⟩
          | lockWait => trivial
        | allocL s w l b kd pu =>
          cases hx with
          | allocS => exact fun _ hl => hG.placed hi hl
          | allocSFail => trivial
          | allocSFresh => trivial
        | _ => first | exact (h6 trivial).elim | (cases hx <;> trivial)
      | allocS s w l =>
        cases hx with
        | allocS => exact fun _ hl => absurd rfl hl
        | allocSFail => trivial
        | allocSFresh => trivial
      | _ => cases hx <;> trivial

end alive

end Gabbro.Core.Lang.M0a
