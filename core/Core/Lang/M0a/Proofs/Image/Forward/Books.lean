module

public import Core.Lang.M0a.Proofs.Image.Forward.Events

/-
  What a run of machine A says of memory (`Booked`): the generations its creations count are those of the cells, and an
  outside party holds and reaches only what it created itself, as the program passes nothing on. So where the outside
  passes nothing on either, no party writes into memory of another (`Booked.writes`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Forward

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

/-- What `creations` counts. -/
abbrev Book := (Loc → Option Nat) × List (Loc × Nat × Nat × Ctx)

/-- One step more. -/
def bookStep (a : Book) : Step → Book
  | .alloc c base size .. | .allocFresh c base size .. =>
    (upd a.1 base (some ((a.1 base).elim 0 (· + 1))), a.2 ++ [(base, (a.1 base).elim 0 (· + 1), size, c)])
  | _ => a

/-- The creations of a run. -/
def book (r : Ref.Run) : Book := r.foldl bookStep (fun _ => none, [])

theorem creations_eq (r : Ref.Run) : creations r = (book r).2 := by
  have h : ∀ (r : Ref.Run) (a : Book), r.foldl (fun (acc : Book) st => match st.allocExtent with
      | some (base, size) =>
        let g := (acc.1 base).elim 0 (· + 1)
        (upd acc.1 base (some g), acc.2 ++ [(base, g, size, st.ctx)])
      | none => acc) a = r.foldl bookStep a := by
    intro r
    induction r with
    | nil => exact fun _ => rfl
    | cons x r ih =>
      intro a
      rw [List.foldl_cons, List.foldl_cons, ih]
      cases x <;> rfl
  exact congrArg Prod.snd (h r _)

/-- Context `c` created the cell at `b` with the generation `g`. -/
def Made (r : Ref.Run) (c : Ctx) (b : Loc) (g : Nat) : Prop := ∃ n, (b, g, n, c) ∈ (book r).2

/-- The steps say what the state holds: the generations, who made what the outside has, and the domain `D` of the
    program. -/
structure Booked (decl : Decl) (D : Domain) (r : Ref.Run) (s : State) : Prop where
  gens : ∀ b, (book r).1 b = (s.cells b).map Cell.gen
  held : ∀ c cap, decl.outside c = true → cap ∈ s.held c → Made r c cap.loc cap.gen
  cache : ∀ e ∈ s.devCache, decl.outside e.1 = true → Made r e.1 e.2.1 e.2.2.1
  dom : s.dom 0 = D ∧ s.startDom 0 = D
  access : ∀ c via ev a d, Step.access c via ev a d ∈ r → c = 0 ∨ decl.outside c = true ∧ Made r c via.loc via.gen
  grant : ∀ c d cap a shp, Step.grant c d cap a shp ∉ r
  share : ∀ c d cap shp, Step.share c d cap shp ∉ r
  erase : ∀ c via, Step.erase c via ∉ r

variable {decl : Decl} {hw : Hw} {code : Code} {D : Domain} {r : Ref.Run} {s t : State} {x : Step} {u v : CSys}
  {e : Option CEv} {c : Ctx}

theorem book_snoc : book (r ++ [x]) = bookStep (book r) x := by
  rw [book, List.foldl_append]
  rfl

theorem Made.snoc {b g : Nat} (h : Made r c b g) : Made (r ++ [x]) c b g := by
  obtain ⟨n, h⟩ := h
  refine ⟨n, ?_⟩
  rw [book_snoc]
  cases x with
  | alloc | allocFresh => exact List.mem_append_left _ h
  | _ => exact h

/-- A step that passes nothing on, and reaches only what its context made. -/
def Within (decl : Decl) (r : Ref.Run) (x : Step) : Prop :=
  (∀ c via ev a d, x = .access c via ev a d → c = 0 ∨ decl.outside c = true ∧ Made r c via.loc via.gen) ∧
    (∀ c d cap a shp, x ≠ .grant c d cap a shp) ∧ (∀ c d cap shp, x ≠ .share c d cap shp) ∧ ∀ c via, x ≠ .erase c via

/-- The step is no access, and passes nothing on. -/
def _root_.Gabbro.Core.Ref.Step.inward : Step → Bool
  | .access .. | .grant .. | .share .. | .erase .. => false
  | _ => true

theorem Within.of (h : x.inward = true) : Within decl r x :=
  ⟨fun _ _ _ _ _ he => (by subst he; cases h), fun _ _ _ _ _ he => (by subst he; cases h),
    fun _ _ _ _ he => (by subst he; cases h), fun _ _ he => (by subst he; cases h)⟩

/-- An access reaches what its context made. -/
theorem Within.access {via : Cap} {ev : Event} {a : Option Msg} {d : Nat}
    (h : c = 0 ∨ decl.outside c = true ∧ Made r c via.loc via.gen) : Within decl r (.access c via ev a d) :=
  ⟨fun _ _ _ _ _ he => (by cases he; exact h), fun _ _ _ _ _ he => (nomatch he), fun _ _ _ _ he => (nomatch he),
    fun _ _ he => nomatch he⟩

/-- One step more, with what the state holds after it. -/
theorem Booked.snoc (h : Booked decl D r s) (h1 : ∀ b, (book (r ++ [x])).1 b = (t.cells b).map Cell.gen)
    (h2 : ∀ c cap, decl.outside c = true → cap ∈ t.held c → cap ∈ s.held c ∨ Made (r ++ [x]) c cap.loc cap.gen)
    (h3 : ∀ e ∈ t.devCache, decl.outside e.1 = true → e ∈ s.devCache ∨ Made (r ++ [x]) e.1 e.2.1 e.2.2.1)
    (h4 : t.dom 0 = D ∧ t.startDom 0 = D) (h5 : Within decl r x) : Booked decl D (r ++ [x]) t where
  gens := h1
  held c cap hc hm := (h2 c cap hc hm).elim (fun hm => (h.held c cap hc hm).snoc) id
  cache e he hc := (h3 e he hc).elim (fun hm => (h.cache e hm hc).snoc) id
  dom := h4
  access c via ev a d hm := by
    have : c = 0 ∨ decl.outside c = true ∧ Made r c via.loc via.gen := (List.mem_append.mp hm).elim
      (h.access c via ev a d) fun hm => h5.1 c via ev a d (List.mem_singleton.mp hm).symm
    exact this.imp id fun h => ⟨h.1, h.2.snoc⟩
  grant c d cap a shp hm := (List.mem_append.mp hm).elim (h.grant c d cap a shp) fun hm =>
    h5.2.1 c d cap a shp (List.mem_singleton.mp hm).symm
  share c d cap shp hm := (List.mem_append.mp hm).elim (h.share c d cap shp) fun hm =>
    h5.2.2.1 c d cap shp (List.mem_singleton.mp hm).symm
  erase c via hm := (List.mem_append.mp hm).elim (h.erase c via) fun hm =>
    h5.2.2.2 c via (List.mem_singleton.mp hm).symm

theorem Booked.nil (h : Booked decl D r s) : Booked decl D (r ++ []) s := by rwa [List.append_nil]

/-- A step that creates nothing, and leaves what the state holds or takes from it. -/
theorem Booked.plain (h : Booked decl D r s) (h0 : ∀ a, bookStep a x = a)
    (h1 : ∀ b, (t.cells b).map Cell.gen = (s.cells b).map Cell.gen)
    (h2 : ∀ c cap, decl.outside c = true → cap ∈ t.held c → cap ∈ s.held c)
    (h3 : ∀ e ∈ t.devCache, decl.outside e.1 = true → e ∈ s.devCache ∨ Made r e.1 e.2.1 e.2.2.1)
    (h4 : t.dom 0 = D ∧ t.startDom 0 = D) (h5 : Within decl r x) : Booked decl D (r ++ [x]) t :=
  h.snoc (fun b => by rw [book_snoc, h0, h1]; exact h.gens b) (fun c cap hc hm => .inl (h2 c cap hc hm))
    (fun e he hc => (h3 e he hc).imp id Made.snoc) h4 h5

/-- A step that leaves all this. -/
theorem Booked.same (h : Booked decl D r s) (h0 : ∀ a, bookStep a x = a) (h1 : t.cells = s.cells) (h2 : t.held = s.held)
    (h3 : t.devCache = s.devCache) (h4 : t.dom = s.dom) (h4' : t.startDom = s.startDom) (h5 : Within decl r x) :
    Booked decl D (r ++ [x]) t :=
  h.plain h0 (fun b => by rw [h1]) (fun c cap _ => by rw [h2]; exact id) (fun e he _ => .inl (by rw [← h3]; exact he))
    (by rw [h4, h4']; exact h.dom) h5

/-- A cell is created. -/
theorem Booked.alloc {b n lb pu d : Nat} {kd : Kind} {ly : Nat → Option (Nat × Nat)} {ex : Bool} {sh : Label}
    (h : Booked decl D r s) : Booked decl D (r ++ [.alloc c b n lb kd pu d ly ex sh])
      ((Step.alloc c b n lb kd pu d ly ex sh).apply s) := by
  have hg : ((book r).1 b).elim 0 (· + 1) = (s.cells b).elim 0 fun cell => cell.gen + 1 := by
    rw [h.gens]
    cases s.cells b <;> rfl
  have hm : Made (r ++ [.alloc c b n lb kd pu d ly ex sh]) c b ((s.cells b).elim 0 fun cell => cell.gen + 1) := by
    refine ⟨n, ?_⟩
    rw [book_snoc, ← hg]
    exact List.mem_append_right _ (.head _)
  refine h.snoc (fun a => ?_) (fun c' cap _ hc => ?_) (fun e he _ => .inl he) h.dom (.of rfl)
  · rw [book_snoc]
    show (if a = b then some _ else (book r).1 a) = Option.map Cell.gen (if a = b then some _ else s.cells a)
    split
    · exact congrArg some hg
    · exact h.gens a
  · replace hc : cap ∈ (if c' = c then _ else s.held c') := hc
    split at hc
    · next he =>
      subst he
      rcases List.mem_cons.mp hc with rfl | hc
      · exact .inr hm
      · exact .inl hc
    · exact .inl hc

/-- An instruction of the program. -/
theorem exec_booked {i : Instr} {m n : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {y : Option Step}
    (hz : hw.zeroesFresh = true) (hm : decl.outside 0 = false) (hf : InstrForm i) (hB : Booked decl D r s)
    (h : Exec hw s 0 m d tl i y n) : Booked decl D (r ++ y.toList) (applyOpt s y) := by
  have out : ∀ {c}, c = 0 → decl.outside c = true → False := fun h h' => by rw [h, hm] at h'; cases h'
  cases h with
  | const | arith | jump | branchTaken | branchNext | take | msgPayload | msgPresent => exact hB.nil
  | load | store =>
    refine hB.same (fun _ => rfl) rfl rfl rfl rfl rfl (.access (.inl rfl))
  | send | ask | assert | allocSFail =>
    exact hB.same (fun _ => rfl) rfl rfl rfl rfl rfl (.of rfl)
  | allocS => exact hB.alloc
  | allocSFresh _ _ _ _ _ _ _ _ _ _ h1 =>
    rw [hz] at h1
    cases h1
  | free g =>
    refine hB.plain (fun _ => rfl) (fun b => ?_) (fun c cap hc hx => ?_) (fun e he hc => ?_) hB.dom
      (.of rfl)
    · show Option.map Cell.gen (if b = _ then Option.map _ _ else s.cells b) = _
      split
      · next h => rw [h, Option.map_map]; rfl
      · rfl
    · replace hx : cap ∈ (if c = 0 then _ else s.held c) := hx
      rwa [if_neg fun h => out h hc] at hx
    · replace he : e ∈ (match s.cells _ with
        | some cell => if _ then _ else _
        | none => s.devCache) := he
      split at he
      · split at he
        · rcases List.mem_append.mp he with he | he
          · obtain ⟨d, _, h1⟩ := List.mem_filterMap.mp he
            split at h1
            · next h2 =>
              cases h1
              obtain ⟨y, h3, h4⟩ := List.any_eq_true.mp h2
              obtain ⟨h5, h6⟩ := Bool.and_eq_true_iff.mp h4
              have := hB.held d y hc h3
              rw [eq_of_beq h5, eq_of_beq h6] at this
              exact .inr this
            · cases h1
          · exact .inl he
        · exact .inl he
      · exact .inl he
  | stop =>
    refine hB.plain (fun _ => rfl) (fun b => rfl) (fun c cap hc hx => ?_) (fun e he hc => ?_) hB.dom
      (.of rfl)
    · replace hx : cap ∈ (if c = 0 then _ else s.held c) := hx
      rwa [if_neg fun h => out h hc] at hx
    · rcases List.mem_append.mp he with he | he
      · obtain ⟨y, _, h1⟩ := List.mem_flatMap.mp he
        rw [State.loseEntries] at h1
        split at h1
        · split at h1
          · rw [List.mem_singleton.mp h1] at hc
            exact (out rfl hc).elim
          · cases h1
        · cases h1
      · exact .inl he
  | _ => exact hf.elim

/-- A step of the outside. -/
theorem outside_booked (hc : Calm decl hw) (hB : Booked decl D r s)
    (h : OutsideStep decl hw hw.confined hw.faults hw.crashes s x)
    (hg : ∀ c d cap a shp, decl.outside c = true → x ≠ .grant c d cap a shp)
    (hs : ∀ c d cap shp, decl.outside c = true → x ≠ .share c d cap shp) : Booked decl D (r ++ [x]) (x.apply s) := by
  have ff : ∀ {b : Bool}, b = true → b = false → False := fun h h' => by rw [h] at h'; cases h'
  cases x with
  | recv | writeBack => exact hB.same (fun _ => rfl) rfl rfl rfl rfl rfl (.of rfl)
  | crash =>
    refine hB.plain (fun _ => rfl) (fun b => ?_) (fun _ _ _ => nofun) (fun _ => nofun) ⟨hB.dom.2, hB.dom.2⟩
      (.of rfl)
    show Option.map Cell.gen (Option.map _ (s.cells b)) = _
    rw [Option.map_map]
    rfl
  | crashWarm => exact (ff hc.reset h.2).elim
  | access c via ev a d =>
    refine hB.same (fun _ => rfl) rfl rfl rfl rfl rfl (.access (.inr ⟨h.1, ?_⟩))
    have cached : ∀ {sz}, (c, via.loc, via.gen, sz) ∈ s.devCache → Made r c via.loc via.gen := fun hm =>
      hB.cache _ hm h.1
    rcases h.2.2.1 (hc.confined c h.1) with h1 | ⟨_, _, _, h1, _⟩
    · exact hB.held c via h.1 h1.1
    · exact cached h1
  | alloc => exact hB.alloc
  | grant c d cap a shp => exact absurd rfl (hg c d cap a shp h.1)
  | share c d cap shp => exact absurd rfl (hs c d cap shp h.1)
  | flushDev =>
    exact hB.plain (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => id) (fun e he _ => .inl (List.mem_filter.mp he).1) hB.dom
      (.of rfl)
  | allocFresh => exact (ff hc.zeroes h.2.2.2.1).elim
  | devWrite => exact (ff hc.coherent h.2.1).elim
  | drainDev => exact (ff hc.coherent h.1).elim
  | drainDevTo => exact (ff hc.coherent h.1).elim
  | preempt c c' shp =>
    rcases h.2.2.2 with ⟨_, h3, _⟩ | ⟨h3, _⟩
    · exact (ff hc.signals h3).elim
    · exact (ff h3 (hc.device _)).elim
  | fault l v =>
    rcases h.1 with h | h
    · exact (ff h hc.faults).elim
    · exact (ff hc.stable h).elim
  | resetDev => exact (ff hc.reset h.1).elim
  | undRead | undRegRead => exact (ff hc.undeclared h.1).elim
  | undWrite => exact h.1.elim (fun h => (ff hc.undeclared h).elim) fun h => (ff hc.quiet h.1).elim
  | copyOut | aliasPage => exact (ff hc.resident h.1).elim
  | physObsCF | physObs => exact (ff hc.physical h.1).elim
  | hwFlip k v =>
    rcases h with h | h
    · exact (ff hc.stable h).elim
    · exact (ff hc.image h.2).elim
  | fork => exact (ff hc.restore h).elim
  | _ => exact h.elim

/-- Every event. -/
theorem event_booked (hc : Calm decl hw) (hf : ∀ pc i, code.instr pc = some i → InstrForm i)
    (hu : World decl hw.pageWords u.ref) (hB : Booked decl D r u.ref) (h : CStep code decl hw u e v)
    (hg : ∀ c d cap a shp, decl.outside c = true → Step.grant c d cap a shp ∉ CEv.emit e)
    (hs : ∀ c d cap shp, decl.outside c = true → Step.share c d cap shp ∉ CEv.emit e) :
    Booked decl D (r ++ CEv.emit e) v.ref := by
  have ff : ∀ {b : Bool}, b = true → b = false → False := fun h h' => by rw [h] at h'; cases h'
  have still : ∀ {x : Step} {r : Ref.Run} {s t : State}, Booked decl D r s → (∀ a, bookStep a x = a) →
      t.cells = s.cells → t.held = s.held → t.devCache = s.devCache → t.dom = s.dom → t.startDom = s.startDom →
      x.inward = true → Booked decl D (r ++ [x]) t :=
    fun h h0 h1 h2 h3 h4 h5 h6 => h.same h0 h1 h2 h3 h4 h5 (.of h6)
  cases h with
  | @act c i x l h1 h2 h3 h4 h5 h6 =>
    have h0 : c = 0 := by
      rw [hu.started] at h3
      exact decide_eq_true_eq.mp h3
    subst h0
    have h7 := exec_booked hc.zeroes hc.main (hf _ _ h5) hB h6
    show Booked decl D (r ++ (x.toList ++ [.tick 0 _ _, .touch 0 _ _])) _
    rw [← List.append_assoc, List.append_cons]
    exact still (still h7 (fun _ => rfl) rfl rfl rfl rfl rfl rfl) (fun _ => rfl) rfl rfl rfl rfl rfl
      rfl
  | env h1 h2 =>
    exact outside_booked hc hB h1 (fun c d cap a shp ho he => hg c d cap a shp ho (by rw [he]; exact .head _))
      fun c d cap shp ho he => hs c d cap shp ho (by rw [he]; exact .head _)
  | spec => exact still hB (fun _ => rfl) rfl rfl rfl rfl rfl rfl
  | noise | clockJump => exact still hB (fun _ => rfl) rfl rfl rfl rfl rfl rfl
  | undRegRead h | physObsCF h => first | exact (ff hc.undeclared h).elim | exact (ff hc.physical h).elim
  | glitch _ h | glitchPc _ h =>
    rcases h with h | h
    · exact (ff h hc.cpuFaults).elim
    · exact (ff hc.stable h).elim
  | undSet _ h => exact (ff hc.undeclared h).elim
  | restore h => exact (ff hc.restore h).elim

/-- No outside party writes into memory it did not keep to itself. -/
theorem Booked.writes (h : Booked decl D r s) (hm : decl.outside 0 = false) (hc : decl.outside c = true) :
    aOutsideWrites r c = [] := by
  refine List.flatMap_eq_nil_iff.mpr fun x hx => ?_
  cases x with
  | access c' via ev a d =>
    refine if_neg fun hn => hn.2.2 ?_
    rcases h.access c' via ev a d hx with h0 | ⟨_, n, h1⟩
    · have h2 := hn.1
      rw [h0, Nat.zero_mod] at h2
      rw [← h2, hm] at hc
      cases hc
    · refine List.mem_filterMap.mpr ⟨(via.loc, via.gen, n, c'), by rw [creations_eq]; exact h1, ?_⟩
      refine if_pos ?_
      refine ⟨hn.1, fun h2 => ?_⟩
      obtain ⟨y, hy, h3⟩ := List.mem_filterMap.mp h2
      cases y with
      | grant => exact h.grant _ _ _ _ _ hy
      | share => exact h.share _ _ _ _ hy
      | _ => cases h3
  | erase c' via => exact absurd hx (h.erase c' via)
  | _ => rfl

/-- Before the first step. -/
theorem Booked.start (h1 : ∀ b, s.cells b = none) (h2 : ∀ c, s.held c = []) (h3 : s.devCache = [])
    (h4 : s.dom 0 = D ∧ s.startDom 0 = D) : Booked decl D [] s :=
  ⟨fun b => (by rw [h1]; rfl), fun c cap _ h => (by rw [h2] at h; cases h), fun e h => (by rw [h3] at h; cases h), h4,
    nofun, nofun, nofun, nofun⟩

end Gabbro.Core.Lang.M0a.OnS.Forward
