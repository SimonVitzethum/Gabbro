module

public import Core.Lang.M0a.Proofs.Image.Compare.Told

/-
  The calls of a run stand in what is observed of it, in order. So two runs with the same observations under a blind
  contract make the same calls at the same places, and with the host that tells (`tellOs`) no secret-free run stands for
  a run that sends after a secret answer other than zero.
-/

@[expose] public section

namespace Gabbro.Core.S

variable {img : SImage} {hw : SHw} {ℓ : Nat}

/-- The call an observation shows. -/
def callKey : SObs → Option (Nat × List Nat)
  | .call n a _ => some (n, a)
  | _ => none

/-- The arguments of a call as they are observed under a blind contract. -/
def shownArgs (img : SImage) (n : Nat) (args : List Nat) : List Nat :=
  (List.range args.length).filterMap fun j => if img.io.payloadArg n = some j then some 0 else args[j]?

/-- The call a step shows. -/
def evCall (img : SImage) (p : SState × SEv) : List (Nat × List Nat) :=
  match p.2 with
  | .call _ n args _ _ => [(n, shownArgs img n args)]
  | .intr k => (p.1.threads k).elim [] fun t => [(t.reg .rax, shownArgs img (t.reg .rax) t.args)]
  | .miss k => (p.1.threads k).elim [] fun t => [(t.reg .rax, shownArgs img (t.reg .rax) t.args)]
  | _ => []

theorem filterMap_alike {α β : Type} {f g : α → Option β} {l : List α} (h : ∀ x ∈ l, f x = g x) :
    l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.filterMap_cons, List.filterMap_cons, h a (.head _), ih fun x hx => h x (.tail _ hx)]

theorem no_calls {l : List SObs} (h : ∀ o ∈ l, callKey o = none) : l.filterMap callKey = [] :=
  List.filterMap_eq_nil_iff.mpr h

theorem no_calls_map {α : Type} {f : α → SObs} (l : List α) (h : ∀ x, callKey (f x) = none) :
    ∀ o ∈ l.map f, callKey o = none := fun o ho => by
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp ho
  exact h x

theorem no_calls_micro (n : Nat) (l : List (Nat × Nat × Nat)) : ∀ o ∈ l.map (SObs.ofMicro n), callKey o = none :=
  no_calls_map l fun x => by
    unfold SObs.ofMicro
    split <;> rfl

theorem no_calls_reads {α : Type} (l : List α) (g : α → List Nat) (f : α → Nat → SObs)
    (h : ∀ a x, callKey (f a x) = none) : ∀ o ∈ l.flatMap fun a => (g a).map (f a), callKey o = none := fun o ho => by
  obtain ⟨a, -, ho⟩ := List.mem_flatMap.mp ho
  exact no_calls_map _ (h a) o ho

/-- Two lists without calls before and one after change no call. -/
theorem calls_mid {a m b : List SObs} (ha : ∀ o ∈ a, callKey o = none) (hb : ∀ o ∈ b, callKey o = none) :
    (a ++ m ++ b).filterMap callKey = m.filterMap callKey := by
  rw [List.filterMap_append, List.filterMap_append, no_calls ha, no_calls hb, List.nil_append, List.append_nil]

/-- **The calls observed are the calls made**, in order. -/
theorem calls_observed (hb : img.io.blind = true) (tr : STrace) :
    (observations img hw ℓ tr).filterMap callKey = tr.flatMap (evCall img) := by
  have hr : tr.flatMap (evCall img) = (List.range tr.length).flatMap fun i => (tr[i]?.map (evCall img)).getD [] := by
    clear hb
    induction tr with
    | nil => rfl
    | cons p tr ih =>
      rw [List.flatMap_cons, List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, ih]
      rfl
  have none' : ∀ o ∈ ([] : List SObs), callKey o = none := fun _ h => nomatch h
  have one : ∀ {o' : SObs}, callKey o' = none → ∀ o ∈ [o'], callKey o = none := fun h1 o h => by
    rw [List.mem_singleton.mp h]
    exact h1
  rw [hr, observations, List.filterMap_flatMap]
  rw [List.flatMap_def, List.flatMap_def]
  refine congrArg List.flatten (List.map_congr_left fun i _ => ?_)
  dsimp only
  refine (calls_mid (fun o h => ?_) fun o h => ?_).trans ?_
  · clear hr hb
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · rcases List.mem_append.mp h with h | h
          · split at h
            · split at h
              · split at h
                · split at h <;> exact one rfl _ h
                · exact none' _ h
              · exact one rfl _ h
              · exact none' _ h
            · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp h)
              rfl
            · split at h
              · split at h
                · split at h
                  · exact one rfl _ h
                  · exact none' _ h
                · exact none' _ h
              · split at h
                · split at h
                  · exact one rfl _ h
                  · exact none' _ h
                · exact none' _ h
              · exact none' _ h
            · exact none' _ h
          · split at h
            · split at h
              · exact one rfl _ h
              · exact none' _ h
            · exact none' _ h
        · split at h
          · obtain ⟨x, -, h⟩ := List.mem_filterMap.mp h
            split at h <;> cases h
            rfl
          · exact none' _ h
      · split at h
        · split at h
          · split at h
            · rcases List.mem_cons.mp h with rfl | h
              · rfl
              · exact no_calls_map _ (fun _ => rfl) _ h
            · exact none' _ h
          · exact none' _ h
        · exact none' _ h
    · split at h
      · split at h
        · exact one rfl _ h
        · exact none' _ h
      · exact none' _ h
  · clear hr hb
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · rfl
      · split at h
        · exact one rfl _ h
        · exact none' _ h
    · exact one rfl _ h
    · exact one rfl _ h
    · exact none' _ h
  · cases he : tr[i]? with
    | none => rfl
    | some p =>
      obtain ⟨s, e⟩ := p
      cases e with
      | exec k rip =>
        dsimp only
        split
        · exact no_calls (no_calls_micro _ _)
        · rfl
      | spec => exact no_calls (no_calls_micro _ _)
      | physObsCF =>
        dsimp only
        split <;> rfl
      | intr k | miss k =>
        show List.filterMap callKey ((s.threads k).elim [] _) = (s.threads k).elim [] _
        cases s.threads k with
        | none => rfl
        | some t =>
          simp only [Option.elim, hb, true_and, reduceCtorEq, and_false, if_false, if_true, List.append_nil]
          rfl
      | call k n args r ps =>
        dsimp only
        rw [List.cons_append, List.cons_append, List.cons_append, List.filterMap_cons]
        simp only [callKey, hb, true_and, reduceCtorEq, and_false, if_false, if_true, List.append_nil]
        refine congrArg (_ :: ·) ?_
        rw [List.filterMap_append, List.filterMap_append, List.filterMap_append,
          no_calls (no_calls_reads _ _ _ fun _ _ => rfl), no_calls (no_calls_reads _ _ _ fun _ _ => rfl),
          no_calls (no_calls_reads _ _ _ fun _ _ => rfl), no_calls (no_calls_map _ fun _ => rfl)]
        rfl
      | _ => rfl

/-- What a blind contract shows of the arguments is what the host answers from. -/
theorem shown_host (hio : img.io = blindContract.io) (n : Nat) (args : List Nat) :
    shownArgs img n args = hostArgs img n args := by
  have h1 : shownArgs img n args = args.mapIdx fun j a => if img.io.payloadArg n = some j then 0 else a := by
    have h2 : shownArgs img n args = (List.range args.length).filterMap fun j =>
        some (if img.io.payloadArg n = some j then 0 else args[j]?.getD 0) := filterMap_alike fun j hj => by
      by_cases hc : img.io.payloadArg n = some j
      · rw [if_pos hc, if_pos hc]
      · rw [if_neg hc, if_neg hc, List.getElem?_eq_getElem (List.mem_range.mp hj)]
        rfl
    rw [h2, List.filterMap_eq_map']
    refine List.ext_getElem (by rw [List.length_map, List.length_range, List.length_mapIdx]) fun j h3 h4 => ?_
    rw [List.length_mapIdx] at h4
    rw [List.getElem_map, List.getElem_range, List.getElem_mapIdx, List.getElem?_eq_getElem h4]
    rfl
  rw [h1, hostArgs]
  by_cases hn : n = 1
  · subst hn
    rw [if_pos ⟨by rw [hio]; rfl, by rw [hio]; rfl⟩]
  · have h2 : img.io.payloadArg n = none := by
      rw [hio]
      exact if_neg hn
    rw [if_neg fun h => by
      have h3 := h.2
      rw [hio, show blindContract.io.output n args = none from if_neg hn] at h3
      cases h3]
    refine List.ext_getElem (List.length_mapIdx) fun j h3 h4 => ?_
    rw [List.getElem_mapIdx]
    exact if_neg (by rw [h2]; nofun)

/-- A call brings an input or none whatever is hidden of its arguments. -/
theorem shown_input (hio : img.io = blindContract.io) (n : Nat) (args : List Nat) :
    img.io.input n (hostArgs img n args) = img.io.input n args := by
  by_cases hn : n = 1
  · subst hn
    rw [hio]
    rfl
  · rw [hostArgs, if_neg fun h => by
      have h3 := h.2
      rw [hio, show blindContract.io.output n args = none from if_neg hn] at h3
      cases h3]

/-- The calls that bring no input, as they are observed, are those the host answers. -/
theorem answers_called {os : Os} {u f : SState} {tr : STrace} (hio : img.io = blindContract.io)
    (ho : OsOk blindContract os) (hr : SRun img os hw u tr f) :
    (tr.flatMap (evCall img)).filter (fun p => (img.io.input p.1 p.2).isNone) =
      (hostAnswers img tr).map fun a => (a.1.1, a.1.2.1) := by
  have drop : ∀ {n : Nat} {args : List Nat}, (img.io.input n args).isNone = false →
      [(n, shownArgs img n args)].filter (fun p => (img.io.input p.1 p.2).isNone) = [] := fun h => by
    rw [List.filter_cons_of_neg (by rw [shown_host hio, shown_input hio, h]; exact Bool.false_ne_true)]
    rfl
  induction hr with
  | nil => rfl
  | @cons s s' _ e rest h1 _ ih =>
    rw [List.flatMap_cons, List.filter_append, ih, hostAnswers, hostAnswers, List.filterMap_cons]
    cases h1 with
    | @call k r t ps =>
      dsimp only [evCall]
      by_cases hc : (img.io.input (t.reg .rax) t.args).isNone = true
      · rw [if_pos hc, List.filter_cons_of_pos (by rw [shown_host hio, shown_input hio, hc]), shown_host hio]
        rfl
      · rw [if_neg hc, drop (Bool.eq_false_iff.mpr hc)]
        rfl
    | @intr k t h2 _ _ _ h3 =>
      dsimp only [evCall]
      rw [h2]
      have h4 : t.reg .rax = 0 := by
        rw [ho.blocksAgree] at h3
        exact beq_iff_eq.mp h3
      exact congrArg (· ++ _) (drop (by rw [hio, h4]; rfl))
    | @miss k t h2 _ _ h3 =>
      dsimp only [evCall]
      rw [h2]
      have h4 := ((ho.looksAgree _ _).2 ((ho.looksAgree _ _).1 ▸ h3)).1
      exact congrArg (· ++ _) (drop (by rw [hio, Option.isNone_eq_false_iff]; exact h4))
    | _ => rfl

/-- What two runs show alike with their times, they call alike. -/
theorem calls_alike {ℓ' : Nat} {hw' : SHw} {tr tr' : STrace} (hb : img.io.blind = true)
    (h : observe img hw ℓ tr' = observe img hw ℓ tr) : tr'.flatMap (evCall img) = tr.flatMap (evCall img) := by
  have key : ∀ t : STrace, (observe img hw ℓ t).filterMap callKey = t.flatMap (evCall img) := fun t => by
    rw [← calls_observed (hw := hw) (ℓ := ℓ) hb t, observe, List.filterMap_filter]
    refine filterMap_alike fun o _ => ?_
    cases o with
    | call => rw [Bool.and_false]; rfl
    | _ => dsimp only [callKey]; split <;> rfl
  rw [← key, ← key, h]

/-- **A run and any run that shows the same with the same free choices of the host send after the same answer**: with
    the host that tells, whenever a send reads no bytes, the last answers before it are the same word in both. -/
theorem sends_alike {hw' : SHw} {tr tr' : STrace} (hio : img.io = blindContract.io) (hr : Runs img tellOs hw tr)
    (hr' : Runs img tellOs hw' tr') (hs : SameHostChoices img tr tr')
    (ho : observe img hw ℓ tr' = observe img hw ℓ tr) {j : Nat} {s : SState} {k : Nat} {args : List Nat} {r : Nat}
    {ps : List Pending} (h : tr[j]? = some (s, .call k 1 args r ps)) (hz : args.getD 4 0 = 0) :
    ∃ (j' : Nat) (s' : SState) (k' : Nat) (args' : List Nat) (r' : Nat) (ps' : List Pending),
      tr'[j']? = some (s', .call k' 1 args' r' ps') ∧
      told s.hist % 2 ^ 64 = told s'.hist % 2 ^ 64 := by
  have hb : img.io.blind = true := by rw [hio]; rfl
  obtain ⟨⟨_, h1⟩, _⟩ := id hr
  obtain ⟨⟨_, h1'⟩, _⟩ := id hr'
  have hk : (hostAnswers img tr').map (fun a => (a.1.1, a.1.2.1)) =
      (hostAnswers img tr).map fun a => (a.1.1, a.1.2.1) := by
    rw [← answers_called hio osOk_tellOs h1, ← answers_called hio osOk_tellOs h1',
      calls_alike (hw' := hw) (ℓ' := ℓ) hb ho]
  have hin : ∀ a, img.io.input 1 a = none := fun a => by rw [hio]; rfl
  have hread : ∀ {a a' : List Nat}, hostArgs img 1 a = hostArgs img 1 a' → a.getD 4 0 = a'.getD 4 0 := by
    intro a a' h
    have at4 : ∀ a : List Nat, (hostArgs img 1 a).getD 4 0 = a.getD 4 0 := fun a => by
      rw [hostArgs, if_pos ⟨hb, by rw [hio]; rfl⟩, List.getD_eq_getElem?_getD, List.getElem?_mapIdx,
        List.getD_eq_getElem?_getD]
      cases a[4]? with
      | none => rfl
      | some x =>
        show (if img.io.payloadArg 1 = some 4 then 0 else x) = x
        rw [hio]
        exact if_neg nofun
    rw [← at4 a, ← at4 a', h]
  have bytes : ∀ (a : List Nat) (o : Option Thread) (m : Bytes), a.getD 4 0 = 0 →
      (match img.io.reads 1 a, o with
        | some (b, len), some t => (List.range len).map fun o => t.view m (b + o)
        | _, _ => []) = [] := fun a o m h => by
    rw [hio, show blindContract.io.reads 1 a = some (a.getD 3 0, a.getD 4 0) from rfl, h]
    cases o <;> rfl
  have hy : ((1, hostArgs img 1 args, []), r, ps) ∈ hostAnswers img tr := by
    refine List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? h, ?_⟩
    dsimp only
    rw [if_pos (by rw [hin]; rfl)]
    exact congrArg (fun b => some ((1, hostArgs img 1 args, b), r, ps)) (bytes args _ _ hz)
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hy
  have h2 : ((hostAnswers img tr').map fun a => (a.1.1, a.1.2.1))[i]? = some (1, hostArgs img 1 args) := by
    rw [hk, List.getElem?_map, hi]
    rfl
  rw [List.getElem?_map] at h2
  obtain ⟨x, hx, h3⟩ := Option.map_eq_some_iff.mp h2
  obtain ⟨⟨s', e⟩, he, h4⟩ := List.mem_filterMap.mp (List.mem_of_getElem? hx)
  obtain ⟨j', hj⟩ := List.mem_iff_getElem?.mp he
  cases e with
  | call k' n' args' r' ps' =>
    dsimp only at h4
    split at h4
    · cases Option.some.inj h4
      obtain rfl : n' = 1 := congrArg Prod.fst h3
      have h5 : hostArgs img 1 args' = hostArgs img 1 args := congrArg Prod.snd h3
      have h6 : args'.getD 4 0 = 0 := (hread h5).trans hz
      exact ⟨j', s', k', args', r', ps', hj, same_told hr hr' hs hx hi
        (congrArg₂ (fun a b => (1, a, b)) h5 (bytes args' _ _ h6)) h hj rfl rfl hz h6⟩
    · cases h4
  | _ => cases h4

/-- A step leaves the host's history, starts it anew, or adds the call it makes. -/
theorem step_told {code : Nat → Option SInstr} {os : Os} {s s' : SState} {e : SEv} (hn : hw.noRestore = true)
    (h : SStep code os hw s e s') : s'.hist = s.hist ∨
      s'.hist = s.hist ++ [restartMark] ∨ ∃ k n args r ps, e = .call k n args r ps ∧
        s'.hist = s.hist ++ [(k, n, args, r, ps)] := by
  cases h with
  | call => exact .inr (.inr ⟨_, _, _, _, _, rfl, rfl⟩)
  | restore h1 => exact (Bool.false_ne_true (h1.symm.trans hn)).elim
  | _ => first | exact .inl rfl | exact .inr (.inl rfl)

/-- Every entry of the history a run comes to stood there before, marks a start, or is a call of the run. -/
theorem run_told {os : Os} {u f : SState} {tr : STrace} (hn : hw.noRestore = true)
    (hr : SRun img os hw u tr f) : ∀ {j : Nat} {s : SState} {e : SEv}, tr[j]? = some (s, e) →
      ∀ x ∈ s.hist, x ∈ u.hist ∨ x = restartMark ∨
      ∃ s₀, (s₀, SEv.call x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) ∈ tr := by
  induction hr with
  | nil => exact fun h => nomatch h
  | cons h1 _ ih =>
    intro j s e h x hx
    cases j with
    | zero =>
      cases h
      exact .inl hx
    | succ j =>
      rcases ih h x hx with h2 | h2 | ⟨s₀, h2⟩
      · rcases step_told hn h1 with h3 | h3 | ⟨k, n, args, r, ps, rfl, h3⟩
        · exact .inl (h3 ▸ h2)
        · rw [h3] at h2
          rcases List.mem_append.mp h2 with h2 | h2
          · exact .inl h2
          · exact .inr (.inl (List.mem_singleton.mp h2))
        · rw [h3] at h2
          rcases List.mem_append.mp h2 with h2 | h2
          · exact .inl h2
          · cases List.mem_singleton.mp h2
            exact .inr (.inr ⟨_, .head _⟩)
      · exact .inr (.inl h2)
      · exact .inr (.inr ⟨s₀, .tail _ h2⟩)

theorem told_zero {h : HostHist} (hz : ∀ e ∈ h, (blindContract.io.input e.2.1 e.2.2.1).isSome = true → e.2.2.2.1 = 0) :
    told h = 0 := by
  have key : ∀ x, x = 0 → h.foldl (fun x e =>
      if (blindContract.io.input e.2.1 e.2.2.1).isSome = true then e.2.2.2.1 else x) x = 0 := by
    induction h with
    | nil => exact fun _ h => h
    | cons e h ih =>
      refine fun x hx => ih (fun e he => hz e (.tail _ he)) _ ?_
      by_cases hc : (blindContract.io.input e.2.1 e.2.2.1).isSome = true
      · exact (if_pos hc).trans (hz e (.head _) hc)
      · exact (if_neg hc).trans hx
  exact key 0 rfl

/-- **With the host that tells no secret-free run stands for a run in which a send comes after a secret answer other
    than zero**: if every question lies outside `ℓ`, a run for which a run under the same host with zero answers, the
    same observations and the same free choices of the host exists sends only after an answer that is zero. -/
theorem sends_after_zero {hw' : SHw} {tr tr' : STrace} (hio : img.io = blindContract.io) (hr : Runs img tellOs hw tr)
    (hr' : Runs img tellOs hw' tr') (hn : hw'.noRestore = true) (hs : SameHostChoices img tr tr')
    (ho : observe img hw ℓ tr' = observe img hw ℓ tr) (hq : ∀ q, img.decl.qlabel q &&& ℓ ≠ img.decl.qlabel q)
    (hi : ∀ p ∈ inputs img false ℓ tr', p.2.1 = 0) {j : Nat} {s : SState} {k : Nat} {args : List Nat} {r : Nat}
    {ps : List Pending} (h : tr[j]? = some (s, .call k 1 args r ps)) (hz : args.getD 4 0 = 0) :
    told s.hist % 2 ^ 64 = 0 := by
  obtain ⟨j', s', k', args', r', ps', h1, h2⟩ := sends_alike hio hr hr' hs ho h hz
  obtain ⟨⟨_, h3⟩, _⟩ := hr'
  rw [h2]
  refine (congrArg (· % 2 ^ 64) (told_zero fun e he hin => ?_)).trans (Nat.zero_mod _)
  rcases run_told hn h3 h1 e he with h4 | rfl | ⟨s₀, h4⟩
  · cases h4
  · cases hin
  · obtain ⟨i, hj⟩ := List.mem_iff_getElem?.mp h4
    obtain ⟨q, hq'⟩ := Option.isSome_iff_exists.mp hin
    refine hi (q, e.2.2.2.1, e.2.2.2.2) (List.mem_filterMap.mpr
      ⟨i, List.mem_range.mpr (List.getElem?_eq_some_iff.mp hj).1, ?_⟩)
    rw [hj]
    dsimp only
    rw [hio, hq']
    exact if_pos (decide_eq_false_iff_not.mpr (hq q))

end Gabbro.Core.S
