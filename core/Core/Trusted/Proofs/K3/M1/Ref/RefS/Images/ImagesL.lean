module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Images.ImagesK

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  `ProbSecure` refuter (NV:235, index `2`), continued: the gadget adversaries
  `inOutAdv` are valid and mutually blind at level `0`, but at depth `7` the
  adversary answering `1` shows the output payload `word 1` with probability
  `1` while the adversary answering `0` shows it with probability `0`.
-/

/-- The history obtained by iterating an adversary's picks `n` times from `h`. -/
def inOutHistFrom (A : List S.SChoice → S.SChoice) (h : List S.SChoice) :
    Nat → List S.SChoice
  | 0 => h
  | n + 1 => inOutHistFrom A (h ++ [A h]) n

/-- A draw-free adversary reaches exactly its iterated picks, with the
    expectation of the history after `n` steps. -/
theorem expOfG_inOutHist {img : S.SImage} {os : S.Os} {hw : S.SHw}
    {A : List S.SChoice → S.SChoice}
    (hdraw : ∀ h, S.drawS img (A h) = none) (f : List S.SChoice → ℚ) :
    ∀ n h, Ref.expOfG (fun _ ch => S.drawS img ch) (S.fillS os hw) A f n h =
      f (inOutHistFrom A h n) := by
  intro n
  induction n with
  | zero =>
      intro h
      rfl
  | succ n ih =>
      intro h
      simp only [Ref.expOfG, hdraw h]
      exact ih _

/-- Every reached history of a gadget adversary is its iterated picks: the
    `i`-th choice is the `i`-th gadget choice. -/
theorem inOutAdv_reached_choice {img : S.SImage} {hw : S.SHw} {v : Nat}
    (hio : img.io = S.genericContract.io)
    (hrandom : ∀ q, img.decl.random q = []) :
    ∀ {h : List S.SChoice}, S.ReachedS img S.genericOs hw (inOutAdv hw v) h →
      ∀ i, i < h.length → h[i]? = some (inOutChoice hw v i) := by
  have hdraw : ∀ h : List S.SChoice, S.drawS img (inOutAdv hw v h) = none :=
    fun h => inOutChoice_draw_none hio hrandom h.length
  intro h hreach
  induction hreach with
  | nil =>
      intro i hi
      exact False.elim (Nat.not_lt_zero i hi)
  | step d hd hreach ih =>
      rename_i hh
      intro i hi
      simp only [hdraw hh, List.length_append, List.length_singleton] at hi ⊢
      by_cases hlt : i < hh.length
      · rw [List.getElem?_append_left hlt]
        exact ih i hlt
      · have hi_eq : i = hh.length := by omega
        subst hi_eq
        have happ : (hh ++ [inOutAdv hw v hh])[hh.length]? = some (inOutAdv hw v hh) := by
          rw [List.getElem?_append_right (Nat.le_refl _)]
          simp only [Nat.sub_self, List.getElem?_cons_zero]
        rw [happ]
        rfl

/-- The state after a reached history of a gadget adversary is the state after
    that many gadget choices. -/
theorem inOutAdv_lastS {img : S.SImage} {hw : S.SHw} {v : Nat}
    (hio : img.io = S.genericContract.io)
    (hrandom : ∀ q, img.decl.random q = []) :
    ∀ {h : List S.SChoice}, S.ReachedS img S.genericOs hw (inOutAdv hw v) h →
      S.lastS S.genericOs h = inOutStateAt hw v h.length := by
  have hdraw : ∀ h : List S.SChoice, S.drawS img (inOutAdv hw v h) = none :=
    fun h => inOutChoice_draw_none hio hrandom h.length
  intro h hreach
  induction hreach with
  | nil => rfl
  | step d hd hreach ih =>
      rename_i hh
      simp only [hdraw hh, List.length_append, List.length_singleton]
      have hlast : S.lastS S.genericOs (hh ++ [inOutAdv hw v hh]) =
          (inOutAdv hw v hh).2 := by
        simp only [S.lastS, List.getLast?_append, List.getLast?_singleton]
        try rfl
      rw [hlast, inOutStateAt_succ]
      rfl

/-- A gadget adversary is valid: every reached trace has no outside step, and
    its next pick is the next concrete gadget step (or a wait past the end). -/
theorem inOutAdv_valid {img : S.SImage} {hw : S.SHw}
    (hio : img.io = S.genericContract.io)
    (hrandom : ∀ q, img.decl.random q = [])
    (hcode0 : img.code 0 = some (.movRI .rax 0))
    (hcode1 : img.code 1 = some .syscall)
    (hcode2 : img.code 2 = some (.movRR .rdx .rax))
    (hcode3 : img.code 3 = some (.movRI .rax 1))
    (hcode4 : img.code 4 = some .syscall)
    {v : Nat} (hv : v < 2 ^ 64) :
    S.ValidS img S.genericOs hw (inOutAdv hw v) := by
  have hdraw : ∀ h : List S.SChoice, S.drawS img (inOutAdv hw v h) = none :=
    fun h => inOutChoice_draw_none hio hrandom h.length
  constructor
  · intro h hreach
    apply outsideKeeps_none
    intro p hp
    simp only [S.traceOf, List.mem_filterMap, List.mem_range] at hp
    obtain ⟨j, -, hj⟩ := hp
    cases hh : h[j]? with
    | none =>
        rw [hh] at hj
        cases hj
    | some ch =>
        have hjlt : j < h.length := (List.getElem?_eq_some_iff.mp hh).1
        have hch : ch = inOutChoice hw v j :=
          Option.some.inj (hh.symm.trans (inOutAdv_reached_choice hio hrandom hreach j hjlt))
        rw [hh, hch] at hj
        simp only [Option.bind_some] at hj
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ 7 ≤ j by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | hge
        · have hev : (inOutChoice hw v 0).1 = some (S.SEv.exec 0 0) := rfl
          rw [hev] at hj
          simp only [Option.map_some, Option.some.injEq] at hj
          have hp2 : p.2 = S.SEv.exec 0 0 := (congrArg Prod.snd hj).symm
          exact ⟨fun party a v hv => by rw [hp2] at hv; exact S.SEv.noConfusion hv,
            fun party a hv => by rw [hp2] at hv; exact S.SEv.noConfusion hv⟩
        · have hev : (inOutChoice hw v 1).1 = some (S.SEv.wait 0) := rfl
          rw [hev] at hj
          simp only [Option.map_some, Option.some.injEq] at hj
          have hp2 : p.2 = S.SEv.wait 0 := (congrArg Prod.snd hj).symm
          exact ⟨fun party a v hv => by rw [hp2] at hv; exact S.SEv.noConfusion hv,
            fun party a hv => by rw [hp2] at hv; exact S.SEv.noConfusion hv⟩
        · have hev : (inOutChoice hw v 2).1 =
              some (S.SEv.offer 0 (inOutAdvT2.reg .rax)) := rfl
          rw [hev] at hj
          simp only [Option.map_some, Option.some.injEq] at hj
          have hp2 : p.2 = S.SEv.offer 0 (inOutAdvT2.reg .rax) := (congrArg Prod.snd hj).symm
          exact ⟨fun party a v hv => by rw [hp2] at hv; exact S.SEv.noConfusion hv,
            fun party a hv => by rw [hp2] at hv; exact S.SEv.noConfusion hv⟩
        · have hev : (inOutChoice hw v 3).1 =
              some (S.SEv.call 0 (inOutAdvT2.reg .rax) inOutAdvT2.args v []) := rfl
          rw [hev] at hj
          simp only [Option.map_some, Option.some.injEq] at hj
          have hp2 : p.2 = S.SEv.call 0 (inOutAdvT2.reg .rax) inOutAdvT2.args v [] :=
            (congrArg Prod.snd hj).symm
          exact ⟨fun party a v hv => by rw [hp2] at hv; exact S.SEv.noConfusion hv,
            fun party a hv => by rw [hp2] at hv; exact S.SEv.noConfusion hv⟩
        · have hev : (inOutChoice hw v 4).1 = some (S.SEv.exec 0 2) := rfl
          rw [hev] at hj
          simp only [Option.map_some, Option.some.injEq] at hj
          have hp2 : p.2 = S.SEv.exec 0 2 := (congrArg Prod.snd hj).symm
          exact ⟨fun party a v hv => by rw [hp2] at hv; exact S.SEv.noConfusion hv,
            fun party a hv => by rw [hp2] at hv; exact S.SEv.noConfusion hv⟩
        · have hev : (inOutChoice hw v 5).1 = some (S.SEv.exec 0 3) := rfl
          rw [hev] at hj
          simp only [Option.map_some, Option.some.injEq] at hj
          have hp2 : p.2 = S.SEv.exec 0 3 := (congrArg Prod.snd hj).symm
          exact ⟨fun party a v hv => by rw [hp2] at hv; exact S.SEv.noConfusion hv,
            fun party a hv => by rw [hp2] at hv; exact S.SEv.noConfusion hv⟩
        · have hev : (inOutChoice hw v 6).1 =
              some (S.SEv.call 0 ((inOutAdvT5 hw v).reg .rax) (inOutAdvT5 hw v).args 0 []) :=
            rfl
          rw [hev] at hj
          simp only [Option.map_some, Option.some.injEq] at hj
          have hp2 : p.2 = S.SEv.call 0 ((inOutAdvT5 hw v).reg .rax) (inOutAdvT5 hw v).args 0 [] :=
            (congrArg Prod.snd hj).symm
          exact ⟨fun party a v hv => by rw [hp2] at hv; exact S.SEv.noConfusion hv,
            fun party a hv => by rw [hp2] at hv; exact S.SEv.noConfusion hv⟩
        · have hev : (inOutChoice hw v j).1 = none := by
            rw [inOutChoice_ge7 j hge]
          rw [hev] at hj
          cases hj
  · intro h d hreach hd
    have hpick : S.pickS img S.genericOs hw (inOutAdv hw v) h d = inOutAdv hw v h := by
      simp only [S.pickS, hdraw h]
    have hlast : S.lastS S.genericOs h = inOutStateAt hw v h.length :=
      inOutAdv_lastS hio hrandom hreach
    by_cases hn : h.length < 7
    · obtain ⟨e, he, hstep⟩ :=
        inOutChoice_valid_step hcode0 hcode1 hcode2 hcode3 hcode4 hv h.length hn
      right
      refine ⟨e, ?_, ?_⟩
      · rw [hpick]
        exact he
      · rw [hpick, hlast]
        exact hstep
    · left
      have hchoice : inOutChoice hw v h.length = (none, inOutAdvS7 hw v) :=
        inOutChoice_ge7 _ (by omega)
      have hstate : inOutStateAt hw v h.length = inOutAdvS7 hw v := by
        obtain ⟨n, hn_eq⟩ : ∃ n, h.length = n + 1 := ⟨h.length - 1, by omega⟩
        rw [hn_eq, inOutStateAt_succ]
        by_cases hn6 : n = 6
        · subst hn6
          rfl
        · have hge : 7 ≤ n := by omega
          rw [inOutChoice_ge7 n hge]
      rw [hpick, hlast, hstate]
      exact ⟨congrArg Prod.fst hchoice, congrArg Prod.snd hchoice⟩

/-- Two gadget adversaries are blind to each other at level `0`: equal views
    give equal lengths, and at equal length their next views agree. -/
theorem inOutAdv_blind {img : S.SImage} {hw : S.SHw}
    (hio : img.io = S.genericContract.io)
    (hrandom : ∀ q, img.decl.random q = [])
    (hql : img.decl.qlabel 0 = 1) (u v : Nat) :
    S.BlindS img S.genericOs hw 0 (inOutAdv hw u) (inOutAdv hw v) := by
  intro hh hh' hreach hreach' hview _ _
  have hlen : hh.length = hh'.length := by
    have hlen' := congrArg List.length hview
    simp only [List.length_map] at hlen'
    exact hlen'
  have h1 : inOutAdv hw u hh = inOutChoice hw u hh.length := rfl
  have h2 : inOutAdv hw v hh' = inOutChoice hw v hh'.length := rfl
  rw [h1, h2, ← hlen]
  exact inOutChoice_view hio hql hh.length u v

/-- No declaration of the labelled gadget text draws a random answer. -/
theorem label_decl_random {M : CodeModel} {n : Nat}
    (hprint : ∀ d ∈ ([.label 0 1, .switch n n] : List DeclLine), DeclPrintable d) :
    ∀ q, (M.simage (rText [.label 0 1, .switch n n])).decl.random q = [] := by
  intro q
  show (Decl.ofText (printTextOf [.label 0 1, .switch n n] [p0Send])).random q = []
  rw [decl_random_printTextOf hprint rText_textOk (rText_ne _)]
  simp only [List.foldl_cons, List.foldl_nil]

/-- The observation probability at depth `7` of the payload `word 1`: the
    adversary answering `1` shows it surely, the adversary answering `0`
    never. -/
theorem inOutAdv_probS {img : S.SImage} {hw : S.SHw}
    (hio : img.io = S.genericContract.io) (hql : img.decl.qlabel 0 = 1)
    (hrandom : ∀ q, img.decl.random q = [])
    (hann : ∀ a, img.ann a = none)
    (hcode0 : img.code 0 = some (.movRI .rax 0))
    (hcode1 : img.code 1 = some .syscall)
    (hcode2 : img.code 2 = some (.movRR .rdx .rax))
    (hcode3 : img.code 3 = some (.movRI .rax 1))
    (hcode4 : img.code 4 = some .syscall)
    (hcode5 : ∀ a, 5 ≤ a → img.code a = none)
    (hcrashes : hw.crashes = false) (hfaults : hw.faults = false)
    (hcpu : hw.cpuFaults = false) (hsamp : hw.sampling = false)
    (hspec : hw.specFollowsCode = true)
    (hdoit : hw.doit = true) (hfixed : hw.fixedFreq = true)
    (hvalpref : hw.valPrefetch = false)
    {v : Nat} (hv01 : v = 1 ∨ v = 0) :
    S.probS img S.genericOs hw (inOutAdv hw v)
      (fun h => (fun p : List S.SObs × List (Nat → Prop) =>
        ∃ b t, S.SObs.out 0 0 (S.word 1) b t ∈ p.1)
        (S.observe img hw 0 (S.traceOf S.genericOs h), S.enabledSeenS img S.genericOs hw h)) 7 =
      if v = 1 then 1 else 0 := by
  have hdraw : ∀ h, S.drawS img (inOutAdv hw v h) = none :=
    fun h => inOutChoice_draw_none hio hrandom h.length
  simp only [S.probS]
  rw [expOfG_inOutHist hdraw]
  by_cases hv1 : v = 1
  · conv_rhs => rw [if_pos hv1]
    have ht5 : (inOutAdvS6 hw 1).threads 0 = some (inOutAdvT5 hw 1) := by
      show (execSucc (inOutAdvS5 hw 1) 0 (inOutAdvT5 hw 1) (inOutAdvS5 hw 1).mem).threads 0 =
        some (inOutAdvT5 hw 1)
      rw [execSucc_threads]
      simp only [↓reduceIte]
    have ht5rip : (inOutAdvT5 hw 1).rip = 4 := rfl
    have ht5rax : (inOutAdvT5 hw 1).reg .rax = 1 := rfl
    have ht5rdx : (inOutAdvT5 hw 1).reg .rdx = S.word 1 := by
      have h1 : (inOutAdvT5 hw 1).reg .rdx = S.word (S.word 1) := rfl
      rw [h1]
      simp only [S.word, Nat.mod_mod]
    have hargs0 : (inOutAdvT5 hw 1).args.getD 0 0 = 0 := rfl
    have hargs1 : (inOutAdvT5 hw 1).args.getD 1 0 = 0 := rfl
    have hargs2 : (inOutAdvT5 hw 1).args.getD 2 0 = S.word 1 := ht5rdx
    have hargs4 : (inOutAdvT5 hw 1).args.getD 4 0 = 0 := rfl
    have htr6 : (S.traceOf S.genericOs (inOutHistFrom (inOutAdv hw 1) [] 7))[6]? =
        some (inOutAdvS6 hw 1,
          S.SEv.call 0 ((inOutAdvT5 hw 1).reg .rax) (inOutAdvT5 hw 1).args 0 []) := rfl
    have hop6 : (S.traceOf S.genericOs (inOutHistFrom (inOutAdv hw 1) [] 7)).op img 6 =
        none := by
      have hann4 : img.ann 4 = none := hann 4
      simp only [S.STrace.op, htr6, ht5, ht5rip, hann4, Option.bind_some, Option.map_none]
    have hval1 : (∃ b t, S.SObs.out 0 0 (S.word 1) b t ∈
        S.observe img hw 0 (S.traceOf S.genericOs (inOutHistFrom (inOutAdv hw 1) [] 7))) := by
      have htrlen :
          (S.traceOf S.genericOs (inOutHistFrom (inOutAdv hw 1) [] 7)).length = 7 := rfl
      have houtObs : S.SObs.out 0 0 (S.word 1)
          (S.sentBytes img (inOutAdvS6 hw 1) 0 1 (inOutAdvT5 hw 1).args)
          (((List.range 6).filter fun m =>
            ((S.traceOf S.genericOs (inOutHistFrom (inOutAdv hw 1) [] 7)).thread m).isSome).length) ∈
          S.observations img hw 0 (S.traceOf S.genericOs (inOutHistFrom (inOutAdv hw 1) [] 7)) := by
        apply List.mem_flatMap.mpr
        refine ⟨6, List.mem_range.mpr (by rw [htrlen]; omega), ?_⟩
        have hout1 : S.genericContract.io.output 1 (inOutAdvT5 hw 1).args =
            some ((inOutAdvT5 hw 1).args.getD 0 0, (inOutAdvT5 hw 1).args.getD 1 0,
              (inOutAdvT5 hw 1).args.getD 2 0) := rfl
        have hin1 : S.genericContract.io.input 1 (inOutAdvT5 hw 1).args = none := rfl
        have hch : (inOutAdvT5 hw 1).args.getD 0 0 &&& 0 =
            (inOutAdvT5 hw 1).args.getD 0 0 := by
          rw [hargs0]
          rfl
        have hopneg : ¬ ((S.traceOf S.genericOs (inOutHistFrom (inOutAdv hw 1) [] 7)).op img 6 =
              some S.SOpV.released ∧
            ∃ c, (S.traceOf S.genericOs (inOutHistFrom (inOutAdv hw 1) [] 7)).ctx img 6 0 =
              some c ∧ img.decl.release c ((inOutAdvT5 hw 1).args.getD 0 0) = true) :=
          fun hh => by rw [hop6] at hh; cases hh.1
        simp only [htr6, ht5rax, hio, hout1, hin1, if_pos hch, if_neg hopneg, List.mem_append,
          List.mem_singleton]
        rw [hargs0, hargs1, hargs2]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl)))))
      refine ⟨_, _, List.mem_filter.mpr ⟨houtObs, ?_⟩⟩
      rw [hdoit, hsamp, hfixed, hvalpref]
      rfl
    have hval : (∃ b t, S.SObs.out 0 0 (S.word 1) b t ∈
        S.observe img hw 0 (S.traceOf S.genericOs (inOutHistFrom (inOutAdv hw v) [] 7))) := by
      rw [hv1]
      exact hval1
    conv_lhs => rw [if_pos hval]
  · conv_rhs => rw [if_neg hv1]
    have hv0 : v = 0 := by
      rcases hv01 with h | h
      · exact absurd h hv1
      · exact h
    have htr0 : S.traceOf S.genericOs (inOutHistFrom (inOutAdv hw 0) [] 7) =
        [(S.SState.start S.genericOs, S.SEv.exec 0 0), (inOutAdvS1, S.SEv.wait 0),
          (inOutAdvS2, S.SEv.offer 0 (inOutAdvT2.reg .rax)),
          (inOutAdvS3, S.SEv.call 0 (inOutAdvT2.reg .rax) inOutAdvT2.args 0 []),
          (inOutAdvS4 hw 0, S.SEv.exec 0 2), (inOutAdvS5 hw 0, S.SEv.exec 0 3),
          (inOutAdvS6 hw 0,
            S.SEv.call 0 ((inOutAdvT5 hw 0).reg .rax) (inOutAdvT5 hw 0).args 0 [])] := rfl
    obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6⟩ :=
      inOutAdv_steps hcode0 hcode1 hcode2 hcode3 hcode4 pow64_pair.1
    have hrun : S.SRun img S.genericOs hw (S.SState.start S.genericOs)
        (S.traceOf S.genericOs (inOutHistFrom (inOutAdv hw 0) [] 7)) (inOutAdvS7 hw 0) := by
      rw [htr0]
      exact S.SRun.cons hs0 (S.SRun.cons hs1 (S.SRun.cons hs2 (S.SRun.cons hs3
        (S.SRun.cons hs4 (S.SRun.cons hs5 (S.SRun.cons hs6 (S.SRun.nil _)))))))
    have hinOut0 : InOutState (S.SState.start S.genericOs) none :=
      ⟨S.Thread.start S.genericOs.startRegs S.genericOs.startFlags,
        fun j => start_thread j, Or.inl ⟨thread_start_facts.1, start_reg .rax, start_reg .rdx,
          start_reg .rdi, thread_start_facts.2.2.1, thread_start_facts.2.2.2.1, rfl⟩⟩
    have hrel : ∀ i, (S.traceOf S.genericOs (inOutHistFrom (inOutAdv hw 0) [] 7)).op img i ≠
        some S.SOpV.released :=
      fun i => op_ne_released_of_ann_none hann
    have hnval0 : ¬ (∃ b t, S.SObs.out 0 0 (S.word 1) b t ∈
        S.observe img hw 0 (S.traceOf S.genericOs (inOutHistFrom (inOutAdv hw 0) [] 7))) := by
      rintro ⟨b, t, hobs⟩
      have hobs2 : S.SObs.out 0 0 (S.word 1) b t ∈
          S.observations img hw 0 (S.traceOf S.genericOs (inOutHistFrom (inOutAdv hw 0) [] 7)) :=
        (List.mem_filter.mp hobs).1
      obtain ⟨i, st, k, args, r, ps, htri, hpay⟩ := observations_out hio hrel hobs2
      obtain ⟨-, -, hfactout, -⟩ := inOut_inv hcode0 hcode1 hcode2 hcode3 hcode4 hcode5
        hcrashes hfaults hcpu hsamp hspec hrun hinOut0
      obtain ⟨-, r', hgetD, hdisj⟩ := hfactout i st k args r ps htri
      rcases hdisj with hseen | ⟨i', st', args', -, hi'eq, hget0⟩
      · cases hseen
      · rw [htr0] at hi'eq
        have hi'lt : i' < 7 := by
          have hlen := (List.getElem?_eq_some_iff.mp hi'eq).1
          simp only [List.length_cons, List.length_nil] at hlen
          omega
        have hr'0 : r' = 0 := by
          rcases (show i' = 0 ∨ i' = 1 ∨ i' = 2 ∨ i' = 3 ∨ i' = 4 ∨ i' = 5 ∨ i' = 6 ∨
              7 ≤ i' by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hge
          · have hidx : ([(S.SState.start S.genericOs, S.SEv.exec 0 0), (inOutAdvS1, S.SEv.wait 0),
                (inOutAdvS2, S.SEv.offer 0 (inOutAdvT2.reg .rax)),
                (inOutAdvS3, S.SEv.call 0 (inOutAdvT2.reg .rax) inOutAdvT2.args 0 []),
                (inOutAdvS4 hw 0, S.SEv.exec 0 2), (inOutAdvS5 hw 0, S.SEv.exec 0 3),
                (inOutAdvS6 hw 0,
                  S.SEv.call 0 ((inOutAdvT5 hw 0).reg .rax) (inOutAdvT5 hw 0).args 0 [])] :
                List (S.SState × S.SEv))[0]? =
                some (S.SState.start S.genericOs, S.SEv.exec 0 0) := rfl
            rw [hidx] at hi'eq
            simp only [Option.some.injEq, Prod.mk.injEq] at hi'eq
            cases hi'eq.2
          · have hidx : ([(S.SState.start S.genericOs, S.SEv.exec 0 0), (inOutAdvS1, S.SEv.wait 0),
                (inOutAdvS2, S.SEv.offer 0 (inOutAdvT2.reg .rax)),
                (inOutAdvS3, S.SEv.call 0 (inOutAdvT2.reg .rax) inOutAdvT2.args 0 []),
                (inOutAdvS4 hw 0, S.SEv.exec 0 2), (inOutAdvS5 hw 0, S.SEv.exec 0 3),
                (inOutAdvS6 hw 0,
                  S.SEv.call 0 ((inOutAdvT5 hw 0).reg .rax) (inOutAdvT5 hw 0).args 0 [])] :
                List (S.SState × S.SEv))[1]? =
                some (inOutAdvS1, S.SEv.wait 0) := rfl
            rw [hidx] at hi'eq
            simp only [Option.some.injEq, Prod.mk.injEq] at hi'eq
            cases hi'eq.2
          · have hidx : ([(S.SState.start S.genericOs, S.SEv.exec 0 0), (inOutAdvS1, S.SEv.wait 0),
                (inOutAdvS2, S.SEv.offer 0 (inOutAdvT2.reg .rax)),
                (inOutAdvS3, S.SEv.call 0 (inOutAdvT2.reg .rax) inOutAdvT2.args 0 []),
                (inOutAdvS4 hw 0, S.SEv.exec 0 2), (inOutAdvS5 hw 0, S.SEv.exec 0 3),
                (inOutAdvS6 hw 0,
                  S.SEv.call 0 ((inOutAdvT5 hw 0).reg .rax) (inOutAdvT5 hw 0).args 0 [])] :
                List (S.SState × S.SEv))[2]? =
                some (inOutAdvS2, S.SEv.offer 0 (inOutAdvT2.reg .rax)) := rfl
            rw [hidx] at hi'eq
            simp only [Option.some.injEq, Prod.mk.injEq] at hi'eq
            cases hi'eq.2
          · have hidx : ([(S.SState.start S.genericOs, S.SEv.exec 0 0), (inOutAdvS1, S.SEv.wait 0),
                (inOutAdvS2, S.SEv.offer 0 (inOutAdvT2.reg .rax)),
                (inOutAdvS3, S.SEv.call 0 (inOutAdvT2.reg .rax) inOutAdvT2.args 0 []),
                (inOutAdvS4 hw 0, S.SEv.exec 0 2), (inOutAdvS5 hw 0, S.SEv.exec 0 3),
                (inOutAdvS6 hw 0,
                  S.SEv.call 0 ((inOutAdvT5 hw 0).reg .rax) (inOutAdvT5 hw 0).args 0 [])] :
                List (S.SState × S.SEv))[3]? =
                some (inOutAdvS3, S.SEv.call 0 (inOutAdvT2.reg .rax) inOutAdvT2.args 0 []) := rfl
            rw [hidx] at hi'eq
            simp only [Option.some.injEq, Prod.mk.injEq, S.SEv.call.injEq] at hi'eq
            obtain ⟨-, -, -, hr'eq, -⟩ := hi'eq.2
            omega
          · have hidx : ([(S.SState.start S.genericOs, S.SEv.exec 0 0), (inOutAdvS1, S.SEv.wait 0),
                (inOutAdvS2, S.SEv.offer 0 (inOutAdvT2.reg .rax)),
                (inOutAdvS3, S.SEv.call 0 (inOutAdvT2.reg .rax) inOutAdvT2.args 0 []),
                (inOutAdvS4 hw 0, S.SEv.exec 0 2), (inOutAdvS5 hw 0, S.SEv.exec 0 3),
                (inOutAdvS6 hw 0,
                  S.SEv.call 0 ((inOutAdvT5 hw 0).reg .rax) (inOutAdvT5 hw 0).args 0 [])] :
                List (S.SState × S.SEv))[4]? =
                some (inOutAdvS4 hw 0, S.SEv.exec 0 2) := rfl
            rw [hidx] at hi'eq
            simp only [Option.some.injEq, Prod.mk.injEq] at hi'eq
            cases hi'eq.2
          · have hidx : ([(S.SState.start S.genericOs, S.SEv.exec 0 0), (inOutAdvS1, S.SEv.wait 0),
                (inOutAdvS2, S.SEv.offer 0 (inOutAdvT2.reg .rax)),
                (inOutAdvS3, S.SEv.call 0 (inOutAdvT2.reg .rax) inOutAdvT2.args 0 []),
                (inOutAdvS4 hw 0, S.SEv.exec 0 2), (inOutAdvS5 hw 0, S.SEv.exec 0 3),
                (inOutAdvS6 hw 0,
                  S.SEv.call 0 ((inOutAdvT5 hw 0).reg .rax) (inOutAdvT5 hw 0).args 0 [])] :
                List (S.SState × S.SEv))[5]? =
                some (inOutAdvS5 hw 0, S.SEv.exec 0 3) := rfl
            rw [hidx] at hi'eq
            simp only [Option.some.injEq, Prod.mk.injEq] at hi'eq
            cases hi'eq.2
          · have hidx : ([(S.SState.start S.genericOs, S.SEv.exec 0 0), (inOutAdvS1, S.SEv.wait 0),
                (inOutAdvS2, S.SEv.offer 0 (inOutAdvT2.reg .rax)),
                (inOutAdvS3, S.SEv.call 0 (inOutAdvT2.reg .rax) inOutAdvT2.args 0 []),
                (inOutAdvS4 hw 0, S.SEv.exec 0 2), (inOutAdvS5 hw 0, S.SEv.exec 0 3),
                (inOutAdvS6 hw 0,
                  S.SEv.call 0 ((inOutAdvT5 hw 0).reg .rax) (inOutAdvT5 hw 0).args 0 [])] :
                List (S.SState × S.SEv))[6]? =
                some (inOutAdvS6 hw 0,
                  S.SEv.call 0 ((inOutAdvT5 hw 0).reg .rax) (inOutAdvT5 hw 0).args 0 []) := rfl
            rw [hidx] at hi'eq
            simp only [Option.some.injEq, Prod.mk.injEq, S.SEv.call.injEq] at hi'eq
            obtain ⟨-, -, -, hr'eq, -⟩ := hi'eq.2
            cases hr'eq
          · omega
        rw [hr'0, hpay] at hgetD
        have hw0 : S.word 0 = 0 := rfl
        have hw1 : S.word 1 = 1 := rfl
        rw [hw0, hw1] at hgetD
        omega
    have hnval : ¬ (∃ b t, S.SObs.out 0 0 (S.word 1) b t ∈
        S.observe img hw 0 (S.traceOf S.genericOs (inOutHistFrom (inOutAdv hw v) [] 7))) := by
      rw [hv0]
      exact hnval0
    conv_lhs => rw [if_neg hnval]

/-- NV:235 index `2` (`ProbSecure`): the labelled gadget at level `0` with the
    two blind adversaries answering the input call `1` and `0`. -/
theorem ref235_2 {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    (hacc : M.accepts (rText [.label 0 1, .switch 20002 20002]) = false)
    (hforms : M.srules.forms (rText [.label 0 1, .switch 20002 20002]) =
      [rText [.label 0 1, .switch 20002 20002]])
    (hT : M.srules.template (rText [.label 0 1, .switch 20002 20002]) = inOutTemplate) :
    ∃ os hw, ¬ M.accepts (rText [.label 0 1, .switch 20002 20002]) ∧
      WellFormedText (rText [.label 0 1, .switch 20002 20002]) ∧
      M.hwOkS (rText [.label 0 1, .switch 20002 20002]) hw ∧
      S.OsOk (M.scontract (rText [.label 0 1, .switch 20002 20002])) os ∧
      ¬ (sImageList (M.simage (rText [.label 0 1, .switch 20002 20002])) os hw).getD 2 True := by
  obtain ⟨hprint, -, hos, hdur, hentry⟩ := label_tag_facts (n := 20002)
  obtain ⟨hw, hhw, hcrashes, hfaults, hcpu, hsamp, hspec, -, hdoit, hfixed, hvalpref,
    hio, hql, hann, hcode0, hcode1, hcode2, hcode3, hcode4, hcode5⟩ :=
    ref235_secure_setup hE (by omega) hforms hT
  have hrandom : ∀ q, (M.simage (rText [.label 0 1, .switch 20002 20002])).decl.random q = [] :=
    label_decl_random hprint
  refine ⟨S.genericOs, hw, by rw [hacc]; exact Bool.false_ne_true, rText_wellFormed hprint
    (declsWF_switch_append (ds := [.label 0 1]) (n := 20002) hprint hentry (by omega) declsWF_label)
    (rText_entries hprint hentry), hhw, rText_osOk_generic hprint hos hdur, ?_⟩
  intro hget
  have hprob := hget 0 (inOutAdv hw 1) (inOutAdv hw 0)
    (inOutAdv_valid hio hrandom hcode0 hcode1 hcode2 hcode3 hcode4 pow64_pair.2)
    (inOutAdv_valid hio hrandom hcode0 hcode1 hcode2 hcode3 hcode4 pow64_pair.1)
    (inOutAdv_blind hio hrandom hql 1 1) (inOutAdv_blind hio hrandom hql 0 0)
    (inOutAdv_blind hio hrandom hql 1 0) 7
    (fun p : List S.SObs × List (Nat → Prop) =>
      ∃ b t, S.SObs.out 0 0 (S.word 1) b t ∈ p.1)
  have he1 := inOutAdv_probS hio hql hrandom hann hcode0 hcode1 hcode2 hcode3 hcode4 hcode5
    hcrashes hfaults hcpu hsamp hspec hdoit hfixed hvalpref (v := 1) (Or.inl rfl)
  have he0 := inOutAdv_probS hio hql hrandom hann hcode0 hcode1 hcode2 hcode3 hcode4 hcode5
    hcrashes hfaults hcpu hsamp hspec hdoit hfixed hvalpref (v := 0) (Or.inr rfl)
  rw [if_pos rfl] at he1
  rw [if_neg (by omega : ¬ (0 : Nat) = 1)] at he0
  exact one_ne_zero (he1.symm.trans (hprob.trans he0))

end Gabbro.Core.Goal.M1.RefS
