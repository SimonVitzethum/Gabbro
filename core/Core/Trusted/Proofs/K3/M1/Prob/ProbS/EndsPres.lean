module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.EndsHist
public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.EndsExec

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Preservation of the history invariant of `p_ends` (assignment K3-W9) along a valid
  adversary's filled pick: the drawn answer and saved registers, the step bound off the long
  loop, and the absence of a stopped context.
-/

/-- Appending a choice that is no stop call and no trap keeps a history unstopped, given a
    live thread `0` of context `0` at the end of the history and no other thread after it. -/
theorem stopped_append {img : S.SImage} {os : S.Os} {h : List S.SChoice} {ch : S.SChoice}
    (hstop : ¬ S.StoppedS img os 0 h)
    (hex : ∃ t, (S.lastS os h).threads 0 = some t ∧ img.decl.ctxOf t.entry = some 0)
    (honly : ∀ j, j ≠ 0 → ch.2.threads j = none)
    (hch : (∀ j k n args r ps, ch.1 = some (.call k n args r ps) →
      os.stops n args ≠ some j) ∧ ∀ k, ch.1 ≠ some (.trap k)) :
    ¬ S.StoppedS img os 0 (h ++ [ch]) := by
  rintro ⟨j, t, hj, hctx, i, ch', hi, hstopcall, u, hpre, hpre2⟩
  have hlast : S.lastS os (h ++ [ch]) = ch.2 := by
    simp only [S.lastS, List.getLast?_append, List.getLast?_singleton, Option.map_some,
      Option.getD_some] <;> rfl
  rw [hlast] at hj
  have hlen : i < (h ++ [ch]).length := (List.getElem?_eq_some_iff.mp hi).1
  by_cases hi2 : i < h.length
  · apply hstop
    obtain ⟨t0, ht0, hctx0⟩ := hex
    have hj0 : j = 0 := by
      by_contra hj0
      rw [honly j hj0] at hj
      cases hj
    subst hj0
    refine ⟨0, t0, ht0, hctx0, i, ch', ?_, ?_, u, ?_, hpre2⟩
    · rwa [List.getElem?_append_left hi2] at hi
    · rcases hstopcall with ⟨k, n, args, r, ps, hch1, hstops⟩ | ⟨k, hch1⟩
      · exact Or.inl ⟨k, n, args, r, ps, hch1, hstops⟩
      · exact Or.inr ⟨k, hch1⟩
    · have htake : (h ++ [ch]).take i = h.take i :=
        List.take_append_of_le_length (by omega)
      rw [htake] at hpre
      exact hpre
  · have hilen : i = h.length := by
      simp only [List.length_append, List.length_singleton] at hlen
      omega
    subst hilen
    rw [List.getElem?_append_right (by simp)] at hi
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    rcases hstopcall with ⟨k, n, args, r, ps, hch1, hstops⟩ | ⟨k, hch1⟩
    · exact hch.1 j k n args r ps hch1 hstops
    · exact hch.2 k hch1

/-- The random declaration of `p_ends`: question `0` is a fair coin, others are not random. -/
theorem ends_random_decl {M : CodeModel} (hf : M.srules.forms p_ends = [p_ends]) :
    ∀ q, (M.simage p_ends).decl.random q = if q = 0 then [1, 1] else [] := by
  intro q
  have himage : (M.simage p_ends).decl.random q = (Decl.ofText p_ends).random q := rfl
  rw [himage]
  by_cases hq : q = 0
  · subst hq
    exact pEnds_decl.2
  · have h0q : (0 : Nat) ≠ q := fun hh => hq hh.symm
    simp only [p_ends, decl_random_printTextOf pEnds_declPrintable pEnds_textOk pEnds_ne]
    simp only [pEndsD, hq, h0q, List.foldl_cons, List.foldl_nil, ↓reduceIte]

/-- One filled pick of a valid adversary preserves the history invariant of `p_ends`. -/
theorem endsHistInv_preserved {M : CodeModel} {os : S.Os} {hw : S.SHw}
    (hE : M.elaborate = elaborateText)
    (hf : M.srules.forms p_ends = [p_ends]) (ht : M.srules.template p_ends = endsTemplate)
    (hos : S.OsOk S.genericContract os) (hos0 : S.OsOk (M.scontract p_ends) os)
    (hhw : M.hwOkS p_ends hw) {A : S.SAdversary} (hvalid : S.ValidS (M.simage p_ends) os hw A)
    {h : List S.SChoice} {d : Nat}
    (hinv : endsHistInv (M := M) (os := os) (hw := hw) A h)
    (hd : Ref.Drawable (S.drawS (M.simage p_ends) (A h)) d) :
    endsHistInv (M := M) (os := os) (hw := hw) A
      (h ++ [S.pickS (M.simage p_ends) os hw A h d]) := by
  obtain ⟨hreach, hinv0, hcomp, hstop⟩ := hinv
  obtain ⟨t, ht0⟩ := hinv0.2.1
  obtain ⟨hentry, hbuf, hrip16, hblocked, hdonei, hrdi, hrax2, hrax8, hrax15, hr12i,
    hraxlt, hrbx, hflags6, hloopi⟩ := hinv0.2.2 t ht0
  obtain ⟨haiff, hav, harax, har12, haloop, hsteps⟩ := hcomp t ht0
  have hio : (M.simage p_ends).io = S.genericContract.io := by
    have h := (scontract_generic (M := M) pEnds_text.2.2.1 pEnds_text.2.2.2.2).1
    exact h
  have hcpu : hw.cpuFaults = false :=
    (hwOkS_facts (M := M) (p := p_ends)
      (by simp only [CodeModel.rowsOfS, ends_rowsOf hE]) hhw).1
  have hctx0 : (M.simage p_ends).decl.ctxOf 0 = some 0 := by
    rw [show (M.simage p_ends).decl = M.sdeclOf p_ends from rfl]
    simp only [sdeclOf_ctxOf_single (M := M) pEnds_text.2.2.2.1, ↓reduceIte]
  have hsys := ends_syscall_rax hf ht hrax2 hrax8 hrax15 hrip16
  have hstops_ne : ∀ {n : Nat}, n ≠ 8 → ∀ args j, os.stops n args ≠ some j := by
    intro n hn args j hstop
    have h1 := ((hos.stops n args j).mp hstop).1
    exact hn (beq_iff_eq.mp h1)
  have hspawn_none : ∀ {n : Nat}, n ≠ 3 → ∀ args, os.spawn n args = none := by
    intro n hn args
    cases hsp : os.spawn n args with
    | none => rfl
    | some e =>
        have h1 := (hos.spawns n args e.1 e.2 (by rw [hsp])).1
        exact absurd h1 hn
  have hblocks0 : os.blocks 0 t.args = true := by
    rw [hos.blocksAgree]
    rfl
  have hreach' : S.ReachedS (M.simage p_ends) os hw A
      (h ++ [S.pickS (M.simage p_ends) os hw A h d]) :=
    ReachedG.step d hd hreach
  have hlast : S.lastS os (h ++ [S.pickS (M.simage p_ends) os hw A h d]) =
      (S.pickS (M.simage p_ends) os hw A h d).2 := by
    simp only [S.lastS, List.getLast?_append, List.getLast?_singleton, Option.map_some,
      Option.getD_some] <;> rfl
  by_cases hfrozen : S.beforeHwS h = h
  · have hinv0' : endsInv (S.lastS os h) := by
      rw [← hfrozen]
      exact hinv0
    have ht0' : (S.lastS os h).threads 0 = some t := by
      rw [← hfrozen]
      exact ht0
    rw [hfrozen] at haiff hav harax har12 haloop hsteps
    have hnotbad : ∀ c ∈ h, c.1 ≠ some .crash ∧ ∀ a v, c.1 ≠ some (.fault a v) := by
      have hlt : ∀ {l : List S.SChoice},
          (∃ ch ∈ l, ch.1 = some .crash ∨ ∃ a v, ch.1 = some (.fault a v)) →
          S.beforeHwS l ≠ l := by
        intro l hl
        induction l with
        | nil =>
            obtain ⟨ch, hch, -⟩ := hl
            cases hch
        | cons x xs ih =>
            cases hx : x.1 with
            | none =>
                simp only [S.beforeHwS, List.takeWhile_cons, hx, if_true]
                intro heq
                apply ih
                · obtain ⟨ch, hch, hbad⟩ := hl
                  refine ⟨ch, ?_, hbad⟩
                  simp only [List.mem_cons] at hch
                  rcases hch with rfl | hch
                  · rw [hx] at hbad
                    rcases hbad with hbad | ⟨a, v, hbad⟩ <;> cases hbad
                  · exact hch
                · exact congrArg List.tail heq
            | some e =>
                cases e with
                | crash =>
                    simp only [S.beforeHwS, List.takeWhile_cons, hx, Bool.false_eq_true,
                      ↓reduceIte]
                    intro heq
                    cases heq
                | fault a' v =>
                    simp only [S.beforeHwS, List.takeWhile_cons, hx, Bool.false_eq_true,
                      ↓reduceIte]
                    intro heq
                    cases heq
                | _ =>
                    simp only [S.beforeHwS, List.takeWhile_cons, hx, if_true]
                    intro heq
                    apply ih
                    · obtain ⟨ch, hch, hbad⟩ := hl
                      refine ⟨ch, ?_, hbad⟩
                      simp only [List.mem_cons] at hch
                      rcases hch with rfl | hch
                      · rw [hx] at hbad
                        rcases hbad with hbad | ⟨a, v, hbad⟩ <;>
                          simp only [Option.some.injEq] at hbad <;> cases hbad
                      · exact hch
                    · exact congrArg List.tail heq
      intro c hc
      by_contra hbad
      exact (hlt ⟨c, hc, by
        push_neg at hbad
        by_cases hc1 : c.1 = some .crash
        · exact Or.inl hc1
        · exact Or.inr (hbad hc1)⟩) hfrozen
    have hstepvalid := hvalid.2 h d hreach hd
    rcases hstepvalid with ⟨h1none, h2last⟩ | ⟨e, he1, hstep⟩
    · have hpick : S.pickS (M.simage p_ends) os hw A h d = (none, S.lastS os h) :=
        Prod.ext h1none h2last
      have hpicknotbad : (S.pickS (M.simage p_ends) os hw A h d).1 ≠ some .crash ∧
          ∀ a v, (S.pickS (M.simage p_ends) os hw A h d).1 ≠ some (.fault a v) := by
        refine ⟨fun hh => ?_, fun a v hh => ?_⟩ <;> rw [h1none] at hh <;> cases hh
      have hbefore : S.beforeHwS (h ++ [S.pickS (M.simage p_ends) os hw A h d]) =
          h ++ [S.pickS (M.simage p_ends) os hw A h d] :=
        (beforeHwS_append hnotbad hpicknotbad).trans (congrArg (· ++ _) hfrozen)
      have hlast : S.lastS os (h ++ [S.pickS (M.simage p_ends) os hw A h d]) =
          (S.pickS (M.simage p_ends) os hw A h d).2 := by
        simp only [S.lastS, List.getLast?_append, List.getLast?_singleton, Option.map_some,
          Option.getD_some] <;> rfl
      have hfa : S.firstAnswerS (M.simage p_ends) 0
          (h ++ [S.pickS (M.simage p_ends) os hw A h d]) =
          S.firstAnswerS (M.simage p_ends) 0 h := by
        rw [firstAnswerS_append, h1none]
        simp only [Option.or_none]
      have hsteps_eq : S.stepsOfS (M.simage p_ends) os 0
          (h ++ [S.pickS (M.simage p_ends) os hw A h d]) =
          S.stepsOfS (M.simage p_ends) os 0 h := by
        rw [stepsOfS_append]
        simp only [h1none, Option.bind_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      refine ⟨hreach', ?_, ?_, ?_⟩
      · rw [hbefore, hlast, hpick]
        exact hinv0'
      · intro tt htt
        rw [hbefore, hlast, hpick] at htt
        have htt0 : (S.lastS os h).threads 0 = some tt := htt
        rw [ht0'] at htt0
        cases htt0
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · skip
          rw [hbefore, hfa]
          exact haiff
        · intro v hv
          skip
          exact hav v (by rw [hbefore, hfa] at hv; exact hv)
        · intro v hv _ _
          skip
          exact harax v (by rw [hbefore, hfa] at hv; exact hv) (by assumption) (by assumption)
        · intro v hv _
          skip
          exact har12 v (by rw [hbefore, hfa] at hv; exact hv) (by assumption)
        · intro hr1 hd1
          have h1 := haloop hr1 hd1
          rw [hbefore, hfa]
          exact h1
        · intro hane
          skip
          have hane_old : S.firstAnswerS (M.simage p_ends) 0 h ≠ some 1 := by
            intro hh
            apply hane
            rwa [hbefore, hfa]
          rw [hbefore, hsteps_eq]
          exact hsteps hane_old
      · rw [hbefore]
        have hstop' : ¬ S.StoppedS (M.simage p_ends) os 0 h := by
          rw [← hfrozen]
          exact hstop
        have hctx0' : (M.simage p_ends).decl.ctxOf t.entry = some 0 := by
          rw [hentry]
          exact hctx0
        have hch : (∀ j k n args r ps,
              (S.pickS (M.simage p_ends) os hw A h d).1 = some (.call k n args r ps) →
              os.stops n args ≠ some j) ∧
            ∀ k, (S.pickS (M.simage p_ends) os hw A h d).1 ≠ some (.trap k) := by
          refine ⟨fun j k n args r ps hh _ => ?_, fun k hh => ?_⟩ <;>
            rw [h1none] at hh <;> cases hh
        exact stopped_append hstop' ⟨t, ht0', hctx0'⟩
          (fun j hj => by rw [hpick]; exact hinv0'.1 j hj) hch
    · have hlt : t.rip < endsTemplate.length := by
        rw [endsTemplate_length]
        omega
      obtain ⟨icode, hicode⟩ : ∃ i, (M.simage p_ends).code t.rip = some i :=
        ⟨(endsTemplate[t.rip]'hlt).1, by
          rw [ends_image_code hf ht]
          simp only [List.getElem?_eq_getElem hlt, Option.map_some]⟩
      have hreg : ∀ {a i}, (M.simage p_ends).code a = some i → RegInstr i := by
        intro a i hi
        rw [ends_image_code hf ht] at hi
        cases hget : endsTemplate[a]? with
        | none =>
            simp only [hget, Option.map_none] at hi
            cases hi
        | some x =>
            simp only [hget, Option.map_some, Option.some.injEq] at hi
            apply endsTemplate_kind
            rw [← hi]
            exact List.mem_map.mpr ⟨x, List.mem_iff_getElem?.2 ⟨a, hget⟩, rfl⟩
      have hctx_of_t : (M.simage p_ends).decl.ctxOf t.entry = some 0 := by
        rw [hentry]
        exact hctx0
      generalize hgen2 : (S.pickS (M.simage p_ends) os hw A h d).2 = st' at hstep
      cases hstep with
      | exec hk hdonex hblockedx hcodei henc hexec hbl hmf hsp =>
          rename_i k tt t'' i m'
          have hk0 : k = 0 := by
            by_cases hk0 : k = 0
            · exact hk0
            · rw [hinv0'.1 k hk0] at hk
              cases hk
          subst hk0
          rw [ht0'] at hk
          have htt : tt = t := by
            injection hk with hk'
            exact hk'.symm
          subst htt
          have hpicknotbad : (S.pickS (M.simage p_ends) os hw A h d).1 ≠ some .crash ∧
              ∀ a v, (S.pickS (M.simage p_ends) os hw A h d).1 ≠ some (.fault a v) := by
            refine ⟨fun hh => ?_, fun a v hh => ?_⟩ <;> rw [he1] at hh <;>
              simp only [Option.some.injEq] at hh <;> cases hh
          have hbefore : S.beforeHwS (h ++ [S.pickS (M.simage p_ends) os hw A h d]) =
              h ++ [S.pickS (M.simage p_ends) os hw A h d] := by
            rw [beforeHwS_append hnotbad hpicknotbad, hfrozen]
          have hinv_next : endsInv (S.lastS os (S.beforeHwS
              (h ++ [S.pickS (M.simage p_ends) os hw A h d]))) := by
            rw [hbefore, hlast, hgen2]
            exact endsInv_step hE hf ht hos0 hhw hinv0'
              (S.SStep.exec ht0' hdonex hblockedx hcodei henc hexec hbl hmf hsp)
          have hfa : S.firstAnswerS (M.simage p_ends) 0
              (S.beforeHwS (h ++ [S.pickS (M.simage p_ends) os hw A h d])) =
              S.firstAnswerS (M.simage p_ends) 0 h := by
            rw [hbefore]
            simp only [firstAnswerS_append, he1, Option.or_none]
          have hsnew : S.stepsOfS (M.simage p_ends) os 0
              (S.beforeHwS (h ++ [S.pickS (M.simage p_ends) os hw A h d])) =
              S.stepsOfS (M.simage p_ends) os 0 h + 1 := by
            rw [hbefore, stepsOfS_append]
            simp only [he1, S.SEv.thread, ht0', hentry, hctx0, Option.bind_some,
              beq_self_eq_true, ↓reduceIte]
          refine ⟨hreach', hinv_next, ?_, ?_⟩
          · intro tt htt
            rw [hbefore, hlast] at htt
            have ht''0 : (S.pickS (M.simage p_ends) os hw A h d).2.threads 0 =
                some t'' := by
              rw [hgen2]
              rfl
            rw [ht''0] at htt
            cases htt
            exact endsHistInv_exec hf ht hcodei hexec (hinv0'.2.2 tt ht0')
              ⟨haiff, hav, harax, har12, haloop, hsteps⟩ hfa hsnew hdonex hblockedx
          · rw [hbefore]
            have hstop' : ¬ S.StoppedS (M.simage p_ends) os 0 h := by
              rw [← hfrozen]
              exact hstop
            have hch : (∀ j k n args r ps,
                  (S.pickS (M.simage p_ends) os hw A h d).1 = some (.call k n args r ps) →
                  os.stops n args ≠ some j) ∧
                ∀ k, (S.pickS (M.simage p_ends) os hw A h d).1 ≠ some (.trap k) := by
              refine ⟨fun j k n args r ps hh _ => ?_, fun k hh => ?_⟩ <;>
                rw [he1] at hh <;> simp only [Option.some.injEq] at hh <;> cases hh
            have honly : ∀ j, j ≠ 0 →
                (S.pickS (M.simage p_ends) os hw A h d).2.threads j = none := by
              intro j hj
              rw [hgen2]
              simp only [hj, ↓reduceIte]
              exact hinv0'.1 j hj
            exact stopped_append (ch := S.pickS (M.simage p_ends) os hw A h d)
              hstop' ⟨tt, ht0', hctx_of_t⟩ honly hch
      | call hk hdonex hcodei hstops hspawn hbuflim hblocks hrbound hbytes hans =>
          rename_i k r tt ps
          have hk0 : k = 0 := by
            by_cases hk0 : k = 0
            · exact hk0
            · rw [hinv0'.1 k hk0] at hk
              cases hk
          subst hk0
          rw [ht0'] at hk
          have htt : t = tt := Option.some.inj hk
          subst htt
          have hps : ps = [] := os_ps_nil hos _ _ _ _ _ _ hans
          subst hps
          have hrip27 : t.rip = 2 ∨ t.rip = 8 ∨ t.rip = 15 := by
            have hcases : t.rip = 0 ∨ t.rip = 1 ∨ t.rip = 2 ∨ t.rip = 3 ∨ t.rip = 4 ∨
                t.rip = 5 ∨ t.rip = 6 ∨ t.rip = 7 ∨ t.rip = 8 ∨ t.rip = 9 ∨ t.rip = 10 ∨
                t.rip = 11 ∨ t.rip = 12 ∨ t.rip = 13 ∨ t.rip = 14 ∨ t.rip = 15 ∨
                t.rip = 16 := by omega
            rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
              rw [ends_code_table hf ht, h] at hcodei <;>
              simp only [↓reduceIte, Option.some.injEq] at hcodei
            all_goals first
              | exact Or.inl h
              | exact Or.inr (Or.inl h)
              | exact Or.inr (Or.inr h)
              | cases hcodei
          obtain ⟨t'', ht''0, -, hrip'', hdone'', hblocked'', -, hflags'', hrax'', hregq,
            honly''⟩ :=
            call_props hos hio hinv0'.1 ht0' (hsys hcodei)
              (S.SStep.call ht0' hdonex hcodei hstops hspawn hbuflim hblocks hrbound hbytes hans)
          have ht'0 : (S.pickS (M.simage p_ends) os hw A h d).2.threads 0 = some t'' := by
            rw [hgen2]
            exact ht''0
          have hbefore : S.beforeHwS (h ++ [S.pickS (M.simage p_ends) os hw A h d]) =
              h ++ [S.pickS (M.simage p_ends) os hw A h d] := by
            have hpicknotbad : (S.pickS (M.simage p_ends) os hw A h d).1 ≠ some .crash ∧
                ∀ a v, (S.pickS (M.simage p_ends) os hw A h d).1 ≠ some (.fault a v) := by
              refine ⟨fun hh => ?_, fun a v hh => ?_⟩ <;> rw [he1] at hh <;>
                simp only [Option.some.injEq] at hh <;> cases hh
            rw [beforeHwS_append hnotbad hpicknotbad, hfrozen]
          have hinv_next : endsInv (S.lastS os (S.beforeHwS
              (h ++ [S.pickS (M.simage p_ends) os hw A h d]))) := by
            rw [hbefore, hlast, hgen2]
            exact endsInv_step hE hf ht hos0 hhw hinv0'
              (S.SStep.call ht0' hdonex hcodei hstops hspawn hbuflim hblocks hrbound hbytes hans)
          by_cases hdraw : S.drawS (M.simage p_ends) (A h) = some [1, 1]
          · have hAhreg : ∃ ce cs, A h = (ce, cs) := ⟨(A h).1, (A h).2, Prod.ext rfl rfl⟩
            obtain ⟨ce, cs, hAh⟩ := hAhreg
            have hAhcall : ∃ k n args r0 ps0,
                (A h).1 = some (.call k n args r0 ps0) := by
              cases ce with
              | none =>
                  exfalso
                  have hdraw2 : S.drawS (M.simage p_ends) (A h) = none := by
                    rw [hAh]
                    rfl
                  rw [hdraw] at hdraw2
                  cases hdraw2
              | some e0 =>
                  cases e0 with
                  | call k n args r0 ps0 => exact ⟨k, n, args, r0, ps0, by rw [hAh]⟩
                  | _ =>
                      exfalso
                      have hdraw2 : S.drawS (M.simage p_ends) (A h) = none := by
                        rw [hAh]
                        rfl
                      rw [hdraw] at hdraw2
                      cases hdraw2
            obtain ⟨k0, n0, args0, r0, ps0, hAh1⟩ := hAhcall
            have hinput : (M.simage p_ends).io.input n0 args0 = some 0 ∧ n0 = 0 := by
              have hdraw2 : (match (M.simage p_ends).io.input n0 args0 with
                  | some q => if (M.simage p_ends).decl.random q = [] then none
                    else some ((M.simage p_ends).decl.random q)
                  | none => none) = some [1, 1] := by
                have htmp := hdraw
                simp only [S.drawS, hAh1] at htmp
                exact htmp
              cases hin : (M.simage p_ends).io.input n0 args0 with
              | none =>
                  simp only [hin] at hdraw2
                  cases hdraw2
              | some q =>
                  simp only [hin] at hdraw2
                  by_cases hrand : (M.simage p_ends).decl.random q = []
                  · simp only [hrand, ↓reduceIte] at hdraw2
                    cases hdraw2
                  · simp only [hrand, ↓reduceIte, Option.some.injEq] at hdraw2
                    rw [ends_random_decl hf] at hdraw2
                    by_cases hq : q = 0
                    · subst hq
                      refine ⟨rfl, ?_⟩
                      by_cases hn : n0 = 0
                      · exact hn
                      · exfalso
                        rw [hio] at hin
                        simp only [S.genericContract, hn, ↓reduceIte] at hin
                        cases hin
                    · simp only [hq, ↓reduceIte] at hdraw2
                      cases hdraw2
            obtain ⟨hinput, hn0⟩ := hinput
            have hinj : k0 = 0 ∧ n0 = t.reg .rax ∧ args0 = t.args ∧ d = r ∧ ps0 = [] := by
              have h1 := he1
              simp only [S.pickS, hdraw, S.fillS, hAh1] at h1
              split at h1
              · simp only [Option.some.injEq, S.SEv.call.injEq] at h1
                obtain ⟨hk0c, hn0c, hargsc, hdc, hpsc⟩ := h1
                exact ⟨hk0c, hn0c, hargsc, hdc, hpsc⟩
              · rename_i hth0
                rw [hAh1] at h1
                simp only [Option.some.injEq, S.SEv.call.injEq] at h1
                obtain ⟨hk0c, -, -, -, -⟩ := h1
                subst hk0c
                rw [ht0'] at hth0
                cases hth0
            obtain ⟨rfl, hn0c, rfl, rfl, rfl⟩ := hinj
            have hpickf : S.pickS (M.simage p_ends) os hw A h d =
                (some (.call 0 0 t.args d []),
                  S.callState os hw (S.lastS os h) 0 t d []) := by
              simp only [S.pickS, hdraw, S.fillS, hAh1, ht0']
              rw [hn0]
            have hrax0 : t.reg .rax = 0 := by
              rw [← hn0c]
              exact hn0
            have hrip2 : t.rip = 2 := by
              rcases hrip27 with h8 | h8 | h8
              · exact h8
              · exfalso
                have h4 := hrax8 h8
                omega
              · exfalso
                have h1 := hrax15 h8
                omega
            have hrdi0 : t.reg .rdi = 0 := hrdi (by omega)
            have hinput0 : (M.simage p_ends).io.input 0 t.args = some 0 := by
              have hgetd : t.args.getD 0 0 = 0 := hrdi0
              rw [hio]
              exact congrArg some hgetd
            have hafnone : S.firstAnswerS (M.simage p_ends) 0 h = none :=
              haiff.mpr (by omega)
            have hfa : S.firstAnswerS (M.simage p_ends) 0
                (S.beforeHwS (h ++ [S.pickS (M.simage p_ends) os hw A h d])) = some d := by
              rw [hbefore]
              simp only [firstAnswerS_append, hpickf, hinput0, hafnone, Option.none_or,
                ↓reduceIte]
            have hd01 : d = 0 ∨ d = 1 := by
              have hlt2 : d < 2 := (hd _ hdraw).1
              omega
            have hsnew : S.stepsOfS (M.simage p_ends) os 0
                (S.beforeHwS (h ++ [S.pickS (M.simage p_ends) os hw A h d])) =
                S.stepsOfS (M.simage p_ends) os 0 (S.beforeHwS h) + 1 := by
              rw [hbefore, hfrozen, stepsOfS_append]
              simp only [hpickf, S.SEv.thread, ht0', hentry, hctx0, Option.bind_some,
                beq_self_eq_true, ↓reduceIte]
            have hrip3 : t''.rip = 3 := by
              rw [hrip'', hrip2]
            refine ⟨hreach', hinv_next, ?_, ?_⟩
            · intro tt htt
              rw [hbefore, hlast] at htt
              rw [ht'0] at htt
              cases htt
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
              · constructor
                · intro hnone
                  rw [hfa] at hnone
                  cases hnone
                · intro hr1
                  omega
              · intro v hv
                rw [hfa] at hv
                simp only [Option.some.injEq] at hv
                subst hv
                exact hd01
              · intro v hv _ _
                rw [hfa] at hv
                simp only [Option.some.injEq] at hv
                subst hv
                rw [hrax'']
                exact Nat.mod_eq_of_lt (lt_two_pow64 d (by
                  rcases hd01 with rfl | rfl <;> omega))
              · intro v _ hr1
                exfalso
                omega
              · intro hr1 _
                exfalso
                omega
              · intro hane
                have hane_old : S.firstAnswerS (M.simage p_ends) 0 h ≠ some 1 := by
                  rw [hafnone]
                  intro hh
                  cases hh
                have hb_old := hsteps hane_old
                have hblocks0' : os.blocks (t.reg .rax) t.args = true := by
                  rw [hrax0]
                  exact hblocks0
                have hblockedtrue : t.blocked = true := (hblocks hblocks0').1
                rw [hblockedtrue] at hb_old
                simp only [↓reduceIte] at hb_old
                rw [hblocked'']
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [hfrozen] at hsnew
                rw [hsnew]
                exact Nat.le_trans (Nat.add_le_add_right hb_old 1)
                  (le_of_eq (by rw [hrip'']; rfl))
            · rw [hbefore]
              have hstop' : ¬ S.StoppedS (M.simage p_ends) os 0 h := by
                rw [← hfrozen]
                exact hstop
              have hch : (∀ j k n args r ps,
                    (S.pickS (M.simage p_ends) os hw A h d).1 = some (.call k n args r ps) →
                    os.stops n args ≠ some j) ∧
                  ∀ k, (S.pickS (M.simage p_ends) os hw A h d).1 ≠ some (.trap k) := by
                refine ⟨fun j k n args r ps hh hst => ?_, fun k hh => ?_⟩
                · rw [hpickf] at hh
                  simp only [Option.some.injEq, S.SEv.call.injEq] at hh
                  obtain ⟨-, hn0c2, -, -, -⟩ := hh
                  exact hstops_ne (n := n) (by omega) _ _ hst
                · rw [hpickf] at hh
                  simp only [Option.some.injEq] at hh
                  cases hh
              have honly : ∀ j, j ≠ 0 →
                  (S.pickS (M.simage p_ends) os hw A h d).2.threads j = none := by
                intro j hj
                rw [hgen2]
                exact honly'' j hj
              exact stopped_append (ch := S.pickS (M.simage p_ends) os hw A h d)
                hstop' ⟨t, ht0', hctx_of_t⟩ honly hch
          · have hrip8or15 : t.rip = 8 ∨ t.rip = 15 := by
              rcases hrip27 with h8 | h8 | h8
              · exfalso
                have hrax0 : t.reg .rax = 0 := hrax2 h8
                have hrdi0 : t.reg .rdi = 0 := hrdi (by omega)
                have hinput0 : (M.simage p_ends).io.input 0 t.args = some 0 := by
                  have hgetd : t.args.getD 0 0 = 0 := hrdi0
                  rw [hio]
                  exact congrArg some hgetd
                by_cases hd2 : S.drawS (M.simage p_ends) (A h) = none
                · have hpickf : S.pickS (M.simage p_ends) os hw A h d = A h := by
                    simp only [S.pickS, hd2]
                  rw [hpickf] at he1
                  have hdrawsome : S.drawS (M.simage p_ends) (A h) = some [1, 1] := by
                    simp only [S.drawS, he1, hrax0, hinput0, ends_random_decl hf,
                      ↓reduceIte]
                    rfl
                  rw [hdrawsome] at hd2
                  cases hd2
                · obtain ⟨ws, hws⟩ : ∃ ws, S.drawS (M.simage p_ends) (A h) = some ws := by
                    cases hd2eq : S.drawS (M.simage p_ends) (A h) with
                    | none => exact absurd hd2eq hd2
                    | some ws => exact ⟨ws, rfl⟩
                  have hAhcall : ∃ k n args r0 ps0,
                      (A h).1 = some (.call k n args r0 ps0) := by
                    obtain ⟨ce, cs, hAh⟩ : ∃ ce cs, A h = (ce, cs) :=
                      ⟨(A h).1, (A h).2, Prod.ext rfl rfl⟩
                    cases ce with
                    | none =>
                        exfalso
                        have h1' : (A h).1 = none := by rw [hAh]
                        have hdrawnone : S.drawS (M.simage p_ends) (A h) = none := by
                          simp only [S.drawS, h1']
                        rw [hws] at hdrawnone
                        cases hdrawnone
                    | some e0 =>
                        cases e0 with
                        | call k n args r0 ps0 =>
                            exact ⟨k, n, args, r0, ps0, congrArg Prod.fst hAh⟩
                        | _ =>
                            exfalso
                            have hdrawnone : S.drawS (M.simage p_ends) (A h) = none := by
                              simp only [S.drawS, hAh]
                            rw [hws] at hdrawnone
                            cases hdrawnone
                  obtain ⟨k0, n0, args0, r0, ps0, hAh1⟩ := hAhcall
                  have hinput : (M.simage p_ends).io.input n0 args0 = some 0 ∧ n0 = 0 := by
                    have hdraw2 : (match (M.simage p_ends).io.input n0 args0 with
                        | some q => if (M.simage p_ends).decl.random q = [] then none
                          else some ((M.simage p_ends).decl.random q)
                        | none => none) = some ws := by
                      have htmp := hws
                      simp only [S.drawS, hAh1] at htmp
                      exact htmp
                    cases hin : (M.simage p_ends).io.input n0 args0 with
                    | none =>
                        simp only [hin] at hdraw2
                        cases hdraw2
                    | some q =>
                        simp only [hin] at hdraw2
                        by_cases hrand : (M.simage p_ends).decl.random q = []
                        · simp only [hrand, ↓reduceIte] at hdraw2
                          cases hdraw2
                        · simp only [hrand, ↓reduceIte, Option.some.injEq] at hdraw2
                          rw [ends_random_decl hf] at hdraw2
                          by_cases hq : q = 0
                          · subst hq
                            refine ⟨rfl, ?_⟩
                            by_cases hn : n0 = 0
                            · exact hn
                            · exfalso
                              have hnone : S.genericContract.io.input n0 args0 = none := by
                                simp only [S.genericContract, hn, ↓reduceIte]
                              rw [hio, hnone] at hin
                              cases hin
                          · have hrand0 : (M.simage p_ends).decl.random q = [] := by
                              rw [ends_random_decl hf]
                              simp only [hq, ↓reduceIte]
                            simp only [hq, ↓reduceIte] at hdraw2
                            subst hdraw2
                            simp only [S.drawS, hAh1, hin, hrand0, ↓reduceIte] at hws
                            cases hws
                  obtain ⟨hinput, hn0⟩ := hinput
                  have hws1 : ws = [1, 1] := by
                    rw [hn0] at hinput
                    have htmp := hws
                    simp only [S.drawS, hAh1, hn0, hinput, ends_random_decl hf,
                      ↓reduceIte] at htmp
                    have htmp2 : some ws = some [1, 1] := htmp.symm
                    exact Option.some.inj htmp2
                  exact hdraw (by rw [hws, hws1])
              · exact Or.inl h8
              · exact Or.inr h8
            have hrax41 : t.reg .rax = 4 ∨ t.reg .rax = 1 := by
              rcases hrip8or15 with h8 | h8
              · exact Or.inl (hrax8 h8)
              · exact Or.inr (hrax15 h8)
            have hinputnone : (M.simage p_ends).io.input (t.reg .rax) t.args = none := by
              rw [hio]
              rcases hrax41 with hh | hh <;> rw [hh] <;> rfl
            have hfa : S.firstAnswerS (M.simage p_ends) 0
                (S.beforeHwS (h ++ [S.pickS (M.simage p_ends) os hw A h d])) =
                S.firstAnswerS (M.simage p_ends) 0 h := by
              rw [hbefore]
              simp only [firstAnswerS_append, he1, hinputnone]
              rw [if_neg (show ¬((none : Option Nat) = some 0) from fun hh => by cases hh)]
              simp only [Option.or_none]
            have hsnew : S.stepsOfS (M.simage p_ends) os 0
                (S.beforeHwS (h ++ [S.pickS (M.simage p_ends) os hw A h d])) =
                S.stepsOfS (M.simage p_ends) os 0 (S.beforeHwS h) + 1 := by
              rw [hbefore, stepsOfS_append]
              simp only [hfrozen, he1, S.SEv.thread, ht0', hentry, hctx0, Option.bind_some,
                beq_self_eq_true, ↓reduceIte]
            refine ⟨hreach', hinv_next, ?_, ?_⟩
            · intro tt htt
              rw [hbefore, hlast] at htt
              rw [ht'0] at htt
              cases htt
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
              · constructor
                · intro hnone
                  rw [hfa] at hnone
                  have h2 := haiff.mp hnone
                  omega
                · intro hr1
                  omega
              · intro v hv
                exact hav v (by rwa [hfa] at hv)
              · intro v _ _ hr2
                exfalso
                omega
              · intro v hv _
                have hvold : S.firstAnswerS (M.simage p_ends) 0 h = some v := by
                  rwa [hfa] at hv
                have hv01 := hav v hvold
                rw [hregq .r12 (by intro h; cases h) (by intro h; cases h) (by intro h; cases h),
                  har12 v hvold (by omega)]
                exact Nat.mod_eq_of_lt (lt_two_pow64 v (by omega))
              · intro hr1 hd1
                rcases hrip8or15 with h8 | h15
                · exfalso
                  have hdone_true : t''.done = true := by
                    rw [hdone'', hrax8 h8]
                    simp only [decide_eq_true_eq]
                  rw [hdone_true] at hd1
                  cases hd1
                · have hdonef : t.done = false := by
                    cases hd2 : t.done with
                    | false => rfl
                    | true => exact absurd (hdonei hd2) (by omega)
                  have h1 := haloop (by omega) hdonef
                  rw [hfa]
                  exact h1
              · intro hane
                have hane_old : S.firstAnswerS (M.simage p_ends) 0 h ≠ some 1 := by
                  intro hh
                  apply hane
                  rw [hfa]
                  exact hh
                have hb_old := hsteps hane_old
                rw [hblocked'']
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [hfrozen] at hsnew
                by_cases hb : t.blocked = true
                · simp only [hb, ↓reduceIte] at hb_old
                  rw [hsnew]
                  exact Nat.le_trans (Nat.add_le_add_right hb_old 1)
                    (le_of_eq (by rw [hrip'']; rfl))
                · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hb_old
                  rw [hsnew]
                  exact Nat.le_trans (Nat.add_le_add_right hb_old 1)
                    (by rw [hrip'']; exact Nat.le_succ _)
            · rw [hbefore]
              have hstop' : ¬ S.StoppedS (M.simage p_ends) os 0 h := by
                rw [← hfrozen]
                exact hstop
              have hch : (∀ j k n args r ps,
                    (S.pickS (M.simage p_ends) os hw A h d).1 = some (.call k n args r ps) →
                    os.stops n args ≠ some j) ∧
                  ∀ k, (S.pickS (M.simage p_ends) os hw A h d).1 ≠ some (.trap k) := by
                refine ⟨fun j k n args r ps hh hst => ?_, fun k hh => ?_⟩
                · rw [he1] at hh
                  simp only [Option.some.injEq, S.SEv.call.injEq] at hh
                  obtain ⟨-, hn0c2, -, -, -⟩ := hh
                  exact hstops_ne (n := n) (by omega) _ _ hst
                · rw [he1] at hh
                  simp only [Option.some.injEq] at hh
                  cases hh
              have honly : ∀ j, j ≠ 0 →
                  (S.pickS (M.simage p_ends) os hw A h d).2.threads j = none := by
                intro j hj
                rw [hgen2]
                exact honly'' j hj
              exact stopped_append (ch := S.pickS (M.simage p_ends) os hw A h d)
                hstop' ⟨t, ht0', hctx_of_t⟩ honly hch
      | wait hk hdonex hcodei hblocks hblockedf =>
          rename_i k tt
          have hk0 : k = 0 := by
            by_cases hk0 : k = 0
            · exact hk0
            · rw [hinv0'.1 k hk0] at hk
              cases hk
          subst hk0
          rw [ht0'] at hk
          have htt : t = tt := Option.some.inj hk
          subst htt
          have hrax0 : t.reg .rax = 0 := by
            have hba := hos.blocksAgree (t.reg .rax) t.args
            rw [hblocks] at hba
            exact beq_iff_eq.mp hba.symm
          have hrip27 : t.rip = 2 ∨ t.rip = 8 ∨ t.rip = 15 := by
            have hcases : t.rip = 0 ∨ t.rip = 1 ∨ t.rip = 2 ∨ t.rip = 3 ∨ t.rip = 4 ∨
                t.rip = 5 ∨ t.rip = 6 ∨ t.rip = 7 ∨ t.rip = 8 ∨ t.rip = 9 ∨ t.rip = 10 ∨
                t.rip = 11 ∨ t.rip = 12 ∨ t.rip = 13 ∨ t.rip = 14 ∨ t.rip = 15 ∨
                t.rip = 16 := by omega
            rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
              rw [ends_code_table hf ht, h] at hcodei <;>
              simp only [↓reduceIte, Option.some.injEq] at hcodei
            all_goals first
              | exact Or.inl h
              | exact Or.inr (Or.inl h)
              | exact Or.inr (Or.inr h)
              | cases hcodei
          have hrip2 : t.rip = 2 := by
            rcases hrip27 with h8 | h8 | h8
            · exact h8
            · exfalso
              have h4 := hrax8 h8
              omega
            · exfalso
              have h1 := hrax15 h8
              omega
          have hpicknotbad : (S.pickS (M.simage p_ends) os hw A h d).1 ≠ some .crash ∧
              ∀ a v, (S.pickS (M.simage p_ends) os hw A h d).1 ≠ some (.fault a v) := by
            refine ⟨fun hh => ?_, fun a v hh => ?_⟩ <;> rw [he1] at hh <;>
              simp only [Option.some.injEq] at hh <;> cases hh
          have hbefore : S.beforeHwS (h ++ [S.pickS (M.simage p_ends) os hw A h d]) =
              h ++ [S.pickS (M.simage p_ends) os hw A h d] := by
            rw [beforeHwS_append hnotbad hpicknotbad, hfrozen]
          have hinv_next : endsInv (S.lastS os (S.beforeHwS
              (h ++ [S.pickS (M.simage p_ends) os hw A h d]))) := by
            rw [hbefore, hlast, hgen2]
            exact endsInv_step hE hf ht hos0 hhw hinv0'
              (S.SStep.wait ht0' hdonex hcodei hblocks hblockedf)
          have hfa : S.firstAnswerS (M.simage p_ends) 0
              (S.beforeHwS (h ++ [S.pickS (M.simage p_ends) os hw A h d])) =
              S.firstAnswerS (M.simage p_ends) 0 (S.beforeHwS h) := by
            rw [hbefore, hfrozen]
            simp only [firstAnswerS_append, he1, Option.or_none]
          have hsnew : S.stepsOfS (M.simage p_ends) os 0
              (S.beforeHwS (h ++ [S.pickS (M.simage p_ends) os hw A h d])) =
              S.stepsOfS (M.simage p_ends) os 0 (S.beforeHwS h) + 1 := by
            rw [hbefore, hfrozen, stepsOfS_append]
            simp only [he1, S.SEv.thread, ht0', hentry, hctx0, Option.bind_some,
              beq_self_eq_true, ↓reduceIte]
          have hafnone : S.firstAnswerS (M.simage p_ends) 0 h = none :=
            haiff.mpr (by omega)
          have ht'0 : (S.pickS (M.simage p_ends) os hw A h d).2.threads 0 =
              some { t with blocked := true } := by
            rw [hgen2]
            rfl
          have hrip' : ({ t with blocked := true } : S.Thread).rip = t.rip := rfl
          refine ⟨hreach', hinv_next, ?_, ?_⟩
          · intro tt htt
            rw [hbefore, hlast] at htt
            rw [ht'0] at htt
            cases htt
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · constructor
              · intro hnone
                rw [hfa, hfrozen] at hnone
                have h2 := haiff.mp hnone
                omega
              · intro _
                rw [hfa, hfrozen]
                exact haiff.mpr (by omega)
            · intro v hv
              rw [hfa, hfrozen] at hv
              rw [hafnone] at hv
              cases hv
            · intro v _ hr1 _
              exfalso
              omega
            · intro v _ hr1
              exfalso
              omega
            · intro hr1 _
              exfalso
              omega
            · intro hane
              have hane_old : S.firstAnswerS (M.simage p_ends) 0 h ≠ some 1 := by
                rw [hafnone]
                intro hh
                cases hh
              have hb_old := hsteps hane_old
              rw [hblockedf] at hb_old
              simp only [Bool.false_eq_true, ↓reduceIte] at hb_old
              have hb' : ({ t with blocked := true } : S.Thread).blocked = true := rfl
              rw [hb']
              simp only [↓reduceIte]
              rw [hfrozen] at hsnew
              rw [hsnew]
              exact Nat.le_trans (Nat.add_le_add_right hb_old 1)
                (le_of_eq rfl)
          · rw [hbefore]
            have hstop' : ¬ S.StoppedS (M.simage p_ends) os 0 h := by
              rw [← hfrozen]
              exact hstop
            have hch : (∀ j k n args r ps,
                  (S.pickS (M.simage p_ends) os hw A h d).1 = some (.call k n args r ps) →
                  os.stops n args ≠ some j) ∧
                ∀ k, (S.pickS (M.simage p_ends) os hw A h d).1 ≠ some (.trap k) := by
              refine ⟨fun j k n args r ps hh _ => ?_, fun k hh => ?_⟩ <;>
                rw [he1] at hh <;> simp only [Option.some.injEq] at hh <;> cases hh
            have honly : ∀ j, j ≠ 0 →
                (S.pickS (M.simage p_ends) os hw A h d).2.threads j = none := by
              intro j hj
              rw [hgen2]
              simp only [hj, ↓reduceIte]
              exact hinv0'.1 j hj
            exact stopped_append (ch := S.pickS (M.simage p_ends) os hw A h d)
              hstop' ⟨t, ht0', hctx_of_t⟩ honly hch
      | crash _ =>
          have hbefore : S.beforeHwS (h ++ [S.pickS (M.simage p_ends) os hw A h d]) =
              S.beforeHwS h :=
            beforeHwS_append_bad_singleton hnotbad (Or.inl he1)
          refine ⟨hreach', ?_, ?_, ?_⟩ <;> rw [hbefore]
          · exact hinv0
          · intro tt htt
            exact hcomp tt htt
          · exact hstop
      | fault h1 h2 =>
          rename_i a v
          have hbefore : S.beforeHwS (h ++ [S.pickS (M.simage p_ends) os hw A h d]) =
              S.beforeHwS h :=
            beforeHwS_append_bad_singleton hnotbad (Or.inr ⟨a, v, he1⟩)
          refine ⟨hreach', ?_, ?_, ?_⟩ <;> rw [hbefore]
          · exact hinv0
          · intro tt htt
            exact hcomp tt htt
          · exact hstop
      | spec hk hdonex hblockedx htrans =>
          rename_i k tt sc obs
          have hk0 : k = 0 := by
            by_cases hk0 : k = 0
            · exact hk0
            · rw [hinv0'.1 k hk0] at hk
              cases hk
          subst hk0
          rw [ht0'] at hk
          have htt : t = tt := Option.some.inj hk
          subst htt
          have hpicknotbad : (S.pickS (M.simage p_ends) os hw A h d).1 ≠ some .crash ∧
              ∀ a v, (S.pickS (M.simage p_ends) os hw A h d).1 ≠ some (.fault a v) := by
            refine ⟨fun hh => ?_, fun a v hh => ?_⟩ <;> rw [he1] at hh <;>
              simp only [Option.some.injEq] at hh <;> cases hh
          have hbefore : S.beforeHwS (h ++ [S.pickS (M.simage p_ends) os hw A h d]) =
              h ++ [S.pickS (M.simage p_ends) os hw A h d] := by
            rw [beforeHwS_append hnotbad hpicknotbad, hfrozen]
          have hinv_next : endsInv (S.lastS os (S.beforeHwS
              (h ++ [S.pickS (M.simage p_ends) os hw A h d]))) := by
            rw [hbefore, hlast, hgen2]
            exact endsInv_step hE hf ht hos0 hhw hinv0'
              (S.SStep.spec ht0' hdonex hblockedx htrans)
          have hfa : S.firstAnswerS (M.simage p_ends) 0
              (S.beforeHwS (h ++ [S.pickS (M.simage p_ends) os hw A h d])) =
              S.firstAnswerS (M.simage p_ends) 0 (S.beforeHwS h) := by
            rw [hbefore, hfrozen]
            simp only [firstAnswerS_append, he1, Option.or_none]
          have hsnew : S.stepsOfS (M.simage p_ends) os 0
              (S.beforeHwS (h ++ [S.pickS (M.simage p_ends) os hw A h d])) =
              S.stepsOfS (M.simage p_ends) os 0 (S.beforeHwS h) := by
            rw [hbefore, hfrozen, stepsOfS_append]
            simp only [he1, S.SEv.thread, Option.bind_some, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          have ht'0 : (S.pickS (M.simage p_ends) os hw A h d).2.threads 0 = some t := by
            rw [hgen2]
            exact ht0'
          refine ⟨hreach', hinv_next, ?_, ?_⟩
          · intro tt htt
            rw [hbefore, hlast] at htt
            rw [ht'0] at htt
            cases htt
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hfa, hfrozen]
              exact haiff
            · intro v hv
              exact hav v (by rwa [hfa, hfrozen] at hv)
            · intro v hv _ _
              exact harax v (by rwa [hfa, hfrozen] at hv) (by assumption) (by assumption)
            · intro v hv _
              exact har12 v (by rwa [hfa, hfrozen] at hv) (by assumption)
            · intro hr1 hd1
              rw [hfa, hfrozen]
              exact haloop hr1 hd1
            · intro hane
              have hane_old : S.firstAnswerS (M.simage p_ends) 0 h ≠ some 1 := by
                intro hh
                apply hane
                rw [hfa, hfrozen]
                exact hh
              rw [hsnew, hfrozen]
              exact hsteps hane_old
          · rw [hbefore]
            have hstop' : ¬ S.StoppedS (M.simage p_ends) os 0 h := by
              rw [← hfrozen]
              exact hstop
            have hch : (∀ j k n args r ps,
                  (S.pickS (M.simage p_ends) os hw A h d).1 = some (.call k n args r ps) →
                  os.stops n args ≠ some j) ∧
                ∀ k, (S.pickS (M.simage p_ends) os hw A h d).1 ≠ some (.trap k) := by
              refine ⟨fun j k n args r ps hh _ => ?_, fun k hh => ?_⟩ <;>
                rw [he1] at hh <;> simp only [Option.some.injEq] at hh <;> cases hh
            have honly : ∀ j, j ≠ 0 →
                (S.pickS (M.simage p_ends) os hw A h d).2.threads j = none := by
              intro j hj
              rw [hgen2]
              exact hinv0'.1 j hj
            exact stopped_append (ch := S.pickS (M.simage p_ends) os hw A h d)
              hstop' ⟨t, ht0', hctx_of_t⟩ honly hch
      | @outside party a v hvlt =>
          have hpicknotbad : (S.pickS (M.simage p_ends) os hw A h d).1 ≠ some .crash ∧
              ∀ a v, (S.pickS (M.simage p_ends) os hw A h d).1 ≠ some (.fault a v) := by
            refine ⟨fun hh => ?_, fun a v hh => ?_⟩ <;> rw [he1] at hh <;>
              simp only [Option.some.injEq] at hh <;> cases hh
          have hbefore : S.beforeHwS (h ++ [S.pickS (M.simage p_ends) os hw A h d]) =
              h ++ [S.pickS (M.simage p_ends) os hw A h d] := by
            rw [beforeHwS_append hnotbad hpicknotbad, hfrozen]
          have hinv_next : endsInv (S.lastS os (S.beforeHwS
              (h ++ [S.pickS (M.simage p_ends) os hw A h d]))) := by
            rw [hbefore, hlast, hgen2]
            exact endsInv_step hE hf ht hos0 hhw hinv0'
              (S.SStep.outside (party := party) hvlt)
          have hfa : S.firstAnswerS (M.simage p_ends) 0
              (S.beforeHwS (h ++ [S.pickS (M.simage p_ends) os hw A h d])) =
              S.firstAnswerS (M.simage p_ends) 0 (S.beforeHwS h) := by
            rw [hbefore, hfrozen]
            simp only [firstAnswerS_append, he1, Option.or_none]
          have hsnew : S.stepsOfS (M.simage p_ends) os 0
              (S.beforeHwS (h ++ [S.pickS (M.simage p_ends) os hw A h d])) =
              S.stepsOfS (M.simage p_ends) os 0 (S.beforeHwS h) := by
            rw [hbefore, hfrozen, stepsOfS_append]
            simp only [he1, S.SEv.thread, Option.bind_some, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          have ht'0 : (S.pickS (M.simage p_ends) os hw A h d).2.threads 0 = some t := by
            rw [hgen2]
            exact ht0'
          refine ⟨hreach', hinv_next, ?_, ?_⟩
          · intro tt htt
            rw [hbefore, hlast] at htt
            rw [ht'0] at htt
            cases htt
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hfa, hfrozen]
              exact haiff
            · intro v hv
              exact hav v (by rwa [hfa, hfrozen] at hv)
            · intro v hv _ _
              exact harax v (by rwa [hfa, hfrozen] at hv) (by assumption) (by assumption)
            · intro v hv _
              exact har12 v (by rwa [hfa, hfrozen] at hv) (by assumption)
            · intro hr1 hd1
              rw [hfa, hfrozen]
              exact haloop hr1 hd1
            · intro hane
              have hane_old : S.firstAnswerS (M.simage p_ends) 0 h ≠ some 1 := by
                intro hh
                apply hane
                rw [hfa, hfrozen]
                exact hh
              rw [hsnew, hfrozen]
              exact hsteps hane_old
          · rw [hbefore]
            have hstop' : ¬ S.StoppedS (M.simage p_ends) os 0 h := by
              rw [← hfrozen]
              exact hstop
            have hch : (∀ j k n args r ps,
                  (S.pickS (M.simage p_ends) os hw A h d).1 = some (.call k n args r ps) →
                  os.stops n args ≠ some j) ∧
                ∀ k, (S.pickS (M.simage p_ends) os hw A h d).1 ≠ some (.trap k) := by
              refine ⟨fun j k n args r ps hh _ => ?_, fun k hh => ?_⟩ <;>
                rw [he1] at hh <;> simp only [Option.some.injEq] at hh <;> cases hh
            have honly : ∀ j, j ≠ 0 →
                (S.pickS (M.simage p_ends) os hw A h d).2.threads j = none := by
              intro j hj
              rw [hgen2]
              exact hinv0'.1 j hj
            exact stopped_append (ch := S.pickS (M.simage p_ends) os hw A h d)
              hstop' ⟨t, ht0', hctx_of_t⟩ honly hch
      | @outsideRead party a =>
          have hpicknotbad : (S.pickS (M.simage p_ends) os hw A h d).1 ≠ some .crash ∧
              ∀ a v, (S.pickS (M.simage p_ends) os hw A h d).1 ≠ some (.fault a v) := by
            refine ⟨fun hh => ?_, fun a v hh => ?_⟩ <;> rw [he1] at hh <;>
              simp only [Option.some.injEq] at hh <;> cases hh
          have hbefore : S.beforeHwS (h ++ [S.pickS (M.simage p_ends) os hw A h d]) =
              h ++ [S.pickS (M.simage p_ends) os hw A h d] := by
            rw [beforeHwS_append hnotbad hpicknotbad, hfrozen]
          have hinv_next : endsInv (S.lastS os (S.beforeHwS
              (h ++ [S.pickS (M.simage p_ends) os hw A h d]))) := by
            rw [hbefore, hlast, hgen2]
            exact endsInv_step hE hf ht hos0 hhw hinv0' (S.SStep.outsideRead (party := party) (a := a))
          have hfa : S.firstAnswerS (M.simage p_ends) 0
              (S.beforeHwS (h ++ [S.pickS (M.simage p_ends) os hw A h d])) =
              S.firstAnswerS (M.simage p_ends) 0 (S.beforeHwS h) := by
            rw [hbefore, hfrozen]
            simp only [firstAnswerS_append, he1, Option.or_none]
          have hsnew : S.stepsOfS (M.simage p_ends) os 0
              (S.beforeHwS (h ++ [S.pickS (M.simage p_ends) os hw A h d])) =
              S.stepsOfS (M.simage p_ends) os 0 (S.beforeHwS h) := by
            rw [hbefore, hfrozen, stepsOfS_append]
            simp only [he1, S.SEv.thread, Option.bind_some, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          have ht'0 : (S.pickS (M.simage p_ends) os hw A h d).2.threads 0 = some t := by
            rw [hgen2]
            exact ht0'
          refine ⟨hreach', hinv_next, ?_, ?_⟩
          · intro tt htt
            rw [hbefore, hlast] at htt
            rw [ht'0] at htt
            cases htt
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hfa, hfrozen]
              exact haiff
            · intro v hv
              exact hav v (by rwa [hfa, hfrozen] at hv)
            · intro v hv _ _
              exact harax v (by rwa [hfa, hfrozen] at hv) (by assumption) (by assumption)
            · intro v hv _
              exact har12 v (by rwa [hfa, hfrozen] at hv) (by assumption)
            · intro hr1 hd1
              rw [hfa, hfrozen]
              exact haloop hr1 hd1
            · intro hane
              have hane_old : S.firstAnswerS (M.simage p_ends) 0 h ≠ some 1 := by
                intro hh
                apply hane
                rw [hfa, hfrozen]
                exact hh
              rw [hsnew, hfrozen]
              exact hsteps hane_old
          · rw [hbefore]
            have hstop' : ¬ S.StoppedS (M.simage p_ends) os 0 h := by
              rw [← hfrozen]
              exact hstop
            have hch : (∀ j k n args r ps,
                  (S.pickS (M.simage p_ends) os hw A h d).1 = some (.call k n args r ps) →
                  os.stops n args ≠ some j) ∧
                ∀ k, (S.pickS (M.simage p_ends) os hw A h d).1 ≠ some (.trap k) := by
              refine ⟨fun j k n args r ps hh _ => ?_, fun k hh => ?_⟩ <;>
                rw [he1] at hh <;> simp only [Option.some.injEq] at hh <;> cases hh
            have honly : ∀ j, j ≠ 0 →
                (S.pickS (M.simage p_ends) os hw A h d).2.threads j = none := by
              intro j hj
              rw [hgen2]
              exact hinv0'.1 j hj
            exact stopped_append (ch := S.pickS (M.simage p_ends) os hw A h d)
              hstop' ⟨t, ht0', hctx_of_t⟩ honly hch
      | sampled h1 h2 h3 h4 =>
          have hpicknotbad : (S.pickS (M.simage p_ends) os hw A h d).1 ≠ some .crash ∧
              ∀ a v, (S.pickS (M.simage p_ends) os hw A h d).1 ≠ some (.fault a v) := by
            refine ⟨fun hh => ?_, fun a v hh => ?_⟩ <;> rw [he1] at hh <;>
              simp only [Option.some.injEq] at hh <;> cases hh
          have hbefore : S.beforeHwS (h ++ [S.pickS (M.simage p_ends) os hw A h d]) =
              h ++ [S.pickS (M.simage p_ends) os hw A h d] := by
            rw [beforeHwS_append hnotbad hpicknotbad, hfrozen]
          have hinv_next : endsInv (S.lastS os (S.beforeHwS
              (h ++ [S.pickS (M.simage p_ends) os hw A h d]))) := by
            rw [hbefore, hlast, hgen2]
            exact endsInv_step hE hf ht hos0 hhw hinv0'
              (S.SStep.sampled h1 h2 h3 h4)
          have hfa : S.firstAnswerS (M.simage p_ends) 0
              (S.beforeHwS (h ++ [S.pickS (M.simage p_ends) os hw A h d])) =
              S.firstAnswerS (M.simage p_ends) 0 (S.beforeHwS h) := by
            rw [hbefore, hfrozen]
            simp only [firstAnswerS_append, he1, Option.or_none]
          have hsnew : S.stepsOfS (M.simage p_ends) os 0
              (S.beforeHwS (h ++ [S.pickS (M.simage p_ends) os hw A h d])) =
              S.stepsOfS (M.simage p_ends) os 0 (S.beforeHwS h) := by
            rw [hbefore, hfrozen, stepsOfS_append]
            simp only [he1, S.SEv.thread, Option.bind_some, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          have ht'0 : (S.pickS (M.simage p_ends) os hw A h d).2.threads 0 = some t := by
            rw [hgen2]
            exact ht0'
          refine ⟨hreach', hinv_next, ?_, ?_⟩
          · intro tt htt
            rw [hbefore, hlast] at htt
            rw [ht'0] at htt
            cases htt
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hfa, hfrozen]
              exact haiff
            · intro v hv
              exact hav v (by rwa [hfa, hfrozen] at hv)
            · intro v hv _ _
              exact harax v (by rwa [hfa, hfrozen] at hv) (by assumption) (by assumption)
            · intro v hv _
              exact har12 v (by rwa [hfa, hfrozen] at hv) (by assumption)
            · intro hr1 hd1
              rw [hfa, hfrozen]
              exact haloop hr1 hd1
            · intro hane
              have hane_old : S.firstAnswerS (M.simage p_ends) 0 h ≠ some 1 := by
                intro hh
                apply hane
                rw [hfa, hfrozen]
                exact hh
              rw [hsnew, hfrozen]
              exact hsteps hane_old
          · rw [hbefore]
            have hstop' : ¬ S.StoppedS (M.simage p_ends) os 0 h := by
              rw [← hfrozen]
              exact hstop
            have hch : (∀ j k n args r ps,
                  (S.pickS (M.simage p_ends) os hw A h d).1 = some (.call k n args r ps) →
                  os.stops n args ≠ some j) ∧
                ∀ k, (S.pickS (M.simage p_ends) os hw A h d).1 ≠ some (.trap k) := by
              refine ⟨fun j k n args r ps hh _ => ?_, fun k hh => ?_⟩ <;>
                rw [he1] at hh <;> simp only [Option.some.injEq] at hh <;> cases hh
            have honly : ∀ j, j ≠ 0 →
                (S.pickS (M.simage p_ends) os hw A h d).2.threads j = none := by
              intro j hj
              rw [hgen2]
              exact hinv0'.1 j hj
            exact stopped_append (ch := S.pickS (M.simage p_ends) os hw A h d)
              hstop' ⟨t, ht0', hctx_of_t⟩ honly hch
      | evict =>
          have hpicknotbad : (S.pickS (M.simage p_ends) os hw A h d).1 ≠ some .crash ∧
              ∀ a v, (S.pickS (M.simage p_ends) os hw A h d).1 ≠ some (.fault a v) := by
            refine ⟨fun hh => ?_, fun a v hh => ?_⟩ <;> rw [he1] at hh <;>
              simp only [Option.some.injEq] at hh <;> cases hh
          have hbefore : S.beforeHwS (h ++ [S.pickS (M.simage p_ends) os hw A h d]) =
              h ++ [S.pickS (M.simage p_ends) os hw A h d] := by
            rw [beforeHwS_append hnotbad hpicknotbad, hfrozen]
          have hinv_next : endsInv (S.lastS os (S.beforeHwS
              (h ++ [S.pickS (M.simage p_ends) os hw A h d]))) := by
            rw [hbefore, hlast, hgen2]
            exact endsInv_step hE hf ht hos0 hhw hinv0' S.SStep.evict
          have hfa : S.firstAnswerS (M.simage p_ends) 0
              (S.beforeHwS (h ++ [S.pickS (M.simage p_ends) os hw A h d])) =
              S.firstAnswerS (M.simage p_ends) 0 (S.beforeHwS h) := by
            rw [hbefore, hfrozen]
            simp only [firstAnswerS_append, he1, Option.or_none]
          have hsnew : S.stepsOfS (M.simage p_ends) os 0
              (S.beforeHwS (h ++ [S.pickS (M.simage p_ends) os hw A h d])) =
              S.stepsOfS (M.simage p_ends) os 0 (S.beforeHwS h) := by
            rw [hbefore, hfrozen, stepsOfS_append]
            simp only [he1, S.SEv.thread, Option.bind_some, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          have ht'0 : (S.pickS (M.simage p_ends) os hw A h d).2.threads 0 = some t := by
            rw [hgen2]
            exact ht0'
          refine ⟨hreach', hinv_next, ?_, ?_⟩
          · intro tt htt
            rw [hbefore, hlast] at htt
            rw [ht'0] at htt
            cases htt
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hfa, hfrozen]
              exact haiff
            · intro v hv
              exact hav v (by rwa [hfa, hfrozen] at hv)
            · intro v hv _ _
              exact harax v (by rwa [hfa, hfrozen] at hv) (by assumption) (by assumption)
            · intro v hv _
              exact har12 v (by rwa [hfa, hfrozen] at hv) (by assumption)
            · intro hr1 hd1
              rw [hfa, hfrozen]
              exact haloop hr1 hd1
            · intro hane
              have hane_old : S.firstAnswerS (M.simage p_ends) 0 h ≠ some 1 := by
                intro hh
                apply hane
                rw [hfa, hfrozen]
                exact hh
              rw [hsnew, hfrozen]
              exact hsteps hane_old
          · rw [hbefore]
            have hstop' : ¬ S.StoppedS (M.simage p_ends) os 0 h := by
              rw [← hfrozen]
              exact hstop
            have hch : (∀ j k n args r ps,
                  (S.pickS (M.simage p_ends) os hw A h d).1 = some (.call k n args r ps) →
                  os.stops n args ≠ some j) ∧
                ∀ k, (S.pickS (M.simage p_ends) os hw A h d).1 ≠ some (.trap k) := by
              refine ⟨fun j k n args r ps hh _ => ?_, fun k hh => ?_⟩ <;>
                rw [he1] at hh <;> simp only [Option.some.injEq] at hh <;> cases hh
            have honly : ∀ j, j ≠ 0 →
                (S.pickS (M.simage p_ends) os hw A h d).2.threads j = none := by
              intro j hj
              rw [hgen2]
              exact hinv0'.1 j hj
            exact stopped_append (ch := S.pickS (M.simage p_ends) os hw A h d)
              hstop' ⟨t, ht0', hctx_of_t⟩ honly hch
      | flushDone hmem =>
          have hpicknotbad : (S.pickS (M.simage p_ends) os hw A h d).1 ≠ some .crash ∧
              ∀ a v, (S.pickS (M.simage p_ends) os hw A h d).1 ≠ some (.fault a v) := by
            refine ⟨fun hh => ?_, fun a v hh => ?_⟩ <;> rw [he1] at hh <;>
              simp only [Option.some.injEq] at hh <;> cases hh
          have hbefore : S.beforeHwS (h ++ [S.pickS (M.simage p_ends) os hw A h d]) =
              h ++ [S.pickS (M.simage p_ends) os hw A h d] := by
            rw [beforeHwS_append hnotbad hpicknotbad, hfrozen]
          have hinv_next : endsInv (S.lastS os (S.beforeHwS
              (h ++ [S.pickS (M.simage p_ends) os hw A h d]))) := by
            rw [hbefore, hlast, hgen2]
            exact endsInv_step hE hf ht hos0 hhw hinv0'
              (S.SStep.flushDone hmem)
          have hfa : S.firstAnswerS (M.simage p_ends) 0
              (S.beforeHwS (h ++ [S.pickS (M.simage p_ends) os hw A h d])) =
              S.firstAnswerS (M.simage p_ends) 0 (S.beforeHwS h) := by
            rw [hbefore, hfrozen]
            simp only [firstAnswerS_append, he1, Option.or_none]
          have hsnew : S.stepsOfS (M.simage p_ends) os 0
              (S.beforeHwS (h ++ [S.pickS (M.simage p_ends) os hw A h d])) =
              S.stepsOfS (M.simage p_ends) os 0 (S.beforeHwS h) := by
            rw [hbefore, hfrozen, stepsOfS_append]
            simp only [he1, S.SEv.thread, Option.bind_some, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          have ht'0 : (S.pickS (M.simage p_ends) os hw A h d).2.threads 0 = some t := by
            rw [hgen2]
            exact ht0'
          refine ⟨hreach', hinv_next, ?_, ?_⟩
          · intro tt htt
            rw [hbefore, hlast] at htt
            rw [ht'0] at htt
            cases htt
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hfa, hfrozen]
              exact haiff
            · intro v hv
              exact hav v (by rwa [hfa, hfrozen] at hv)
            · intro v hv _ _
              exact harax v (by rwa [hfa, hfrozen] at hv) (by assumption) (by assumption)
            · intro v hv _
              exact har12 v (by rwa [hfa, hfrozen] at hv) (by assumption)
            · intro hr1 hd1
              rw [hfa, hfrozen]
              exact haloop hr1 hd1
            · intro hane
              have hane_old : S.firstAnswerS (M.simage p_ends) 0 h ≠ some 1 := by
                intro hh
                apply hane
                rw [hfa, hfrozen]
                exact hh
              rw [hsnew, hfrozen]
              exact hsteps hane_old
          · rw [hbefore]
            have hstop' : ¬ S.StoppedS (M.simage p_ends) os 0 h := by
              rw [← hfrozen]
              exact hstop
            have hch : (∀ j k n args r ps,
                  (S.pickS (M.simage p_ends) os hw A h d).1 = some (.call k n args r ps) →
                  os.stops n args ≠ some j) ∧
                ∀ k, (S.pickS (M.simage p_ends) os hw A h d).1 ≠ some (.trap k) := by
              refine ⟨fun j k n args r ps hh _ => ?_, fun k hh => ?_⟩ <;>
                rw [he1] at hh <;> simp only [Option.some.injEq] at hh <;> cases hh
            have honly : ∀ j, j ≠ 0 →
                (S.pickS (M.simage p_ends) os hw A h d).2.threads j = none := by
              intro j hj
              rw [hgen2]
              exact hinv0'.1 j hj
            exact stopped_append (ch := S.pickS (M.simage p_ends) os hw A h d)
              hstop' ⟨t, ht0', hctx_of_t⟩ honly hch
      | outsideOffer hk hdonex hcodei hblocks =>
          rename_i k tt
          have hk0 : k = 0 := by
            by_cases hk0 : k = 0
            · exact hk0
            · rw [hinv0'.1 k hk0] at hk
              cases hk
          subst hk0
          rw [ht0'] at hk
          have htt : t = tt := Option.some.inj hk
          subst htt
          have hpicknotbad : (S.pickS (M.simage p_ends) os hw A h d).1 ≠ some .crash ∧
              ∀ a v, (S.pickS (M.simage p_ends) os hw A h d).1 ≠ some (.fault a v) := by
            refine ⟨fun hh => ?_, fun a v hh => ?_⟩ <;> rw [he1] at hh <;>
              simp only [Option.some.injEq] at hh <;> cases hh
          have hbefore : S.beforeHwS (h ++ [S.pickS (M.simage p_ends) os hw A h d]) =
              h ++ [S.pickS (M.simage p_ends) os hw A h d] := by
            rw [beforeHwS_append hnotbad hpicknotbad, hfrozen]
          have hinv_next : endsInv (S.lastS os (S.beforeHwS
              (h ++ [S.pickS (M.simage p_ends) os hw A h d]))) := by
            rw [hbefore, hlast, hgen2]
            exact endsInv_step hE hf ht hos0 hhw hinv0'
              (S.SStep.outsideOffer ht0' hdonex hcodei hblocks)
          have hfa : S.firstAnswerS (M.simage p_ends) 0
              (S.beforeHwS (h ++ [S.pickS (M.simage p_ends) os hw A h d])) =
              S.firstAnswerS (M.simage p_ends) 0 (S.beforeHwS h) := by
            rw [hbefore, hfrozen]
            simp only [firstAnswerS_append, he1, Option.or_none]
          have hsnew : S.stepsOfS (M.simage p_ends) os 0
              (S.beforeHwS (h ++ [S.pickS (M.simage p_ends) os hw A h d])) =
              S.stepsOfS (M.simage p_ends) os 0 (S.beforeHwS h) := by
            rw [hbefore, hfrozen, stepsOfS_append]
            simp only [he1, S.SEv.thread, Option.bind_some, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          have ht'0 : (S.pickS (M.simage p_ends) os hw A h d).2.threads 0 = some t := by
            rw [hgen2]
            exact ht0'
          refine ⟨hreach', hinv_next, ?_, ?_⟩
          · intro tt htt
            rw [hbefore, hlast] at htt
            rw [ht'0] at htt
            cases htt
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hfa, hfrozen]
              exact haiff
            · intro v hv
              exact hav v (by rwa [hfa, hfrozen] at hv)
            · intro v hv _ _
              exact harax v (by rwa [hfa, hfrozen] at hv) (by assumption) (by assumption)
            · intro v hv _
              exact har12 v (by rwa [hfa, hfrozen] at hv) (by assumption)
            · intro hr1 hd1
              rw [hfa, hfrozen]
              exact haloop hr1 hd1
            · intro hane
              have hane_old : S.firstAnswerS (M.simage p_ends) 0 h ≠ some 1 := by
                intro hh
                apply hane
                rw [hfa, hfrozen]
                exact hh
              rw [hsnew, hfrozen]
              exact hsteps hane_old
          · rw [hbefore]
            have hstop' : ¬ S.StoppedS (M.simage p_ends) os 0 h := by
              rw [← hfrozen]
              exact hstop
            have hch : (∀ j k n args r ps,
                  (S.pickS (M.simage p_ends) os hw A h d).1 = some (.call k n args r ps) →
                  os.stops n args ≠ some j) ∧
                ∀ k, (S.pickS (M.simage p_ends) os hw A h d).1 ≠ some (.trap k) := by
              refine ⟨fun j k n args r ps hh _ => ?_, fun k hh => ?_⟩ <;>
                rw [he1] at hh <;> simp only [Option.some.injEq] at hh <;> cases hh
            have honly : ∀ j, j ≠ 0 →
                (S.pickS (M.simage p_ends) os hw A h d).2.threads j = none := by
              intro j hj
              rw [hgen2]
              exact hinv0'.1 j hj
            exact stopped_append (ch := S.pickS (M.simage p_ends) os hw A h d)
              hstop' ⟨t, ht0', hctx_of_t⟩ honly hch
      | drain hk hbufk =>
          rename_i k tt p rest
          have hk0 : k = 0 := by
            by_cases hk0 : k = 0
            · exact hk0
            · rw [hinv0'.1 k hk0] at hk
              cases hk
          subst hk0
          rw [ht0'] at hk
          have htt : t = tt := Option.some.inj hk
          subst htt
          rw [hbuf] at hbufk
          cases hbufk
      | @flush k tt o hk hdonef hblockedf hcodef _ =>
          have hk0 : k = 0 := by
            by_cases hk0 : k = 0
            · exact hk0
            · rw [hinv0'.1 k hk0] at hk
              cases hk
          subst hk0
          rw [ht0'] at hk
          have htt : t = tt := Option.some.inj hk
          subst htt
          rw [hicode] at hcodef
          simp only [Option.some.injEq] at hcodef
          exact absurd hcodef ((regInstr_not_mem (hreg hicode)).1 o)
      | glitch hgl _ _ _ _ =>
          rw [hcpu] at hgl
          cases hgl
      | @trap k tt rdiv hk hdonef hblockedf hcodef _ =>
          have hk0 : k = 0 := by
            by_cases hk0 : k = 0
            · exact hk0
            · rw [hinv0'.1 k hk0] at hk
              cases hk
          subst hk0
          rw [ht0'] at hk
          have htt : t = tt := Option.some.inj hk
          subst htt
          rw [hicode] at hcodef
          simp only [Option.some.injEq] at hcodef
          exact absurd hcodef ((regInstr_not_mem (hreg hicode)).2.1 rdiv)
      | @splitTrap k tt o rreg hk hdonef hblockedf _ _ hcodef _ =>
          have hk0 : k = 0 := by
            by_cases hk0 : k = 0
            · exact hk0
            · rw [hinv0'.1 k hk0] at hk
              cases hk
          subst hk0
          rw [ht0'] at hk
          have htt : t = tt := Option.some.inj hk
          subst htt
          rw [hicode] at hcodef
          simp only [Option.some.injEq] at hcodef
          rcases hcodef with h1 | h1
          · exact absurd h1 ((regInstr_not_mem (hreg hicode)).2.2.1 o rreg)
          · exact absurd h1 ((regInstr_not_mem (hreg hicode)).2.2.2 o rreg)
      | @udTrap k tt hk hdonef hblockedf hbad =>
          have hk0 : k = 0 := by
            by_cases hk0 : k = 0
            · exact hk0
            · rw [hinv0'.1 k hk0] at hk
              cases hk
          subst hk0
          rw [ht0'] at hk
          have htt : t = tt := Option.some.inj hk
          subst htt
          rcases hbad with hnone | ⟨i, hi, henc⟩
          · rw [hicode] at hnone
            cases hnone
          · rw [hicode] at hi
            simp only [Option.some.injEq] at hi
            subst hi
            rw [regInstr_encodable (hreg hicode)] at henc
            cases henc
  · have hbad : ∃ ch ∈ h, ch.1 = some .crash ∨ ∃ a v, ch.1 = some (.fault a v) := by
      by_contra hcon
      apply hfrozen
      apply beforeHwS_of_not_bad
      intro c hc
      by_contra hc2
      push_neg at hc2
      exact hcon ⟨c, hc, by
        by_cases hc1 : c.1 = some .crash
        · exact Or.inl hc1
        · exact Or.inr (hc2 hc1)⟩
    have hbefore : S.beforeHwS (h ++ [S.pickS (M.simage p_ends) os hw A h d]) =
        S.beforeHwS h :=
      beforeHwS_append_of_bad (l := [S.pickS (M.simage p_ends) os hw A h d]) (by
        obtain ⟨ch, hch, hb⟩ := hbad
        exact ⟨ch, hch, hb⟩)
    refine ⟨hreach', ?_, ?_, ?_⟩ <;> rw [hbefore]
    · exact hinv0
    · intro tt htt
      exact hcomp tt htt
    · exact hstop

-- sync marker

