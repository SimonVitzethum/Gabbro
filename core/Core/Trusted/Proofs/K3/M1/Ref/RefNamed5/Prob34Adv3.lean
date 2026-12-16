module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed5.Prob34Adv2

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The adversary `adv34 0` over B against the guessing text: every reached
  execution is a prefix execution whose payload is `0` up to the answer and
  the drawn index `0` or `1` afterwards, and the adversary is valid, once
  per ask, blind and a neighbour of `adv34 1`.
-/

theorem evs34_succ (v n : Nat) : evs34 v (n + 1) = evs34 v n ++ [ev34val v n] := by
  simp only [evs34, List.range_succ, List.map_append, List.map_singleton]

theorem evs34_four (d : Nat) : evs34 d 4 = evs34 0 3 ++ [recvEv34 d] :=
  rfl

/-- The adversary's next event on a prefix execution is the shared run's
    event, provided the forced payload matches at the answer position. -/
theorem advStep34_x34_gen {v k f : Nat} (hk3 : k = 3 → f = v) :
    advStep34 (x34 v k) k f = ev34val v k := by
  by_cases hk3' : k = 3
  · subst hk3'
    have hv : f = v := hk3 rfl
    rw [hv]
    unfold advStep34
    have hans : (x34 v 3).answersTo 0 = 0 := rfl
    simp only [hans, ↓reduceIte, show ev34val v 3 = recvEv34 v from rfl, recvEv34]
  · by_cases hks : 8 ≤ k ∧ (k - 8) % 5 = 0
    · unfold advStep34
      simp only [hk3', hks, ↓reduceIte, firstAnswer_x34 (Nat.le_trans (by decide) hks.1)]
      rw [show ev34val v k = sendEv34 v from by
        simp only [ev34val_ge8 hks.1, hks.2]]
      rfl
    · unfold advStep34
      simp only [hk3', hks, ↓reduceIte]
      exact ev34val_indep hk3' hks v

theorem adv34_x34_gen {v n f : Nat} (hk3 : n = 3 → f = v) {h : List Execution}
    (hlast : lastExec (fun _ => 0) h = x34 v n) :
    adv34 f (fun _ => 0) h = x34 v (n + 1) := by
  simp only [adv34, hlast, x34_size, evListOf_x34, advStep34_x34_gen hk3, ← evs34_succ]
  rfl

theorem ev34val_not_recv {v n : Nat} (hn : n ≠ 3) : ∀ c m, ev34val v n ≠ Ev.recv c m := by
  intro c m hbad
  by_cases h0 : n = 0
  · subst h0; simp only [show ev34val v 0 = askEv34 from rfl, askEv34, reduceCtorEq] at hbad
  · by_cases h1 : n = 1
    · subst h1; simp only [show ev34val v 1 = tickEv34 from rfl, tickEv34, reduceCtorEq] at hbad
    · by_cases h2 : n = 2
      · subst h2; simp only [show ev34val v 2 = touchEv34 from rfl, touchEv34, reduceCtorEq] at hbad
      · by_cases h4 : n = 4
        · subst h4; simp only [show ev34val v 4 = tickTEv34 from rfl, tickTEv34, reduceCtorEq] at hbad
        · by_cases h5 : n = 5
          · subst h5; simp only [show ev34val v 5 = touchEv34 from rfl, touchEv34, reduceCtorEq] at hbad
          · by_cases h6 : n = 6
            · subst h6; simp only [show ev34val v 6 = tickEv34 from rfl, tickEv34, reduceCtorEq] at hbad
            · by_cases h7 : n = 7
              · subst h7; simp only [show ev34val v 7 = touchEv34 from rfl, touchEv34, reduceCtorEq] at hbad
              · have h8 : 8 ≤ n := by omega
                rw [ev34val_ge8 h8] at hbad
                by_cases hm0 : (n - 8) % 5 = 0
                · simp only [hm0, sendEv34, reduceCtorEq] at hbad
                · by_cases hm1 : (n - 8) % 5 = 1
                  · simp only [hm1, tickEv34, reduceCtorEq] at hbad
                  · by_cases hm2 : (n - 8) % 5 = 2
                    · simp only [hm2, touchEv34, reduceCtorEq] at hbad
                    · by_cases hm3 : (n - 8) % 5 = 3
                      · simp only [hm3, tickEv34, reduceCtorEq] at hbad
                      · have hm4 : (n - 8) % 5 = 4 := by
                          have hlt : (n - 8) % 5 < 5 := Nat.mod_lt _ (Nat.zero_lt_succ 4)
                          cases hh : (n - 8) % 5 with
                          | zero => exact absurd hh hm0
                          | succ k =>
                            cases k with
                            | zero => exact absurd hh hm1
                            | succ k =>
                              cases k with
                              | zero => exact absurd hh hm2
                              | succ k =>
                                cases k with
                                | zero => exact absurd hh hm3
                                | succ k =>
                                  cases k with
                                  | zero => rfl
                                  | succ k =>
                                    rw [hh] at hlt
                                    exact absurd hlt (Nat.not_lt_of_le (Nat.le_add_left 5 k))
                        simp only [hm4, touchEv34, reduceCtorEq] at hbad

/-- A prefix execution extends its predecessor even when the payload
    parameter changes above the predecessor's size. -/
theorem x34_extends_of_agree {v v' n : Nat} (hagree : ∀ i, i < n → ev34val v i = ev34val v' i) :
    (x34 v n).Extends (x34 v' (n + 1)) := by
  have hev : ∀ i, i < n → (x34 v' (n + 1)).event i = (x34 v n).event i := by
    intro i hi
    rw [x34_event_lt (Nat.lt_succ_of_lt hi), x34_event_lt hi, hagree i hi]
  have hev' : ∀ i, i < (x34 v n).size → (x34 v' (n + 1)).event i = (x34 v n).event i := by
    intro i hi
    rw [x34_size] at hi
    exact hev i hi
  refine ⟨by rw [x34_size, x34_size]; exact Nat.le_add_right n 1, rfl, hev', ?_⟩
  intro i j hi hj
  rw [x34_size] at hi hj
  have hpo : (x34 v' (n + 1)).po i j ↔ (x34 v n).po i j := by
    show (Execution.ofList (evs34 v' (n + 1)) (fun _ => 0) none).po i j ↔
      (Execution.ofList (evs34 v n) (fun _ => 0) none).po i j
    rw [ofList_po, ofList_po]
    constructor <;> rintro ⟨hlt, ea, eb, ha, hb, hctx, hfa, hfb⟩
    · have h2 : (x34 v' (n + 1)).event i = some ea := ha
      rw [x34_event_lt (Nat.lt_succ_of_lt hi)] at h2
      have h3 : ea = ev34val v' i := (Option.some_inj.mp h2).symm
      have h4 : (x34 v' (n + 1)).event j = some eb := hb
      rw [x34_event_lt (Nat.lt_succ_of_lt hj)] at h4
      have h5 : eb = ev34val v' j := (Option.some_inj.mp h4).symm
      refine ⟨hlt, ea, eb, ?_, ?_, hctx, hfa, hfb⟩
      · rw [h3, ← hagree i hi]; exact x34_event_lt hi
      · rw [h5, ← hagree j hj]; exact x34_event_lt hj
    · have h2 : (x34 v n).event i = some ea := ha
      rw [x34_event_lt hi] at h2
      have h3 : ea = ev34val v i := (Option.some_inj.mp h2).symm
      have h4 : (x34 v n).event j = some eb := hb
      rw [x34_event_lt hj] at h4
      have h5 : eb = ev34val v j := (Option.some_inj.mp h4).symm
      refine ⟨hlt, ea, eb, ?_, ?_, hctx, hfa, hfb⟩
      · rw [h3, hagree i hi]; exact x34_event_lt (Nat.lt_succ_of_lt hi)
      · rw [h5, hagree j hj]; exact x34_event_lt (Nat.lt_succ_of_lt hj)
  refine ⟨hpo, ?_⟩
  have hh : ∀ k, k < n → (x34 v' (n + 1)).event k = (x34 v n).event k := hev
  exact canonicalHandoff_congr hh hi hj

/-- Filling the answer step of `adv34 f` with the draw `d` gives the prefix
    execution with payload `d`. -/
theorem fillB_adv34_recv {f d : Nat} {h : List Execution}
    (hlast : lastExec (fun _ => 0) h = x34 0 3) :
    fillB (fun _ => 0) h (adv34 f (fun _ => 0) h) d = x34 d 4 := by
  have hstep : advStep34 (lastExec (fun _ => 0) h) (lastExec (fun _ => 0) h).size f =
      Ev.recv 0 ⟨0, 1, f⟩ := by
    rw [hlast, x34_size]
    unfold advStep34
    have hans : (x34 0 3).answersTo 0 = 0 := rfl
    simp only [hans, ↓reduceIte]
  have hstep' : advStep34 (x34 0 3) 3 f = Ev.recv 0 ⟨0, 1, f⟩ := by
    unfold advStep34
    have hans : (x34 0 3).answersTo 0 = 0 := rfl
    simp only [hans, ↓reduceIte]
  have hadv : adv34 f (fun _ => 0) h =
      Execution.ofList (evs34 0 3 ++ [Ev.recv 0 ⟨0, 1, f⟩]) (fun _ => 0) none := by
    simp only [adv34, hlast, x34_size, evListOf_x34, hstep']
    rfl
  have hnew : newEvent (fun _ => 0) h (adv34 f (fun _ => 0) h) =
      some (Ev.recv 0 ⟨0, 1, f⟩) := by
    rw [newEvent_adv34, hstep]
  simp only [fillB, hnew]
  rw [hadv]
  have hrep := ofList_recv_replace (l := evs34 0 3) (c := 0) (m := ⟨0, 1, f⟩)
    (m' := ⟨0, 1, d⟩) (dom := fun _ => 0) (dur := none) rfl rfl
  have hsize : (Execution.ofList (evs34 0 3 ++ [Ev.recv 0 ⟨0, 1, f⟩]) (fun _ => 0) none).size - 1 =
      (evs34 0 3 ++ [Ev.recv 0 ⟨0, 1, f⟩]).length - 1 := by
    simp only [ofList_size]
  rw [hsize, ← hrep]
  show Execution.ofList (evs34 0 3 ++ [Ev.recv 0 ⟨0, 1, d⟩]) (fun _ => 0) none = x34 d 4
  rw [show Ev.recv 0 ⟨0, 1, d⟩ = recvEv34 d from rfl, ← evs34_four]
  rfl

/-- The chains reached by `adv34 0` under a `[1, 1]` draw at question `0`:
    prefix executions with payload `0` up to the answer, then a drawn index. -/
theorem adv34_reached {decl : Decl} (hrand : decl.random 0 = [1, 1])
    {h : List Execution}
    (hr : ReachedB decl (fun _ => 0) (adv34 0 (fun _ => 0)) h) :
    (∀ x ∈ h, ∃ v m, x = x34 v m ∧ m ≤ h.length ∧ (m ≤ 3 → v = 0) ∧ (4 ≤ m → v ≤ 1)) ∧
    ∃ v, lastExec (fun _ => 0) h = x34 v h.length ∧ (h.length ≤ 3 → v = 0) ∧
      (4 ≤ h.length → v ≤ 1) := by
  have hrG : ReachedG (rndB decl (fun _ => 0)) (fillB (fun _ => 0)) (adv34 0 (fun _ => 0)) h :=
    hr
  clear hr
  induction hrG with
  | nil =>
    refine ⟨fun x hx => absurd hx List.not_mem_nil, 0, rfl, fun _ => rfl, ?_⟩
    intro hm
    exact absurd hm (by decide)
  | @step h0 d hd hpre ih =>
    obtain ⟨hmem, v, hlast, hv3, hv4⟩ := ih
    have hsize : (lastExec (fun _ => 0) h0).size = h0.length := by
      rw [hlast, x34_size]
    have hstep : advStep34 (lastExec (fun _ => 0) h0) (lastExec (fun _ => 0) h0).size 0 =
        ev34val v h0.length := by
      rw [hsize, hlast]
      exact advStep34_x34_gen (fun hm => (hv3 hm.le).symm)
    have hnew : newEvent (fun _ => 0) h0 (adv34 0 (fun _ => 0) h0) =
        some (ev34val v h0.length) := by
      rw [newEvent_adv34, hstep]
    by_cases hn3 : h0.length = 3
    · have hv0 : v = 0 := hv3 (by rw [hn3])
      have hrnd : rndB decl (fun _ => 0) h0 (adv34 0 (fun _ => 0) h0) = some [1, 1] := by
        have hne : ¬ (([1, 1] : List Nat) = []) := by
          intro hb; cases hb
        simp only [rndB, hnew, hn3, hv0,
          show ev34val 0 3 = recvEv34 0 from rfl, recvEv34]
        rw [hrand, if_neg hne]
      have hd2 : d < 2 := (hd [1, 1] hrnd).1
      have happ : fillB (fun _ => 0) h0 (adv34 0 (fun _ => 0) h0) d = x34 d 4 := by
        apply fillB_adv34_recv
        rw [hlast, hn3, hv0]
      have hmatch : (match rndB decl (fun _ => 0) h0 (adv34 0 (fun _ => 0) h0) with
          | some _ => fillB (fun _ => 0) h0 (adv34 0 (fun _ => 0) h0) d
          | none => adv34 0 (fun _ => 0) h0) = x34 d (h0.length + 1) := by
        rw [hrnd, hn3]
        exact happ
      refine ⟨?_, d, ?_, fun hm => absurd hm (by
        simp only [List.length_append, List.length_singleton, hn3]; decide),
        fun _ => Nat.le_of_lt_succ hd2⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨v₀, m₀, rfl, hm₀, h3₀, h4₀⟩ := hmem x hx
          refine ⟨v₀, m₀, rfl, ?_, h3₀, h4₀⟩
          rw [List.length_append, List.length_singleton]
          exact Nat.le_succ_of_le hm₀
        · simp only [List.mem_singleton] at hx
          refine ⟨d, 4, ?_, ?_, fun hm => absurd hm (by decide),
            fun _ => Nat.le_of_lt_succ hd2⟩
          · rw [hx]
            rw [hn3] at hmatch
            exact hmatch
          · rw [List.length_append, List.length_singleton, hn3]
      · simp only [lastExec, List.getLast?_append, List.getLast?_singleton, Option.some_or,
          Option.getD_some, List.length_append, List.length_singleton]
        exact hmatch
    · have hrnd : rndB decl (fun _ => 0) h0 (adv34 0 (fun _ => 0) h0) = none := by
        simp only [rndB, hnew]
        rcases ev34val_cases5 v h0.length with h1 | h1 | h1 | h1 | h1 | h1
        · simp only [h1, askEv34]
        · simp only [h1, tickEv34]
        · simp only [h1, touchEv34]
        · exfalso
          exact ev34val_not_recv hn3 0 ⟨0, 1, v⟩ (by rw [h1]; rfl)
        · simp only [h1, tickTEv34]
        · simp only [h1, sendEv34]
      have happ : adv34 0 (fun _ => 0) h0 = x34 v (h0.length + 1) := by
        apply adv34_x34_gen _ hlast
        intro hm
        exact absurd hm hn3
      have hmatch : (match rndB decl (fun _ => 0) h0 (adv34 0 (fun _ => 0) h0) with
          | some _ => fillB (fun _ => 0) h0 (adv34 0 (fun _ => 0) h0) d
          | none => adv34 0 (fun _ => 0) h0) = x34 v (h0.length + 1) := by
        rw [hrnd]
        exact happ
      have hv03 : h0.length + 1 ≤ 3 → v = 0 := by
        intro hm
        exact hv3 (Nat.le_trans (Nat.le_succ h0.length) hm)
      have hv4' : 4 ≤ h0.length + 1 → v ≤ 1 := by
        intro hm
        have h3le : 3 ≤ h0.length := Nat.succ_le_succ_iff.mp hm
        have h4le : 4 ≤ h0.length := Nat.lt_of_le_of_ne h3le (fun hh => hn3 hh.symm)
        exact hv4 h4le
      refine ⟨?_, v, ?_, fun hm => hv03 (by
        simpa only [List.length_append, List.length_singleton] using hm), fun hm =>
        hv4' (by simpa only [List.length_append, List.length_singleton] using hm)⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨v₀, m₀, rfl, hm₀, h3₀, h4₀⟩ := hmem x hx
          refine ⟨v₀, m₀, rfl, ?_, h3₀, h4₀⟩
          rw [List.length_append, List.length_singleton]
          exact Nat.le_succ_of_le hm₀
        · simp only [List.mem_singleton] at hx
          refine ⟨v, h0.length + 1, by rw [hx]; exact hmatch, ?_,
            fun hm => hv03 (by
              simpa only [List.length_append, List.length_singleton] using hm),
            fun hm => hv4' (by
              simpa only [List.length_append, List.length_singleton] using hm)⟩
          rw [List.length_append, List.length_singleton]
      · simp only [lastExec, List.getLast?_append, List.getLast?_singleton, Option.some_or,
          Option.getD_some, List.length_append, List.length_singleton]
        exact hmatch

theorem two_pow64_ge_two : 2 ≤ 2 ^ 64 :=
  Nat.le_self_pow (Nat.ne_of_gt (by decide : 64 > 0)) 2

theorem adv34_valid {M : CodeModel} {h : Hw} {t : String} {b : Nat}
    (hask : (M.code t).instr b = some (.ask 0))
    (htake : (M.code t).instr (b + 1) = some (.take 1 0))
    (hmp : (M.code t).instr (b + 2) = some (.msgPayload 2 1))
    (hsend : (M.code t).instr (b + 3) = some (.send 0 2 0 0 false none))
    (hjump : (M.code t).instr (b + 4) = some (.jump (b + 3)))
    (hentry : (M.code t).entry 0 = b)
    (hout : ∀ c, (M.decl t).outside c = false)
    (hdom : ∀ c, M.initDom t c = 0)
    (hdurable : durableOfText t = none)
    (hqlab : ∀ q, (M.decl t).qlabel q = if q = 0 then 1 else 0)
    (hdur : h.dur = fun _ _ _ => 1) (htouch : h.touch = fun _ _ _ => 0)
    (htc : h.timingCell = fun _ => 0) (hrand : (M.decl t).random 0 = [1, 1]) :
    AdversaryB.Valid (M.execsB t h) (M.decl t) (fun _ => 0) (adv34 0 (fun _ => 0)) := by
  intro hh d hr hdD
  obtain ⟨-, v, hlast, hv3, hv4⟩ := adv34_reached hrand hr
  have hexecs : ∀ v n, v < 2 ^ 64 → M.execsB t h (x34 v n) :=
    fun v n hv => execsB34_of hask htake hmp hsend hjump hentry hout hdom hdurable hqlab
      hdur htouch htc hv n
  have hvlt : v < 2 ^ 64 := by
    by_cases h4 : 4 ≤ hh.length
    · exact Nat.lt_of_le_of_lt (hv4 h4) (Nat.lt_of_lt_of_le (by decide) two_pow64_ge_two)
    · have hv0 : v = 0 := hv3 (by omega)
      rw [hv0]
      exact Nat.lt_of_lt_of_le (by decide) two_pow64_ge_two
  have hstep : advStep34 (lastExec (fun _ => 0) hh) (lastExec (fun _ => 0) hh).size 0 =
      ev34val v hh.length := by
    have hsize : (lastExec (fun _ => 0) hh).size = hh.length := by
      rw [hlast, x34_size]
    rw [hsize, hlast]
    exact advStep34_x34_gen (fun hm => (hv3 hm.le).symm)
  have hnew : newEvent (fun _ => 0) hh (adv34 0 (fun _ => 0) hh) =
      some (ev34val v hh.length) := by
    rw [newEvent_adv34, hstep]
  by_cases hn3 : hh.length = 3
  · have hv0 : v = 0 := hv3 hn3.le
    have hrnd : rndB (M.decl t) (fun _ => 0) hh (adv34 0 (fun _ => 0) hh) = some [1, 1] := by
      have hne : ¬ (([1, 1] : List Nat) = []) := by
        intro hb; cases hb
      simp only [rndB, hnew, hn3, hv0, show ev34val 0 3 = recvEv34 0 from rfl, recvEv34]
      rw [hrand, if_neg hne]
    have hd2 : d < 2 := (hdD [1, 1] hrnd).1
    have hfill : fillB (fun _ => 0) hh (adv34 0 (fun _ => 0) hh) d = x34 d 4 := by
      apply fillB_adv34_recv
      rw [hlast, hn3, hv0]
    refine ⟨?_, ?_, ?_⟩
    · rw [hlast, hn3, hv0, hfill]
      apply x34_extends_of_agree
      intro i hi
      exact ev34val_indep (by omega) (fun hs => by omega) d
    · simp only [hfill, hlast, x34_size, hn3]
    · rw [hfill]
      exact hexecs d 4 (Nat.lt_of_lt_of_le hd2 two_pow64_ge_two)
  · have hfill : fillB (fun _ => 0) hh (adv34 0 (fun _ => 0) hh) d =
        adv34 0 (fun _ => 0) hh := by
      simp only [fillB, hnew]
      rcases ev34val_cases5 v hh.length with h1 | h1 | h1 | h1 | h1 | h1
      · simp only [h1, askEv34]
      · simp only [h1, tickEv34]
      · simp only [h1, touchEv34]
      · exfalso
        rw [show recvEv34 v = Ev.recv 0 ⟨0, 1, v⟩ from rfl] at h1
        exact ev34val_not_recv hn3 0 ⟨0, 1, v⟩ h1
      · simp only [h1, tickTEv34]
      · simp only [h1, sendEv34]
    have happ : adv34 0 (fun _ => 0) hh = x34 v (hh.length + 1) :=
      adv34_x34_gen (fun hm => absurd hm hn3) hlast
    refine ⟨?_, ?_, ?_⟩
    · rw [hlast, hfill, happ]
      exact x34_extends_succ v hh.length
    · rw [hfill, happ, hlast, x34_size, x34_size]
    · rw [hfill, happ]
      exact hexecs v _ hvlt

theorem adv34_once {decl : Decl} (hrand : decl.random 0 = [1, 1]) :
    AdversaryB.OncePerAsk decl (fun _ => 0) (adv34 0 (fun _ => 0)) := by
  intro hh c m hr hne _
  obtain ⟨-, v, hlast, hv3, -⟩ := adv34_reached hrand hr
  have hsize : (lastExec (fun _ => 0) hh).size = hh.length := by
    rw [hlast, x34_size]
  have hstep : advStep34 (lastExec (fun _ => 0) hh) (lastExec (fun _ => 0) hh).size 0 =
      ev34val v hh.length := by
    rw [hsize, hlast]
    exact advStep34_x34_gen (fun hm => (hv3 hm.le).symm)
  rw [newEvent_adv34, hstep] at hne
  simp only [Option.some.injEq] at hne
  have hlen3 : hh.length = 3 := by
    by_contra hc
    exact ev34val_not_recv hc c m hne
  have hv0 : v = 0 := hv3 hlen3.le
  rw [hlast, hlen3, hv0]
  have hcm : c = 0 ∧ m = ⟨0, 1, 0⟩ := by
    rw [hv0, hlen3] at hne
    have h2 : ev34val 0 3 = Ev.recv c m := hne
    simp only [show ev34val 0 3 = recvEv34 0 from rfl, recvEv34, Ev.recv.injEq] at h2
    exact ⟨h2.1.symm, h2.2.symm⟩
  obtain ⟨rfl, rfl⟩ := hcm
  have e0 : (x34 0 3).event 0 = some askEv34 := x34_event_lt (by decide)
  have e1 : (x34 0 3).event 1 = some tickEv34 := x34_event_lt (by decide)
  have e2 : (x34 0 3).event 2 = some touchEv34 := x34_event_lt (by decide)
  have hrecv : (x34 0 3).countEv (fun e => match e with
      | .recv c' m' => c' == 0 && m'.qid == (⟨0, 1, 0⟩ : Message).qid | _ => false) = 0 := by
    simp only [Execution.countEv, x34_size, show List.range 3 = [0, 1, 2] from rfl,
      e0, e1, e2, askEv34, tickEv34, touchEv34, show (⟨0, 1, 0⟩ : Message).qid = 0 from rfl]
    rfl
  have hask : (x34 0 3).countEv (fun e => match e with
      | .ask c' q => c' == 0 && q == (⟨0, 1, 0⟩ : Message).qid | _ => false) = 1 := by
    simp only [Execution.countEv, x34_size, show List.range 3 = [0, 1, 2] from rfl,
      e0, e1, e2, askEv34, tickEv34, touchEv34, show (⟨0, 1, 0⟩ : Message).qid = 0 from rfl]
    rfl
  rw [hrecv, hask]
  exact Nat.zero_lt_one

/-- `adv34 0` and `adv34 1` differ only in the forced answer payload. -/
theorem adv34_neighbour :
    NeighbourB (fun _ => 0) 0 (adv34 0 (fun _ => 0)) (adv34 1 (fun _ => 0)) := by
  refine ⟨0, fun hh => ?_⟩
  by_cases hn3 : (lastExec (fun _ => 0) hh).size = 3
  · by_cases hans : (lastExec (fun _ => 0) hh).answersTo 0 = 0
    · right
      have hstep0 : advStep34 (lastExec (fun _ => 0) hh) (lastExec (fun _ => 0) hh).size 0 =
          Ev.recv 0 ⟨0, 1, 0⟩ := by
        unfold advStep34
        simp only [hn3, hans, ↓reduceIte]
      have hstep1 : advStep34 (lastExec (fun _ => 0) hh) (lastExec (fun _ => 0) hh).size 1 =
          Ev.recv 0 ⟨0, 1, 1⟩ := by
        unfold advStep34
        simp only [hn3, hans, ↓reduceIte]
      have hadv0 : adv34 0 (fun _ => 0) hh =
          Execution.ofList (evListOf (lastExec (fun _ => 0) hh) ++ [Ev.recv 0 ⟨0, 1, 0⟩])
            (fun _ => 0) (lastExec (fun _ => 0) hh).durRegion := by
        simp only [adv34, hstep0]
      have hadv1 : adv34 1 (fun _ => 0) hh =
          Execution.ofList (evListOf (lastExec (fun _ => 0) hh) ++ [Ev.recv 0 ⟨0, 1, 1⟩])
            (fun _ => 0) (lastExec (fun _ => 0) hh).durRegion := by
        simp only [adv34, hstep1]
      refine ⟨hans, 0, ⟨0, 1, 0⟩, ⟨0, 1, 1⟩, ?_, rfl, rfl, rfl, ?_⟩
      · rw [newEvent_adv34, hstep0]
      · rw [hadv0, hadv1]
        simp only [ofList_size]
        exact ofList_recv_replace rfl rfl
    · left
      have hstep0 : advStep34 (lastExec (fun _ => 0) hh) (lastExec (fun _ => 0) hh).size 0 =
          Ev.recv 0 ⟨0, 1, 0⟩ := by
        unfold advStep34
        simp only [hn3, hans, ↓reduceIte]
      have hstep1 : advStep34 (lastExec (fun _ => 0) hh) (lastExec (fun _ => 0) hh).size 1 =
          Ev.recv 0 ⟨0, 1, 0⟩ := by
        unfold advStep34
        simp only [hn3, hans, ↓reduceIte]
      simp only [adv34, hstep0, hstep1]
  · left
    have hstep : advStep34 (lastExec (fun _ => 0) hh) (lastExec (fun _ => 0) hh).size 1 =
        advStep34 (lastExec (fun _ => 0) hh) (lastExec (fun _ => 0) hh).size 0 := by
      unfold advStep34
      simp only [hn3, ↓reduceIte]
    simp only [adv34, hstep]


end Gabbro.Core.Goal.M1.RefNamed
