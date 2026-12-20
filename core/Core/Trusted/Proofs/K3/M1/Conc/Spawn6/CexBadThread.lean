module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn6.CexBadExec
public import Core.Trusted.Proofs.K3.M1.Conc.Spawn3.SjRunsB

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The two threads of the touch-order execution at `p_spawnjoin` (assignment
  K3-W6b r3): context `0` runs its silent `const` (tick, touch), its first send
  and the spawn of context `1`; context `1` stops, its tick and touch after its
  end and before context `0`'s spawn touch. Hardware has duration `w + 1` and
  touch `w + 1` at timing state `w`, and timing cell `0` throughout, so the
  pending timing states are `0, 1, 2` for context `0`'s three instructions and
  the tick durations and touch values are those of `evsSjBad`.
-/

/-- The thread of context `0` in the touch-order execution. -/
theorem sjBad_thread0 {M : CodeModel} (hE : M.elaborate = elaborateText) {hw : Hw}
    (hdur : ∀ ins w v, hw.dur ins w v = w + 1)
    (htouch : ∀ w ins t, hw.touch w ins t = w + 1) (tcell : ∀ d, hw.timingCell d = 0) :
    Thread xSjBad (M.code p_spawnjoin) hw 0 (TCtl.init (M.code p_spawnjoin) 0)
      [(0, .tick 0 1 false), (1, .touch 0 0 1), (2, .send 0 ⟨1, 0, 1⟩ 0 false none),
       (3, .tick 0 2 false), (4, .touch 0 0 2), (5, .spawn 0 1 0),
       (8, .tick 0 3 false), (10, .touch 0 0 4)] := by
  have hcode : M.code p_spawnjoin = elaborateText p_spawnjoin := pSpawnJoin_code_of hE
  set C : Code := M.code p_spawnjoin with hCdef
  set t0 : TCtl := TCtl.init C 0 with ht0def
  have ht0pc : t0.pc = 4 := (sjEntry_spawnjoin hE).1 0 (fun h => Nat.succ_ne_zero 0 h.symm)
  set a0 : TCtl := t0.atJoin C.joinAt with ha0def
  have ha0pc : a0.pc = 4 := ht0pc
  have ha0reg : ∀ r, a0.reg r = 0 := fun _ => rfl
  have ha0lab : ∀ r, a0.lab r = 0 := fun _ => rfl
  have ha0rel : ∀ r, a0.rel r = false := fun _ => rfl
  have ha0ctlLab : a0.ctlLab = 0 := rfl
  set a1 : TCtl := (a0.put 0 1 a0.ctlLab).next with ha1def
  have ha1pc : a1.pc = 5 := by
    show a0.pc + 1 = 5
    rw [ha0pc]
  have hmod1 : (1 : Nat) % 2 ^ 64 = 1 := by
    apply Nat.mod_eq_of_lt
    have hle : (2 : Nat) ^ 1 ≤ 2 ^ 64 := pow_le_pow_right₀ (by omega) (by omega)
    have h2 : (2 : Nat) ^ 1 = 2 := rfl
    omega
  have ha1reg0 : a1.reg 0 = 1 := by
    show (if 0 = 0 then 1 % 2 ^ 64 else a0.reg 0) = 1
    rw [if_pos rfl, hmod1]
  have ha1lab0 : a1.lab 0 = 0 := by
    show (if 0 = 0 then a0.ctlLab else a0.lab 0) = 0
    rw [if_pos rfl, ha0ctlLab]
  have ha1rel0 : a1.rel 0 = false := by
    show (if 0 = 0 then false else a0.rel 0) = false
    rw [if_pos rfl]
  have ha1ctlLab : a1.ctlLab = 0 := ha0ctlLab
  set b1 : TCtl := { a1 with owed := none } with hb1def
  have hb1pc : b1.pc = 5 := ha1pc
  have hb1reg0 : b1.reg 0 = 1 := ha1reg0
  have hb1lab0 : b1.lab 0 = 0 := ha1lab0
  have hb1rel0 : b1.rel 0 = false := ha1rel0
  have hb1ctlLab : b1.ctlLab = 0 := ha1ctlLab
  set aj1 : TCtl := b1.atJoin C.joinAt with haj1def
  have haj1reg0 : aj1.reg 0 = 1 := hb1reg0
  have haj1lab0 : aj1.lab 0 = 0 := hb1lab0
  have haj1rel0 : aj1.rel 0 = false := hb1rel0
  have haj1ctlLab : aj1.ctlLab = 0 := hb1ctlLab
  set s1 : TCtl := aj1.next with hs1def
  have hs1pc : s1.pc = 6 := by
    show aj1.pc + 1 = 6
    have : aj1.pc = 5 := hb1pc
    rw [this]
  set b2 : TCtl := { s1 with owed := none } with hb2def
  have hb2pc : b2.pc = 6 := hs1pc
  have hb2reg0 : b2.reg 0 = 1 := haj1reg0
  set aj2 : TCtl := b2.atJoin C.joinAt with haj2def
  have haj2reg0 : aj2.reg 0 = 1 := hb2reg0
  set s2 : TCtl := aj2.next with hs2def
  have hs2pc : s2.pc = 7 := by
    show aj2.pc + 1 = 7
    have : aj2.pc = 6 := hb2pc
    rw [this]
  have hinstr_const : C.instr t0.pc = some (.const 0 1) := by
    rw [ht0pc, hcode]
    have h0 := elaborateText_printTextOf_instr pSpawnJoin_textOk pSpawnJoin_ne (i := 0)
      (s := .const (.num 0) 1) (by simp only [pSpawnJoinS, List.getElem?_cons_zero])
    exact h0
  have hinstr_send : C.instr b1.pc = some (.send 0 0 0 0 false none) := by
    rw [hb1pc, hcode]
    have h0 := elaborateText_printTextOf_instr pSpawnJoin_textOk pSpawnJoin_ne (i := 1)
      (s := .send (.num 0) (.num 0) 0 0 false none)
      (by simp only [pSpawnJoinS, List.getElem?_cons_succ, List.getElem?_cons_zero])
    exact h0
  have hinstr_spawn : C.instr b2.pc = some (.spawn 0 0) := by
    rw [hb2pc, hcode]
    have h0 := elaborateText_printTextOf_instr pSpawnJoin_textOk pSpawnJoin_ne (i := 2)
      (s := .spawn (.num 0) 0)
      (by simp only [pSpawnJoinS, List.getElem?_cons_succ, List.getElem?_cons_zero])
    exact h0
  have hemits_send : Emits xSjBad hw (fun ins' => hw.dur ins' 1 (aj1.view ins')) 0 2 aj1
      (.send 0 0 0 0 false none) (.send 0 ⟨1, 0, 1⟩ 0 false none) s1 := by
    have hev : (.send 0 ⟨aj1.reg 0, joinLabel (joinLabel (joinLabel 0 (aj1.lab 0))
          (if false && aj1.rel 0 then 0 else aj1.lab 0)) aj1.ctlLab, aj1.reg 0⟩
        0 (false && aj1.rel 0) none) =
        (.send 0 ⟨1, 0, 1⟩ 0 false none : Ev) := by
      rw [haj1reg0, haj1lab0, haj1rel0, haj1ctlLab]
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, joinLabel, Nat.zero_or]
    rw [← hev]
    exact Emits.send 0 0 0 0 false none none rfl
  have hemits_spawn : Emits xSjBad hw (fun ins' => hw.dur ins' 2 (aj2.view ins')) 0 5 aj2
      (.spawn 0 0) (.spawn 0 1 0) s2 := by
    have hev : (.spawn 0 (aj2.reg 0) 0 : Ev) = .spawn 0 1 0 := by rw [haj2reg0]
    rw [← hev]
    exact Emits.spawn 0 0
  have hrest_spawn : Thread xSjBad C hw 0
      { s2 with owed := some ⟨.spawn 0 0, b2.view (.spawn 0 0),
        b2.touchOf s2 (.spawn 0 0), hw.timingCell 0, 2, false⟩ }
      [(8, .tick 0 3 false), (10, .touch 0 0 4)] := by
    have hu8 : xSjBad.uarchAt 8 (hw.timingCell 0) = 2 := by
      rw [tcell 0]
      exact sjBad_uarchAt_values 8 (by omega)
    have htouch10 : Thread xSjBad C hw 0
        { s2 with owed := some ⟨.spawn 0 0, b2.view (.spawn 0 0),
          b2.touchOf s2 (.spawn 0 0), hw.timingCell 0, 2, true⟩ }
        [(10, .touch 0 0 4)] := by
      have hu10 : xSjBad.uarchAt 10 0 = 3 := sjBad_uarchAt_values 10 (by omega)
      rw [show (.touch 0 0 4 : Ev) = .touch 0 (hw.timingCell 0)
          (hw.touch (xSjBad.uarchAt 10 (hw.timingCell 0)) (.spawn 0 0)
            (b2.touchOf s2 (.spawn 0 0))) from by rw [tcell 0 0, htouch, hu10]]
      exact @Thread.touch xSjBad C hw 0 { s2 with owed := some ⟨.spawn 0 0,
          b2.view (.spawn 0 0), b2.touchOf s2 (.spawn 0 0), hw.timingCell 0, 2, true⟩ }
        ⟨.spawn 0 0, b2.view (.spawn 0 0),
          b2.touchOf s2 (.spawn 0 0), hw.timingCell 0, 2, true⟩
        10 [] rfl rfl (Thread.done _)
    rw [show (.tick 0 3 false : Ev) = .tick 0 (hw.dur (.spawn 0 0) 2
        (b2.view (.spawn 0 0))) false from by rw [hdur]]
    exact @Thread.tick xSjBad C hw 0 { s2 with owed := some ⟨.spawn 0 0,
        b2.view (.spawn 0 0), b2.touchOf s2 (.spawn 0 0), hw.timingCell 0, 2, false⟩ }
      ⟨.spawn 0 0, b2.view (.spawn 0 0),
        b2.touchOf s2 (.spawn 0 0), hw.timingCell 0, 2, false⟩
      8 [(10, .touch 0 0 4)] rfl rfl hu8 htouch10
  have hspawn : Thread xSjBad C hw 0 b2
      [(5, .spawn 0 1 0), (8, .tick 0 3 false), (10, .touch 0 0 4)] :=
    Thread.emit 0 2 rfl hinstr_spawn hemits_spawn (sjBad_domainAt_zero 5) hrest_spawn
  have hrest_send : Thread xSjBad C hw 0
      { s1 with owed := some ⟨.send 0 0 0 0 false none, b1.view (.send 0 0 0 0 false none),
        b1.touchOf s1 (.send 0 0 0 0 false none), hw.timingCell 0, 1, false⟩ }
      [(3, .tick 0 2 false), (4, .touch 0 0 2), (5, .spawn 0 1 0),
       (8, .tick 0 3 false), (10, .touch 0 0 4)] := by
    have hu3 : xSjBad.uarchAt 3 (hw.timingCell 0) = 1 := by
      rw [tcell 0]
      exact sjBad_uarchAt_values 3 (by omega)
    have htouch4 : Thread xSjBad C hw 0
        { s1 with owed := some ⟨.send 0 0 0 0 false none,
          b1.view (.send 0 0 0 0 false none),
          b1.touchOf s1 (.send 0 0 0 0 false none), hw.timingCell 0, 1, true⟩ }
        [(4, .touch 0 0 2), (5, .spawn 0 1 0), (8, .tick 0 3 false), (10, .touch 0 0 4)] := by
      have hu4 : xSjBad.uarchAt 4 0 = 1 := sjBad_uarchAt_values 4 (by omega)
      nth_rewrite 1 [show (.touch 0 0 2 : Ev) = .touch 0 (hw.timingCell 0)
          (hw.touch (xSjBad.uarchAt 4 (hw.timingCell 0)) (.send 0 0 0 0 false none)
            (b1.touchOf s1 (.send 0 0 0 0 false none))) from by rw [tcell 0 0, htouch, hu4]]
      exact @Thread.touch xSjBad C hw 0 { s1 with owed := some ⟨.send 0 0 0 0 false none,
            b1.view (.send 0 0 0 0 false none),
            b1.touchOf s1 (.send 0 0 0 0 false none), hw.timingCell 0, 1, true⟩ }
        ⟨.send 0 0 0 0 false none, b1.view (.send 0 0 0 0 false none),
          b1.touchOf s1 (.send 0 0 0 0 false none), hw.timingCell 0, 1, true⟩
        4 [(5, .spawn 0 1 0), (8, .tick 0 3 false), (10, .touch 0 0 4)] rfl rfl hspawn
    nth_rewrite 1 [show (.tick 0 2 false : Ev) = .tick 0 (hw.dur (.send 0 0 0 0 false none) 1
        (b1.view (.send 0 0 0 0 false none))) false from by rw [hdur]]
    exact @Thread.tick xSjBad C hw 0 { s1 with owed := some ⟨.send 0 0 0 0 false none,
        b1.view (.send 0 0 0 0 false none),
        b1.touchOf s1 (.send 0 0 0 0 false none), hw.timingCell 0, 1, false⟩ }
      ⟨.send 0 0 0 0 false none, b1.view (.send 0 0 0 0 false none),
        b1.touchOf s1 (.send 0 0 0 0 false none), hw.timingCell 0, 1, false⟩
      3 [(4, .touch 0 0 2), (5, .spawn 0 1 0), (8, .tick 0 3 false), (10, .touch 0 0 4)]
      rfl rfl hu3 htouch4
  have hsend : Thread xSjBad C hw 0 b1
      [(2, .send 0 ⟨1, 0, 1⟩ 0 false none), (3, .tick 0 2 false), (4, .touch 0 0 2),
       (5, .spawn 0 1 0), (8, .tick 0 3 false), (10, .touch 0 0 4)] :=
    Thread.emit 0 1 rfl hinstr_send hemits_send (sjBad_domainAt_zero 2) hrest_send
  have hrest_const : Thread xSjBad C hw 0
      { a1 with owed := some ⟨.const 0 1, t0.view (.const 0 1),
        t0.touchOf a1 (.const 0 1), hw.timingCell 0, 0, false⟩ }
      [(0, .tick 0 1 false), (1, .touch 0 0 1), (2, .send 0 ⟨1, 0, 1⟩ 0 false none),
       (3, .tick 0 2 false), (4, .touch 0 0 2), (5, .spawn 0 1 0),
       (8, .tick 0 3 false), (10, .touch 0 0 4)] := by
    have htouch1 : Thread xSjBad C hw 0
        { a1 with owed := some ⟨.const 0 1, t0.view (.const 0 1),
          t0.touchOf a1 (.const 0 1), hw.timingCell 0, 0, true⟩ }
        [(1, .touch 0 0 1), (2, .send 0 ⟨1, 0, 1⟩ 0 false none), (3, .tick 0 2 false),
         (4, .touch 0 0 2), (5, .spawn 0 1 0), (8, .tick 0 3 false), (10, .touch 0 0 4)] := by
      have hu1 : xSjBad.uarchAt 1 0 = 0 := sjBad_uarchAt_values 1 (by omega)
      nth_rewrite 1 [show (.touch 0 0 1 : Ev) = .touch 0 (hw.timingCell 0)
          (hw.touch (xSjBad.uarchAt 1 (hw.timingCell 0)) (.const 0 1)
            (t0.touchOf a1 (.const 0 1))) from by rw [tcell 0 0, htouch, hu1]]
      exact @Thread.touch xSjBad C hw 0 { a1 with owed := some ⟨.const 0 1,
            t0.view (.const 0 1), t0.touchOf a1 (.const 0 1), hw.timingCell 0, 0, true⟩ }
        ⟨.const 0 1, t0.view (.const 0 1),
          t0.touchOf a1 (.const 0 1), hw.timingCell 0, 0, true⟩
        1 [(2, .send 0 ⟨1, 0, 1⟩ 0 false none), (3, .tick 0 2 false), (4, .touch 0 0 2),
           (5, .spawn 0 1 0), (8, .tick 0 3 false), (10, .touch 0 0 4)] rfl rfl hsend
    have hu0 : xSjBad.uarchAt 0 (hw.timingCell 0) = 0 := by
      rw [tcell 0]
      exact sjBad_uarchAt_values 0 (by omega)
    nth_rewrite 1 [show (.tick 0 1 false : Ev) = .tick 0 (hw.dur (.const 0 1) 0
        (t0.view (.const 0 1))) false from by rw [hdur]]
    exact @Thread.tick xSjBad C hw 0 { a1 with owed := some ⟨.const 0 1,
        t0.view (.const 0 1), t0.touchOf a1 (.const 0 1), hw.timingCell 0, 0, false⟩ }
      ⟨.const 0 1, t0.view (.const 0 1),
        t0.touchOf a1 (.const 0 1), hw.timingCell 0, 0, false⟩
      0 [(1, .touch 0 0 1), (2, .send 0 ⟨1, 0, 1⟩ 0 false none), (3, .tick 0 2 false),
         (4, .touch 0 0 2), (5, .spawn 0 1 0), (8, .tick 0 3 false), (10, .touch 0 0 4)]
      rfl rfl hu0 htouch1
  exact Thread.silent 0 0 rfl hinstr_const (Silent.const 0 1) (sjBad_domainAt_zero 0)
    hrest_const

/-- The thread of context `1` in the touch-order execution: its stop, then the
    tick and touch of the stop, the touch before context `0`'s spawn touch. -/
theorem sjBad_thread1 {M : CodeModel} (hE : M.elaborate = elaborateText) {hw : Hw}
    (hdur : ∀ ins w v, hw.dur ins w v = w + 1)
    (htouch : ∀ w ins t, hw.touch w ins t = w + 1) (tcell : ∀ d (shp : Nat), hw.timingCell d = 0) :
    Thread xSjBad (M.code p_spawnjoin) hw 1 (TCtl.init (M.code p_spawnjoin) 1)
      [(6, .endCtx 1 0), (7, .tick 1 3 false), (9, .touch 1 0 3)] := by
  have hcode : M.code p_spawnjoin = elaborateText p_spawnjoin := pSpawnJoin_code_of hE
  set C : Code := M.code p_spawnjoin with hCdef
  set t1 : TCtl := TCtl.init C 1 with ht1def
  have ht1pc : t1.pc = 11 := (sjEntry_spawnjoin hE).2
  have hinstr_stop : C.instr t1.pc = some .stop := by
    rw [ht1pc, hcode]
    have h0 := elaborateText_printTextOf_instr pSpawnJoin_textOk pSpawnJoin_ne (i := 7)
      (s := .stop)
      (by simp only [pSpawnJoinS, List.getElem?_cons_succ, List.getElem?_cons_zero])
    exact h0
  have htail : StopTail xSjBad hw 1 0 t1 [(7, .tick 1 3 false), (9, .touch 1 0 3)] := by
    have hu7 : xSjBad.uarchAt 7 0 = 2 := sjBad_uarchAt_values 7 (by omega)
    have hu9 : xSjBad.uarchAt 9 0 = 2 := sjBad_uarchAt_values 9 (by omega)
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact Or.inr (Or.inl (by rw [tcell 0 0, hdur, hu7]))
      · exact Or.inr (Or.inr (by rw [tcell 0 0, htouch, hu9]))
    · intro p hp q hq hp' hq'
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp hq
      rcases hp with rfl | rfl
      · rcases hq with rfl | rfl
        · rfl
        · obtain ⟨d, r, hd⟩ := hq'
          cases hd
      · obtain ⟨d, r, hd⟩ := hp'
        cases hd
    · intro p hp q hq hp' hq'
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp hq
      rcases hp with rfl | rfl
      · obtain ⟨a, b, hd⟩ := hp'
        cases hd
      · rcases hq with rfl | rfl
        · obtain ⟨a, b, hd⟩ := hq'
          cases hd
        · rfl
  exact Thread.stop 0 rfl hinstr_stop sjBad_domainAt_one_end htail

end Gabbro.Core.Goal.M1
