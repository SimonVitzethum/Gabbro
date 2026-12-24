module

public import Core.Lang.M0a.Proofs.B.Blocks
public import Core.Lang.M0a.Proofs.B.Lock.Closing
public import Core.Lang.M0a.Proofs.Crew.Owned

/-
  The arrays in the lines of a loop, and of every block.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {num : Numbers} {d : Decls} {b k : Body} {vs : Homes} {n g l : Nat} {s : Vals} {R S : Regs} {c : Cond}
  {invs : List Cond} {m : Num} {x kk tl : KCode}

theorem fine_tail {M : Nat} {E : Regs → Prop} {a : KCode} (ha : a.Soft n) (ho : Onto R a S .done) (h : E S) :
    Fine (InHand M me) E R a :=
  ⟨fun hl => KCode.Soft.hand hl ha, fun hl => by cases (ho _ _).mp hl; exact h⟩

/-- What holds before each test of the loop that began with `s` and `R`: the clauses and the test as the source has
    them, the owners of the arrays, and what is needed to go on to a run from the beginning. -/
structure Round (num : Numbers) (p : Place) (b k : Body) (vs : Homes) (n g : Nat) (c : Cond) (invs : List Cond)
    (m : Num) (s : Vals) (R : Regs) (t : Vals) (S : Regs) (v : Bool) : Prop where
  head : Head num vs n g c invs t S v
  own : Own vs t S
  again : Again num b.assigned p invs s t
  runs : ∀ {tr o}, Run num t (.loop c invs m b k) tr o → ∃ tr, Run num s (.loop c invs m b k) tr o
  keep : ∀ r, r < n → vs.Free r → S.num r = R.num r

/-- One pass from a test to the next. -/
theorem owned_pass (hd : d.Fits num) (h : Setting num vs n g l c invs m b k x kk tl) (ihb : Owned d num me b)
    (hx : x = (b.low num vs (g + 1 + m.measureRegs)).1) {p : Place} {ms : List Int}
    (hsafe : Safe num s (.loop c invs m b k)) {t : Vals} (hr : Round num p b k vs n g c invs m s R t S true)
    {r : Place} {ws ws' : List Place} (h3 : b.check d r = .ok ws) (h4 : ws.mapM (Place.leave t.length) = .ok ws')
    {u : Nat × Nat} (hu : m.sides t = some u) (hrt : r.Of d.memory num t ms)
    (ha : ∀ {tr s'}, Run num t b tr (.fin s') → Again num b.assigned p invs s (s'.leave t.length)) :
    Fine (InHand (roomWith d.memory num) me) (fun T => ∃ t v, Round num p b k vs n g c invs m s R t T v) S
      (measureStart vs m (g + 1) (x.app tl)) := by
  have hst : Safe num t (.loop c invs m b k) := fun tr hw => by
    obtain ⟨_, hw⟩ := hr.runs hw
    exact hsafe _ hw
  have hlen := hr.head.fit.hold.length
  obtain ⟨S1, p1, hf1, k1, k2, ho⟩ := pass_start h hr.head.fit hu
  rw [measureStart_app]
  refine fine_onto (measureStart_soft m (Nat.le_refl (g + 1))) (ho .done) ?_
  refine fine_app (E' := Ending num b vs (g + 1 + m.measureRegs) S1 t) ?_ ?_
  · rw [hx]
    exact ihb h3 hrt hf1 (hr.own.same p1.arr)
  · rintro T ⟨tr, us, s', h5, h6, h7, h8⟩
    obtain ⟨T', v, h9, h10, h11⟩ := pass_end h hst hr.head.fit hr.head.cond hu p1 k1 k2 h5 h6
    have hsoft : tl.Soft n := by
      rw [h.tail]
      split
      · trivial
      · exact tail_soft c invs m h.start (Nat.le_trans (Nat.le_trans h.start (by omega)) h.past)
    refine fine_tail hsoft h10 ⟨_, v, h9, ?_, ha h5, fun hr' => ?_, fun r hlt hfr =>
      (h11 r hlt hfr).trans (hr.keep r hlt hfr)⟩
    · have hpast := KCode.Soft.past ((h10 _ _).mpr (.done T')) hsoft _ rfl
      obtain ⟨w, hw, h12⟩ := (good_all hd b h3 hrt h5).2 _ rfl
      obtain ⟨_, _, h13⟩ := mapM_there h4 w hw
      rw [hlen] at h13 ⊢
      exact (h7.leave h8 h12 h13).same hpast.arr
    · obtain ⟨h12, ⟨y, h13, h14⟩, _⟩ := safe_pass hst hr.head.cond hu h5
      exact hr.runs (.loopPass hr.head.holds hr.head.cond hu h5 h12 h13 h14 hr')

theorem owned_loop (hd : d.Fits num) (hn : num.Small) (hs : num.At me) (ihb : Owned d num me b)
    (ih : Owned d num me k) :
    Owned d num me (.loop c invs m b k) := by
  intro p ps s ms vs n R hc ⟨σ, hp⟩ hf ho
  have hsafe : Safe num s (.loop c invs m b k) := fun tr hr => (good_all hd _ hc ⟨σ, hp⟩ hr).1
  rw [Body.check] at hc
  obtain ⟨q, h1, hc⟩ := bind_ok hc
  obtain ⟨r, h2, hc⟩ := bind_ok hc
  obtain ⟨ws, h3, hc⟩ := bind_ok hc
  obtain ⟨ws', h4, hc⟩ := bind_ok hc
  obtain ⟨_, h5, hc⟩ := bind_ok hc
  obtain ⟨f, h6, hc⟩ := bind_ok hc
  obtain ⟨hcty, hity, hmty, hk, hs, hq⟩ := head_sound hp h1
  have h5 := forM_ok h5
  obtain ⟨hi, v, hv, _⟩ := safe_loop hsafe
  have start : ∀ {t}, Again num b.assigned p invs s t → (∃ σ, q.At d.memory num t ms σ) ∧
      (c.run t = some true → ∃ x y : Nat, m.sides t = some (x, y) ∧ (m.measure.2 = none → y = 0) ∧
        r.Of d.memory num t (x :: y :: ms)) := by
    intro t ha
    obtain ⟨σ, hqt⟩ := hq t ha
    obtain ⟨_, hm⟩ := hmty
    exact ⟨⟨σ, hqt⟩, (body_sound hqt hcty (ty_named hqt.vars m hm) h2).2⟩
  have hng : n ≤ n + invs.length := Nat.le_add_right n _
  have hbl := low_le num b vs (n + invs.length + 1 + m.measureRegs)
  let g' := n + invs.length
  let sl := b.low num vs (g' + 1 + m.measureRegs)
  let tail := if b.ends then (KCode.done, sl.2) else
      (loopTail vs c invs m g' sl.2, sl.2 + invs.length + m.measureRegs)
  have hnt : n ≤ tail.2 := by
    show n ≤ (if b.ends then (KCode.done, sl.2) else
      (loopTail vs c invs m g' sl.2, sl.2 + invs.length + m.measureRegs)).2
    have : n + invs.length + 1 + m.measureRegs ≤ sl.2 := hbl
    split
    · dsimp only
      omega
    · dsimp only
      omega
  have hset : Setting num vs n g' sl.2 c invs m b k sl.1 (k.low num vs tail.2).1 tail.1 := by
    refine ⟨fun s R hf hs => keeps_body hn b _ _ _ _ hf hs, fun s R hf hs => ?_, hf.below, hng, hbl, ?_⟩
    · exact (keeps_body hn k _ _ _ _ (hf.past (Past.refl _ _) hnt) hs).mono fun s' S h =>
        h.weaken hnt fun _ _ _ => rfl
    · show (if b.ends then (KCode.done, sl.2) else
        (loopTail vs c invs m g' sl.2, sl.2 + invs.length + m.measureRegs)).1 = _
      split <;> rfl
  show Fine _ _ R (assertAll vs n invs (c.test vs g' (.loop g' (measureStart vs m (g' + 1) (sl.1.app tail.1))
    (k.low num vs tail.2).1)))
  rw [assertAll_app]
  refine fine_soft (assertAll_soft invs (Nat.le_refl n)) fun S hS => ?_
  have hf1 := hf.past hS (Nat.le_refl n)
  refine fine_test hf1.hold hf1.words (hf1.below.mono hng) hv ?_
  have p1 := hS.trans (past_set S (bit v) hng)
  refine fine_loop (I := fun T => ∃ t v, Round num p b k vs n g' c invs m s R t T v) ?_ ?_ ?_
  · exact ⟨s, v, ⟨hf.past p1 (Nat.le_refl n), hi, hv, set_val _ (bit_lt v)⟩, ho.same p1.arr, hs, fun hr => ⟨_, hr⟩,
      fun r hr _ => p1.num r hr⟩
  · rintro T ⟨t, v, hr⟩ h0
    have hv : v = true := by
      cases v with
      | true => rfl
      | false => exact absurd hr.head.test h0
    subst hv
    obtain ⟨⟨_, hqt⟩, h7⟩ := start hr.again
    obtain ⟨x, y, hu, hz, h8⟩ := h7 hr.head.cond
    rw [hqt.vars.length] at h4
    refine owned_pass hd hset ihb rfl hsafe hr h3 h4 hu h8 fun {tr s'} hrun => ?_
    obtain ⟨w, hw, h9⟩ := good_leave (good_all hd b) h3 h8 h4 hrun
    obtain ⟨h10, h11, h12⟩ := way_sound h9 hity hmty hz (h5 w hw)
    obtain ⟨υ, h9⟩ := h9
    exact ⟨hr.again.stays.trans (run_stays hrun s' rfl) (List.Subset.refl _) (List.Subset.refl _), h11, _, _, _,
      h9.vars, h10.trans hk⟩
  · rintro T ⟨t, v, hr⟩ h0
    have hv : v = false := by
      cases v with
      | false => rfl
      | true => exact absurd (hr.head.test.symm.trans h0) Nat.one_ne_zero
    subst hv
    obtain ⟨⟨σ', hqt⟩, _⟩ := start hr.again
    obtain ⟨τ, h7⟩ := unless_sound hqt.sat hqt.base hqt.vars (cond_named hqt.vars hcty) hr.head.cond h6
    refine (ih hc ⟨τ, hqt.grows h7⟩ (hr.head.fit.past (.refl _ _) hnt) hr.own).mono fun U h => ?_
    exact h.weaken (fun _ _ hr' => hr.runs (.loopEnd hr.head.holds hr.head.cond hr')) hnt hr.keep

/-- The arrays in the lines of every block that is accepted have their owners. -/
theorem owned_all (hd : d.Fits num) (hn : num.Small) (hs : num.At me) (b : Body) : Owned d num me b := by
  induction b with
  | done => exact owned_done
  | ret => exact owned_ret hn hs
  | letNum x mu t e k ih => exact owned_letNum ih
  | setNum x e k ih => exact owned_setNum ih
  | letLoad x mu a e k ih => exact owned_letLoad ih
  | setLoad x a e k ih => exact owned_setLoad ih
  | store a e v k ih => exact owned_store ih
  | alloc a mu e b k ihb ih => exact owned_alloc hd ihb ih
  | free a k ih => exact owned_free ih
  | send c e k ih => exact owned_send hn.word ih
  | ask q c e k ih => exact owned_ask hn.word ih
  | poll x mu a i b k ihb ih => exact owned_poll hd ihb ih
  | ite c t k iht ih => exact owned_ite hd iht ih
  | alt c t e k iht ihe ih => exact owned_alt hd iht ihe ih
  | loop c invs m b k ihb ih => exact owned_loop hd hn hs ihb ih
  | more f on xs es b e k ihb ihe ih => exact owned_more hd hn hs ihb ihe ih
  | assert c k ih => exact owned_assert ih

end Gabbro.Core.Lang.M0a
