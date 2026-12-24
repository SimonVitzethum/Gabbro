module

public import Core.Lang.M0a.Proofs.Image.Sim.Alloc
public import Core.Lang.M0a.Proofs.Crew.Team

/-
  Lines no instruction shows. A line for the order of starts, one that hands the place of a lock on, and a `free` of
  such a place have no instruction; the line that makes a place has instructions that touch memory of the context alone,
  and is done with the last of them.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref

variable {I : Img} {P : Plan I} {M : Nat} {T : Mid → Due → Pt → Prop} {u v : Mid} {d : Due} {p : Pt} {R V : Regs}
  {B : Nat → Nat} {L : List (Nat × Nat)} {k : KCode} {K : List KCode} {x : Extra}

/-- A line for the order of starts or for the handles of places: it has no instruction. -/
def _root_.Gabbro.Core.Lang.M0a.Extra.still : Extra → Bool
  | .mark _ | .require _ | .share _ _ | .pick _ _ | .grant _ _ => true
  | _ => false

/-- The line makes the place of a lock: its instructions touch memory of the context alone. -/
def _root_.Gabbro.Core.Lang.M0a.Extra.makes : Extra → Bool
  | .allocL .. => true
  | _ => false

/-- A step of the lines no instruction shows, or a line that has none, or the end of one whose instructions ran. -/
inductive Hush (I : Img) : Mid → Mid → Prop where
  | quiet {u v : Mid} {e : Option Deed} : u.Step e v → Quiet e → Hush I u v
  | order {R V : Regs} {B : Nat → Nat} {L : List (Nat × Nat)} {x : Extra} {on : x.on = true} {k : KCode}
      {K : List KCode} {ev : List Exchange} : x.still = true ∨ x.makes = true → x.Does R ev V →
      Hush I ⟨R, B, L, .atom (.more x on) k, K, false⟩ ⟨V, B, L, k, K, false⟩
  | left {R : Regs} {B : Nat → Nat} {L : List (Nat × Nat)} {a c : Nat} {ws : List Nat} {k : KCode} {K : List KCode} :
      I.cell a = some c → R.arr a = some ws →
      Hush I ⟨R, B, L, .atom (.free a) k, K, false⟩ ⟨R.setArr a none, B, L, k, K, false⟩

/-- `T` holds, or it will after lines no instruction shows. -/
def Late (I : Img) (T : Mid → Due → Pt → Prop) (u : Mid) (d : Due) (p : Pt) : Prop :=
  T u d p ∨ I.yard ≠ none ∧ ∃ v, Relation.ReflTransGen (Hush I) u v ∧ T v d p

theorem Leads.late (h : Leads I T u d p) : Leads I (Late I T) u d p := h.trans fun _ _ _ h => .here (.inl h)

/-- A line without an instruction goes on where it does not break, and the registers the thread holds stay. -/
theorem still_does (hx : x.still = true) (hb : ¬ x.Breaks R) :
    ∃ ev V, x.Does R ev V ∧ startsOf ev = [] ∧ V.num = R.num ∧ V.msg = R.msg ∧ V.arr = R.arr ∧ V.mine = R.mine ∧
      ∀ a, V.arr a ≠ none → R.key a = true → V.key a = true := by
  cases x with
  | mark => exact ⟨_, _, .mark, rfl, rfl, rfl, rfl, rfl, fun _ _ => id⟩
  | require => exact ⟨_, _, .require, rfl, rfl, rfl, rfl, rfl, fun _ _ => id⟩
  | share a c => exact ⟨_, _, .share (Bool.not_eq_false _ ▸ hb), rfl, rfl, rfl, rfl, rfl, fun _ _ => id⟩
  | pick a i =>
    obtain ⟨h1, h2⟩ := not_or.mp hb
    obtain ⟨h2, h3⟩ := not_or.mp h2
    exact ⟨_, _, .pick (not_ne_iff.mp h1) (Bool.not_eq_true _ ▸ h2) (fun a => not_ne_iff.mp fun h => h3 ⟨a, h⟩), rfl,
        rfl,
      rfl, rfl, rfl, fun b _ h => (by
      by_cases he : b = a
      · exact if_pos he
      · exact (if_neg he).trans h)⟩
  | grant a c =>
    obtain ⟨h1, h2⟩ := not_or.mp hb
    obtain ⟨h2, h3⟩ := not_or.mp h2
    exact ⟨_, _, .give (Bool.not_eq_false _ ▸ h1) (not_ne_iff.mp h2) (not_ne_iff.mp h3), rfl, rfl, rfl, rfl, rfl,
      fun b h5 h6 => (if_neg fun he : b = a => h5 (by rw [he]; exact not_ne_iff.mp h3)).trans h6⟩
  | _ => cases hx

theorem still_starts {ev : List Exchange} (hx : x.still = true ∨ x.makes = true) (hd : x.Does R ev V) :
    startsOf ev = [] := by
  cases hd <;> first | rfl | exact absurd hx nofun

/-- The registers differ in what they know of locks alone. -/
theorem still_same {ev : List Exchange} (hx : x.still = true) (hd : x.Does R ev V) :
    V.num = R.num ∧ V.msg = R.msg ∧ V.arr = R.arr ∧ V.mine = R.mine := by
  cases hd <;> first | exact ⟨rfl, rfl, rfl, rfl⟩ | cases hx

/-- No such line takes a lock or gives one back. -/
theorem quiet_mine {ev : List Exchange} (hx : x.still = true ∨ x.makes = true) (hd : x.Does R ev V) :
    V.mine = R.mine := by
  cases hd <;> first | rfl | exact absurd hx nofun

/-- The thread at a line whose instructions are done, or that has none, is at the next one. -/
theorem past_rel {a : Atom} {ev : List Exchange} (hf : FineOn (Sound I.yard M) K R (.atom a k))
    (hd : a.Does R ev V) (hF : Follow P K .no k p.rip) (hH : Holds P V B L p) :
    Rel P M ⟨V, B, L, k, K, false⟩ .no p :=
  ⟨rfl, rfl, hf.past fun _ h => ⟨fun hl => h.at_ (.atom hd hl), fun hl => h.fin (.atom hd hl)⟩,
    ⟨.no, hF, trivial⟩, hH⟩

/-- A line without an instruction. -/
theorem order_rel {on : x.on = true} (hx : x.still = true) (h : Rel P M ⟨R, B, L, .atom (.more x on) k, K, false⟩ d p) :
    ∃ V, Hush I ⟨R, B, L, .atom (.more x on) k, K, false⟩ ⟨V, B, L, k, K, false⟩ ∧
      Rel P M ⟨V, B, L, k, K, false⟩ d p := by
  obtain ⟨rfl, o, o', h⟩ := h.starts nofun
  obtain rfl := h.fit.2.1
  obtain ⟨ev, V, h1, h2, h3, h4, h5, h6, h7⟩ := still_does hx h.sound.1
  have himg : (Atom.more x on).image I.size I.ends p.rip = [] := by
    show I.ends.more x p.rip = []
    rw [Around.more]
    cases x with
    | mark | require | share | pick | grant => cases I.ends.yard <;> rfl
    | _ => cases hx
  have hw := h.holds.words
  exact ⟨V, .order (.inl hx) h1, past_rel h.fine (.more h1) (h.next p (by rw [himg]; rfl))
    (h.holds.regs ⟨h3 ▸ hw.num, h5 ▸ hw.arr, h4 ▸ hw.msg⟩ h3 h4 h5 h6 h7)⟩

/-- *free a* of the place of a lock. -/
theorem left_rel {a c : Nat} (hc : I.cell a = some c) (h : Rel P M ⟨R, B, L, .atom (.free a) k, K, false⟩ d p) :
    Hush I ⟨R, B, L, .atom (.free a) k, K, false⟩ ⟨R.setArr a none, B, L, k, K, false⟩ ∧
      Rel P M ⟨R.setArr a none, B, L, k, K, false⟩ d p := by
  obtain ⟨rfl, o, o', h⟩ := h.starts nofun
  obtain rfl := h.fit.2
  obtain ⟨ws, ha⟩ := Option.ne_none_iff_exists'.mp h.sound.1
  have hF : ∀ q : Pt, q.rip = p.rip + (freeBy a (I.size a) (I.cell a)).length → Follow P K .no k q.rip := h.next
  rw [hc] at hF
  exact ⟨.left hc ha, past_rel h.fine (.free ha) (hF p rfl) (h.holds.leave hc)⟩

/-- *allocL a s*. -/
theorem place_form {a s w l m n : Nat} {on : (Extra.allocL a s w l m n).on = true}
    (h : Rel P M ⟨R, B, L, .atom (.more (.allocL a s w l m n) on) k, K, false⟩ d p) :
    Leads I (fun u d q => Late I (Rel P M) u d q ∧ p.rip < q.rip)
      ⟨R, B, L, .atom (.more (.allocL a s w l m n) on) k, K, false⟩ d p := by
  obtain ⟨rfl, o, o', h⟩ := h.starts nofun
  obtain ⟨-, rfl, hs⟩ := h.fit
  have hb : ¬ (l ≠ 0 ∨ m ≠ 0 ∨ n ≠ a ∨ a = 0 ∨ R.num w ≠ 1 ∨ R.mine a = none ∨ R.key a = true) := h.sound.1
  obtain ⟨h1, hb⟩ := not_or.mp hb
  obtain ⟨h2, hb⟩ := not_or.mp hb
  obtain ⟨h3, hb⟩ := not_or.mp hb
  obtain ⟨h4, hb⟩ := not_or.mp hb
  obtain ⟨h5, hb⟩ := not_or.mp hb
  obtain ⟨h6, h7⟩ := not_or.mp hb
  obtain rfl := not_ne_iff.mp h1
  obtain rfl := not_ne_iff.mp h2
  obtain rfl := not_ne_iff.mp h3
  obtain ⟨c, hc⟩ := h.holds.places.known n h6 h4
  have himg : (Atom.more (.allocL n s w 0 0 n) on).image I.size I.ends p.rip = placeI c s := by
    show I.ends.more (.allocL n s w 0 0 n) p.rip = _
    rw [Around.more]
    cases hy : I.yard with
    | none => rw [Img.cell_none hy] at hc; cases hc
    | some y =>
      rw [show I.ends.yard = some y from hy]
      rw [Img.cell, hy] at hc
      show ((y.cell n).map (placeI · s)).getD [] = _
      rw [show y.cell n = some c from hc]
      rfl
  have hy : I.yard ≠ none := fun hy => by rw [Img.cell_none hy] at hc; cases hc
  have hd := Extra.Does.placed (s := s) h4 (not_ne_iff.mp h5) h6 (Bool.not_eq_true _ ▸ h7)
  have hS := h.stand
  have hF := h.next
  rw [himg] at hS hF
  refine num_leads (t := P.tmp) rfl hS.1 fun q1 k1 r1 e1 _ => ?_
  refine num_leads (t := P.tmp) rfl (by rw [r1]; exact hS.2.1) fun q2 k2 r2 e2 f2 => ?_
  have H2 := (h.holds.frame k1).frame k2
  obtain ⟨h8, h9⟩ := place_reaches H2 hc ((f2 .rax nofun).trans e1)
  refine .take (.go (i := .store ⟨.rax, 0⟩ .rcx) (by rw [r2, r1]; exact hS.2.2.1) rfl (h9 h6) fun _ => ?_)
  show Leads I _ _ .no { q2.next with view := S.Pending.apply ⟨q2.addr ⟨.rax, 0⟩, S.bytesOf (q2.reg .rcx)⟩ q2.view }
  rw [h8, e2]
  have H3 : Holds P { R.setArr n (some [0]) with key := upd R.key n true } B L
      { q2.next with view := S.storeWord q2.view c (S.word 0) } := by
    have hw := h.holds.words
    exact H2.placed hc ⟨hw.num, (arr_words hw (a := n) fun l hl w hw => by
      cases hl; rw [List.mem_singleton.mp hw]; exact word_pos).arr, hw.msg⟩ rfl rfl rfl h6
          (fun _ h => ⟨rfl, if_neg h⟩) (if_pos rfl) rfl rfl
      (fun l hl => S.wordOf_other hl) (S.wordOf_store (Nat.two_pow_pos 64))
  have r3 : ({ q2.next with view := S.storeWord q2.view c (S.word 0) } : Pt).rip = p.rip + 3 := by
    show q2.rip + 1 = _
    rw [r2, r1]
  change Leads I _ _ .no { q2.next with view := S.storeWord q2.view c (S.word 0) }
  generalize ({ q2.next with view := S.storeWord q2.view c (S.word 0) } : Pt) = q3 at H3 r3 ⊢
  refine num_leads (t := P.tmp) rfl (by rw [r3]; exact hS.2.2.2.1) fun q4 k4 r4 e4 _ => ?_
  have H4 := H3.frame k4
  refine put_leads H4.fixed hs.placed (by rw [r4, r3]; exact hS.2.2.2.2.1) ?_
  rw [e4]
  have r5 : (q4.put s (S.word 1)).next.rip = p.rip + 5 := by
    show (q4.put s (S.word 1)).rip + 1 = _
    rw [put_rip, r4, r3]
  exact .here ⟨.inr ⟨hy, _, .single (.order (.inr rfl) hd),
    past_rel h.fine (.more hd) (hF _ r5) ((H4.setNum hs one_word).frame frame_next)⟩, by rw [r5]; omega⟩

end Gabbro.Core.Lang.M0a.OnS
