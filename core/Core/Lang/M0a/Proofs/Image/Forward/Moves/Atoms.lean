module

public import Core.Lang.M0a.Proofs.Image.Forward.Moves.Forms

/-
  The instructions of the lines that load, store, copy an answer and check a clause, as steps of the lines.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Forward

open Gabbro.Core Gabbro.Core.Ref

variable {I : Img} {P : Plan I} {M l n : Nat} {T : Mid → Due → Pt → Prop} {u v : Mid} {d : Due} {p q : Pt} {R V : Regs}
  {B B' : Nat → Nat} {L L' : List (Nat × Nat)} {k m x : KCode} {K : List KCode} {o o' : Owed} {e : Option Deed}
  {a : Atom} {t : Nat}

/-- `rax` into a number register, as the last instruction of a line. -/
theorem put_close {l n x v : Nat} {m : KCode} {e : Option Deed} {o' : Owed} (hf : FineOn (Sound M) K R m)
    (hs : (⟨R, B, L, m, K, false⟩ : Mid).Step e ⟨R.set x v, B, L, k, K, false⟩) (hq : Quiet e) (ho : o' = .no)
    {g : S.GReg} (hg : p.reg g = v) (hv : v < 2 ^ 64) (hx : P.Is x .num) (hH : Holds P R B L p)
    (hc : I.code p.rip = some (putI x g, none)) (hr : p.rip = l + n)
    (hF : ∀ q : Pt, q.rip = l + n + 1 → Follow P K o' k q.rip) :
    Stride P M ⟨R, B, L, m, K, false⟩ .no p := by
  subst ho
  refine put_leads hH.fixed hx.placed hc ?_
  rw [hg]
  have hrip : (p.put x v).next.rip = l + n + 1 := by
    show (p.put x v).rip + 1 = _
    rw [put_rip, hr]
  exact close hs hq hf (hF _ hrip) trivial ((hH.setNum hx hv).frame frame_next)

/-- *load x a i*. -/
theorem load_form {x c i : Nat} (h : Rel P M ⟨R, B, L, .atom (.load x c i) k, K, false⟩ d p) :
    Stride P M ⟨R, B, L, .atom (.load x c i) k, K, false⟩ d p := by
  obtain ⟨rfl, o, o', h⟩ := h.starts nofun
  obtain ⟨_, ho', hx, hi⟩ := h.fit
  obtain ⟨ws, hc, hl⟩ := inside_cell h.sound.1
  obtain ⟨h1, h2⟩ := stand_plain.mp h.stand
  have hw := List.getElem?_eq_getElem hl
  have hv : ws[R.num i] < 2 ^ 64 := h.holds.words.arr c ws hc _ (List.getElem_mem hl)
  refine word_leads h.holds hc hi hl h1 fun q k1 r1 e1 => ?_
  have hH := h.holds.frame k1
  obtain ⟨h3, h4⟩ := word_reaches (K := K) (m := .atom (.load x c i) k) hH hc hl e1
  refine .take (.go (i := .load .rax ⟨.rax, 0⟩) (by rw [r1]; exact h2.1) rfl h4 fun _ => ?_)
  show Leads I _ _ .no (q.set .rax (S.read64 q.view (q.addr ⟨.rax, 0⟩))).next
  rw [h3]
  have he : S.read64 q.view (8 * (B c + R.num i)) = ws[R.num i] := (hH.cell c ws hc).words _ _ hw
  rw [he]
  refine put_close (n := 6) h.fine (.load hc hw) trivial ho' (g := .rax) (word_small hv) hv hx
    (hH.frame ((frame_set rfl _).trans frame_next)) ?_ ?_ h.next
  · show I.code (q.rip + 1) = _
    rw [r1]; exact h2.2.1
  · show q.rip + 1 = _
    rw [r1]

/-- *msgPayload x m*. -/
theorem payload_form {x m : Nat} (h : Rel P M ⟨R, B, L, .atom (.payload x m) k, K, false⟩ d p) :
    Stride P M ⟨R, B, L, .atom (.payload x m) k, K, false⟩ d p := by
  obtain ⟨rfl, o, o', h⟩ := h.starts nofun
  obtain ⟨_, ho', hx, hm⟩ := h.fit
  have hv : (R.msg m).getD 0 < 2 ^ 64 := by
    cases hw : R.msg m with
    | none => exact Nat.two_pow_pos 64
    | some w => exact h.holds.words.msg m w hw
  refine fetch_leads (t := P.tmp) h.holds.fixed hm.placed rfl (h.holds.msg m hm) hv h.stand.1 fun q k1 r1 e1 _ => ?_
  exact put_close (n := 1) h.fine .payload trivial ho' e1 hv hx (h.holds.frame k1)
    (by rw [r1]; exact h.stand.2.1) r1 h.next

/-- *msgPresent h m*, the line after the look. -/
theorem present_form {x m : Nat} (h : Rel P M ⟨R, B, L, .atom (.present x m) k, K, false⟩ d p) :
    Stride P M ⟨R, B, L, .atom (.present x m) k, K, false⟩ d p := by
  obtain ⟨rfl, o, o', h⟩ := h.starts nofun
  obtain ⟨ho, ho', hx⟩ := h.fit
  have hO := h.owes
  rw [ho] at hO
  exact put_close (n := 0) h.fine .present trivial ho' hO (by split <;> exact Nat.le_of_ble_eq_true rfl) hx h.holds
    h.stand.1 rfl h.next

/-- *store a i v*. -/
theorem store_form {c i v : Nat} (h : Rel P M ⟨R, B, L, .atom (.store c i v) k, K, false⟩ d p) :
    Stride P M ⟨R, B, L, .atom (.store c i v) k, K, false⟩ d p := by
  obtain ⟨rfl, o, o', h⟩ := h.starts nofun
  obtain ⟨_, ho', hi, hv⟩ := h.fit
  subst ho'
  obtain ⟨ws, hc, hl⟩ := inside_cell h.sound.1
  obtain ⟨h1, h2⟩ := stand_plain.mp h.stand
  have hb := h.holds.words.num v
  refine word_leads h.holds hc hi hl h1 fun q k1 r1 e1 => ?_
  have hH := h.holds.frame k1
  refine fetch_leads (t := P.tmp) hH.fixed hv.placed rfl (hH.num v hv) hb (by rw [r1]; exact h2.1)
    fun q2 k2 r2 e2 f2 => ?_
  have hH2 := hH.frame k2
  obtain ⟨h3, h4⟩ := word_reaches (K := K) (m := .atom (.store c i v) k) hH2 hc hl ((f2 .rax nofun).trans e1)
  refine .take (.go (i := .store ⟨.rax, 0⟩ .rcx) (by rw [r2, r1]; exact h2.2.1) rfl h4 fun _ => ?_)
  show Leads I _ _ .no { q2.next with view := S.Pending.apply ⟨q2.addr ⟨.rax, 0⟩, S.bytesOf (q2.reg .rcx)⟩ q2.view }
  rw [h3, e2]
  have hr : q2.next.rip = p.rip + 7 := by show q2.rip + 1 = _; rw [r2, r1]
  exact close (.store hc hl) trivial h.fine (h.next _ hr) trivial
    ((hH2.write hc hl hb).frame (.of (fun _ _ => rfl) rfl rfl))

/-- *assert r*. -/
theorem assert_form {r : Nat} (h : Rel P M ⟨R, B, L, .atom (.assert r) k, K, false⟩ d p) :
    Stride P M ⟨R, B, L, .atom (.assert r) k, K, false⟩ d p := by
  obtain ⟨rfl, o, o', h⟩ := h.starts nofun
  obtain ⟨_, ho', hr⟩ := h.fit
  subst ho'
  refine fetch_leads (t := P.tmp) h.holds.fixed hr.placed rfl (h.holds.num r hr) (h.holds.words.num r) h.stand.1
    fun q k1 r1 e1 _ => ?_
  have hs : (⟨R, B, L, .atom (.assert r) k, K, false⟩ : Mid).Step (some .held) ⟨R, B, L, k, K, false⟩ := .held h.sound.1
  have hrip : (q.set .rax 0).next.rip = p.rip + 2 := congrArg (· + 1) r1
  refine .here (.inr (.held (r := .rax) (by rw [r1]; exact h.stand.2.1) (by rw [e1]; exact h.sound.1) hs ?_))
  refine ⟨⟨_, hs⟩, ?_⟩
  exact close' hs h.fine (h.next _ hrip) trivial
    (h.holds.frame (k1.trans ((frame_set rfl _).trans frame_next)))

end Gabbro.Core.Lang.M0a.OnS.Forward
