module

public import Core.Lang.M0a.Proofs.Image.Cast.Ends
public import Core.Lang.M0a.Proofs.Image.Several.Text.Again

/-
  The runs of a program of several contexts from the start of the machine: at the first start and at each one after a
  crash the first thread is at the start of context 0, which opens the locks (`Cast.first`), and so no run has a race,
  no lock is held by two threads, and each is taken and left in its order (`Cast.legs`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref
open Gabbro.Core.S.Ledger (Sites Sight InWord)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {W : Sites} {tr : S.STrace} {s' : S.SState} {k : Nat}
    {r : S.GReg → Nat} {fl : S.Flags}

/-- The bytes the image was loaded with are those of the program. -/
theorem Cast.Ok.covered (O : Z.Ok img os hw W) {b : Nat} (h1 : 8 * ownWord ≤ b) (h2 : b < 8 * Z.top) :
    S.Ledger.Covered os.loaded b := by
  obtain ⟨n, h3, h4⟩ := O.loaded
  exact ⟨_, h4, h1, Nat.lt_of_lt_of_le h2 h3⟩

/-- The bytes that all contexts share once the locks are open. -/
def Cast.Shared (Z : Cast) (b : Nat) : Prop := ∃ x, Z.Has x ∧ x.whose = none ∧ InWord (Z.latch x) b

/-- What the only thread has while it opens the locks: all bytes of the program but those it shared, and those of the
    locks `ls` it has not opened yet. -/
structure Cast.Alone (Z : Cast) (ls : List Nat) (p : S.Ledger.Place) : Prop where
  words : ∀ g, p.reg g < 2 ^ 64
  own : ∀ b, 8 * ownWord ≤ b → b < 8 * Z.top → ¬ Z.Shared b → p.own b ∧ p.val b = 0
  locks : ∀ x, Z.Has x → x.whose = none → x.lock ∈ ls → ∀ b, InWord (Z.latch x) b → p.own b
  fresh : ∀ l ∈ ls, p.stand l = .fresh (Z.latch (.free l))
  stand : ∀ l, l ∉ ls → p.stand l = .out ∨ l ∉ Z.locks ∧ ∃ f, p.stand l = .fresh f
  alone : p.alone
  due : ∀ own val, p.deal.due own val

/-- **The first thread opens the locks** and begins. -/
theorem Cast.Ok.opening (O : Z.Ok img os hw W) : ∀ (ls : List Nat) (p : S.Ledger.Place), ls.Nodup →
    (∀ l ∈ ls, l ∈ Z.locks) → S.Ledger.Holds img p.at_ (opensI (Z.yard 0) (fun l => Z.latch (.free l)) ls) →
    Z.Alone ls p → p.at_ + (opensI (Z.yard 0) (fun l => Z.latch (.free l)) ls).length =
      Z.entry 0 + (Z.opens 0).length → S.Ledger.From img os hw W (Z.At W os) k p
  | [], p, _, _, _, h, h1 => by
    have A := O.latched
    have apart : ∀ x, Z.Has x → x.whose ≠ none → ∀ b, InWord (Z.latch x) b → ¬ Z.Shared b := fun x hx h2 b h3 h4 => by
      obtain ⟨y, hy, h5, h6⟩ := h4
      exact h2 (A.single x y hx hy (S.Ledger.word_same h3 h6) ▸ h5)
    have lands : ∀ c, Z.mem c → ∀ b, Z.Lands c b → p.own b ∧ p.val b = 0 := fun c hc b hb =>
      h.own b (Nat.le_trans (Nat.mul_le_mul_left 8 (O.under c hc).1) hb.1) (O.lands hc hb) fun ⟨x, hx, _, h2⟩ =>
        word_lands (A.lands x hx c hc) h2 hb
    refine O.enters O.main ⟨fun h0 => absurd rfl h0, h.words, fun b hb => ?_, fun b hb => (lands 0 O.main b hb).2,
      fun l => h.stand l List.not_mem_nil, h.due, fun _ d h2 h3 b hb => ?_⟩ h1
    · rcases hb with hb | ⟨x, h2, h3, h4⟩
      · exact (lands 0 O.main b hb).1
      · have h5 := A.still h3 O.main h4
        exact (h.own b h5.1 h5.2.1 (apart x h3 (by rw [h2]; exact nofun) b h4)).1
    · have h5 := O.sheds h2 h3 hb
      exact h.own b h5.1 h5.2.1 fun ⟨x, hx, h6, h7⟩ => O.sheds_latch hx (by rw [h6]; exact nofun) h2 h3 h7 hb
  | l :: ls, p, hn, hs, o, h, h1 => by
    have A := O.latched
    obtain ⟨n1, n2⟩ := List.nodup_cons.mp hn
    have hl := hs l List.mem_cons_self
    have ht := A.tail l hl
    have hx : Z.Has (.tail l) := hl
    have hy : Z.Has (.free l) := hl
    have sh : ∀ {b}, InWord (W.tail l) b ∨ InWord (Z.latch (.free l)) b → ∃ x, Z.Has x ∧ x.whose = none ∧ x.lock = l ∧
        InWord (Z.latch x) b := fun h2 => h2.elim (fun h3 => ⟨.tail l, hx, rfl, rfl, ht.1 ▸ h3⟩)
      fun h3 => ⟨.free l, hy, rfl, rfl, h3⟩
    have o' : S.Ledger.Holds img p.at_ (openI (Z.yard 0) l (Z.latch (.free l))) := fun i e he =>
      o i e (List.getElem?_append_left (List.getElem?_eq_some_iff.mp he).1 ▸ he)
    refine S.Ledger.From.open_ (f := Z.latch (.free l)) ht.2 (ht.1 ▸ (A.under _ hx).2.2) o' h.alone
      (h.fresh l List.mem_cons_self) ((A.nodes l hl _).mpr (.inl rfl)) (A.under _ hy).2.2 (fun b h2 => ?_)
      fun q q1 _ q3 q4 q5 q6 q7 q8 => O.opening ls q n2 (fun l h => hs l (List.mem_cons_of_mem _ h)) (fun i e he => ?_)
        ⟨q8 h.words, fun b h2 h3 h4 => ?_, fun x h2 h3 h4 b h5 => ?_, fun k hk => ?_, fun k hk => ?_, q6, q7 ▸ h.due⟩ ?_
    · rcases h2 with h2 | h2 | h2
      · exact h.locks (.tail l) hx rfl List.mem_cons_self b (ht.1 ▸ h2)
      · exact h.locks (.free l) hy rfl List.mem_cons_self b h2
      · exact absurd h2 (O.free l b)
    · rw [q1, Nat.add_assoc]
      exact o (7 + i) e ((List.getElem?_append_right (Nat.le_add_right 7 i)).trans
        ((congrArg _ (Nat.add_sub_cancel_left 7 i)).trans he))
    · obtain ⟨h5, h6⟩ := h.own b h2 h3 h4
      have h7 : ¬ (InWord (W.tail l) b ∨ InWord (Z.latch (.free l)) b) := fun h7 =>
        let ⟨x, g1, g2, _, g3⟩ := sh h7
        h4 ⟨x, g1, g2, g3⟩
      exact ⟨(q3 b).mpr ⟨fun h8 => h8.elim (h7 ∘ .inl) fun h8 => h8.elim (h7 ∘ .inr) (O.free l b), h5⟩,
        (q4 b (h7 ∘ .inl) (h7 ∘ .inr)).trans h6⟩
    · have h7 : ¬ (InWord (W.tail l) b ∨ InWord (Z.latch (.free l)) b) := fun h7 => by
        obtain ⟨y, g1, _, g2, g3⟩ := sh h7
        cases A.single x y h2 g1 (S.Ledger.word_same h5 g3)
        exact n1 (g2 ▸ h4)
      exact (q3 b).mpr ⟨fun h8 => h8.elim (h7 ∘ .inl) fun h8 => h8.elim (h7 ∘ .inr) (O.free l b),
        h.locks x h2 h3 (List.mem_cons_of_mem _ h4) b h5⟩
    · rw [q5]
      exact (Function.update_of_ne (fun h2 : k = l => n1 (h2 ▸ hk)) _ _).trans (h.fresh k (List.mem_cons_of_mem _ hk))
    · rw [q5]
      by_cases h2 : k = l
      · subst h2
        exact .inl (Function.update_self ..)
      · rw [Function.update_of_ne h2]
        exact h.stand k fun h3 => (List.mem_cons.mp h3).elim h2 hk
    · rw [q1, ← h1, Nat.add_assoc]
      refine congrArg (p.at_ + ·) (Eq.symm ?_)
      exact List.length_append (as := openI (Z.yard 0) l (Z.latch (.free l)))

/-- **The machine starts at the start of context 0**, whatever the registers hold then. -/
theorem Cast.first (O : Z.Ok img os hw W) (h0 : Z.entry 0 = 0) :
    S.Ledger.From img os hw W (Z.At W os) 0 (S.Ledger.Place.begin os (fun l => Z.latch (.free l)) r fl) := by
  have h1 : Z.opens 0 = opensI (Z.yard 0) (fun l => Z.latch (.free l)) Z.locks := if_pos rfl
  refine O.opening Z.locks _ O.latched.once (fun _ h => h) ?_ ⟨fun _ => S.Ledger.word_lt _, fun b h2 h3 _ =>
    ⟨O.covered h2 h3, rfl⟩, fun x hx _ _ b h2 => ?_, fun _ _ => rfl, fun l hl => .inr ⟨hl, _, rfl⟩, trivial,
    fun _ _ => trivial⟩ ?_
  · rw [← h1]
    have h2 := O.opens
    rw [h0] at h2
    exact h2
  · have h3 := O.latched.still hx O.main h2
    exact O.covered h3.1 h3.2.1
  · rw [h0, h1]
    rfl

/-- **No run of a program of several contexts has a race**, whatever its lines are, the host answers and the parties do,
    and however often the machine crashes. -/
theorem Cast.legs (O : Z.Ok img os hw W) (h0 : Z.entry 0 = 0) (hF : S.Ledger.Firm img os hw)
    (hr : S.SRun img os hw (S.SState.start os) tr s')
    (hout : S.OutsideKeeps tr img hw hw.confined)
    (hmap : ∀ n args r, os.maps n args r = img.io.maps n args r)
    (hun : ∀ n args, os.unmaps n args = img.io.unmaps n args) (hdis : S.Ledger.Apart os) :
    S.RaceFree tr img ∧ S.LockExclusive tr img ∧ S.LockDiscipline tr img := by
  have h1 : ∀ r fl, S.Ledger.From img os hw W S.Ledger.Never 0 
    (S.Ledger.Place.begin os (fun l => Z.latch (.free l)) r fl) := fun r fl σ hσ =>
    S.Ledger.Safe.closed (fun _ _ h _ => h.case O) (Cast.first O h0 σ hσ)
  obtain ⟨_, h2⟩ := S.Ledger.From.runs hF h1 hr hout hmap hun hdis
  exact ⟨h2.raceFree, h2.lockExclusive, h2.lockDiscipline⟩

end Gabbro.Core.Lang.M0a.OnS
