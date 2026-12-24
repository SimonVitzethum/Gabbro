module

public import Core.Lang.M0a.Proofs.Image.Sim.Start

/-
  A start at any address leads to the first line of its context (`begin_leads`), whether its first instructions name the
  private memory or find it on the stack pointer.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref

variable {I : Img} {T : Mid → Due → Pt → Prop} {u : Mid} {d : Due} {p : Pt} {k : KCode} {i : S.SInstr} {n v : Nat}

/-- The registers the first instructions set before they find private memory, and behind that. -/
def heads (x : Nat) : List (S.GReg × Nat) := [(.rax, 0), (.rcx, x), (.rdx, 0), (.rbx, 0)]
def tails : List (S.GReg × Nat) :=
  [(.rsp, 0), (.rsi, 0), (.rdi, 0), (.r8, 0), (.r9, 0), (.r10, 0), (.r11, 0), (.r12, 0), (.r13, 0), (.r14, 0),
      (.r15, 0)]

/-- Instruction `i` puts `v` into `rbp`, whatever the free registers hold. -/
structure Finds (p : Pt) (i : S.SInstr) (v : Nat) : Prop where
  simple : simple i = true
  allowed : ∀ (I : Img) u d q, Allowed I u d q i
  sets : ∀ q : Pt, q.reg .rsp = p.reg .rsp → ∀ fr, q.after fr i = (q.set .rbp v).next

theorem finds_fixed : Finds p (.movRI .rbp v) v := ⟨rfl, fun _ _ _ _ => trivial, fun _ _ _ => rfl⟩

theorem finds_stack (h : p.reg .rsp = v) : Finds p (.movRR .rbp .rsp) v :=
  ⟨rfl, fun _ _ _ _ => trivial, fun q hq fr => by
    show (q.set .rbp (q.reg .rsp)).next = _
    rw [hq, h]⟩

/-- The registers and flags after the first instructions. -/
theorem first_regs (hc : Stand I p.rip (prologueAt i n)) (hi : Finds p i v)
    (hl : ∀ q : Pt, q.rip = p.rip + 17 → q.view = p.view → q.mapped = p.mapped → q.reg .rbp = S.word v →
      q.reg .rcx = S.word (S.word (8 * n)) → (∀ g, g ≠ .rbp → g ≠ .rcx → q.reg g = 0) → Leads I T u d q) :
    Leads I T u d p := by
  rw [prologueAt] at hc
  have h1 := (stand_app.mp hc).1
  generalize S.word (8 * n) = x at h1 hl
  obtain ⟨h2, h3⟩ := (stand_plain (is := (heads x).map fun x => .movRI x.1 x.2)
    (js := i :: (tails.map fun x => .movRI x.1 x.2) ++ [.cmp .rax .rax])).mp h1
  obtain ⟨h4, h5⟩ := h3
  obtain ⟨h6, h7⟩ := (stand_plain (is := tails.map fun x => .movRI x.1 x.2) (js := [.cmp .rax .rax])).mp h5
  refine moves_leads (heads x) h2 fun q a1 a2 a3 a4 => ?_
  have hq : q.rip = p.rip + 4 := a1
  refine go_leads (i := i) (by rw [hq]; exact h4) hi.simple (hi.allowed _ _ _ _) fun fr => ?_
  rw [hi.sets q (a4 .rsp) fr]
  refine moves_leads tails (by
    show Stand I (q.rip + 1) _
    rw [hq]
    exact h6) fun s b1 b2 b3 b4 => ?_
  have hs : s.rip = p.rip + 16 := by
    rw [b1]
    show q.rip + 1 + 11 = _
    rw [hq]
  refine go_leads (i := .cmp .rax .rax) (by rw [hs]; exact h7.1) rfl trivial fun fr => ?_
  refine hl _ (congrArg (· + 1) hs) (b2.trans a2) (b3.trans a3) (b4 .rbp) ((b4 .rcx).trans (a4 .rcx)) fun g h8 h9 => ?_
  refine (b4 g).trans ?_
  have h10 : (q.set .rbp v).next.reg g = lastOf g (heads x) (p.reg g) := (if_neg h8).trans (a4 g)
  rw [h10]
  cases g with
  | rbp => exact absurd rfl h8
  | rcx => exact absurd rfl h9
  | _ => rfl

theorem length_prologueAt (i : S.SInstr) (n : Nat) : (prologueAt i n).length = if n = 0 then 17 else 18 := by
  rw [prologueAt, List.length_append]
  split <;> rfl

/-- **A start leads to the first line of its context.** -/
theorem begin_leads {P : Plan I} {M : Nat} (h1 : Stand I p.rip (prologueAt i n))
    (h2 : Stand I (p.rip + (prologueAt i n).length) (P.tree k (p.rip + (prologueAt i n).length)))
    (ht : Typed P.Is P.Reads .no k) {gs : List Nat} (hf : Fine (Sound I.yard M) (fun _ => True) (.begin gs) k)
        (hc : Closes k)
    (hs : I.base + I.own ≤ I.top ∧ I.top ≤ mapWords) (hm : I.marked = n) (hn : 8 * n < 2 ^ 64)
    (hb : 8 * I.base < 2 ^ 64) (hi : Finds p i (8 * I.base))
    (hv : ∀ b, 8 * I.base ≤ b → b < 8 * (I.base + I.own) → p.view b = 0)
    (ho : ∃ s, 8 * I.top ≤ 8 * ownWord + s ∧ (8 * ownWord, s) ∈ p.mapped) :
    Leads I (Rel P M) (Mid.first k (.begin gs)) (.first n) p := by
  refine first_regs h1 hi fun q a1 a2 a3 a4 a5 a6 => ?_
  have last : ∀ s : Pt, s.rip = p.rip + (prologueAt i n).length → s.view = q.view → s.mapped = q.mapped →
      (∀ g, g ≠ .rax → s.reg g = q.reg g) → s.reg .rax = 0 → Rel P M (Mid.first k (.begin gs)) .no s :=
      fun s b1 b2 b3 b4 b5 => by
    refine ⟨rfl, rfl, hf, ⟨.no, ⟨⟨?_, ht⟩, hc⟩, trivial⟩, first_holds P hs (fun l e1 e2 => ?_) (fun _ => ?_)
      ?_ (fun g h5 h6 => ?_) gs⟩
    · show Stand I s.rip (P.tree k s.rip)
      rw [b1]
      exact h2
    · rw [b2, a2]
      exact (S.read64_congr fun b e3 e4 => hv b (Nat.le_trans (Nat.mul_le_mul_left 8 e1) e3)
        (Nat.lt_of_lt_of_le e4 (Nat.mul_le_mul_left 8 e2 : 8 * (l + 1) ≤ _))).trans
        (S.wordOf_empty (m := fun _ => 0) fun _ => rfl)
    · rw [b3, a3]
      exact ho
    · exact (b4 .rbp nofun).trans (a4.trans (word_small hb))
    · by_cases h7 : g = .rax
      · rw [h7]
        exact b5
      · exact (b4 g h7).trans (a6 g h5 h6)
  have hlen := length_prologueAt i n
  by_cases h0 : n = 0
  · rw [if_pos h0] at hlen
    rw [Due.first, if_pos h0]
    exact .here (last q (by rw [hlen]; exact a1) rfl rfl (fun _ _ => rfl) (a6 .rax nofun nofun))
  · have h3 := (stand_app.mp h1).2
    rw [if_neg h0] at h3 hlen
    rw [Due.first, if_neg h0]
    refine .take (.enter (r := .rbp) (l := .rcx) (g := .rax) (n := 0) (by rw [a1]; exact h3.1)
      (a4.trans (word_small hb)) ?_ (by rw [hm]; exact h0) (.here (last _ ?_ rfl rfl (fun g hg => if_neg hg) ?_)))
    · rw [a5, word_word, hm]
      exact word_small hn
    · rw [hlen]
      exact congrArg (· + 1) a1
    · show (if S.GReg.rax = S.GReg.rax then S.word 0 else q.reg .rax) = 0
      rw [if_pos rfl]
      rfl

end Gabbro.Core.Lang.M0a.OnS
