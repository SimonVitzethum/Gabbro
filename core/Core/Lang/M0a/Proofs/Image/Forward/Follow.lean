module

public import Core.Lang.M0a.Proofs.Image.Forward.Moves.Act
public import Core.Lang.M0a.Proofs.Image.Sim.Start

/-
  Machine S from line to line: it starts at the first line (`starts`), does the step of the lines that was chosen
  (`Stood.goes`), ends with the program (`Stood.ends`), and begins again after a crash (`crashes`). Which place a room
  gets is a premise only: one the contract maps, apart from every mapped range.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Forward

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

/-- A start leads to the first line, by instructions only. -/
theorem start_arrives {k : KCode} {M : Nat} {ro : Nat → Role} (hs : k.slots ≤ 2 ^ 28) (ht : By ro .no k)
    (hf : Fine (Sound none M) (fun _ => True) Regs.zero k) (hc : Closes k) (hl : Slack k ro) {p : Pt}
    (hp : Fresh k.slots p) :
    Arrives (treePlan k ro hl) M (Mid.first k) (.first k.slots) p := by
  obtain ⟨hr, hv, ho⟩ := hp
  have hall : Stand (treeImg k) 0 k.fullImage := AllAt.of_get fun i x hx => by rw [Nat.zero_add]; exact hx
  rw [KCode.fullImage] at hall
  obtain ⟨h1, h2⟩ := stand_app.mp hall
  rw [prologue, prologueAt] at h1
  obtain ⟨h1, h3⟩ := stand_app.mp h1
  obtain ⟨h1, h4⟩ := stand_plain (is := (firsts (S.word (8 * k.slots))).map fun x => .movRI x.1 x.2) 
    (js := [.cmp .rax .rax]).mp h1
  generalize hx : S.word (8 * k.slots) = x at h1 h4
  refine moves_leads (firsts x) (by rw [hr]; exact h1) fun q hq1 hq2 hq3 hq4 => ?_
  have hq : q.rip = 16 := by rw [hq1, hr]; rfl
  refine go_leads (i := .cmp .rax .rax) (by rw [hq]; exact h4.1) rfl trivial fun fr => ?_
  have e1 : (q.after fr (.cmp .rax .rax)).rip = 17 := congrArg (· + 1) hq
  have e2 : (q.after fr (.cmp .rax .rax)).view = q.view := rfl
  have e3 : (q.after fr (.cmp .rax .rax)).mapped = q.mapped := rfl
  have e4 : (q.after fr (.cmp .rax .rax)).reg = q.reg := rfl
  generalize q.after fr (.cmp .rax .rax) = q' at e1 e2 e3 e4 ⊢
  -- the last step of a start, with or without private memory
  have last : ∀ s : Pt, s.rip = (prologue k.slots).length → s.view = q.view → s.mapped = q.mapped →
      (∀ g, g ≠ .rax → s.reg g = q.reg g) → s.reg .rax = 0 →
      Rel (treePlan k ro hl) M (Mid.first k) .no s := fun s hs1 hs2 hs3 hs4 hs5 => by
    refine ⟨rfl, rfl, hf, ⟨.no, ⟨⟨?_, plan_typed ht hl⟩, hc⟩, trivial⟩, first_holds _ (tree_small hs) ?_ ?_ ?_ ?_⟩
    · show Stand _ s.rip _
      rw [hs1]
      rw [Nat.zero_add] at h2
      exact h2
    · intro l _ hl; rw [hs2, hq2]; exact hv l hl
    · intro h
      obtain ⟨n, h1, h2⟩ := ho (Nat.pos_iff_ne_zero.mp (Nat.lt_add_right_iff_pos.mp h))
      exact ⟨n, by rw [show (treeImg k).top = ownWord + k.slots from rfl, Nat.mul_add]; exact Nat.add_le_add_left h1 _,
        by rw [hs3, hq3]; exact h2⟩
    · rw [hs4 .rbp nofun, hq4]; exact firsts_rbp _ _
    · intro g h5 h6
      by_cases hg : g = .rax
      · rw [hg]; exact hs5
      · rw [hs4 g hg, hq4]; exact firsts_zero _ _ g h5 h6
  have hlen := length_prologue_eq k.slots
  by_cases h0 : k.slots = 0
  · rw [if_pos h0] at hlen
    rw [Due.first, if_pos h0]
    refine .here (last _ (e1.trans hlen.symm) e2 e3 (fun g _ => congrFun e4 g) ?_)
    rw [e4, hq4]
    exact firsts_zero _ _ .rax nofun nofun
  · rw [if_neg h0] at h3 hlen
    rw [Due.first, if_neg h0]
    refine .take (.enter (r := .rbp) (l := .rcx) (g := .rax) (n := 0) (by rw [e1]; exact h3.1) ?_ ?_ h0
      (.here (last _ ((congrArg (· + 1) e1).trans hlen.symm) e2 e3 (fun g hg => (if_neg hg).trans (congrFun e4 g)) ?_)))
    · rw [e4, hq4]; exact firsts_rbp _ _
    · rw [e4, hq4, firsts_rcx, ← hx, word_word]
      exact word_small (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 hs) (Nat.le_of_ble_eq_true rfl))
    · show (if S.GReg.rax = S.GReg.rax then S.word 0 else q'.reg .rax) = 0
      rw [if_pos rfl]
      rfl

variable {I : Img} {P : Plan I} {M : Nat} {img : S.SImage} {os : S.Os} {hw : S.SHw} {u v : Mid} {d : Due}
  {t : S.Thread} {s : S.SState} {e : Option Deed}

theorem At.same (A : At os u d t s) (h : v.rooms = u.rooms) : At os v d t s := by
  refine ⟨A.only, A.entry, A.awake, A.still, A.small, A.live, A.buf, ?_⟩
  have hm := A.maps
  cases d with
  | gone => exact let ⟨l, h1, h2, h3⟩ := hm; ⟨l, h1, h.trans h2, h3⟩
  | _ => show _ = _; rw [h]; exact hm

/-- The one thread has ended. -/
def Gone (s : S.SState) : Prop :=
  ∃ t, s.threads = (fun j => if j = 0 then some t else none) ∧ t.entry = 0 ∧ t.done = true ∧ s.stopping = []

/-- Instructions lead to the line. -/
theorem arrives (H : Host I img os hw) (W : Willing I os) (A : At os v d t s) (h : Arrives P M v d (ptOf t s)) :
    ∃ tr s', Went img os hw s tr s' [] (owe d) ∧ Stood P M os v s' := by
  obtain ⟨tr, t', s', d', N, h1, h2, h3, h4, _⟩ := drive H W h rfl rfl (A.same rfl)
  have hd : d' = .no := h4.due
  subst hd
  exact ⟨tr, s', h1.cast rfl (by rw [h2]; exact (List.append_nil N).symm), t', h3.same rfl, h4⟩

/-- **The machine does the step of the lines that was chosen**, with its exchanges and marks and no others. -/
theorem Stood.goes (H : Host I img os hw) (W : Willing I os) (h : Stood P M os u s) (hs : u.Step e v)
    (hv : v.over = false) (hcan : Can s.mapped e) :
    ∃ tr s', Went img os hw s tr s' (seen e) (marked e) ∧ Stood P M os v s' := by
  obtain ⟨t, A, hr⟩ := h
  obtain ⟨tr₁, t₁, s₁, d₁, N₁, h1, h2, h3, h4, hg⟩ := drive H W (strides H.alone.yard hr) rfl rfl (A.same rfl)
  obtain ⟨rfl, h5⟩ := List.append_eq_nil_iff.mp h2.symm
  have hm : Can s₁.mapped e := by
    cases e with
    | none => trivial
    | some f =>
      cases f with
      | room b n =>
        refine ⟨hcan.1, fun q hq => hcan.2 q ?_⟩
        have h6 := A.maps
        have h7 := h3.maps
        have h8 : s₁.mapped = bytes u.rooms ++ os.loaded := by
          cases d₁ with
          | gone b n => exact absurd rfl (hg nofun b n)
          | _ => exact h7
        rw [show s.mapped = _ from h6, ← h8]
        exact hq
      | _ => trivial
  obtain ⟨tr₂, t₂, s₂, d₂, N₂, g1, g2, g3, g4⟩ := act H W hs.source hv (h3.same rfl) h5 h4 hs hm
  obtain ⟨tr₃, s₃, f1, f2⟩ := arrives H W g3 g4
  exact ⟨_, s₃, ((h1.trans g1).trans f1).cast (List.append_nil _) g2.symm, f2⟩

/-- The end of the program is that of the thread. -/
theorem Stood.ends (H : Host I img os hw) (W : Willing I os) (h : Stood P M os u s) (hs : u.Step none v)
    (hv : v.over = true) : ∃ tr s', Went img os hw s tr s' [] [] ∧ Gone s' := by
  obtain ⟨t, A, hr⟩ := h
  obtain ⟨tr₁, t₁, s₁, d₁, N₁, h1, h2, h3, h4, _⟩ := drive H W (strides H.alone.yard hr) rfl rfl (A.same rfl)
  obtain ⟨rfl, _⟩ := List.append_eq_nil_iff.mp h2.symm
  have only : ∀ {e' w}, u.Step e' w → e' = none ∧ w = v := fun h => by
    rcases step_det hs h with h | ⟨n, h | ⟨_, h⟩, _⟩ | ⟨_, _, _, h, _⟩
    · exact ⟨h.1.symm, h.2.symm⟩
    · cases h
    · cases h
    · cases h
  have stay : ∀ {q d₁}, Comes P M u u d₁ q → False := fun h => step_moves h.1.choose_spec rfl
  rcases h4 with ⟨e', w, h5, _, h6⟩ | h4
  · obtain ⟨_, rfl⟩ := only h5
    rw [h6.over] at hv
    cases hv
  cases h4 with
  | lent hy | noted hy | asked hy => exact absurd H.alone.yard hy
  | go _ _ _ h => exact (stay (h ⟨false, false, false, false, false, false⟩)).elim
  | given _ _ _ h | enter _ _ _ _ h | leave _ _ _ h => exact (stay h).elim
  | unmap _ _ _ _ _ h => exact (stay (h 0 0)).elim
  | held _ _ h | drop _ _ h | send _ _ _ _ _ _ _ h => cases (only h).1
  | map _ _ _ _ _ _ h | look _ _ _ _ _ h | wait _ _ _ _ _ h => cases (only h.choose_spec.1).1
  | exit hc hx _ _ h _ =>
    have hx : t₁.reg .rax = 4 := hx
    obtain ⟨r, hr, ha⟩ := W.ends s₁.hist t₁.args (t₁.view s₁.mem) s₁.mapped
    have g1 := h3.call H hc (by rw [hx]; exact ⟨nofun, nofun, nofun, nofun⟩) hr (by rw [hx]; exact ha)
    obtain ⟨e1, e2, _⟩ := call_state H.toHosted (s := s₁) (k := 0) (r := r) (t := t₁) (by rw [hx]; exact nofun)
      (by rw [hx]; exact nofun)
    refine ⟨_, _, h1.trans (g1.cast ?_ rfl), OnS.answered os hw t₁ r, e1.trans (funext fun j => ?_), h3.entry,
      (H.exits _).mpr hx, e2.trans h3.still⟩
    · rw [shown_call H (h3.alive H) (by rw [hx]; exact nofun), hx]
      rfl
    · rw [h3.only]
      show (if j = 0 then some (OnS.answered os hw t₁ r) else if j = 0 then some t₁ else none) = _
      by_cases h0 : j = 0
      · rw [if_pos h0, if_pos h0]
      · rw [if_neg h0, if_neg h0, if_neg h0]

/-- A machine that was just started comes to the first line. -/
theorem starts {k : KCode} {ro : Nat → Role} {img : S.SImage} (H : Host (treeImg k) img os hw)
    (W : Willing (treeImg k) os) (hs : k.slots ≤ 2 ^ 28) (ht : By ro .no k)
    (hf : Fine (Sound none M) (fun _ => True) Regs.zero k) (hc : Closes k) (hl : Slack k ro) {r : S.GReg → Nat}
        {f : S.Flags}
    (h1 : s.threads = fun j => if j = 0 then some (S.Thread.start r f) else none)
    (hm : ∀ x, s.mem x = 0) (h2 : s.mapped = os.loaded) (h3 : s.stopping = []) :
    ∃ tr s', Went img os hw s tr s' [] [] ∧ Stood (treePlan k ro hl) M os (Mid.first k) s' := by
  have hd : owe (.first k.slots) = [] := by rw [Due.first]; split <;> rfl
  rw [← hd]
  refine arrives H W (t := S.Thread.start r f) ⟨h1, rfl, rfl, h3, fun g => word_lt _, rfl, rfl, ?_⟩
    (start_arrives hs ht hf hc hl (fresh_start hm (by rw [h2]; exact H.own)))
  rw [Due.first]
  split <;> exact h2

/-- A crash, and the way to the first line again. -/
theorem crashes {k : KCode} {ro : Nat → Role} {img : S.SImage} (H : Host (treeImg k) img os hw)
    (W : Willing (treeImg k) os) (hs : k.slots ≤ 2 ^ 28) (ht : By ro .no k)
    (hf : Fine (Sound none M) (fun _ => True) Regs.zero k) (hc : Closes k) (hl : Slack k ro) (hh : hw.crashes = true)
    (h0 : ∃ t, s.threads = (fun j => if j = 0 then some t else none) ∧ t.entry = 0) :
    ∃ tr s', Went img os hw s tr s' [crashExchange] [] ∧ Stood (treePlan k ro hl) M os (Mid.first k) s' := by
  obtain ⟨s₁, h1⟩ : ∃ s₁, S.SStep img.code os hw s .crash s₁ := ⟨_, .crash hh⟩
  have h4 : ∃ r f, s₁.threads = (fun j => if j = 0 then some (S.Thread.start r f) else none) ∧ (∀ x, s₁.mem x = 0) ∧
      s₁.mapped = os.loaded ∧ s₁.stopping = [] := by
    cases h1
    exact ⟨_, _, rfl, fun x => if_neg (by rw [H.persistent]; exact nofun), rfl, rfl⟩
  obtain ⟨r, f, h5, h6, h7, h8⟩ := h4
  obtain ⟨tr, s', h2, h3⟩ := starts (M := M) H W hs ht hf hc hl h5 h6 h7 h8
  exact ⟨_, s', (Went.one (img := img) h1 ⟨h0, trivial⟩).trans h2, h3⟩

end Gabbro.Core.Lang.M0a.OnS.Forward
