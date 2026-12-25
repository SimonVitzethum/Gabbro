module

public import Core.Lang.M0a.Proofs.Image.Compare.Scan
public import Core.Lang.M0a.Proofs.Image.Legs.Marks

/-
  What two runs of a thread are sure to have alike (`Know`): a thread that starts, no more than its stack pointer, for
  the host chooses every other register and the flags; after the first instructions every register; and after a call no
  longer what the processor leaves in `rcx` and `r11`. Straight through the code every register is read only where it is
  known (`check`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core

/-- The registers that are known, and whether the flags are. -/
structure Know where
  reg : S.GReg → Bool
  flags : Bool

/-- All but `r11`, and `rcx` where `b` tells so. -/
def Know.at (b : Bool) : Know := ⟨fun g => g != .r11 && (g != .rcx || b), true⟩

/-- What is known of a thread that starts. -/
def Know.start : Know := ⟨fun g => g == .rsp, false⟩

def Know.with (K : Know) (d : S.GReg) : Know := ⟨fun g => g == d || K.reg g, K.flags⟩

/-- What is known after a call. -/
def Know.called (K : Know) : Know := ⟨fun g => g != .r11 && g != .rcx && (g == .rax || K.reg g), K.flags⟩

/-- What is known after an instruction. -/
def Know.after (K : Know) : S.SInstr → Know
  | .syscall => K.called
  | .movRI d _ | .movRR d _ | .load d _ => K.with d
  | .alu .. | .div _ | .cmp .. => ⟨K.reg, true⟩
  | _ => K

/-- `L` knows what `K` knows. -/
def Know.Le (K L : Know) : Prop := (∀ g, K.reg g = true → L.reg g = true) ∧ (K.flags = true → L.flags = true)

/-- The instruction reads the flags. -/
def flagUse : S.SInstr → Bool
  | .jcc .. | .setcc .. | .locked .. => true
  | _ => false

/-- The instruction may go elsewhere than to the next one. -/
def leaps : S.SInstr → Bool
  | .jmp _ | .jcc .. => true
  | _ => false

/-- All is known but `rcx` and `r11`. -/
def Know.full (K : Know) : Bool :=
  [S.GReg.rax, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi, .r8, .r9, .r10, .r12, .r13, .r14, .r15].all K.reg && K.flags

/-- What instruction `i` with the mark `m` reads is known. -/
structure Know.Has (K : Know) (i : S.SInstr) (m : Option S.SOp) : Prop where
  uses : ∀ g ∈ uses i, K.reg g = true
  mark : ∀ g ∈ markUses m, K.reg g = true
  flags : flagUse i = true → K.flags = true
  dry : dry i = true
  full : leaps i = true → K.full = true

/-- Straight through the code every register is read only where it is known. -/
def check : Know → SCode → Bool
  | _, [] => true
  | K, x :: c => (uses x.1 ++ markUses x.2).all K.reg && (K.flags || !flagUse x.1) && dry x.1 &&
      (K.full || !leaps x.1) && check (K.after x.1) c

variable {K L : Know} {i : S.SInstr} {m : Option S.SOp} {b : Bool} {c : SCode} {x : S.SInstr × Option S.SOp}

theorem check_cons (h : check K (x :: c) = true) : K.Has x.1 x.2 ∧ check (K.after x.1) c = true := by
  obtain ⟨h, h4⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h5⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h3⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  have h1 := List.all_eq_true.mp h1
  have one : ∀ {a b : Bool}, (a || !b) = true → b = true → a = true := fun {a b} h6 h7 => by
    rw [h7] at h6
    exact (Bool.or_eq_true_iff.mp h6).resolve_right nofun
  exact ⟨⟨fun g hg => h1 g (List.mem_append_left _ hg), fun g hg => h1 g (List.mem_append_right _ hg), one h2, h3,
    one h5⟩, h4⟩

theorem Know.Has.check (h : K.Has x.1 x.2) (hc : check (K.after x.1) c = true) : check K (x :: c) = true := by
  have one : ∀ {a b : Bool}, (b = true → a = true) → (a || !b) = true := fun {a b} h1 => by
    cases b with
    | false => exact Bool.or_true _
    | true => rw [h1 rfl]; rfl
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨List.all_eq_true.mpr fun g hg => (List.mem_append.mp hg).elim (h.uses g) (h.mark g), one h.flags⟩, h.dry⟩,
    one h.full⟩, hc⟩

theorem Know.Le.with (h : K.Le L) (d : S.GReg) : (K.with d).Le (L.with d) :=
  ⟨fun g h1 => Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp h1).imp_right (h.1 g)), h.2⟩

theorem Know.Le.after (h : K.Le L) (i : S.SInstr) : (K.after i).Le (L.after i) := by
  cases i with
  | syscall =>
    refine ⟨fun g h1 => ?_, h.2⟩
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h1
    exact Bool.and_eq_true_iff.mpr ⟨h1, Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp h2).imp_right (h.1 g))⟩
  | movRI d | movRR d | load d => exact h.with d
  | alu | div | cmp => exact ⟨h.1, fun _ => rfl⟩
  | _ => exact h

theorem Know.Le.full (h : K.Le L) (h1 : K.full = true) : L.full = true := by
  obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.mp h1
  exact Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr fun g hg => h.1 g (List.all_eq_true.mp h2 g hg), h.2 h3⟩

/-- Where all is known but `rcx` and `r11`, the scan needs no more. -/
theorem Know.full_at (h : K.full = true) : (Know.at false).Le K := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨fun g h3 => List.all_eq_true.mp h1 g ?_, fun _ => h2⟩
  cases g <;> first | exact absurd h3 Bool.false_ne_true | exact List.contains_iff_mem.mp rfl

theorem Know.Le.has (h : K.Le L) (h1 : K.Has i m) : L.Has i m :=
  ⟨fun g hg => h.1 g (h1.uses g hg), fun g hg => h.1 g (h1.mark g hg), fun hf => h.2 (h1.flags hf), h1.dry,
    fun hf => h.full (h1.full hf)⟩

theorem check_mono : ∀ {c : SCode} {K L : Know}, K.Le L → check K c = true → check L c = true
  | [], _, _, _, _ => rfl
  | x :: _, _, _, h, h1 => (h.has (check_cons h1).1).check (check_mono (h.after x.1) (check_cons h1).2)

/-- What `readable` tells of a register. -/
theorem readable_at {u : List S.GReg} (h : readable b u = true) {g : S.GReg} (hg : g ∈ u) :
    (Know.at b).reg g = true := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  refine Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr fun h3 => ?_, ?_⟩
  · subst h3
    rw [List.contains_iff_mem.mpr hg] at h1
    cases h1
  · by_cases h3 : g = .rcx
    · subst h3
      rw [List.contains_iff_mem.mpr hg] at h2
      exact Bool.or_eq_true_iff.mpr (.inr h2)
    · exact Bool.or_eq_true_iff.mpr (.inl (bne_iff_ne.mpr h3))

/-- What `known` tells is known. -/
theorem known_at (h : readable b (uses i) = true) : (Know.at (known b i)).Le ((Know.at b).after i) := by
  have set : ∀ {d : S.GReg} {g : S.GReg}, (Know.at ((d == .rcx) || b)).reg g = true →
      g = d ∨ (Know.at b).reg g = true := fun {d g} h1 => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h1
    rcases Bool.or_eq_true_iff.mp h2 with h2 | h2
    · exact .inr (Bool.and_eq_true_iff.mpr ⟨h1, Bool.or_eq_true_iff.mpr (.inl h2)⟩)
    · rcases Bool.or_eq_true_iff.mp h2 with h2 | h2
      · by_cases h3 : g = .rcx
        · exact .inl (h3.trans (beq_iff_eq.mp h2).symm)
        · exact .inr (Bool.and_eq_true_iff.mpr ⟨h1, Bool.or_eq_true_iff.mpr (.inl (bne_iff_ne.mpr h3))⟩)
      · exact .inr (Bool.and_eq_true_iff.mpr ⟨h1, Bool.or_eq_true_iff.mpr (.inr h2)⟩)
  cases i with
  | movRI d | movRR d | load d =>
    exact ⟨fun g h1 => Bool.or_eq_true_iff.mpr ((set h1).imp_left beq_iff_eq.mpr), fun _ => rfl⟩
  | alu o d s => exact ⟨fun g h1 => (set h1).elim (fun h2 => h2.symm ▸ readable_at h (.head _)) id, fun _ => rfl⟩
  | syscall =>
    refine ⟨fun g h1 => ?_, fun _ => rfl⟩
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h1
    have h2 := (Bool.or_false _).symm.trans h2
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h1, h2⟩, Bool.or_eq_true_iff.mpr (.inr
      (Bool.and_eq_true_iff.mpr ⟨h1, Bool.or_eq_true_iff.mpr (.inl h2)⟩))⟩
  | _ => exact ⟨fun _ => id, fun _ => rfl⟩

/-- Code the scan admits is checked. -/
theorem scan_check : ∀ {c : SCode} {b : Bool}, scan b c = true → (∀ x ∈ c, dry x.1 = true) →
    check (.at b) c = true
  | [], _, _, _ => rfl
  | x :: c, b, h, ha => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    have part : ∀ {u w : List S.GReg}, (∀ g ∈ u, g ∈ w) → readable b w = true → readable b u = true := by
      intro u w huw hw
      obtain ⟨h6, h7⟩ := Bool.and_eq_true_iff.mp hw
      refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
      · cases h8 : u.contains S.GReg.r11 with
        | false => rfl
        | true => rw [List.contains_iff_mem.mpr (huw _ (List.contains_iff_mem.mp h8))] at h6; cases h6
      · cases h8 : u.contains S.GReg.rcx with
        | false => rfl
        | true => rw [List.contains_iff_mem.mpr (huw _ (List.contains_iff_mem.mp h8))] at h7; exact h7
    refine Know.Has.check ⟨fun g hg => readable_at h1 (List.mem_append_left _ hg),
      fun g hg => readable_at h1 (List.mem_append_right _ hg), fun _ => rfl, ha x List.mem_cons_self,
      fun _ => by cases b <;> rfl⟩ ?_
    exact check_mono (known_at (part (fun g => List.mem_append_left _) h1))
      (scan_check h2 fun y hy => ha y (List.mem_cons_of_mem _ hy))

/-- What the first instructions of a context know in the end. -/
theorem check_prologue {i : S.SInstr} {n v : Nat} (hi : i = .movRI .rbp v ∨ i = .movRR .rbp .rsp)
    (h : check (.at false) c = true) : check .start (prologueAt i n ++ c) = true := by
  have one : ∀ {K : Know} {d : S.GReg} {v : Nat} {c : SCode}, check (K.with d) c = true →
      check K ((.movRI d v, none) :: c) = true := fun h => Know.Has.check ⟨nofun, nofun, nofun, rfl, nofun⟩ h
  have last : ∀ {K : Know}, K.flags = true → (∀ g, K.reg g = true) → check K c = true := fun h1 h2 =>
    check_mono ⟨fun g _ => h2 g, fun _ => h1⟩ h
  have mid : ∀ {K : Know} {c : SCode}, K.reg .rsp = true → check (K.with .rbp) c = true →
      check K ((i, none) :: c) = true := fun h1 h2 => by
    rcases hi with rfl | rfl
    · exact one h2
    · exact Know.Has.check ⟨fun g hg => List.mem_singleton.mp hg ▸ h1, nofun, nofun, rfl, nofun⟩ h2
  have all : ∀ {K : Know}, (∀ g, K.reg g = true) → check K ((.cmp .rax .rax, none) :: ((if n = 0 then [] else
      [(.movRI .rax 0, some (.alloc .rbp .rcx 0 S.privateKind 0))]) ++ c)) = true := fun h1 => by
    refine Know.Has.check ⟨fun g _ => h1 g, nofun, nofun, rfl, nofun⟩ ?_
    split
    · exact last rfl h1
    · exact Know.Has.check ⟨nofun, fun g _ => h1 g, nofun, rfl, nofun⟩
        (last rfl fun g => Bool.or_eq_true_iff.mpr (.inr (h1 g)))
  rw [prologueAt, List.append_assoc]
  refine one (one (one (one (mid rfl (one (one (one (one (one (one (one (one (one (one (one (all ?_))))))))))))))))
  intro g
  cases g <;> rfl

end Gabbro.Core.Lang.M0a.OnS
