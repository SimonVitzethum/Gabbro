module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB.Step3

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The event forms of `p_big` over machine B (assignment K3-BB1, step 2): every
  event a thread of `p_big` on hardware with page size `pw` can emit
  (`AllowedBEvBig`), and every event of an execution of `p_big`
  (`BEventFormBig`): the events of context `0`, the events of the outside party
  `1` (its page allocations, its confined writes through a writable handle, its
  grants and shares to other contexts), crashes, transient runs at body
  addresses, hardware noise and write-backs. There is no catch-all disjunct:
  a fault or a glitch is excluded by the rows `p_big` selects, and no other
  context acts, since no instruction of `p_big` spawns.
-/

/-- An event a thread of `p_big` can emit over machine B. -/
def AllowedBEvBig (pw : Nat) (c : Ctx) (e : Ev) : Prop :=
  (∃ base gen owner d kind purpose, e = .alloc c base 512 gen owner 0 kind purpose d
    (fun _ => some (0, 1)) ∧ base + 512 ≤ 2 ^ 64 ∧
    ((kind = .data ∧ purpose = 0) ∨ (kind = .key ∧ purpose = 3) ∨
      (kind = .nonce ∧ purpose = 0))) ∨
  (∃ base gen owner d, e = .alloc c base pw gen owner 0 .data 0 d (rawLayout pw) ∧
    base + pw ≤ 2 ^ 64) ∨
  (∃ size kind purpose d, e = .allocFail c size 0 kind purpose d
    (fun _ => some (0, 1)) false ∧
    ((size = 512 ∧ ((kind = .data ∧ purpose = 0) ∨ (kind = .key ∧ purpose = 3) ∨
      (kind = .nonce ∧ purpose = 0))) ∨
     (size = 0 ∧ kind = .data ∧ purpose = 0))) ∨
  (∃ d, e = .allocFail c pw 0 .data 0 d (rawLayout pw) false) ∨
  (∃ b g w d, e = .access ⟨b, g, w⟩ ⟨c, .write, b, .sc, 7, none, 1, 0, 0⟩ none d ∧
    b < 2 ^ 64) ∨
  (∃ b g w rf v d, e = .access ⟨b, g, w⟩ ⟨c, .read, b, .sc, v, rf, 1, 0, 0⟩ none d ∧
    b < 2 ^ 64) ∨
  (∃ b g w rf d, e = .access ⟨b, g, w⟩ ⟨c, .rmw, b, .sc, 7, rf, 1, 0, 0⟩ none d ∧
    b < 2 ^ 64) ∨
  (∃ h d, e = .free c h d) ∨
  (∃ h, e = .quarantine c h) ∨
  (∃ h, e = .erase c h) ∨
  (∃ h, e = .persist c h) ∨
  (∃ h, e = .revoke c h) ∨
  (∃ h, e = .protect c h) ∨
  (∃ h, e = .grant c 1 h none) ∨
  (∃ h, e = .share c 1 h) ∨
  (∃ key l v d nf, e = .crypto c key (some (l, v)) 3 none d nf) ∨
  (∃ key d, e = .crypto c key none 3 none d none) ∨
  (∃ key dest, e = .wrap c key dest) ∨
  (∃ a b d fa fb, e = .ctEq c a b d fa fb) ∨
  e = .fence c .sc ∨
  e = .lockAcquire c 0 0 ∨
  e = .lockWait c 0 ∨
  e = .lockRelease c 0 ∨
  e = .mark c 0 ∨
  e = .require c 0 ∨
  e = .clause c true ∨
  (∃ d, e = .switchDomain c d ∧ (d = 0 ∨ d = 1)) ∨
  e = .ask c 0 ∨
  (∃ v, e = .send c ⟨512, 0, v⟩ 0 true none ∧ v < 2 ^ 64) ∨
  (∃ v, e = .send c ⟨0, 0, v⟩ 0 false none ∧ v < 2 ^ 64) ∨
  (∃ d rd, e = .tick c d rd) ∨
  (∃ cell w, e = .touch c cell w) ∨
  (∃ m, e = .recv c m) ∨
  e = .crash ∨
  (∃ pc n cell w sc ds, e = .spec c pc n cell w sc ds ∧
    pBigBase ≤ pc ∧ pc ≤ pBigBase + 109) ∨
  e = .endCtx c

/-- An event of an execution of `p_big` over machine B: a thread event of context
    `0` (an answer at label `0` with a word payload), an event of the outside
    party `1`, a crash, a hardware noise or a write-back. -/
def BEventFormBig (pw : Nat) (e : Ev) : Prop :=
  (∃ base gen owner d kind purpose, e = .alloc 0 base 512 gen owner 0 kind purpose d
    (fun _ => some (0, 1)) ∧ base + 512 ≤ 2 ^ 64 ∧
    ((kind = .data ∧ purpose = 0) ∨ (kind = .key ∧ purpose = 3) ∨
      (kind = .nonce ∧ purpose = 0))) ∨
  (∃ base gen owner d, e = .alloc 0 base pw gen owner 0 .data 0 d (rawLayout pw) ∧
    base + pw ≤ 2 ^ 64) ∨
  (∃ size kind purpose d, e = .allocFail 0 size 0 kind purpose d
    (fun _ => some (0, 1)) false ∧
    ((size = 512 ∧ ((kind = .data ∧ purpose = 0) ∨ (kind = .key ∧ purpose = 3) ∨
      (kind = .nonce ∧ purpose = 0))) ∨
     (size = 0 ∧ kind = .data ∧ purpose = 0))) ∨
  (∃ d, e = .allocFail 0 pw 0 .data 0 d (rawLayout pw) false) ∨
  (∃ b g w d, e = .access ⟨b, g, w⟩ ⟨0, .write, b, .sc, 7, none, 1, 0, 0⟩ none d ∧
    b < 2 ^ 64) ∨
  (∃ b g w rf v d, e = .access ⟨b, g, w⟩ ⟨0, .read, b, .sc, v, rf, 1, 0, 0⟩ none d ∧
    b < 2 ^ 64) ∨
  (∃ b g w rf d, e = .access ⟨b, g, w⟩ ⟨0, .rmw, b, .sc, 7, rf, 1, 0, 0⟩ none d ∧
    b < 2 ^ 64) ∨
  (∃ h d, e = .free 0 h d) ∨
  (∃ h, e = .quarantine 0 h) ∨
  (∃ h, e = .erase 0 h) ∨
  (∃ h, e = .persist 0 h) ∨
  (∃ h, e = .revoke 0 h) ∨
  (∃ h, e = .protect 0 h) ∨
  (∃ h, e = .grant 0 1 h none) ∨
  (∃ h, e = .share 0 1 h) ∨
  (∃ key l v d nf, e = .crypto 0 key (some (l, v)) 3 none d nf) ∨
  (∃ key d, e = .crypto 0 key none 3 none d none) ∨
  (∃ key dest, e = .wrap 0 key dest) ∨
  (∃ a b d fa fb, e = .ctEq 0 a b d fa fb) ∨
  e = .fence 0 .sc ∨
  e = .lockAcquire 0 0 0 ∨
  e = .lockWait 0 0 ∨
  e = .lockRelease 0 0 ∨
  e = .mark 0 0 ∨
  e = .require 0 0 ∨
  e = .clause 0 true ∨
  (∃ d, e = .switchDomain 0 d ∧ (d = 0 ∨ d = 1)) ∨
  e = .ask 0 0 ∨
  (∃ v, e = .send 0 ⟨512, 0, v⟩ 0 true none ∧ v < 2 ^ 64) ∨
  (∃ v, e = .send 0 ⟨0, 0, v⟩ 0 false none ∧ v < 2 ^ 64) ∨
  (∃ d rd, e = .tick 0 d rd) ∨
  (∃ cell w, e = .touch 0 cell w) ∨
  (∃ m, e = .recv 0 m ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨
  e = .crash ∨
  (∃ pc n cell w sc ds, e = .spec 0 pc n cell w sc ds ∧
    pBigBase ≤ pc ∧ pc ≤ pBigBase + 109) ∨
  e = .endCtx 0 ∨
  (∃ base size gen d, e = .alloc 1 base size gen 0 0 .data 0 d (rawLayout size) ∧
    0 < size ∧ base % pw = 0 ∧ size % pw = 0 ∧ base + size ≤ 2 ^ 64) ∨
  (∃ h loc v rf wd ty, e = .access h ⟨1, .write, loc, .rlx, v, rf, wd, ty, 0⟩ none 0 ∧
    v < 2 ^ 64 ∧ h.write = true) ∨
  (∃ d h, e = .grant 1 d h none ∧ d ≠ 1) ∨
  (∃ d h, e = .share 1 d h ∧ d ≠ 1) ∨
  (∃ m, e = .recv 1 m ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨
  (∃ cell w, e = .noise cell w) ∨
  ∃ l, e = .writeBack l

end Gabbro.Core.Goal.M1.BigB
