module

public import Core.Trusted.Decl.Text
public import Core.Trusted.Decl.TextWords
public import Core.Trusted.Platform.Hardware

/-! Well-formedness of the declarations of a program text: what the goal requires of every accepted text. -/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The item a declaration sets, for the declarations that set one value per item: a tag for the form and the
    bound, party, domain, question, channel or context it is about (zero for a global setting). Declarations
    that add up (rows, releases, switches, recovery conditions, ending bounds, the flags) have none. -/
def DeclLine.key : DeclLine → Option (Nat × Nat)
  | .constTime _ => some (0, 0)
  | .budget d _ => some (1, d)
  | .memLimit d _ => some (2, d)
  | .holdLimit l _ => some (3, l)
  | .outside c _ => some (4, c)
  | .domain c _ => some (5, c)
  | .level d _ => some (6, d)
  | .random q _ => some (7, q)
  | .expected c _ => some (8, c)
  | .privacy q _ _ => some (9, q)
  | .guess q _ _ _ => some (10, q)
  | .protocol ch _ => some (11, ch)
  | .share d _ => some (12, d)
  | .device _ c _ => some (13, c)
  | .deviceBase _ => some (14, 0)
  | .session ch _ _ _ => some (15, ch)
  | .sends c _ => some (16, c)
  | .asks c _ => some (17, c)
  | .faults _ _ => some (18, 0)
  | .os _ => some (19, 0)
  | .label q _ => some (20, q)
  | .durable _ _ => some (21, 0)
  | .entry c .. => some (22, c)
  | .reveal c _ => some (23, c)
  | .channel n _ _ => some (24, n)
  | .row _ | .recover _ | .release _ _ | .deterministic | .ends .. | .terminates _ | .switch _ _
    | .isolated _ | .opens _ | .items _ | .endless _ => none

/-- A recovery atom speaks only of words inside the durable region `[b, b + n)`: outside it every word reads
    as zero whatever the durable contents are, so an atom mentioning such a word does not speak only of held
    words (a mixed `le` compares a held word with zero, or zero with a held word). -/
def RecoverAtom.inRegion (b n : Nat) : RecoverAtom → Prop
  | .eq l _ => b ≤ l ∧ l < b + n
  | .ne l _ => b ≤ l ∧ l < b + n
  | .le l l' => b ≤ l ∧ l < b + n ∧ b ≤ l' ∧ l' < b + n

/-- A device kind whose program asks questions (`uart`/`nic`/`block`/`rng` and the kinds that run their
    programs): only these occupy a question space. -/
def deviceAsks : Gabbro.Core.LibAB.Device → Bool
  | .uart | .gpio | .i2c | .spi | .nic | .virtioNet | .can | .audio | .block | .usbHost | .sata
    | .sdmmc | .virtioBlock | .rng | .sensor | .zkr | .rdrand => true
  | _ => false

/-- The question progressions two declared devices ask (`qbase + stride · n`) are disjoint: they meet
    exactly when the bases agree modulo the gcd of the strides. -/
def deviceQuestionsDisjoint (ps₁ ps₂ : List Nat) : Prop :=
  (paramsOf ps₁).qbase % Nat.gcd (max 1 (paramsOf ps₁).stride) (max 1 (paramsOf ps₂).stride) ≠
    (paramsOf ps₂).qbase % Nat.gcd (max 1 (paramsOf ps₁).stride) (max 1 (paramsOf ps₂).stride)

/-- Well-formed declarations (each clause is a conjunct below): every header `declare` line listed; no device for
    context `0`, no device context an outside party/entry, context `0` no outside party; bounds non-degenerate (ending
    `0 < p ≤ r`, privacy `0 < r ≤ p`, guessing `p < r` with `0 < k`, share >0; ending-time counts ≥1 step); random
    weights sum >0, number ≤ `2 ^ 64`; guessing only of random questions, privacy only of non-random; no entry names an
    outside party, no shared entry line; families of contexts apart and without context `0`, no line
    naming a member but the first; no item twice (`DeclLine.key`); a channel's party is a declared party or device
    that may read its level; privacy/guessing answers above-lowest and outside-unreadable; recovery only with a positive
    durable region holding every atom's words; asking devices declare queue base, two asking devices' progressions
    disjoint; monitor secure ≠ normal; no correctable parameter zero; device base >0; every word < `2 ^ 64`; sends+asks
    both-or-neither; row kinds in `rowKinds` (0–31), argument-less kinds only with argument zero (and rows 37, 45, 54
    and 56); a row of kind 6 only with a declared `consttime` line (the constant duration it bounds, so the
    constant-time legs are never vacuous for such a text); row 16 (`pageBound`) only with argument ≥ 9, because both S
    contracts pin 4096-byte pages (`pageWords = 512`); no post-header declaration-like line. -/
def DeclsWellFormed (text : String) : Prop :=
  (∀ d ∈ declsOf text, d.isSome = true) ∧
    (∀ dv c ps, some (DeclLine.device dv c ps) ∈ declsOf text → c ≠ 0 ∧ (deviceAsks dv = true → ps ≠ []) ∧ (∀ k, some
      (DeclLine.outside c k) ∉ declsOf text) ∧
      ∀ l n, some (DeclLine.entry c l n) ∉ declsOf text) ∧
    (∀ dv₁ c₁ ps₁ dv₂ c₂ ps₂, some (DeclLine.device dv₁ c₁ ps₁) ∈ declsOf text →
      some (DeclLine.device dv₂ c₂ ps₂) ∈ declsOf text → (dv₁ ≠ dv₂ ∨ c₁ ≠ c₂) →
      deviceAsks dv₁ = true → deviceAsks dv₂ = true → deviceQuestionsDisjoint ps₁ ps₂) ∧
    (∀ dv c ps, some (DeclLine.device dv c ps) ∈ declsOf text →
      (dv = .monitor ∨ dv = .rme ∨ dv = .worldGuard ∨ dv = .tdx) →
      (paramsOf ps).secureDom ≠ (paramsOf ps).normalDom) ∧
    (∀ dv c ps, some (DeclLine.device dv c ps) ∈ declsOf text →
      ps[1]? ≠ some 0 ∧ ps[6]? ≠ some 0 ∧ ps[7]? ≠ some 0 ∧ ps[10]? ≠ some 0) ∧
    (∀ b, some (DeclLine.deviceBase b) ∈ declsOf text → b ≠ 0) ∧
    (∀ c₁ l c₂ n₁ n₂, some (DeclLine.entry c₁ l n₁) ∈ declsOf text → some (DeclLine.entry c₂ l n₂) ∈ declsOf text →
      c₁ = c₂) ∧
    (∀ c l n, some (DeclLine.entry c l n) ∈ declsOf text → 0 < n ∧ c + n ≤ 2 ^ 64 ∧ (c = 0 → n = 1) ∧
      ∀ d, some d ∈ declsOf text → ∀ q ∈ d.names, c ≤ q.1 → q.1 < c + n → q.1 = c ∧ (1 < n → q.2 = true)) ∧
    (∀ k, some (DeclLine.outside 0 k) ∉ declsOf text) ∧
    (∀ c n p r, some (DeclLine.ends c n p r) ∈ declsOf text → 0 < n ∧ 0 < r ∧ 0 < p ∧ p ≤ r) ∧
    (∀ q p r, some (DeclLine.privacy q p r) ∈ declsOf text → 0 < r ∧ r ≤ p) ∧
    (∀ q p r k, some (DeclLine.guess q p r k) ∈ declsOf text → 0 < r ∧ p < r ∧ 0 < k) ∧
    (∀ d n, some (DeclLine.share d n) ∈ declsOf text → 0 < n) ∧
    (∀ as, some (DeclLine.recover as) ∈ declsOf text →
      ∃ b n, some (DeclLine.durable b n) ∈ declsOf text ∧ 0 < n ∧ ∀ a ∈ as, a.inRegion b n) ∧
    (∀ q ws, some (DeclLine.random q ws) ∈ declsOf text → 0 < ws.sum ∧ ws.length ≤ 2 ^ 64) ∧
    (∀ q p r g, some (DeclLine.guess q p r g) ∈ declsOf text → ∃ ws, some (DeclLine.random q ws) ∈ declsOf text) ∧
    (∀ q p r ws, some (DeclLine.privacy q p r) ∈ declsOf text → some (DeclLine.random q ws) ∉ declsOf text) ∧
    (∀ c l n k, some (DeclLine.entry c l n) ∈ declsOf text → some (DeclLine.outside c k) ∉ declsOf text) ∧
    (∀ c l n, some (DeclLine.entry c l n) ∈ declsOf text →
      ((splitCharsAll (· == '\n') (stripText 0 text.toList)).takeWhile headerLine).length ≤ l ∧
      l < (splitCharsAll (· == '\n') (stripText 0 text.toList)).length) ∧
    (∀ n, some (DeclLine.constTime n) ∈ declsOf text → 0 < n ∧ n < 2 ^ 64) ∧
    (∀ i, some (DeclLine.row i) ∈ declsOf text → i < 2 ^ 64 ∧ i % 32 ∈ rowKinds ∧
      ((i % 32 = 4 ∨ i % 32 = 6) → 0 < i / 32) ∧ (i % 32 = 16 → 9 ≤ i / 32) ∧
      (i % 32 = 0 ∨ i % 32 = 1 ∨ i % 32 = 2 ∨ i % 32 = 4 ∨ i % 32 = 6 ∨ i % 32 = 16 ∨ i / 32 = 0 ∨ i = 37 ∨
        i = 45 ∨ i = 54 ∨ i = 56)) ∧
    (∀ n i, some (DeclLine.constTime n) ∈ declsOf text → some (DeclLine.row i) ∈ declsOf text →
      (i % 32 = 6 → i / 32 = n) ∧ (i % 32 = 4 → n ≤ i / 32)) ∧
    (∀ i j, some (DeclLine.row i) ∈ declsOf text → some (DeclLine.row j) ∈ declsOf text →
      (i % 32 = 6 → j % 32 = 6 → i / 32 = j / 32) ∧
      (i % 32 = 6 → j % 32 = 4 → i / 32 ≤ j / 32)) ∧
    (∀ i, some (DeclLine.row i) ∈ declsOf text → i % 32 = 6 →
      ∃ n, some (DeclLine.constTime n) ∈ declsOf text) ∧
    (∀ c n, some (DeclLine.budget c n) ∈ declsOf text → c < 2 ^ 64 ∧ n < 2 ^ 64) ∧
    (∀ d n, some (DeclLine.memLimit d n) ∈ declsOf text → d < 2 ^ 64 ∧ n < 2 ^ 64) ∧
    (∀ l n, some (DeclLine.holdLimit l n) ∈ declsOf text → l < 2 ^ 64 ∧ n < 2 ^ 64) ∧
    (∀ c n, some (DeclLine.outside c n) ∈ declsOf text → c < 2 ^ 64 ∧ n < 2 ^ 64) ∧
    (∀ c d, some (DeclLine.domain c d) ∈ declsOf text → c < 2 ^ 64 ∧ d < 2 ^ 64) ∧
    (∀ c ch, some (DeclLine.release c ch) ∈ declsOf text → c < 2 ^ 64 ∧ ch < 2 ^ 64) ∧
    (∀ c n, some (DeclLine.reveal c n) ∈ declsOf text → c < 2 ^ 64 ∧ n < 2 ^ 64) ∧
    (∀ d n, some (DeclLine.level d n) ∈ declsOf text → d < 2 ^ 64 ∧ n < 2 ^ 64) ∧
    (∀ q ws, some (DeclLine.random q ws) ∈ declsOf text → q < 2 ^ 64 ∧ ∀ w ∈ ws, w < 2 ^ 64) ∧
    (∀ c n p r, some (DeclLine.ends c n p r) ∈ declsOf text → c < 2 ^ 64 ∧ n < 2 ^ 64 ∧ r < 2 ^ 64) ∧
    (∀ c, some (DeclLine.terminates c) ∈ declsOf text → c < 2 ^ 64) ∧
    (∀ c, some (DeclLine.endless c) ∈ declsOf text → c < 2 ^ 64) ∧
    (∀ c b, some (DeclLine.expected c b) ∈ declsOf text → c < 2 ^ 64 ∧ b < 2 ^ 64) ∧
    (∀ q p r, some (DeclLine.privacy q p r) ∈ declsOf text → q < 2 ^ 64 ∧ p < 2 ^ 64 ∧ r < 2 ^ 64) ∧
    (∀ q p r k, some (DeclLine.guess q p r k) ∈ declsOf text → q < 2 ^ 64 ∧ r < 2 ^ 64 ∧ k < 2 ^ 64) ∧
    (∀ ch ts, some (DeclLine.protocol ch ts) ∈ declsOf text → ch < 2 ^ 64 ∧
      ∀ t ∈ ts, t.1 < 2 ^ 64 ∧ t.2.1 < 2 ^ 64 ∧ t.2.2 < 2 ^ 64) ∧
    (∀ d n, some (DeclLine.share d n) ∈ declsOf text → d < 2 ^ 64 ∧ n < 2 ^ 64) ∧
    (∀ dv c ps, some (DeclLine.device dv c ps) ∈ declsOf text → c < 2 ^ 64 ∧ ∀ x ∈ ps, x < 2 ^ 64) ∧
    (∀ b, some (DeclLine.deviceBase b) ∈ declsOf text → b < 2 ^ 64) ∧
    (∀ ch q side ts, some (DeclLine.session ch q side ts) ∈ declsOf text → ch < 2 ^ 64 ∧ q < 2 ^ 64 ∧
      ∀ t ∈ ts, t.1 < 2 ^ 64 ∧ t.2.2.1 < 2 ^ 64 ∧ t.2.2.2 < 2 ^ 64) ∧
    (∀ c cs, some (DeclLine.sends c cs) ∈ declsOf text → c < 2 ^ 64 ∧ ∀ ch ∈ cs, ch < 2 ^ 64) ∧
    (∀ c qs, some (DeclLine.asks c qs) ∈ declsOf text → c < 2 ^ 64 ∧ ∀ q ∈ qs, q < 2 ^ 64) ∧
    (∀ k pt, some (DeclLine.faults k pt) ∈ declsOf text → k < 2 ^ 64 ∧ ∀ o, pt = some o → o < 2 ^ 64) ∧
    (∀ n, some (DeclLine.os n) ∈ declsOf text → n < 2 ^ 64) ∧
    (∀ q n, some (DeclLine.label q n) ∈ declsOf text → q < 2 ^ 64 ∧ n < 2 ^ 64) ∧
    (∀ b n, some (DeclLine.durable b n) ∈ declsOf text → b < 2 ^ 64 ∧ n < 2 ^ 64 ∧ b + n ≤ 2 ^ 64) ∧
    (∀ as, some (DeclLine.recover as) ∈ declsOf text → ∀ a ∈ as, match a with
      | .eq l n => l < 2 ^ 64 ∧ n < 2 ^ 64
      | .ne l n => l < 2 ^ 64 ∧ n < 2 ^ 64
      | .le l l' => l < 2 ^ 64 ∧ l' < 2 ^ 64) ∧
    (∀ c l n, some (DeclLine.entry c l n) ∈ declsOf text → c < 2 ^ 64 ∧ l < 2 ^ 64) ∧
    (∀ d e, some (DeclLine.switch d e) ∈ declsOf text → d < 2 ^ 64 ∧ e < 2 ^ 64) ∧
    (∀ n, some (DeclLine.isolated n) ∈ declsOf text → n < 2 ^ 64) ∧
    (∀ q, some (DeclLine.items q) ∈ declsOf text → q < 2 ^ 64) ∧
    (∀ n p l, some (DeclLine.channel n p l) ∈ declsOf text → n < 2 ^ 64 ∧ p < 2 ^ 64 ∧ l < 2 ^ 64 ∧
      ((∃ k, some (DeclLine.outside p k) ∈ declsOf text ∧ Flows l k) ∨
        ∃ dv ps, some (DeclLine.device dv p ps) ∈ declsOf text ∧ Flows l (levelOfText text (domainsOfText text p)))) ∧
    ((declLines text).filterMap DeclLine.key).Nodup ∧
    (∀ q p r c k, (some (DeclLine.privacy q p r) ∈ declsOf text ∨ ∃ g, some (DeclLine.guess q p r g) ∈ declsOf text) →
      some (DeclLine.outside c k) ∈ declsOf text → ¬ Flows (labelOfText text q) k) ∧
    (∀ q p r, (some (DeclLine.privacy q p r) ∈ declsOf text ∨ ∃ g, some (DeclLine.guess q p r g) ∈ declsOf text) →
      ¬ Flows (labelOfText text q) 0) ∧
    (∀ c, (∃ cs, some (DeclLine.sends c cs) ∈ declsOf text) ↔
      ∃ qs, some (DeclLine.asks c qs) ∈ declsOf text) ∧
    ∀ line ∈ (splitChars (· == '\n') (stripText 0 text.toList)).dropWhile headerLine,
      declareLine line = false ∨ isAssignHead line = true

end Gabbro.Core.Ref
