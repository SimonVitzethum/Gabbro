module

public import Core.Trusted.Decl.Text
public import Core.Trusted.Decl.TextWords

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
  | .entry c _ => some (22, c)
  | .row _ | .recover _ | .release _ _ | .deterministic | .ends .. | .terminates _ | .switch _ _ => none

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

/-- The declarations of the text are well formed: every `declare` line of the header has a listed form, no
    device is declared for context `0` (which it would replace), no device context is an outside party or an
    entry, context `0` is no outside party, every bound `p / r` is non-degenerate (an ending bound has `0 < p ≤ r`, a
    privacy factor has `0 < r ≤ p`, a
guessing bound has `p < r` with `0 < k`, a declared share is above zero), a bound on the time
    to end counts at least one step (none is no bound, and A, B and S read it alike), the
    weights of every random question add up to more than zero and number at most `2 ^ 64` (every draw a word),
    a guessing bound is declared only of a random question and a privacy bound only of one that is not
    random (whose answer the outside gives), no entry names an outside party (whose code
    runs outside the program), two contexts share no entry line, no item is declared twice (`DeclLine.key`), the answers
    of a question with a
    declared privacy or guessing bound carry a label above the lowest and one no outside party may read (so
    noninterference at the lowest level keeps them out of the time of every step and the shared cells a
    co-resident party probes, and at each party's clearance out of the memory that party reads: neither of
    which the privacy bound measures), a recovery condition stands only with a declared durable region of
    positive size holding every atom's words, an asking device declares its queue base explicitly and two
    asking devices ask disjoint question progressions, a monitor device's secure domain differs from its
    normal domain, no device parameter the trusted base would correct (stride, size, width, period) is
    written zero, the device base is above zero, every declared word fits below `2 ^ 64` (a durable
    region fits the address word), sends and asks are declared together (both or neither), a selected row
    of a kind that reads no argument (every kind except 0, 1, 2, 4, 6 and 16) carries argument zero, and
    no line after the header looks like a declaration (`declareLine`), except an assignment head. -/
def DeclsWellFormed (text : String) : Prop :=
  (∀ d ∈ declsOf text, d.isSome = true) ∧
    (∀ dv c ps, some (DeclLine.device dv c ps) ∈ declsOf text → c ≠ 0 ∧ (deviceAsks dv = true → ps ≠ []) ∧ (∀ k, some
      (DeclLine.outside c k) ∉ declsOf text) ∧
      ∀ l, some (DeclLine.entry c l) ∉ declsOf text) ∧
    (∀ dv₁ c₁ ps₁ dv₂ c₂ ps₂, some (DeclLine.device dv₁ c₁ ps₁) ∈ declsOf text →
      some (DeclLine.device dv₂ c₂ ps₂) ∈ declsOf text → (dv₁ ≠ dv₂ ∨ c₁ ≠ c₂) →
      deviceAsks dv₁ = true → deviceAsks dv₂ = true → deviceQuestionsDisjoint ps₁ ps₂) ∧
    (∀ dv c ps, some (DeclLine.device dv c ps) ∈ declsOf text →
      (dv = .monitor ∨ dv = .rme ∨ dv = .worldGuard ∨ dv = .tdx) →
      (paramsOf ps).secureDom ≠ (paramsOf ps).normalDom) ∧
    (∀ dv c ps, some (DeclLine.device dv c ps) ∈ declsOf text →
      ps[1]? ≠ some 0 ∧ ps[6]? ≠ some 0 ∧ ps[7]? ≠ some 0 ∧ ps[10]? ≠ some 0) ∧
    (∀ b, some (DeclLine.deviceBase b) ∈ declsOf text → b ≠ 0) ∧
    (∀ c₁ l c₂, some (DeclLine.entry c₁ l) ∈ declsOf text → some (DeclLine.entry c₂ l) ∈ declsOf text → c₁ = c₂) ∧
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
    (∀ c l k, some (DeclLine.entry c l) ∈ declsOf text → some (DeclLine.outside c k) ∉ declsOf text) ∧
    (∀ c l, some (DeclLine.entry c l) ∈ declsOf text →
      ((splitCharsAll (· == '\n') (stripText 0 text.toList)).takeWhile headerLine).length ≤ l ∧
      l < (splitCharsAll (· == '\n') (stripText 0 text.toList)).length) ∧
    (∀ n, some (DeclLine.constTime n) ∈ declsOf text → 0 < n ∧ n < 2 ^ 64) ∧
    (∀ i, some (DeclLine.row i) ∈ declsOf text → i < 2 ^ 64 ∧ i % 32 ≤ 23 ∧
      ((i % 32 = 4 ∨ i % 32 = 6) → 0 < i / 32) ∧
      (i % 32 = 0 ∨ i % 32 = 1 ∨ i % 32 = 2 ∨ i % 32 = 4 ∨ i % 32 = 6 ∨ i % 32 = 16 ∨ i / 32 = 0)) ∧
    (∀ n i, some (DeclLine.constTime n) ∈ declsOf text → some (DeclLine.row i) ∈ declsOf text →
      (i % 32 = 6 → i / 32 = n) ∧ (i % 32 = 4 → n ≤ i / 32)) ∧
    (∀ i j, some (DeclLine.row i) ∈ declsOf text → some (DeclLine.row j) ∈ declsOf text →
      (i % 32 = 6 → j % 32 = 6 → i / 32 = j / 32) ∧
      (i % 32 = 6 → j % 32 = 4 → i / 32 ≤ j / 32)) ∧
    (∀ c n, some (DeclLine.budget c n) ∈ declsOf text → c < 2 ^ 64 ∧ n < 2 ^ 64) ∧
    (∀ d n, some (DeclLine.memLimit d n) ∈ declsOf text → d < 2 ^ 64 ∧ n < 2 ^ 64) ∧
    (∀ l n, some (DeclLine.holdLimit l n) ∈ declsOf text → l < 2 ^ 64 ∧ n < 2 ^ 64) ∧
    (∀ c n, some (DeclLine.outside c n) ∈ declsOf text → c < 2 ^ 64 ∧ n < 2 ^ 64) ∧
    (∀ c d, some (DeclLine.domain c d) ∈ declsOf text → c < 2 ^ 64 ∧ d < 2 ^ 64) ∧
    (∀ c ch, some (DeclLine.release c ch) ∈ declsOf text → c < 2 ^ 64 ∧ ch < 2 ^ 64) ∧
    (∀ d n, some (DeclLine.level d n) ∈ declsOf text → d < 2 ^ 64 ∧ n < 2 ^ 64) ∧
    (∀ q ws, some (DeclLine.random q ws) ∈ declsOf text → q < 2 ^ 64 ∧ ∀ w ∈ ws, w < 2 ^ 64) ∧
    (∀ c n p r, some (DeclLine.ends c n p r) ∈ declsOf text → c < 2 ^ 64 ∧ n < 2 ^ 64 ∧ r < 2 ^ 64) ∧
    (∀ c, some (DeclLine.terminates c) ∈ declsOf text → c < 2 ^ 64) ∧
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
    (∀ c l, some (DeclLine.entry c l) ∈ declsOf text → c < 2 ^ 64 ∧ l < 2 ^ 64) ∧
    (∀ d e, some (DeclLine.switch d e) ∈ declsOf text → d < 2 ^ 64 ∧ e < 2 ^ 64) ∧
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
