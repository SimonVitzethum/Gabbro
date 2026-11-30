module

public import Core.Ast.LowLevel.Guest.Syntax

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog Maschine

private theorem wordValue (head : Char) (tail : List Char)
    (first : isNameStart head) (others : ∀ c ∈ tail, isNamePart c) :
    (word head tail first others).value = .word (head :: tail) := by
  rfl

private theorem rangeValue : printClosedRange.value = closedRange := by rfl

def GuestRightTree.tokens : GuestRightTree form → List Token
  | .enterGuest guest =>
    [keyword "enter", keyword "guest", .word guest.val, semicolon]
  | .entrySyscall name arguments body =>
    [keyword "entry", keyword "syscall", .word name.val, openParen,
      .word arguments.val, closeParen, .word body.val, semicolon]
  | .copyFromGuest address count buffer fault =>
    [keyword "copy", keyword "from", keyword "guest", openParen,
      .natural address, comma, .natural count, closeParen, keyword "into",
      .word buffer.val, keyword "else", keyword "fault", openParen,
      .word fault.val, closeParen, semicolon]
  | .copyToGuest address count buffer fault =>
    [keyword "copy", keyword "to", keyword "guest", openParen,
      .natural address, comma, .natural count, closeParen, keyword "from",
      .word buffer.val, keyword "else", keyword "fault", openParen,
      .word fault.val, closeParen, semicolon]
  | .grantPorts portStart portEnd guest =>
    [keyword "grant", keyword "ports", .natural portStart, closedRange,
      .natural portEnd, keyword "to", keyword "guest", .word guest.val, semicolon]
  | .grantDevice device guest =>
    [keyword "grant", keyword "device", .word device.val, keyword "to",
      keyword "guest", .word guest.val, semicolon]
  | .grantCycles guest =>
    [keyword "grant", keyword "cycles", keyword "to", keyword "guest",
      .word guest.val, semicolon]
  | .grantRegister register guest read =>
    [keyword "grant", keyword "register", .natural register, keyword "to",
      keyword "guest", .word guest.val,
      (if read then keyword "read" else keyword "write"), semicolon]

def GuestRightTree.production (tree : GuestRightTree form) (tokens : List Token) : Prop :=
  tokens = tree.tokens

def GuestRightTree.printPieces : GuestRightTree form → List PrintedToken
  | .enterGuest guest =>
    [lowWord 'e' "nter", lowWord 'g' "uest", guest.print, printSemicolon]
  | .entrySyscall name arguments body =>
    [lowWord 'e' "ntry", lowWord 's' "yscall", name.print, printOpen,
      arguments.print, printClose, body.print, printSemicolon]
  | .copyFromGuest address count buffer fault =>
    [lowWord 'c' "opy", lowWord 'f' "rom", lowWord 'g' "uest", printOpen,
      printInteger address, printComma, printInteger count, printClose,
      lowWord 'i' "nto", buffer.print, lowWord 'e' "lse", lowWord 'f' "ault",
      printOpen, fault.print, printClose, printSemicolon]
  | .copyToGuest address count buffer fault =>
    [lowWord 'c' "opy", lowWord 't' "o", lowWord 'g' "uest", printOpen,
      printInteger address, printComma, printInteger count, printClose,
      lowWord 'f' "rom", buffer.print, lowWord 'e' "lse", lowWord 'f' "ault",
      printOpen, fault.print, printClose, printSemicolon]
  | .grantPorts portStart portEnd guest =>
    [lowWord 'g' "rant", lowWord 'p' "orts", printInteger portStart, printClosedRange,
      printInteger portEnd, lowWord 't' "o", lowWord 'g' "uest", guest.print, printSemicolon]
  | .grantDevice device guest =>
    [lowWord 'g' "rant", lowWord 'd' "evice", device.print, lowWord 't' "o",
      lowWord 'g' "uest", guest.print, printSemicolon]
  | .grantCycles guest =>
    [lowWord 'g' "rant", lowWord 'c' "ycles", lowWord 't' "o",
      lowWord 'g' "uest", guest.print, printSemicolon]
  | .grantRegister register guest read =>
    [lowWord 'g' "rant", lowWord 'r' "egister", printInteger register, lowWord 't' "o",
      lowWord 'g' "uest", guest.print,
      (if read then lowWord 'r' "ead" else lowWord 'w' "rite"), printSemicolon]

def GuestRightTree.print (tree : GuestRightTree form) : RawText :=
  PrintedToken.render tree.printPieces

private theorem printValues (tree : GuestRightTree form) :
    tree.printPieces.map PrintedToken.value = tree.tokens := by
  cases tree <;>
    simp only [GuestRightTree.printPieces, GuestRightTree.tokens, List.map_cons,
      List.map_nil, wordValue, rangeValue, Identifier.print, printSemicolon,
      printOpen, printClose, printComma, printInteger, printAssignment,
      lowWord, word, PrintedToken.value, ↓reduceIte]

theorem guestRightPrintProduces (tree : GuestRightTree form) :
    tree.production (tree.printPieces.map PrintedToken.value) := by
  rw [printValues]
  rfl

theorem guestRightUnique {tokens : List Token} (a b : GuestRightTree form)
    (ha : a.production tokens) (hb : b.production tokens) : a = b := by
  cases a <;> cases b <;>
    simp only [GuestRightTree.production, GuestRightTree.tokens] at ha hb <;>
    try { have eq := ha.symm.trans hb; simp only [
      List.cons.injEq, Token.word.injEq, Token.natural.injEq, Token.punctuation.injEq,
      and_true, true_and] at eq }
  all_goals
    try { cases eq; rfl }
  all_goals
    try { subst_vars; rfl }

def GuestRightParse (text : RawText) (tree : GuestRightTree form) : Prop :=
  Text.Parse (tokenGrammar (fun tokens (t : GuestRightTree form) => t.production tokens)) text tree

def GuestRightParseAussage : Prop :=
  ∀ (text : RawText) (tree : GuestRightTree form), GuestRightParse text tree ↔
    ∃ pieces, Lexed text pieces ∧ tree.production (canonicalTokens pieces)

def GuestRightPrintAussage : Prop :=
  ∀ (tree : GuestRightTree form), GuestRightParse tree.print tree

end Gabbro.Core.Ast.LowLevel
