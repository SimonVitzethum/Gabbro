module

public import Core.Ast.LowLevel.Guest.Syntax

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog Maschine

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
  cases tree with
  | enterGuest guest => rfl
  | entrySyscall name arguments body => rfl
  | copyFromGuest address count buffer fault => rfl
  | copyToGuest address count buffer fault => rfl
  | grantPorts portStart portEnd guest => rfl
  | grantDevice device guest => rfl
  | grantCycles guest => rfl
  | grantRegister register guest read =>
      by_cases h : read = true <;>
        simp only [h, GuestRightTree.printPieces, GuestRightTree.tokens]

theorem guestRightPrintProduces (tree : GuestRightTree form) :
    tree.production (tree.printPieces.map PrintedToken.value) := by
  rw [printValues]
  rfl

private theorem identifierEq {a b : Identifier} (h : a.val = b.val) : a = b :=
  Subtype.ext h

theorem guestRightUnique {tokens : List Token} (a b : GuestRightTree form)
    (ha : a.production tokens) (hb : b.production tokens) : a = b := by
  cases a with
  | enterGuest guest =>
      cases b with
      | enterGuest other =>
          have eq := ha.symm.trans hb
          simp only [GuestRightTree.production, GuestRightTree.tokens, List.cons.injEq,
            Token.word.injEq, and_true, true_and] at eq
          cases identifierEq eq
          rfl
      | _ =>
          have eq := ha.symm.trans hb
          simp only [GuestRightTree.production, GuestRightTree.tokens, List.cons.injEq,
            Token.word.injEq, Token.natural.injEq, and_true, true_and] at eq
  | entrySyscall name arguments body =>
      cases b with
      | entrySyscall otherName otherArguments otherBody =>
          have eq := ha.symm.trans hb
          simp only [GuestRightTree.production, GuestRightTree.tokens, List.cons.injEq,
            Token.word.injEq, and_true, true_and] at eq
          obtain ⟨hname, hargs, hbody⟩ := eq
          cases identifierEq hname
          cases identifierEq hargs
          cases identifierEq hbody
          rfl
      | _ =>
          have eq := ha.symm.trans hb
          simp only [GuestRightTree.production, GuestRightTree.tokens, List.cons.injEq,
            Token.word.injEq, Token.natural.injEq, and_true, true_and] at eq
  | copyFromGuest address count buffer fault =>
      cases b with
      | copyFromGuest otherAddress otherCount otherBuffer otherFault =>
          have eq := ha.symm.trans hb
          simp only [GuestRightTree.production, GuestRightTree.tokens, List.cons.injEq,
            Token.word.injEq, Token.natural.injEq, and_true, true_and] at eq
          obtain ⟨haddress, hcount, hbuffer, hfault⟩ := eq
          cases haddress
          cases hcount
          cases identifierEq hbuffer
          cases identifierEq hfault
          rfl
      | _ =>
          have eq := ha.symm.trans hb
          simp only [GuestRightTree.production, GuestRightTree.tokens, List.cons.injEq,
            Token.word.injEq, Token.natural.injEq, and_true, true_and] at eq
  | copyToGuest address count buffer fault =>
      cases b with
      | copyToGuest otherAddress otherCount otherBuffer otherFault =>
          have eq := ha.symm.trans hb
          simp only [GuestRightTree.production, GuestRightTree.tokens, List.cons.injEq,
            Token.word.injEq, Token.natural.injEq, and_true, true_and] at eq
          obtain ⟨haddress, hcount, hbuffer, hfault⟩ := eq
          cases haddress
          cases hcount
          cases identifierEq hbuffer
          cases identifierEq hfault
          rfl
      | _ =>
          have eq := ha.symm.trans hb
          simp only [GuestRightTree.production, GuestRightTree.tokens, List.cons.injEq,
            Token.word.injEq, Token.natural.injEq, and_true, true_and] at eq
  | grantPorts portStart portEnd guest =>
      cases b with
      | grantPorts otherStart otherEnd otherGuest =>
          have eq := ha.symm.trans hb
          simp only [GuestRightTree.production, GuestRightTree.tokens, List.cons.injEq,
            Token.word.injEq, Token.natural.injEq, and_true, true_and] at eq
          obtain ⟨hstart, hend, hguest⟩ := eq
          cases hstart
          cases hend
          cases identifierEq hguest
          rfl
      | _ =>
          have eq := ha.symm.trans hb
          simp only [GuestRightTree.production, GuestRightTree.tokens, List.cons.injEq,
            Token.word.injEq, Token.natural.injEq, and_true, true_and] at eq
  | grantDevice device guest =>
      cases b with
      | grantDevice otherDevice otherGuest =>
          have eq := ha.symm.trans hb
          simp only [GuestRightTree.production, GuestRightTree.tokens, List.cons.injEq,
            Token.word.injEq, and_true, true_and] at eq
          obtain ⟨hdevice, hguest⟩ := eq
          cases identifierEq hdevice
          cases identifierEq hguest
          rfl
      | _ =>
          have eq := ha.symm.trans hb
          simp only [GuestRightTree.production, GuestRightTree.tokens, List.cons.injEq,
            Token.word.injEq, Token.natural.injEq, and_true, true_and] at eq
  | grantCycles guest =>
      cases b with
      | grantCycles otherGuest =>
          have eq := ha.symm.trans hb
          simp only [GuestRightTree.production, GuestRightTree.tokens, List.cons.injEq,
            Token.word.injEq, and_true, true_and] at eq
          cases identifierEq eq
          rfl
      | _ =>
          have eq := ha.symm.trans hb
          simp only [GuestRightTree.production, GuestRightTree.tokens, List.cons.injEq,
            Token.word.injEq, Token.natural.injEq, and_true, true_and] at eq
  | grantRegister register guest read =>
      cases b with
      | grantRegister otherRegister otherGuest otherRead =>
          have eq := ha.symm.trans hb
          simp only [GuestRightTree.production, GuestRightTree.tokens, List.cons.injEq,
            Token.word.injEq, Token.natural.injEq, and_true, true_and] at eq
          obtain ⟨hregister, hguest, haccess⟩ := eq
          have hbool : read = otherRead := by
            cases read <;> cases otherRead <;>
              simp only [Bool.false_eq_true, reduceCtorEq, ↓reduceIte] at haccess ⊢ <;>
              cases haccess
          subst otherRegister
          subst otherRead
          have hge : guest = otherGuest := identifierEq hguest
          subst otherGuest
          rfl
      | _ =>
          have eq := ha.symm.trans hb
          simp only [GuestRightTree.production, GuestRightTree.tokens, List.cons.injEq,
            Token.word.injEq, Token.natural.injEq, and_true, true_and] at eq

def GuestRightParse {form : GuestRightForm} (text : RawText) (tree : GuestRightTree form) : Prop :=
  Text.Parse (tokenGrammar (fun tokens (t : GuestRightTree form) => t.production tokens)) text tree

def GuestRightParseAussage : Prop :=
  ∀ {form : GuestRightForm} (text : RawText) (tree : GuestRightTree form), GuestRightParse text tree ↔
    ∃ pieces, Lexed text pieces ∧ tree.production (canonicalTokens pieces)

def GuestRightPrintAussage : Prop :=
  ∀ {form : GuestRightForm} (tree : GuestRightTree form), GuestRightParse tree.print tree

end Gabbro.Core.Ast.LowLevel
