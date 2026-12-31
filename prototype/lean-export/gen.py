# writes source.gab and pattern.gab: rows with their numbers
src='''EXPRESSION|parts and signs in turn, in the order of the text
VARIABLE|a variable: its token
GLOBAL|a constant: its declaration
NUMBER|a number: its token
CODE|a letter: its number
BYTES|a text: a `CODE` for each byte
TRUE
FALSE
NOT|a part
GROUP|an expression in brackets
ARRAY|its values
REPEAT|an array of one value: the value, how often
CASE|a case of a union, its token: its values
PLACE|a variable or a constant, then steps
FIELD|a step to a field: its token
INDEX|a step to one value: an expression
RANGE|a step to a part: from, to
CALL|a function: its arguments, which are expressions or `LENT`
LENT|an argument that the function writes: a place
MADE|a record: its fields
FIELD_IS|a field of it, its token: an expression
PLUS|the signs; those from `EQUAL` on make a claim
MINUS
TIMES
OVER
REST
SHIFT_LEFT
SHIFT_RIGHT
BITS_AND
BITS_OR
BITS_XOR
EQUAL
UNEQUAL
LESS
GREATER
AT_MOST
AT_LEAST
AND
OR
INTEGER|types
BOOL
UNIT
LIST|the type of its values
NAMED|a record or a union: its declaration
LET|statements. A new variable: its name, its value, its type where it stands there
SET|a place, its new value
DO|a call that fails or writes: what gets its value, the call, what happens when it fails
RETURN|a value, or nothing
FAIL|a value
BREAK
CONTINUE
IF|a claim, a block, and a second block or nothing
WHILE|a claim, its measure, a block
FOR|a name, from, to, a block
EACH|a name, a list, a block
BLOCK|statements
BIND|what gets the value of a call. A new variable: its name
TO|a place
RETURNED|the caller
NOTHING|nobody; also: no failure, no measure
UNUSED|a name that is `_`
PASS|when a call fails, the function fails with the same
ELSE|or a block runs that does not come to its end: the name of the failure, the block
FUNCTION|declarations. Parameters, type of the value, type of the failure or `NOTHING`, measure or `NOTHING`, block
PARAMETERS
PARAMETER|its token: its type
LENT_PARAMETER|the same, and the caller gets it back
RECORD|its members
MEMBER|its token: its type
UNION|its cases
CASE_OF|its token: the types of its values
CONSTANT|its type, its value'''
out='// What the nodes of a source tree are. A name is said by its token, a declaration by its number.\n\nuse tree, tree.Words, tree.Trouble;\n\n'
for i,l in enumerate(src.split('\n')):
    n,_,c=l.partition('|')
    if c: out+='/// '+c[0].upper()+c[1:]+'.\n'
    out+=f'pub const {n}: u32 = {i};\n'
out=out.replace("/// The signs; those from `EQUAL` on make a claim.","/// The signs; those from `EQUAL` to `OR` make a claim.")
S=open('../../../source_tail.gab').read()
open('source/src/source.gab','w').write(out+S)
pat=[
('SPACED','$_',''),
('LINES','$;',''),
('NAME','«$v»',''),
('TOKEN','$v','a number as it stands'),
('DECIMAL','$n','a number'),
('UNUSED','_',''),
('GLOBAL',"_root_.Prog.«$v».$1",'a declaration that is used: the token of its module, its name'),
('DECLARED',"Prog.«$v».$1",'the same where it is declared'),
('MEMBER',"«$v'»",'a function of the group that is written'),
('TRUE','_root_.Bool.true',''),
('FALSE','_root_.Bool.false',''),
('NOT','(¬$1)',''),
('GROUP','($_)',''),
('DECIDED',"(Gab'.dec ($_))",'a claim as a value'),
('LIST_OF','[$,]',''),
('REPEAT','(_root_.List.replicate ($2).toNat ($1))',''),
('CASE','(.«$v» $_)',''),
('PLACE','$.',''),
('FIELD','.«$v»',''),
('INDEX','[$1]!',''),
('RANGE','[($1, $2)]!',''),
('MADE','($[ $1 $] : $2)',''),
('FIELDS','$,',''),
('FIELD_IS','«$v» := $1',''),
('PLUS','+','the signs, in the order of `source`'),
('MINUS','-',''),('TIMES','*',''),('OVER','/',''),('REST','%',''),('SHIFT_LEFT','<<<',''),('SHIFT_RIGHT','>>>',''),
('BITS_AND','&&&',''),('BITS_OR','|||',''),('BITS_XOR','^^^',''),('EQUAL','=',''),('UNEQUAL','≠',''),('LESS','<',''),
('GREATER','>',''),('AT_MOST','<=',''),('AT_LEAST','>=',''),('AND','∧',''),('OR','∨',''),
('INTEGER','_root_.Int','types'),
('BOOL','_root_.Bool',''),
('UNIT','_root_.Unit',''),
('LIST','(_root_.List $1)',''),
('EXCEPT','(_root_.Except $2 $1)',''),
('PRODUCT','($x)',''),
('ARROWS','($a)',''),
('TUPLE','($,)',''),
('LET','let $1 := $2','lines'),
('LET_TYPED','let $1 : $3 := $2',''),
('SET_FIELD',"($1.«set'$v» $2)",'a record with another value in a field'),
('SET_INDEX',"(Gab'.set $1 ($2) $3)",'a list with another value at a place'),
('MUST',"Gab'.must $1 $2 fun $3 =>",'a call that may fail, what happens then, the name of its value'),
('HANDLER','(fun $1 =>$>\n$2$<)',''),
('GO','.go $1',''),
('STOP','.stop $1',''),
('AGAIN','.again $1',''),
('RETURN','.ret ($,)',''),
('OK','(.ok $1)',''),
('ERROR','(.error $1)',''),
('UNIT_VALUE','()',''),
('VALUE',"v'",'the value of a call; what a call gives; the failure of a call'),
('RESULT',"r'",''),
('FAILURE',"e'",''),
('BACK',"b$n'",'what a call gives back for a place'),
('IF','let $4 := if $1 then$>\n$2$<\nelse$>\n$3$<','nothing leaves it: its variables get their values'),
('IF_NEXT',"Gab'.next (if $1 then$>\n$2$<\nelse$>\n$3$<) fun $4 =>",'something may leave it'),
('IF_OPEN','if $1 then$>\n$2$<\nelse','the first block does not come to its end; what follows is the second'),
('IF_LAST','if $1 then$>\n$2$<\nelse$>\n$3$<','no block comes to its end'),
('WHILE',"let $4 := Gab'.while $4 (fun $4 => $2) (fun $4 => Gab'.dec ($1)) fun $4 =>$>\n$3$<",''),
('LOOP',"Gab'.next (Gab'.loop $4 (fun $4 => $2) (fun $4 => Gab'.dec ($1)) fun $4 =>$>\n$3$<) fun $4 =>",''),
('FOR',"let $5 := Gab'.each ($2) ($3) $5 fun $1 $5 =>$>\n$4$<",''),
('FOR_NEXT',"Gab'.next (Gab'.eachFlow ($2) ($3) $5 fun $1 $5 =>$>\n$4$<) fun $5 =>",''),
('EACH',"let $4 := Gab'.every ($2) $4 fun $1 $4 =>$>\n$3$<",''),
('EACH_NEXT',"Gab'.next (Gab'.everyFlow ($2) $4 fun $1 $4 =>$>\n$3$<) fun $4 =>",''),
('FUNCTION',"def $1 $2 : $3 := Gab'.body ($>\n$4$<)\n\n",'declarations'),
('PARAMETER','($1 : $2)',''),
('TIE',"def $1.tie' : _root_.Nat → $2$>\n| 0 => $3\n| n' + 1 =>$>\nlet $4 := $1.tie' n'\n$5$<$<\n\n",'functions that call each other, for `n` calls inside each other'),
('TIED',"(fun $1 => Gab'.body ($>\n$2$<))",''),
('TIED_FUNCTION',"def $1 $2 : $3 := ($4.tie' (($6).toNat + 1))$7 $5\n\n",''),
('FIRST','.1',''),
('SECOND','.2',''),
('DEFAULT','default',''),
('RECORD','structure $1 where$>\n$2$<\n  deriving _root_.Inhabited, _root_.DecidableEq\n\n$3',''),
('LARGE_RECORD','structure $1 where$>\n$2$<\n  deriving _root_.Inhabited\n\n$3','one with many members, where to decide whether two are equal is much text'),
('MEMBER_OF','«$v» : $1',''),
('SETTERS','$.',''),
('SETTER',"@[reducible] def $1.«set'$v» (r' : $3) (v' : $2) : $3 := $[ r' with «$v» := v' $]\n",''),
('UNION','inductive $1 where$>\n$2$<\n  deriving _root_.Inhabited, _root_.DecidableEq\n\n',''),
('CASE_OF','| «$v» $_',''),
('CARRIED','(_ : $1)',''),
('CONSTANT','def $1 : $2 := $3\n\n',''),
('LEFT_OUT','-- `$v` is not translated; the reading stopped in line $1.\n\n',''),
('HEAD',"import Gab\n$.\n",'the first lines of a module'),
('IMPORT','import Prog.«$q»\n',''),
]
o='''// What Lean text each kind of node becomes; see `print` for the signs. Helpers and names that a program cannot have end
// with `'`, and every name stands with all that it needs in front, so that nothing in a program changes what a text means.

'''
for i,(n,p,c) in enumerate(pat):
    if c: o+='/// '+c[0].upper()+c[1:]+'.\n'
    o+=f'pub const {n}: u32 = {i};\n'
esc=lambda p:p.replace('\\','\\\\').replace('\n','\\n').replace('"','\\"')
o+=f'\npub const TEXTS: [{len(pat)}]&[]u8 = [\n'+',\n'.join('    "'+esc(p)+'"' for _,p,_ in pat)+'\n];\n'
open('pattern/src/pattern.gab','w').write(o)
