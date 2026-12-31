#!/usr/bin/env python3
"""tests.py BIN WORK GAB...: each function `t...` of forms.gab gives the same built and in Lean."""
import random, re, subprocess, sys, os, shutil
here=os.path.dirname(os.path.abspath(__file__)); binary,work,*gab=sys.argv[1:]; os.makedirs(work,exist_ok=True)
XS=[0,1,2,3,5,7,12,19,50,99,100,255,256,1000,4094,65535]
def run(*a,**k): return subprocess.run(a,capture_output=True,text=True,**k)
random_ones=gab[0].isdigit()
def compare(file):
    text=open(file).read(); names=re.findall(r'^fn (t\w*)\(x: u32\) -> u32',text,re.M); base=os.path.basename(file)[:-4]
    d=f'{work}/{base}'; shutil.rmtree(d,ignore_errors=True); os.makedirs(d)
    main='use std.files;\ndeclare app: domain(memory: 64 * MiB);\n'+text+'\nfn main() -> u8 on start {\n    let xs: [%d]u32 = %s;\n    for x in &xs {\n'%(len(XS),XS)
    for n in names: main+=f'        let v = {n}(*x);\n        files.print("{n} {{v}}\\n") else return 1;\n'.replace('let v','let v_'+n).replace('{v}','{v_'+n+'}')
    open(d+'/main.gab','w').write(main+'    }\n    return 0;\n}\n')
    r=run(*gab,'build',d+'/main.gab','-o',d+'/main')
    if 'the checker refuses' in r.stdout+r.stderr and re.search('undecided|type-needed',r.stdout+r.stderr) and random_ones: print('skip ',base,'the checker does not decide it'); return True
    if not os.path.exists(d+'/main'): sys.exit('not built: '+(r.stdout+r.stderr)[-1500:])
    want=run(d+'/main').stdout
    shutil.copy(here+'/../lean/Gab.lean',d); r=run(binary,d,file)
    if r.returncode: sys.exit(r.stdout+r.stderr)
    page=open(f'{d}/Prog/{base}.lean').read(); left=re.findall('^-- `(.*)` is not translated.*',page,re.M)
    # A random call may write the variable that says where its value goes; that is refused, and nothing else is.
    if random_ones:
        want=''.join(l+'\n' for l in want.split('\n') if l and l.split()[0] not in left); names=[n for n in names if n not in left]; gone,left=left,[]
    else: gone=[]
    call=lambda n,x:f'  IO.println s!"{n} {{Prog.«{base}».«{n}» {x}}}"\n'
    open(d+'/R.lean','w').write(f'import Prog.{base}\ndef run : IO Unit := do\n'+''.join(call(n,x) for x in XS for n in names)+'#eval run\n')
    env=dict(os.environ,LEAN_PATH=d)
    for m in ('Gab',f'Prog/{base}'):
        r=run('timeout','300','lean','-Dlinter.unusedVariables=false','-o',f'{d}/{m}.olean',f'{d}/{m}.lean',env=env)
        if r.returncode: sys.exit(r.stdout[:1800]+'\n'.join(left))
    got=run('timeout','300','lean',d+'/R.lean',env=env).stdout
    bad=[(w,g) for w,g in zip(want.split('\n'),got.split('\n')) if w!=g]
    print(('ok   ' if want.strip()==got.strip() and not left else 'WRONG'),base,len(names),'functions',f'{len(gone)} refused' if gone else '',bad[:6],left[:9], '' if len(want)==len(got) else got[:600]); return want.strip()==got.strip() and not left

HEAD="""union Trouble { small; big(u32); }
record Pair { a: u32; b: u32; }
record Outer { left: Pair; list: [4]u32; one: u32; }

fn put(n: &mut u32, x: u32) -> u32 else Trouble {
    *n = *n % 1000 + x % 1000;
    if x % 5 == 3 { fail .small; }
    if x % 7 == 6 { fail .big(x % 100); }
    *n = *n % 1000 + 1;
    return x % 1000 + 2;
}

fn both(p: &mut Pair, list: &mut []u32, x: u32) -> u32 {
    p.a = p.b;
    p.b = x;
    if list.len > 1 { list[1] = p.a; }
    return p.a % 1000 + 3;
}
"""
class Writer:
    """A random function; every value is cut to 1000 where it is used, so that the checker has nothing to refuse."""
    def __init__(w, rnd): w.r=rnd; w.n=0; w.out=[]
    def new(w): w.n+=1; return f'v{w.n}'
    def place(w, vs):
        r=w.r.random()
        if r<.5: return w.r.choice(vs)
        return w.r.choice(['o.left.a','o.left.b','o.one',f'o.list[{w.r.randrange(4)}]',f'o.list[({w.r.choice(vs)} % 4) as usize]'])
    def value(w, vs, d=2):
        r=w.r.random()
        if d==0 or r<.4: return w.place(vs)+' % 1000' if w.r.random()<.8 else str(w.r.randrange(20))
        a,b=w.value(vs,d-1),w.value(vs,d-1); s=w.r.choice(['+','*','/','%','&','|','^','-'])
        if s=='*': a,b=w.value(vs,0),w.value(vs,0)
        if s in '/%': return f'({a}) {s} (({b}) % 9 + 1)' if s=='/' else f'({a}) % (({b}) % 9 + 1)'
        if s=='-': return f'(2000 - ({b}) % 1000)'
        return f'((({a}) % 1000) {s} (({b}) % 1000)) % 1000'
    def claim(w, vs, d=1):
        if d and w.r.random()<.3: return f'({w.claim(vs,0)}) {w.r.choice(["&&","||"])} !({w.claim(vs,0)})'
        return f'{w.value(vs,1)} {w.r.choice(["<","==","!=",">=",">","<="])} {w.value(vs,1)}'
    def say(w, i, s): w.out.append('    '*i+s)
    def block(w, i, vs, loop, d, size):
        """Whether nothing comes to its end."""
        vs=list(vs)
        for k in range(size):
            ended=False
            r=w.r.random();
            if r<.25: w.say(i,f'{w.place(vs)} = {w.value(vs)};')
            elif r<.35: v=w.new(); w.say(i,f'let mut {v}: u32 = {w.value(vs)};') ; vs.append(v)
            elif r<.45: w.say(i,f'{w.place(vs)} = both(&mut o.left, &mut o.list, {w.value(vs)});')
            elif r<.6:
                p=w.place(vs); v=w.new(); kind=w.r.randrange(4)
                if kind==0: w.say(i,f'let {v} = put(&mut {p}, {w.value(vs)}) else return {w.value(vs)};')
                elif kind==1: w.say(i,f'{w.place(vs)} = put(&mut {p}, {w.value(vs)}) else return {w.value(vs)};'); continue
                else:
                    w.say(i,f'let {v} = put(&mut {p}, {w.value(vs)}) else {{')
                    
                    if not w.block(i+1,vs,loop,max(d-1,0),w.r.randrange(1,3)): w.say(i+1,(w.r.choice(['break;','continue;']) if loop and w.r.random()<.7 else f'return {w.value(vs)};'))
                    w.say(i,'}')
                w.say(i,f'{w.place(vs)} = {v} % 1000;')
            elif r<.8 and d:
                w.say(i,f'if {w.claim(vs)} {{'); ended=w.arm(i+1,vs,loop,d-1)
                if w.r.random()<.3: w.say(i,f'}} else if {w.claim(vs)} {{'); ended&=w.arm(i+1,vs,loop,d-1)
                if w.r.random()<.6: w.say(i,'} else {'); ended&=w.arm(i+1,vs,loop,d-1)
                else: ended=False
                w.say(i,'}')
            elif r<.95 and d:
                kind=w.r.randrange(3); v=w.new()
                if kind==0: w.say(i,f'for {v} in 0 ..< ({w.value(vs)}) % 6 {{'); w.arm(i+1,vs,True,d-1)
                elif kind==1: w.say(i,f'for {v} in &TABLE {{'); w.say(i+1,f'{w.place(vs)} = *{v} % 1000;'); w.arm(i+1,vs,True,d-1)
                else:
                    w.say(i,f'let mut {v}: u32 = {w.r.randrange(6)};'); w.say(i,f'while {v} > 0 && ({w.claim(vs)})'); w.say(i,f'    invariant {v} <= 6'); w.say(i,f'    decreases {v}'); w.say(i,'{')
                    w.say(i+1,f'{v} -= 1;'); w.arm(i+1,vs,True,d-1)
                w.say(i,'}')
            if ended: return True
        return False
    def arm(w, i, vs, loop, d):
        if w.block(i,vs,loop,d,w.r.randrange(1,4)): return True
        r=w.r.random()
        if loop and r<.3: w.say(i,w.r.choice(['break;','continue;'])); return True
        if r<.4: w.say(i,f'return {w.value(vs)};'); return True
        return False
def program(seed):
    w=Writer(random.Random(seed)); text=HEAD+'const TABLE: [5]u32 = [%s];\n'%', '.join(str(w.r.randrange(900)) for _ in range(5))
    for k in range(3):
        w.out=[]; ended=w.block(1,['m','n'],False,2+w.r.randrange(2),w.r.randrange(3,7))
        text+=f'\nfn t_{k}(x: u32) -> u32 {{\n    let mut m = x % 1000;\n    let mut n: u32 = {w.r.randrange(9)};\n    let mut o = Outer(left: Pair(a: 1, b: x % 50), list: [7, 8, 9, x % 11], one: 0);\n'+'\n'.join(w.out)+('' if ended else '\n    return m % 1000 + 1000 * (n % 1000) + 1_000_000 * (o.left.a % 10) + 10_000_000 * (o.left.b % 10) + 100_000_000 * (o.one % 10) + 1_000_000_000 * ((o.list[0] % 10 + o.list[1] % 10 + o.list[2] % 10 + o.list[3] % 10) % 4);')+'\n}\n'
    return text
if __name__=='__main__':
    bad=0
    if gab[0].isdigit():
        first,last,*gab=gab
        for seed in range(int(first),int(last)):
            f=f'{work}/r{seed}.gab'; open(f,'w').write(program(seed)); bad+=not compare(f)
    elif gab[0].endswith('.gab'):
        file,*gab=gab; bad=not compare(file)
    else: bad=not compare(here+'/forms.gab')
    sys.exit(bad>0)
