//! The small runtime that the emitted code calls. Written in LLVM text like all the rest;
//! no library in C, only libc entry points the machine has anyway.
use super::types::Bind;

pub fn declarations() -> &'static str {
    "
declare void @llvm.memcpy.p0.p0.i64(ptr nocapture writeonly, ptr nocapture readonly, i64, i1 immarg)
declare void @llvm.memmove.p0.p0.i64(ptr nocapture writeonly, ptr nocapture readonly, i64, i1 immarg)
declare void @llvm.memset.p0.i64(ptr nocapture writeonly, i8, i64, i1 immarg)
declare i32 @memcmp(ptr, ptr, i64)
declare i64 @strlen(ptr)
declare void @exit(i32)
declare i64 @write(i32, ptr, i64)
declare ptr @mmap(ptr, i64, i32, i32, i32, i64)
declare i32 @munmap(ptr, i64)
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
declare i32 @pthread_tryjoin_np(i64, ptr)
declare i32 @pthread_attr_init(ptr)
declare i32 @pthread_attr_setstacksize(ptr, i64)
declare i32 @pthread_attr_destroy(ptr)
declare i32 @sched_yield()
declare i32 @clock_gettime(i32, ptr)
declare i64 @getrandom(ptr, i64, i32)
%gab.slice = type { ptr, i64 }
@gab_argc = global i32 0
@gab_argv = global ptr null
"
}

const PLAIN_ALLOC_FREE: &str = r#"
declare i64 @llvm.ctlz.i64(i64, i1 immarg)
declare i32 @pthread_key_create(ptr, ptr)
declare i32 @pthread_setspecific(i32, ptr)
declare i32 @pthread_once(ptr, ptr)
@gab_freelist = thread_local(localexec) global [12 x ptr] zeroinitializer
@gab_freelist_key = global i32 0
@gab_freelist_once = global i32 0
@gab_freelist_armed = thread_local global i32 0

; A thread's cached blocks are returned when the thread ends: the first
; allocation or free on a thread arms a pthread key whose destructor walks
; the twelve class lists and unmaps every cached block, so a thread that
; ends leaves nothing mapped behind (before this, up to 32 blocks of each
; class -- about 4 MB -- stayed mapped for every thread that ever ran).
define void @gab_freelist_make_key() {
entry:
  %r = call i32 @pthread_key_create(ptr @gab_freelist_key, ptr @gab_freelist_dtor)
  ret void
}

define void @gab_freelist_dtor(ptr %v) {
entry:
  %idx_slot = alloca i64
  store i64 0, ptr %idx_slot
  br label %ohead
ohead:
  %idx = load i64, ptr %idx_slot
  %more = icmp ult i64 %idx, 12
  br i1 %more, label %obody, label %odone
obody:
  %slot = getelementptr [12 x ptr], ptr @gab_freelist, i64 0, i64 %idx
  %head = load ptr, ptr %slot
  store ptr %head, ptr %slot
  br label %ihead
ihead:
  %h = phi ptr [ %head, %obody ], [ %next, %itail ]
  %null = icmp eq ptr %h, null
  br i1 %null, label %onext, label %itail
itail:
  %total = load i64, ptr %h
  %np = getelementptr i8, ptr %h, i64 8
  %next = load ptr, ptr %np
  %u = call i32 @munmap(ptr %h, i64 %total)
  br label %ihead
onext:
  %nidx = add i64 %idx, 1
  store i64 %nidx, ptr %idx_slot
  br label %ohead
odone:
  ret void
}

define void @gab_freelist_arm() {
entry:
  %armed = load i32, ptr @gab_freelist_armed
  %is = icmp ne i32 %armed, 0
  br i1 %is, label %done, label %arm
arm:
  %o = call i32 @pthread_once(ptr @gab_freelist_once, ptr @gab_freelist_make_key)
  %k = load i32, ptr @gab_freelist_key
  %s = call i32 @pthread_setspecific(i32 %k, ptr inttoptr (i64 1 to ptr))
  store i32 1, ptr @gab_freelist_armed
  br label %done
done:
  ret void
}

; Size classes are powers of two from 32 to 65536 bytes (the header word
; plus the request, rounded up). Blocks up to the largest class are reused
; through a per-class list held in thread-local storage: a freed block keeps
; its total in the header word and its next pointer in the second word, and
; a reused block is zeroed again, so an allocation always arrives empty, as
; a fresh mapping did. The list is the allocating thread's own, so no lock
; is taken; a block freed by another thread joins that thread's list. Each
; class caches at most 32 blocks (the free path counts the list it is about
; to extend); the destructor above returns the whole cache when its thread
; ends. Larger blocks go straight to mmap and
; back to munmap.
define noalias ptr @gab_alloc(i64 %n) {
entry:
  call void @gab_freelist_arm()
  %want = add i64 %n, 16
  %total = and i64 %want, -16
  %big = icmp ugt i64 %total, 65536
  br i1 %big, label %mmapbig, label %classify
classify:
  %tm1 = sub i64 %total, 1
  %lz = call i64 @llvm.ctlz.i64(i64 %tm1, i1 false)
  %bits = sub i64 63, %lz
  %cls0 = add i64 %bits, 1
  %small = icmp slt i64 %cls0, 5
  %cls = select i1 %small, i64 5, i64 %cls0
  %size = shl i64 1, %cls
  %idx = sub i64 %cls, 5
  %slot = getelementptr [12 x ptr], ptr @gab_freelist, i64 0, i64 %idx
  %head = load ptr, ptr %slot
  %empty = icmp eq ptr %head, null
  br i1 %empty, label %miss, label %pop
pop:
  %np = getelementptr i8, ptr %head, i64 8
  %next = load ptr, ptr %np
  store ptr %next, ptr %slot
  %q = getelementptr i8, ptr %head, i64 16
  %ulen = sub i64 %size, 16
  call void @llvm.memset.p0.i64(ptr %q, i8 0, i64 %ulen, i1 false)
  ret ptr %q
miss:
  br label %mmapit
mmapbig:
  %size2 = phi i64 [ %total, %entry ]
  br label %mmapit
mmapit:
  %sz = phi i64 [ %size, %miss ], [ %size2, %mmapbig ]
  %p = call ptr @mmap(ptr null, i64 %sz, i32 3, i32 34, i32 -1, i64 0)
  %pi = ptrtoint ptr %p to i64
  %bad = icmp eq i64 %pi, -1
  br i1 %bad, label %fail, label %ok
fail:
  ret ptr null
ok:
  store i64 %sz, ptr %p
  %q2 = getelementptr i8, ptr %p, i64 16
  ret ptr %q2
}

define void @gab_free(ptr %p) {
entry:
  call void @gab_freelist_arm()
  %null = icmp eq ptr %p, null
  br i1 %null, label %done, label %go
go:
  %h = getelementptr i8, ptr %p, i64 -16
  %total = load i64, ptr %h
  %big = icmp ugt i64 %total, 65536
  br i1 %big, label %unmap, label %pushit
pushit:
  %tm1 = sub i64 %total, 1
  %lz = call i64 @llvm.ctlz.i64(i64 %tm1, i1 false)
  %bits = sub i64 63, %lz
  %idx = sub i64 %bits, 4
  %slot = getelementptr [12 x ptr], ptr @gab_freelist, i64 0, i64 %idx
  %head = load ptr, ptr %slot
  br label %walk
walk:
  %w = phi ptr [ %head, %pushit ], [ %wnext, %walknext ]
  %wc = phi i64 [ 0, %pushit ], [ %wc1, %walknext ]
  %wnull = icmp eq ptr %w, null
  br i1 %wnull, label %pushit2, label %walknext
walknext:
  %wnp = getelementptr i8, ptr %w, i64 8
  %wnext = load ptr, ptr %wnp
  %wc1 = add i64 %wc, 1
  %full = icmp sge i64 %wc1, 32
  br i1 %full, label %unmap, label %walk
pushit2:
  %np = getelementptr i8, ptr %h, i64 8
  store ptr %head, ptr %np
  store ptr %h, ptr %slot
  br label %done
unmap:
  %r = call i32 @munmap(ptr %h, i64 %total)
  br label %done
done:
  ret void
}

"#;

/// The checked allocator. The registry stands in a BSS table of its own
/// (base, total, shadow, state per block), never in the block: a wild write
/// into a block cannot rewrite the bookkeeping that would condemn it. Freed
/// blocks stay registered (quarantine: never unmapped, never
/// reused), so a second free and a use after free are visible; a shadow byte
/// per eight bytes tracks written ranges, and `@gab_heap_lo`/`@gab_heap_hi`
/// bound the heap so a stack or static place skips the walk. Past the table
/// (65536 blocks) new blocks simply go unregistered and unchecked.
const CHECKED_ALLOC_FREE: &str = r#"
@gab_heap_tab = global [65536 x { ptr, i64, ptr, i64 }] zeroinitializer
@gab_heap_count = global i64 0
@gab_heap_lock = global i32 0
@gab_heap_lo = global i64 0
@gab_heap_hi = global i64 0
@gab_pg_tag = thread_local global [2048 x i64] zeroinitializer
@gab_pg_kind = thread_local global [2048 x i64] zeroinitializer
@gab_pg_entry = thread_local global [2048 x ptr] zeroinitializer
@gab_msg_uaf = private unnamed_addr constant [16 x i8] c"use after free\0A\00"
@gab_msg_waf = private unnamed_addr constant [18 x i8] c"write after free\0A\00"
@gab_msg_dbl = private unnamed_addr constant [13 x i8] c"double free\0A\00"
@gab_msg_unw = private unnamed_addr constant [21 x i8] c"read before written\0A\00"

define noalias ptr @gab_alloc(i64 %n) {
entry:
  %w0 = add i64 %n, 15
  %want = and i64 %w0, -16
  %is0 = icmp eq i64 %want, 0
  %tot = select i1 %is0, i64 16, i64 %want
  %p = call ptr @mmap(ptr null, i64 %tot, i32 3, i32 34, i32 -1, i64 0)
  %pi = ptrtoint ptr %p to i64
  %bad = icmp eq i64 %pi, -1
  br i1 %bad, label %fail, label %ok
fail:
  ret ptr null
ok:
  %sn = add i64 %tot, 7
  %sb = udiv i64 %sn, 8
  %sbytes = add i64 %sb, 16
  %sm = call ptr @mmap(ptr null, i64 %sbytes, i32 3, i32 34, i32 -1, i64 0)
  call void @gab_lock(ptr @gab_heap_lock)
  %idx = load i64, ptr @gab_heap_count
  %full = icmp uge i64 %idx, 65536
  br i1 %full, label %bounds, label %store
store:
  %e = getelementptr [65536 x { ptr, i64, ptr, i64 }], ptr @gab_heap_tab, i64 0, i64 %idx
  store ptr %p, ptr %e
  %e8 = getelementptr i8, ptr %e, i64 8
  store i64 %tot, ptr %e8
  %e16 = getelementptr i8, ptr %e, i64 16
  store ptr %sm, ptr %e16
  %e24 = getelementptr i8, ptr %e, i64 24
  store i64 0, ptr %e24
  %idx1 = add i64 %idx, 1
  store i64 %idx1, ptr @gab_heap_count
  br label %bounds
bounds:
  %lo = load i64, ptr @gab_heap_lo
  %loz = icmp eq i64 %lo, 0
  %nlo = select i1 %loz, i64 %pi, i64 %lo
  %lo2 = call i64 @llvm.smin.i64(i64 %nlo, i64 %pi)
  store i64 %lo2, ptr @gab_heap_lo
  %end = add i64 %pi, %tot
  %hi = load i64, ptr @gab_heap_hi
  %nhi = call i64 @llvm.smax.i64(i64 %hi, i64 %end)
  store i64 %nhi, ptr @gab_heap_hi
  call void @gab_unlock(ptr @gab_heap_lock)
  call void @llvm.memset.p0.i64(ptr %sm, i8 -1, i64 %sb, i1 false)
  ret ptr %p
}

define ptr @gab_shadow_find(ptr %p) {
entry:
  call void @gab_lock(ptr @gab_heap_lock)
  %cnt = load i64, ptr @gab_heap_count
  %pin = ptrtoint ptr %p to i64
  br label %loop
loop:
  %i = phi i64 [ 0, %entry ], [ %inext, %next ]
  %more = icmp ult i64 %i, %cnt
  br i1 %more, label %check, label %miss
check:
  %e = getelementptr [65536 x { ptr, i64, ptr, i64 }], ptr @gab_heap_tab, i64 0, i64 %i
  %base = load ptr, ptr %e
  %bi = ptrtoint ptr %base to i64
  %e8 = getelementptr i8, ptr %e, i64 8
  %tot = load i64, ptr %e8
  %end = add i64 %bi, %tot
  %ge = icmp uge i64 %pin, %bi
  %lt = icmp ult i64 %pin, %end
  %in = and i1 %ge, %lt
  br i1 %in, label %hit, label %next
next:
  %inext = add i64 %i, 1
  br label %loop
hit:
  call void @gab_unlock(ptr @gab_heap_lock)
  ret ptr %e
miss:
  call void @gab_unlock(ptr @gab_heap_lock)
  ret ptr null
}

define void @gab_shadow_check(ptr %p, i64 %len) {
entry:
  %z = icmp eq i64 %len, 0
  br i1 %z, label %done, label %range
range:
  %pin = ptrtoint ptr %p to i64
  %lo = load i64, ptr @gab_heap_lo
  %hi = load i64, ptr @gab_heap_hi
  %lo0 = icmp eq i64 %lo, 0
  %below = icmp ult i64 %pin, %lo
  %above = icmp uge i64 %pin, %hi
  %out = or i1 %below, %above
  %skip = or i1 %lo0, %out
  br i1 %skip, label %done, label %go
go:
  %pg = udiv i64 %pin, 4096
  %slot = and i64 %pg, 2047
  %tagp = getelementptr [2048 x i64], ptr @gab_pg_tag, i64 0, i64 %slot
  %tag = load i64, ptr %tagp
  %want = add i64 %pg, 1
  %hit = icmp eq i64 %tag, %want
  br i1 %hit, label %cached, label %slow
cached:
  %kindp = getelementptr [2048 x i64], ptr @gab_pg_kind, i64 0, i64 %slot
  %kind = load i64, ptr %kindp
  %isheap = icmp eq i64 %kind, 2
  br i1 %isheap, label %useentry, label %done
useentry:
  %entp = getelementptr [2048 x ptr], ptr @gab_pg_entry, i64 0, i64 %slot
  %ec = load ptr, ptr %entp
  br label %stchk
slow:
  %e2 = call ptr @gab_shadow_find(ptr %p)
  %null2 = icmp eq ptr %e2, null
  %kind2 = select i1 %null2, i64 1, i64 2
  store i64 %want, ptr %tagp
  %kindp2 = getelementptr [2048 x i64], ptr @gab_pg_kind, i64 0, i64 %slot
  store i64 %kind2, ptr %kindp2
  %entp2 = getelementptr [2048 x ptr], ptr @gab_pg_entry, i64 0, i64 %slot
  store ptr %e2, ptr %entp2
  br label %stchk
stchk:
  %e = phi ptr [ %ec, %useentry ], [ %e2, %slow ]
  %null = icmp eq ptr %e, null
  br i1 %null, label %done, label %stchk2
stchk2:
  %e24 = getelementptr i8, ptr %e, i64 24
  %state = load i64, ptr %e24
  %freed = icmp ne i64 %state, 0
  br i1 %freed, label %uaf, label %bits
uaf:
  call void @gab_trap(ptr @gab_msg_uaf)
  unreachable
bits:
  %base = load ptr, ptr %e
  %bi = ptrtoint ptr %base to i64
  %off = sub i64 %pin, %bi
  %e16 = getelementptr i8, ptr %e, i64 16
  %shadow = load ptr, ptr %e16
  %w0 = udiv i64 %off, 8
  %wlast = add i64 %off, %len
  %lastbyte = sub i64 %wlast, 1
  %wb = udiv i64 %lastbyte, 8
  br label %loop
loop:
  %w = phi i64 [ %w0, %bits ], [ %wn, %nxt ]
  %more = icmp ule i64 %w, %wb
  br i1 %more, label %step, label %done
step:
  %wp = getelementptr i8, ptr %shadow, i64 %w
  %word = load i64, ptr %wp
  %isfirst = icmp eq i64 %w, %w0
  %r0 = urem i64 %off, 8
  %mfirst = shl i64 -1, %r0
  %r1 = urem i64 %lastbyte, 8
  %m1p = add i64 %r1, 1
  %mlast = shl i64 1, %m1p
  %mlast2 = sub i64 %mlast, 1
  %mA = select i1 %isfirst, i64 %mfirst, i64 -1
  %islast = icmp eq i64 %w, %wb
  %mB = select i1 %islast, i64 %mlast2, i64 -1
  %mask = and i64 %mA, %mB
  %have = and i64 %word, %mask
  %bad = icmp ne i64 %have, %mask
  br i1 %bad, label %unw, label %nxt
unw:
  call void @gab_trap(ptr @gab_msg_unw)
  unreachable
nxt:
  %wn = add i64 %w, 1
  br label %loop
done:
  ret void
}

define void @gab_shadow_write(ptr %p, i64 %len) {
entry:
  %z = icmp eq i64 %len, 0
  br i1 %z, label %done, label %range
range:
  %pin = ptrtoint ptr %p to i64
  %lo = load i64, ptr @gab_heap_lo
  %hi = load i64, ptr @gab_heap_hi
  %lo0 = icmp eq i64 %lo, 0
  %below = icmp ult i64 %pin, %lo
  %above = icmp uge i64 %pin, %hi
  %out = or i1 %below, %above
  %skip = or i1 %lo0, %out
  br i1 %skip, label %done, label %go
go:
  %pg = udiv i64 %pin, 4096
  %slot = and i64 %pg, 2047
  %tagp = getelementptr [2048 x i64], ptr @gab_pg_tag, i64 0, i64 %slot
  %tag = load i64, ptr %tagp
  %want = add i64 %pg, 1
  %hit = icmp eq i64 %tag, %want
  br i1 %hit, label %cached, label %slow
cached:
  %kindp = getelementptr [2048 x i64], ptr @gab_pg_kind, i64 0, i64 %slot
  %kind = load i64, ptr %kindp
  %isheap = icmp eq i64 %kind, 2
  br i1 %isheap, label %useentry, label %done
useentry:
  %entp = getelementptr [2048 x ptr], ptr @gab_pg_entry, i64 0, i64 %slot
  %ec = load ptr, ptr %entp
  br label %stchk
slow:
  %e2 = call ptr @gab_shadow_find(ptr %p)
  %null2 = icmp eq ptr %e2, null
  %kind2 = select i1 %null2, i64 1, i64 2
  store i64 %want, ptr %tagp
  %kindp2 = getelementptr [2048 x i64], ptr @gab_pg_kind, i64 0, i64 %slot
  store i64 %kind2, ptr %kindp2
  %entp2 = getelementptr [2048 x ptr], ptr @gab_pg_entry, i64 0, i64 %slot
  store ptr %e2, ptr %entp2
  br label %stchk
stchk:
  %e = phi ptr [ %ec, %useentry ], [ %e2, %slow ]
  %null = icmp eq ptr %e, null
  br i1 %null, label %done, label %stchk2
stchk2:
  %e24 = getelementptr i8, ptr %e, i64 24
  %state = load i64, ptr %e24
  %freed = icmp ne i64 %state, 0
  br i1 %freed, label %waf, label %bits
waf:
  call void @gab_trap(ptr @gab_msg_waf)
  unreachable
bits:
  %base = load ptr, ptr %e
  %bi = ptrtoint ptr %base to i64
  %off = sub i64 %pin, %bi
  %e16 = getelementptr i8, ptr %e, i64 16
  %shadow = load ptr, ptr %e16
  %w0 = udiv i64 %off, 8
  %wlast = add i64 %off, %len
  %lastbyte = sub i64 %wlast, 1
  %wb = udiv i64 %lastbyte, 8
  br label %loop
loop:
  %w = phi i64 [ %w0, %bits ], [ %wn, %nxt ]
  %more = icmp ule i64 %w, %wb
  br i1 %more, label %step, label %done
step:
  %wp = getelementptr i8, ptr %shadow, i64 %w
  %word = load i64, ptr %wp
  %isfirst = icmp eq i64 %w, %w0
  %r0 = urem i64 %off, 8
  %mfirst = shl i64 -1, %r0
  %r1 = urem i64 %lastbyte, 8
  %m1p = add i64 %r1, 1
  %mlast = shl i64 1, %m1p
  %mlast2 = sub i64 %mlast, 1
  %mA = select i1 %isfirst, i64 %mfirst, i64 -1
  %islast = icmp eq i64 %w, %wb
  %mB = select i1 %islast, i64 %mlast2, i64 -1
  %mask = and i64 %mA, %mB
  %new = or i64 %word, %mask
  store i64 %new, ptr %wp
  br label %nxt
nxt:
  %wn = add i64 %w, 1
  br label %loop
done:
  ret void
}

define void @gab_shadow_clear(ptr %p, i64 %len) {
entry:
  %z = icmp eq i64 %len, 0
  br i1 %z, label %done, label %go
go:
  %e = call ptr @gab_shadow_find(ptr %p)
  %null = icmp eq ptr %e, null
  br i1 %null, label %done, label %bits
bits:
  %base = load ptr, ptr %e
  %bi = ptrtoint ptr %base to i64
  %pin = ptrtoint ptr %p to i64
  %off = sub i64 %pin, %bi
  %e16 = getelementptr i8, ptr %e, i64 16
  %shadow = load ptr, ptr %e16
  %w0 = udiv i64 %off, 8
  %wlast = add i64 %off, %len
  %lastbyte = sub i64 %wlast, 1
  %wb = udiv i64 %lastbyte, 8
  br label %loop
loop:
  %w = phi i64 [ %w0, %bits ], [ %wn, %nxt ]
  %more = icmp ule i64 %w, %wb
  br i1 %more, label %step, label %done
step:
  %wp = getelementptr i8, ptr %shadow, i64 %w
  %word = load i64, ptr %wp
  %isfirst = icmp eq i64 %w, %w0
  %r0 = urem i64 %off, 8
  %mfirst = shl i64 -1, %r0
  %r1 = urem i64 %lastbyte, 8
  %m1p = add i64 %r1, 1
  %mlast = shl i64 1, %m1p
  %mlast2 = sub i64 %mlast, 1
  %mA = select i1 %isfirst, i64 %mfirst, i64 -1
  %islast = icmp eq i64 %w, %wb
  %mB = select i1 %islast, i64 %mlast2, i64 -1
  %mask = and i64 %mA, %mB
  %keep = xor i64 %mask, -1
  %new = and i64 %word, %keep
  store i64 %new, ptr %wp
  br label %nxt
nxt:
  %wn = add i64 %w, 1
  br label %loop
done:
  ret void
}

define void @gab_free(ptr %p) {
entry:
  %null = icmp eq ptr %p, null
  br i1 %null, label %done, label %go
go:
  %e = call ptr @gab_shadow_find(ptr %p)
  %nulle = icmp eq ptr %e, null
  br i1 %nulle, label %done, label %chk
chk:
  %base = load ptr, ptr %e
  %same = icmp eq ptr %p, %base
  br i1 %same, label %mark, label %done
mark:
  %e24 = getelementptr i8, ptr %e, i64 24
  %state = load i64, ptr %e24
  %was = icmp ne i64 %state, 0
  br i1 %was, label %dbl, label %markdone
dbl:
  call void @gab_trap(ptr @gab_msg_dbl)
  unreachable
markdone:
  call void @gab_lock(ptr @gab_heap_lock)
  store i64 1, ptr %e24
  call void @gab_unlock(ptr @gab_heap_lock)
  br label %done
done:
  ret void
}

declare i64 @llvm.smin.i64(i64, i64)
declare i64 @llvm.smax.i64(i64, i64)
declare void @llvm.x86.sse2.pause()

"#;

pub fn host_text() -> String {
    host_text_checked(false)
}

pub fn host_text_checked(check: bool) -> String {
    let mut s = String::from("
declare i64 @syscall(i64, ...)
declare ptr @__errno_location()
declare i64 @pthread_self()
declare i32 @pthread_getattr_np(i64, ptr)
declare i32 @pthread_attr_getstack(ptr, ptr, ptr)
declare ptr @getenv(ptr)
declare i32 @strcmp(ptr, ptr)
@gab_stack_report = global i32 0
@gab_rptflag = private unnamed_addr constant [15 x i8] c\"--stack-report\\00\"
@gab_rpt1 = private unnamed_addr constant [13 x i8] c\"stack-report \"
@gab_rpt2 = private unnamed_addr constant [6 x i8] c\" need=\"
@gab_rpt3 = private unnamed_addr constant [7 x i8] c\" stack=\"
@gab_rpt4 = private unnamed_addr constant [9 x i8] c\" deepest=\"
@gab_rpt5 = private unnamed_addr constant [1 x i8] c\"\\0A\"

define void @gab_trap(ptr %msg) #1 {
entry:
  %n = call i64 @strlen(ptr %msg)
  %w = call i64 @write(i32 2, ptr %msg, i64 %n)
  call void @exit(i32 1)
  unreachable
}

@gab_chan_tab = global [8192 x { ptr, ptr, i32 }] zeroinitializer

; `channel.send` hands the value over and does not wait: the message goes to
; the channel's queue (a linked list of nodes under its lock word) and the
; sender returns. The receiver is outside the program, so nothing here waits.
define void @gab_chan_send(i64 %id, ptr %val, i64 %size) {
entry:
  %tot = add i64 %size, 16
  %node = call ptr @gab_alloc(i64 %tot)
  store i64 %size, ptr %node
  %nxtp = getelementptr i8, ptr %node, i64 8
  store ptr null, ptr %nxtp
  %data = getelementptr i8, ptr %node, i64 16
  call void @llvm.memcpy.p0.p0.i64(ptr %data, ptr %val, i64 %size, i1 false)
  %q = getelementptr [8192 x { ptr, ptr, i32 }], ptr @gab_chan_tab, i64 0, i64 %id
  %lockp = getelementptr i8, ptr %q, i64 16
  call void @gab_lock(ptr %lockp)
  %tailp0 = getelementptr i8, ptr %q, i64 8
  %tail = load ptr, ptr %tailp0
  %tailnull = icmp eq ptr %tail, null
  br i1 %tailnull, label %first, label %append
first:
  store ptr %node, ptr %q
  br label %settail
append:
  %tp = getelementptr i8, ptr %tail, i64 8
  store ptr %node, ptr %tp
  br label %settail
settail:
  %tailp = getelementptr i8, ptr %q, i64 8
  store ptr %node, ptr %tailp
  call void @gab_unlock(ptr %lockp)
  ret void
}
");
    s.push_str(if check { CHECKED_ALLOC_FREE } else { PLAIN_ALLOC_FREE });
    s.push_str("
; Locks spin briefly on their own word, then sleep on it (futex, syscall 202
; on x86-64 Linux: WAIT_PRIVATE is op 128, WAKE_PRIVATE is op 129). The word
; holds 0 (free), 1 (held) or 2 (held, with a waiter asleep or about to
; sleep): the holder wakes the waiters only from state 2, so the
; uncontended path never enters the kernel.
define void @gab_lock(ptr %w) {
entry:
  br label %try
try:
  %r = cmpxchg ptr %w, i32 0, i32 1 acquire monotonic
  %ok = extractvalue { i32, i1 } %r, 1
  br i1 %ok, label %done, label %spininit
spininit:
  br label %spin
spin:
  %k = phi i32 [ 0, %spininit ], [ %k1, %dospin ]
  %k1 = add i32 %k, 1
  %cur = load atomic i32, ptr %w monotonic, align 4
  %free = icmp eq i32 %cur, 0
  br i1 %free, label %try, label %notfree
notfree:
  %more = icmp ult i32 %k1, 2000
  br i1 %more, label %dospin, label %slow
dospin:
  call void @llvm.x86.sse2.pause()
  br label %spin
slow:
  %r2 = cmpxchg ptr %w, i32 1, i32 2 acquire monotonic
  %ok2 = extractvalue { i32, i1 } %r2, 1
  br i1 %ok2, label %waitl, label %slowcheck
slowcheck:
  %cur2 = load atomic i32, ptr %w monotonic, align 4
  %is2 = icmp eq i32 %cur2, 2
  br i1 %is2, label %waitl, label %try
waitl:
  %s = call i64 @syscall(i64 202, ptr %w, i32 128, i32 2, ptr null, ptr null, i64 0)
  br label %try
done:
  ret void
}

define void @gab_unlock(ptr %w) {
entry:
  %old = atomicrmw xchg ptr %w, i32 0 release
  %wake = icmp eq i32 %old, 2
  br i1 %wake, label %dowake, label %done
dowake:
  %s = call i64 @syscall(i64 202, ptr %w, i32 129, i32 2147483647, ptr null, ptr null, i64 0)
  br label %done
done:
  ret void
}

; Sleeps while the word at %w matches %expected under %mask, until %deadline
; (nanoseconds, CLOCK_MONOTONIC). Returns 0 when the word changed, 1 at the deadline.
define i32 @gab_futex_wait(ptr %w, i32 %expected, i32 %mask, i64 %deadline) {
entry:
  br label %loop
loop:
  %cur = load atomic i32, ptr %w monotonic, align 4
  %a = and i32 %cur, %mask
  %b = and i32 %expected, %mask
  %same = icmp eq i32 %a, %b
  br i1 %same, label %checktime, label %changed
changed:
  ret i32 0
checktime:
  %now = call i64 @gab_clock_ns()
  %late = icmp sge i64 %now, %deadline
  br i1 %late, label %timedout, label %waitl
timedout:
  ret i32 1
waitl:
  %ts = alloca { i64, i64 }
  %rem = sub i64 %deadline, %now
  %sec = udiv i64 %rem, 1000000000
  %ns = urem i64 %rem, 1000000000
  store i64 %sec, ptr %ts
  %nsp = getelementptr { i64, i64 }, ptr %ts, i64 0, i32 1
  store i64 %ns, ptr %nsp
  %s = call i64 @syscall(i64 202, ptr %w, i32 128, i32 %cur, ptr %ts, ptr null, i64 0)
  br label %loop
}

define void @gab_futex_wake(ptr %w, i64 %count) {
entry:
  %s = call i64 @syscall(i64 202, ptr %w, i32 129, i64 %count, ptr null, ptr null, i64 0)
  ret void
}

define void @gab_write_all(i32 %fd, ptr %p, i64 %len) {
entry:
  br label %loop
loop:
  %curp = phi ptr [ %p, %entry ], [ %nextp, %step ]
  %left = phi i64 [ %len, %entry ], [ %nextlen, %step ]
  %done = icmp eq i64 %left, 0
  br i1 %done, label %out, label %step
step:
  %w = call i64 @write(i32 %fd, ptr %curp, i64 %left)
  %neg = icmp slt i64 %w, 0
  %zero = icmp eq i64 %w, 0
  %bad = or i1 %neg, %zero
  %nextp = getelementptr i8, ptr %curp, i64 %w
  %nextlen = sub i64 %left, %w
  br i1 %bad, label %out, label %loop
out:
  ret void
}

define i64 @gab_clock_ns() {
entry:
  %ts = alloca { i64, i64 }
  %r = call i32 @clock_gettime(i32 1, ptr %ts)
  %sec = load i64, ptr %ts
  %sptr = getelementptr { i64, i64 }, ptr %ts, i64 0, i32 1
  %nsec = load i64, ptr %sptr
  %m = mul i64 %sec, 1000000000
  %t = add i64 %m, %nsec
  ret i64 %t
}

define i64 @gab_random(ptr %p, i64 %n) {
entry:
  br label %loop
loop:
  %cur = phi ptr [ %p, %entry ], [ %next, %step ]
  %left = phi i64 [ %n, %entry ], [ %left2, %step ]
  %done = icmp sle i64 %left, 0
  br i1 %done, label %out, label %step
step:
  %r = call i64 @getrandom(ptr %cur, i64 %left, i32 0)
  %ok = icmp sgt i64 %r, 0
  %adv = select i1 %ok, i64 %r, i64 0
  %next = getelementptr i8, ptr %cur, i64 %adv
  %left2 = sub i64 %left, %adv
  br label %loop
out:
  %filled = sub i64 %n, %left
  ret i64 %filled
}

define %gab.slice @gab_argv_at(i64 %i) {
entry:
  %argc = load i32, ptr @gab_argc
  %ac = sext i32 %argc to i64
  %ge = icmp sge i64 %i, %ac
  %lt = icmp slt i64 %i, 0
  %bad = or i1 %ge, %lt
  br i1 %bad, label %none, label %some
none:
  %z = insertvalue %gab.slice undef, ptr null, 0
  %zz = insertvalue %gab.slice %z, i64 0, 1
  ret %gab.slice %zz
some:
  %argv = load ptr, ptr @gab_argv
  %slot = getelementptr ptr, ptr %argv, i64 %i
  %s = load ptr, ptr %slot
  %len = call i64 @strlen(ptr %s)
  %one = insertvalue %gab.slice undef, ptr %s, 0
  %two = insertvalue %gab.slice %one, i64 %len, 1
  ret %gab.slice %two
}

define ptr @gab_dummy_opaque() {
entry:
  %p = call ptr @gab_alloc(i64 8)
  ret ptr %p
}

declare i32 @pthread_mutex_lock(ptr)
declare i32 @pthread_mutex_unlock(ptr)
declare i32 @pthread_cond_broadcast(ptr)
declare i32 @pthread_cond_timedwait(ptr, ptr, ptr)

; The CPU way runs one thread per lane and lanes meet at barriers: a lane may pass a
; barrier only when every lane that has not finished has arrived at it, so what a
; segment writes is there for every lane behind the barrier (and lanes that finished
; before it are out). This is the segment interleaving the sequential dispatch lacked:
; running whole lanes one after another reads group memory before later lanes wrote it.
@gab_sched_mutex = global [64 x i8] zeroinitializer, align 8
@gab_sched_cond = global [64 x i8] zeroinitializer, align 8
@gab_sched_active = global i64 0
@gab_sched_arrived = global i64 0
@gab_sched_gen = global i64 0
@gab_sched_msg = private unnamed_addr constant [23 x i8] c\"lane barrier deadlock\\0A\\00\"

define void @gab_lane_begin(i64 %n) {
entry:
  %l = call i32 @pthread_mutex_lock(ptr @gab_sched_mutex)
  store i64 %n, ptr @gab_sched_active
  store i64 0, ptr @gab_sched_arrived
  store i64 0, ptr @gab_sched_gen
  %u = call i32 @pthread_mutex_unlock(ptr @gab_sched_mutex)
  ret void
}

define void @gab_lane_finish() {
entry:
  %l = call i32 @pthread_mutex_lock(ptr @gab_sched_mutex)
  %a = load i64, ptr @gab_sched_active
  %na = sub i64 %a, 1
  store i64 %na, ptr @gab_sched_active
  %sid = load i64, ptr @gab_lane_subid
  %sidneg = icmp slt i64 %sid, 0
  %sidbig = icmp ugt i64 %sid, 4095
  %sidbad = or i1 %sidneg, %sidbig
  br i1 %sidbad, label %subdone, label %subfin
subfin:
  %sacp = getelementptr [4096 x i64], ptr @gab_sub_active, i64 0, i64 %sid
  %sa = load i64, ptr %sacp
  %sna = sub i64 %sa, 1
  store i64 %sna, ptr %sacp
  %saop = getelementptr [4096 x i64], ptr @gab_sub_arrived, i64 0, i64 %sid
  %sarr = load i64, ptr %saop
  %sopen = icmp eq i64 %sarr, %sna
  %shas = icmp sgt i64 %sna, 0
  %sdo = and i1 %sopen, %shas
  br i1 %sdo, label %subrel, label %subdone
subrel:
  store i64 0, ptr %saop
  %sgnp = getelementptr [4096 x i64], ptr @gab_sub_gen, i64 0, i64 %sid
  %sg = load i64, ptr %sgnp
  %sng = add i64 %sg, 1
  store i64 %sng, ptr %sgnp
  %sb = call i32 @pthread_cond_broadcast(ptr @gab_sched_cond)
  br label %subdone
subdone:
  %arr = load i64, ptr @gab_sched_arrived
  %open = icmp eq i64 %arr, %na
  %has = icmp sgt i64 %na, 0
  %do = and i1 %open, %has
  br i1 %do, label %release, label %done
release:
  store i64 0, ptr @gab_sched_arrived
  %g = load i64, ptr @gab_sched_gen
  %ng = add i64 %g, 1
  store i64 %ng, ptr @gab_sched_gen
  %b = call i32 @pthread_cond_broadcast(ptr @gab_sched_cond)
  br label %done
done:
  %u = call i32 @pthread_mutex_unlock(ptr @gab_sched_mutex)
  ret void
}

define void @gab_lane_barrier() {
entry:
  %ts = alloca { i64, i64 }
  %l = call i32 @pthread_mutex_lock(ptr @gab_sched_mutex)
  %act0 = load i64, ptr @gab_sched_active
  %none = icmp eq i64 %act0, 0
  br i1 %none, label %done, label %arrive
arrive:
  %my = load i64, ptr @gab_sched_gen
  %arr0 = load i64, ptr @gab_sched_arrived
  %arr = add i64 %arr0, 1
  store i64 %arr, ptr @gab_sched_arrived
  %act = load i64, ptr @gab_sched_active
  %last = icmp eq i64 %arr, %act
  br i1 %last, label %release, label %wait
release:
  store i64 0, ptr @gab_sched_arrived
  %ng = add i64 %my, 1
  store i64 %ng, ptr @gab_sched_gen
  %b = call i32 @pthread_cond_broadcast(ptr @gab_sched_cond)
  br label %done
wait:
  %g = load i64, ptr @gab_sched_gen
  %same = icmp eq i64 %g, %my
  br i1 %same, label %timed, label %done
timed:
  %r = call i32 @clock_gettime(i32 0, ptr %ts)
  %sec = load i64, ptr %ts
  %sec30 = add i64 %sec, 30
  store i64 %sec30, ptr %ts
  %w = call i32 @pthread_cond_timedwait(ptr @gab_sched_cond, ptr @gab_sched_mutex, ptr %ts)
  %g2 = load i64, ptr @gab_sched_gen
  %same2 = icmp eq i64 %g2, %my
  br i1 %same2, label %checkrc, label %done
checkrc:
  %bad = icmp ne i32 %w, 0
  br i1 %bad, label %dead, label %wait
dead:
  %wr = call i64 @write(i32 2, ptr @gab_sched_msg, i64 22)
  call void @exit(i32 3)
  unreachable
done:
  %u = call i32 @pthread_mutex_unlock(ptr @gab_sched_mutex)
  ret void
}

; Subgroup barriers on the CPU way: per-subgroup arrived/active/gen counters
; under the same scheduler mutex/cond as the grid-wide barrier. A lane that
; finishes leaves its subgroup's active count (gab_lane_finish), so a barrier
; the survivors reach still opens.
@gab_sub_arrived = global [4096 x i64] zeroinitializer
@gab_sub_active = global [4096 x i64] zeroinitializer
@gab_sub_gen = global [4096 x i64] zeroinitializer
@gab_lane_subid = thread_local global i64 -1

define void @gab_subgroup_begin(i64 %total, i64 %subsize) {
entry:
  %l = call i32 @pthread_mutex_lock(ptr @gab_sched_mutex)
  %sz = icmp sgt i64 %subsize, 0
  %ss = select i1 %sz, i64 %subsize, i64 32
  %ns0 = add i64 %total, %ss
  %ns1 = sub i64 %ns0, 1
  %ns = sdiv i64 %ns1, %ss
  %cap = icmp ugt i64 %ns, 4096
  %n = select i1 %cap, i64 4096, i64 %ns
  %i_slot = alloca i64
  store i64 0, ptr %i_slot
  br label %head
head:
  %i = load i64, ptr %i_slot
  %more = icmp ult i64 %i, %n
  br i1 %more, label %body, label %done
body:
  %ao = getelementptr [4096 x i64], ptr @gab_sub_arrived, i64 0, i64 %i
  store i64 0, ptr %ao
  %ac = getelementptr [4096 x i64], ptr @gab_sub_active, i64 0, i64 %i
  %base = mul i64 %i, %ss
  %rem = sub i64 %total, %base
  %neg = icmp slt i64 %rem, 0
  %over = icmp sgt i64 %rem, %ss
  %act = select i1 %neg, i64 0, i64 %rem
  %act2 = select i1 %over, i64 %ss, i64 %act
  store i64 %act2, ptr %ac
  %gn = getelementptr [4096 x i64], ptr @gab_sub_gen, i64 0, i64 %i
  store i64 0, ptr %gn
  %in = add i64 %i, 1
  store i64 %in, ptr %i_slot
  br label %head
done:
  %u = call i32 @pthread_mutex_unlock(ptr @gab_sched_mutex)
  ret void
}

define void @gab_subgroup_barrier(i64 %id) {
entry:
  %ts = alloca { i64, i64 }
  %l = call i32 @pthread_mutex_lock(ptr @gab_sched_mutex)
  %badid = icmp ugt i64 %id, 4095
  br i1 %badid, label %dead, label %arrive
arrive:
  %gnp = getelementptr [4096 x i64], ptr @gab_sub_gen, i64 0, i64 %id
  %my = load i64, ptr %gnp
  %aop = getelementptr [4096 x i64], ptr @gab_sub_arrived, i64 0, i64 %id
  %arr0 = load i64, ptr %aop
  %arr = add i64 %arr0, 1
  store i64 %arr, ptr %aop
  %acp = getelementptr [4096 x i64], ptr @gab_sub_active, i64 0, i64 %id
  %act = load i64, ptr %acp
  %last = icmp eq i64 %arr, %act
  %none = icmp eq i64 %act, 0
  %go = or i1 %last, %none
  br i1 %go, label %release, label %wait
release:
  store i64 0, ptr %aop
  %ng = add i64 %my, 1
  store i64 %ng, ptr %gnp
  %b = call i32 @pthread_cond_broadcast(ptr @gab_sched_cond)
  br label %done
wait:
  %g = load i64, ptr %gnp
  %same = icmp eq i64 %g, %my
  br i1 %same, label %timed, label %done
timed:
  %r = call i32 @clock_gettime(i32 0, ptr %ts)
  %sec = load i64, ptr %ts
  %sec30 = add i64 %sec, 30
  store i64 %sec30, ptr %ts
  %w = call i32 @pthread_cond_timedwait(ptr @gab_sched_cond, ptr @gab_sched_mutex, ptr %ts)
  %g2 = load i64, ptr %gnp
  %same2 = icmp eq i64 %g2, %my
  br i1 %same2, label %checkrc, label %done
checkrc:
  %bad = icmp ne i32 %w, 0
  br i1 %bad, label %dead, label %wait
dead:
  %wr = call i64 @write(i32 2, ptr @gab_sched_msg, i64 22)
  call void @exit(i32 3)
  unreachable
done:
  %u = call i32 @pthread_mutex_unlock(ptr @gab_sched_mutex)
  ret void
}

; --- The hosted side added for `gab build`: arguments, environment, and stacks. ---
; The stack table (start routine, computed need, name) and its length are written
; by the driver as globals before this text; every host binary has them.
; STACK_OVERHEAD bytes on top of a computed need pay for what the checker does
; not count: this trampoline, pthread start-up, and the libc frames a call of
; the system walks through.

define i64 @gab_arg_count() {
entry:
  %c = load i32, ptr @gab_argc
  %v = sext i32 %c to i64
  ret i64 %v
}

define %gab.slice @gab_env(ptr %name, i64 %n) {
entry:
  %buf = call ptr @gab_alloc(i64 %n)
  %one = add i64 %n, 1
  %b2 = getelementptr i8, ptr %buf, i64 %n
  store i8 0, ptr %b2
  call void @llvm.memcpy.p0.p0.i64(ptr %buf, ptr %name, i64 %n, i1 false)
  %v = call ptr @getenv(ptr %buf)
  %isnull = icmp eq ptr %v, null
  br i1 %isnull, label %none, label %some
none:
  %z = insertvalue %gab.slice undef, ptr null, 0
  %zz = insertvalue %gab.slice %z, i64 0, 1
  ret %gab.slice %zz
some:
  %len = call i64 @strlen(ptr %v)
  %one2 = insertvalue %gab.slice undef, ptr %v, 0
  %two = insertvalue %gab.slice %one2, i64 %len, 1
  ret %gab.slice %two
}

define void @gab_print_u64(i64 %v) {
entry:
  %buf = alloca i8, i64 32
  %end = getelementptr i8, ptr %buf, i64 32
  br label %loop
loop:
  %pos = phi ptr [ %end, %entry ], [ %p1, %loop ]
  %x = phi i64 [ %v, %entry ], [ %x2, %loop ]
  %d = urem i64 %x, 10
  %c = add i64 %d, 48
  %ch = trunc i64 %c to i8
  %p1 = getelementptr i8, ptr %pos, i64 -1
  store i8 %ch, ptr %p1
  %x2 = udiv i64 %x, 10
  %more = icmp ne i64 %x2, 0
  br i1 %more, label %loop, label %done
done:
  %startp = phi ptr [ %p1, %loop ]
  %si = ptrtoint ptr %startp to i64
  %ei = ptrtoint ptr %end to i64
  %len = sub i64 %ei, %si
  call void @gab_write_all(i32 1, ptr %startp, i64 %len)
  ret void
}

define void @gab_report(ptr %name, i64 %need, i64 %sz, i64 %deep) {
entry:
  call void @gab_write_all(i32 1, ptr @gab_rpt1, i64 13)
  %nl = call i64 @strlen(ptr %name)
  call void @gab_write_all(i32 1, ptr %name, i64 %nl)
  call void @gab_write_all(i32 1, ptr @gab_rpt2, i64 6)
  call void @gab_print_u64(i64 %need)
  call void @gab_write_all(i32 1, ptr @gab_rpt3, i64 7)
  call void @gab_print_u64(i64 %sz)
  call void @gab_write_all(i32 1, ptr @gab_rpt4, i64 9)
  call void @gab_print_u64(i64 %deep)
  call void @gab_write_all(i32 1, ptr @gab_rpt5, i64 1)
  ret void
}

define void @gab_stack_report_init(i32 %argc, ptr %argv) {
entry:
  %ge2 = icmp sge i32 %argc, 2
  br i1 %ge2, label %check, label %ret
check:
  %slot = getelementptr ptr, ptr %argv, i64 1
  %a1 = load ptr, ptr %slot
  %notnull = icmp ne ptr %a1, null
  br i1 %notnull, label %cmp, label %ret
cmp:
  %c = call i32 @strcmp(ptr %a1, ptr @gab_rptflag)
  %eq = icmp eq i32 %c, 0
  br i1 %eq, label %on, label %ret
on:
  store i32 1, ptr @gab_stack_report
  %na = sub i32 %argc, 1
  store i32 %na, ptr @gab_argc
  %nv = getelementptr ptr, ptr %argv, i64 1
  store ptr %nv, ptr @gab_argv
  br label %ret
ret:
  ret void
}

define ptr @gab_stack_measure(ptr %m) {
entry:
  %start = load ptr, ptr %m
  %ap = getelementptr i8, ptr %m, i64 8
  %arg = load ptr, ptr %ap
  %np = getelementptr i8, ptr %m, i64 16
  %name = load ptr, ptr %np
  %ndp = getelementptr i8, ptr %m, i64 24
  %need = load i64, ptr %ndp
  %sdp = getelementptr i8, ptr %m, i64 32
  %stacksz = load i64, ptr %sdp
  %self = call i64 @pthread_self()
  %attr = alloca i8, i64 256
  %r1 = call i32 @pthread_getattr_np(i64 %self, ptr %attr)
  %addrp = alloca ptr
  %sizep = alloca i64
  %r2 = call i32 @pthread_attr_getstack(ptr %attr, ptr %addrp, ptr %sizep)
  %bottom = load ptr, ptr %addrp
  %size = load i64, ptr %sizep
  %top = getelementptr i8, ptr %bottom, i64 %size
  %spp = alloca i8, i64 32
  %spi = ptrtoint ptr %spp to i64
  %boti = ptrtoint ptr %bottom to i64
  %fillend = sub i64 %spi, 4096
  %rawlen = sub i64 %fillend, %boti
  %neg = icmp slt i64 %rawlen, 0
  %filllen = select i1 %neg, i64 0, i64 %rawlen
  call void @llvm.memset.p0.i64(ptr %bottom, i8 165, i64 %filllen, i1 false)
    %res = call ptr %start(ptr %arg)
  br label %scan
scan:
  %cur = phi ptr [ %bottom, %entry ], [ %next, %scanbody ]
  %left = phi i64 [ %size, %entry ], [ %left2, %scanbody ]
  %enough = icmp uge i64 %left, 8
  br i1 %enough, label %scanbody, label %scandone
scanbody:
  %w = load i64, ptr %cur
  %ispat = icmp eq i64 %w, -6510615555426900571
  %next = getelementptr i8, ptr %cur, i64 8
  %left2 = sub i64 %left, 8
  br i1 %ispat, label %scan, label %found
found:
  %curi = ptrtoint ptr %cur to i64
  %topi = ptrtoint ptr %top to i64
  %deep = sub i64 %topi, %curi
  %dp = getelementptr i8, ptr %m, i64 40
  store i64 %deep, ptr %dp
  br label %report
scandone:
  %dp0 = getelementptr i8, ptr %m, i64 40
  store i64 0, ptr %dp0
  br label %report
report:
  %dpr = getelementptr i8, ptr %m, i64 40
  %deepv = load i64, ptr %dpr
  %want = load i32, ptr @gab_stack_report
  %on = icmp ne i32 %want, 0
  br i1 %on, label %doreport, label %fin
doreport:
  call void @gab_report(ptr %name, i64 %need, i64 %stacksz, i64 %deepv)
  br label %fin
fin:
  %dd = call i32 @pthread_attr_destroy(ptr %attr)
  call void @gab_free(ptr %m)
  ret ptr %res
}

define i32 @gab_spawn(ptr %tid, ptr %start, ptr %arg) {
entry:
  %n = load i64, ptr @gab_stack_table_n
  br label %loop
loop:
  %i = phi i64 [ 0, %entry ], [ %inext, %next ]
  %done = icmp sge i64 %i, %n
  br i1 %done, label %fallback, label %check
check:
  %base = getelementptr i8, ptr @gab_stack_table, i64 0
  %slot = getelementptr { ptr, i64, ptr }, ptr %base, i64 %i, i32 0
  %s = load ptr, ptr %slot
  %match = icmp eq ptr %s, %start
  br i1 %match, label %found, label %next
next:
  %inext = add i64 %i, 1
  br label %loop
found:
  %needp = getelementptr { ptr, i64, ptr }, ptr %base, i64 %i, i32 1
  %need = load i64, ptr %needp
  %namep = getelementptr { ptr, i64, ptr }, ptr %base, i64 %i, i32 2
  %name = load ptr, ptr %namep
  br label %create
fallback:
  %fr = call i32 @pthread_create(ptr %tid, ptr null, ptr %start, ptr %arg)
  ret i32 %fr
create:
; The runtime's own share, counted: thread start, this measure and the helpers below
; stand within what an empty main reaches (8824 bytes by --stack-report deepest);
; every hosted program's deepest stays within its need plus this share.
  %sz0 = add i64 %need, 16384
  %szr = add i64 %sz0, 4095
  %sz = and i64 %szr, -4096
  %small = icmp ult i64 %sz, 65536
  %szf = select i1 %small, i64 65536, i64 %sz
  %m = call ptr @gab_alloc(i64 48)
  store ptr %start, ptr %m
  %ap = getelementptr i8, ptr %m, i64 8
  store ptr %arg, ptr %ap
  %np = getelementptr i8, ptr %m, i64 16
  store ptr %name, ptr %np
  %ndp = getelementptr i8, ptr %m, i64 24
  store i64 %need, ptr %ndp
  %sdp = getelementptr i8, ptr %m, i64 32
  store i64 %szf, ptr %sdp
  %attr = alloca i8, i64 128
  %ai = call i32 @pthread_attr_init(ptr %attr)
  %as = call i32 @pthread_attr_setstacksize(ptr %attr, i64 %szf)
  %cr = call i32 @pthread_create(ptr %tid, ptr %attr, ptr @gab_stack_measure, ptr %m)
  %ad = call i32 @pthread_attr_destroy(ptr %attr)
  %bad = icmp ne i32 %cr, 0
  br i1 %bad, label %cfail, label %cdone
cfail:
  call void @gab_free(ptr %m)
  br label %cdone
cdone:
  ret i32 %cr
}

define i32 @gab_run_first(ptr %start, ptr %arg, i64 %need, ptr %name) {
entry:
  %sz0 = add i64 %need, 16384
  %szr = add i64 %sz0, 4095
  %sz = and i64 %szr, -4096
  %small = icmp ult i64 %sz, 65536
  %szf = select i1 %small, i64 65536, i64 %sz
  %m = call ptr @gab_alloc(i64 48)
  store ptr %start, ptr %m
  %ap = getelementptr i8, ptr %m, i64 8
  store ptr %arg, ptr %ap
  %np = getelementptr i8, ptr %m, i64 16
  store ptr %name, ptr %np
  %ndp = getelementptr i8, ptr %m, i64 24
  store i64 %need, ptr %ndp
  %sdp = getelementptr i8, ptr %m, i64 32
  store i64 %szf, ptr %sdp
  %attr = alloca i8, i64 128
  %tidp = alloca i64
  %ai = call i32 @pthread_attr_init(ptr %attr)
  %as = call i32 @pthread_attr_setstacksize(ptr %attr, i64 %szf)
  %cr = call i32 @pthread_create(ptr %tidp, ptr %attr, ptr @gab_stack_measure, ptr %m)
  %ad = call i32 @pthread_attr_destroy(ptr %attr)
  %bad = icmp ne i32 %cr, 0
  br i1 %bad, label %fail, label %join
fail:
  call void @gab_free(ptr %m)
  ret i32 1
join:
  %tid = load i64, ptr %tidp
  %j = call i32 @pthread_join(i64 %tid, ptr null)
  ret i32 0
}

attributes #1 = { noreturn }
");
    s
}

pub fn device_text() -> &'static str {
    "
declare i64 @syscall(i64, ...)
declare i32 @llvm.nvvm.read.ptx.sreg.tid.x()
declare i32 @llvm.nvvm.read.ptx.sreg.tid.y()
declare i32 @llvm.nvvm.read.ptx.sreg.tid.z()
declare i32 @llvm.nvvm.read.ptx.sreg.ctaid.x()
declare i32 @llvm.nvvm.read.ptx.sreg.ctaid.y()
declare i32 @llvm.nvvm.read.ptx.sreg.ctaid.z()
declare i32 @llvm.nvvm.read.ptx.sreg.ntid.x()
declare i32 @llvm.nvvm.read.ptx.sreg.ntid.y()
declare i32 @llvm.nvvm.read.ptx.sreg.ntid.z()
declare i32 @llvm.nvvm.read.ptx.sreg.nctaid.x()
declare i32 @llvm.nvvm.read.ptx.sreg.nctaid.y()
declare i32 @llvm.nvvm.read.ptx.sreg.nctaid.z()
declare i32 @llvm.nvvm.read.ptx.sreg.warpid()
declare i32 @llvm.nvvm.read.ptx.sreg.laneid()
declare void @llvm.nvvm.barrier0()
declare void @llvm.nvvm.barrier(i32)
declare void @llvm.nvvm.bar.warp.sync(i32)
declare i32 @llvm.nvvm.shfl.sync.idx.i32(i32, i32, i32, i32)
declare i32 @llvm.nvvm.shfl.up.sync.i32(i32, i32, i32, i32)
declare i32 @llvm.nvvm.shfl.down.sync.i32(i32, i32, i32, i32)
declare float @llvm.nvvm.fma.rn.f(float, float, float)
declare double @llvm.nvvm.fma.rn.d(double, double, double)
@gab_trap_word = global i64 0
declare void @llvm.trap()
define void @gab_trap(ptr %msg) {
entry:
  store i64 -1, ptr @gab_trap_word
  call void @llvm.trap()
  unreachable
}
define ptr @gab_alloc(i64 %n) {
entry:
  unreachable
}
define void @gab_free(ptr %p) {
entry:
  ret void
}
define void @gab_shadow_check(ptr %p, i64 %len) {
entry:
  ret void
}
define void @gab_shadow_write(ptr %p, i64 %len) {
entry:
  ret void
}
define void @gab_shadow_clear(ptr %p, i64 %len) {
entry:
  ret void
}
define void @gab_chan_send(i64 %id, ptr %val, i64 %size) {
entry:
  ret void
}
define void @gab_subgroup_begin(i64 %total, i64 %subsize) {
entry:
  ret void
}
define void @gab_subgroup_barrier(i64 %id) {
entry:
  ret void
}
@gab_grid_ticket = global i32 0
@gab_grid_gen = global i32 0
@gab_grid_target = global i32 0
define void @gab_grid_barrier(i64 %total64) {
entry:
  %total = trunc i64 %total64 to i32
  %tid = call i32 @llvm.nvvm.read.ptx.sreg.tid.x()
  %ty = call i32 @llvm.nvvm.read.ptx.sreg.tid.y()
  %tz = call i32 @llvm.nvvm.read.ptx.sreg.tid.z()
  %x0 = icmp eq i32 %tid, 0
  %y0 = icmp eq i32 %ty, 0
  %z0 = icmp eq i32 %tz, 0
  %xy = and i1 %x0, %y0
  %is0 = and i1 %xy, %z0
  br i1 %is0, label %arrive, label %synccta
arrive:
  %old = atomicrmw add ptr @gab_grid_ticket, i32 1 acq_rel
  %tm1 = add i32 %old, 1
  %rem = srem i32 %tm1, %total
  %base = sub i32 %tm1, %rem
  %target = add i32 %base, %total
  store i32 %target, ptr @gab_grid_target
  %last = icmp eq i32 %rem, 0
  br i1 %last, label %release, label %synccta
release:
  %prev = atomicrmw xchg ptr @gab_grid_gen, i32 %target release
  br label %synccta
synccta:
  call void @llvm.nvvm.barrier0()
  %tgt = load i32, ptr @gab_grid_target
  br label %spin
spin:
  %g = load atomic i32, ptr @gab_grid_gen monotonic, align 4
  %done = icmp sge i32 %g, %tgt
  br i1 %done, label %out, label %spin
out:
  ret void
}

define void @gab_lock(ptr %w) {
entry:
  ret void
}
define void @gab_unlock(ptr %w) {
entry:
  ret void
}
define void @gab_write_all(i32 %fd, ptr %p, i64 %len) {
entry:
  ret void
}
define i64 @gab_clock_ns() {
entry:
  ret i64 0
}
"
}
