//! The small runtime that the emitted code calls. Written in LLVM text like all the rest;
//! no library in C, only libc entry points the machine has anyway.
use super::types::Bind;

pub fn declarations() -> &'static str {
    "
declare void @llvm.memcpy.p0.p0.i64(ptr nocapture writeonly, ptr nocapture readonly, i64, i1 immarg)
declare void @llvm.memmove.p0.p0.i64(ptr nocapture writeonly, ptr nocapture readonly, i64, i1 immarg)
declare void @llvm.memset.p0.i64(ptr nocapture writeonly, i8, i64, i1 immarg)
declare void @llvm.experimental.noalias.scope.decl(metadata)
declare void @llvm.lifetime.start.p0.i64(i64 immarg, ptr nocapture)
declare void @llvm.lifetime.end.p0.i64(i64 immarg, ptr nocapture)
declare i32 @memcmp(ptr, ptr, i64)
declare i64 @strlen(ptr)
declare void @exit(i32)
declare i64 @write(i32, ptr, i64)
declare ptr @mmap(ptr, i64, i32, i32, i32, i64)
declare i32 @munmap(ptr, i64)
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
declare i32 @pthread_detach(i64)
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
declare i32 @mprotect(ptr, i64, i32)
declare i32 @madvise(ptr, i64, i32)
declare i32 @sysinfo(ptr)

; Domain pools (point 0): each domain reserves its whole address range once
; (PROT_NONE, MAP_NORESERVE: no memory behind it), and every allocation of
; the domain, small or large, comes from that range. `@gab_dom_caps` and
; `@gab_dom_secrets` (one i64 per domain, emitted by the driver from the
; program's `domain(memory:...)` declarations) state the ranges; domain 0
; is the program's first declared domain and the TLS current domain of
; every thread that has not inherited another through `@gab_spawn`.
; A pool is 1200 bytes in `@gab_pools`: base, cap, bump offset, touched
; offset, used bytes, secret flag, lock word, init state, the 13 small
; free-list heads (from 64) and the heads of the large classes 64 to 190
; (from 168; blocks up to 2^47 bytes), then
; the ready length (1184) and the second segment's base (1192). Point 0b:
; a domain that declares `ready: N` keeps its first N bytes in an array
; the driver puts in the image (`.bss`), populated
; before the entry begins; the rest of the domain is the mmap reservation
; starting at `@gab_ready_ptrs`, and every offset is logical across both
; segments through `@gab_ptr_of`. Without `ready` the second segment is
; the whole reservation and the first is empty.
; A block header word packs: bits 0..47 size (multiple of 16, header
; included), 48..55 domain, 56 dirty (contents are not erased), 57 free,
; 60..63 the magic 15. Large blocks carry the same word as a footer at
; their last eight bytes, which is what makes neighbour joining on free
; possible; a neighbour is joined only when its header and footer agree
; on size, domain and the free bit, as in the plain allocator's trust in
; its header word. Fresh pages from the bump offset are zero and are not
; erased; a reused block is erased on allocation when dirty (never for
; `gab_alloc_raw`, the `unwritten` path), and a secret domain's block is
; erased on free, so its dirty bit clears there. Small blocks ride
; per-thread lists per domain and class in front of the pool; the
; length of a list stands in the top byte of the head block's next
; word (bits 56..63, next pointer in bits 0..55), written at refill
; (each taken or carved block its own chain length as it is linked)
; and at every free push, read at free, steal, spill and
; thread end, so an allocation pop touches no count and no second
; word. A thread refills its list with a run of 32 blocks taken from
; the pool under its lock (from the pool's own small list or carved
; whole from the bump offset), spills the whole list back at 64, and
; a thread that ends splices its lists back. The domain charge moves
; with the blocks (refill adds; spill, steal and thread end subtract;
; large blocks charge at alloc/free), so the fast hit has no locked
; operation and no counter. Before an allocation fails, `@gab_steal`
; exchanges whole magazines of other threads (published in
; `@gab_reg_*` at arm time) while they are outside their section
; (the TLS byte `@gab_tls_in`, see `@gab_steal` for the pair argument);
; the steal flag stands in a cache line of its own. The TLS word
; `@gab_tls_domoff` (current domain times 12, set at arm and at thread
; start) folds to nothing in a one-domain program, where the driver
; constant `@gab_ndomains` is 1.
; `@gab_alloc_fast` and the fast `@gab_free` inline into callers, so a
; constant size folds the class arithmetic away (the size class is a
; compile-time constant at those sites); the flag check, the empty
; and full cases and every other cold way leave the hit path to the
; slow bodies, which are not inlined.
; Large blocks take the quarter-step classes between powers of two (at
; most a fourth wasted), split a larger free block when one is taken,
; and join neighbours on free. Pages are touched (mprotect) only as the
; bump passes them, and given back with MADV_FREE a little at a time
; when more than half the touched pages lie unused for a second.
; Exhausting the range answers null, which the caller says as
; OutOfMemory, as a failed mmap did before.
@gab_pools = global [19200 x i8] zeroinitializer
@gab_tls_heads = thread_local(localexec) global [208 x ptr] zeroinitializer
@gab_tls_in = thread_local(localexec) global { i8, [63 x i8] } zeroinitializer, align 64
@gab_tls_membar = thread_local(localexec) global i64 0
@gab_steal_flag = global { i64, [56 x i8] } zeroinitializer, align 64
@gab_steal_lock = global i32 0
@gab_steal_blocks = global i64 0
@gab_steal_ev_g = global i64 0
@gab_tls_regslot = thread_local(localexec) global i64 -1
@gab_reg_heads = global [1024 x ptr] zeroinitializer
@gab_reg_in = global [1024 x ptr] zeroinitializer
@gab_reg_next = global i64 0
@gab_reg_free_stack = global [1024 x i64] zeroinitializer
@gab_reg_free_n = global i64 0
@gab_reg_lock_g = global i32 0
@gab_cur_dom = thread_local global i32 0
@gab_freelist_key = global i32 0
@gab_freelist_once = global i32 0
@gab_freelist_armed = thread_local global i32 0
@gab_madv_last = global i64 0
; Missing-memory injection for tests: `GAB_FAIL_ALLOC=n` makes the n-th
; allocation of the run answer null (@gab_fail_at holds n once read, 0 when
; the variable is absent or not a positive number, -1 before the first
; allocation reads it). A released program has no such switch
; (`without_injection`).
@gab_fail_at = global i64 -1
@gab_alloc_seq = global i64 0
@gab_env_fail_name = private unnamed_addr constant [15 x i8] c"GAB_FAIL_ALLOC\00"
@gab_msg_oom = private unnamed_addr constant [41 x i8] c"gab: allocation refused (out of memory)\0A\00"
declare i64 @strtol(ptr, ptr, i32)
define internal void @gab_fail_init() {
entry:
  %ep = call ptr @getenv(ptr @gab_env_fail_name)
  %en = icmp eq ptr %ep, null
  br i1 %en, label %dis, label %parse
dis:
  store atomic i64 0, ptr @gab_fail_at monotonic, align 8
  ret void
parse:
  %v = call i64 @strtol(ptr %ep, ptr null, i32 10)
  %neg = icmp slt i64 %v, 0
  %st = select i1 %neg, i64 0, i64 %v
  store atomic i64 %st, ptr @gab_fail_at monotonic, align 8
  ret void
}
; The answer for a form whose signature names no OutOfMemory path and that
; still allocates: stop with the out-of-memory message, never write through
; null. The forms that take this are listed with the speed14 report.
define internal noalias ptr @gab_alloc_must(i64 %n) {
entry:
  %p = call ptr @gab_alloc(i64 %n)
  %null = icmp eq ptr %p, null
  br i1 %null, label %refused, label %done
refused:
  call void @gab_trap(ptr @gab_msg_oom)
  unreachable
done:
  ret ptr %p
}

define ptr @gab_pool_ptr(i64 %dom) {
entry:
  %o = mul i64 %dom, 1200
  %p = getelementptr i8, ptr @gab_pools, i64 %o
  ret ptr %p
}

define void @gab_pool_lock(i64 %dom) {
entry:
  %pp = call ptr @gab_pool_ptr(i64 %dom)
  %lp = getelementptr i8, ptr %pp, i64 48
  call void @gab_lock(ptr %lp)
  ret void
}

define void @gab_pool_unlock(i64 %dom) {
entry:
  %pp = call ptr @gab_pool_ptr(i64 %dom)
  %lp = getelementptr i8, ptr %pp, i64 48
  call void @gab_unlock(ptr %lp)
  ret void
}

define void @gab_pool_ensure(i64 %dom) {
entry:
  %pp = call ptr @gab_pool_ptr(i64 %dom)
  %sp = getelementptr i8, ptr %pp, i64 56
  %st = load atomic i64, ptr %sp monotonic, align 8
  %ready = icmp eq i64 %st, 1
  br i1 %ready, label %done, label %slow
slow:
  call void @gab_pool_lock(i64 %dom)
  %st2 = load atomic i64, ptr %sp monotonic, align 8
  %ready2 = icmp eq i64 %st2, 1
  br i1 %ready2, label %unlockdone, label %init
init:
  %o8 = mul i64 %dom, 8
  %cp = getelementptr i8, ptr @gab_dom_caps, i64 %o8
  %capv = load i64, ptr %cp
  %cap0 = add i64 %capv, 4095
  %capr = and i64 %cap0, -4096
  %minc = icmp ult i64 %capr, 65536
  %capf = select i1 %minc, i64 65536, i64 %capr
  %rsp = getelementptr i8, ptr @gab_ready_sizes, i64 %o8
  %readyv = load i64, ptr %rsp
  %hasready = icmp ugt i64 %readyv, 0
  br i1 %hasready, label %initready, label %initplain
fail:
  store atomic i64 2, ptr %sp release, align 8
  br label %unlockdone
initplain:
  %base = call ptr @mmap(ptr null, i64 %capf, i32 0, i32 16418, i32 -1, i64 0)
  %pi = ptrtoint ptr %base to i64
  %bad = icmp eq i64 %pi, -1
  br i1 %bad, label %fail, label %okplain
okplain:
  store ptr %base, ptr %pp
  %pp1192 = getelementptr i8, ptr %pp, i64 1192
  store ptr %base, ptr %pp1192
  br label %okcommon
initready:
  %cap1 = sub i64 %capf, %readyv
  %seg1len0 = add i64 %cap1, 4095
  %seg1lenr = and i64 %seg1len0, -4096
  %seg1z = icmp eq i64 %seg1lenr, 0
  %seg1len = select i1 %seg1z, i64 4096, i64 %seg1lenr
  %seg1 = call ptr @mmap(ptr null, i64 %seg1len, i32 0, i32 16418, i32 -1, i64 0)
  %pi2 = ptrtoint ptr %seg1 to i64
  %bad2 = icmp eq i64 %pi2, -1
  br i1 %bad2, label %fail, label %okready
okready:
  %rdp8 = getelementptr i8, ptr @gab_ready_ptrs, i64 %o8
  %base0 = load ptr, ptr %rdp8
  store ptr %base0, ptr %pp
  %pp1192b = getelementptr i8, ptr %pp, i64 1192
  store ptr %seg1, ptr %pp1192b
  br label %okcommon
okcommon:
  %pp8 = getelementptr i8, ptr %pp, i64 8
  store i64 %capf, ptr %pp8
  %pp16 = getelementptr i8, ptr %pp, i64 16
  store i64 0, ptr %pp16
  %pp24 = getelementptr i8, ptr %pp, i64 24
  store i64 %readyv, ptr %pp24
  %pp32 = getelementptr i8, ptr %pp, i64 32
  store i64 0, ptr %pp32
  %pp1184 = getelementptr i8, ptr %pp, i64 1184
  store i64 %readyv, ptr %pp1184
  %scp = getelementptr i8, ptr @gab_dom_secrets, i64 %o8
  %sec = load i64, ptr %scp
  %pp40 = getelementptr i8, ptr %pp, i64 40
  store i64 %sec, ptr %pp40
  store atomic i64 1, ptr %sp release, align 8
  br label %unlockdone
unlockdone:
  call void @gab_pool_unlock(i64 %dom)
  br label %done
done:
  ret void
}

; The pointer at logical offset %off of a domain: below the ready length
; it is in the segment that stands in the image, from there on in the
; mmap reservation. A block never straddles the two (carve and the large
; bump skip the rest of the first segment), so every block lies in one.
define ptr @gab_ptr_of(i64 %dom, i64 %off) {
entry:
  %pp = call ptr @gab_pool_ptr(i64 %dom)
  %rp = getelementptr i8, ptr %pp, i64 1184
  %rv = load i64, ptr %rp
  %in0 = icmp ult i64 %off, %rv
  br i1 %in0, label %s0, label %s1
s0:
  %b0 = load ptr, ptr %pp
  %p0 = getelementptr i8, ptr %b0, i64 %off
  ret ptr %p0
s1:
  %sp1192 = getelementptr i8, ptr %pp, i64 1192
  %b1 = load ptr, ptr %sp1192
  %rel = sub i64 %off, %rv
  %p1 = getelementptr i8, ptr %b1, i64 %rel
  ret ptr %p1
}


@gab_msg_ready = private unnamed_addr constant [42 x i8] c"gab: ready memory refused (out of memory)\0A"

; The machine's memory in bytes (sysinfo totalram times mem_unit; -1 where
; the call fails, which every length satisfies). `ready` beyond the
; machine is refused before any page is touched (point 2).
define i64 @gab_total_ram() {
entry:
  %buf = alloca [112 x i8]
  %p = getelementptr i8, ptr %buf, i64 0
  %r = call i32 @sysinfo(ptr %p)
  %rok = icmp eq i32 %r, 0
  br i1 %rok, label %ok, label %fail
ok:
  %tp = getelementptr i8, ptr %p, i64 32
  %total = load i64, ptr %tp
  %up = getelementptr i8, ptr %p, i64 104
  %unit = load i32, ptr %up
  %unit64 = zext i32 %unit to i64
  %prod = mul i64 %total, %unit64
  %zero = icmp eq i64 %prod, 0
  %res = select i1 %zero, i64 -1, i64 %prod
  ret i64 %res
fail:
  ret i64 -1
}

define void @gab_ready_refuse() {
entry:
  %w = call i64 @write(i32 2, ptr @gab_msg_ready, i64 42)
  call void @exit(i32 1)
  unreachable
}

; Reserve the `ready` pages of every domain that carries no image array
; (above 1 GiB) by mmap, before any of them is populated. A refused
; reservation -- beyond the machine's memory, or refused by the system --
; prints the refusal and ends the start.
define void @gab_ready_reserve_all() {
entry:
  %dslot = alloca i64
  store i64 0, ptr %dslot
  br label %rhead
rhead:
  %d = load i64, ptr %dslot
  %more = icmp ult i64 %d, 16
  br i1 %more, label %rbody, label %rdone
rbody:
  %o8 = mul i64 %d, 8
  %szp = getelementptr i8, ptr @gab_ready_sizes, i64 %o8
  %len = load i64, ptr %szp
  %lenz = icmp eq i64 %len, 0
  br i1 %lenz, label %rnext, label %rchk
rchk:
  %ptp = getelementptr i8, ptr @gab_ready_ptrs, i64 %o8
  %base = load ptr, ptr %ptp
  %has = icmp ne ptr %base, null
  br i1 %has, label %rnext, label %rreserve
rreserve:
  %tot = call i64 @gab_total_ram()
  %toobig = icmp ugt i64 %len, %tot
  br i1 %toobig, label %rrefuse, label %rmmap
rrefuse:
  call void @gab_ready_refuse()
  unreachable
rmmap:
  %m = call ptr @mmap(ptr null, i64 %len, i32 3, i32 34, i32 -1, i64 0)
  %mi = ptrtoint ptr %m to i64
  %bad = icmp eq i64 %mi, -1
  br i1 %bad, label %rrefuse, label %rstore
rstore:
  store ptr %m, ptr %ptp
  br label %rnext
rnext:
  %dn = add i64 %d, 1
  store i64 %dn, ptr %dslot
  br label %rhead
rdone:
  ret void
}

; Populate every domain's ready pages before the entry begins (point 0b):
; `MADV_POPULATE_WRITE` where the kernel knows it, one written byte per
; page where it does not. The pages are zero either way; nothing the
; program can observe differs, only when the kernel does the work.
define void @gab_pool_populate_all() {
entry:
  call void @gab_ready_reserve_all()
  %nd = load i64, ptr @gab_ndomains
  %totslot = alloca i64
  %tot0 = call i64 @gab_total_ram()
  store i64 %tot0, ptr %totslot
  %dslot = alloca i64
  store i64 0, ptr %dslot
  br label %domhead
domhead:
  %d = load i64, ptr %dslot
  %lt16 = icmp ult i64 %d, 16
  %ltnd = icmp ult i64 %d, %nd
  %more = and i1 %lt16, %ltnd
  br i1 %more, label %dombody, label %ddone
dombody:
  %o8 = mul i64 %d, 8
  %szp = getelementptr i8, ptr @gab_ready_sizes, i64 %o8
  %len = load i64, ptr %szp
  %lenz = icmp eq i64 %len, 0
  br i1 %lenz, label %dnext, label %dgo
dgo:
  %ptp = getelementptr i8, ptr @gab_ready_ptrs, i64 %o8
  %base = load ptr, ptr %ptp
  %bnull = icmp eq ptr %base, null
  br i1 %bnull, label %dnext, label %dchk
dchk:
  %totv = load i64, ptr %totslot
  %toobig = icmp ugt i64 %len, %totv
  br i1 %toobig, label %drefuse, label %dmadv
drefuse:
  call void @gab_ready_refuse()
  unreachable
dmadv:
  %r = call i32 @madvise(ptr %base, i64 %len, i32 23)
  %rok = icmp eq i32 %r, 0
  br i1 %rok, label %dnext, label %writefetch
writefetch:
  %wslot = alloca i64
  store i64 0, ptr %wslot
  br label %whead
whead:
  %w = load i64, ptr %wslot
  %wmore = icmp ult i64 %w, %len
  br i1 %wmore, label %wbody, label %dnext
wbody:
  %addr = getelementptr i8, ptr %base, i64 %w
  store volatile i8 0, ptr %addr
  %wn = add i64 %w, 4096
  store i64 %wn, ptr %wslot
  br label %whead
dnext:
  %dn = add i64 %d, 1
  store i64 %dn, ptr %dslot
  br label %domhead
ddone:
  ret void
}

; The size of a block of small class c, its header of 16 bytes included. A
; block of class c holds 2^(c+4) bytes for the program: sizes that are powers
; of two are the usual ones, so the header stands beside them instead of
; doubling the block. From 4096 bytes on the block is a whole number of pages:
; copies between two such blocks keep the same offset in their pages.
define i64 @gab_small_size(i64 %c) alwaysinline {
entry:
  %e = add nuw nsw i64 %c, 4
  %p = shl nuw nsw i64 1, %e
  %pages = icmp ugt i64 %c, 7
  %extra = select i1 %pages, i64 4096, i64 16
  %s = add nuw nsw i64 %p, %extra
  ret i64 %s
}

; The quarter-step class of a large size: class c is 2^(c/4) rounded up
; to the next quarter of its power of two, so the waste is at most a
; fourth of the block asked for.
define i64 @gab_class(i64 %n) {
entry:
  %tm1 = sub i64 %n, 1
  %lz = call i64 @llvm.ctlz.i64(i64 %tm1, i1 false)
  %e = sub i64 63, %lz
  %p = shl i64 1, %e
  %rem = sub i64 %n, %p
  %rem4 = shl i64 %rem, 2
  %remz = icmp eq i64 %rem, 0
  %q0 = sub i64 %rem4, 1
  %qraw = lshr i64 %q0, %e
  %q1 = add i64 %qraw, 1
  %q = select i1 %remz, i64 0, i64 %q1
  %qbig = icmp ugt i64 %q, 3
  %e2 = select i1 %qbig, i64 %e, i64 %e
  %ee = add i64 %e, 1
  %ef = select i1 %qbig, i64 %ee, i64 %e2
  %qf = select i1 %qbig, i64 0, i64 %q
  %e4 = shl i64 %ef, 2
  %c = add i64 %e4, %qf
  ret i64 %c
}

define i64 @gab_class_size(i64 %c) {
entry:
  %e = lshr i64 %c, 2
  %q = and i64 %c, 3
  %p = shl i64 1, %e
  %step = lshr i64 %p, 2
  %add = mul i64 %step, %q
  %sz = add i64 %p, %add
  ret i64 %sz
}

; Touch (mprotect read/write) every page up to logical offset %end that
; is not touched yet. The first segment (the ready pages) stands in the
; image and is populated before the entry, so only the second segment
; is mprotected here. The caller holds the pool lock.
define void @gab_touch(ptr %pp, i64 %end) {
entry:
  %tp = getelementptr i8, ptr %pp, i64 24
  %toc = load i64, ptr %tp
  %rp = getelementptr i8, ptr %pp, i64 1184
  %rv = load i64, ptr %rp
  %infirst = icmp ule i64 %end, %rv
  br i1 %infirst, label %done, label %go
go:
  %e1 = sub i64 %end, %rv
  %e0 = add i64 %e1, 4095
  %newt1 = and i64 %e0, -4096
  %tocgt = icmp ugt i64 %toc, %rv
  %tocrel = sub i64 %toc, %rv
  %s1 = select i1 %tocgt, i64 %tocrel, i64 0
  %more = icmp ugt i64 %newt1, %s1
  br i1 %more, label %go2, label %done
go2:
  %sp1192 = getelementptr i8, ptr %pp, i64 1192
  %seg1 = load ptr, ptr %sp1192
  %addr = getelementptr i8, ptr %seg1, i64 %s1
  ; One call for a megabyte or an eighth of what is used, not one for each
  ; few blocks: a program that takes many small blocks made a third of its
  ; time out of these calls.
  %eighth = lshr i64 %s1, 3
  %step = call i64 @llvm.umax.i64(i64 %eighth, i64 1048576)
  %ahead = add i64 %s1, %step
  %capp = getelementptr i8, ptr %pp, i64 8
  %cap = load i64, ptr %capp
  %cap1 = sub i64 %cap, %rv
  %within = call i64 @llvm.umin.i64(i64 %ahead, i64 %cap1)
  %whole = and i64 %within, -4096
  %newt2 = call i64 @llvm.umax.i64(i64 %newt1, i64 %whole)
  %len = sub i64 %newt2, %s1
  %r = call i32 @mprotect(ptr %addr, i64 %len, i32 3)
  %newtoc = add i64 %rv, %newt2
  store i64 %newtoc, ptr %tp
  br label %done
done:
  ret void
}

define void @gab_large_unlink(ptr %pp, ptr %h) {
entry:
  %np = getelementptr i8, ptr %h, i64 16
  %n = load ptr, ptr %np
  %vp = getelementptr i8, ptr %h, i64 24
  %p = load ptr, ptr %vp
  %pnull = icmp eq ptr %p, null
  br i1 %pnull, label %head, label %linkp
linkp:
  %pp16 = getelementptr i8, ptr %p, i64 16
  store ptr %n, ptr %pp16
  br label %linkn
head:
  %w0 = load i64, ptr %h
  %sz = and i64 %w0, 281474976710655
  %c = call i64 @gab_class(i64 %sz)
  %off = mul i64 %c, 8
  %o160 = sub i64 %off, 344
  %hp = getelementptr i8, ptr %pp, i64 %o160
  store ptr %n, ptr %hp
  br label %linkn
linkn:
  %nnull = icmp eq ptr %n, null
  br i1 %nnull, label %done, label %linkit
linkit:
  %nv = getelementptr i8, ptr %n, i64 24
  store ptr %p, ptr %nv
  br label %done
done:
  ret void
}

define void @gab_large_insert(ptr %pp, i64 %c, ptr %h) {
entry:
  %off = mul i64 %c, 8
  %o160 = sub i64 %off, 344
  %hp = getelementptr i8, ptr %pp, i64 %o160
  %head = load ptr, ptr %hp
  %np = getelementptr i8, ptr %h, i64 16
  store ptr %head, ptr %np
  %vp = getelementptr i8, ptr %h, i64 24
  store ptr null, ptr %vp
  %hnull = icmp eq ptr %head, null
  br i1 %hnull, label %done, label %linkit
linkit:
  %hv = getelementptr i8, ptr %head, i64 24
  store ptr %h, ptr %hv
  br label %done
done:
  store ptr %h, ptr %hp
  ret void
}


; Register this thread for MEMBARRIER_CMD_PRIVATE_EXPEDITED (syscall 324
; on x86-64 Linux: QUERY 0, PRIVATE_EXPEDITED 8, REGISTER_PRIVATE_EXPEDITED
; 16) and say whether the kernel has it. Returns 1 ready, 0 unsupported.
; Registration is per thread and must precede publication as a steal
; victim and any expedited barrier this thread issues; an unregistered
; thread's expedited call fails. Where the kernel has no expedited
; membarrier there is no stealing at all: the thread is never published,
; its magazines stay bounded (32-block refill, 64-block spill) and counted
; in the domain charge, and an allocation that needs another thread's
; cached blocks fails instead of stealing them.
define i64 @gab_membar_ensure() {
entry:
  %st = load i64, ptr @gab_tls_membar
  %ready = icmp eq i64 %st, 1
  br i1 %ready, label %isready, label %chkbad
isready:
  ret i64 1
chkbad:
  %bad = icmp eq i64 %st, 2
  br i1 %bad, label %isbad, label %query
isbad:
  ret i64 0
query:
  %q = call i64 @syscall(i64 324, i64 0, i64 0)
  %qneg = icmp slt i64 %q, 0
  br i1 %qneg, label %unsupported, label %qbits
qbits:
  %bits = and i64 %q, 24
  %have = icmp eq i64 %bits, 24
  br i1 %have, label %tryreg, label %unsupported
tryreg:
  %r = call i64 @syscall(i64 324, i64 16, i64 0)
  %ok = icmp eq i64 %r, 0
  br i1 %ok, label %markready, label %unsupported
markready:
  store i64 1, ptr @gab_tls_membar
  ret i64 1
unsupported:
  store i64 2, ptr @gab_tls_membar
  ret i64 0
}

; Steal whole small magazines for one class (or all classes when %cls is
; -1) from registered threads and splice them onto the domain pool list.
; The caller's own slot is skipped. Returns blocks stolen; magazine
; bytes are uncharged here and charged again by the refill that takes.
;
; Correctness (speed10 point 1; every pair of accesses named). The
; owner section around every magazine touch is:
;   O1 store byte @gab_tls_in = 1 (atomic monotonic, plain store)
;   O2 fence syncscope("singlethread") seq_cst (compiler fence only)
;   O3 load @gab_steal_flag (atomic acquire)
;   ... magazine heads/counts touched only when O3 reads 0 ...
;   O4 fence syncscope("singlethread") seq_cst
;   O5 store byte @gab_tls_in = 0 (atomic release)
; An owner that reads the flag set at O3 closes with O5 and retries
; from the cold body; it touches no list in that pass. The thief is:
;   T1 store @gab_steal_flag = 1 (atomic release)
;   T2 membarrier(PRIVATE_EXPEDITED) (syscall 324, cmd 8)
;   T3 load victim @gab_tls_in (atomic acquire), once it reads 0
;   T4 read the victim's heads and head-block counts, splice the chains
;   T5 store @gab_steal_flag = 0 (atomic release), under both locks
; One thief at a time: @gab_steal_lock serializes thieves, and callers
; take it only outside their own section (closed before the call and
; reopened, with a fresh flag check, after it), so no thief waits for
; a victim that waits for the thief lock. The thief holds the steal
; lock and then @gab_reg_lock_g for the whole scan (lock order steal,
; registry, pool), so the registry arrays and every slot are stable
; while it reads them; publication (arm) and unpublication (thread
; end) take the registry lock, the latter under the steal lock after
; the section has closed and the magazines are spliced empty, so a
; slot is never reused under the thief and no ended thread's TLS is
; dereferenced.
; Why one load of `in` after the barrier is enough (the old odd/even
; counter needed two equal reads; the barrier replaces the second):
; the forbidden outcome is O3 reading 0 while T3 reads 0 for a victim
; that is inside its section. That is the store-buffering (Dekker)
; outcome for the pair (O1 before O3, T1 before T3). T2 is the full
; hardware barrier on that pair: when it returns, every running
; sibling has passed a state where its user accesses match program
; order (the expedited barrier IPIs each running thread and waits for
; the ack), so an owner whose O3 load read the flag clear before T1
; has its O1 store flushed by the barrier and T3 sees `in` = 1; the
; thief re-reads until the owner closes (O5). An owner that enters
; after T2 loads the flag set at O3 (T1 was flushed by T2) and aborts
; without touching a list, so a victim seen outside (`in` = 0 at T3,
; confirmed by the unchanged heads pointer) cannot come back in
; while the flag stands, and no counter value has to be compared
; twice. While the flag stands no owner touches a list, so the thief
; may splice; the list writes before O5 are visible after T3 because
; O1/O5 are atomic stores the thief loads, and the barrier ordered
; the owner's earlier accesses before its flag load. The flag is
; cleared (T5) only after the last splice, still under both locks;
; an owner entering after the clear finds the magazines as the thief
; left them. Two thieves cannot both set the flag (steal lock), so
; the first does not clear it under the second, and neither waits
; for the other's section because both closed theirs before calling.
; A victim inside its section at T3 is waited for (yield): inside a
; section a thread takes only the pool lock (refill, spill), never
; the steal or registry lock (arming precedes the first section and
; its registry lock is already past), and the thief holds no pool
; lock while it waits, so the victim always closes. A failed
; membarrier (unregistered or unsupported) abandons the steal at
; once; where the kernel has no expedited membarrier no thread is
; ever published, the flag is never set, magazines stay bounded
; (32-block refill, spill at the 64th push by the head-block count)
; and counted in the domain charge, and an allocation that needs
; another thread's cached blocks fails instead of stealing them.
; Counts: a magazine head block's next word (offset 8) carries the
; chain length in its top byte; the refill take loop and carve loop
; write each linked block's count as they link it (the take loop's
; running total from the bottom, the carve loop's distance to the
; chain end) and every free push writes the new head's count
; (old head count + 1) before publishing the head, so steal, spill
; and thread end read the length from the head block alone. The
; thief never rewrites a block header: a stolen block keeps the
; header its free wrote (dirty for ordinary domains, already erased
; and clean for secret ones, erased at that free), and blocks reach
; a user only by the refill pop, which wipes a dirty block unless
; raw, so labelling is complete via a thief. Following a next word
; always masks the top byte (72057594037927935).
define i64 @gab_steal(i64 %dom, i64 %cls) {
entry:
  %mb0 = call i64 @gab_membar_ensure()
  %mbok0 = icmp eq i64 %mb0, 1
  br i1 %mbok0, label %take1, label %sretmb
sretmb:
  ret i64 0
take1:
  call void @gab_lock(ptr @gab_steal_lock)
  call void @gab_lock(ptr @gab_reg_lock_g)
  store atomic i64 1, ptr @gab_steal_flag release, align 8
  %mb = call i64 @syscall(i64 324, i64 8, i64 0)
  %mbok = icmp eq i64 %mb, 0
  br i1 %mbok, label %entry2, label %sretmb2
sretmb2:
  store atomic i64 0, ptr @gab_steal_flag release, align 8
  call void @gab_unlock(ptr @gab_reg_lock_g)
  call void @gab_unlock(ptr @gab_steal_lock)
  ret i64 0
entry2:
  %slot_s = alloca i64
  %got_s = alloca i64
  %c0s = alloca i64
  %c1s = alloca i64
  %cur_s = alloca ptr
  store i64 0, ptr %slot_s
  store i64 0, ptr %got_s
  br label %shead
shead:
  %got0 = load i64, ptr %got_s
  %gpos = icmp sgt i64 %got0, 0
  br i1 %gpos, label %sret1, label %shead2
shead2:
  %slot = load i64, ptr %slot_s
  %bound = load atomic i64, ptr @gab_reg_next monotonic, align 8
  %more = icmp ult i64 %slot, %bound
  br i1 %more, label %sbody, label %sscandone
sbody:
  %own2 = load i64, ptr @gab_tls_regslot
  %isself = icmp eq i64 %slot, %own2
  br i1 %isself, label %snext, label %sreg
sreg:
  %hslot = getelementptr [1024 x ptr], ptr @gab_reg_heads, i64 0, i64 %slot
  %heads = load atomic ptr, ptr %hslot monotonic, align 8
  %hnull = icmp eq ptr %heads, null
  br i1 %hnull, label %snext, label %sinp
sinp:
  %islot = getelementptr [1024 x ptr], ptr @gab_reg_in, i64 0, i64 %slot
  %inp = load atomic ptr, ptr %islot monotonic, align 8
  br label %sinhead
sinhead:
  %inv = load atomic i8, ptr %inp acquire, align 1
  %inb = icmp ne i8 %inv, 0
  br i1 %inb, label %sinyield, label %sstable
sinyield:
  %y1 = call i32 @sched_yield()
  br label %sinhead
sstable:
  %hslot2 = getelementptr [1024 x ptr], ptr @gab_reg_heads, i64 0, i64 %slot
  %heads2 = load atomic ptr, ptr %hslot2 monotonic, align 8
  %sameh = icmp eq ptr %heads, %heads2
  br i1 %sameh, label %srange, label %snext
srange:
  %negc = icmp slt i64 %cls, 0
  br i1 %negc, label %sall, label %sone
sall:
  store i64 0, ptr %c0s
  store i64 13, ptr %c1s
  br label %sched
sone:
  store i64 %cls, ptr %c0s
  %cend = add i64 %cls, 1
  store i64 %cend, ptr %c1s
  br label %sched
sched:
  %cc = load i64, ptr %c0s
  %cend2 = load i64, ptr %c1s
  %cmore = icmp ult i64 %cc, %cend2
  br i1 %cmore, label %scbody, label %snext
scbody:
  %d12 = mul i64 %dom, 13
  %idx = add i64 %d12, %cc
  %hoff = mul i64 %idx, 8
  %hgep = getelementptr i8, ptr %heads, i64 %hoff
  %chain = load atomic ptr, ptr %hgep monotonic, align 8
  %chnull = icmp eq ptr %chain, null
  br i1 %chnull, label %scnext, label %stake
stake:
  %hnp9 = getelementptr i8, ptr %chain, i64 8
  %hw89 = load i64, ptr %hnp9
  %cnt = lshr i64 %hw89, 56
  store atomic ptr null, ptr %hgep monotonic, align 8
  call void @gab_pool_lock(i64 %dom)
  %pp = call ptr @gab_pool_ptr(i64 %dom)
  %coff = mul i64 %cc, 8
  %poff = add i64 %coff, 64
  %php = getelementptr i8, ptr %pp, i64 %poff
  %phead = load ptr, ptr %php
  store ptr %chain, ptr %cur_s
  br label %stailhead
stailhead:
  %cur = load ptr, ptr %cur_s
  %cnp = getelementptr i8, ptr %cur, i64 8
  %cnw = load i64, ptr %cnp
  %cnm = and i64 %cnw, 72057594037927935
  %cnx = inttoptr i64 %cnm to ptr
  %cnull = icmp eq ptr %cnx, null
  br i1 %cnull, label %stailend, label %stailnext
stailnext:
  store ptr %cnx, ptr %cur_s
  br label %stailhead
stailend:
  store ptr %phead, ptr %cnp
  store ptr %chain, ptr %php
  %bsz = call i64 @gab_small_size(i64 %cc)
  %bytes = mul i64 %cnt, %bsz
  %up = getelementptr i8, ptr %pp, i64 32
  %old = atomicrmw sub ptr %up, i64 %bytes monotonic
  call void @gab_pool_unlock(i64 %dom)
  %got = load i64, ptr %got_s
  %gotn = add i64 %got, %cnt
  store i64 %gotn, ptr %got_s
  br label %scnext
scnext:
  %cc2 = load i64, ptr %c0s
  %ccn = add i64 %cc2, 1
  store i64 %ccn, ptr %c0s
  br label %sched
snext:
  %slotn = load i64, ptr %slot_s
  %slotn1 = add i64 %slotn, 1
  store i64 %slotn1, ptr %slot_s
  br label %shead
sscandone:
  br label %sret0
sret0:
  ; Empty scan: blocks may have landed in the pool during the scan
  ; (a dtor splice or a spill whose owner the in-wait had already
  ; passed), so recheck the pool head before answering 0.
  %negc9 = icmp slt i64 %cls, 0
  br i1 %negc9, label %sret0null, label %spoolchk
spoolchk:
  call void @gab_pool_lock(i64 %dom)
  %pp9 = call ptr @gab_pool_ptr(i64 %dom)
  %coff9 = mul i64 %cls, 8
  %poff9 = add i64 %coff9, 64
  %php9 = getelementptr i8, ptr %pp9, i64 %poff9
  %ph9 = load ptr, ptr %php9
  call void @gab_pool_unlock(i64 %dom)
  %phnull9 = icmp eq ptr %ph9, null
  br i1 %phnull9, label %sret0null, label %sretpool
sretpool:
  store atomic i64 0, ptr @gab_steal_flag release, align 8
  call void @gab_unlock(ptr @gab_reg_lock_g)
  call void @gab_unlock(ptr @gab_steal_lock)
  ret i64 1
sret0null:
  store atomic i64 0, ptr @gab_steal_flag release, align 8
  call void @gab_unlock(ptr @gab_reg_lock_g)
  call void @gab_unlock(ptr @gab_steal_lock)
  ret i64 0
sret1:
  store atomic i64 0, ptr @gab_steal_flag release, align 8
  %got3 = load i64, ptr %got_s
  %sb1 = atomicrmw add ptr @gab_steal_blocks, i64 %got3 monotonic
  %sb2 = atomicrmw add ptr @gab_steal_ev_g, i64 1 monotonic
  call void @gab_unlock(ptr @gab_reg_lock_g)
  call void @gab_unlock(ptr @gab_steal_lock)
  ret i64 %got3
}

define i64 @gab_steals() {
entry:
  %v = load atomic i64, ptr @gab_steal_blocks monotonic, align 8
  ret i64 %v
}

define i64 @gab_steal_events() {
entry:
  %v = load atomic i64, ptr @gab_steal_ev_g monotonic, align 8
  ret i64 %v
}

; With GAB_STEAL_REPORT set, the exit report prints the steal counts (the
; race test's evidence that stealing really happened).
@gab_steal_env = private unnamed_addr constant [17 x i8] c"GAB_STEAL_REPORT\00"
@gab_steal_r1 = private unnamed_addr constant [7 x i8] c"steals="
@gab_steal_r2 = private unnamed_addr constant [8 x i8] c" events="
@gab_steal_r3 = private unnamed_addr constant [1 x i8] c"\0A"
define void @gab_steal_report() {
entry:
  %e = call ptr @getenv(ptr @gab_steal_env)
  %enull = icmp eq ptr %e, null
  br i1 %enull, label %done, label %go
go:
  call void @gab_write_all(i32 1, ptr @gab_steal_r1, i64 7)
  %b = call i64 @gab_steals()
  call void @gab_print_u64(i64 %b)
  call void @gab_write_all(i32 1, ptr @gab_steal_r2, i64 8)
  %v = call i64 @gab_steal_events()
  call void @gab_print_u64(i64 %v)
  call void @gab_write_all(i32 1, ptr @gab_steal_r3, i64 1)
  br label %done
done:
  ret void
}
@llvm.global_dtors = appending global [2 x { i32, ptr, ptr }] [{ i32, ptr, ptr } { i32 65535, ptr @gab_steal_report, ptr null }, { i32, ptr, ptr } { i32 65535, ptr @gab_rcu_fini, ptr null }]

define void @gab_freelist_make_key() {
entry:
  %r = call i32 @pthread_key_create(ptr @gab_freelist_key, ptr @gab_freelist_dtor)
  ret void
}

; A thread that ends splices each of its cached small chains back into
; its domain pool under the pool lock; nothing is unmapped, the pages
; stay with the domain and serve the next allocation (erased then, when
; dirty). A domain the thread never drew from has empty lists.
define void @gab_freelist_dtor(ptr %v) {
entry:
  %dslot = alloca i64
  %cslot = alloca i64
  %tslot = alloca ptr
  store i64 0, ptr %dslot
  br label %dtmagtry
dtmagtry:
  store atomic i8 1, ptr @gab_tls_in monotonic, align 1
  fence syncscope("singlethread") seq_cst
  fence syncscope("singlethread") seq_cst
  %dfl = load atomic i64, ptr @gab_steal_flag acquire, align 8
  %dflb = icmp ne i64 %dfl, 0
  br i1 %dflb, label %dtmagabort, label %dhead
dtmagabort:
  fence syncscope("singlethread") seq_cst
  store atomic i8 0, ptr @gab_tls_in release, align 1
  %dy = call i32 @sched_yield()
  br label %dtmagtry
dhead:
  fence syncscope("singlethread") seq_cst
  %d = load i64, ptr %dslot
  %dmore = icmp ult i64 %d, 16
  br i1 %dmore, label %dbody, label %ddone
dbody:
  store i64 0, ptr %cslot
  br label %chead
chead:
  %c = load i64, ptr %cslot
  %cmore = icmp ult i64 %c, 13
  br i1 %cmore, label %cbody, label %cdone
cbody:
  %idx = mul i64 %d, 13
  %idx2 = add i64 %idx, %c
  %slot = getelementptr [208 x ptr], ptr @gab_tls_heads, i64 0, i64 %idx2
  %head = load ptr, ptr %slot
  %hnull = icmp eq ptr %head, null
  br i1 %hnull, label %cnext, label %splice
splice:
  %snp0 = getelementptr i8, ptr %head, i64 8
  %sw80 = load i64, ptr %snp0
  %ccnt2 = lshr i64 %sw80, 56
  call void @gab_pool_lock(i64 %d)
  %pp = call ptr @gab_pool_ptr(i64 %d)
  %coff = mul i64 %c, 8
  %poff = add i64 %coff, 64
  %php = getelementptr i8, ptr %pp, i64 %poff
  %phead = load ptr, ptr %php
  store ptr %head, ptr %tslot
  br label %thead
thead:
  %t = load ptr, ptr %tslot
  %tnp = getelementptr i8, ptr %t, i64 8
  %tnw = load i64, ptr %tnp
  %tnm = and i64 %tnw, 72057594037927935
  %tn = inttoptr i64 %tnm to ptr
  %tnull = icmp eq ptr %tn, null
  br i1 %tnull, label %tend, label %tnext
tnext:
  store ptr %tn, ptr %tslot
  br label %thead
tend:
  store ptr %phead, ptr %tnp
  store ptr %head, ptr %php
  %cbsz = call i64 @gab_small_size(i64 %c)
  %cbytes = mul i64 %ccnt2, %cbsz
  %cup = getelementptr i8, ptr %pp, i64 32
  %cold = atomicrmw sub ptr %cup, i64 %cbytes monotonic
  store ptr null, ptr %slot
  call void @gab_pool_unlock(i64 %d)
  br label %cnext
cnext:
  %cn = add i64 %c, 1
  store i64 %cn, ptr %cslot
  br label %chead
cdone:
  %dn = add i64 %d, 1
  store i64 %dn, ptr %dslot
  br label %dhead
ddone:
  fence syncscope("singlethread") seq_cst
  store atomic i8 0, ptr @gab_tls_in release, align 1
  %eslot = load i64, ptr @gab_tls_regslot
  %eneg = icmp slt i64 %eslot, 0
  br i1 %eneg, label %ddoneret, label %drelslot
; Unregister under the steal lock (the lock a thief holds for its whole
; scan) and then the registry lock, after the sequence section above has
; closed even and the magazines are spliced empty: a thief either saw the
; empty lists before this or sees the null slots after it, and this thread
; cannot exit (and loose its TLS) while it waits here.
drelslot:
  call void @gab_lock(ptr @gab_steal_lock)
  call void @gab_lock(ptr @gab_reg_lock_g)
  %ehp = getelementptr [1024 x ptr], ptr @gab_reg_heads, i64 0, i64 %eslot
  store ptr null, ptr %ehp
  %esqp = getelementptr [1024 x ptr], ptr @gab_reg_in, i64 0, i64 %eslot
  store ptr null, ptr %esqp
  %efn = load i64, ptr @gab_reg_free_n
  %estp = getelementptr [1024 x i64], ptr @gab_reg_free_stack, i64 0, i64 %efn
  store i64 %eslot, ptr %estp
  %efn1 = add i64 %efn, 1
  store i64 %efn1, ptr @gab_reg_free_n
  call void @gab_unlock(ptr @gab_reg_lock_g)
  call void @gab_unlock(ptr @gab_steal_lock)
  br label %ddoneret
ddoneret:
  ret void
}

define void @gab_freelist_arm() {
entry:
  %armed = load i32, ptr @gab_freelist_armed
  %is = icmp ne i32 %armed, 0
  br i1 %is, label %done, label %arm
arm:
  %mb = call i64 @gab_membar_ensure()
  %mbok = icmp eq i64 %mb, 1
  br i1 %mbok, label %armkey, label %armnopub
armnopub:
  store i32 1, ptr @gab_freelist_armed
  br label %done
armkey:
  %o = call i32 @pthread_once(ptr @gab_freelist_once, ptr @gab_freelist_make_key)
  %k = load i32, ptr @gab_freelist_key
  %s = call i32 @pthread_setspecific(i32 %k, ptr inttoptr (i64 1 to ptr))
  call void @gab_lock(ptr @gab_reg_lock_g)
  %fn = load i64, ptr @gab_reg_free_n
  %hasfree = icmp sgt i64 %fn, 0
  br i1 %hasfree, label %armpop, label %armnext
armpop:
  %fn1 = sub i64 %fn, 1
  store i64 %fn1, ptr @gab_reg_free_n
  %stp = getelementptr [1024 x i64], ptr @gab_reg_free_stack, i64 0, i64 %fn1
  %slotv = load i64, ptr %stp
  br label %armdone
armnext:
  %nx = load i64, ptr @gab_reg_next
  %full = icmp uge i64 %nx, 1024
  %nx1 = select i1 %full, i64 %nx, i64 %nx
  %nx2 = add i64 %nx, 1
  %nxf = select i1 %full, i64 %nx, i64 %nx2
  %slotf = select i1 %full, i64 -1, i64 %nx
  store i64 %nxf, ptr @gab_reg_next
  br label %armdone
armdone:
  %slot = phi i64 [ %slotv, %armpop ], [ %slotf, %armnext ]
  %noslot = icmp slt i64 %slot, 0
  br i1 %noslot, label %armfin, label %arpublish
arpublish:
  %hp = getelementptr [1024 x ptr], ptr @gab_reg_heads, i64 0, i64 %slot
  store atomic ptr @gab_tls_heads, ptr %hp monotonic, align 8
  %sqp = getelementptr [1024 x ptr], ptr @gab_reg_in, i64 0, i64 %slot
  store atomic ptr @gab_tls_in, ptr %sqp monotonic, align 8
  br label %armfin
armfin:
  store i64 %slot, ptr @gab_tls_regslot
  %adom0 = load i32, ptr @gab_cur_dom
  %adomz = zext i32 %adom0 to i64
  %and9 = load i64, ptr @gab_ndomains
  %atoobig = icmp uge i64 %adomz, %and9
  %adom = select i1 %atoobig, i64 0, i64 %adomz
  %adoff = mul i64 %adom, 13
  store i64 %adoff, ptr @gab_tls_domoff
  store i32 1, ptr @gab_freelist_armed
  call void @gab_unlock(ptr @gab_reg_lock_g)
  br label %done
done:
  ret void
}

define ptr @gab_alloc_impl(i64 %n, i64 %raw) {
entry:
  ; No freelist arm here: the TLS lists are only inserted into by the
  ; refill (below) and by the small free, and both arm there first, so a
  ; thread whose lists are non-empty has armed already. Popping a block
  ; here inserts nothing.
  %dom0 = load i32, ptr @gab_cur_dom
  %domz = zext i32 %dom0 to i64
  %nd = load i64, ptr @gab_ndomains
  %toobig = icmp uge i64 %domz, %nd
  %dom = select i1 %toobig, i64 0, i64 %domz
  %ppe0 = call ptr @gab_pool_ptr(i64 %dom)
  %sp0 = getelementptr i8, ptr %ppe0, i64 56
  %st0 = load atomic i64, ptr %sp0 monotonic, align 8
  %isready = icmp eq i64 %st0, 1
  br i1 %isready, label %ensured, label %ensurecall
ensurecall:
  call void @gab_pool_ensure(i64 %dom)
  br label %ensured
ensured:
  %want = add i64 %n, 31
  %total = and i64 %want, -16
  %big = icmp ugt i64 %n, 65536
  br i1 %big, label %largecheck, label %small
small:
  ; No freelist arm on this path either (see entry): a non-empty magazine
  ; was filled by a refill or a small free, and both arm first. The arm's
  ; fast path costs a call and its prologue on every allocation.
  %nmin = call i64 @llvm.umax.i64(i64 %n, i64 16)
  %tm1 = sub i64 %nmin, 1
  %lz = call i64 @llvm.ctlz.i64(i64 %tm1, i1 true)
  %idx = sub nuw nsw i64 60, %lz
  %size = call i64 @gab_small_size(i64 %idx)
  %d12 = mul i64 %dom, 13
  %slotidx = add i64 %d12, %idx
  %slot = getelementptr [208 x ptr], ptr @gab_tls_heads, i64 0, i64 %slotidx
  br label %magtry
magtry:
  store atomic i8 1, ptr @gab_tls_in monotonic, align 1
  fence syncscope("singlethread") seq_cst
  fence syncscope("singlethread") seq_cst
  %sfl = load atomic i64, ptr @gab_steal_flag acquire, align 8
  %sflb = icmp ne i64 %sfl, 0
  br i1 %sflb, label %magabort, label %magok
magabort:
  fence syncscope("singlethread") seq_cst
  store atomic i8 0, ptr @gab_tls_in release, align 1
  %sy = call i32 @sched_yield()
  br label %magtry
magok:
  fence syncscope("singlethread") seq_cst
  %head = load ptr, ptr %slot
  %empty = icmp eq ptr %head, null
  br i1 %empty, label %refill, label %pop
pop:
  %np = getelementptr i8, ptr %head, i64 8
  %nextw = load i64, ptr %np
  %nextm = and i64 %nextw, 72057594037927935
  %next = inttoptr i64 %nextm to ptr
  store ptr %next, ptr %slot
  %w0 = load i64, ptr %head
  %dirty1 = lshr i64 %w0, 56
  %dirty = and i64 %dirty1, 1
  %rawb = icmp ne i64 %raw, 0
  %notraw = xor i1 %rawb, true
  %wipe = icmp ne i64 %dirty, 0
  %dowipe = and i1 %wipe, %notraw
  br i1 %dowipe, label %wipeit, label %nowipe
wipeit:
  %q = getelementptr i8, ptr %head, i64 16
  %ulen = sub i64 %size, 16
  call void @llvm.memset.p0.i64(ptr %q, i8 0, i64 %ulen, i1 false)
  ; Only the wipe changes the word: it clears dirty (and free). Every
  ; other pop leaves the word exactly as the carve or the free wrote it;
  ; the free that follows rewrites dirty either way.
  %fw0 = and i64 %w0, -216172782113783809
  store i64 %fw0, ptr %head
  br label %nowipe
nowipe:
  fence syncscope("singlethread") seq_cst
  store atomic i8 0, ptr @gab_tls_in release, align 1
  %q2 = getelementptr i8, ptr %head, i64 16
  ret ptr %q2
refill:
  call void @gab_freelist_arm()
  call void @gab_pool_lock(i64 %dom)
  %pp2 = call ptr @gab_pool_ptr(i64 %dom)
  %base2 = load ptr, ptr %pp2
  %bnull = icmp eq ptr %base2, null
  br i1 %bnull, label %refillfail, label %refillgo
refillfail:
  call void @gab_pool_unlock(i64 %dom)
  fence syncscope("singlethread") seq_cst
  store atomic i8 0, ptr @gab_tls_in release, align 1
  ret ptr null
refillgo:
  %coff2 = mul i64 %idx, 8
  %poff2 = add i64 %coff2, 64
  %php2 = getelementptr i8, ptr %pp2, i64 %poff2
  %phead = load ptr, ptr %php2
  %taken_slot = alloca ptr
  %cnt_slot = alloca i64
  store ptr null, ptr %taken_slot
  store i64 0, ptr %cnt_slot
  %pnull = icmp eq ptr %phead, null
  br i1 %pnull, label %carve, label %take
take:
  br label %thead2
thead2:
  %tcnt = load i64, ptr %cnt_slot
  %tfull = icmp sge i64 %tcnt, 32
  br i1 %tfull, label %takenend, label %tstep
tstep:
  %chead = load ptr, ptr %php2
  %cnull = icmp eq ptr %chead, null
  br i1 %cnull, label %takenend, label %tlink
tlink:
  %tnp2 = getelementptr i8, ptr %chead, i64 8
  %tnw2 = load i64, ptr %tnp2
  %tnm2 = and i64 %tnw2, 72057594037927935
  %tnx = inttoptr i64 %tnm2 to ptr
  store ptr %tnx, ptr %php2
  br label %tlink2
tlink2:
  ; Prepend the block to the taken chain and write its count inline:
  ; the count is the running taken total (bottom block 1, head n), so
  ; no second walk over the taken chain is needed to label them.
  %cnt0 = load i64, ptr %cnt_slot
  %cnt1 = add i64 %cnt0, 1
  %cntb = shl i64 %cnt1, 56
  %tk = load ptr, ptr %taken_slot
  %tkw = ptrtoint ptr %tk to i64
  %neww = or i64 %cntb, %tkw
  store i64 %neww, ptr %tnp2
  store ptr %chead, ptr %taken_slot
  store i64 %cnt1, ptr %cnt_slot
  br label %thead2
takenend:
  br label %refilldone
carve:
  %bp = getelementptr i8, ptr %pp2, i64 16
  %bump = load i64, ptr %bp
  %cpp = getelementptr i8, ptr %pp2, i64 8
  %cap = load i64, ptr %cpp
  %avail = sub i64 %cap, %bump
  %nb = udiv i64 %avail, %size
  %nb32 = icmp ugt i64 %nb, 32
  %nbf = select i1 %nb32, i64 32, i64 %nb
  %nbz0 = icmp eq i64 %nbf, 0
  br i1 %nbz0, label %refillfail2, label %carveadj
refillfail2:
  call void @gab_pool_unlock(i64 %dom)
  fence syncscope("singlethread") seq_cst
  store atomic i8 0, ptr @gab_tls_in release, align 1
  %stolen2 = call i64 @gab_steal(i64 %dom, i64 %idx)
  br label %ropen2
ropen2:
  store atomic i8 1, ptr @gab_tls_in monotonic, align 1
  fence syncscope("singlethread") seq_cst
  fence syncscope("singlethread") seq_cst
  %fl2 = load atomic i64, ptr @gab_steal_flag acquire, align 8
  %fl2b = icmp ne i64 %fl2, 0
  br i1 %fl2b, label %ropen2abort, label %ropendecide2
ropen2abort:
  fence syncscope("singlethread") seq_cst
  store atomic i8 0, ptr @gab_tls_in release, align 1
  %y2 = call i32 @sched_yield()
  br label %ropen2
ropendecide2:
  fence syncscope("singlethread") seq_cst
  %got2 = icmp sgt i64 %stolen2, 0
  br i1 %got2, label %refillretry, label %refillfail2ret
refillfail2ret:
  fence syncscope("singlethread") seq_cst
  store atomic i8 0, ptr @gab_tls_in release, align 1
  ret ptr null
refillretry:
  call void @gab_pool_lock(i64 %dom)
  br label %refillgo
carveadj:
  %rp0 = getelementptr i8, ptr %pp2, i64 1184
  %rv0 = load i64, ptr %rp0
  %nbbytes0 = mul i64 %nbf, %size
  %endc0 = add i64 %bump, %nbbytes0
  %in0c = icmp ult i64 %bump, %rv0
  %endgt0 = icmp ugt i64 %endc0, %rv0
  %cross0 = and i1 %in0c, %endgt0
  %nbfm1 = sub i64 %nbf, 1
  %nbff = select i1 %cross0, i64 %nbfm1, i64 %nbf
  %nbz = icmp eq i64 %nbff, 0
  br i1 %nbz, label %refillfail2, label %carvebody
carvebody:
  %kslot = alloca i64
  store i64 0, ptr %kslot
  %curslot = alloca i64
  store i64 %bump, ptr %curslot
  %prevslot = alloca ptr
  store ptr null, ptr %prevslot
  %rp2 = getelementptr i8, ptr %pp2, i64 1184
  %rv2 = load i64, ptr %rp2
  %nbbytes1 = mul i64 %nbff, %size
  %end1 = add i64 %bump, %nbbytes1
  %touchraw = add i64 %end1, %size
  %overc = icmp ugt i64 %touchraw, %cap
  %touchend = select i1 %overc, i64 %cap, i64 %touchraw
  call void @gab_touch(ptr %pp2, i64 %touchend)
  br label %khead
khead:
  %k = load i64, ptr %kslot
  %kmore = icmp ult i64 %k, %nbff
  br i1 %kmore, label %kbody, label %kend
kbody:
  %cur = load i64, ptr %curslot
  %in0 = icmp ult i64 %cur, %rv2
  %cand = add i64 %cur, %size
  %candgt = icmp ugt i64 %cand, %rv2
  %cross = and i1 %in0, %candgt
  %adj = select i1 %cross, i64 %rv2, i64 %cur
  %h = call ptr @gab_ptr_of(i64 %dom, i64 %adj)
  %dpart2 = shl i64 %dom, 48
  %mg2 = shl i64 15, 60
  %hw = or i64 %size, %dpart2
  %hw2 = or i64 %hw, %mg2
  store i64 %hw2, ptr %h
  %prev = load ptr, ptr %prevslot
  %pnullk = icmp eq ptr %prev, null
  br i1 %pnullk, label %kfirst, label %klinkprev
kfirst:
  store ptr %h, ptr %taken_slot
  br label %kstoreprev
klinkprev:
  ; The previous block's count is its distance from the bottom of the
  ; carved chain, known here: block %k-1 of %nbff carries %nbff-%k+1.
  %php8 = getelementptr i8, ptr %prev, i64 8
  %kcarve = load i64, ptr %kslot
  %cprev = sub i64 %nbff, %kcarve
  %cprev1 = add i64 %cprev, 1
  %cprevb = shl i64 %cprev1, 56
  %hpi = ptrtoint ptr %h to i64
  %pneww = or i64 %cprevb, %hpi
  store i64 %pneww, ptr %php8
  br label %kstoreprev
kstoreprev:
  store ptr %h, ptr %prevslot
  %nextcur = add i64 %adj, %size
  store i64 %nextcur, ptr %curslot
  %kn = add i64 %k, 1
  store i64 %kn, ptr %kslot
  br label %khead
kend:
  %fin = load i64, ptr %curslot
  store i64 %fin, ptr %bp
  store i64 %nbff, ptr %cnt_slot
  %prev2 = load ptr, ptr %prevslot
  %pnull2 = icmp eq ptr %prev2, null
  br i1 %pnull2, label %refilldone, label %kendstore
kendstore:
  %hp8b = getelementptr i8, ptr %prev2, i64 8
  store i64 72057594037927936, ptr %hp8b
  br label %refilldone
refilldone:
  %taken = load ptr, ptr %taken_slot
  %tnull2 = icmp eq ptr %taken, null
  br i1 %tnull2, label %refillfail3, label %refillcharge
refillfail3:
  call void @gab_pool_unlock(i64 %dom)
  fence syncscope("singlethread") seq_cst
  store atomic i8 0, ptr @gab_tls_in release, align 1
  %stolen3 = call i64 @gab_steal(i64 %dom, i64 %idx)
  br label %ropen3
ropen3:
  store atomic i8 1, ptr @gab_tls_in monotonic, align 1
  fence syncscope("singlethread") seq_cst
  fence syncscope("singlethread") seq_cst
  %fl3 = load atomic i64, ptr @gab_steal_flag acquire, align 8
  %fl3b = icmp ne i64 %fl3, 0
  br i1 %fl3b, label %ropen3abort, label %ropendecide3
ropen3abort:
  fence syncscope("singlethread") seq_cst
  store atomic i8 0, ptr @gab_tls_in release, align 1
  %y3 = call i32 @sched_yield()
  br label %ropen3
ropendecide3:
  fence syncscope("singlethread") seq_cst
  %got3 = icmp sgt i64 %stolen3, 0
  br i1 %got3, label %refillretry, label %refillfail3ret
refillfail3ret:
  fence syncscope("singlethread") seq_cst
  store atomic i8 0, ptr @gab_tls_in release, align 1
  ret ptr null
refillcharge:
  ; Counts were written inline by the take loop and the carve loop
  ; above, so charging the taken bytes is all that remains here.
  %cntfin = load i64, ptr %cnt_slot
  %takebytes = mul i64 %cntfin, %size
  %up2 = getelementptr i8, ptr %pp2, i64 32
  %old2 = atomicrmw add ptr %up2, i64 %takebytes monotonic
  br label %refillok
refillok:
  store ptr %taken, ptr %slot
  call void @gab_pool_unlock(i64 %dom)
  br label %pop2
pop2:
  %head3 = load ptr, ptr %slot
  %np3 = getelementptr i8, ptr %head3, i64 8
  %nextw3 = load i64, ptr %np3
  %nextm3 = and i64 %nextw3, 72057594037927935
  %next3 = inttoptr i64 %nextm3 to ptr
  store ptr %next3, ptr %slot
  %w03 = load i64, ptr %head3
  %szm3 = and i64 %w03, 281474976710655
  %dirty3 = lshr i64 %w03, 56
  %dirtyb = and i64 %dirty3, 1
  %rawb3 = icmp ne i64 %raw, 0
  %notraw3 = xor i1 %rawb3, true
  %wipe3 = icmp ne i64 %dirtyb, 0
  %dowipe3 = and i1 %wipe3, %notraw3
  br i1 %dowipe3, label %wipe3b, label %nowipe4
wipe3b:
  %q3 = getelementptr i8, ptr %head3, i64 16
  %ulen3 = sub i64 %szm3, 16
  call void @llvm.memset.p0.i64(ptr %q3, i8 0, i64 %ulen3, i1 false)
  %fw03 = and i64 %w03, -216172782113783809
  store i64 %fw03, ptr %head3
  br label %nowipe4
nowipe4:
  fence syncscope("singlethread") seq_cst
  store atomic i8 0, ptr @gab_tls_in release, align 1
  %q4 = getelementptr i8, ptr %head3, i64 16
  ret ptr %q4
largecheck:
  ; Large blocks are a whole number of pages: two streams over two such
  ; blocks then keep the same offset in their pages, which copies at full
  ; speed; a block size of sixteen past the page made the second stream
  ; crawl (measured, bigcopy 1.12 against 4.1 on the same machine).
  %need = add i64 %total, 15
  %needr = and i64 %need, -16
  %needp = add i64 %needr, 4095
  %needq = and i64 %needp, -4096
  %need16 = call i64 @llvm.umax.i64(i64 %needq, i64 73728)
  %ltry_s = alloca i64
  store i64 0, ptr %ltry_s
  br label %large
large:
  call void @gab_pool_lock(i64 %dom)
  %pp4 = call ptr @gab_pool_ptr(i64 %dom)
  %base4 = load ptr, ptr %pp4
  %bnull4 = icmp eq ptr %base4, null
  br i1 %bnull4, label %lfail, label %lgo
lfail:
  call void @gab_pool_unlock(i64 %dom)
  ret ptr null
lgo:
  %c0 = call i64 @gab_class(i64 %need16)
  %kslot4 = alloca i64
  store i64 %c0, ptr %kslot4
  br label %khead4
khead4:
  %kk = load i64, ptr %kslot4
  %kdone = icmp sge i64 %kk, 191
  br i1 %kdone, label %lbump, label %kbody4
kbody4:
  %koff4 = mul i64 %kk, 8
  %o1604 = sub i64 %koff4, 344
  %hp4 = getelementptr i8, ptr %pp4, i64 %o1604
  %h4 = load ptr, ptr %hp4
  %hnull = icmp eq ptr %h4, null
  br i1 %hnull, label %knext4, label %hfound
knext4:
  %kn4 = add i64 %kk, 1
  store i64 %kn4, ptr %kslot4
  br label %khead4
hfound:
  %w04 = load i64, ptr %h4
  %hsz4 = and i64 %w04, 281474976710655
  %toosmall = icmp ult i64 %hsz4, %need16
  br i1 %toosmall, label %knext4, label %htake
htake:
  %np4 = getelementptr i8, ptr %h4, i64 16
  %nx4 = load ptr, ptr %np4
  store ptr %nx4, ptr %hp4
  %nxnull = icmp eq ptr %nx4, null
  br i1 %nxnull, label %take2, label %linknx4
linknx4:
  %nv4 = getelementptr i8, ptr %nx4, i64 24
  store ptr null, ptr %nv4
  br label %take2
take2:
  %dirty4 = lshr i64 %w04, 56
  %dirtb4 = and i64 %dirty4, 1
  %minsplit = add i64 %need16, 73728
  %dosplit = icmp uge i64 %hsz4, %minsplit
  br i1 %dosplit, label %split4, label %whole4
split4:
  %rem4p = getelementptr i8, ptr %h4, i64 %need16
  %remsz = sub i64 %hsz4, %need16
  %dpart4 = shl i64 %dom, 48
  %mg4 = shl i64 15, 60
  %frab = shl i64 %dirtb4, 56
  %frb = shl i64 1, 57
  %rw0 = or i64 %remsz, %dpart4
  %rw1 = or i64 %rw0, %mg4
  %rw2 = or i64 %rw1, %frab
  %rw3 = or i64 %rw2, %frb
  store i64 %rw3, ptr %rem4p
  %remend = getelementptr i8, ptr %rem4p, i64 %remsz
  %ftr4 = getelementptr i8, ptr %remend, i64 -8
  store i64 %rw3, ptr %ftr4
  %rc = call i64 @gab_class(i64 %remsz)
  call void @gab_large_insert(ptr %pp4, i64 %rc, ptr %rem4p)
  br label %finish4
whole4:
  br label %finish4b
finish4:
  %tk4 = phi i64 [ %need16, %split4 ]
  br label %finish5
finish4b:
  %tk4b = phi i64 [ %hsz4, %whole4 ]
  br label %finish5b
finish5:
  %dpart5 = shl i64 %dom, 48
  %mg5 = shl i64 15, 60
  %db5 = shl i64 %dirtb4, 56
  %hw5 = or i64 %tk4, %dpart5
  %hw6 = or i64 %hw5, %mg5
  %hw7 = or i64 %hw6, %db5
  store i64 %hw7, ptr %h4
  %fend5 = getelementptr i8, ptr %h4, i64 %tk4
  %ftr5 = getelementptr i8, ptr %fend5, i64 -8
  store i64 %hw7, ptr %ftr5
  %up5 = getelementptr i8, ptr %pp4, i64 32
  %old5 = atomicrmw add ptr %up5, i64 %tk4 monotonic
  call void @gab_pool_unlock(i64 %dom)
  %rawb5 = icmp ne i64 %raw, 0
  %wipe5 = icmp ne i64 %dirtb4, 0
  %notraw5 = xor i1 %rawb5, true
  %skip5 = and i1 %wipe5, %notraw5
  br i1 %skip5, label %wipe5b, label %done5
wipe5b:
  %q5 = getelementptr i8, ptr %h4, i64 16
  %ulen5 = sub i64 %tk4, 16
  call void @llvm.memset.p0.i64(ptr %q5, i8 0, i64 %ulen5, i1 false)
  %dpart5b = shl i64 %dom, 48
  %mg5b = shl i64 15, 60
  %hw5b = or i64 %tk4, %dpart5b
  %hw6b = or i64 %hw5b, %mg5b
  store i64 %hw6b, ptr %h4
  %fend5b = getelementptr i8, ptr %h4, i64 %tk4
  %ftr5b = getelementptr i8, ptr %fend5b, i64 -8
  store i64 %hw6b, ptr %ftr5b
  br label %done5
done5:
  %u5 = getelementptr i8, ptr %h4, i64 16
  ret ptr %u5
finish5b:
  %dpart5c = shl i64 %dom, 48
  %mg5c = shl i64 15, 60
  %db5c = shl i64 %dirtb4, 56
  %hw5c = or i64 %tk4b, %dpart5c
  %hw6c = or i64 %hw5c, %mg5c
  %hw7c = or i64 %hw6c, %db5c
  store i64 %hw7c, ptr %h4
  %fend5c = getelementptr i8, ptr %h4, i64 %tk4b
  %ftr5c = getelementptr i8, ptr %fend5c, i64 -8
  store i64 %hw7c, ptr %ftr5c
  %up5c = getelementptr i8, ptr %pp4, i64 32
  %old5c = atomicrmw add ptr %up5c, i64 %tk4b monotonic
  call void @gab_pool_unlock(i64 %dom)
  %rawb5c = icmp ne i64 %raw, 0
  %wipe5c = icmp ne i64 %dirtb4, 0
  %notraw5c = xor i1 %rawb5c, true
  %skip5c = and i1 %wipe5c, %notraw5c
  br i1 %skip5c, label %wipe5d, label %done5c
wipe5d:
  %q5c = getelementptr i8, ptr %h4, i64 16
  %ulen5c = sub i64 %tk4b, 16
  call void @llvm.memset.p0.i64(ptr %q5c, i8 0, i64 %ulen5c, i1 false)
  %dpart5d = shl i64 %dom, 48
  %mg5d = shl i64 15, 60
  %hw5d = or i64 %tk4b, %dpart5d
  %hw6d = or i64 %hw5d, %mg5d
  store i64 %hw6d, ptr %h4
  %fend5d = getelementptr i8, ptr %h4, i64 %tk4b
  %ftr5d = getelementptr i8, ptr %fend5d, i64 -8
  store i64 %hw6d, ptr %ftr5d
  br label %done5c
done5c:
  %u5c = getelementptr i8, ptr %h4, i64 16
  ret ptr %u5c
lbump:
  %bp4 = getelementptr i8, ptr %pp4, i64 16
  %bump4 = load i64, ptr %bp4
  %cpp4 = getelementptr i8, ptr %pp4, i64 8
  %cap4 = load i64, ptr %cpp4
  %rp9 = getelementptr i8, ptr %pp4, i64 1184
  %rv9 = load i64, ptr %rp9
  %in09 = icmp ult i64 %bump4, %rv9
  %cand9 = add i64 %bump4, %need16
  %candgt9 = icmp ugt i64 %cand9, %rv9
  %cross9 = and i1 %in09, %candgt9
  %adj9 = select i1 %cross9, i64 %rv9, i64 %bump4
  %end4 = add i64 %adj9, %need16
  %over4 = icmp ugt i64 %end4, %cap4
  br i1 %over4, label %lfail2, label %bumpgo
lfail2:
  call void @gab_pool_unlock(i64 %dom)
  %ltry = load i64, ptr %ltry_s
  %ldone2 = icmp ne i64 %ltry, 0
  br i1 %ldone2, label %lfailret, label %lsteal
lsteal:
  store i64 1, ptr %ltry_s
  %lstolen = call i64 @gab_steal(i64 %dom, i64 -1)
  %lgot = icmp sgt i64 %lstolen, 0
  br i1 %lgot, label %large, label %lfailret
lfailret:
  ret ptr null
bumpgo:
  %h5 = call ptr @gab_ptr_of(i64 %dom, i64 %adj9)
  store i64 %end4, ptr %bp4
  call void @gab_touch(ptr %pp4, i64 %end4)
  %dpart6 = shl i64 %dom, 48
  %mg6 = shl i64 15, 60
  %hw8 = or i64 %need16, %dpart6
  %hw9 = or i64 %hw8, %mg6
  %rawb6 = icmp ne i64 %raw, 0
  %db6v = select i1 %rawb6, i64 1, i64 0
  %db6 = shl i64 %db6v, 56
  %hw10 = or i64 %hw9, %db6
  store i64 %hw10, ptr %h5
  %fend6 = getelementptr i8, ptr %h5, i64 %need16
  %ftr6 = getelementptr i8, ptr %fend6, i64 -8
  store i64 %hw10, ptr %ftr6
  %up6 = getelementptr i8, ptr %pp4, i64 32
  %old6 = atomicrmw add ptr %up6, i64 %need16 monotonic
  call void @gab_pool_unlock(i64 %dom)
  %u6 = getelementptr i8, ptr %h5, i64 16
  ret ptr %u6
}

define internal noalias ptr @gab_alloc_fast(i64 %n, i64 %raw) alwaysinline {
entry:
  %fa = load atomic i64, ptr @gab_fail_at monotonic, align 8
  %fneg = icmp eq i64 %fa, -1
  br i1 %fneg, label %injinit, label %injck
injinit:
  call void @gab_fail_init()
  br label %injck
injck:
  %fa2 = load atomic i64, ptr @gab_fail_at monotonic, align 8
  %fz = icmp eq i64 %fa2, 0
  br i1 %fz, label %injgo, label %injcount
injcount:
  %seqold = atomicrmw add ptr @gab_alloc_seq, i64 1 monotonic
  %seqn = add i64 %seqold, 1
  %hit = icmp eq i64 %seqn, %fa2
  br i1 %hit, label %injret, label %injgo
injret:
  ret ptr null
injgo:
  %want = add i64 %n, 31
  %total = and i64 %want, -16
  %big = icmp ugt i64 %n, 65536
  br i1 %big, label %slowbig, label %smallf
smallf:
  %nmin = call i64 @llvm.umax.i64(i64 %n, i64 16)
  %tm1 = sub i64 %nmin, 1
  %lz = call i64 @llvm.ctlz.i64(i64 %tm1, i1 true)
  %idx = sub nuw nsw i64 60, %lz
  %size = call i64 @gab_small_size(i64 %idx)
  %doff0 = load i64, ptr @gab_tls_domoff
  %nd1 = load i64, ptr @gab_ndomains
  %one1 = icmp eq i64 %nd1, 1
  %d12 = select i1 %one1, i64 0, i64 %doff0
  %slotidx = add i64 %d12, %idx
  %slot = getelementptr [208 x ptr], ptr @gab_tls_heads, i64 0, i64 %slotidx
  br label %ftry
ftry:
  store atomic i8 1, ptr @gab_tls_in monotonic, align 1
  fence syncscope("singlethread") seq_cst
  %fl = load atomic i64, ptr @gab_steal_flag acquire, align 8
  %flb = icmp ne i64 %fl, 0
  br i1 %flb, label %fabort, label %fok
fabort:
  fence syncscope("singlethread") seq_cst
  store atomic i8 0, ptr @gab_tls_in release, align 1
  br label %slowcall
fok:
  fence syncscope("singlethread") seq_cst
  %head = load ptr, ptr %slot
  %empty = icmp eq ptr %head, null
  br i1 %empty, label %fempty, label %fpop
fempty:
  fence syncscope("singlethread") seq_cst
  store atomic i8 0, ptr @gab_tls_in release, align 1
  br label %slowcall
fpop:
  %np = getelementptr i8, ptr %head, i64 8
  %nextw = load i64, ptr %np
  %nextm = and i64 %nextw, 72057594037927935
  %nextp = inttoptr i64 %nextm to ptr
  store ptr %nextp, ptr %slot
  %w0 = load i64, ptr %head
  %dirty1 = lshr i64 %w0, 56
  %dirty = and i64 %dirty1, 1
  %rawb = icmp ne i64 %raw, 0
  %notraw = xor i1 %rawb, true
  %wipe = icmp ne i64 %dirty, 0
  %dowipe = and i1 %wipe, %notraw
  br i1 %dowipe, label %fwipe, label %fdone
fwipe:
  %q = getelementptr i8, ptr %head, i64 16
  %ulen = sub i64 %size, 16
  call void @llvm.memset.p0.i64(ptr %q, i8 0, i64 %ulen, i1 false)
  %fw0 = and i64 %w0, -216172782113783809
  store i64 %fw0, ptr %head
  br label %fdone
fdone:
  fence syncscope("singlethread") seq_cst
  store atomic i8 0, ptr @gab_tls_in release, align 1
  %q2 = getelementptr i8, ptr %head, i64 16
  ret ptr %q2
slowcall:
  %r0 = call ptr @gab_alloc_impl(i64 %n, i64 %raw)
  ret ptr %r0
slowbig:
  %r1 = call ptr @gab_alloc_impl(i64 %n, i64 %raw)
  ret ptr %r1
}

define internal noalias ptr @gab_alloc(i64 %n) alwaysinline {
entry:
  %p = call ptr @gab_alloc_fast(i64 %n, i64 0)
  ret ptr %p
}

; The `unwritten` path: the program writes every byte before it reads
; any, so a reused block needs no erasure here; it is still marked dirty
; for the free that follows, and a later ordinary allocation erases it.
define internal noalias ptr @gab_alloc_raw(i64 %n) alwaysinline {
entry:
  %p = call ptr @gab_alloc_fast(i64 %n, i64 1)
  ret ptr %p
}

define internal void @gab_free(ptr %p) alwaysinline {
entry:
  %null = icmp eq ptr %p, null
  br i1 %null, label %done, label %go
go:
  %h = getelementptr i8, ptr %p, i64 -16
  %w0 = load i64, ptr %h
  %szm = and i64 %w0, 281474976710655
  %big = icmp ugt i64 %szm, 69632
  br i1 %big, label %slowf, label %smallchk
smallchk:
  %anysec = load i64, ptr @gab_any_secret
  %havesec = icmp ne i64 %anysec, 0
  br i1 %havesec, label %secchk, label %smallchk2
secchk:
  %domx = lshr i64 %w0, 48
  %domr = and i64 %domx, 255
  %ppo = mul i64 %domr, 1200
  %pp = getelementptr i8, ptr @gab_pools, i64 %ppo
  %secp = getelementptr i8, ptr %pp, i64 40
  %secv = load i64, ptr %secp
  %issecret = icmp ne i64 %secv, 0
  br i1 %issecret, label %slowf, label %smallchk2
smallchk2:
  %regslot = load i64, ptr @gab_tls_regslot
  %hasreg = icmp sge i64 %regslot, 0
  br i1 %hasreg, label %smallf3, label %slowf
smallf3:
  %tm1 = sub i64 %szm, 16
  %lz = call i64 @llvm.ctlz.i64(i64 %tm1, i1 false)
  %idx = sub i64 59, %lz
  %domx2 = lshr i64 %w0, 48
  %domr2 = and i64 %domx2, 255
  %ndf = load i64, ptr @gab_ndomains
  %clamp = icmp uge i64 %domr2, %ndf
  %dom = select i1 %clamp, i64 0, i64 %domr2
  %d12 = mul i64 %dom, 13
  %slotidx = add i64 %d12, %idx
  %slot = getelementptr [208 x ptr], ptr @gab_tls_heads, i64 0, i64 %slotidx
  br label %fftry
fftry:
  store atomic i8 1, ptr @gab_tls_in monotonic, align 1
  fence syncscope("singlethread") seq_cst
  %fl = load atomic i64, ptr @gab_steal_flag acquire, align 8
  %flb = icmp ne i64 %fl, 0
  br i1 %flb, label %ffabort, label %ffok
ffabort:
  fence syncscope("singlethread") seq_cst
  store atomic i8 0, ptr @gab_tls_in release, align 1
  br label %ffslowcall
ffok:
  fence syncscope("singlethread") seq_cst
  %head = load ptr, ptr %slot
  %hnull = icmp eq ptr %head, null
  br i1 %hnull, label %ffpush0, label %ffpush1
ffpush0:
  %hw0 = or i64 %w0, 72057594037927936
  store i64 %hw0, ptr %h
  %np0 = getelementptr i8, ptr %h, i64 8
  store i64 72057594037927936, ptr %np0
  store ptr %h, ptr %slot
  br label %ffexit
ffpush1:
  %hnp = getelementptr i8, ptr %head, i64 8
  %hw8 = load i64, ptr %hnp
  %cnt = lshr i64 %hw8, 56
  %full = icmp sge i64 %cnt, 64
  br i1 %full, label %ffslowseq, label %ffpush2
ffslowseq:
  fence syncscope("singlethread") seq_cst
  store atomic i8 0, ptr @gab_tls_in release, align 1
  br label %ffslowcall
ffpush2:
  %hw20 = or i64 %w0, 72057594037927936
  store i64 %hw20, ptr %h
  %cnt1 = add i64 %cnt, 1
  %cntb = shl i64 %cnt1, 56
  %hpi = ptrtoint ptr %head to i64
  %newww = or i64 %cntb, %hpi
  %np = getelementptr i8, ptr %h, i64 8
  store i64 %newww, ptr %np
  store ptr %h, ptr %slot
  br label %ffexit
ffexit:
  fence syncscope("singlethread") seq_cst
  store atomic i8 0, ptr @gab_tls_in release, align 1
  br label %ffdone
ffslowcall:
  call void @gab_free_slow(ptr %p)
  br label %ffdone
slowf:
  call void @gab_free_slow(ptr %p)
  br label %ffdone
ffdone:
  ret void
done:
  ret void
}

define void @gab_free_slow(ptr %p) {
entry:
  %null = icmp eq ptr %p, null
  br i1 %null, label %done, label %go
go:
  %h = getelementptr i8, ptr %p, i64 -16
  %w0 = load i64, ptr %h
  %szm = and i64 %w0, 281474976710655
  %domx = lshr i64 %w0, 48
  %domr = and i64 %domx, 255
  %ndf = load i64, ptr @gab_ndomains
  %clamp = icmp uge i64 %domr, %ndf
  %dom = select i1 %clamp, i64 0, i64 %domr
  %pp = call ptr @gab_pool_ptr(i64 %dom)
  %secp = getelementptr i8, ptr %pp, i64 40
  %sec = load i64, ptr %secp
  %issecret = icmp ne i64 %sec, 0
  br i1 %issecret, label %erase, label %noerase
erase:
  %ulen = sub i64 %szm, 16
  call void @llvm.memset.p0.i64(ptr %p, i8 0, i64 %ulen, i1 false)
  br label %mark
noerase:
  br label %mark
mark:
  %newdirty = select i1 %issecret, i64 0, i64 1
  %big = icmp ugt i64 %szm, 69632
  br i1 %big, label %lfree, label %sfree
sfree:
  %dpart = shl i64 %dom, 48
  %mg = shl i64 15, 60
  %db = shl i64 %newdirty, 56
  %hw = or i64 %szm, %dpart
  %hw2 = or i64 %hw, %mg
  %hw3 = or i64 %hw2, %db
  store i64 %hw3, ptr %h
  %tm1 = sub i64 %szm, 16
  %lz = call i64 @llvm.ctlz.i64(i64 %tm1, i1 false)
  %idx = sub i64 59, %lz
  %d12 = mul i64 %dom, 13
  %slotidx = add i64 %d12, %idx
  %slot = getelementptr [208 x ptr], ptr @gab_tls_heads, i64 0, i64 %slotidx
  call void @gab_freelist_arm()
  br label %fmagtry
fmagtry:
  store atomic i8 1, ptr @gab_tls_in monotonic, align 1
  fence syncscope("singlethread") seq_cst
  fence syncscope("singlethread") seq_cst
  %fsfl = load atomic i64, ptr @gab_steal_flag acquire, align 8
  %fsflb = icmp ne i64 %fsfl, 0
  br i1 %fsflb, label %fmagabort, label %fseqok
fmagabort:
  fence syncscope("singlethread") seq_cst
  store atomic i8 0, ptr @gab_tls_in release, align 1
  %fsy = call i32 @sched_yield()
  br label %fmagtry
fseqok:
  fence syncscope("singlethread") seq_cst
  %head0 = load ptr, ptr %slot
  %hn0 = icmp eq ptr %head0, null
  br i1 %hn0, label %pushchk, label %cntchk
cntchk:
  %hnp0 = getelementptr i8, ptr %head0, i64 8
  %hw80 = load i64, ptr %hnp0
  %cntv = lshr i64 %hw80, 56
  %full = icmp sge i64 %cntv, 64
  br i1 %full, label %spilltls, label %pushchk
spilltls:
  call void @gab_pool_lock(i64 %dom)
  %coffsp = mul i64 %idx, 8
  %poffsp = add i64 %coffsp, 64
  %phpsp = getelementptr i8, ptr %pp, i64 %poffsp
  %pheadsp = load ptr, ptr %phpsp
  %headsp = load ptr, ptr %slot
  %cur_s = alloca ptr
  store ptr %headsp, ptr %cur_s
  br label %spillhead
spillhead:
  %cursp = load ptr, ptr %cur_s
  %cnpsp = getelementptr i8, ptr %cursp, i64 8
  %cnnw = load i64, ptr %cnpsp
  %cnnm = and i64 %cnnw, 72057594037927935
  %cnnsp = inttoptr i64 %cnnm to ptr
  %cnullsp = icmp eq ptr %cnnsp, null
  br i1 %cnullsp, label %spillend, label %spillnext
spillnext:
  store ptr %cnnsp, ptr %cur_s
  br label %spillhead
spillend:
  store ptr %pheadsp, ptr %cnpsp
  store ptr %headsp, ptr %phpsp
  %spbytes = mul i64 %cntv, %szm
  %upsp = getelementptr i8, ptr %pp, i64 32
  %oldsp = atomicrmw sub ptr %upsp, i64 %spbytes monotonic
  call void @gab_pool_unlock(i64 %dom)
  store ptr null, ptr %slot
  br label %pushchk
pushchk:
  %regslot = load i64, ptr @gab_tls_regslot
  %hasreg = icmp sge i64 %regslot, 0
  br i1 %hasreg, label %pushtls, label %pusharm
pusharm:
  call void @gab_freelist_arm()
  br label %pushtls
pushtls:
  %head = load ptr, ptr %slot
  %np = getelementptr i8, ptr %h, i64 8
  %hn1 = icmp eq ptr %head, null
  br i1 %hn1, label %pushnull, label %pushhead
pushnull:
  store i64 72057594037927936, ptr %np
  store ptr %h, ptr %slot
  br label %pushexit
pushhead:
  %hnp3 = getelementptr i8, ptr %head, i64 8
  %hw83 = load i64, ptr %hnp3
  %cnt3 = lshr i64 %hw83, 56
  %cnt4 = add i64 %cnt3, 1
  %cntb3 = shl i64 %cnt4, 56
  %hpi3 = ptrtoint ptr %head to i64
  %newww3 = or i64 %cntb3, %hpi3
  store i64 %newww3, ptr %np
  store ptr %h, ptr %slot
  br label %pushexit
pushexit:
  fence syncscope("singlethread") seq_cst
  store atomic i8 0, ptr @gab_tls_in release, align 1
  br label %done
lfree:
  call void @gab_pool_lock(i64 %dom)
  %base = load ptr, ptr %pp
  %rpL = getelementptr i8, ptr %pp, i64 1184
  %rvL = load i64, ptr %rpL
  %spL = getelementptr i8, ptr %pp, i64 1192
  %seg1L = load ptr, ptr %spL
  %bpi0 = ptrtoint ptr %base to i64
  %seg0end = add i64 %bpi0, %rvL
  %seg1i = ptrtoint ptr %seg1L to i64
  br label %lbody
lbody:
  %cur_slot2 = alloca ptr
  %sz_slot = alloca i64
  store ptr %h, ptr %cur_slot2
  store i64 %szm, ptr %sz_slot
  br label %mnext
mnext:
  %cur = load ptr, ptr %cur_slot2
  %sz = load i64, ptr %sz_slot
  %bpi = ptrtoint ptr %base to i64
  %curi = ptrtoint ptr %cur to i64
  %in0m = icmp ult i64 %curi, %seg0end
  %off0m = sub i64 %curi, %bpi
  %off1m0 = sub i64 %curi, %seg1i
  %off1m = add i64 %off1m0, %rvL
  %off = select i1 %in0m, i64 %off0m, i64 %off1m
  %noff = add i64 %off, %sz
  %bp = getelementptr i8, ptr %pp, i64 16
  %bump2 = load i64, ptr %bp
  %hasnext = icmp ult i64 %noff, %bump2
  br i1 %hasnext, label %checknext, label %checkprev
checknext:
  %nh = call ptr @gab_ptr_of(i64 %dom, i64 %noff)
  %nw0 = load i64, ptr %nh
  %nsz = and i64 %nw0, 281474976710655
  %nmg = and i64 %nw0, -1152921504606846976
  %mgv = shl i64 15, 60
  %mgok = icmp eq i64 %nmg, %mgv
  %nfree1 = lshr i64 %nw0, 57
  %nfree = and i64 %nfree1, 1
  %freeok = icmp eq i64 %nfree, 1
  %ndomx = lshr i64 %nw0, 48
  %ndom = and i64 %ndomx, 255
  %domok = icmp eq i64 %ndom, %dom
  %nal = and i64 %nsz, 15
  %alok = icmp eq i64 %nal, 0
  %nend = add i64 %noff, %nsz
  %endok = icmp ule i64 %nend, %bump2
  %minsz = icmp uge i64 %nsz, 16
  %ok1 = and i1 %mgok, %freeok
  %ok2 = and i1 %ok1, %domok
  %ok3 = and i1 %ok2, %alok
  %ok4 = and i1 %ok3, %endok
  %ok5 = and i1 %ok4, %minsz
  %in0n = icmp ult i64 %noff, %rvL
  %samen = icmp eq i1 %in0m, %in0n
  %ok6 = and i1 %ok5, %samen
  br i1 %ok6, label %mergenext, label %checkprev
mergenext:
  call void @gab_large_unlink(ptr %pp, ptr %nh)
  %nsum = add i64 %sz, %nsz
  store i64 %nsum, ptr %sz_slot
  br label %checkprev
checkprev:
  %cur2 = load ptr, ptr %cur_slot2
  %curi2 = ptrtoint ptr %cur2 to i64
  %in02 = icmp ult i64 %curi2, %seg0end
  %off20 = sub i64 %curi2, %bpi
  %off21 = sub i64 %curi2, %seg1i
  %off21b = add i64 %off21, %rvL
  %off2 = select i1 %in02, i64 %off20, i64 %off21b
  %hasprev = icmp uge i64 %off2, 16
  br i1 %hasprev, label %checkprev2, label %insert
checkprev2:
  %foff = sub i64 %off2, 8
  %fp = call ptr @gab_ptr_of(i64 %dom, i64 %foff)
  %fw = load i64, ptr %fp
  %psz = and i64 %fw, 281474976710655
  %fmg = and i64 %fw, -1152921504606846976
  %mgv2 = shl i64 15, 60
  %fmgok = icmp eq i64 %fmg, %mgv2
  %ffree1 = lshr i64 %fw, 57
  %ffree = and i64 %ffree1, 1
  %ffreeok = icmp eq i64 %ffree, 1
  %fal = and i64 %psz, 15
  %falok = icmp eq i64 %fal, 0
  %pfits = icmp ule i64 %psz, %off2
  %pmin = icmp uge i64 %psz, 16
  %pok1 = and i1 %fmgok, %ffreeok
  %pok2 = and i1 %pok1, %falok
  %pok3 = and i1 %pok2, %pfits
  %pok4 = and i1 %pok3, %pmin
  %in0f = icmp ult i64 %foff, %rvL
  %samef = icmp eq i1 %in02, %in0f
  %pok5 = and i1 %pok4, %samef
  br i1 %pok5, label %checkph, label %insert
checkph:
  %poff2 = sub i64 %off2, %psz
  %ph = call ptr @gab_ptr_of(i64 %dom, i64 %poff2)
  %pw0 = load i64, ptr %ph
  %pwsz = and i64 %pw0, 281474976710655
  %pwok = icmp eq i64 %pwsz, %psz
  %pmg = and i64 %pw0, -1152921504606846976
  %mgv3 = shl i64 15, 60
  %pmgok = icmp eq i64 %pmg, %mgv3
  %pfree1 = lshr i64 %pw0, 57
  %pfree = and i64 %pfree1, 1
  %pfreeok = icmp eq i64 %pfree, 1
  %pdomx = lshr i64 %pw0, 48
  %pdom = and i64 %pdomx, 255
  %pdomok = icmp eq i64 %pdom, %dom
  %qok1 = and i1 %pwok, %pmgok
  %qok2 = and i1 %qok1, %pfreeok
  %qok3 = and i1 %qok2, %pdomok
  br i1 %qok3, label %mergeprev, label %insert
mergeprev:
  call void @gab_large_unlink(ptr %pp, ptr %ph)
  %sz3 = load i64, ptr %sz_slot
  %ssum = add i64 %sz3, %psz
  store i64 %ssum, ptr %sz_slot
  store ptr %ph, ptr %cur_slot2
  br label %insert
insert:
  %cur3 = load ptr, ptr %cur_slot2
  %sz4 = load i64, ptr %sz_slot
  %dpartL = shl i64 %dom, 48
  %mgL = shl i64 15, 60
  %dbL = shl i64 %newdirty, 56
  %frb = shl i64 1, 57
  %hwL = or i64 %sz4, %dpartL
  %hw2L = or i64 %hwL, %mgL
  %hw3L = or i64 %hw2L, %dbL
  %hw4L = or i64 %hw3L, %frb
  store i64 %hw4L, ptr %cur3
  %endp = getelementptr i8, ptr %cur3, i64 %sz4
  %ftr = getelementptr i8, ptr %endp, i64 -8
  store i64 %hw4L, ptr %ftr
  %ccL = call i64 @gab_class(i64 %sz4)
  call void @gab_large_insert(ptr %pp, i64 %ccL, ptr %cur3)
  %upL = getelementptr i8, ptr %pp, i64 32
  %oldL = atomicrmw sub ptr %upL, i64 %szm monotonic
  call void @gab_pool_unlock(i64 %dom)
  br label %madv
madv:
  %cur4 = load ptr, ptr %cur_slot2
  %sz5 = load i64, ptr %sz_slot
  %bigblk = icmp uge i64 %sz5, 1048576
  br i1 %bigblk, label %madvcheck, label %done
madvcheck:
  %tp2 = getelementptr i8, ptr %pp, i64 24
  %toc = load atomic i64, ptr %tp2 monotonic, align 8
  %up2 = getelementptr i8, ptr %pp, i64 32
  %usedv = load atomic i64, ptr %up2 monotonic, align 8
  %freeb = sub i64 %toc, %usedv
  %free2 = shl i64 %freeb, 1
  %halffree = icmp ugt i64 %free2, %toc
  br i1 %halffree, label %madvtime, label %done
madvtime:
  %now = call i64 @gab_clock_ns()
  %last = load atomic i64, ptr @gab_madv_last monotonic, align 8
  %since = sub i64 %now, %last
  %enough = icmp sge i64 %since, 1000000000
  br i1 %enough, label %madvgo, label %done
madvgo:
  store atomic i64 %now, ptr @gab_madv_last monotonic, align 8
  %ci = ptrtoint ptr %cur4 to i64
  %lo = and i64 %ci, -4096
  %lop = inttoptr i64 %lo to ptr
  %hi = add i64 %ci, %sz5
  %hi0 = add i64 %hi, 4095
  %hiv = and i64 %hi0, -4096
  %len = sub i64 %hiv, %lo
  %r = call i32 @madvise(ptr %lop, i64 %len, i32 9)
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
@gab_cur_dom = thread_local global i32 0
@gab_heap_tab = global [65536 x { ptr, i64, ptr, i64 }] zeroinitializer
@gab_heap_count = global i64 0
@gab_heap_lock = global i32 0
; Missing-memory injection, as in the plain allocator: `GAB_FAIL_ALLOC=n`
; makes the n-th allocation answer null.
@gab_fail_at = global i64 -1
@gab_alloc_seq = global i64 0
@gab_env_fail_name = private unnamed_addr constant [15 x i8] c"GAB_FAIL_ALLOC\00"
@gab_msg_oom = private unnamed_addr constant [41 x i8] c"gab: allocation refused (out of memory)\0A\00"
declare i64 @strtol(ptr, ptr, i32)
define internal void @gab_fail_init() {
entry:
  %ep = call ptr @getenv(ptr @gab_env_fail_name)
  %en = icmp eq ptr %ep, null
  br i1 %en, label %dis, label %parse
dis:
  store atomic i64 0, ptr @gab_fail_at monotonic, align 8
  ret void
parse:
  %v = call i64 @strtol(ptr %ep, ptr null, i32 10)
  %neg = icmp slt i64 %v, 0
  %st = select i1 %neg, i64 0, i64 %v
  store atomic i64 %st, ptr @gab_fail_at monotonic, align 8
  ret void
}
define internal noalias ptr @gab_alloc_must(i64 %n) {
entry:
  %p = call ptr @gab_alloc(i64 %n)
  %null = icmp eq ptr %p, null
  br i1 %null, label %refused, label %done
refused:
  call void @gab_trap(ptr @gab_msg_oom)
  unreachable
done:
  ret ptr %p
}
@gab_heap_lo = global i64 0
@gab_heap_hi = global i64 0
@gab_pg_tag = thread_local global [2048 x i64] zeroinitializer
@gab_pg_kind = thread_local global [2048 x i64] zeroinitializer
@gab_pg_entry = thread_local global [2048 x ptr] zeroinitializer
@gab_msg_uaf = private unnamed_addr constant [16 x i8] c"use after free\0A\00"
@gab_msg_waf = private unnamed_addr constant [18 x i8] c"write after free\0A\00"
@gab_msg_dbl = private unnamed_addr constant [13 x i8] c"double free\0A\00"
@gab_msg_unw = private unnamed_addr constant [21 x i8] c"read before written\0A\00"
declare i32 @pthread_key_create(ptr, ptr)
declare i32 @pthread_setspecific(i32, ptr)
declare i32 @pthread_once(ptr, ptr)
@gab_tls_membar = thread_local(localexec) global i64 0
define i64 @gab_membar_ensure() {
entry:
  %st = load i64, ptr @gab_tls_membar
  %ready = icmp eq i64 %st, 1
  br i1 %ready, label %isready, label %chkbad
isready:
  ret i64 1
chkbad:
  %bad = icmp eq i64 %st, 2
  br i1 %bad, label %isbad, label %query
isbad:
  ret i64 0
query:
  %q = call i64 @syscall(i64 324, i64 0, i64 0)
  %qneg = icmp slt i64 %q, 0
  br i1 %qneg, label %unsupported, label %qbits
qbits:
  %bits = and i64 %q, 24
  %have = icmp eq i64 %bits, 24
  br i1 %have, label %tryreg, label %unsupported
tryreg:
  %r = call i64 @syscall(i64 324, i64 16, i64 0)
  %ok = icmp eq i64 %r, 0
  br i1 %ok, label %markready, label %unsupported
markready:
  store i64 1, ptr @gab_tls_membar
  ret i64 1
unsupported:
  store i64 2, ptr @gab_tls_membar
  ret i64 0
}
@llvm.global_dtors = appending global [1 x { i32, ptr, ptr }] [{ i32, ptr, ptr } { i32 65535, ptr @gab_rcu_fini, ptr null }]

define noalias ptr @gab_alloc(i64 %n) {
entry:
  %fa = load atomic i64, ptr @gab_fail_at monotonic, align 8
  %fneg = icmp eq i64 %fa, -1
  br i1 %fneg, label %injinit, label %injck
injinit:
  call void @gab_fail_init()
  br label %injck
injck:
  %fa2 = load atomic i64, ptr @gab_fail_at monotonic, align 8
  %fz = icmp eq i64 %fa2, 0
  br i1 %fz, label %injgo, label %injcount
injcount:
  %seqold = atomicrmw add ptr @gab_alloc_seq, i64 1 monotonic
  %seqn = add i64 %seqold, 1
  %hit = icmp eq i64 %seqn, %fa2
  br i1 %hit, label %injret, label %injgo
injret:
  ret ptr null
injgo:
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
  %lo = load atomic i64, ptr @gab_heap_lo monotonic, align 8
  %loz = icmp eq i64 %lo, 0
  %nlo = select i1 %loz, i64 %pi, i64 %lo
  %lo2 = call i64 @llvm.smin.i64(i64 %nlo, i64 %pi)
  store atomic i64 %lo2, ptr @gab_heap_lo monotonic, align 8
  %end = add i64 %pi, %tot
  %hi = load atomic i64, ptr @gab_heap_hi monotonic, align 8
  %nhi = call i64 @llvm.smax.i64(i64 %hi, i64 %end)
  store atomic i64 %nhi, ptr @gab_heap_hi monotonic, align 8
  call void @gab_unlock(ptr @gab_heap_lock)
  call void @llvm.memset.p0.i64(ptr %sm, i8 -1, i64 %sb, i1 false)
  ret ptr %p
}

; Under --check the checked allocator stays exactly as it is; the raw
; (unwritten) entry is the same checked allocation, its shadow cleared by
; the caller in `alloc_unwritten`.
define noalias ptr @gab_alloc_raw(i64 %n) {
entry:
  %p = call ptr @gab_alloc(i64 %n)
  ret ptr %p
}

; Under --check the checked allocator maps per allocation and there are
; no ready pages to populate, but the start refuses with a word where a
; domain's `ready` is beyond the machine's memory, as in the plain way.
declare i32 @sysinfo(ptr)
@gab_msg_ready_c = private unnamed_addr constant [42 x i8] c"gab: ready memory refused (out of memory)\0A"
define void @gab_pool_populate_all() {
entry:
  %buf = alloca [112 x i8]
  %bp = getelementptr i8, ptr %buf, i64 0
  %r = call i32 @sysinfo(ptr %bp)
  %rok = icmp eq i32 %r, 0
  br i1 %rok, label %ok, label %done
ok:
  %tp = getelementptr i8, ptr %bp, i64 32
  %total = load i64, ptr %tp
  %up = getelementptr i8, ptr %bp, i64 104
  %unit = load i32, ptr %up
  %unit64 = zext i32 %unit to i64
  %tot = mul i64 %total, %unit64
  %z = icmp eq i64 %tot, 0
  %totv = select i1 %z, i64 -1, i64 %tot
  %dslot = alloca i64
  store i64 0, ptr %dslot
  store i64 %totv, ptr %buf
  br label %chead
chead:
  %d = load i64, ptr %dslot
  %more = icmp ult i64 %d, 16
  br i1 %more, label %cbody, label %done
cbody:
  %o8 = mul i64 %d, 8
  %szp = getelementptr i8, ptr @gab_ready_sizes, i64 %o8
  %len = load i64, ptr %szp
  %tot2 = load i64, ptr %buf
  %toobig = icmp ugt i64 %len, %tot2
  br i1 %toobig, label %crefuse, label %cnext
crefuse:
  %w = call i64 @write(i32 2, ptr @gab_msg_ready_c, i64 42)
  call void @exit(i32 1)
  unreachable
cnext:
  %dn = add i64 %d, 1
  store i64 %dn, ptr %dslot
  br label %chead
done:
  ret void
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
  %lo = load atomic i64, ptr @gab_heap_lo monotonic, align 8
  %hi = load atomic i64, ptr @gab_heap_hi monotonic, align 8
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
  %state = load atomic i64, ptr %e24 monotonic, align 8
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
  %lo = load atomic i64, ptr @gab_heap_lo monotonic, align 8
  %hi = load atomic i64, ptr @gab_heap_hi monotonic, align 8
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
  %state = load atomic i64, ptr %e24 monotonic, align 8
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
  %state = load atomic i64, ptr %e24 monotonic, align 8
  %was = icmp ne i64 %state, 0
  br i1 %was, label %dbl, label %markdone
dbl:
  call void @gab_trap(ptr @gab_msg_dbl)
  unreachable
markdone:
  call void @gab_lock(ptr @gab_heap_lock)
  store atomic i64 1, ptr %e24 monotonic, align 8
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

/// The allocation without the test of `GAB_FAIL_ALLOC`, for a released program.
pub fn without_injection(text: String) -> String {
    let from = "  %fa = load atomic i64, ptr @gab_fail_at monotonic, align 8\n";
    match (text.find(from), text.find("injgo:\n")) {
        (Some(a), Some(b)) if a < b => format!("{}  br label %injgo\n{}", &text[..a], &text[b..]),
        _ => text,
    }
}

pub fn host_text_checked(check: bool) -> String {
    let mut s = String::from("
declare i64 @syscall(i64, ...)
declare ptr @__errno_location()
declare i64 @pthread_self()
declare i32 @pthread_getattr_np(i64, ptr)
declare i32 @pthread_attr_getstack(ptr, ptr, ptr)
declare ptr @getenv(ptr)
declare i64 @llvm.umax.i64(i64, i64)
declare i64 @llvm.umin.i64(i64, i64)
declare i32 @strcmp(ptr, ptr)
@gab_stack_report = global i32 0
@gab_tls_domoff = thread_local(localexec) global i64 0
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

declare i32 @nanosleep(ptr, ptr)

; RCU grace period for `published` cells (SYNTAX 11.5), user-space
; membarrier scheme. One word per thread, in a cache line of its own:
; @gab_rcu_tls is the thread's rdr word (offset 0, 0 = outside any
; section); @gab_rcu_gp is the global period (starts at 1). Registration
; links that line into the list at @gab_rcu_reg_head under
; @gab_rcu_reg_lock, so the number of threads has no bound; the thread
; end destructor unlinks it under the same lock, so a waiter that
; holds the registry lock while it scans never dereferences the TLS of
; a dead thread.
;
; Reader enter (outermost only):
;   E1 load @gab_rcu_gp (atomic monotonic)
;   E2 store E1 to rdr (atomic monotonic)
;   E3 fence: syncscope(\"singlethread\") seq_cst where the expedited
;      membarrier is ready for this thread (a compiler fence), else a
;      real seq_cst fence. Chosen once per thread by @gab_rcu_ensure
;      through @gab_membar_ensure, which also registers this thread for
;      the expedited barrier.
; Reader exit (outermost only): store rdr = 0 (atomic release).
; A reclaimer first unlinks its object from its cell (the cell store in
; the generated code), then waits, under the one waiter lock
; @gab_rcu_wait_lock (serializing reclaimers) and the registry lock
; (a stable list):
;   W1 membarrier(PRIVATE_EXPEDITED), or a real fence where unsupported
;   W2 store @gab_rcu_gp = gp + 1 (atomic release)
;   W3 membarrier again (or the real fence); a barrier the kernel turns
;      down for want of memory is asked for again, since the readers of
;      this process then rely on it and have no fence of their own
;   W4 for every registered rdr: wait until rdr == 0 or rdr >= the new gp
;   W5 membarrier again (or the real fence), then release both locks
;
; Why this is safe, pair by pair. The forbidden outcomes were the old
; count/epoch run: A leaves, B enters and loads the old cell while the
; epoch has not yet moved, the writer sees the epoch move and frees
; what B reads; and the missing full fence between the unlink and the
; writer's first look. Here no shared count exists. Suppose a reader's
; section overlaps the free. Its E1/E2 loaded some gp value g and
; published rdr = g before its reads of cells. The writer's W2 happens
; after the unlink in program order, and W1 is a full hardware barrier
; for the pair (unlink store, E3 fence): a reader that read the cell
; before the unlink has its E2 store flushed by W1, so W4 sees
; rdr = g < new gp and waits. A reader whose E1 load comes after W2
; reads g >= new gp; its cell loads come after W2 (E2/E3 order them,
; and the unlink store preceded W2), so it reads the new cell
; contents, never the freed object. A reader between E1 and E2 when W4
; scans reads rdr = 0, the writer may free, and the reader then reads
; the cell after the unlink: again the new contents. W3 closes the
; pair (E1 load, W2 store) the same way W1 closed (unlink, E2) for a
; reader that was running but had not yet stored: after W3 a running
; reader's E1 is either before W2 (then E2 precedes its cell reads and
; W4, re-reading under W3's flush, cannot pass it) or after W2 (the
; new period). W5 is the symmetric barrier for the pair (rdr store,
; free): a reader that stored rdr = 0 by exiting has that store, and
; its last cell reads, ordered before the free by the release store
; and W5's flush. List: the waiter holds the
; registry lock from before W2 to after W5, so a thread that is not in
; the list links itself after the free and its first E1 comes later
; still; every other thread is visited. A dying thread stores
; rdr = 0 before it waits for that lock, so the waiter either sees the
; 0 or the thread is still alive in its destructor. No reader takes a
; lock or touches a shared word after registration, and a reader that
; never exits cannot hold the writer past its own section: the writer
; waits only for sections begun before W2, which are finite by their
; own exit (the old count scheme let a stream of new readers starve
; the writer; here each wait names the period it waits out).
; A wait inside a section of the same thread would wait on its own
; rdr forever; the checker refuses it (retired.reclaim uses wait, and
; SYNTAX 11.5 puts wait-misplaced on a reader section, checked in
; gab/src/pass/rules/body.rs waits_in_reader and the sem no_wait list).
;
; reclaim_later defers to @gab_rcu_ret_nodes, a fixed pool of 8192
; {object, free-function, next} entries in static storage (SYNTAX
; states no bound for the list; the pool is the bound, and it is in
; static storage, not charged to any domain). A retire appends without
; waiting: outside a section it first drains the entries an earlier
; grace period has already covered; inside a section it only appends.
; A drain detaches the list under @gab_rcu_ret_lock, runs one wait
; (every entry in the detached list was unlinked before that wait
; began), then runs each entry's free function. When the pool is full
; and the caller is outside a section, the retire drains and, if the
; pool is still full, waits and frees synchronously; inside a section
; the object is left allocated (never freed early) and counted as
; leaked until the program ends. @gab_rcu_fini, registered with the
; exit destructors, drains whatever remains. Lock order: retire lock
; is never held across a wait; a drain takes it only to detach and to
; return nodes, then the waiter lock, then the registry lock.
@gab_rcu_gp = global i64 1
@gab_rcu_wait_lock = global i32 0
@gab_rcu_reg_lock = global i32 0
@gab_rcu_reg_head = global ptr null
@gab_rcu_tls = thread_local(localexec) global { i64, ptr, ptr, [40 x i8] } zeroinitializer, align 64
@gab_rcu_tls_nest = thread_local(localexec) global i64 0
@gab_rcu_tls_armed = thread_local(localexec) global i32 0
@gab_rcu_tls_seed = thread_local(localexec) global i64 0
@gab_rcu_key = global i32 0
@gab_rcu_once = global i32 0

define void @gab_rcu_make_key() {
entry:
  %r = call i32 @pthread_key_create(ptr @gab_rcu_key, ptr @gab_rcu_dtor)
  ret void
}

define void @gab_rcu_dtor(ptr %v) {
entry:
  %rp = getelementptr i8, ptr @gab_rcu_tls, i64 0
  store atomic i64 0, ptr %rp release, align 8
  %armed = load i32, ptr @gab_rcu_tls_armed
  %is = icmp ne i32 %armed, 0
  br i1 %is, label %unreg, label %done
unreg:
  call void @gab_lock(ptr @gab_rcu_reg_lock)
  %nxp = getelementptr i8, ptr @gab_rcu_tls, i64 8
  %pvp = getelementptr i8, ptr @gab_rcu_tls, i64 16
  %nx = load ptr, ptr %nxp
  %pv = load ptr, ptr %pvp
  %first = icmp eq ptr %pv, null
  %pvn = getelementptr i8, ptr %pv, i64 8
  %from = select i1 %first, ptr @gab_rcu_reg_head, ptr %pvn
  store ptr %nx, ptr %from
  %last = icmp eq ptr %nx, null
  br i1 %last, label %out, label %back
back:
  %nxpv = getelementptr i8, ptr %nx, i64 16
  store ptr %pv, ptr %nxpv
  br label %out
out:
  store i32 0, ptr @gab_rcu_tls_armed
  call void @gab_unlock(ptr @gab_rcu_reg_lock)
  br label %done
done:
  ret void
}

define void @gab_rcu_ensure() {
entry:
  %armed = load i32, ptr @gab_rcu_tls_armed
  %is = icmp ne i32 %armed, 0
  br i1 %is, label %done, label %arm
arm:
  %mb = call i64 @gab_membar_ensure()
  %o = call i32 @pthread_once(ptr @gab_rcu_once, ptr @gab_rcu_make_key)
  %k = load i32, ptr @gab_rcu_key
  %s = call i32 @pthread_setspecific(i32 %k, ptr inttoptr (i64 1 to ptr))
  call void @gab_lock(ptr @gab_rcu_reg_lock)
  %nxp = getelementptr i8, ptr @gab_rcu_tls, i64 8
  %pvp = getelementptr i8, ptr @gab_rcu_tls, i64 16
  %old = load ptr, ptr @gab_rcu_reg_head
  store ptr %old, ptr %nxp
  store ptr null, ptr %pvp
  store ptr @gab_rcu_tls, ptr @gab_rcu_reg_head
  %empty = icmp eq ptr %old, null
  br i1 %empty, label %fin, label %back
back:
  %opv = getelementptr i8, ptr %old, i64 16
  store ptr @gab_rcu_tls, ptr %opv
  br label %fin
fin:
  store i32 1, ptr @gab_rcu_tls_armed
  call void @gab_unlock(ptr @gab_rcu_reg_lock)
  br label %done
done:
  ret void
}

define i64 @gab_reader_enter() {
entry:
  call void @gab_rcu_ensure()
  %nest = load i64, ptr @gab_rcu_tls_nest
  %n1 = add i64 %nest, 1
  store i64 %n1, ptr @gab_rcu_tls_nest
  %inner = icmp ne i64 %nest, 0
  br i1 %inner, label %nested, label %outer
nested:
  %g0 = load atomic i64, ptr @gab_rcu_gp monotonic, align 8
  ret i64 %g0
outer:
  %g = load atomic i64, ptr @gab_rcu_gp monotonic, align 8
;GAB_PLANT_RCU_1
  %rp = getelementptr i8, ptr @gab_rcu_tls, i64 0
  store atomic i64 %g, ptr %rp monotonic, align 8
  %mbst = load i64, ptr @gab_tls_membar
  %mbok = icmp eq i64 %mbst, 1
  br i1 %mbok, label %cfence, label %rfence
cfence:
  fence syncscope(\"singlethread\") seq_cst
  br label %done
rfence:
  fence seq_cst
  br label %done
done:
  ret i64 %g
}

define void @gab_reader_exit() {
entry:
  %nest = load i64, ptr @gab_rcu_tls_nest
  %n1 = sub i64 %nest, 1
  store i64 %n1, ptr @gab_rcu_tls_nest
  %inner = icmp ne i64 %n1, 0
  br i1 %inner, label %done, label %outer
outer:
;GAB_PLANT_RCU_2
  %rp = getelementptr i8, ptr @gab_rcu_tls, i64 0
  store atomic i64 0, ptr %rp release, align 8
  br label %done
done:
  ret void
}

define void @gab_rcu_membarrier() {
entry:
  %mb = call i64 @gab_membar_ensure()
  %ok = icmp eq i64 %mb, 1
  br i1 %ok, label %sys, label %fence
sys:
  %r = call i64 @syscall(i64 324, i64 8, i64 0)
  %rok = icmp eq i64 %r, 0
  br i1 %rok, label %done, label %again
again:
  %y = call i32 @sched_yield()
  br label %sys
fence:
  fence seq_cst
  br label %done
done:
  ret void
}

define void @gab_rcu_wait_now() {
entry:
  call void @gab_rcu_ensure()
  call void @gab_lock(ptr @gab_rcu_wait_lock)
  call void @gab_lock(ptr @gab_rcu_reg_lock)
  call void @gab_rcu_membarrier()
  %g0 = load atomic i64, ptr @gab_rcu_gp monotonic, align 8
  %g1 = add i64 %g0, 1
  store atomic i64 %g1, ptr @gab_rcu_gp release, align 8
;GAB_PLANT_RCU_3
  call void @gab_rcu_membarrier()
  %h0 = load ptr, ptr @gab_rcu_reg_head
  br label %head
head:
  %rp = phi ptr [ %h0, %entry ], [ %rn, %next ]
  %end = icmp eq ptr %rp, null
  br i1 %end, label %finalbar, label %check
check:
  %v = load atomic i64, ptr %rp acquire, align 8
  %zero = icmp eq i64 %v, 0
  br i1 %zero, label %next, label %cmp
cmp:
  %ge = icmp uge i64 %v, %g1
  br i1 %ge, label %next, label %yield
yield:
  %y = call i32 @sched_yield()
  br label %check
next:
  %rnp = getelementptr i8, ptr %rp, i64 8
  %rn = load ptr, ptr %rnp
  br label %head
finalbar:
  call void @gab_rcu_membarrier()
  call void @gab_unlock(ptr @gab_rcu_reg_lock)
  call void @gab_unlock(ptr @gab_rcu_wait_lock)
  ret void
}

@gab_rcu_ret_lock = global i32 0
@gab_rcu_ret_head = global i64 -1
@gab_rcu_ret_nodes = global [8192 x { ptr, ptr, i64 }] zeroinitializer
@gab_rcu_ret_free = global [8192 x i64] zeroinitializer
@gab_rcu_ret_free_n = global i64 0
@gab_rcu_ret_next = global i64 0

define void @gab_rcu_drain() {
entry:
  call void @gab_lock(ptr @gab_rcu_ret_lock)
  %head = load i64, ptr @gab_rcu_ret_head
  %none = icmp eq i64 %head, -1
  br i1 %none, label %unlocknone, label %detach
unlocknone:
  call void @gab_unlock(ptr @gab_rcu_ret_lock)
  ret void
detach:
  store i64 -1, ptr @gab_rcu_ret_head
  call void @gab_unlock(ptr @gab_rcu_ret_lock)
  call void @gab_rcu_wait_now()
  %curs = alloca i64
  store i64 %head, ptr %curs
  br label %whead
whead:
  %cur = load i64, ptr %curs
  %neg = icmp slt i64 %cur, 0
  br i1 %neg, label %done, label %wbody
wbody:
  %np = getelementptr [8192 x { ptr, ptr, i64 }], ptr @gab_rcu_ret_nodes, i64 0, i64 %cur
  %obj = load ptr, ptr %np
  %fp8 = getelementptr i8, ptr %np, i64 8
  %fn = load ptr, ptr %fp8
  %np16 = getelementptr i8, ptr %np, i64 16
  %nxt = load i64, ptr %np16
  call void %fn(ptr %obj)
  call void @gab_lock(ptr @gab_rcu_ret_lock)
  %fnn = load i64, ptr @gab_rcu_ret_free_n
  %stp = getelementptr [8192 x i64], ptr @gab_rcu_ret_free, i64 0, i64 %fnn
  store i64 %cur, ptr %stp
  %fnn1 = add i64 %fnn, 1
  store i64 %fnn1, ptr @gab_rcu_ret_free_n
  call void @gab_unlock(ptr @gab_rcu_ret_lock)
  store i64 %nxt, ptr %curs
  br label %whead
done:
  ret void
}

define void @gab_rcu_wait() {
entry:
  call void @gab_rcu_drain()
  call void @gab_rcu_wait_now()
  ret void
}

define void @gab_rcu_fini() {
entry:
  call void @gab_rcu_drain()
  ret void
}

define void @gab_rcu_retire(ptr %obj, ptr %fn) {
entry:
  %nest = load i64, ptr @gab_rcu_tls_nest
  %in = icmp ne i64 %nest, 0
  br i1 %in, label %append, label %drainfirst
drainfirst:
  call void @gab_rcu_drain()
  br label %append
append:
  call void @gab_lock(ptr @gab_rcu_ret_lock)
  %fnn = load i64, ptr @gab_rcu_ret_free_n
  %hasfree = icmp sgt i64 %fnn, 0
  br i1 %hasfree, label %pop, label %nextn
pop:
  %fnn1 = sub i64 %fnn, 1
  store i64 %fnn1, ptr @gab_rcu_ret_free_n
  %stp = getelementptr [8192 x i64], ptr @gab_rcu_ret_free, i64 0, i64 %fnn1
  %idxv = load i64, ptr %stp
  br label %gotn
nextn:
  %nx = load i64, ptr @gab_rcu_ret_next
  %full = icmp uge i64 %nx, 8192
  %nx1 = add i64 %nx, 1
  %nxf = select i1 %full, i64 %nx, i64 %nx1
  %idxf = select i1 %full, i64 -1, i64 %nx
  store i64 %nxf, ptr @gab_rcu_ret_next
  br label %gotn
gotn:
  %idx = phi i64 [ %idxv, %pop ], [ %idxf, %nextn ]
  %full2 = icmp slt i64 %idx, 0
  br i1 %full2, label %overflow, label %store
store:
  %np = getelementptr [8192 x { ptr, ptr, i64 }], ptr @gab_rcu_ret_nodes, i64 0, i64 %idx
  store ptr %obj, ptr %np
  %fp8 = getelementptr i8, ptr %np, i64 8
  store ptr %fn, ptr %fp8
  %head = load i64, ptr @gab_rcu_ret_head
  %np16 = getelementptr i8, ptr %np, i64 16
  store i64 %head, ptr %np16
  store i64 %idx, ptr @gab_rcu_ret_head
  call void @gab_unlock(ptr @gab_rcu_ret_lock)
  ret void
overflow:
  call void @gab_unlock(ptr @gab_rcu_ret_lock)
  %nest2 = load i64, ptr @gab_rcu_tls_nest
  %in2 = icmp ne i64 %nest2, 0
  br i1 %in2, label %leaked, label %syncfree
syncfree:
  call void @gab_rcu_wait_now()
  call void %fn(ptr %obj)
  br label %leaked
leaked:
  ret void
}

define void @gab_rcu_delay(i64 %step) {
entry:
  %ts = alloca { i64, i64 }
  %seedp = getelementptr i8, ptr @gab_rcu_tls_seed, i64 0
  %s0 = load i64, ptr %seedp
  %z = icmp eq i64 %s0, 0
  br i1 %z, label %seed, label %have0
seed:
  %self = call i64 @pthread_self()
  %now = call i64 @gab_clock_ns()
  %sx = xor i64 %self, %now
  %snew = add i64 %sx, 1
  store i64 %snew, ptr %seedp
  br label %have
have0:
  br label %have
have:
  %s = phi i64 [ %snew, %seed ], [ %s0, %have0 ]
  %next = mul i64 %s, 6364136223846793005
  %add = add i64 %next, 1442695040888963407
  store i64 %add, ptr %seedp
  %big = icmp ugt i64 %step, 999
  br i1 %big, label %longs, label %shorts
longs:
  br label %dosleep
shorts:
  %masked = and i64 %add, 65535
  br label %dosleep
dosleep:
  %ns = phi i64 [ 20000000, %longs ], [ %masked, %shorts ]
  store i64 0, ptr %ts
  %nsp = getelementptr { i64, i64 }, ptr %ts, i64 0, i32 1
  store i64 %ns, ptr %nsp
  %r = call i32 @nanosleep(ptr %ts, ptr null)
  ret void
}

define void @gab_sleep_until(i64 %until) {
entry:
  %ts = alloca { i64, i64 }
  br label %loop
loop:
  %now = call i64 @gab_clock_ns()
  %late = icmp sge i64 %now, %until
  br i1 %late, label %done, label %waitl
waitl:
  %rem = sub i64 %until, %now
  %sec = udiv i64 %rem, 1000000000
  %ns = urem i64 %rem, 1000000000
  store i64 %sec, ptr %ts
  %nsp = getelementptr { i64, i64 }, ptr %ts, i64 0, i32 1
  store i64 %ns, ptr %nsp
  %r = call i32 @nanosleep(ptr %ts, ptr null)
  br label %loop
done:
  ret void
}

; `channel.send` hands the value over and does not wait: the message goes to
; the channel's queue (a linked list of nodes under its lock word) and the
; sender returns. The receiver is outside the program, so nothing here waits.
define void @gab_chan_send(i64 %id, ptr %val, i64 %size) {
entry:
  %tot = add i64 %size, 16
  %node = call ptr @gab_alloc_must(i64 %tot)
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
; Locks sleep on their own word (futex, syscall 202 on x86-64 Linux:
; WAIT_PRIVATE is op 128, WAKE_PRIVATE is op 129). The word holds 0 (free),
; 1 (held) or 2 (held, perhaps with waiters asleep). Taking a free lock and
; giving back one nobody waits for is one instruction in the caller. A waiter
; takes the lock as 2, so the holder after it wakes the next one, and each
; release wakes one waiter only. Nobody spins: on four threads that take one
; lock all the time, spinning cost a third more time and three times the
; cycles, since the word moves between the cores while the holder needs it.
define void @gab_lock(ptr nonnull align 4 %w) alwaysinline {
entry:
  %r = cmpxchg ptr %w, i32 0, i32 1 acquire monotonic
  %ok = extractvalue { i32, i1 } %r, 1
  br i1 %ok, label %done, label %slow, !prof !{!\"branch_weights\", i32 2000, i32 1}
slow:
  call preserve_mostcc void @gab_lock_slow(ptr %w)
  br label %done
done:
  ret void
}

define internal preserve_mostcc void @gab_lock_slow(ptr nonnull align 4 %w) noinline {
entry:
  br label %take
take:
  %old = atomicrmw xchg ptr %w, i32 2 acquire
  %got = icmp eq i32 %old, 0
  br i1 %got, label %done, label %wait
wait:
  %s = call i64 @syscall(i64 202, ptr %w, i32 128, i32 2, ptr null, ptr null, i64 0)
  br label %take
done:
  ret void
}

define void @gab_unlock(ptr nonnull align 4 %w) alwaysinline {
entry:
  %old = atomicrmw xchg ptr %w, i32 0 release
  %wake = icmp eq i32 %old, 2
  br i1 %wake, label %dowake, label %done, !prof !{!\"branch_weights\", i32 1, i32 2000}
dowake:
  call preserve_mostcc void @gab_unlock_slow(ptr %w)
  br label %done
done:
  ret void
}

define internal preserve_mostcc void @gab_unlock_slow(ptr nonnull align 4 %w) noinline {
entry:
  %s = call i64 @syscall(i64 202, ptr %w, i32 129, i32 1, ptr null, ptr null, i64 0)
  ret void
}

; A reader/writer lock on the same word: 0 free, a positive count of
; readers, that count with bit 30 (1073741824) set while a writer waits
; (so new readers do not barge past it), and -1 a writer holding it. The
; last reader out wakes a waiting writer, as does every writer release;
; a waiter sleeps on the futex value it last saw.
define void @gab_rw_read_lock(ptr %w) {
entry:
  br label %try
try:
  %cur = load atomic i32, ptr %w monotonic, align 4
  %held = icmp eq i32 %cur, -1
  %waitbit = and i32 %cur, 1073741824
  %waiting = icmp ne i32 %waitbit, 0
  %blocked = or i1 %held, %waiting
  br i1 %blocked, label %spininit, label %claim
claim:
  %next = add i32 %cur, 1
  %r = cmpxchg ptr %w, i32 %cur, i32 %next acquire monotonic
  %ok = extractvalue { i32, i1 } %r, 1
  br i1 %ok, label %done, label %try
spininit:
  br label %spin
spin:
  %k = phi i32 [ 0, %spininit ], [ %k1, %dospin ]
  %k1 = add i32 %k, 1
  %cur2 = load atomic i32, ptr %w monotonic, align 4
  %held2 = icmp eq i32 %cur2, -1
  %wb2 = and i32 %cur2, 1073741824
  %wait2 = icmp ne i32 %wb2, 0
  %blocked2 = or i1 %held2, %wait2
  br i1 %blocked2, label %notfree, label %try
notfree:
  %more = icmp ult i32 %k1, 40
  br i1 %more, label %dospin, label %slow
dospin:
  call void @llvm.x86.sse2.pause()
  br label %spin
slow:
  %s = call i64 @syscall(i64 202, ptr %w, i32 128, i32 %cur2, ptr null, ptr null, i64 0)
  br label %try
done:
  ret void
}

define void @gab_rw_write_lock(ptr %w) {
entry:
  br label %try
try:
  %cur = load atomic i32, ptr %w monotonic, align 4
  %zero = icmp eq i32 %cur, 0
  br i1 %zero, label %claim0, label %checkwait
claim0:
  %r = cmpxchg ptr %w, i32 0, i32 -1 acquire monotonic
  %ok = extractvalue { i32, i1 } %r, 1
  br i1 %ok, label %done, label %try
checkwait:
  %claimable = icmp eq i32 %cur, 1073741824
  br i1 %claimable, label %claimw, label %announce
claimw:
  %r2 = cmpxchg ptr %w, i32 1073741824, i32 -1 acquire monotonic
  %ok2 = extractvalue { i32, i1 } %r2, 1
  br i1 %ok2, label %done, label %try
announce:
  %wb = and i32 %cur, 1073741824
  %haswb = icmp ne i32 %wb, 0
  br i1 %haswb, label %spininit, label %setwb
setwb:
  %ann = or i32 %cur, 1073741824
  %r3 = cmpxchg ptr %w, i32 %cur, i32 %ann monotonic monotonic
  %ok3 = extractvalue { i32, i1 } %r3, 1
  br i1 %ok3, label %spininit, label %try
spininit:
  br label %spin
spin:
  %k = phi i32 [ 0, %spininit ], [ %k1, %dospin ]
  %k1 = add i32 %k, 1
  %cur2 = load atomic i32, ptr %w monotonic, align 4
  %claimable2 = icmp eq i32 %cur2, 1073741824
  br i1 %claimable2, label %claimw2, label %notclaim
claimw2:
  %r4 = cmpxchg ptr %w, i32 1073741824, i32 -1 acquire monotonic
  %ok4 = extractvalue { i32, i1 } %r4, 1
  br i1 %ok4, label %done, label %try
notclaim:
  %more = icmp ult i32 %k1, 40
  br i1 %more, label %dospin, label %slow
dospin:
  call void @llvm.x86.sse2.pause()
  br label %spin
slow:
  %s = call i64 @syscall(i64 202, ptr %w, i32 128, i32 %cur2, ptr null, ptr null, i64 0)
  br label %try
done:
  ret void
}

define void @gab_rw_read_unlock(ptr %w) {
entry:
  %old = atomicrmw sub ptr %w, i32 1 acq_rel
  %wake = icmp eq i32 %old, 1073741825
  br i1 %wake, label %dowake, label %done
dowake:
  %s = call i64 @syscall(i64 202, ptr %w, i32 129, i32 2147483647, ptr null, ptr null, i64 0)
  br label %done
done:
  ret void
}

define void @gab_rw_write_unlock(ptr %w) {
entry:
  %old = atomicrmw xchg ptr %w, i32 0 release
  %s = call i64 @syscall(i64 202, ptr %w, i32 129, i32 2147483647, ptr null, ptr null, i64 0)
  ret void
}

; Sleeps while the word at %w matches %expected under %mask, until %deadline
; (nanoseconds, CLOCK_MONOTONIC). Returns 0 when the word changed, 1 at the deadline.
define i32 @gab_futex_wait(ptr %w, i32 %expected, i32 %mask, i64 %deadline) {
entry:
  %ts = alloca { i64, i64 }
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
  %p = call ptr @gab_alloc_must(i64 8)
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
  %buf = call ptr @gab_alloc_must(i64 %n)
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
  %domp2 = getelementptr i8, ptr %m, i64 40
  %domv = load i64, ptr %domp2
  %domt = trunc i64 %domv to i32
  store i32 %domt, ptr @gab_cur_dom
  %domt64 = zext i32 %domt to i64
  %domc9 = icmp uge i64 %domt64, 16
  %domcl9 = select i1 %domc9, i64 0, i64 %domt64
  %doff9 = mul i64 %domcl9, 13
  store i64 %doff9, ptr @gab_tls_domoff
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
  %mnull = icmp eq ptr %m, null
  br i1 %mnull, label %mfail, label %mgo
mfail:
  ret i32 1
mgo:
  store ptr %start, ptr %m
  %ap = getelementptr i8, ptr %m, i64 8
  store ptr %arg, ptr %ap
  %np = getelementptr i8, ptr %m, i64 16
  store ptr %name, ptr %np
  %ndp = getelementptr i8, ptr %m, i64 24
  store i64 %need, ptr %ndp
  %sdp = getelementptr i8, ptr %m, i64 32
  store i64 %szf, ptr %sdp
  %domp = getelementptr i8, ptr %m, i64 40
  %cd0 = load i32, ptr @gab_cur_dom
  %cdz = zext i32 %cd0 to i64
  store i64 %cdz, ptr %domp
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
  %mnull = icmp eq ptr %m, null
  br i1 %mnull, label %fail, label %mgo
mgo:
  store ptr %start, ptr %m
  %ap = getelementptr i8, ptr %m, i64 8
  store ptr %arg, ptr %ap
  %np = getelementptr i8, ptr %m, i64 16
  store ptr %name, ptr %np
  %ndp = getelementptr i8, ptr %m, i64 24
  store i64 %need, ptr %ndp
  %sdp = getelementptr i8, ptr %m, i64 32
  store i64 %szf, ptr %sdp
  %domp = getelementptr i8, ptr %m, i64 40
  %cd0 = load i32, ptr @gab_cur_dom
  %cdz = zext i32 %cd0 to i64
  store i64 %cdz, ptr %domp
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
    let plant = std::env::var("GAB_PLANT").unwrap_or_default();
    if plant == "rcu-epoch" {
        s = s.replace(";GAB_PLANT_RCU_1", "  call void @gab_rcu_delay(i64 1001)");
        s = s.replace(";GAB_PLANT_RCU_2", "");
        s = s.replace(";GAB_PLANT_RCU_3", "");
    } else if plant == "rcu-delay" {
        s = s.replace(";GAB_PLANT_RCU_1", "  call void @gab_rcu_delay(i64 1)");
        s = s.replace(";GAB_PLANT_RCU_2", "  call void @gab_rcu_delay(i64 2)");
        s = s.replace(";GAB_PLANT_RCU_3", "  call void @gab_rcu_delay(i64 3)");
    } else {
        s = s.replace(";GAB_PLANT_RCU_1", "");
        s = s.replace(";GAB_PLANT_RCU_2", "");
        s = s.replace(";GAB_PLANT_RCU_3", "");
    }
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
define ptr @gab_alloc_raw(i64 %n) {
entry:
  unreachable
}
define ptr @gab_alloc_must(i64 %n) {
entry:
  unreachable
}
define void @gab_pool_populate_all() {
entry:
  ret void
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
define i64 @gab_reader_enter() {
entry:
  ret i64 1
}
define void @gab_reader_exit() {
entry:
  ret void
}
define void @gab_rcu_wait() {
entry:
  ret void
}
define void @gab_rcu_retire(ptr %obj, ptr %fn) {
entry:
  ret void
}
define void @gab_rcu_delay(i64 %step) {
entry:
  ret void
}
"
}
