	.file	"a.3fdfbcbfa9f692f3-cgu.0"
	.section	.text._RNvXsf_NtCs4NRVxsYgnAr_4core5sliceNtB5_19GetDisjointMutErrorNtNtB7_3fmt5Debug3fmt,"ax",@progbits
	.p2align	4
	.type	_RNvXsf_NtCs4NRVxsYgnAr_4core5sliceNtB5_19GetDisjointMutErrorNtNtB7_3fmt5Debug3fmt,@function
_RNvXsf_NtCs4NRVxsYgnAr_4core5sliceNtB5_19GetDisjointMutErrorNtNtB7_3fmt5Debug3fmt:
	.cfi_startproc
	movq	%rsi, %rax
	movzbl	(%rdi), %ecx
	leaq	16(,%rcx,2), %rdx
	leaq	.Lanon.f1f74b593a6511eb02038ff587b3011f.3(%rip), %rdi
	leaq	.Lanon.f1f74b593a6511eb02038ff587b3011f.2(%rip), %rsi
	testl	%ecx, %ecx
	cmovneq	%rdi, %rsi
	movq	%rax, %rdi
	jmpq	*_RNvMsa_NtCs4NRVxsYgnAr_4core3fmtNtB5_9Formatter9write_str@GOTPCREL(%rip)
.Lfunc_end0:
	.size	_RNvXsf_NtCs4NRVxsYgnAr_4core5sliceNtB5_19GetDisjointMutErrorNtNtB7_3fmt5Debug3fmt, .Lfunc_end0-_RNvXsf_NtCs4NRVxsYgnAr_4core5sliceNtB5_19GetDisjointMutErrorNtNtB7_3fmt5Debug3fmt
	.cfi_endproc

	.section	.text.edges,"ax",@progbits
	.globl	edges
	.p2align	4
	.type	edges,@function
edges:
	.cfi_startproc
	pushq	%rax
	.cfi_def_cfa_offset 16
	testq	%rcx, %rcx
	je	.LBB1_4
	leaq	(%rcx,%rcx,2), %rax
	leaq	(%rdx,%rax,8), %rax
	jmp	.LBB1_2
	.p2align	4
.LBB1_7:
	vmovss	16(%rdx), %xmm0
	leaq	(%rcx,%rcx,8), %rcx
	leaq	(%r8,%r8,8), %r8
	vmovups	(%rdi,%r8,4), %ymm1
	vaddss	32(%rdi,%rcx,4), %xmm1, %xmm2
	vaddss	4(%rdi,%r8,4), %xmm2, %xmm2
	vaddss	8(%rdi,%r8,4), %xmm2, %xmm2
	vaddss	12(%rdi,%r8,4), %xmm2, %xmm2
	vaddss	16(%rdi,%r8,4), %xmm2, %xmm2
	vaddss	20(%rdi,%r8,4), %xmm2, %xmm2
	vaddss	24(%rdi,%r8,4), %xmm2, %xmm2
	vbroadcastss	%xmm0, %ymm0
	vmulps	%ymm1, %ymm0, %ymm0
	vaddps	(%rdi,%rcx,4), %ymm0, %ymm0
	vaddss	28(%rdi,%r8,4), %xmm2, %xmm1
	vmovups	%ymm0, (%rdi,%rcx,4)
	vmovss	%xmm1, 32(%rdi,%rcx,4)
.LBB1_3:
	addq	$24, %rdx
	cmpq	%rax, %rdx
	je	.LBB1_4
.LBB1_2:
	movq	(%rdx), %rcx
	movq	8(%rdx), %r8
	cmpq	%r8, %rcx
	je	.LBB1_3
	cmpq	%rsi, %rcx
	jae	.LBB1_8
	cmpq	%rsi, %r8
	jb	.LBB1_7
.LBB1_8:
	movb	$0, 7(%rsp)
	leaq	.Lanon.f1f74b593a6511eb02038ff587b3011f.1(%rip), %rdi
	leaq	.Lanon.f1f74b593a6511eb02038ff587b3011f.0(%rip), %rcx
	leaq	.Lanon.f1f74b593a6511eb02038ff587b3011f.5(%rip), %r8
	leaq	7(%rsp), %rdx
	movl	$43, %esi
	vzeroupper
	callq	*_RNvNtCs4NRVxsYgnAr_4core6result13unwrap_failed@GOTPCREL(%rip)
.LBB1_4:
	popq	%rax
	.cfi_def_cfa_offset 8
	vzeroupper
	retq
.Lfunc_end1:
	.size	edges, .Lfunc_end1-edges
	.cfi_endproc

	.section	.text.relax,"ax",@progbits
	.globl	relax
	.p2align	4
	.type	relax,@function
relax:
	.cfi_startproc
	vmovups	(%rsi), %ymm0
	vaddss	32(%rdi), %xmm0, %xmm1
	vaddss	4(%rsi), %xmm1, %xmm1
	vaddss	8(%rsi), %xmm1, %xmm1
	vaddss	12(%rsi), %xmm1, %xmm1
	vaddss	16(%rsi), %xmm1, %xmm1
	vaddss	20(%rsi), %xmm1, %xmm1
	vaddss	24(%rsi), %xmm1, %xmm1
	vbroadcastss	(%rdx), %ymm2
	vmulps	%ymm2, %ymm0, %ymm0
	vaddps	(%rdi), %ymm0, %ymm0
	vaddss	28(%rsi), %xmm1, %xmm1
	vmovups	%ymm0, (%rdi)
	vmovss	%xmm1, 32(%rdi)
	vzeroupper
	retq
.Lfunc_end2:
	.size	relax, .Lfunc_end2-relax
	.cfi_endproc

	.section	.text.row,"ax",@progbits
	.globl	row
	.p2align	4
	.type	row,@function
row:
	.cfi_startproc
	pushq	%rbp
	.cfi_def_cfa_offset 16
	pushq	%r15
	.cfi_def_cfa_offset 24
	pushq	%r14
	.cfi_def_cfa_offset 32
	pushq	%r13
	.cfi_def_cfa_offset 40
	pushq	%r12
	.cfi_def_cfa_offset 48
	pushq	%rbx
	.cfi_def_cfa_offset 56
	pushq	%rax
	.cfi_def_cfa_offset 64
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	testq	%rcx, %rcx
	je	.LBB3_11
	testq	%rsi, %rsi
	je	.LBB3_11
	leaq	-1(%rsi), %r10
	leaq	96(%r8), %r11
	leaq	(,%rsi,4), %rbx
	xorl	%r12d, %r12d
	xorl	%r13d, %r13d
	xorl	%ebp, %ebp
	.p2align	4
.LBB3_3:
	cmpq	%r13, %r9
	movq	%r13, %rax
	cmovaq	%r9, %rax
	addq	%r12, %rax
	cmpq	%r10, %rax
	cmovaeq	%r10, %rax
	movq	%rsi, %r15
	imulq	%rbp, %r15
	movq	%r9, %r14
	subq	%r15, %r14
	movl	$0, %r15d
	cmovbq	%r15, %r14
	cmpq	%r10, %r14
	cmovaeq	%r10, %r14
	incq	%r14
	movl	$0, %r15d
	cmpq	$33, %r14
	jb	.LBB3_7
	movq	%rbx, %r10
	movl	%r14d, %r15d
	andl	$31, %r15d
	movl	$32, %ebx
	cmoveq	%rbx, %r15
	subq	%r15, %r14
	vbroadcastss	(%rdx,%rbp,4), %ymm0
	subq	%r15, %rax
	incq	%rax
	xorl	%r15d, %r15d
	.p2align	4
.LBB3_5:
	vmulps	-96(%r11,%r15,4), %ymm0, %ymm1
	vmulps	-64(%r11,%r15,4), %ymm0, %ymm2
	vmulps	-32(%r11,%r15,4), %ymm0, %ymm3
	vmulps	(%r11,%r15,4), %ymm0, %ymm4
	vaddps	(%rdi,%r15,4), %ymm1, %ymm1
	vaddps	32(%rdi,%r15,4), %ymm2, %ymm2
	vaddps	64(%rdi,%r15,4), %ymm3, %ymm3
	vaddps	96(%rdi,%r15,4), %ymm4, %ymm4
	vmovups	%ymm1, (%rdi,%r15,4)
	vmovups	%ymm2, 32(%rdi,%r15,4)
	vmovups	%ymm3, 64(%rdi,%r15,4)
	vmovups	%ymm4, 96(%rdi,%r15,4)
	addq	$32, %r15
	cmpq	%r15, %rax
	jne	.LBB3_5
	movq	%r14, %r15
	movq	%r10, %rbx
	leaq	-1(%rsi), %r10
.LBB3_7:
	leaq	1(%rbp), %r14
	.p2align	4
.LBB3_8:
	leaq	(%r15,%r13), %rax
	cmpq	%r9, %rax
	jae	.LBB3_12
	vmovss	(%rdx,%rbp,4), %xmm0
	vmulss	(%r8,%r15,4), %xmm0, %xmm0
	vaddss	(%rdi,%r15,4), %xmm0, %xmm0
	vmovss	%xmm0, (%rdi,%r15,4)
	incq	%r15
	cmpq	%r15, %rsi
	jne	.LBB3_8
	addq	%rbx, %r11
	addq	%rsi, %r13
	subq	%rsi, %r12
	addq	%rbx, %r8
	movq	%r14, %rbp
	cmpq	%rcx, %r14
	jne	.LBB3_3
.LBB3_11:
	addq	$8, %rsp
	.cfi_def_cfa_offset 56
	popq	%rbx
	.cfi_def_cfa_offset 48
	popq	%r12
	.cfi_def_cfa_offset 40
	popq	%r13
	.cfi_def_cfa_offset 32
	popq	%r14
	.cfi_def_cfa_offset 24
	popq	%r15
	.cfi_def_cfa_offset 16
	popq	%rbp
	.cfi_def_cfa_offset 8
	vzeroupper
	retq
.LBB3_12:
	.cfi_def_cfa_offset 64
	leaq	.Lanon.f1f74b593a6511eb02038ff587b3011f.6(%rip), %rdx
	movq	%rax, %rdi
	movq	%r9, %rsi
	vzeroupper
	callq	*_RNvNtCs4NRVxsYgnAr_4core9panicking18panic_bounds_check@GOTPCREL(%rip)
.Lfunc_end3:
	.size	row, .Lfunc_end3-row
	.cfi_endproc

	.section	.text.scaled,"ax",@progbits
	.globl	scaled
	.p2align	4
	.type	scaled,@function
scaled:
	.cfi_startproc
	cmpq	%rcx, %rsi
	jne	.LBB4_15
	testq	%rsi, %rsi
	je	.LBB4_14
	vmovss	(%r8), %xmm0
	cmpq	$4, %rsi
	jae	.LBB4_5
	xorl	%eax, %eax
	jmp	.LBB4_4
.LBB4_5:
	movabsq	$2305843009213693920, %rcx
	cmpq	$32, %rsi
	jae	.LBB4_7
	xorl	%eax, %eax
	jmp	.LBB4_11
.LBB4_7:
	movq	%rsi, %rax
	andq	%rcx, %rax
	vbroadcastss	%xmm0, %ymm1
	leaq	(,%rsi,4), %r8
	andq	$-128, %r8
	xorl	%r9d, %r9d
	.p2align	4
.LBB4_8:
	vmulps	(%rdx,%r9), %ymm1, %ymm2
	vmulps	32(%rdx,%r9), %ymm1, %ymm3
	vmulps	64(%rdx,%r9), %ymm1, %ymm4
	vmulps	96(%rdx,%r9), %ymm1, %ymm5
	vaddps	(%rdi,%r9), %ymm2, %ymm2
	vaddps	32(%rdi,%r9), %ymm3, %ymm3
	vaddps	64(%rdi,%r9), %ymm4, %ymm4
	vaddps	96(%rdi,%r9), %ymm5, %ymm5
	vmovups	%ymm2, (%rdi,%r9)
	vmovups	%ymm3, 32(%rdi,%r9)
	vmovups	%ymm4, 64(%rdi,%r9)
	vmovups	%ymm5, 96(%rdi,%r9)
	subq	$-128, %r9
	cmpq	%r9, %r8
	jne	.LBB4_8
	cmpq	%rax, %rsi
	je	.LBB4_14
	testb	$28, %sil
	je	.LBB4_4
.LBB4_11:
	movq	%rax, %r8
	addq	$28, %rcx
	movq	%rcx, %rax
	andq	%rsi, %rax
	vbroadcastss	%xmm0, %xmm1
	.p2align	4
.LBB4_12:
	vmulps	(%rdx,%r8,4), %xmm1, %xmm2
	vaddps	(%rdi,%r8,4), %xmm2, %xmm2
	vmovups	%xmm2, (%rdi,%r8,4)
	addq	$4, %r8
	cmpq	%r8, %rax
	jne	.LBB4_12
	jmp	.LBB4_13
.LBB4_15:
	pushq	%rax
	.cfi_def_cfa_offset 16
	leaq	.Lanon.f1f74b593a6511eb02038ff587b3011f.7(%rip), %rdi
	leaq	.Lanon.f1f74b593a6511eb02038ff587b3011f.8(%rip), %rdx
	movl	$36, %esi
	callq	*_RNvNtCs4NRVxsYgnAr_4core9panicking5panic@GOTPCREL(%rip)
.LBB4_4:
	.cfi_def_cfa_offset 8
	vmulss	(%rdx,%rax,4), %xmm0, %xmm1
	vaddss	(%rdi,%rax,4), %xmm1, %xmm1
	vmovss	%xmm1, (%rdi,%rax,4)
	incq	%rax
.LBB4_13:
	cmpq	%rax, %rsi
	jne	.LBB4_4
.LBB4_14:
	vzeroupper
	retq
.Lfunc_end4:
	.size	scaled, .Lfunc_end4-scaled
	.cfi_endproc

	.type	.Lanon.f1f74b593a6511eb02038ff587b3011f.0,@object
	.section	.data.rel.ro..Lanon.f1f74b593a6511eb02038ff587b3011f.0,"aw",@progbits
	.p2align	3, 0x0
.Lanon.f1f74b593a6511eb02038ff587b3011f.0:
	.asciz	"\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\001\000\000\000\000\000\000"
	.quad	_RNvXsf_NtCs4NRVxsYgnAr_4core5sliceNtB5_19GetDisjointMutErrorNtNtB7_3fmt5Debug3fmt
	.size	.Lanon.f1f74b593a6511eb02038ff587b3011f.0, 32

	.type	.Lanon.f1f74b593a6511eb02038ff587b3011f.1,@object
	.section	.rodata..Lanon.f1f74b593a6511eb02038ff587b3011f.1,"a",@progbits
.Lanon.f1f74b593a6511eb02038ff587b3011f.1:
	.ascii	"called `Result::unwrap()` on an `Err` value"
	.size	.Lanon.f1f74b593a6511eb02038ff587b3011f.1, 43

	.type	.Lanon.f1f74b593a6511eb02038ff587b3011f.2,@object
	.section	.rodata.cst16,"aM",@progbits,16
.Lanon.f1f74b593a6511eb02038ff587b3011f.2:
	.ascii	"IndexOutOfBounds"
	.size	.Lanon.f1f74b593a6511eb02038ff587b3011f.2, 16

	.type	.Lanon.f1f74b593a6511eb02038ff587b3011f.3,@object
	.section	.rodata..Lanon.f1f74b593a6511eb02038ff587b3011f.3,"a",@progbits
.Lanon.f1f74b593a6511eb02038ff587b3011f.3:
	.ascii	"OverlappingIndices"
	.size	.Lanon.f1f74b593a6511eb02038ff587b3011f.3, 18

	.type	.Lanon.f1f74b593a6511eb02038ff587b3011f.4,@object
	.section	.rodata.str1.1,"aMS",@progbits,1
.Lanon.f1f74b593a6511eb02038ff587b3011f.4:
	.asciz	"a.rs"
	.size	.Lanon.f1f74b593a6511eb02038ff587b3011f.4, 5

	.type	.Lanon.f1f74b593a6511eb02038ff587b3011f.5,@object
	.section	.data.rel.ro..Lanon.f1f74b593a6511eb02038ff587b3011f.5,"aw",@progbits
	.p2align	3, 0x0
.Lanon.f1f74b593a6511eb02038ff587b3011f.5:
	.quad	.Lanon.f1f74b593a6511eb02038ff587b3011f.4
	.asciz	"\004\000\000\000\000\000\000\000\006\000\000\000\206\000\000"
	.size	.Lanon.f1f74b593a6511eb02038ff587b3011f.5, 24

	.type	.Lanon.f1f74b593a6511eb02038ff587b3011f.6,@object
	.section	.data.rel.ro..Lanon.f1f74b593a6511eb02038ff587b3011f.6,"aw",@progbits
	.p2align	3, 0x0
.Lanon.f1f74b593a6511eb02038ff587b3011f.6:
	.quad	.Lanon.f1f74b593a6511eb02038ff587b3011f.4
	.asciz	"\004\000\000\000\000\000\000\000\003\000\000\000y\000\000"
	.size	.Lanon.f1f74b593a6511eb02038ff587b3011f.6, 24

	.type	.Lanon.f1f74b593a6511eb02038ff587b3011f.7,@object
	.section	.rodata..Lanon.f1f74b593a6511eb02038ff587b3011f.7,"a",@progbits
.Lanon.f1f74b593a6511eb02038ff587b3011f.7:
	.ascii	"assertion failed: t.len() == x.len()"
	.size	.Lanon.f1f74b593a6511eb02038ff587b3011f.7, 36

	.type	.Lanon.f1f74b593a6511eb02038ff587b3011f.8,@object
	.section	.data.rel.ro..Lanon.f1f74b593a6511eb02038ff587b3011f.8,"aw",@progbits
	.p2align	3, 0x0
.Lanon.f1f74b593a6511eb02038ff587b3011f.8:
	.quad	.Lanon.f1f74b593a6511eb02038ff587b3011f.4
	.asciz	"\004\000\000\000\000\000\000\000\002\000\000\000;\000\000"
	.size	.Lanon.f1f74b593a6511eb02038ff587b3011f.8, 24

	.ident	"rustc version 1.97.1 (8bab26f4f 2026-07-14)"
	.section	".note.GNU-stack","",@progbits
