	.file	"a.c"
	.text
	.p2align 4
	.globl	scaled
	.type	scaled, @function
scaled:
.LFB0:
	.cfi_startproc
	movq	%rdx, %r8
	testq	%rcx, %rcx
	je	.L24
	leaq	-1(%rcx), %rdx
	cmpq	$2, %rdx
	jbe	.L9
	leaq	(%rdi,%rcx,4), %rax
	leaq	4(%r8), %r9
	cmpq	%rax, %r8
	setnb	%al
	cmpq	%r9, %rdi
	setnb	%r9b
	orb	%r9b, %al
	je	.L9
	movq	%rdi, %rax
	subq	%rsi, %rax
	subq	$4, %rax
	cmpq	$24, %rax
	jbe	.L9
	cmpq	$6, %rdx
	jbe	.L10
	movq	%rcx, %r9
	vbroadcastss	(%r8), %ymm1
	xorl	%eax, %eax
	shrq	$3, %r9
	movq	%r9, %rdx
	salq	$5, %rdx
	.p2align 5
	.p2align 4
	.p2align 3
.L5:
	vmovups	(%rsi,%rax), %ymm0
	vfmadd213ps	(%rdi,%rax), %ymm1, %ymm0
	vmovups	%ymm0, (%rdi,%rax)
	addq	$32, %rax
	cmpq	%rdx, %rax
	jne	.L5
	leaq	0(,%r9,8), %rax
	cmpq	%rax, %rcx
	je	.L22
	movq	%rcx, %rdx
	subq	%rax, %rdx
	leaq	-1(%rdx), %r9
	cmpq	$2, %r9
	jbe	.L26
	vzeroupper
.L4:
	vbroadcastss	(%r8), %xmm0
	vmovups	(%rdi,%rax,4), %xmm3
	movq	%rdx, %r9
	vfmadd132ps	(%rsi,%rax,4), %xmm3, %xmm0
	andq	$-4, %r9
	andl	$3, %edx
	vmovups	%xmm0, (%rdi,%rax,4)
	je	.L24
	addq	%r9, %rax
.L6:
	leaq	0(,%rax,4), %rdx
	vmovss	(%rsi,%rax,4), %xmm0
	leaq	1(%rax), %r9
	vmovss	(%rdi,%rdx), %xmm4
	vfmadd132ss	(%r8), %xmm4, %xmm0
	vmovss	%xmm0, (%rdi,%rdx)
	cmpq	%rcx, %r9
	jnb	.L24
	vmovss	4(%rsi,%rdx), %xmm0
	vmovss	4(%rdi,%rdx), %xmm5
	addq	$2, %rax
	vfmadd132ss	(%r8), %xmm5, %xmm0
	vmovss	%xmm0, 4(%rdi,%rdx)
	cmpq	%rcx, %rax
	jnb	.L24
	vmovss	8(%rsi,%rdx), %xmm0
	vmovss	8(%rdi,%rdx), %xmm6
	vfmadd132ss	(%r8), %xmm6, %xmm0
	vmovss	%xmm0, 8(%rdi,%rdx)
	ret
.L22:
	vzeroupper
.L24:
	ret
.L26:
	vzeroupper
	jmp	.L6
	.p2align 4,,10
	.p2align 3
.L9:
	xorl	%eax, %eax
	.p2align 5
	.p2align 4
	.p2align 3
.L7:
	vmovss	(%rsi,%rax,4), %xmm0
	vmovss	(%rdi,%rax,4), %xmm2
	vfmadd132ss	(%r8), %xmm2, %xmm0
	vmovss	%xmm0, (%rdi,%rax,4)
	addq	$1, %rax
	cmpq	%rax, %rcx
	jne	.L7
	ret
.L10:
	movq	%rcx, %rdx
	xorl	%eax, %eax
	jmp	.L4
	.cfi_endproc
.LFE0:
	.size	scaled, .-scaled
	.p2align 4
	.globl	scaled_r
	.type	scaled_r, @function
scaled_r:
.LFB1:
	.cfi_startproc
	movq	%rcx, %r8
	testq	%rcx, %rcx
	je	.L40
	vmovss	(%rdx), %xmm3
	leaq	-1(%rcx), %rax
	vbroadcastss	%xmm3, %ymm2
	cmpq	$6, %rax
	jbe	.L32
	shrq	$3, %rcx
	vmovaps	%ymm2, %ymm1
	xorl	%eax, %eax
	movq	%rcx, %rdx
	salq	$5, %rdx
	.p2align 5
	.p2align 4
	.p2align 3
.L30:
	vmovups	(%rsi,%rax), %ymm0
	vfmadd213ps	(%rdi,%rax), %ymm1, %ymm0
	vmovups	%ymm0, (%rdi,%rax)
	addq	$32, %rax
	cmpq	%rdx, %rax
	jne	.L30
	leaq	0(,%rcx,8), %rax
	cmpq	%rax, %r8
	je	.L39
.L29:
	movq	%r8, %rdx
	subq	%rax, %rdx
	leaq	-1(%rdx), %rcx
	cmpq	$2, %rcx
	jbe	.L31
	vmovups	(%rdi,%rax,4), %xmm4
	vfmadd132ps	(%rsi,%rax,4), %xmm4, %xmm2
	movq	%rdx, %rcx
	andq	$-4, %rcx
	andl	$3, %edx
	vmovups	%xmm2, (%rdi,%rax,4)
	je	.L39
	addq	%rcx, %rax
.L31:
	leaq	0(,%rax,4), %rdx
	vmovss	(%rsi,%rax,4), %xmm0
	leaq	1(%rax), %rcx
	vfmadd213ss	(%rdi,%rdx), %xmm3, %xmm0
	vmovss	%xmm0, (%rdi,%rdx)
	cmpq	%r8, %rcx
	jnb	.L39
	vmovss	4(%rsi,%rdx), %xmm0
	vfmadd213ss	4(%rdi,%rdx), %xmm3, %xmm0
	addq	$2, %rax
	vmovss	%xmm0, 4(%rdi,%rdx)
	cmpq	%r8, %rax
	jnb	.L39
	vmovss	8(%rdi,%rdx), %xmm5
	vfmadd132ss	8(%rsi,%rdx), %xmm5, %xmm3
	vmovss	%xmm3, 8(%rdi,%rdx)
	vzeroupper
	ret
	.p2align 4,,10
	.p2align 3
.L39:
	vzeroupper
.L40:
	ret
.L32:
	xorl	%eax, %eax
	jmp	.L29
	.cfi_endproc
.LFE1:
	.size	scaled_r, .-scaled_r
	.p2align 4
	.globl	row
	.type	row, @function
row:
.LFB2:
	.cfi_startproc
	testq	%r8, %r8
	je	.L82
	movq	%rcx, %r9
	testq	%rcx, %rcx
	je	.L82
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register 6
	pushq	%r15
	pushq	%r14
	.cfi_offset 15, -24
	.cfi_offset 14, -32
	leaq	0(,%rcx,4), %r14
	pushq	%r13
	.cfi_offset 13, -40
	leaq	-1(%rcx), %r13
	pushq	%r12
	pushq	%rbx
	.cfi_offset 12, -48
	.cfi_offset 3, -56
	movq	%rdx, %rbx
	movq	%rsi, %rdx
	leaq	(%rsi,%r8,4), %rsi
	movq	%rbx, %rax
	xorl	%r8d, %r8d
	andq	$-32, %rsp
	movq	%rsi, -8(%rsp)
	leaq	(%rdi,%r14), %rsi
	movq	%rsi, -16(%rsp)
	leaq	-4(%rdi), %rsi
	movq	%rsi, -24(%rsp)
	movq	%rcx, %rsi
	shrq	$3, %rsi
	movq	%rsi, -32(%rsp)
	salq	$5, %rsi
.L43:
	leaq	4(%rdx), %r10
	cmpq	$2, %r13
	jbe	.L56
.L55:
	leaq	4(%rdx), %r10
	cmpq	%r10, %rdi
	setnb	%cl
	cmpq	-16(%rsp), %rdx
	setnb	%r11b
	orb	%r11b, %cl
	je	.L56
	movq	-24(%rsp), %rcx
	subq	%rax, %rcx
	cmpq	$24, %rcx
	jbe	.L56
	cmpq	$6, %r13
	jbe	.L59
	vbroadcastss	(%rdx), %ymm1
	xorl	%ecx, %ecx
	.p2align 5
	.p2align 4
	.p2align 3
.L45:
	vmovups	(%rax,%rcx), %ymm0
	vfmadd213ps	(%rdi,%rcx), %ymm1, %ymm0
	vmovups	%ymm0, (%rdi,%rcx)
	addq	$32, %rcx
	cmpq	%rsi, %rcx
	jne	.L45
	movq	-32(%rsp), %rcx
	salq	$3, %rcx
	cmpq	%rcx, %r9
	je	.L49
	movq	%r9, %r11
	subq	%rcx, %r11
	leaq	-1(%r11), %r12
	cmpq	$2, %r12
	jbe	.L47
.L44:
	leaq	(%rcx,%r8), %r15
	vbroadcastss	(%rdx), %xmm0
	vmovups	(%rdi,%rcx,4), %xmm3
	movq	%r11, %r12
	vfmadd132ps	(%rbx,%r15,4), %xmm3, %xmm0
	andq	$-4, %r12
	andl	$3, %r11d
	vmovups	%xmm0, (%rdi,%rcx,4)
	je	.L48
	addq	%r12, %rcx
.L47:
	leaq	0(,%rcx,4), %r12
	leaq	(%rcx,%r8), %r15
	vmovss	(%rdx), %xmm0
	vmovss	(%rdi,%r12), %xmm4
	vfmadd132ss	(%rbx,%r15,4), %xmm4, %xmm0
	leaq	1(%rcx), %r11
	vmovss	%xmm0, (%rdi,%r12)
	cmpq	%r9, %r11
	jnb	.L49
	addq	%r8, %r11
	vmovss	(%rdx), %xmm0
	vmovss	4(%rdi,%r12), %xmm5
	addq	$2, %rcx
	vfmadd132ss	(%rbx,%r11,4), %xmm5, %xmm0
	vmovss	%xmm0, 4(%rdi,%r12)
	cmpq	%r9, %rcx
	jnb	.L49
	addq	%r8, %rcx
	vmovss	(%rdx), %xmm0
	vmovss	8(%rdi,%r12), %xmm6
	movq	%r10, %rdx
	vfmadd132ss	(%rbx,%rcx,4), %xmm6, %xmm0
	vmovss	%xmm0, 8(%rdi,%r12)
	cmpq	%r10, -8(%rsp)
	je	.L79
.L51:
	addq	%r9, %r8
	addq	%r14, %rax
	jmp	.L55
	.p2align 4,,10
	.p2align 3
.L49:
	movq	%r10, %rdx
	cmpq	-8(%rsp), %r10
	jne	.L51
.L79:
	vzeroupper
	leaq	-40(%rbp), %rsp
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	.cfi_remember_state
	.cfi_def_cfa 7, 8
	ret
	.p2align 4,,10
	.p2align 3
.L56:
	.cfi_restore_state
	xorl	%ecx, %ecx
	.p2align 5
	.p2align 4
	.p2align 3
.L52:
	vmovss	(%rdi,%rcx,4), %xmm2
	vmovss	(%rdx), %xmm0
	vfmadd132ss	(%rax,%rcx,4), %xmm2, %xmm0
	vmovss	%xmm0, (%rdi,%rcx,4)
	addq	$1, %rcx
	cmpq	%rcx, %r9
	jne	.L52
	movq	%r10, %rdx
	addq	%r9, %r8
	addq	%r14, %rax
	cmpq	%r10, -8(%rsp)
	jne	.L43
	jmp	.L79
	.p2align 4,,10
	.p2align 3
.L48:
	movq	%r10, %rdx
	cmpq	%r10, -8(%rsp)
	jne	.L51
	jmp	.L79
.L59:
	movq	%r9, %r11
	xorl	%ecx, %ecx
	jmp	.L44
.L82:
	.cfi_def_cfa 7, 8
	.cfi_restore 3
	.cfi_restore 6
	.cfi_restore 12
	.cfi_restore 13
	.cfi_restore 14
	.cfi_restore 15
	ret
	.cfi_endproc
.LFE2:
	.size	row, .-row
	.p2align 4
	.globl	row_r
	.type	row_r, @function
row_r:
.LFB3:
	.cfi_startproc
	testq	%r8, %r8
	je	.L119
	movq	%rcx, %r9
	testq	%rcx, %rcx
	je	.L119
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	movq	%rdx, %r10
	movq	%r8, %rax
	movq	%rsp, %rbp
	.cfi_def_cfa_register 6
	pushq	%r15
	pushq	%r14
	pushq	%r13
	pushq	%r12
	.cfi_offset 15, -24
	.cfi_offset 14, -32
	.cfi_offset 13, -40
	.cfi_offset 12, -48
	movq	%rsi, %r12
	pushq	%rbx
	andq	$-32, %rsp
	.cfi_offset 3, -56
	cmpq	$2, %r8
	jbe	.L122
	leaq	0(,%rcx,8), %rsi
	leaq	-3(%r8), %rcx
	xorl	%r8d, %r8d
	movq	%rax, -48(%rsp)
	shrq	%rcx
	movq	%rsi, -24(%rsp)
	leaq	2(%rcx,%rcx), %rsi
	movq	%r9, %rcx
	movq	%rsi, -8(%rsp)
	leaq	-1(%r9), %rsi
	shrq	$3, %rcx
	movq	%rsi, -16(%rsp)
	leaq	0(,%r9,4), %rsi
	movq	%rsi, -32(%rsp)
	xorl	%esi, %esi
	movq	%rcx, -40(%rsp)
	salq	$5, %rcx
	.p2align 4
	.p2align 3
.L94:
	vmovss	(%r12,%r8,4), %xmm5
	vmovss	4(%r12,%r8,4), %xmm6
	leaq	(%r9,%rsi), %r11
	vbroadcastss	%xmm5, %ymm4
	vbroadcastss	%xmm6, %ymm3
	cmpq	$6, -16(%rsp)
	jbe	.L123
	movq	-32(%rsp), %rax
	vmovaps	%ymm4, %ymm2
	vmovaps	%ymm3, %ymm1
	leaq	(%rdx,%rax), %rbx
	xorl	%eax, %eax
	.p2align 5
	.p2align 4
	.p2align 3
.L91:
	vmovups	(%rdx,%rax), %ymm0
	vfmadd213ps	(%rdi,%rax), %ymm2, %ymm0
	vfmadd231ps	(%rbx,%rax), %ymm1, %ymm0
	vmovups	%ymm0, (%rdi,%rax)
	addq	$32, %rax
	cmpq	%rcx, %rax
	jne	.L91
	movq	-40(%rsp), %rax
	salq	$3, %rax
	cmpq	%rax, %r9
	je	.L92
.L101:
	movq	%r9, %rbx
	subq	%rax, %rbx
	leaq	-1(%rbx), %r13
	cmpq	$2, %r13
	jbe	.L93
	leaq	(%rsi,%rax), %r15
	vmovups	(%rdi,%rax,4), %xmm7
	leaq	(%r11,%rax), %r14
	movq	%rbx, %r13
	vfmadd132ps	(%r10,%r15,4), %xmm7, %xmm4
	andq	$-4, %r13
	andl	$3, %ebx
	vfmadd132ps	(%r10,%r14,4), %xmm4, %xmm3
	vmovups	%xmm3, (%rdi,%rax,4)
	je	.L92
	addq	%r13, %rax
.L93:
	leaq	0(,%rax,4), %r13
	leaq	(%rsi,%rax), %r15
	vmovss	(%r10,%r15,4), %xmm0
	leaq	(%r11,%rax), %r14
	vfmadd213ss	(%rdi,%r13), %xmm5, %xmm0
	leaq	1(%rax), %rbx
	vfmadd231ss	(%r10,%r14,4), %xmm6, %xmm0
	vmovss	%xmm0, (%rdi,%r13)
	cmpq	%r9, %rbx
	jnb	.L92
	leaq	(%r11,%rbx), %r15
	addq	%rsi, %rbx
	addq	$2, %rax
	vmovss	(%r10,%rbx,4), %xmm0
	vfmadd213ss	4(%rdi,%r13), %xmm5, %xmm0
	vfmadd231ss	(%r10,%r15,4), %xmm6, %xmm0
	vmovss	%xmm0, 4(%rdi,%r13)
	cmpq	%r9, %rax
	jnb	.L92
	leaq	8(%rdi,%r13), %rbx
	leaq	(%r11,%rax), %r13
	addq	%rsi, %rax
	vmovss	(%rbx), %xmm7
	vfmadd132ss	(%r10,%rax,4), %xmm7, %xmm5
	vfmadd132ss	(%r10,%r13,4), %xmm5, %xmm6
	vmovss	%xmm6, (%rbx)
.L92:
	addq	$2, %r8
	leaq	(%r9,%r11), %rsi
	addq	-24(%rsp), %rdx
	cmpq	-8(%rsp), %r8
	jne	.L94
	movq	-48(%rsp), %rax
.L90:
	movq	-8(%rsp), %r11
	movq	%r9, %r8
	movq	-16(%rsp), %rbx
	shrq	$3, %r8
	movq	%r11, %rsi
	movq	%r8, %rcx
	imulq	%r9, %rsi
	salq	$5, %rcx
.L100:
	vmovss	(%r12,%r11,4), %xmm2
	cmpq	$6, %rbx
	jbe	.L103
.L97:
	vbroadcastss	%xmm2, %ymm1
	leaq	(%r10,%rsi,4), %r13
	xorl	%edx, %edx
	.p2align 5
	.p2align 4
	.p2align 3
.L96:
	vmovups	0(%r13,%rdx), %ymm0
	vfmadd213ps	(%rdi,%rdx), %ymm1, %ymm0
	vmovups	%ymm0, (%rdi,%rdx)
	addq	$32, %rdx
	cmpq	%rdx, %rcx
	jne	.L96
	leaq	0(,%r8,8), %rdx
	cmpq	%rdx, %r9
	je	.L124
.L95:
	movq	%r9, %r13
	subq	%rdx, %r13
	leaq	-1(%r13), %r14
	cmpq	$2, %r14
	jbe	.L98
	leaq	(%rsi,%rdx), %r15
	vmovups	(%rdi,%rdx,4), %xmm7
	vbroadcastss	%xmm2, %xmm0
	movq	%r13, %r14
	vfmadd132ps	(%r10,%r15,4), %xmm7, %xmm0
	andq	$-4, %r14
	andl	$3, %r13d
	vmovups	%xmm0, (%rdi,%rdx,4)
	je	.L99
	addq	%r14, %rdx
.L98:
	leaq	0(,%rdx,4), %r14
	leaq	(%rsi,%rdx), %r15
	vmovss	(%r10,%r15,4), %xmm0
	vfmadd213ss	(%rdi,%r14), %xmm2, %xmm0
	leaq	1(%rdx), %r13
	vmovss	%xmm0, (%rdi,%r14)
	cmpq	%r9, %r13
	jnb	.L99
	addq	%rsi, %r13
	addq	$2, %rdx
	vmovss	(%r10,%r13,4), %xmm0
	vfmadd213ss	4(%rdi,%r14), %xmm2, %xmm0
	vmovss	%xmm0, 4(%rdi,%r14)
	cmpq	%r9, %rdx
	jnb	.L99
	addq	%rsi, %rdx
	vmovss	8(%rdi,%r14), %xmm7
	vfmadd132ss	(%r10,%rdx,4), %xmm7, %xmm2
	vmovss	%xmm2, 8(%rdi,%r14)
.L99:
	addq	$1, %r11
	addq	%r9, %rsi
	cmpq	%rax, %r11
	jb	.L100
.L116:
	vzeroupper
	leaq	-40(%rbp), %rsp
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	.cfi_remember_state
	.cfi_def_cfa 7, 8
	ret
.L123:
	.cfi_restore_state
	xorl	%eax, %eax
	jmp	.L101
.L124:
	addq	$1, %r11
	cmpq	%rax, %r11
	jnb	.L116
	vmovss	(%r12,%r11,4), %xmm2
	addq	%r9, %rsi
	jmp	.L97
.L103:
	xorl	%edx, %edx
	jmp	.L95
.L119:
	.cfi_def_cfa 7, 8
	.cfi_restore 3
	.cfi_restore 6
	.cfi_restore 12
	.cfi_restore 13
	.cfi_restore 14
	.cfi_restore 15
	ret
.L122:
	.cfi_def_cfa 6, 16
	.cfi_offset 3, -56
	.cfi_offset 6, -16
	.cfi_offset 12, -48
	.cfi_offset 13, -40
	.cfi_offset 14, -32
	.cfi_offset 15, -24
	movq	$0, -8(%rsp)
	leaq	-1(%rcx), %rsi
	movq	%rsi, -16(%rsp)
	jmp	.L90
	.cfi_endproc
.LFE3:
	.size	row_r, .-row_r
	.p2align 4
	.globl	relax
	.type	relax, @function
relax:
.LFB4:
	.cfi_startproc
	vmovss	(%rdx), %xmm1
	vmovss	(%rdi), %xmm2
	vfmadd132ss	(%rsi), %xmm2, %xmm1
	vmovss	32(%rdi), %xmm0
	vmovss	4(%rdi), %xmm3
	vmovss	8(%rdi), %xmm4
	vmovss	12(%rdi), %xmm5
	vmovss	16(%rdi), %xmm6
	vmovss	%xmm1, (%rdi)
	vaddss	(%rsi), %xmm0, %xmm0
	vmovss	4(%rsi), %xmm1
	vmovss	%xmm0, 32(%rdi)
	vfmadd132ss	(%rdx), %xmm3, %xmm1
	vmovss	%xmm1, 4(%rdi)
	vaddss	4(%rsi), %xmm0, %xmm0
	vmovss	8(%rsi), %xmm1
	vmovss	%xmm0, 32(%rdi)
	vfmadd132ss	(%rdx), %xmm4, %xmm1
	vmovss	%xmm1, 8(%rdi)
	vaddss	8(%rsi), %xmm0, %xmm0
	vmovss	12(%rsi), %xmm1
	vmovss	%xmm0, 32(%rdi)
	vfmadd132ss	(%rdx), %xmm5, %xmm1
	vmovss	%xmm1, 12(%rdi)
	vaddss	12(%rsi), %xmm0, %xmm0
	vmovss	16(%rsi), %xmm1
	vmovss	%xmm0, 32(%rdi)
	vfmadd132ss	(%rdx), %xmm6, %xmm1
	vmovss	%xmm1, 16(%rdi)
	vaddss	16(%rsi), %xmm0, %xmm0
	vmovss	20(%rsi), %xmm1
	vmovss	%xmm0, 32(%rdi)
	vmovss	20(%rdi), %xmm7
	vfmadd132ss	(%rdx), %xmm7, %xmm1
	vmovss	24(%rdi), %xmm2
	vmovss	28(%rdi), %xmm3
	vmovss	%xmm1, 20(%rdi)
	vaddss	20(%rsi), %xmm0, %xmm0
	vmovss	24(%rsi), %xmm1
	vmovss	%xmm0, 32(%rdi)
	vfmadd132ss	(%rdx), %xmm2, %xmm1
	vmovss	%xmm1, 24(%rdi)
	vaddss	24(%rsi), %xmm0, %xmm0
	vmovss	28(%rsi), %xmm1
	vmovss	%xmm0, 32(%rdi)
	vfmadd132ss	(%rdx), %xmm3, %xmm1
	vmovss	%xmm1, 28(%rdi)
	vaddss	28(%rsi), %xmm0, %xmm0
	vmovss	%xmm0, 32(%rdi)
	ret
	.cfi_endproc
.LFE4:
	.size	relax, .-relax
	.p2align 4
	.globl	relax_r
	.type	relax_r, @function
relax_r:
.LFB5:
	.cfi_startproc
	vmovups	(%rsi), %ymm3
	vmovss	32(%rdi), %xmm0
	vaddss	%xmm3, %xmm0, %xmm0
	vshufps	$85, %xmm3, %xmm3, %xmm2
	vshufps	$255, %xmm3, %xmm3, %xmm1
	vaddss	%xmm2, %xmm0, %xmm0
	vunpckhps	%xmm3, %xmm3, %xmm2
	vaddss	%xmm2, %xmm0, %xmm0
	vaddss	%xmm1, %xmm0, %xmm0
	vextractf128	$0x1, %ymm3, %xmm1
	vshufps	$85, %xmm1, %xmm1, %xmm2
	vaddss	%xmm1, %xmm0, %xmm0
	vaddss	%xmm2, %xmm0, %xmm0
	vunpckhps	%xmm1, %xmm1, %xmm2
	vshufps	$255, %xmm1, %xmm1, %xmm1
	vaddss	%xmm2, %xmm0, %xmm0
	vbroadcastss	(%rdx), %ymm2
	vfmadd213ps	(%rdi), %ymm3, %ymm2
	vaddss	%xmm0, %xmm1, %xmm1
	vmovups	%ymm2, (%rdi)
	vmovss	%xmm1, 32(%rdi)
	vzeroupper
	ret
	.cfi_endproc
.LFE5:
	.size	relax_r, .-relax_r
	.ident	"GCC: (GNU) 16.2.1 20260810"
	.section	.note.GNU-stack,"",@progbits
