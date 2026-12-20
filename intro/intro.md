---
title: "Balancing Scales with Zeros: Every Weighing Matrix up to Order 144"
description: "A plain-language companion introduction to All Weighing Matrices of Order at Most 144."
author: "Michaël Perreault"
date: "2026-12-20"
format: "article"
mainfont: "Latin Modern Roman"
mainfontoptions: "SmallCapsFont=Latin Modern Roman Caps"
sansfont: "Latin Modern Sans"
monofont: "DejaVu Sans Mono"
greekfont: "cmunrm.otf"
greekfontoptions: "BoldFont=cmunbx.otf,ItalicFont=cmunti.otf,BoldItalicFont=cmunbi.otf"
toc: false
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header_title: "Balancing Scales with Zeros"
---

**Abstract.** This companion introduction explains the ideas behind *All Weighing Matrices of Order at Most 144*. We describe what a weighing matrix is, why the question "which sizes and weights exist?" is a natural relative of the Hadamard conjecture, which cases were, as far as we found, still open below order 150 in December 2026, and how a randomized search, an exact checker and the Lean proof assistant together settle every weight at the orders 116, 124, 132, 136 and 140.

**Keywords.** Weighing matrices; Hadamard conjecture; Goethals-Seidel array; simulated annealing; exact verification; Lean 4.

*Version 1.1, 2026-12-20. Concept DOI: https://doi.org/10.5281/zenodo.25026357. This text is licensed under CC BY 4.0.*

# Weighing with a two-pan balance {#sec.balance}

Suppose you want to know the weights of $n$ small objects, and you own a two-pan balance. You could weigh each object on its own, once. But every reading carries a small random error, and there is a better plan: in each weighing put some objects on the left pan, some on the right, and leave the rest off the scale. Record the plan as a row of numbers, $+1$ for left, $-1$ for right and $0$ for off. After $n$ weighings the plan is an $n \times n$ table $W$ of entries $0$, $1$ and $-1$.

The plan is easiest to undo when its rows are *orthogonal*: the dot product of any two different rows is zero. If moreover every row uses exactly $k$ objects, then
$$
W W^{\mathsf T} = k I ,
$$
where $I$ is the identity matrix, and solving for the weights takes nothing more than multiplying by $W^{\mathsf T}$ and dividing by $k$. Each error is then averaged over $k$ weighings instead of one. Such a table is called a *weighing matrix* $W(n,k)$: $n$ is its *order* and $k$ its *weight*. A small example of order 4 and weight 3 is
$$
\begin{pmatrix}
0 & 1 & 1 & 1 \\
-1 & 0 & 1 & -1 \\
-1 & -1 & 0 & 1 \\
-1 & 1 & -1 & 0
\end{pmatrix}.
$$
Check any two rows: three products, adding up to zero.

When there are no zeros at all ($k = n$) the table is a *Hadamard matrix*. Hadamard matrices are believed to exist for every order divisible by 4, but this is the famous Hadamard conjecture, open for well over a century. The more general *weighing matrix conjecture* says that for every order $n$ divisible by 4 and every weight $k$ from $0$ to $n$ some $W(n,k)$ exists (see the survey [CK07]). Since it contains the Hadamard conjecture it cannot be settled in general by today's methods. What can be done is to settle it one order at a time.

# Where things stood {#sec.status}

To *close* an order $n$ means to give a $W(n,k)$ for every one of the $n + 1$ weights. In October 2026 Macías-Quintero [MQ26] posted a preprint with explicit tables closing every order divisible by 4 up to 108. Above that, a 1993 paper of Koukouvinos and Seberry [KS93] closes the orders 112, 120, 128 and 144 by algebraic families of orthogonal designs. That left five orders below 144 that, as far as we could find, nobody had closed: 116, 124, 132, 136 and 140. Each was missing dozens of weights, mostly odd and even weights in the upper half of the range.

Why is the upper half hard? Small weights can be built by gluing smaller matrices together, for example by placing two smaller weighing matrices of the same weight along the diagonal. Weight $n$ and weight $n - 1$ have their own classical constructions. But a weight like $k = 126$ at order 140, with only 14 zeros in each row, admits no such shortcut: there is no way to obtain it from smaller orders, because the natural half-size candidate $W(70,63)$ is known to be impossible (at order 70 the weight must be a sum of two squares, and 63 is not).

# Four short sequences instead of a big table {#sec.gs}

A table of order 140 has 19600 entries, far too many to search directly. In 1967 Goethals and Seidel [GS67] found a way to build such a table from just four short sequences $A$, $B$, $C$, $D$ of length $m = n/4$, here 35, with entries $0$, $\pm 1$. The four sequences are arranged in a fixed pattern of sixteen blocks, each block a cyclic shift pattern of one sequence. Orthogonality of the whole table then reduces to one condition on the sequences: for every cyclic shift $s \ne 0$, the sum
$$
\sum_{t} \bigl( A_t A_{t+s} + B_t B_{t+s} + C_t C_{t+s} + D_t D_{t+s} \bigr)
$$
must vanish, and for $s = 0$ it must equal $k$. Instead of $19600$ unknowns there are now $140$, and instead of checking $9730$ pairs of rows we check $17$ shifts.

This classical idea also has a limit. A short counting argument with remainders modulo 2 and modulo 4 shows that when $m$ is even, four such sequences can never give weight $n - 1$ (an obstruction also noted in [MQ26]). That is why, at order 136, we used a different classical object for that one weight: the matrix of quadratic residues found by Paley in 1933 [Pal33], doubled once.

# Searching, and a trick with zeros {#sec.search}

To find the sequences we used *simulated annealing*. Start from random sequences with the right number of zeros and the right sums; measure how far the shift sums are from zero; then repeatedly swap two entries inside one sequence, keeping the swap if it helps and sometimes even if it hurts, so that the search does not get stuck. A careful implementation updates the error after a swap in about $m$ steps, so millions of swaps per second are possible, and a version for graphics cards runs thousands of searches side by side.

For most weights this found sequences within seconds or minutes. A few weights near the top resisted for a long time, $W(140,126)$ above all. A heuristic that helped in our graphics-card run was to restrict in advance *where the zeros go*. With $k = 126$ there are only 14 zeros in total across the four sequences, and forcing at least 12 of them into a single sequence produced a witness in about half a minute on one graphics card, after more than half an hour of unfiltered search had failed. Figure 1 shows the resulting matrix.

```{=latex}
\makeatletter\let\shsavedfps\fps@figure\def\fps@figure{H}\makeatother
```

![Left: the weighing matrix $W(140,126)$ built from our four sequences of length 35; orange is $+1$, blue is $-1$, white is $0$. Right: the product $W W^{\mathsf T}$, which is $126$ on the diagonal (black) and $0$ everywhere else (white).](figures/fig_intro_w140_126.png){width=75%}

```{=latex}
\makeatletter\let\fps@figure\shsavedfps\makeatother
```

<!-- audio-description
Here in Figure 1 we see two square images side by side. The left one is a 140 by 140 mosaic of orange, blue and white pixels (orange for +1, blue for -1, white for 0), the weighing matrix built from four sequences of length 35, with a visible pattern of sixteen blocks. The right one is the product of the matrix with its transpose: a single black diagonal line on a white background, because every row has 126 nonzero entries and any two different rows are orthogonal.
-->

Figure 1 displays the sixteen-block circulant pattern of $W(140,126)$ on the left and its clean diagonal product $W W^{\mathsf T} = 126 I$ on the right. While concentrating the zeros into one sequence produced this witness in an unrepeated graphics-card run, a controlled follow-up benchmark on a single CPU core did not reproduce it as a confirmed speedup, so we report that rule strictly as an exploratory heuristic.

# Making sure it is right {#sec.check}

A search program can have bugs, so its answers are checked twice, by tools that know nothing about the search. A short script rebuilds every full matrix in exact integer arithmetic and multiplies it by its transpose. And the result at the five new orders is a theorem of the Lean proof assistant [MU21] with its mathematics library Mathlib [Mat20]. Lean contains a general proof that the Goethals-Seidel pattern works whenever the shift condition holds; for each of the 646 nonzero sets of sequences, Lean's small trusted kernel computes the shift sums itself. The final statement says, in plain matrix language, that for each of the five orders and every weight there is a table of zeros and signs with $W W^{\mathsf T} = k I$. It uses only the three standard axioms of Lean's logic and no unverified shortcuts. The earlier orders up to 108 from the preprint [MQ26] are re-checked by an exact integer script rather than formalized in Lean, while orders 112, 120, 128 and 144 rest on the published theorems of [KS93].

# What is new, and what is not {#sec.new}

Many of the 653 order and weight pairs at the five orders could have been built before, by combining smaller matrices or by known families. We wrote a program to test every pair against these routes, generously assuming every smaller matrix that might exist. For 194 pairs no route was found. A search of the literature and the main preprint servers on 9 December 2026 found no earlier construction for them either; we call them candidate new and would be glad to learn of earlier work. The next order, 148, is not finished: 12 weights are still missing there.

# Use of AI {#sec.ai .unnumbered}

Claude (Anthropic) and Gemini (Google) were used in December 2026, under the author's direction, for drafting, figures and checks.

# Read the research paper {#sec.read-paper .unnumbered}

The precise statements, the counting argument, the search details, the route audit and the Lean development appear in the companion research paper, *All Weighing Matrices of Order at Most 144*.

# References {#sec.references .unnumbered}

- **[CK07]** R. Craigen and H. Kharaghani, *Orthogonal designs*, in: C. J. Colbourn and J. H. Dinitz (eds.), Handbook of Combinatorial Designs, 2nd ed., Chapman and Hall/CRC, 2007.
- **[GS67]** J. M. Goethals and J. J. Seidel, *Orthogonal matrices with zero diagonal*, Canad. J. Math. **19** (1967), 1001-1010, doi:10.4153/CJM-1967-091-8.
- **[KS93]** C. Koukouvinos and J. Seberry, *Some new weighing matrices using sequences with zero autocorrelation function*, Australas. J. Combin. **8** (1993), 143-152.
- **[Mat20]** The mathlib Community, *The Lean mathematical library*, in: Proc. 9th ACM SIGPLAN Int. Conf. on Certified Programs and Proofs (CPP 2020), 367-381, doi:10.1145/3372885.3373824.
- **[MQ26]** A. Macías-Quintero, *Explicit weighing matrices $W(n,k)$ for all $n \equiv 0 \pmod 4$ with $4 \le n \le 108$, and all $1 \le k \le n$*, preprint, arXiv:2610.33976 (2026).
- **[MU21]** L. de Moura and S. Ullrich, *The Lean 4 theorem prover and programming language*, in: Automated Deduction, CADE 28, LNCS 12699 (2021), 625-635, doi:10.1007/978-3-030-79876-5_37.
- **[Pal33]** R. E. A. C. Paley, *On orthogonal matrices*, J. Math. Phys. **12** (1933), 311-320, doi:10.1002/sapm1933121311.
