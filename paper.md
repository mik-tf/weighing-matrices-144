---
title: "All Weighing Matrices of Order at Most 144"
description: "We prove a finite computational order-closure showing a weighing matrix W(n,k) exists for every order n divisible by 4 up to 144 and every 0 <= k <= n. Orders 116, 124, 132, 136 and 140 are closed by Goethals-Seidel quadruples and two Paley-type skew matrices formalized in Lean 4 with Mathlib; earlier orders rest on classical families and exact checks of Macias-Quintero."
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
header_title: "All Weighing Matrices of Order at Most 144"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** A weighing matrix $W(n,k)$ is an $n \times n$ matrix with entries in $\{0, 1, -1\}$ such that $W W^{\mathsf T} = k I_n$. We present a finite computational order-closure in the tradition of Koukouvinos, Seberry, and Kotsireas showing that a $W(n,k)$ exists for every order $n \equiv 0 \pmod 4$ with $n \le 144$ and every weight $0 \le k \le n$, combining classical Goethals-Seidel arrays, Paley constructions, and simulated annealing with kernel-checked verification. Explicit matrices for all $n \le 108$ were given in the October 2026 preprint of Macías-Quintero [MQ26], and we independently re-checked all 1512 of them in exact integer arithmetic; the orders 112, 120, 128 and 144 follow from classical families of orthogonal designs of Koukouvinos and Seberry [KS93]. As far as we found (9 December 2026), the five remaining orders 116, 124, 132, 136 and 140 were open. We close them with 646 explicit nonzero Goethals-Seidel quadruples of ternary sequences of length $n/4$ (plus $k = 0$) and two Paley-type skew weighing matrices for $k = n - 1$ at orders 136 and 140 (Paley $q = 139$, and the skew double of Paley $q = 67$). The quadruples were found by simulated annealing on the summed periodic autocorrelation, aided by a zero-profile search heuristic whose GPU hit on $W(140,126)$ was not reproduced as a single-core CPU speedup. The formalization boundary is explicit: every quadruple is checked by an exact integer script, and the existence statement for all 653 pairs $(n,k)$ at the five newly closed orders is proved in Lean 4 with Mathlib (`weighing_five_orders_complete`, zero `sorry`, zero `native_decide`, standard axioms only), whereas the remaining orders rest on [KS93] and on our exact integer script re-check of the preprint [MQ26], neither of which is formalized in Lean. A route audit against sums, products and the listed classical families finds no earlier construction for 194 of these pairs, among them $W(140,126)$, for which no direct sum, Kronecker product or circulant route exists. At order 148 we construct all but 12 weights; this part is checked by script and is outside the formal statement.

**Keywords.** Weighing matrices; Goethals-Seidel array; periodic autocorrelation; orthogonal designs; simulated annealing; Lean 4.

*Version 1.1, 2026-12-20. Concept DOI: https://doi.org/10.5281/zenodo.25026357. This work is licensed under CC BY 4.0; the accompanying code is MIT-licensed.*

# Introduction {#sec.intro}

A *weighing matrix* of order $n$ and weight $k$, written $W(n,k)$, is a square matrix $W$ of order $n$ with entries in $\{0, 1, -1\}$ and
$$
W W^{\mathsf T} = k I_n .
$$
Every row and every column then has exactly $k$ nonzero entries, and distinct rows are orthogonal. A $W(n,n)$ is a Hadamard matrix and a $W(n,n-1)$ with zero diagonal is a conference matrix. Weighing matrices were introduced for the design of weighing experiments and are a basic object in the theory of orthogonal designs; the standard reference is the chapter of Craigen and Kharaghani in the Handbook of Combinatorial Designs [CK07].

The weighing matrix conjecture asserts that a $W(4t, k)$ exists for every $t \ge 1$ and every $0 \le k \le 4t$. For $k = 4t$ this is the Hadamard conjecture, so the full conjecture is out of reach. What can be settled is the table order by order: an order $n$ is *closed* when every weight $k$ with $0 \le k \le n$ is realised by a cited theorem or an explicit matrix. Macías-Quintero [MQ26] recently gave explicit matrices for every weight at every order $n \equiv 0 \pmod 4$ with $n \le 108$. Above 108 the classical families of [KS93] close the orders 112, 120, 128 and 144, and, as far as we found (9 December 2026), leave 116, 124, 132, 136 and 140 open (Section [2](#sec.lit)).

Our result is the following.

```{=latex}
\begin{theorem}[main theorem]\label{thm:main}
```

For every $n \equiv 0 \pmod 4$ with $n \le 144$ and every integer $k$ with $0 \le k \le n$ there is a weighing matrix $W(n,k)$.

```{=latex}
\end{theorem}
```

```{=latex}
\begin{proof}
```

For $n = 0$ there is nothing to prove, and for $k = 0$ the zero matrix works. Orders $4 \le n \le 108$ are closed by the explicit tables of [MQ26], and orders 112, 120, 128 and 144 by the classical families of [KS93] (Section [2](#sec.lit)). For the other five orders the matrices are the Goethals-Seidel witnesses of Section [3](#sec.gs) and the two Paley matrices of Section [3](#sec.gs), and Section [5](#sec.cert) certifies them exactly and in Lean 4. Only this last part is formalized. The orders 112, 120, 128 and 144 rest on the theorems of [KS93]. For the orders up to 108, we independently re-checked every matrix from the 2026 preprint [MQ26] ourselves: our script `code/check_mq26.py` reads, for each of the 1512 pairs $(n,k)$ with $4 \le n \le 108$, the full matrix stored in the data repository of [MQ26] (commit `9edd3d9`, archived at doi:10.5281/zenodo.23484194), ignores how it was built, and checks in exact integer arithmetic that it is an $n \times n$ ternary matrix with $W W^{\mathsf T} = k I_n$. All 1512 pass (`code/check_mq26.log`). The remark in [MQ26] that the status of thirteen pairs "is still being checked" concerns their priority in the literature, not their correctness.

```{=latex}
\end{proof}
```

For the five orders that were open, Theorem 1 is the Lean 4 theorem `weighing_five_orders_complete`, whose statement is reproduced in Section [5](#sec.cert). Its proof contains an explicit matrix for each of the 653 pairs $(n,k)$. The contributions are:

1. **Explicit witnesses.** 646 Goethals-Seidel quadruples of ternary sequences, one for every weight $k \ge 1$ at orders 116, 124 and 132 and for every weight $k \ne n - 1$ at orders 136 and 140 (Section [3](#sec.gs)); for $k = 0$ the all-zero quadruple is used. For $k = n - 1$ at these two orders we use skew-Hadamard matrices from the Paley construction; at order 136 this is forced within the Goethals-Seidel method, since a Goethals-Seidel array of order $4m$ with $m$ even never has weight $4m - 1$ (Lemma 1).
2. **A search heuristic.** A compiled simulated annealer on the summed periodic autocorrelation, paired with a zero-profile filter (`GS_ZMIN`) that keeps only row profiles whose zeros are concentrated in one sequence (Section [4](#sec.search)). Although this filter produced $W(140,126)$ in an unrepeated GPU run, our controlled 300 s single-core CPU benchmark did not reproduce a solve-time speedup, so we report it strictly as an unconfirmed search heuristic alongside the classical computational Goethals-Seidel and periodic-autocorrelation methods of Đoković, Golubitsky, and Kotsireas [DGK14] and Đoković and Kotsireas [DK15, DK18].
3. **Formal certification.** Every witness is proved correct in Lean 4 with Mathlib by kernel evaluation of the autocorrelation conditions, on top of a general proof that the Goethals-Seidel array is orthogonal. The two Paley matrices are proved correct through a general theorem on Paley matrices (Section [5](#sec.cert)).
4. **A route audit.** For 194 of the 653 pairs we found no route through smaller orders or classical families (Section [6](#sec.novelty)).

Figure 1 shows the resulting table for $108 \le n \le 148$.

![Status of every pair $(n,k)$ for $n \equiv 0 \pmod 4$, $108 \le n \le 148$, $0 \le k \le n$. Grey: the order is closed in the literature. Blue: a classical route through a sum, a Kronecker product or a known family gives $W(n,k)$ (Section 6). Orange: the only construction we know is a new Goethals-Seidel witness from this work. Red: no witness, at order 148 only. White: $k > n$.](figures/fig1_frontier_heatmap.png){width=100%}

<!-- audio-description
Here in Figure 1 we see a grid of colored cells, one row per order from 108 to 148 in steps of 4 and one column per weight from 0 to 148. The orders 108, 112, 120, 128 and 144 are grey all the way across. The rows 116, 124, 132, 136 and 140 mix blue cells, where a classical route exists, with orange cells, where only our new witness is known; the orange cells cluster at high weights. The row 148 is mostly blue and orange with twelve red cells near the top of the range. Cells to the right of the diagonal k equals n are white.
-->

Figure 1 highlights the main empirical pattern of the existence table across $108 \le n \le 148$: the orange cells requiring new Goethals-Seidel witnesses cluster in the upper weight band between $n/2$ and $n - 2$, and the twelve red cells without witnesses at order 148 lie in the same upper band. Section [2](#sec.lit) records the prior literature status of each row in detail.

# Status of the orders 108 to 148 {#sec.lit}

We record what was known before this work. An order counts as closed only if every weight is covered; a single missing weight leaves it open. A blank entry in an old table does not by itself show that a case is open, so we checked each order against explicit sources.

Koukouvinos and Seberry [KS93, Theorem 3] prove that an orthogonal design $OD(n; 1, k)$, and hence $W(n,k)$ and $W(n,k+1)$, exists for every $k$ when $n$ is $2^t$, $2^{t+3} \cdot r$ with $r \in \{3, 5, 7, 9\}$, or $2^{t+4} \cdot r$ with $r \in \{15, 21\}$, for $t \ge 0$. In particular $112 = 2^{1+3} \cdot 7$, $128 = 2^7$ and $144 = 2^{1+3} \cdot 9$ are of these forms, and since $OD(n; 1, k)$ for $0 \le k \le n - 1$ gives $W(n,k)$ and $W(n,k+1)$ (set the first variable to 0 or 1 and the second to 1), every weight $0 \le k \le n$ occurs at these three orders. They also prove [KS93, Corollary 8] that every weight exists at order 120, and recall [KS93, Lemma 3] that if $OD(n; 1, k)$ exists for every $k$, then so does $OD(2n; 1, k)$; doubling a weighing matrix by $W(2,2)$ alone gives only the even weights. Table 1 lists the orders $108 \le n \le 148$.

| $n$ | $m = n/4$ | status before this work | source |
|---|---|---|---|
| 108 | 27 | closed | explicit matrices [MQ26] |
| 112 | 28 | closed | [KS93, Theorem 3], $112 = 2^4 \cdot 7$ |
| 116 | 29 | open | no family applies |
| 120 | 30 | closed | [KS93, Corollary 8] |
| 124 | 31 | open | no family applies |
| 128 | 32 | closed | [KS93, Theorem 3], $128 = 2^7$ |
| 132 | 33 | open | no family applies |
| 136 | 34 | open | $136 = 2^3 \cdot 17$; doubling needs $OD(68; 1, k)$ for every $k$, not published; doubling $W(68,k)$ [MQ26] gives only even weights |
| 140 | 35 | open | $35 \notin \{15, 21\}$, and doubling does not apply since $70 \equiv 2 \pmod 4$ |
| 144 | 36 | closed | [KS93, Theorem 3], $144 = 2^4 \cdot 9$ |
| 148 | 37 | open | no family applies |

: Orders $108 \le n \le 148$ with $n \equiv 0 \pmod 4$ before this work.

We found no complete order between 108 and 148 other than those in Table 1, either in the survey [CK07] or in the online weighing matrix database [WMdb]. Hadamard matrices ($k = n$) and skew-Hadamard matrices are known at every order in Table 1 (see the table of known orders in [KS08]); our proof does not use this, since $k = n - 1$ at orders 136 and 140 is built in Section [3](#sec.gs) and at the other open orders by a GS quadruple. A skew-Hadamard matrix $H$ gives $W(n, n-1) = H - I$. Small weights are easy: direct sums $W(a,k) \oplus W(n - a, k)$ of two closed orders, and Kronecker products cover many of the smaller weights (Section [6](#sec.novelty)). The difficulty is concentrated in weights between $n/2$ and $n - 2$.

# Goethals-Seidel quadruples {#sec.gs}

Let $m \ge 1$ and let $A, B, C, D : \mathbb{Z}_m \to \{0, 1, -1\}$. We write $X$ also for the circulant matrix with entries $X_{ij} = X(j - i)$, and $R$ for the back-identity of order $m$, $R_{ij} = 1$ when $i + j = m - 1$ and $0$ otherwise. The Goethals-Seidel array [GS67] is
$$
G = \begin{pmatrix}
A & BR & CR & DR \\
-BR & A & D^{\mathsf T} R & -C^{\mathsf T} R \\
-CR & -D^{\mathsf T} R & A & B^{\mathsf T} R \\
-DR & C^{\mathsf T} R & -B^{\mathsf T} R & A
\end{pmatrix}.
$$
The periodic autocorrelation of $X$ at shift $s$ is $P_X(s) = \sum_{t \in \mathbb{Z}_m} X(t) X(t + s)$. The classical computation, which uses only that circulants commute and that $R X^{\mathsf T} R = X$ for a circulant $X$, gives
$$
G G^{\mathsf T} = \mathrm{diag}(S, S, S, S), \qquad S = A A^{\mathsf T} + B B^{\mathsf T} + C C^{\mathsf T} + D D^{\mathsf T},
$$
and $S$ is the circulant with first row $P_A + P_B + P_C + P_D$. Hence $G$ is a $W(4m, k)$ exactly when
$$
P_A(0) + P_B(0) + P_C(0) + P_D(0) = k, \qquad P_A(s) + P_B(s) + P_C(s) + P_D(s) = 0 \quad (s \ne 0). \tag{1}
$$
We call such a quadruple a *GS witness* for $(4m, k)$. Since $P_X(0)$ is the number of nonzero entries $w_X$ of $X$, the first condition says that the four weights add up to $k$. Summing all shifts of $P_X$ gives $s_X^2$, where $s_X = \sum_t X(t)$ is the row sum, so (1) implies
$$
w_A + w_B + w_C + w_D = k, \qquad s_A^2 + s_B^2 + s_C^2 + s_D^2 = k, \qquad s_X \equiv w_X \pmod 2, \quad |s_X| \le w_X \le m. \tag{2}
$$
We call the vector $((w_A, s_A), \dots, (w_D, s_D))$ the *profile* of the quadruple.

```{=latex}
\begin{lemma}[parity]\label{lem:parity}
```

If $m$ is even, there is no GS witness for $(4m, 4m - 1)$ (cf. [MQ26], where the same obstruction is noted).

```{=latex}
\end{lemma}
```

```{=latex}
\begin{proof}
```

Let $k = 4m - 1$. Since $k \equiv 3 \pmod 4$ and a square is $0$ or $1 \pmod 4$, the relation $\sum s_X^2 = k$ forces exactly three of the row sums to be odd. Since each $w_X \le m$ and $\sum w_X = 4m - 1$, three of the weights equal $m$ and one equals $m - 1$. If $m$ is even, three weights are even, so by $s_X \equiv w_X \pmod 2$ at least three row sums are even, a contradiction.

```{=latex}
\end{proof}
```

At orders 136 and 140 we therefore take $k = n - 1$ from the Paley construction [Pal33]. For a prime $q \equiv 3 \pmod 4$, let $\chi$ be the quadratic character of $\mathbb{Z}_q$ and $Q$ the matrix $Q_{ab} = \chi(b - a)$. Bordering $Q$ by a zero corner, a first row of ones and a first column of minus ones gives a skew matrix $S$ of order $q + 1$ with zero diagonal and $S S^{\mathsf T} = q I$, a $W(q + 1, q)$. With $q = 139$ this is our $W(140, 139)$. With $q = 67$ it gives a skew $S$ of order 68 with $S S^{\mathsf T} = 67 I$, and the skew double
$$
\begin{pmatrix} S & S + I \\ S - I & -S \end{pmatrix}
$$
is ternary with zero diagonal and has Gram matrix $135 I$, our $W(136, 135)$. Order 140 has $m = 35$ odd, so Lemma 1 does not apply there, but our annealer runs did not produce a GS witness for $(140, 139)$.

# Results and the search {#sec.search}

Table 2 summarises the witnesses. All weights at orders 116, 124 and 132, and all weights other than $n - 1$ at orders 136 and 140, have a GS witness. This includes the small weights, which also have classical routes; using a GS witness everywhere keeps the formal proof uniform.

| $n$ | $m$ | weights | GS witnesses | other | missing |
|---|---|---|---|---|---|
| 116 | 29 | 117 | 117 | none | none |
| 124 | 31 | 125 | 125 | none | none |
| 132 | 33 | 133 | 133 | none | none |
| 136 | 34 | 137 | 136 | $k = 135$: skew double of Paley $q = 67$ | none |
| 140 | 35 | 141 | 140 | $k = 139$: Paley $q = 139$ | none |
| 148 | 37 | 149 | 136 | $k = 147$: skew-Hadamard [KS08] | 12 weights |

: Witnesses per order. The GS column counts $k = 0$ (the all-zero quadruple) at every order, so it is one more than the number of nonzero quadruples. At order 148 the missing weights are $k = 126, 129, 130, 131, 133, 134, 135, 136, 137, 138, 140, 141$.

**The annealer.** A restart first picks a profile satisfying (2), then fills each sequence with $w_X$ nonzero entries of row sum $s_X$. A move swaps two unequal entries inside one sequence, so every weight and every row sum is preserved, and the first condition in (1) holds throughout. The cost is
$$
E = \sum_{s = 1}^{\lfloor (m-1)/2 \rfloor} \bigl( P_A(s) + P_B(s) + P_C(s) + P_D(s) \bigr)^2 ,
$$
which for odd $m$ is zero exactly when (1) holds, since $P_X(-s) = P_X(s)$. The change in $E$ caused by a swap is computed in $O(m)$ operations. For even $m$ the shift $m/2$ is added to the cost, and each restart also fixes the sums over even and odd positions of each sequence, using the necessary condition $\sum_X \bigl(\sum_t (-1)^t X(t)\bigr)^2 = k$, obtained by evaluating the generating polynomials at $-1$. Every hit is re-checked from scratch before it is written out. The code is a compiled C++ program with OpenMP threads (`gs_sa.cpp`) and a CUDA port that runs many independent chains on a graphics card (`gs_sa_cuda.cu`).

**The zero-profile filter.** For most weights the annealer finds a witness within seconds to minutes; Figure 2(a) shows the wall-clock times at order 116 on a multi-core CPU. Near the top of the range, a few weights resisted. The total number of zeros in a quadruple is $4m - k$, and the search space is very different depending on how these zeros are shared among the four sequences. The filter `GS_ZMIN` keeps only profiles whose most-zero sequence has at least `GS_ZMIN` zeros, that is, $\max_X (m - w_X) \ge$ `GS_ZMIN`. For $W(140,126)$ there are $140 - 126 = 14$ zeros, and with `GS_ZMIN` $= 12$, so that one sequence carries almost all of them, the CUDA search found a witness in 33.5 s on one NVIDIA L4 card, after more than 30 minutes of unfiltered runs on the same card had failed. With 26 zeros and `GS_ZMIN` $= 24$ it found $W(148,122)$ in 48.3 s. These two times come from our run notes and are indicative only: they depend on the seed, the card and the run, and we did not repeat them.

To give a reproducible measure of the effect, we ran the CPU annealer on one core for 300 s per run, with and without the filter, on the same two targets (Figure 2(b)). No run, filtered or not, reached a witness within 300 s on one core, so this small benchmark does not reproduce the graphics card result. It shows a weaker effect: with the filter, all 12 seeds for $W(140,126)$ ended at cost 4 and all 12 seeds for $W(148,122)$ at cost 2, while the unfiltered runs (6 seeds per target) ended at costs 4 to 6 and 2 to 4. We therefore present the filter as a heuristic that helped in our runs, not as a measured speed-up.

![(a) Wall-clock time of the compiled annealer for the 17 weights at order 116 that were found by the CPU search, on a multi-core CPU. (b) Lowest cost $E$ reached in 300 s on one CPU core, with the zero-profile filter off and on, for $W(140,126)$ ($m = 35$, `GS_ZMIN` $= 12$) and $W(148,122)$ ($m = 37$, `GS_ZMIN` $= 24$); one point per seed, and $E = 0$ is a witness.](figures/fig2_solve_times.png){width=100%}

<!-- audio-description
Here in Figure 2 we see two panels. The left panel plots the wall-clock solve time, in seconds on a log scale, for each of the 17 weights at order 116 found by the CPU search. The right panel shows, for the two targets W(140,126) and W(148,122), the lowest cost reached by each seed in 300 seconds, with the filter off and on side by side; a cost of zero would mean a witness.
-->

Figure 2(a) confirms that CPU solve times span several orders of magnitude even within order 116, while Figure 2(b) shows that the controlled 300 s single-core runs narrow the residual cost $E$ slightly under `GS_ZMIN` without reaching $E = 0$. The zero-profile filter is therefore documented strictly as a heuristic aid from our exploratory runs rather than a verified speedup.

# Certification {#sec.cert}

**Exact check.** The script `check_witness.py` reads a quadruple, builds the full $4m \times 4m$ Goethals-Seidel matrix in integer arithmetic, and checks that the entries are ternary and that $G G^{\mathsf T} = k I$ entry by entry. All 809 GS witness files in the repository (the files `GS*.txt` in `witnesses/gs6b`, `gs6c`, `gs6d` and `gs6e`) pass, including those for orders 112, 120 and 148. These are 806 distinct pairs $(n,k)$, plus two extra witnesses at order 108 and one file present in two folders; the run is logged in `logs/m6f-lean/check_witness_809.txt`.

**Lean 4.** The formal development uses Lean 4 [MU21] with Mathlib [Mat20] and is independent of the search code. Its parts are:

- `lean/GSW/Basic.lean` defines the periodic autocorrelation on `ZMod m` and proves the theorem `gs_gram`: for any $A, B, C, D$ satisfying (1), the Goethals-Seidel array has Gram matrix $k I$. This is a general proof, valid for every $m$.
- For each witness a file `lean/GSW/W<n>_<k>.lean` contains the four sequences as lists of integers and proves the weight condition and the autocorrelation conditions (1) by `decide`, that is, by evaluation in the Lean kernel, and obtains the Gram identity from `gs_gram`. The ternary condition is proved by `decide` in the files `lean/GSW/W<n>_All.lean` for the five orders 116 to 140; for the witnesses at orders 112, 120 and 148 it is checked only by the exact script, so the Lean theorems for those three orders are weaker: they prove the Gram identity, not that the matrix is a weighing matrix.
- `lean/GSW/Paley.lean` works with any $q$ and any function $X$ on $\mathbb{Z}_q$. Assume $X$ has zero sum, $P_X(0) = q - 1$ and $P_X(s) = -1$ for $s \ne 0$. Then the bordered matrix above has Gram matrix $q I$ (`paley_gram`); it is ternary when $X$ is, has zero diagonal when $X(0) = 0$, and is skew when $X$ is odd (`paley_tern`, `paley_diag`, `paley_skew`). It also proves that the skew double of any skew ternary $S$ with $S S^{\mathsf T} = c I$ and zero diagonal is ternary with Gram matrix $(2c + 1) I$ (`skewDouble_gram`, `skewDouble_tern`). The files `W140_139.lean` and `W136_135.lean` instantiate these with $q = 139$ and $q = 67$, where the quadratic character is computed by Euler's criterion and all hypotheses on $X$ are checked by `decide`.
- `lean/GSW/Complete.lean` collects the cases into `weighing_<n>_complete` for each of the five orders and into the single theorem below.

```
theorem weighing_five_orders_complete :
    ∀ n ∈ ({116, 124, 132, 136, 140} : Finset ℕ), ∀ k ≤ n,
      ∃ W : Matrix (Fin n) (Fin n) ℤ,
        (∀ i j, W i j = 0 ∨ W i j = 1 ∨ W i j = -1) ∧
        W * W.transpose = (k : ℤ) • (1 : Matrix _ _ ℤ)
```

The statement uses only Mathlib's matrices over $\mathbb{Z}$; nothing about Goethals-Seidel arrays or Paley matrices appears in it. With Lean v4.36.0, `lake build` completes (19884 jobs; the log in `logs/m6f-lean/lake-build.txt` is from a rebuild that replays cached results). `AxiomCheck.lean` prints the axioms of 94 theorems: 15 named theorems (the completeness theorems, `paley_gram`, `skewDouble_gram` and the two Paley instances, through which `paley_tern`, `paley_diag`, `paley_skew` and `skewDouble_tern` are covered transitively) and 79 per-witness theorems (13 at order 112, 60 at order 116 and 6 at order 120). A second check prints the axioms of all 806 per-witness theorems `gram`, including the 136 at order 148; its input and output are in `logs/m6f-lean/axiomcheck-witnesses-input.txt` and `axiomcheck-witnesses.txt`. Every list is exactly `[propext, Classical.choice, Quot.sound]`. No `sorry` and no `native_decide` is used anywhere, so the kernel itself evaluates every autocorrelation; the compiler is not trusted.

# Route audit {#sec.novelty}

Many of the 653 pairs at the five orders have classical constructions, so we asked for which pairs our witness is the only construction we know. The script `novelty_audit.py` tests each pair against the following routes:

- direct sums $W(a,k) \oplus W(n - a, k)$ over every split;
- Kronecker products $W(a, k_1) \otimes W(b, k_2)$ over every factorisation $n = ab$, $k = k_1 k_2$, which includes doubling by $W(2,2)$;
- $OD(4m; m, m, m, m)$ through the Baumert-Hall array [BH65] from T-sequences of length $m$, giving $k \in \{m, 2m, 3m, 4m\}$. We use this only for odd $m$: base sequences $BS(j+1, j)$ give T-sequences of length $2j + 1$ [Tur74], and $BS(j+1, j)$ exist for every $j \le 38$ [Djo10], which covers $m = 29, 31, 33, 35$. At $m = 34$ no pair needs this route;
- Goethals-Seidel arrays whose four slots hold circulant weighing matrices $CW(m, a_i)$ (the zero matrix allowed), giving $k = a_1 + a_2 + a_3 + a_4$. The weight of a circulant weighing matrix is a square, and we allow every square $a \le m$, subject for odd $m$ to the condition $(m - a)^2 - (m - a) + 1 \ge m$. This includes the projective-plane matrix $CW(31, 25)$, which gives for instance $W(124, 76)$ from $CW(31,25)$ three times and $CW(31,1)$ once;
- skew-Hadamard and Paley matrices for $k = n - 1$, Hadamard matrices for $k = n$, and the zero matrix.

The catalogue of smaller orders is deliberately generous, so that the list of pairs without a route is as short as possible. Every weight is taken as available at orders $n' \equiv 0 \pmod 4$ with $n' \le 108$ [MQ26] and at $n' \in \{112, 120, 128\}$ [KS93]. At orders $n' \equiv 2 \pmod 4$ every $k'$ that is a sum of two squares is taken as available, and at odd orders every square $k'$ with $(n' - k')^2 - (n' - k') + 1 \ge n'$; these are only necessary conditions, so they over-count. The five orders themselves are never used as sources.

| $n$ | weights | classical route | no route found |
|---|---|---|---|
| 116 | 117 | 73 | 44 |
| 124 | 125 | 89 | 36 |
| 132 | 133 | 93 | 40 |
| 136 | 137 | 109 | 28 |
| 140 | 141 | 95 | 46 |
| total | 653 | 459 | 194 |

: Route audit. Each of the 194 pairs in the last column has a GS witness.

A search of arXiv, OpenAlex, Crossref and Zenodo, together with the sources above and the database [WMdb] (9 December 2026), found no earlier construction for these 194 pairs. We call them candidate new: this is a statement about the sources we checked, not a claim that no construction exists. Orthogonal designs $OD(4m; a, b, c, d)$ of other types, amicable pairs, Williamson-type constructions, two-circulant weighing matrices, and the surveys of Koukouvinos and Seberry [KS97] were not searched exhaustively, and any of them might cover some of these pairs. The square weights $81$ and $121$ in the last column (at orders 116 to 140) are the most likely to have such a route. So 194 is an upper bound for the number of new pairs, not a count. If only the circulant weighing matrices known to exist at $m = 29, 31, 33, 34, 35$ are used in the circulant route (weight 1 always, 4 at $m = 34, 35$, and 16 and 25 at $m = 31$), the last column has 213 pairs instead of 194.

One pair stands out. For $W(140,126)$ no direct sum, no Kronecker product and no Goethals-Seidel array of circulant weighing matrices applies; the last would need four squares at most 35 with sum 126, but $4 \cdot 25 = 100 < 126$. A direct sum $W(a,126) \oplus W(140-a,126)$ would need both orders to be at least 126. A Kronecker product $W(a, k_1) \otimes W(b, k_2)$ with $ab = 140$ needs $k_1 k_2 = 126$, $k_1 \le a$ and $k_2 \le b$; by symmetry we take $a < b$, so $(a,b)$ is one of $(2,70)$, $(4,35)$, $(5,28)$, $(7,20)$, $(10,14)$, and either factor may carry the larger weight. Going through the divisors of 126, the only splits with both weights in range are $W(2,2) \otimes W(70,63)$, $W(7,7) \otimes W(20,18)$ and $W(10,9) \otimes W(14,14)$; every other split has a weight larger than its order (for $(4,35)$, $k_1 \le 4$ forces $k_2 \ge 31.5$ and no divisor of 126 lies in $[32,35]$; for $(5,28)$, $k_1 \le 5$ forces $k_2 \ge 25.2$ and no divisor of 126 lies in $[26,28]$). None of the three exists. A $W(n,k)$ with $n \equiv 2 \pmod 4$ requires $k$ to be a sum of two squares [GS79, CK07], which rules out $W(70,63)$ ($63 = 9 \cdot 7$) and $W(14,14)$ ($14 = 2 \cdot 7$); and a $W(n,k)$ with $n$ odd requires $k$ to be a square [GS79, CK07], which rules out $W(7,7)$. The witness for $W(140,126)$ is shown in Figure 3.

```{=latex}
\makeatletter\let\shsavedfps\fps@figure\def\fps@figure{H}\makeatother
```

![The matrix $W(140,126)$ built from our GS witness of length 35 (left; orange is $+1$, blue is $-1$, white is $0$), and its Gram matrix $W W^{\mathsf T} = 126 I$ (right; black is $126$, white is $0$).](figures/fig_intro_w140_126.png){width=100%}

```{=latex}
\makeatletter\let\fps@figure\shsavedfps\makeatother
```

<!-- audio-description
Here in Figure 3 we see two square images side by side. The left one is the 140 by 140 matrix W(140,126) drawn as a mosaic of orange, blue and white pixels (orange for +1, blue for -1, white for 0), made of sixteen circulant blocks of size 35 with a visible block pattern. The right one is its Gram matrix, which is a single black diagonal line on a white background, showing that distinct rows are orthogonal and each row has 126 nonzero entries.
-->

Figure 3 illustrates the sixteen-block circulant geometry of our $W(140,126)$ witness on the left and its exact diagonal Gram matrix $126 I_{140}$ on the right, visually confirming the zero off-diagonal inner products verified algebraically in Lean 4 and by `code/check_witness.py`.

# Order 148 and limits {#sec.limits}

At order 148 ($m = 37$) we have GS witnesses for 136 weights (135 nonzero quadruples and $k = 0$), all checked by the script; their Gram identities are formalized in Lean, and ternarity is checked by the script. The weight $k = 147$ comes from a skew-Hadamard matrix [KS08]. The twelve weights $126, 129, 130, 131, 133, 134, 135, 136, 137, 138, 140, 141$ have no witness. The route audit would credit $k = 130$ and $k = 136$ to $W(2,2) \otimes W(74, k/2)$, but $W(74,65)$ and $W(74,68)$ are only known to pass the sum-of-two-squares test, so we leave them open. We did not check all twelve against every construction in the literature, so order 148 is open for this work, not necessarily open in the literature.

Two limits apply to the whole paper. The route audit uses necessary conditions at orders $n' \not\equiv 0 \pmod 4$, which can only shrink the list of 194 pairs, never enlarge it. And the search is heuristic: a failed search says nothing about non-existence. In particular we do not know whether a GS witness for $(140, 139)$ exists.

# Concluding remarks {#sec.concluding}

This paper provides a finite computational order-closure for weighing matrices up to order 144, belonging to the computational order-closure tradition of Koukouvinos and Seberry [KS93], Đoković, Golubitsky, and Kotsireas [DGK14], and Đoković and Kotsireas [DK15, DK18]. It combines classical Goethals-Seidel arrays, Paley constructions, and simulated annealing with kernel-checked verification. The trust boundary is explicit: the Lean 4 + Mathlib theorem `weighing_five_orders_complete` formally certifies all 653 pairs $(n,k)$ across the five newly closed orders $\{116, 124, 132, 136, 140\}$ using standard axioms only, whereas the headline $n \le 144$ statement additionally relies on the cited orthogonal-design theorems of Koukouvinos and Seberry [KS93] for orders 112, 120, 128, and 144 and on our exact integer script re-check (`code/check_mq26.py`) of the 1512 matrices in the October 2026 preprint of Macías-Quintero [MQ26] for orders $4 \le n \le 108$.

On the algorithmic side, both the simulated annealer and the zero-profile filter (`GS_ZMIN`) are heuristic tools. Although `GS_ZMIN` produced the $W(140,126)$ witness during an unrepeated graphics-card run, our controlled 300 s single-core CPU benchmark did not reproduce a solve-time speedup, so the contribution of this work lies in the independently certified witness table and route audit rather than in a claimed search speedup.

# Code and data {#sec.code .unnumbered}

The code and data are archived at https://github.com/mik-tf/weighing-matrices-144. The repository contains the witnesses (`witnesses/`, with the 646 used here bundled as `data/gs-witnesses.txt`), the certificate scripts (`code/gs_certificate.py`, `code/gs_crosscheck.py`), the exact checker (`code/check_witness.py`), the independent check of the [MQ26] matrices (`code/check_mq26.py`, with its output `code/check_mq26.log`), the annealer (`code/gs_sa.cpp`, `code/gs_sa_cuda.cu`), the route audit (`code/novelty_audit.py`), the Lean 4 development (`lean/GSW/`, with `lean/AxiomCheck.lean` and the build logs in `logs/m6f-lean/`), and the figure script (`code/make_figures.py`, with the benchmark output in `results/`).

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to A. Macías-Quintero for the explicit tables in [MQ26], which set the starting point for this work, and to the maintainers of Mathlib.

# Use of AI {#sec.ai .unnumbered}

Claude (Anthropic) and Gemini (Google) were used in December 2026, under the author's direction, for exploratory computation, search design, code, figures, checks, literature search and drafting.

# References {#sec.references .unnumbered}

- **[KS93]** C. Koukouvinos and J. Seberry, *Some new weighing matrices using sequences with zero autocorrelation function*, Australas. J. Combin. **8** (1993), 143-152, https://ajc-new.maths.uq.edu.au/pdf/8/ocr-ajc-v8-p143.pdf.
- **[WMdb]** *Online database of weighing matrices*, https://cargo.wlu.ca/AWM/LengthByWeight.html (accessed 9 December 2026).
- **[CK07]** R. Craigen and H. Kharaghani, *Orthogonal designs*, in: C. J. Colbourn and J. H. Dinitz (eds.), Handbook of Combinatorial Designs, 2nd ed., Chapman and Hall/CRC, 2007.
- **[BH65]** L. D. Baumert and M. Hall, *A new construction for Hadamard matrices*, Bull. Amer. Math. Soc. **71** (1965), 169-170, doi:10.1090/S0002-9904-1965-11273-3.
- **[DGK14]** D. Ž. Đoković, O. Golubitsky, and I. S. Kotsireas, *Some new orders of Hadamard and skew-Hadamard matrices*, J. Combin. Des. **22** (2014), 270-277, doi:10.1002/jcd.21358.
- **[Djo10]** D. Z. Djokovic, *On the base sequence conjecture*, Discrete Math. **310** (2010), 1956-1964, arXiv:1003.1454.
- **[DK15]** D. Ž. Đoković and I. S. Kotsireas, *Compression of periodic complementary sequences and applications*, Des. Codes Cryptogr. **74** (2015), 365-377, doi:10.1007/s10623-013-9862-z.
- **[DK18]** D. Ž. Đoković and I. S. Kotsireas, *Goethals-Seidel difference families with symmetric or skew base blocks*, Math. Comput. Sci. **12** (2018), 373-388, doi:10.1007/s11786-018-0381-1.
- **[Tur74]** R. J. Turyn, *Hadamard matrices, Baumert-Hall units, four-symbol sequences, pulse compression, and surface wave encodings*, J. Combin. Theory Ser. A **16** (1974), 313-333, doi:10.1016/0097-3165(74)90056-9.
- **[GS67]** J. M. Goethals and J. J. Seidel, *Orthogonal matrices with zero diagonal*, Canad. J. Math. **19** (1967), 1001-1010, doi:10.4153/CJM-1967-091-8.
- **[KS08]** C. Koukouvinos and S. Stylianou, *On skew-Hadamard matrices*, Discrete Math. **308** (2008), 2723-2731, doi:10.1016/j.disc.2006.06.037.
- **[GS79]** A. V. Geramita and J. Seberry, *Orthogonal Designs: Quadratic Forms and Hadamard Matrices*, Marcel Dekker, New York, 1979.
- **[Mat20]** The mathlib Community, *The Lean mathematical library*, in: Proc. 9th ACM SIGPLAN Int. Conf. on Certified Programs and Proofs (CPP 2020), 367-381, doi:10.1145/3372885.3373824.
- **[KS97]** C. Koukouvinos and J. Seberry, *Weighing matrices and their applications*, J. Statist. Plann. Inference **62** (1997), 91-101, doi:10.1016/S0378-3758(96)00172-3.
- **[MQ26]** A. Macías-Quintero, *Explicit weighing matrices $W(n,k)$ for all $n \equiv 0 \pmod 4$ with $4 \le n \le 108$, and all $1 \le k \le n$*, preprint, arXiv:2610.33976 (2026).
- **[MU21]** L. de Moura and S. Ullrich, *The Lean 4 theorem prover and programming language*, in: Automated Deduction, CADE 28, LNCS 12699 (2021), 625-635, doi:10.1007/978-3-030-79876-5_37.
- **[Pal33]** R. E. A. C. Paley, *On orthogonal matrices*, J. Math. Phys. **12** (1933), 311-320, doi:10.1002/sapm1933121311.

# Version history {#sec.version-history .unnumbered}

**Version 1.1 (20 December 2026).** Clarified the scope of Theorem 1 as a finite computational order-closure using classical Goethals-Seidel, Paley, and stochastic-search methods, added verified citations to Đoković, Golubitsky, and Kotsireas [DGK14] and Đoković and Kotsireas [DK15, DK18], explicitly highlighted the formalization boundary between the Lean 4 certified orders $\{116, 124, 132, 136, 140\}$ and the cited [KS93] and script-checked preprint [MQ26] base cases, and ensured uniform honest framing of the zero-profile filter (`GS_ZMIN`) across the manuscript and companion introduction. Added the canonical Page-1 ORCID line, closing prose after Figures 1, 2, and 3 (and Figure 1 of the companion introduction), Concluding remarks, and rebuilt both PDFs. No theorem, witness record, Lean proof, or route-audit count changed.

**Version 1.0.1 (9 December 2026).** Added the Zenodo Concept DOI (`10.5281/zenodo.25026357`) to the manuscript, metadata, and repository records.

**Version 1.0 (9 December 2026).** Initial public release.
