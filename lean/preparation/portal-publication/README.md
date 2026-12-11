# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Early-time large-mode asymptotics of Gaussian genuine multi-entropy

## Original statement

    For the fully symmetric pure bosonic Gaussian state, fix replica order $n=3$ and let the mode counts in $A,B,C$ be $(m,1,1)$, with $m$ a positive integer. Write $G_m(a)$ for its tripartite genuine Rényi multi-entropy at squeezing parameter $a$.
    
    Show that there are thresholds $A_0>1$ and $\delta>0$ such that for every fixed $a\ge A_0$ or $1<a<1+\delta$ the limit $F(a)=\lim_{m\to\infty}G_m(a)$ exists, and that it satisfies both expansions
    $$
     F(a)=-\frac16\log a+\frac1{12}\log\!\left(\frac83\right)-\frac1{12a^2}+O(a^{-4})\qquad (a\to+\infty)
    $$
    and
    $$
     F(a)\sim-\frac3{16}(a-1)^2\qquad (a\downarrow1).
    $$
    The small-squeezing relation means that the ratio tends to one as $a$ approaches one from above.

## Source or original work

    Hugo A. Camargo and Mitsuhiro Nishida, Genuine Multi-Entropy of Fully Symmetric Gaussian States, arXiv 2609.30754 version 1. The two early-time expectations appear in Section 6, equations (6.2) and (6.3), on printed page 18.

## Definitions and assumptions

    Use natural logarithms. The total number of modes is $N=m+2$ and $a\ge1$. The real precision matrix $W$ has diagonal $a$ and common off-diagonal entry
    $$
     e^-=\frac{(a^2-1)(N-2)-\sqrt{a^2-1}\sqrt{(a^2-1)N^2+4(N-1)}}{2a(N-1)}.
    $$
    The normalized density kernel is $\rho(x,y)=\det(W/\pi)^{1/2}\exp[-(x^{\mathsf T}Wx+y^{\mathsf T}Wy)/2]$. For a finite set of replicas $R$ and party twists $g_P$, the replica partition function is the Lebesgue integral
    $$
     Z=\int_{(\mathbb R^N)^R}\prod_{r\in R}\rho(x_r,y_r)\,\prod_{r\in R}dx_r,\qquad (y_r)_P=(x_{g_P(r)})_P.
    $$
    For $Z_{\mathrm{tri}}$ use $R=(\mathbb Z/3\mathbb Z)^2$, with the twists for $A,B,C$ translating the first coordinate, translating the second coordinate, and acting as the identity, respectively. For $Z_{U:V}$ on a bipartite cut use $R=\mathbb Z/3\mathbb Z$, translating by one for $U$ and acting as the identity for $V$. The state is normalized, so its one-replica partition functions equal one. With these conventions
    $$
     G_m(a)=-\frac16\log Z_{\mathrm{tri}}+
     \frac14\bigl(\log Z_{AB:C}+\log Z_{BC:A}+\log Z_{CA:B}\bigr).
    $$
