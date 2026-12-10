# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Clarisse–Wocjan’s trace-norm classification conjecture for permutation separability criteria

## Original statement

    For every pair of integers $r\ge 1$ and $d\ge 2$, and every $\sigma,\mu\in S_{2r}$, is equality of the trace norms
    $$
    \|\Lambda_\sigma(\rho)\|_1=\|\Lambda_\mu(\rho)\|_1
    \qquad\text{for every density operator }\rho
    $$
    equivalent to
    $$
    R_\mu\in\{R_\sigma,\ R_\sigma^c,\ J(R_\sigma),\ J(R_\sigma)^c\}?
    $$

## Source or original work

    Lieven Clarisse and Pawel Wocjan, On independent permutation separability criteria, arXiv:quant-ph/0504160v2 (14 June 2005). §V, p. 6, final sentence of the first paragraph, with Definition 1 in §II, p. 2, and Theorem 3 in §III, pp. 3–4.

## Definitions and assumptions

    The $r$ parties have common local dimension $d$, with state space $H=(\mathbb{C}^d)^{\otimes r}$. A density operator on $H$ is a positive semidefinite complex matrix of trace one. In the product basis, interleave the row and column indices of party $k$ at positions $2k-1$ and $2k$. Each $i_j$ ranges from $1$ to $d$. For a matrix $A$ on $H$ and a permutation $\sigma$ of $\{1,\ldots,2r\}$, use the paper's convention
    $$
    [\Lambda_\sigma(A)]_{i_1 i_2,\ldots,i_{2r-1} i_{2r}}
    =A_{i_{\sigma(1)} i_{\sigma(2)},\ldots,i_{\sigma(2r-1)} i_{\sigma(2r)}}.
    $$
    
    The trace norm is $\|A\|_1=\operatorname{Tr}\sqrt{A^\dagger A}$. Let $R_\sigma=\{p\in\{1,\ldots,2r\}\mid \sigma(p)\text{ is odd}\}$. The permutation $J$ swaps $2k-1$ with $2k$ simultaneously for every $k$. For a position set $R$, write $J(R)$ for its image and $R^c$ for its complement within $\{1,\ldots,2r\}$.
