# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Li–Uncu finite Andrews–Gordon companion identity (Conjecture 1.3)

## Original statement

    Let \(n,k,i\) be integers with \(n\ge 0\), \(k\ge 5\), and \(1\le i<k\). Set \(\alpha_{ij}=\max\{j-i+1,0\}\), \(P=2k+1\), and \(C=2k-2i+1\). For integer indices \(a,b\), let \(G_q(a,b)\) be the Gaussian binomial polynomial
    
    \[
    G_q(a,b)=
    \begin{cases}
    \dfrac{(q;q)_a}{(q;q)_b(q;q)_{a-b}}, & 0\le b\le a,\\
    0, & \text{otherwise},
    \end{cases}
    \qquad (q;q)_m=\prod_{s=1}^{m}(1-q^s).
    \]
    
    Let \(G_q^{\prime}(a,b)=1\) when \(b=0\), and \(G_q^{\prime}(a,b)=G_q(a,b)\) otherwise. Prove the following identity in \(\mathbb Z[q]\).
    
    \[
    \begin{aligned}
    &\sum_{n_1\ge\cdots\ge n_{k-1}\ge n_k=0}
     q^{\sum_{j=1}^{k-1}n_j^2+\sum_{j=i}^{k-1}n_j}
     \prod_{j=1}^{k-1}G_q^{\prime}\!\left(
       2n-2\sum_{\ell=1}^{j-1}n_\ell-n_j-n_{j+1}-2\alpha_{ij},\
       n_j-n_{j+1}\right)\\
    &\qquad=\sum_{r\in\mathbb Z}(-1)^r q^{r(Pr+C)/2}
     G_q\!\left(2n,\ n-\frac{Pr}{2}+C\frac{(-1)^r-1}{4}\right).
    \end{aligned}
    \]

## Source or original work

    Runqiao Li and Ali K. Uncu, A MacMahon Analysis View of Cylindric Partitions, arXiv:2501.19272v1 (2025). Section 1, Conjecture 1.3, equation (1.5), printed p. 3.

## Definitions and assumptions

    The variable \(q\) is formal, and \((q;q)_0=1\). The left sum ranges over weakly decreasing integer tuples with \(n_k=0\), and an empty inner sum is zero. The lower index on the right is \(n-Pr/2\) for even \(r\) and \(n-(Pr+C)/2\) for odd \(r\), so it is integral in both cases. Every exponent of \(q\) in the summands is a nonnegative integer. Nonzero summands lie within \(n_1\le n\) on the left and \(|r|\le n+1\) on the right.
