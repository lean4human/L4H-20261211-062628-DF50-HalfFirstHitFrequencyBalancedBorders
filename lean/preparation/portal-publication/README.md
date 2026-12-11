# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Balanced borders and a mean proportion of one half at first occurrence

## Original statement

    Let $w\in\{0,1\}^k$ for an integer $k\ge 1$. Let $(X_t)_{t\ge 1}$ be independent Bernoulli random variables with $\mathbb P(X_t=0)=\mathbb P(X_t=1)=\tfrac12$. Define the time of the first occurrence of $w$ and the expected proportion of ones through that time by
    $$
    \tau^w=\min\{t\ge k:(X_{t-k+1},\ldots,X_t)=w\},\qquad
    q^w=\mathbb E\!\left[\frac{\sum_{s=1}^{\tau^w} X_s}{\tau^w}\right].
    $$
    
    Let $B(w,w)$ be the set of all nonempty prefixes of $w$ that are also suffixes of $w$. This set includes $w$ itself. Write $|b|_1$ for the number of ones in $b$ and $|b|$ for its length.
    
    Does the following equivalence hold for every nonempty binary word $w$?
    $$
    q^w=\frac12
    \quad\Longleftrightarrow\quad
    \bigl(\forall b\in B(w,w),\ 2|b|_1=|b|\bigr).
    $$

## Source or original work

    Miklós Bóna, Balázs Maga and Jacob Richey. Letter frequency in shifts of finite type with one forbidden word. arXiv 2606.06655, version two, 2026. Second sentence of Conjecture Six dot One in Section Six on page twenty of version two.

## Definitions and assumptions

    The length $k$ is arbitrary and positive. Each prefix observed at the first occurrence includes the whole occurrence of $w$. Disjoint blocks of length $k$ match $w$ independently with probability $2^{-k}$, so $\tau^w$ is almost surely finite.
