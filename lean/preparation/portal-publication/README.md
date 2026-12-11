# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Extreme six-dimensional POVMs with two rank-three effects and three rank-two effects

## Original statement

    Does there exist a finite-outcome extreme positive operator-valued measure on $\mathbb{C}^6$ whose multiset of effect ranks at least two is exactly $\{\!\{3,3,2,2,2\}\!\}$? In the authors’ notation this is $(3_2,2_3)_6$. Rank-one effects are allowed, and the finite number of outcomes is part of the existence question.

## Source or original work

    Erkka Haapasalo and Juha-Pekka Pellonpää, Effective methods for constructing extreme quantum observables. See the last sentence of the paragraph on dimension six in Section Four, page six of the first arXiv version.

## Definitions and assumptions

    For a positive integer $N$, a family $M=(M_j)_{j=1}^{N}$ of complex $6\times6$ matrices is a POVM if each $M_j$ is positive semidefinite and $\sum_{j=1}^{N} M_j=I_6$. Such a POVM is extreme if for every pair of POVMs $A=(A_j)_{j=1}^{N}$ and $B=(B_j)_{j=1}^{N}$ on the same outcome set, the identities
    $$
    M_j=\frac{A_j+B_j}{2}\qquad (1\le j\le N)
    $$
    imply $A=B=M$. The rank multiset counts each outcome separately and omits effects of rank zero or one.
