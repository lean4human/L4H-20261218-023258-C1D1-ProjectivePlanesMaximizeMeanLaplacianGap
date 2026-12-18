# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Do finite projective-plane incidence graphs maximize the unnormalized Laplacian gap from the mean?

## Original statement

    Are the incidence graphs of finite projective planes extremal for the spectral gap from the average of eigenvalues of the unnormalized graph Laplacian?
    
    For a finite connected simple graph $G=(V,E)$, let $L_G=D_G-A_G$, where $D_G$ is the degree matrix and $A_G$ is the adjacency matrix. Define
    $$
    \mu(G)=\frac{\operatorname{tr}(L_G)}{|V|}=\frac{2|E|}{|V|},\qquad
    \gamma(G)=\min_{\lambda\in\sigma_{\mathbb R}(L_G)}|\lambda-\mu(G)|.
    $$
    The mean counts eigenvalues with multiplicity.
    
    For each finite projective plane, let $I$ denote its point–line incidence graph. Let $G$ be any finite connected simple graph on at least three vertices with $\mu(G)=\mu(I)$. Does $\gamma(G)\leq\gamma(I)$ always hold?

## Source or original work

    Yuhan Guo and Dong Zhang, Finite projective planes meet spectral gaps, arXiv:2509.06247v2, 30 September 2025, Section 4, Question 2, p. 19.

## Definitions and assumptions

    Question 2 asks about extremality without specifying a degree constraint. Here the comparison fixes the mean degree, which equals the mean eigenvalue of the unnormalized Laplacian. The incidence graph of a projective plane of order $q$ is connected and $(q+1)$-regular. For regular competitors of degree $q+1$, Theorem 1 gives this bound because the Laplacian is the adjacency matrix subtracted from $(q+1)$ times the identity. The frozen target also permits irregular competitors at the same mean degree.
