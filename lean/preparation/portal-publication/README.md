# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Pronko’s Conjecture 1 on annihilation in nontrivial translation sectors of the periodic Fredkin chain

## Original statement

    Let $N\ge3$ and take the spin basis $\lvert\uparrow\rangle,\lvert\downarrow\rangle$ of $\mathbb C^2$. The state space is $(\mathbb C^2)^{\otimes N}$. In this ordered basis let
    $$
    \sigma^+=\begin{pmatrix}0&1\\0&0\end{pmatrix},\qquad
    \sigma^-=\begin{pmatrix}0&0\\1&0\end{pmatrix},\qquad
    \sigma^z=\begin{pmatrix}1&0\\0&-1\end{pmatrix},\qquad
    n_\uparrow=\tfrac12(I_2+\sigma^z),\quad n_\downarrow=\tfrac12(I_2-\sigma^z).
    $$
    A site subscript places an operator on that tensor factor and acts as the identity elsewhere. Number the sites from $1$ to $N$ with indices read modulo $N$. Let $P_{j,j+1}$ exchange the indicated factors and put $\Pi_{j,j+1}=\tfrac12(I-P_{j,j+1})$. Define the Hamiltonian and cyclic translation by
    $$
    H=\sum_{j=1}^{N}\bigl(n_{\uparrow,j}\Pi_{j+1,j+2}+\Pi_{j,j+1}n_{\downarrow,j+2}\bigr),\qquad
    C=P_{1,2}P_{2,3}\cdots P_{N-1,N}.
    $$
    For $\varepsilon\in\{1,-1\}$ let
    $$
    \Sigma^\varepsilon=\sum_{\substack{r_1,\ldots,r_N\in\{-1,0,1\}\\\sum_i r_i=\varepsilon}}
    \sigma_1^{r_1}\cdots\sigma_N^{r_N},
    \qquad
    \sigma_i^0=I,\quad \sigma_i^{1}=\sigma_i^+,\quad \sigma_i^{-1}=\sigma_i^-.
    $$
    For every nonzero $\psi$ and all $E,c\in\mathbb C$ with $H\psi=E\psi$, $C\psi=c\psi$, and $c\ne1$, prove that $\Sigma^1\psi=0$ and $\Sigma^{-1}\psi=0$.

## Source or original work

    Andrei G. Pronko, Symmetries of the periodic Fredkin chain. §3.1, Conjecture 1, p. 7 of arXiv:2507.18291v2. Definitions in §2.1, pp. 3–4, and Eq. (3.1), pp. 6–7.

## Definitions and assumptions

    The chain is periodic with at least three sites, so that each local density acts on three distinct sites. Eigenstates are nonzero simultaneous eigenvectors of the Hamiltonian and the cyclic translation, with complex scalars.
