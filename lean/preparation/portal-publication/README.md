# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Is the maximally mixed state the only state with a Bayesian inverse for a three-weight Pauli channel?

## Original statement

    Show that for every Pauli channel $\mathcal P$ specified below and every qubit density matrix $\rho$, a Bayesian inverse of $\mathcal P$ with respect to $\rho$ exists if and only if $\rho=I_2/2$. Also verify Hilbert–Schmidt self-adjointness, $\mathcal P^\dagger=\mathcal P$, so the same Pauli channel appears on both sides of the quantum Bayes rule.

## Source or original work

    Ouyang Ting, James Fullwood, and Zhen Wu, Operational time-reversal symmetry for unital qubit channels, arXiv:2605.10375v1 (2026). The three-weight question is in Section V, page 7, final paragraph before Acknowledgments. See Section II, page 2, equation (1) for Bayesian inversion and Section II, page 3, equation (3) for the Pauli channel.

## Definitions and assumptions

    Let $p_0,p_1,p_2,p_3\ge 0$ satisfy $\sum_{\mu=0}^3p_\mu=1$ with exactly three nonzero entries. Let $\sigma_0=I_2$ and let $\sigma_1,\sigma_2,\sigma_3$ be the standard Pauli matrices $X,Y,Z$. The Pauli channel is
    $$\mathcal P(A)=\sum_{\mu=0}^3p_\mu\sigma_\mu A\sigma_\mu,\qquad A\in M_2(\mathbb C).$$
    A qubit density matrix satisfies $\rho\succeq 0$ and $\operatorname{Tr}(\rho)=1$. The quantifier includes pure states.
    
    For a linear map $\mathcal N$ on $M_2(\mathbb C)$, put
    $$\mathscr J[\mathcal N]=(\mathrm{id}\otimes\mathcal N)(\mathrm{SWAP}),\qquad
    \mathrm{SWAP}=\sum_{i,j=0}^1 |i\rangle\langle j|\otimes |j\rangle\langle i|.$$
    A Bayesian inverse of $\mathcal P$ with respect to $\rho$ is a completely positive trace-preserving complex-linear map $\mathcal F$ on $M_2(\mathbb C)$ satisfying
    $$\{\mathcal P(\rho)\otimes I_2,\mathscr J[\mathcal F]\}
    =\{I_2\otimes\rho,\mathscr J[\mathcal P^\dagger]\},$$
    where $\{A,B\}=AB+BA$ and $\mathcal P^\dagger$ is the adjoint for the Hilbert–Schmidt inner product $\langle A,B\rangle=\operatorname{Tr}(A^\dagger B)$.
