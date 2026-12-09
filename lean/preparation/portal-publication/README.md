# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Mahmoud’s Question 5.4 on local-unitary equivalence of two stabilizer-code pairs

## Original statement

    Theorem 5.3(ii) gives the two $[[5,2]]$ stabilizer codes $S_A,S_B$, and Theorem 5.3(iii) gives the two $[[6,3]]$ codes $S_+,S_-$. Their generators are
    
    $$
    \begin{aligned}
    S_A&=\langle ZZZZI,XXIIX,IIXXX\rangle,&
    S_B&=\langle ZZIZX,XIZXI,IXXYI\rangle,\\
    S_+&=\langle XXIIXX,IIXXXX,ZZZZIX\rangle,&
    S_-&=\langle XXZXII,ZZXYII,IZZZXX\rangle.
    \end{aligned}
    $$
    
    Write $\mathcal C(S)$ for the codespace of $S$. Does at least one of the two pairs $(S_A,S_B)$ and $(S_+,S_-)$ admit a product of single-qubit unitaries composed with a qubit permutation that maps the first codespace onto the second? For a pair $(S,T)$ of length $n$, the required equality is
    
    $$(U_1\otimes\cdots\otimes U_n)P_\sigma\,\mathcal C(S)=\mathcal C(T),\qquad U_j\in U(2),\quad \sigma\in S_n.$$

## Source or original work

    Ali Assem Mahmoud, Minimal Counterexamples of the MacWilliams Extension Theorem for Stabilizer Codes, arXiv:2607.26214v1 (2026). Theorem 5.3(ii)–(iii), pp. 10–11, and Question 5.4, first part, p. 11. The same instances are listed in §6.2(1), p. 12.

## Definitions and assumptions

    Each code is full-support and each displayed pair is weight-isometric. Use the standard single-qubit Pauli matrices $I,X,Z$ and $Y=iXZ$. Each word acts by its tensor product in the displayed left-to-right qubit order. The codespace $\mathcal C(S)$ is the joint $+1$ eigenspace of its three displayed generators. In the computational basis, the qubit permutation acts by $(P_\sigma\psi)(x)=\psi(x\circ\sigma)$ for $x\in\{0,1\}^n$. Each pair has its own existential choice of single-qubit unitaries and permutation.
