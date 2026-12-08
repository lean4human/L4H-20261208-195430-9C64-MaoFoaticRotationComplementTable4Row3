# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Mao’s Foatic telescoping conjecture for rotation–complement (Table 4, row 3)

## Original statement

    Let $N\ge 1$ and $p\in S_N$, acting on $\{1,\ldots,N\}$. Write $[P]$ for the integer indicator of $P$, and set $A(p)=[p(1)=1]$, $B(p)=[p(N)=N]$, and $K(p)=[p(N)=1]$.
    
    Let $F$ be the Foata bijection obtained by starting each cycle at its maximum, ordering the cycles by increasing maxima, and erasing the parentheses. In one-line notation, let $R$ reverse positions and $C$ replace each value $a$ by $N+1-a$. Put $Q^2=C\circ R$ and $T=C\circ F^{-1}\circ Q^2\circ F$.
    
    For the function $f(p)=-B(p)-K(p)$, does the following identity hold for every $N\ge 1$ and every $p\in S_N$?
    
    $$A(p)-B(p)=f(p)-f(T(p)).$$

## Source or original work

    Peter Mao, Foatic Homomesy, arXiv:2610.40882v1 (29 October 2026). §7, Table 4, row 3 and caption, p. 36.

## Definitions and assumptions

    The size $N$ is a positive integer. Canonical cycles include all singleton cycles. Apply $F$, then $Q^2$, then $F^{-1}$, then $C$. The term $K(p)$ uses the image of the last position, $p(N)$.
