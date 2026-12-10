# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Zaman's OEIS A395348 conjecture on the spiral queens recurrence

## Original statement

    Consider the alternating greedy queen placement on the integer square lattice whose cells are numbered by the square spiral starting at $0$ at the origin. Black moves first. On each turn the player places a queen in the least-numbered unoccupied cell that is unattacked by all opposing queens already placed. Let $a(n)$ denote the label of the cell occupied by Black on Black's $(n+1)$-st move, so $a(0)=0$. Prove that the infinite sequence of moves exists uniquely and satisfies $a(n+4)=a(n)+8n+34$ for every integer $n\ge 2$.

## Source or original work

    Jonas Karlsson and N. J. A. Sloane, The On-Line Encyclopedia of Integer Sequences, A395348 (April 20, 2026), FORMULA (Rahid Zaman, November 18, 2026).

## Definitions and assumptions

    The square lattice is infinite in both directions. For instance, in coordinates the spiral begins at $(0,0)$, then $(1,0)$, $(1,1)$, $(0,1)$, $(-1,1)$ and continues counterclockwise on successive square rings. For a positive integer $r$, the ring $\max(|x|,|y|)=r$ has $8r$ cells and starts at label $(2r-1)^2$ at $(r,1-r)$. Queens attack along a shared row, column or either diagonal. Previously placed queens stay in their cells, and a queen of either color prevents reuse of its cell. Only earlier queens of the opposite color impose attack restrictions. If $m(t)$ is the label at turn $t\in\mathbb{N}$, with Black on even turns, then $a(n)=m(2n)$.
