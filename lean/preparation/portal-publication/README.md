# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Is the Minimum Abelian Cayley Host Decision Problem NP-Hard?

## Original statement

    For a finite simple graph $G$, let $\eta(G)$ be the least order of a finite abelian group $\Gamma$ for which some Cayley graph $\operatorname{Cay}(\Gamma,S)$ contains $G$ as an induced subgraph. Here the group is written additively, $S=-S$, and $0\notin S$. An induced embedding is an injection $f\colon V(G)\to\Gamma$ such that for every pair of distinct vertices $u,v$, the pair is an edge of $G$ if and only if $f(u)-f(v)\in S$.
    
    Is the decision problem with input a finite simple graph $G$ and an integer $N$, and with yes-instances exactly those satisfying $\eta(G)\le N$, NP-hard under polynomial-time many-one reductions?

## Source or original work

    Rigobert Fokam Souop and Laurent Bitjoka posed this question in Section Nine, Problem Five, on page fifteen of Minimum Abelian Cayley Hosts: Complete Multipartite Graphs, Double Stars, and a Lower Bound for the Tree Problem of Babai and Sós, version one, dated November twenty-eighth, 2026.

## Definitions and assumptions

    The group and its connection set are unrestricted within the definition above. The connection set may be empty and the host may be disconnected. The graph and the integer bound are both part of the input.
    
    The Lean target uses binary words. It encodes the vertex count in unary with a delimiter, followed by the full adjacency matrix in row order, followed by the sign and binary magnitude of the bound. The magnitude starts with the least significant bit and zero is represented by a single zero bit. Malformed words are outside the decision language. NP-hardness asks that each language in NP admit a total polynomial-time map to this language which preserves membership in both directions on every input word.
