# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A direct bijection for identity-product necklaces in the coprime case

## Original statement

    Let $C_n$ act on $G^n$ by cyclic rotation, with the generating right shift $(a_1,\ldots,a_n)\mapsto(a_n,a_1,\ldots,a_{n-1})$. The subset $X_n(G)=\{(a_1,\ldots,a_n)\in G^n:a_1\cdots a_n=1\}$ is invariant under this action. The product is taken in the displayed order. The orbits in $G^n/C_n$ are the ordinary necklaces with colors in $G$, and the orbits in $X_n(G)/C_n$ are the identity-product necklaces.
    
    Construct a direct bijection $G^n/C_n\longleftrightarrow G\times(X_n(G)/C_n)$. For the formal target, give a bijection $E\colon G^n\longrightarrow G\times X_n(G)$ on ordered tuples that induces the required bijection. If $E(a)=(g,b)$, require $E(\rho^k a)=(g,\rho^k b)$ for every rotation $\rho^k$, where $\rho$ is the generating right shift.

## Source or original work

    Darij Grinberg and Peter Mao. Necklaces over a Group with Identity Product. Fourth arXiv version, August 2026. Section Ten, final paragraph on printed page thirty-two, immediately before Further directions.

## Definitions and assumptions

    Let $G$ be a finite group with identity $1$. Let $n$ be a positive integer with $\gcd(n,|G|)=1$.
