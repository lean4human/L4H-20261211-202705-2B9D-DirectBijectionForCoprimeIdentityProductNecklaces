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

## Source attribution

Authors: Darij Grinberg, Peter Mao

Location: Section Ten, final paragraph on printed page thirty-two, immediately before Further directions.

Darij Grinberg and Peter Mao posed the construction in the final paragraph of Section Ten. Their Theorem Three dot One establishes the cyclic count, and Theorem Seven dot One gives a bijection with homogeneous necklaces.

Previous manuscript commit: `64d00fd6878f48cbffb7db412926695170089131`

## 中文题名

互素情形下乘积为单位元的项链的直接双射

## 中文题面

循环群 $C_n$ 通过旋转作用在 $G^n$ 上，生成元的右移为 $(a_1,\ldots,a_n)\mapsto(a_n,a_1,\ldots,a_{n-1})$。子集 $X_n(G)=\{(a_1,\ldots,a_n)\in G^n:a_1\cdots a_n=1\}$ 在此作用下保持不变。乘积按所写顺序计算。$G^n/C_n$ 的元素是以 $G$ 为颜色集合的普通项链，$X_n(G)/C_n$ 的元素是乘积为单位元的项链。

构造直接双射 $G^n/C_n\longleftrightarrow G\times(X_n(G)/C_n)$。在形式化目标中，给出有序元组之间的双射 $E\colon G^n\longrightarrow G\times X_n(G)$，使其诱导所求的双射。若 $E(a)=(g,b)$，则对每次旋转 $\rho^k$ 都要求 $E(\rho^k a)=(g,\rho^k b)$，其中 $\rho$ 是生成元的右移。
