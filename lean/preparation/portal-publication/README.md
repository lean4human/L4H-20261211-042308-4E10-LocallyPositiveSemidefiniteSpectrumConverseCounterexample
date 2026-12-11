# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Counterexample to the converse spectral condition for locally positive semidefinite matrices

## Original statement

    Show that there exist integers $n,k$ with $1\le k\le n$ and a vector $\lambda\in\mathbb R^n$ such that
    $$S_j(\lambda)\ge 0\qquad(1\le j\le k),$$
    but there is no complex Hermitian $n\times n$ matrix with eigenvalues $\lambda_1,\ldots,\lambda_n$ (counting multiplicity) that is $k$-locally positive semidefinite. This is the explicit counterexample question for the converse of Theorem 2.

## Source or original work

    Nathaniel Johnston, Shirin Moein, Rajesh Pereira and Sarah Plosker, Physical Review A 106, 052417 (2022), arXiv:2205.05110v2. Section 5, final sentence of the third item, printed page 17. See also Section 3, Theorem 2 and equation (4), page 6, and Definition 1, page 4.

## Definitions and assumptions

    For $1\le j\le n$, let
    $$S_j(\lambda)=\sum_{1\le i_1<\cdots<i_j\le n}\prod_{r=1}^j\lambda_{i_r}.$$
    A complex Hermitian matrix $X$ is $k$-locally positive semidefinite if $v^*Xv\ge0$ for every $v\in\mathbb C^n$ with at most $k$ nonzero coordinates. Equivalently, every $k\times k$ principal submatrix of $X$ is positive semidefinite. Every Hermitian matrix with the specified spectrum has the form $U\operatorname{diag}(\lambda)U^*$ for a complex unitary matrix $U$. The source establishes the converse in the cases $k=1$, $k=n-1$ and $k=n$. Its counterexample question gives no specific dimension threshold.
