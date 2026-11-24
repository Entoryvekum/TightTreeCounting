# Tight Tree Counting in Lean

This project formalizes lower bounds for embeddings of tight trees in finite simple
uniform hypergraphs using Lean 4 and mathlib, including tree-counting bounds for
ordinary graphs. It counts labelled, injective, edge-preserving maps.

The underlying counting conjecture is due to **Dhruv Mubayi and Jacques Verstraëte**.
Their tight-tree hypergraph formulation is Conjecture 2 in Section 2.2 of
*Kalai's Conjecture for Tight Trees* (2026), following their earlier work
*Counting Trees in Graphs* (2016). [2026 paper](https://arxiv.org/html/2609.08012v1),
[2016 paper](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v23i3p39).

The proof uses square-zero products with nonnegative real coefficients, integrated
lower quantiles, root-transfer and product inequalities, and structural induction
on tight trees. The main theorem allows positive real normalization parameters
satisfying the shadow bound. The development also includes falling-factorial
corollaries, shadow extremal bounds, and sharpness constructions using disjoint
unions of cliques.

- The public entry point is [TightTreeCounting.lean](TightTreeCounting.lean).
- The main theorem is `TightTreeCounting.tight_tree_counting`, proved in [Main.lean](TightTreeCounting/Main.lean).
- Counting bounds for mathlib's `SimpleGraph` and `IsTree` are provided in [NativeGraphTree.lean](TightTreeCounting/NativeGraphTree.lean).

The project uses Lean `4.36.0` and mathlib `v4.36.0`, with dependency versions pinned
in the repository configuration. From the repository root, fetch the mathlib build
cache and build the project.

```bash
lake exe cache get
lake build
```
