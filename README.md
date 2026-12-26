# Sharpness of Sumner's Universal Tournament Conjecture (Lean 4)

A Lean 4 (`v4.36.0`) formalization proving that the $2n - 2$ bound in Sumner's universal tournament conjecture is sharp (`SumnerUniversalTournamentConjecture.sumner_conjecture.variants.sharp`), matching `FormalConjectures/Wikipedia/SumnerUniversalTournamentConjecture.lean` in `google-deepmind/formal-conjectures`.

## Main Result

```lean
theorem sumner_conjecture.variants.sharp (n : ℕ) (hn : 2 ≤ n) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (D : Digraph W) (_ : DecidableRel D.Adj),
      Fintype.card W = n ∧ IsOrientedTree D ∧
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : Digraph V) (_ : DecidableRel G.Adj),
        Fintype.card V = 2 * n - 3 ∧ G.IsTournament ∧ ¬ Embeds D G
```

## Proof Overview

For any $n \ge 2$, let $m = 2n - 3$:

1. **Out-star oriented tree**: On $W = \operatorname{Fin} n$, define the out-star digraph `outStar n` with arcs $0 \to v$ for all $v \ne 0$. Its underlying undirected graph `starGraph n` is connected and acyclic (any walk of length $\ge 3$ repeats a vertex because every edge meets $0$), so `outStar n` is an oriented tree on $n$ vertices.
2. **Regular cyclic tournament**: On $V = \operatorname{Fin} m$, define `regTournament n` with $u \to v$ iff $(v + m - u) \bmod m \in \{1, \dots, n - 2\}$. Since $m = 2(n - 2) + 1$ is odd, for every distinct $u \ne v$ the residues $(v - u) \bmod m$ and $(u - v) \bmod m$ sum to $m$, so exactly one lies in $\{1, \dots, n - 2\}$.
3. **Out-degree obstruction**: Any injective digraph homomorphism $f : \operatorname{outStar} n \hookrightarrow \operatorname{regTournament} n$ maps the $n - 1$ nonzero vertices of $\operatorname{Fin} n$ injectively into the out-neighborhood of $f(0)$, which injects into $\operatorname{Icc} 1 (n - 2)$ of size $n - 2 < n - 1$, contradiction.

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Axioms**: `[propext, Classical.choice, Quot.sound]`
- **Build**: `lake build Challenge Solution` (1.2s, 0 `sorry`, 0 warnings in `Solution.lean`)

## Author & License

- **Author / Maintainer**: 洪浩淼 (Hong Haomiao)
- **License**: Apache-2.0 (see `LICENSE`)

## Proof development

Hong Haomiao (洪浩淼) directed the project and maintains this repository. Gemini Neon generated and debugged the Lean proofs. Agents checked the target statements and ran the verification workflow.

The same sharpness example also appears in [PR #7934](https://github.com/google-deepmind/formal-conjectures/pull/7934) and [PR #9495](https://github.com/google-deepmind/formal-conjectures/pull/9495). This repository makes no priority claim.
