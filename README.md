# The Microscopic Weighting on a Metric Space (Roff–Willerton, Theorems 3.1(3) and 3.8) in Lean 4

A complete, sorry-free Lean 4 (`v4.35.0-rc2` / Mathlib `v4.35.0-rc2`) formalization of two results of E. Roff and S. Willerton, *The microscopic weighting on a metric space* ([arXiv:2607.05349](https://arxiv.org/abs/2607.05349)).

Let $X$ be a finite metric space with distance matrix $D = (d(x_i, x_j))$ and similarity matrices $Z(t) = (e^{-t\, d(x_i, x_j)})$. The *weighting at scale* $t$ is $w(t) = Z(t)^{-1}\mathbf{1}$, and $X$ *admits a microscopic weighting* when $w(t)$ converges as $t \to 0^+$; the limit is the microscopic weighting. A *gauging* for $D$ is a vector $g$ with $\mathbf{1}^{\mathsf T} g = 1$ and $D g = c\,\mathbf{1}$ for a scalar $c$, the *concentration* $\mathrm{con}(D)$; if no gauging exists, $\mathrm{con}(D) = \infty$.

> **Theorem 3.1(3) (`MicroscopicWeighting.hasFiniteConcentration_of_hasMicroscopicWeighting`).**
> If a nonempty finite metric space admits a microscopic weighting, then its distance matrix has finite concentration. (The microscopic weighting is a gauging for $D$.)

> **Theorem 3.8, first part (`MicroscopicWeighting.hasMicroscopicWeighting_iff_of_isUnit`).**
> If the distance matrix $D$ of a nonempty finite metric space is invertible, then the space admits a microscopic weighting if and only if $\mathrm{con}(D) \neq \infty$.

> **Theorem 3.8, second part (`MicroscopicWeighting.microscopic_weighting_unique_gauging_of_isUnit`).**
> If $D$ is invertible and $\mathrm{con}(D) \neq \infty$, then $D$ has exactly one gauging $g$, and $g$ is the microscopic weighting: $w(t) \to g$ as $t \to 0^+$.

> **Uniqueness of concentration (`MicroscopicWeighting.concentration_unique`).**
> All gaugings of a symmetric real matrix have the same concentration (the remark after Definition 2.3).

Theorem numbers follow version 1 of the paper. Theorem 3.1 keeps its number in version 2, and Theorem 3.8 is Corollary 3.8 there. Conjecture 3.3 of version 1, the equivalence without the invertibility hypothesis, is false (Kitamura; Remark 3.3 of version 2) and is not part of this repository.

```lean
theorem concentration_unique {M : Matrix X X ℝ} (hM : M.IsSymm) {g g' : X → ℝ} {c c' : ℝ}
    (h : IsGauging M g c) (h' : IsGauging M g' c') : c = c'

theorem hasFiniteConcentration_of_hasMicroscopicWeighting
    (h : HasMicroscopicWeighting X) : HasFiniteConcentration (distanceMatrix X)

theorem hasMicroscopicWeighting_iff_of_isUnit (h : IsUnit (distanceMatrix X).det) :
    HasMicroscopicWeighting X ↔ HasFiniteConcentration (distanceMatrix X)

theorem microscopic_weighting_unique_gauging_of_isUnit (h : IsUnit (distanceMatrix X).det)
    (hc : HasFiniteConcentration (distanceMatrix X)) :
    ∃ (g : X → ℝ) (c : ℝ), IsGauging (distanceMatrix X) g c ∧
      (∀ (g' : X → ℝ) (c' : ℝ), IsGauging (distanceMatrix X) g' c' → g' = g ∧ c' = c) ∧
      Tendsto (weighting X) (𝓝[>] 0) (𝓝 g)
```

The four statements are declared in `namespace MicroscopicWeighting`, with the definitions opened from `Arxiv.«2607.05349»` (see *Relation to Formal Conjectures* below). Here `X` is any type with `[Fintype X] [DecidableEq X] [MetricSpace X]`. `hasFiniteConcentration_of_hasMicroscopicWeighting` and `hasMicroscopicWeighting_iff_of_isUnit` also assume `[Nonempty X]`: on the empty space the weighting converges trivially while no gauging exists. `concentration_unique` needs only `[Fintype X]`.

## Definitions (`Challenge.lean`, `MicroscopicWeighting/Defs.lean`)

| Paper | Lean | Meaning |
| --- | --- | --- |
| $Z(t)$ | `similarityMatrix X t` | `Matrix.of fun i j => Real.exp (-t * dist i j)` |
| $D$ | `distanceMatrix X` | `Matrix.of fun i j => dist i j` |
| $w(t) = Z(t)^{-1}\mathbf{1}$ | `weighting X t` | `(similarityMatrix X t)⁻¹ *ᵥ 1`, with Mathlib's `Matrix.inv` (which is `0` on singular matrices) |
| $X$ admits a microscopic weighting (Definition 1.1) | `HasMicroscopicWeighting X` | `∃ w, Tendsto (weighting X) (𝓝[>] 0) (𝓝 w)`: componentwise convergence as $t \to 0^+$ |
| $g$ is a gauging for $M$ with concentration $c$ (Definition 2.3) | `IsGauging M g c` | `∑ i, g i = 1 ∧ M *ᵥ g = Function.const X c` |
| $\mathrm{con}(M) \neq \infty$ (Definition 2.4) | `HasFiniteConcentration M` | `∃ g c, IsGauging M g c` |
| $D$ is invertible | `IsUnit (distanceMatrix X).det` | |

Because `Matrix.inv` returns `0` on singular matrices, `weighting X t` is the paper's $w(t)$ only where $Z(t)$ is invertible. The library proves that this holds for all sufficiently small $t > 0$ (`eventually_isUnit_det_similarityMatrix`), so the limit in `HasMicroscopicWeighting` is the limit of the paper.

## Relation to Formal Conjectures

The six definitions are reproduced verbatim, in namespace (`Arxiv.«2607.05349»`), name, universe parameters, type and body, from [`FormalConjectures/Arxiv/2607.05349/MicroscopicWeighting.lean`](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2607.05349/MicroscopicWeighting.lean) of `google-deepmind/formal-conjectures` (commit `f606af160664c5a10952e9a957b100a1cd45bbeb`). The statements `concentration_unique`, `hasFiniteConcentration_of_hasMicroscopicWeighting` and `hasMicroscopicWeighting_iff_of_isUnit` have the upstream types, also verbatim. At that commit the last two carry `sorry` upstream; this repository proves them. The fourth statement, `microscopic_weighting_unique_gauging_of_isUnit`, is new and formalizes the second sentence of Theorem 3.8. `Challenge.lean` imports Mathlib modules instead of `FormalConjecturesUtil`, drops the `@[category …]` attributes, and leaves out the upstream declaration `microscopic_weighting_iff_finite_concentration` (the disproof of Conjecture 3.3, which has its own formal proof by Kitamura).

**Namespaces.** Upstream declares the theorems in `namespace Arxiv.«2607.05349»`. Palomar's comparator configuration accepts only unescaped identifier components, so `Challenge.lean` and `Solution.lean` declare the four compared theorems in `namespace MicroscopicWeighting`, with identical types, while the definitions stay in `Arxiv.«2607.05349»`. The library also proves the theorems under their upstream names: `Arxiv.«2607.05349».concentration_unique`, `Arxiv.«2607.05349».hasFiniteConcentration_of_hasMicroscopicWeighting` and `Arxiv.«2607.05349».hasMicroscopicWeighting_iff_of_isUnit` in `MicroscopicWeighting/Proof.lean` have exactly the upstream names and types, and each compared theorem in `Solution.lean` is the corresponding one of these.

The agreement was checked in two ways: every definition and signature of the upstream file occurs literally in `Challenge.lean`, and the fully elaborated declarations (`pp.explicit`, `pp.universes`) printed from the upstream file agree with those printed from `Challenge.lean` and from the library. Within the six definitions the only textual change is one word in the docstring of `HasFiniteConcentration`, which no longer says that `concentration_unique` is stated "above". The two upstream definitions `similarityMatrix` and `distanceMatrix` take a `[Fintype X]` argument that their bodies do not use; it is kept for this reason.

## Proof Architecture (`MicroscopicWeighting/Proof.lean`, 449 lines)

Write $A(t)$ for the matrix of difference quotients $A(t)_{ij} = (1 - e^{-t\, d(x_i, x_j)})/t$ (`slopeMatrix`). Everything rests on the exact first-order expansion

$$Z(t) = \mathbf{1}\mathbf{1}^{\mathsf T} - t\,A(t) \quad (t \neq 0), \qquad A(t) \to D \quad (t \to 0^+),$$

proved as `similarityMatrix_mulVec` and `tendsto_slopeMatrix`.

1. **Gaugings of an invertible matrix (`IsGauging.eq_smul_inv_mulVec_one`, `IsGauging.mul_sum_inv_mulVec_one`):** if $M$ is invertible and $g$ is a gauging with concentration $c$, then $g = c\,M^{-1}\mathbf{1}$ and $c \cdot \mathbf{1}^{\mathsf T} M^{-1} \mathbf{1} = 1$. In particular $c \neq 0$ (Lemma 2.6) and $c$ is the reciprocal of the magnitude of $M$ (Theorem 2.7 for invertible $M$).
2. **Invertibility of $Z(t)$ (`eventually_isUnit_det_similarityMatrix`):** $t \mapsto \det Z(t)$ is a finite sum of products of exponentials, hence analytic on $\mathbb{R}$ (`analyticOnNhd_det_similarityMatrix`). Since distinct points are at positive distance, $Z(t) \to I$ and $\det Z(t) \to 1$ as $t \to \infty$ (`tendsto_det_similarityMatrix_atTop`). By the identity theorem the zeros of $\det Z(t)$ are isolated (`eventually_det_similarityMatrix_ne_zero`), so $Z(t)$ is invertible for all small $t > 0$ and $w(t)$ is the unique solution of the weight equation $Z(t)\,w = \mathbf{1}$ (`similarityMatrix_mulVec_weighting`, `weighting_eq_of_mulVec_eq_one`).
3. **Theorem 3.1 (`tendsto_magnitude_slope`, `isGauging_of_tendsto_weighting`):** for small $t > 0$ the weight equation and the expansion give $A(t)\,w(t) = \frac{\mathbf{1}^{\mathsf T} w(t) - 1}{t}\,\mathbf{1}$ (`slopeMatrix_mulVec_of_mulVec_eq_one`). If $w(t) \to \hat w$, the left-hand side tends to $D \hat w$. Hence every entry of $D \hat w$ is the limit of the same scalar function $(\mu(t) - 1)/t$, where $\mu(t) = \mathbf{1}^{\mathsf T} w(t)$ is the magnitude, and $D \hat w$ is a constant vector. Multiplying by $t$ gives $\mu(t) \to 1$ (`tendsto_magnitude`, the one-point property of Theorem 3.1(1)), so $\mathbf{1}^{\mathsf T} \hat w = 1$ and $\hat w$ is a gauging.
4. **Theorem 3.8, convergence (`tendsto_weighting_of_isGauging`):** let $D$ be invertible with a gauging $g$ of concentration $c$, and put $u_0 = D^{-1}\mathbf{1}$, so that $g = c\,u_0$ and $c\,\mathbf{1}^{\mathsf T} u_0 = 1$. Because $A(t) \to D$, the matrix $A(t)$ is invertible for small $t > 0$ and $u(t) = A(t)^{-1}\mathbf{1} \to u_0$ by continuity of the matrix inverse. With $s(t) = \mathbf{1}^{\mathsf T} u(t)$,

   $$Z(t)\,\frac{u(t)}{s(t) - t} = \frac{s(t)\,\mathbf{1} - t\,\mathbf{1}}{s(t) - t} = \mathbf{1}$$

   (`similarityMatrix_mulVec_smul_inv_slopeMatrix`), so $w(t) = u(t)/(s(t) - t)$. Since $s(t) - t \to \mathbf{1}^{\mathsf T} u_0 \neq 0$, we get $w(t) \to u_0 / (\mathbf{1}^{\mathsf T} u_0) = g$.
5. **Theorem 3.8, conclusion:** the equivalence combines steps 3 and 4. Every gauging is the limit of $w(t)$ and limits are unique, so the gauging is unique; its concentration is unique by `concentration_unique`.

Also proved, although not among the four compared theorems: the formula $\lim_{t \to 0^+} w(t) = \mathrm{con}(D)\,D^{-1}\mathbf{1}$ (`tendsto_weighting_smul_inv_mulVec_one`), and Theorem 3.1(2)–(3) in the form $(\mu(t) - 1)/t \to \mathrm{con}(D)$ as $t \to 0^+$ (`tendsto_magnitude_slope_concentration`): the magnitude function has right derivative $\mathrm{con}(D)$ at zero.

### Differences from the paper's proofs

The statements are those of the paper; the proofs take a shorter route. The paper proves Theorem 3.1(3) by differentiating the weight equation and passing to the limit in $w'(t)$, whereas the proof here uses only difference quotients of $Z$ at zero and never differentiates $w$. For Theorem 3.8, version 1 expands $\det Z(t)$ and the adjugate of $Z(t)$ as power series in $t$ (Lemma 3.7), and version 2 uses a perturbation result for the inverse of $\mathbf{1}\mathbf{1}^{\mathsf T} - tD + O(t^2)$ (Proposition 3.6). Here the weight equation is solved exactly through $A(t)^{-1}$, with no remainder term to estimate.

## Verification

- **Lean toolchain:** `leanprover/lean4:v4.35.0-rc2` / Mathlib `v4.35.0-rc2`
- **Axioms:** Standard Lean axioms only (`[propext, Classical.choice, Quot.sound]`); zero `sorry`, zero `native_decide`
- **Checks:** `lake build`, `#print axioms` on the four compared theorems, `lake env leanchecker Solution`, `scripts/check-lean-sources.py`, `scripts/validate-formalization.rb`, and a local `lake comparator --inadvisably-no-sandbox` run on `comparator.json`, which the Lean kernel and the toolchain's NanoDa and con-ron kernels accept. `scripts/verify-comparator.sh` runs the same comparison inside a sandbox (Linux, needs `bwrap`), and `.github/workflows/palomar-preflight.yml` runs the Palomar preflight in CI.
- **Definitions:** `definition_names` in `comparator.json` is empty, so the comparator does not treat any definition as a hole to be filled: the six definitions, and every other declaration the statements depend on, must be identical in `Challenge.lean` and in the solution, bodies included. The definition block of `Challenge.lean` and of `MicroscopicWeighting/Defs.lean` is the same text.

## References

- E. Roff and S. Willerton, *The microscopic weighting on a metric space*, arXiv:2607.05349 [math.MG] (2026), https://arxiv.org/abs/2607.05349.
- Formal Conjectures, `FormalConjectures/Arxiv/2607.05349/MicroscopicWeighting.lean`, https://github.com/google-deepmind/formal-conjectures (commit `f606af160664c5a10952e9a957b100a1cd45bbeb`).
- K. Kitamura, *microscopic-weighting-counterexample*, a Lean disproof of Conjecture 3.3 of version 1, https://github.com/KitaKen1/microscopic-weighting-counterexample.

## License

Apache-2.0 (see `LICENSE`). The definitions and three of the theorem statements come from Formal Conjectures, which is also licensed under Apache-2.0.
