/-
Copyright 2026 The Formal Conjectures Authors.
Modifications Copyright 2026 Eonwoo Yoo.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-!
# The microscopic weighting on a metric space

Statements from E. Roff and S. Willerton, *The microscopic weighting on a metric space*,
arXiv:2607.05349 (2026): the remark after Definition 2.3, Theorem 3.1(3) and Theorem 3.8
(Corollary 3.8 in version 2). The six definitions and the types of the first three theorems are
verbatim those of `FormalConjectures/Arxiv/2607.05349/MicroscopicWeighting.lean` in
`google-deepmind/formal-conjectures` (commit `f606af160664c5a10952e9a957b100a1cd45bbeb`).
Upstream declares the theorems in `namespace Arxiv.«2607.05349»`; Palomar Comparator requires
unescaped identifier components in `comparator.json`, so the definitions remain there and the
compared theorems are declared in `namespace MicroscopicWeighting` with identical types.
-/

open Filter Matrix

open scoped Topology

namespace Arxiv.«2607.05349»

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] [MetricSpace X]

/-- The similarity matrix $Z(t)_{ij} = e^{-t \cdot d(x_i, x_j)}$ of a finite metric space. -/
noncomputable def similarityMatrix (X : Type*) [Fintype X] [MetricSpace X] (t : ℝ) :
    Matrix X X ℝ :=
  Matrix.of fun i j => Real.exp (-t * dist i j)

/-- The distance matrix $D_{ij} = d(x_i, x_j)$ of a finite metric space. -/
noncomputable def distanceMatrix (X : Type*) [Fintype X] [MetricSpace X] : Matrix X X ℝ :=
  Matrix.of fun i j => dist i j

/-- The weighting $\vec{w}(t) = Z(t)^{-1}\mathbf{1}$ at scale `t`.

`Matrix.inv` is `0` on singular matrices, so this is only the intended vector where `Z t` is
invertible. The analytic function `t ↦ det (Z t)` tends to `1` as `t → ∞`, so its zeros are
isolated. Hence `Z t` is invertible for all small enough `t > 0`, as required below. -/
noncomputable def weighting (X : Type*) [Fintype X] [DecidableEq X] [MetricSpace X] (t : ℝ) :
    X → ℝ :=
  (similarityMatrix X t)⁻¹ *ᵥ 1

/-- `X` admits a *microscopic weighting* when $\vec{w}(t)$ converges as $t \to 0^+$. -/
def HasMicroscopicWeighting (X : Type*) [Fintype X] [DecidableEq X] [MetricSpace X] : Prop :=
  ∃ w : X → ℝ, Tendsto (weighting X) (𝓝[>] 0) (𝓝 w)

/-- `g` is a *gauging* for `M` with concentration `c`: it sums to `1` and `M g` is the constant
vector `c`. This is Definition 2.3 of the source, which states it for symmetric `M`. -/
def IsGauging (M : Matrix X X ℝ) (g : X → ℝ) (c : ℝ) : Prop :=
  ∑ i, g i = 1 ∧ M *ᵥ g = Function.const X c

/-- `M` has finite concentration, written $\mathrm{con}(M) \neq \infty$ in the source: some
gauging for `M` exists.

Definition 2.4 sets $\mathrm{con}(M)$ to the concentration of any gauging, and to $\infty$ when
there is none, so `con(M) ≠ ∞` is exactly this. Stating it as existence keeps the value of
$\mathrm{con}$ out of the statement; `concentration_unique` is what makes that value well
defined in the first place. -/
def HasFiniteConcentration (M : Matrix X X ℝ) : Prop :=
  ∃ g c, IsGauging M g c

end Arxiv.«2607.05349»

namespace MicroscopicWeighting

open Arxiv.«2607.05349»
variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] [MetricSpace X]

omit [DecidableEq X] [Nonempty X] [MetricSpace X] in
/-- All gaugings of a symmetric matrix share one concentration, so $\mathrm{con}$ is an
attribute of the matrix. The source records this after Definition 2.3, as the calculation
$c = c\mathbf{1}^T v' = (v^TA^T)v' = v^T(c'\mathbf{1}) = c'$, and Definition 2.4 rests on it. -/
theorem concentration_unique {M : Matrix X X ℝ} (hM : M.IsSymm) {g g' : X → ℝ} {c c' : ℝ}
    (h : IsGauging M g c) (h' : IsGauging M g' c') : c = c' := by
  sorry

/-- **Theorem 3.1(3).** If a finite metric space admits a microscopic weighting, then its
distance matrix has finite concentration (the microscopic weighting is a gauging for it). -/
theorem hasFiniteConcentration_of_hasMicroscopicWeighting
    (h : HasMicroscopicWeighting X) : HasFiniteConcentration (distanceMatrix X) := by
  sorry

/-- **Theorem 3.8, first part.** If the distance matrix is invertible, then a microscopic
weighting exists if and only if the distance matrix has finite concentration. -/
theorem hasMicroscopicWeighting_iff_of_isUnit (h : IsUnit (distanceMatrix X).det) :
    HasMicroscopicWeighting X ↔ HasFiniteConcentration (distanceMatrix X) := by
  sorry

omit [Nonempty X] in
/-- **Theorem 3.8, second part.** If the distance matrix is invertible with finite concentration,
it has exactly one gauging `g`, and $\vec{w}(t) \to g$ as $t \to 0^+$. -/
theorem microscopic_weighting_unique_gauging_of_isUnit (h : IsUnit (distanceMatrix X).det)
    (hc : HasFiniteConcentration (distanceMatrix X)) :
    ∃ (g : X → ℝ) (c : ℝ), IsGauging (distanceMatrix X) g c ∧
      (∀ (g' : X → ℝ) (c' : ℝ), IsGauging (distanceMatrix X) g' c' → g' = g ∧ c' = c) ∧
      Tendsto (weighting X) (𝓝[>] 0) (𝓝 g) := by
  sorry

end MicroscopicWeighting
