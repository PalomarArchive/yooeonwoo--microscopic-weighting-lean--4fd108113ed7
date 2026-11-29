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

public import MicroscopicWeighting

@[expose] public section

/-!
# Proved Solution

Supplies complete Lean 4 proofs of `MicroscopicWeighting.concentration_unique`,
`MicroscopicWeighting.hasFiniteConcentration_of_hasMicroscopicWeighting`,
`MicroscopicWeighting.hasMicroscopicWeighting_iff_of_isUnit` and
`MicroscopicWeighting.microscopic_weighting_unique_gauging_of_isUnit`, matching `Challenge.lean`
verbatim. Each is the declaration of the same name in `namespace Arxiv.«2607.05349»`, proved in
`MicroscopicWeighting/Proof.lean`. The proofs depend only on `propext`, `Quot.sound` and
`Classical.choice`.
-/

open Filter Matrix

open scoped Topology

namespace MicroscopicWeighting

open Arxiv.«2607.05349»
variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] [MetricSpace X]

omit [DecidableEq X] [Nonempty X] [MetricSpace X] in
/-- All gaugings of a symmetric matrix share one concentration, so $\mathrm{con}$ is an
attribute of the matrix. The source records this after Definition 2.3, as the calculation
$c = c\mathbf{1}^T v' = (v^TA^T)v' = v^T(c'\mathbf{1}) = c'$, and Definition 2.4 rests on it. -/
theorem concentration_unique {M : Matrix X X ℝ} (hM : M.IsSymm) {g g' : X → ℝ} {c c' : ℝ}
    (h : IsGauging M g c) (h' : IsGauging M g' c') : c = c' :=
  Arxiv.«2607.05349».concentration_unique hM h h'

/-- **Theorem 3.1(3).** If a finite metric space admits a microscopic weighting, then its
distance matrix has finite concentration (the microscopic weighting is a gauging for it). -/
theorem hasFiniteConcentration_of_hasMicroscopicWeighting
    (h : HasMicroscopicWeighting X) : HasFiniteConcentration (distanceMatrix X) :=
  Arxiv.«2607.05349».hasFiniteConcentration_of_hasMicroscopicWeighting h

/-- **Theorem 3.8, first part.** If the distance matrix is invertible, then a microscopic
weighting exists if and only if the distance matrix has finite concentration. -/
theorem hasMicroscopicWeighting_iff_of_isUnit (h : IsUnit (distanceMatrix X).det) :
    HasMicroscopicWeighting X ↔ HasFiniteConcentration (distanceMatrix X) :=
  Arxiv.«2607.05349».hasMicroscopicWeighting_iff_of_isUnit h

omit [Nonempty X] in
/-- **Theorem 3.8, second part.** If the distance matrix is invertible with finite concentration,
it has exactly one gauging `g`, and $\vec{w}(t) \to g$ as $t \to 0^+$. -/
theorem microscopic_weighting_unique_gauging_of_isUnit (h : IsUnit (distanceMatrix X).det)
    (hc : HasFiniteConcentration (distanceMatrix X)) :
    ∃ (g : X → ℝ) (c : ℝ), IsGauging (distanceMatrix X) g c ∧
      (∀ (g' : X → ℝ) (c' : ℝ), IsGauging (distanceMatrix X) g' c' → g' = g ∧ c' = c) ∧
      Tendsto (weighting X) (𝓝[>] 0) (𝓝 g) :=
  Arxiv.«2607.05349».microscopic_weighting_unique_gauging_of_isUnit h hc

end MicroscopicWeighting
