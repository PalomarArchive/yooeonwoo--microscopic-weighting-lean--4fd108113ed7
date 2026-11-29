/-
Copyright 2026 Eonwoo Yoo.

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

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Instances.Matrix
public import MicroscopicWeighting.Defs

@[expose] public section

/-!
# The microscopic weighting on a metric space

Let `X` be a finite metric space with distance matrix `D` and similarity matrices
`Z(t) = (e^{-t d(x, y)})`. The weighting at scale `t` is `w(t) = Z(t)⁻¹ 1`, and `X` admits a
*microscopic weighting* when `w(t)` converges as `t → 0⁺`. A *gauging* for `D` is a vector `g`
with `1ᵀ g = 1` and `D g = c 1` for a scalar `c`, its concentration. This file proves the
results of E. Roff and S. Willerton, *The microscopic weighting on a metric space*
(arXiv:2607.05349), that relate the two notions.

## Main results

* `eventually_isUnit_det_similarityMatrix`: `Z(t)` is invertible for all sufficiently small
  `t > 0`, so `w(t)` is the unique solution of the weight equation `Z(t) w = 1` there.
* `isGauging_of_tendsto_weighting`, `hasFiniteConcentration_of_hasMicroscopicWeighting`:
  a microscopic weighting is a gauging for `D` (Theorem 3.1(3)).
* `tendsto_magnitude`, `tendsto_magnitude_slope_concentration`: if `X` admits a microscopic
  weighting, then the magnitude `μ(t) = 1ᵀ w(t)` tends to `1`, and `(μ(t) - 1) / t` tends to the
  concentration of `D`, as `t → 0⁺` (Theorem 3.1(1)–(3)).
* `tendsto_weighting_of_isGauging`: if `D` is invertible, then every gauging for `D` is the limit
  of `w(t)` as `t → 0⁺`.
* `hasMicroscopicWeighting_iff_of_isUnit`, `microscopic_weighting_unique_gauging_of_isUnit`:
  if `D` is invertible, then `X` admits a microscopic weighting if and only if `D` has finite
  concentration, and the microscopic weighting is then the unique gauging for `D` (Theorem 3.8;
  Corollary 3.8 in version 2).
* `concentration_unique`: all gaugings of a symmetric matrix have the same concentration (the
  remark after Definition 2.3).

The declarations `concentration_unique`, `hasFiniteConcentration_of_hasMicroscopicWeighting` and
`hasMicroscopicWeighting_iff_of_isUnit` have the names and types of the Formal Conjectures file
`FormalConjectures/Arxiv/2607.05349/MicroscopicWeighting.lean`.

## Outline of the proofs

Write `A(t)` for the matrix with entries `(1 - e^{-t d(x, y)}) / t` (`slopeMatrix`). Then
`Z(t) = 11ᵀ - t A(t)` for `t ≠ 0` (`similarityMatrix_mulVec`) and `A(t) → D` as `t → 0⁺`
(`tendsto_slopeMatrix`).

* **Invertibility of `Z(t)`.** The function `t ↦ det Z(t)` is a finite sum of products of
  exponentials, hence analytic on `ℝ`, and it tends to `det 1 = 1` as `t → ∞` because distinct
  points are at positive distance. By the identity theorem its zeros are isolated.
* **Theorem 3.1(3).** For small `t > 0` the weight equation `Z(t) w(t) = 1` says that
  `A(t) w(t)` is the constant vector `(1ᵀ w(t) - 1) / t`. If `w(t) → w` then `A(t) w(t) → D w`,
  so every entry of `D w` is the limit of one and the same scalar function: `D w` is constant.
  Multiplying that scalar function by `t` shows `1ᵀ w(t) → 1`, hence `1ᵀ w = 1`.
* **Theorem 3.8.** Let `D` be invertible with a gauging `g` of concentration `c`, and put
  `u₀ = D⁻¹ 1`, so that `g = c u₀` and `c (1ᵀ u₀) = 1`. For small `t > 0` the matrix `A(t)` is
  invertible; with `u(t) = A(t)⁻¹ 1` and `s(t) = 1ᵀ u(t)`,
  `Z(t) ((s(t) - t)⁻¹ u(t)) = (s(t) - t)⁻¹ (s(t) 1 - t 1) = 1`,
  so `w(t) = (s(t) - t)⁻¹ u(t)`. As `t → 0⁺` we have `u(t) → u₀` and `s(t) - t → 1ᵀ u₀ ≠ 0`,
  hence `w(t) → (1ᵀ u₀)⁻¹ u₀ = g`. Limits are unique, so `D` has only one gauging.
-/

open Filter Matrix

open scoped Topology

namespace Arxiv.«2607.05349»

/-! ### Gaugings -/

section Gauging

variable {X : Type*} [Fintype X]

/-- All gaugings of a symmetric matrix share one concentration: the calculation
`c = c 1ᵀ v' = (vᵀ Aᵀ) v' = vᵀ (c' 1) = c'` recorded after Definition 2.3 of the source. Here
`g'ᵀ M g` is evaluated in two ways. -/
theorem concentration_unique {M : Matrix X X ℝ} (hM : M.IsSymm) {g g' : X → ℝ} {c c' : ℝ}
    (h : IsGauging M g c) (h' : IsGauging M g' c') : c = c' := by
  have h1 : g' ⬝ᵥ (M *ᵥ g) = c := by
    rw [h.2]
    simp [dotProduct, ← Finset.sum_mul, h'.1]
  have h2 : g' ⬝ᵥ (M *ᵥ g) = c' := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq, h'.2]
    simp [dotProduct, ← Finset.mul_sum, h.1]
  exact h1.symm.trans h2

variable [DecidableEq X]

/-- A gauging `g` with concentration `c` for an invertible matrix `M` is `c • M⁻¹ 1`. -/
theorem IsGauging.eq_smul_inv_mulVec_one {M : Matrix X X ℝ} (hM : IsUnit M.det) {g : X → ℝ}
    {c : ℝ} (hg : IsGauging M g c) : g = c • (M⁻¹ *ᵥ 1) := by
  have h1 : M⁻¹ *ᵥ (M *ᵥ g) = g := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec]
  have h2 : Function.const X c = c • (1 : X → ℝ) := by
    ext i
    simp
  rw [← h1, hg.2, h2, Matrix.mulVec_smul]

/-- If an invertible matrix `M` has a gauging with concentration `c`, then `c` is the reciprocal
of the magnitude `1ᵀ M⁻¹ 1` of `M` (Theorem 2.7 of the source, for invertible `M`). -/
theorem IsGauging.mul_sum_inv_mulVec_one {M : Matrix X X ℝ} (hM : IsUnit M.det) {g : X → ℝ}
    {c : ℝ} (hg : IsGauging M g c) : c * ∑ j, (M⁻¹ *ᵥ 1) j = 1 := by
  have h := hg.1
  rw [hg.eq_smul_inv_mulVec_one hM] at h
  simpa [Finset.mul_sum] using h

/-- An invertible matrix does not have concentration zero (Lemma 2.6 of the source). -/
theorem IsGauging.concentration_ne_zero {M : Matrix X X ℝ} (hM : IsUnit M.det) {g : X → ℝ}
    {c : ℝ} (hg : IsGauging M g c) : c ≠ 0 :=
  left_ne_zero_of_mul_eq_one (hg.mul_sum_inv_mulVec_one hM)

end Gauging

/-! ### The similarity matrix and its first-order expansion -/

section Expansion

variable {X : Type*} [Fintype X] [MetricSpace X]

@[simp]
theorem similarityMatrix_apply (t : ℝ) (i j : X) :
    similarityMatrix X t i j = Real.exp (-t * dist i j) :=
  rfl

@[simp]
theorem distanceMatrix_apply (i j : X) : distanceMatrix X i j = dist i j :=
  rfl

/-- The distance matrix is symmetric. -/
theorem distanceMatrix_isSymm : (distanceMatrix X).IsSymm :=
  Matrix.IsSymm.ext fun i j => dist_comm j i

/-- The matrix `A(t)` of entrywise difference quotients `(1 - Z(t)_{ij}) / t` of the similarity
matrix at scale zero. It satisfies `Z(t) = 11ᵀ - t A(t)` for `t ≠ 0` and converges to the
distance matrix as `t → 0⁺`. -/
noncomputable def slopeMatrix (X : Type*) [MetricSpace X] (t : ℝ) : Matrix X X ℝ :=
  Matrix.of fun i j => (1 - Real.exp (-t * dist i j)) / t

omit [Fintype X] in
@[simp]
theorem slopeMatrix_apply (t : ℝ) (i j : X) :
    slopeMatrix X t i j = (1 - Real.exp (-t * dist i j)) / t :=
  rfl

/-- `(1 - e^{-t d}) / t → d` as `t → 0⁺`. -/
theorem tendsto_one_sub_exp_div (d : ℝ) :
    Tendsto (fun t : ℝ => (1 - Real.exp (-t * d)) / t) (𝓝[>] 0) (𝓝 d) := by
  have h1 : HasDerivAt (fun t : ℝ => -t * d) (-d) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).neg.mul_const d)
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t * d)) (-d) 0 := by
    simpa using h1.exp
  have h3 := h2.tendsto_slope_zero_right.neg
  rw [neg_neg] at h3
  refine Tendsto.congr (fun t => ?_) h3
  simp only [zero_add, neg_zero, zero_mul, Real.exp_zero, smul_eq_mul]
  ring

/-- `A(t)` converges to the distance matrix as `t → 0⁺`. -/
theorem tendsto_slopeMatrix : Tendsto (slopeMatrix X) (𝓝[>] 0) (𝓝 (distanceMatrix X)) :=
  tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => tendsto_one_sub_exp_div (dist i j)

/-- The first-order expansion `Z(t) = 11ᵀ - t A(t)` of the similarity matrix, applied to a
vector: `Z(t) v = (1ᵀ v) 1 - t A(t) v`. -/
theorem similarityMatrix_mulVec {t : ℝ} (ht : t ≠ 0) (v : X → ℝ) :
    similarityMatrix X t *ᵥ v = (∑ j, v j) • (1 : X → ℝ) - t • (slopeMatrix X t *ᵥ v) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, similarityMatrix_apply, slopeMatrix_apply, Pi.sub_apply,
    Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp
  ring

/-- If `v` solves the weight equation `Z(t) v = 1` at a scale `t ≠ 0`, then `A(t) v` is the
constant vector `(1ᵀ v - 1) / t`. -/
theorem slopeMatrix_mulVec_of_mulVec_eq_one {t : ℝ} (ht : t ≠ 0) {v : X → ℝ}
    (hv : similarityMatrix X t *ᵥ v = 1) :
    slopeMatrix X t *ᵥ v = Function.const X ((∑ j, v j - 1) / t) := by
  have h := similarityMatrix_mulVec ht v
  rw [hv] at h
  ext i
  have hi := congrFun h i
  simp only [Pi.one_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one] at hi
  rw [Function.const_apply, eq_div_iff ht]
  linarith

end Expansion

/-! ### Invertibility of the similarity matrix at small scales -/

section Invertibility

variable {X : Type*} [Fintype X] [DecidableEq X] [MetricSpace X]

/-- `t ↦ det Z(t)` is real analytic: it is a finite sum of products of exponentials. -/
theorem analyticOnNhd_det_similarityMatrix :
    AnalyticOnNhd ℝ (fun t : ℝ => (similarityMatrix X t).det) Set.univ := by
  intro t _
  simp only [Matrix.det_apply', similarityMatrix_apply]
  fun_prop

/-- `Z(t)` converges to the identity matrix as `t → ∞`, because distinct points are at positive
distance. -/
theorem tendsto_similarityMatrix_atTop : Tendsto (similarityMatrix X) atTop (𝓝 1) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  rcases eq_or_ne i j with rfl | hij
  · simp
  · have h : Tendsto (fun t : ℝ => t * dist i j) atTop atTop :=
      tendsto_id.atTop_mul_const (dist_pos.2 hij)
    simpa [Matrix.one_apply_ne hij, neg_mul] using h

/-- `det Z(t) → 1` as `t → ∞`. -/
theorem tendsto_det_similarityMatrix_atTop :
    Tendsto (fun t : ℝ => (similarityMatrix X t).det) atTop (𝓝 1) := by
  have h : Tendsto (fun M : Matrix X X ℝ => M.det) (𝓝 1) (𝓝 1) := by
    simpa using (continuous_id.matrix_det (n := X) (R := ℝ)).tendsto 1
  exact h.comp tendsto_similarityMatrix_atTop

/-- The zeros of `t ↦ det Z(t)` are isolated: the function is analytic and not identically
zero. -/
theorem eventually_det_similarityMatrix_ne_zero (t₀ : ℝ) :
    ∀ᶠ t in 𝓝[≠] t₀, (similarityMatrix X t).det ≠ 0 := by
  by_contra h
  have h0 : ∃ᶠ t in 𝓝[≠] t₀, (similarityMatrix X t).det = 0 :=
    (not_eventually.1 h).mono fun t ht => not_not.1 ht
  have hzero : Set.EqOn (fun t : ℝ => (similarityMatrix X t).det) 0 Set.univ :=
    analyticOnNhd_det_similarityMatrix.eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (Set.mem_univ t₀) h0
  obtain ⟨t, ht⟩ :=
    ((tendsto_det_similarityMatrix_atTop (X := X)).eventually_ne one_ne_zero).exists
  exact ht (hzero (Set.mem_univ t))

/-- The similarity matrix `Z(t)` is invertible for all sufficiently small `t > 0`. -/
theorem eventually_isUnit_det_similarityMatrix :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), IsUnit (similarityMatrix X t).det := by
  filter_upwards [(eventually_det_similarityMatrix_ne_zero (X := X) 0).filter_mono
    (nhdsGT_le_nhdsNE 0)] with t ht
  exact isUnit_iff_ne_zero.2 ht

/-- Where `Z(t)` is invertible, `w(t)` solves the weight equation `Z(t) w(t) = 1`. -/
theorem similarityMatrix_mulVec_weighting {t : ℝ} (ht : IsUnit (similarityMatrix X t).det) :
    similarityMatrix X t *ᵥ weighting X t = 1 := by
  rw [weighting, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ht, Matrix.one_mulVec]

/-- Where `Z(t)` is invertible, `w(t)` is the only solution of the weight equation. -/
theorem weighting_eq_of_mulVec_eq_one {t : ℝ} (ht : IsUnit (similarityMatrix X t).det)
    {v : X → ℝ} (hv : similarityMatrix X t *ᵥ v = 1) : weighting X t = v := by
  rw [weighting, ← hv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ht, Matrix.one_mulVec]

end Invertibility

/-! ### Theorem 3.1: a microscopic weighting is a gauging -/

section Microscopic

variable {X : Type*} [Fintype X] [DecidableEq X] [MetricSpace X]

/-- The magnitude function `μ_X(t) = 1ᵀ w(t)` of a finite metric space. It is the magnitude
`1ᵀ Z(t)⁻¹ 1` of the scaled space `tX` wherever `Z(t)` is invertible, in particular for all
sufficiently small `t > 0`. -/
noncomputable def magnitude (X : Type*) [Fintype X] [DecidableEq X] [MetricSpace X] (t : ℝ) : ℝ :=
  ∑ i, weighting X t i

/-- If the weightings converge to `w`, then `A(t) w(t) → D w` as `t → 0⁺`. -/
theorem tendsto_slopeMatrix_mulVec_weighting {w : X → ℝ}
    (h : Tendsto (weighting X) (𝓝[>] 0) (𝓝 w)) :
    Tendsto (fun t => slopeMatrix X t *ᵥ weighting X t) (𝓝[>] 0) (𝓝 (distanceMatrix X *ᵥ w)) :=
  ((continuous_fst.matrix_mulVec continuous_snd).tendsto (distanceMatrix X, w)).comp
    (tendsto_slopeMatrix.prodMk_nhds h)

/-- If the weightings converge to `w`, then the difference quotient `(μ_X(t) - 1) / t` of the
magnitude function converges, as `t → 0⁺`, to each entry of `D w`. -/
theorem tendsto_magnitude_slope {w : X → ℝ} (h : Tendsto (weighting X) (𝓝[>] 0) (𝓝 w)) (i : X) :
    Tendsto (fun t => (magnitude X t - 1) / t) (𝓝[>] 0) (𝓝 ((distanceMatrix X *ᵥ w) i)) := by
  refine ((tendsto_pi_nhds.1 (tendsto_slopeMatrix_mulVec_weighting h)) i).congr' ?_
  filter_upwards [eventually_isUnit_det_similarityMatrix (X := X), self_mem_nhdsWithin]
    with t ht ht0
  rw [slopeMatrix_mulVec_of_mulVec_eq_one (ne_of_gt ht0) (similarityMatrix_mulVec_weighting ht)]
  rfl

/-- **Theorem 3.1(1)** of Roff–Willerton. A finite metric space with a microscopic weighting has
the one-point property: `μ_X(t) → 1` as `t → 0⁺`. -/
theorem tendsto_magnitude [Nonempty X] {w : X → ℝ} (h : Tendsto (weighting X) (𝓝[>] 0) (𝓝 w)) :
    Tendsto (magnitude X) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨i⟩ := ‹Nonempty X›
  have h1 : Tendsto (fun t : ℝ => t * ((magnitude X t - 1) / t) + 1) (𝓝[>] 0)
      (𝓝 (0 * (distanceMatrix X *ᵥ w) i + 1)) :=
    ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul (tendsto_magnitude_slope h i)).add_const 1
  rw [zero_mul, zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ne_of_gt ht
  field_simp
  ring

/-- The entries of a microscopic weighting sum to `1`. -/
theorem sum_eq_one_of_tendsto_weighting [Nonempty X] {w : X → ℝ}
    (h : Tendsto (weighting X) (𝓝[>] 0) (𝓝 w)) : ∑ i, w i = 1 :=
  tendsto_nhds_unique (tendsto_finsetSum _ fun j _ => (tendsto_pi_nhds.1 h) j)
    (tendsto_magnitude h)

/-- **Theorem 3.1(3)** of Roff–Willerton. The microscopic weighting is a gauging for the distance
matrix. -/
theorem isGauging_of_tendsto_weighting [Nonempty X] {w : X → ℝ}
    (h : Tendsto (weighting X) (𝓝[>] 0) (𝓝 w)) (i₀ : X) :
    IsGauging (distanceMatrix X) w ((distanceMatrix X *ᵥ w) i₀) :=
  ⟨sum_eq_one_of_tendsto_weighting h, funext fun i =>
    tendsto_nhds_unique (tendsto_magnitude_slope h i) (tendsto_magnitude_slope h i₀)⟩

/-- **Theorem 3.1(2) and (3)** of Roff–Willerton, as a limit of difference quotients. If `X`
admits a microscopic weighting, then the magnitude function has right derivative `con(D)` at
zero: `(μ_X(t) - 1) / t → c` as `t → 0⁺`, for the concentration `c` of any gauging for `D`. -/
theorem tendsto_magnitude_slope_concentration [Nonempty X] {w g : X → ℝ} {c : ℝ}
    (h : Tendsto (weighting X) (𝓝[>] 0) (𝓝 w)) (hg : IsGauging (distanceMatrix X) g c) :
    Tendsto (fun t => (magnitude X t - 1) / t) (𝓝[>] 0) (𝓝 c) := by
  obtain ⟨i₀⟩ := ‹Nonempty X›
  rw [concentration_unique distanceMatrix_isSymm hg (isGauging_of_tendsto_weighting h i₀)]
  exact tendsto_magnitude_slope h i₀

end Microscopic

/-! ### Theorem 3.8: invertible distance matrices -/

section Invertible

variable {X : Type*} [Fintype X] [DecidableEq X] [MetricSpace X]

/-- Let `t ≠ 0` be a scale at which `A(t)` is invertible, and write `u = A(t)⁻¹ 1` and
`s = 1ᵀ u`. If `s ≠ t`, then `(s - t)⁻¹ u` solves the weight equation `Z(t) v = 1`. -/
theorem similarityMatrix_mulVec_smul_inv_slopeMatrix {t : ℝ} (ht : t ≠ 0)
    (hA : IsUnit (slopeMatrix X t).det)
    (hs : ∑ j, ((slopeMatrix X t)⁻¹ *ᵥ (1 : X → ℝ)) j - t ≠ 0) :
    similarityMatrix X t *ᵥ ((∑ j, ((slopeMatrix X t)⁻¹ *ᵥ (1 : X → ℝ)) j - t)⁻¹ •
      ((slopeMatrix X t)⁻¹ *ᵥ (1 : X → ℝ))) = 1 := by
  rw [similarityMatrix_mulVec ht, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hA, Matrix.one_mulVec]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, ← Finset.mul_sum]
  field_simp

/-- **Theorem 3.8** of Roff–Willerton, convergence. If the distance matrix is invertible, then
every gauging for it is the limit of the weightings `w(t)` as `t → 0⁺`. -/
theorem tendsto_weighting_of_isGauging (hD : IsUnit (distanceMatrix X).det) {g : X → ℝ} {c : ℝ}
    (hg : IsGauging (distanceMatrix X) g c) : Tendsto (weighting X) (𝓝[>] 0) (𝓝 g) := by
  have hσ : c * ∑ j, ((distanceMatrix X)⁻¹ *ᵥ (1 : X → ℝ)) j = 1 := hg.mul_sum_inv_mulVec_one hD
  have hσ0 : ∑ j, ((distanceMatrix X)⁻¹ *ᵥ (1 : X → ℝ)) j ≠ 0 := right_ne_zero_of_mul_eq_one hσ
  -- `u(t) = A(t)⁻¹ 1 → D⁻¹ 1`, by continuity of the inverse at the invertible matrix `D`.
  have hinv : ContinuousAt Inv.inv (distanceMatrix X) :=
    continuousAt_matrix_inv _ (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hD.ne_zero)
  have hu : Tendsto (fun t => (slopeMatrix X t)⁻¹ *ᵥ (1 : X → ℝ)) (𝓝[>] 0)
      (𝓝 ((distanceMatrix X)⁻¹ *ᵥ 1)) :=
    ((continuous_id.matrix_mulVec continuous_const).tendsto (distanceMatrix X)⁻¹).comp
      (hinv.tendsto.comp tendsto_slopeMatrix)
  -- `s(t) - t → 1ᵀ D⁻¹ 1 ≠ 0`.
  have hs : Tendsto (fun t => ∑ j, ((slopeMatrix X t)⁻¹ *ᵥ (1 : X → ℝ)) j - t) (𝓝[>] 0)
      (𝓝 (∑ j, ((distanceMatrix X)⁻¹ *ᵥ (1 : X → ℝ)) j)) := by
    simpa using (tendsto_finsetSum _ fun j _ => (tendsto_pi_nhds.1 hu) j).sub
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  -- `A(t)` is invertible for small `t > 0`.
  have hdet : ∀ᶠ t in 𝓝[>] (0 : ℝ), (slopeMatrix X t).det ≠ 0 :=
    (((continuous_id.matrix_det (n := X) (R := ℝ)).tendsto (distanceMatrix X)).comp
      tendsto_slopeMatrix).eventually_ne hD.ne_zero
  -- The limit of `(s(t) - t)⁻¹ u(t)` is the gauging `g`.
  have hlim : (∑ j, ((distanceMatrix X)⁻¹ *ᵥ (1 : X → ℝ)) j)⁻¹ •
      ((distanceMatrix X)⁻¹ *ᵥ (1 : X → ℝ)) = g := by
    rw [hg.eq_smul_inv_mulVec_one hD, eq_inv_of_mul_eq_one_left hσ]
  rw [← hlim]
  refine ((hs.inv₀ hσ0).smul hu).congr' ?_
  filter_upwards [eventually_isUnit_det_similarityMatrix (X := X), self_mem_nhdsWithin, hdet,
    hs.eventually_ne hσ0] with t hZ ht hA hst
  exact (weighting_eq_of_mulVec_eq_one hZ (similarityMatrix_mulVec_smul_inv_slopeMatrix
    (ne_of_gt ht) (isUnit_iff_ne_zero.2 hA) hst)).symm

/-- If the distance matrix `D` is invertible and has a gauging with concentration `c`, then
`w(t) → c • D⁻¹ 1` as `t → 0⁺`: the formula `lim w(t) = con(D) D⁻¹ 1` of the source. -/
theorem tendsto_weighting_smul_inv_mulVec_one (hD : IsUnit (distanceMatrix X).det) {g : X → ℝ}
    {c : ℝ} (hg : IsGauging (distanceMatrix X) g c) :
    Tendsto (weighting X) (𝓝[>] 0) (𝓝 (c • ((distanceMatrix X)⁻¹ *ᵥ 1))) := by
  rw [← hg.eq_smul_inv_mulVec_one hD]
  exact tendsto_weighting_of_isGauging hD hg

end Invertible

/-! ### The statements of the Formal Conjectures file

The first two declarations below carry the names and types of
`FormalConjectures/Arxiv/2607.05349/MicroscopicWeighting.lean`, as does `concentration_unique`
above; the third is the second sentence of Theorem 3.8. `Solution.lean` restates all four in the
namespace `MicroscopicWeighting`. -/

section Statements

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] [MetricSpace X]

/-- **Theorem 3.1(3)** of Roff–Willerton, existence form. If a finite metric space admits a
microscopic weighting, then its distance matrix has finite concentration. -/
theorem hasFiniteConcentration_of_hasMicroscopicWeighting
    (h : HasMicroscopicWeighting X) : HasFiniteConcentration (distanceMatrix X) := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨i₀⟩ := ‹Nonempty X›
  exact ⟨w, _, isGauging_of_tendsto_weighting hw i₀⟩

/-- **Theorem 3.8** of Roff–Willerton, first part. If the distance matrix is invertible, then a
microscopic weighting exists if and only if the distance matrix has finite concentration. -/
theorem hasMicroscopicWeighting_iff_of_isUnit (h : IsUnit (distanceMatrix X).det) :
    HasMicroscopicWeighting X ↔ HasFiniteConcentration (distanceMatrix X) :=
  ⟨hasFiniteConcentration_of_hasMicroscopicWeighting,
    fun ⟨g, _, hg⟩ => ⟨g, tendsto_weighting_of_isGauging h hg⟩⟩

omit [Nonempty X] in
/-- **Theorem 3.8** of Roff–Willerton, second part. If the distance matrix is invertible and has
finite concentration, then it has exactly one gauging, and that gauging is the microscopic
weighting. -/
theorem microscopic_weighting_unique_gauging_of_isUnit (h : IsUnit (distanceMatrix X).det)
    (hc : HasFiniteConcentration (distanceMatrix X)) :
    ∃ (g : X → ℝ) (c : ℝ), IsGauging (distanceMatrix X) g c ∧
      (∀ (g' : X → ℝ) (c' : ℝ), IsGauging (distanceMatrix X) g' c' → g' = g ∧ c' = c) ∧
      Tendsto (weighting X) (𝓝[>] 0) (𝓝 g) := by
  obtain ⟨g, c, hg⟩ := hc
  refine ⟨g, c, hg, fun g' c' hg' => ⟨?_, ?_⟩, tendsto_weighting_of_isGauging h hg⟩
  · exact tendsto_nhds_unique (tendsto_weighting_of_isGauging h hg')
      (tendsto_weighting_of_isGauging h hg)
  · exact concentration_unique distanceMatrix_isSymm hg' hg

end Statements

end Arxiv.«2607.05349»
