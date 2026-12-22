import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From duplication to the cubic for three widths

The real variables a, c, e stand for θ₄ at τ, 2τ, 4τ.
The variables b and d stand for θ₃ at τ and 2τ. The three duplication
equations are explicit hypotheses. The physics input is the formula
W_(k²) = width k θ₄ for k = 3, 7, 47.

The final section transfers pairwise algebraic independence from the
three θ₄ values to the three normalized widths. All external analytic
and transcendence results enter as arguments of the theorems.
-/

namespace Duplication

/-- The predicted width for k² colors, as a function of the theta value. -/
noncomputable def width (k t : ℝ) : ℝ :=
  2 * (k + 1) / k * Real.sqrt ((k - 2) / (k + 2)) * t ^ 2

private theorem normalize (k r : ℝ) (hr : 0 ≤ r * (2 * (k + 1) / k))
    (hp : 0 ≤ (k - 2) / (k + 2))
    (hs : (r * (2 * (k + 1) / k)) ^ 2 * ((k - 2) / (k + 2)) = 5) (t : ℝ) :
    r * width k t = Real.sqrt 5 * t ^ 2 := by
  unfold width
  rw [← mul_assoc, ← mul_assoc]
  apply congrArg (· * t ^ 2)
  apply (sq_eq_sq₀ (mul_nonneg hr (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp
  rw [mul_pow, Real.sq_sqrt hp, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  exact hs

theorem normalize9 (t : ℝ) : 15/8 * width 3 t = Real.sqrt 5 * t ^ 2 :=
  normalize 3 (15/8) (by norm_num) (by norm_num) (by norm_num) t

theorem normalize49 (t : ℝ) : 21/16 * width 7 t = Real.sqrt 5 * t ^ 2 :=
  normalize 7 (21/16) (by norm_num) (by norm_num) (by norm_num) t

theorem normalize2209 (t : ℝ) : 329/288 * width 47 t = Real.sqrt 5 * t ^ 2 :=
  normalize 47 (329/288) (by norm_num) (by norm_num) (by norm_num) t

/-- Eliminate θ₃ from the duplication equations. A common scale s is harmless. -/
theorem cubic {a b c d e : ℝ} (s : ℝ)
    (h₁ : c ^ 2 = a * b) (h₂ : 2 * d ^ 2 = a ^ 2 + b ^ 2) (h₃ : e ^ 2 = c * d) :
    2 * (s * a ^ 2) * (s * e ^ 2) ^ 2 =
      (s * c ^ 2) * ((s * a ^ 2) ^ 2 + (s * c ^ 2) ^ 2) := by
  rw [h₃, mul_pow s (c * d), mul_pow c d, h₁]
  linear_combination s ^ 3 * a ^ 3 * b * h₂

/-- Explicit normalization and the cubic, conditional on the width and theta formulas. -/
theorem width_cubic {a b c d e W9 W49 W2209 : ℝ}
    (h9 : W9 = width 3 a) (h49 : W49 = width 7 c) (h2209 : W2209 = width 47 e)
    (h₁ : c ^ 2 = a * b) (h₂ : 2 * d ^ 2 = a ^ 2 + b ^ 2) (h₃ : e ^ 2 = c * d) :
    2 * (15/8 * W9) * (329/288 * W2209) ^ 2 =
      (21/16 * W49) * ((15/8 * W9) ^ 2 + (21/16 * W49) ^ 2) := by
  rw [h9, h49, h2209, normalize9, normalize49, normalize2209]
  exact cubic (Real.sqrt 5) h₁ h₂ h₃

open Algebra Polynomial

/-- Indexing a pair by Option Unit keeps both entries explicit even if they coincide. -/
def Indep (x y : ℝ) : Prop :=
  AlgebraicIndependent ℚ (fun o : Option Unit => o.elim y (fun _ => x))

private theorem mul_square {R : Type*} [CommRing R] [IsDomain R] [Algebra R ℝ]
    {x : ℝ} (hx : Transcendental R x) (r : R) (hr : r ≠ 0) :
    Transcendental R (algebraMap R ℝ r * x ^ 2) := by
  have h := hx.aeval (C r * X ^ 2)
    (by rw [natDegree_C_mul_X_pow _ _ hr]; norm_num)
    (by rw [leadingCoeff_C_mul_X_pow]; exact mem_nonZeroDivisors_of_ne_zero hr)
  simpa only [map_mul, map_pow, aeval_C, aeval_X] using h

private theorem sqrt5_alg : IsAlgebraic ℚ (Real.sqrt 5) := by
  apply IsAlgebraic.of_pow (show 0 < 2 by decide)
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (5 : ℚ))

/-- Multiplication by √5 after squaring each entry preserves independence.
Work first over the field of real algebraic numbers, so √5 is a scalar. -/
theorem indep_normalize {x y : ℝ} (h : Indep x y) :
    Indep (Real.sqrt 5 * x ^ 2) (Real.sqrt 5 * y ^ 2) := by
  let K := algebraicClosure ℚ ℝ
  let r : K := ⟨Real.sqrt 5, mem_algebraicClosure_iff.mpr sqrt5_alg⟩
  have hr : r ≠ 0 := by
    intro h0
    have he : Real.sqrt 5 = 0 := congrArg (fun z : K => (z : ℝ)) h0
    exact (show 0 < Real.sqrt 5 by positivity).ne' he
  unfold Indep at h ⊢
  obtain ⟨hx, hy⟩ := AlgebraicIndependent.option_iff.mp h.algebraicClosure
  rw [algebraicIndependent_unique_type_iff] at hx
  apply AlgebraicIndependent.restrictScalars (algebraMap ℚ K).injective
  apply AlgebraicIndependent.option_iff.mpr
  constructor
  · rw [algebraicIndependent_unique_type_iff]
    exact mul_square hx r hr
  · rw [Set.range_const] at hy ⊢
    let S := Algebra.adjoin K ({x} : Set ℝ)
    have hle : Algebra.adjoin K ({Real.sqrt 5 * x ^ 2} : Set ℝ) ≤ S := by
      apply Algebra.adjoin_le
      rw [Set.singleton_subset_iff]
      exact S.mul_mem (S.algebraMap_mem r) (S.pow_mem (Algebra.subset_adjoin (Set.mem_singleton x)) 2)
    apply Transcendental.of_tower_top_of_subalgebra_le hle
    have hr' : algebraMap K S r ≠ 0 := (map_ne_zero_iff (algebraMap K S) (algebraMap K S).injective).mpr hr
    exact mul_square hy (algebraMap K S r) hr'

theorem width_independence {a c e W9 W49 W2209 : ℝ}
    (h9 : W9 = width 3 a) (h49 : W49 = width 7 c) (h2209 : W2209 = width 47 e)
    (h₁ : Indep a c) (h₂ : Indep a e) (h₃ : Indep c e) :
    Indep (15/8 * W9) (21/16 * W49) ∧
    Indep (15/8 * W9) (329/288 * W2209) ∧
    Indep (21/16 * W49) (329/288 * W2209) := by
  rw [h9, h49, h2209, normalize9, normalize49, normalize2209]
  exact ⟨indep_normalize h₁, indep_normalize h₂, indep_normalize h₃⟩

#print axioms width_cubic
#print axioms width_independence

end Duplication
