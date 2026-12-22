import Envelope
import Duplication
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Three widths from a common family of pressure models

The parameter k is the square root of the color count. A System packages the
counting estimates, strict convexity, the Fortuin–Kasteleyn (FK) conversion at
the critical point, and the analytic formula for the change in the probability
that one edge is open. Its fields make no assertions about a maximizing set,
a width, or a relation between widths.

The final result also takes the Jacobi duplication and transcendence inputs
for the indicated theta series. Those inputs and the system data are explicit
hypotheses. This file does not construct an infinite-volume FK measure.
-/

noncomputable section
namespace ThreeWidths

/-- Bits contributed by a matching bond. -/
def bits (k : ℝ) := Real.log (2 * (k + 1)) / Real.log 2

/-- Critical FK edge parameter for k² colors. -/
def critical (k : ℝ) := k / (k + 1)

/-- Jacobi nome at the transition. -/
def nome (k : ℝ) := ((k - Real.sqrt (k ^ 2 - 4)) / 2) ^ 2

def theta4 (z : ℝ) : ℝ :=
  1 + 2 * ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * z ^ ((n + 1) ^ 2)

def theta3 (z : ℝ) : ℝ :=
  1 + 2 * ∑' n : ℕ, z ^ ((n + 1) ^ 2)

lemma bits_gt {k : ℝ} (hk : 2 < k) : 2 < bits k := by
  unfold bits
  rw [lt_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 2 ^ 2)
    (show (2 : ℝ) ^ 2 < 2 * (k + 1) by linarith)
  rw [Real.log_pow] at h
  simpa using h

/-- The arithmetic origin of the doubling sequence. -/
theorem nome_square {k : ℝ} (hk : 2 < k) : nome (k ^ 2 - 2) = nome k ^ 2 := by
  have hpos : 0 ≤ k ^ 2 - 4 := by nlinarith
  have hsq := Real.sq_sqrt hpos
  have hrad : Real.sqrt ((k ^ 2 - 2) ^ 2 - 4) = k * Real.sqrt (k ^ 2 - 4) := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (by linarith) (Real.sqrt_nonneg _))).mp
    rw [Real.sq_sqrt (by nlinarith), mul_pow, hsq]
    ring
  have he : (k ^ 2 - 2 - k * Real.sqrt (k ^ 2 - 4)) / 2 =
      ((k - Real.sqrt (k ^ 2 - 4)) / 2) ^ 2 := by
    linear_combination -1 / 4 * hsq
  unfold nome
  rw [hrad, he]

/-- A model for k² colors. The last field is the external FK jump in theta form. -/
structure System (k : ℝ) where
  Level : Type
  entropy : Level → ℝ
  energy : Level → ℝ
  pressure : ℝ → ℝ
  cost : ℝ → ℝ
  free : ℝ
  wired : ℝ
  levels : LevelDuality.LevelBounds entropy energy pressure cost (bits k)
  strict : StrictConvexOn ℝ (Set.Icc (bits k / 2) (bits k)) pressure
  fkLeft : Pressure.leftSlope pressure (bits k) = 2 * free / critical k
  fkRight : Pressure.rightSlope pressure (bits k) = 2 * wired / critical k
  edgeJump : wired - free =
    Real.sqrt ((k - 2) / (k + 2)) * theta4 (nome k) ^ 2

/-- The observable is the horizontal extent of the tilted-cost argmax. -/
def span {k : ℝ} (S : System k) : ℝ := Pressure.width S.cost (bits k)

/-- Combine the level bounds and the one-edge formula. -/
theorem span_formula {k : ℝ} (hk : 2 < k) (S : System k) :
    span S = Duplication.width k (theta4 (nome k)) := by
  unfold span
  rw [LevelDuality.width_of_levels (bits_gt hk) S.levels S.strict, S.fkRight, S.fkLeft,
    ← sub_div, ← mul_sub, S.edgeJump]
  unfold critical Duplication.width
  have h : k ≠ 0 := by linarith
  have hp : k + 1 ≠ 0 := by linarith
  field_simp

/-- Initial nome for 9 colors. The next two are its square and fourth power. -/
def z₀ : ℝ := nome 3

theorem nome7 : nome 7 = z₀ ^ 2 := by
  convert nome_square (k := 3) (by norm_num) using 2
  norm_num

theorem nome47 : nome 47 = z₀ ^ 4 := by
  have h : nome 47 = nome 7 ^ 2 := by
    convert nome_square (k := 7) (by norm_num) using 2
    norm_num
  rw [h, nome7]
  ring

open Duplication (Indep)

/-- External identities and independence at the three related nomes. -/
structure ThetaInputs (z : ℝ) : Prop where
  first : theta4 (z ^ 2) ^ 2 = theta4 z * theta3 z
  second : 2 * theta3 (z ^ 2) ^ 2 = theta4 z ^ 2 + theta3 z ^ 2
  third : theta4 (z ^ 4) ^ 2 = theta4 (z ^ 2) * theta3 (z ^ 2)
  adjacent : Indep (theta4 z) (theta4 (z ^ 2))
  outer : Indep (theta4 z) (theta4 (z ^ 4))
  next : Indep (theta4 (z ^ 2)) (theta4 (z ^ 4))

/-- The cubic and all three pairwise independence assertions for normalized
spans of the actual argmax sets of the three input cost functions. -/
theorem cubic_and_independence (S9 : System 3) (S49 : System 7) (S2209 : System 47)
    (h : ThetaInputs z₀) :
    let X := 15/8 * span S9
    let Y := 21/16 * span S49
    let Z := 329/288 * span S2209
    2 * X * Z ^ 2 = Y * (X ^ 2 + Y ^ 2) ∧
      Indep X Y ∧ Indep X Z ∧ Indep Y Z := by
  have h9 : span S9 = Duplication.width 3 (theta4 z₀) := span_formula (by norm_num) S9
  have h49 := span_formula (by norm_num) S49
  have h2209 := span_formula (by norm_num) S2209
  rw [nome7] at h49
  rw [nome47] at h2209
  exact ⟨Duplication.width_cubic h9 h49 h2209 h.first h.second h.third,
    Duplication.width_independence h9 h49 h2209 h.adjacent h.outer h.next⟩

end ThreeWidths

#print axioms ThreeWidths.nome_square
#print axioms ThreeWidths.span_formula
#print axioms ThreeWidths.cubic_and_independence
