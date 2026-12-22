import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The cubic generates every rational polynomial relation

We represent ℚ[X,Y,Z] by three iterations of Polynomial.
An elementary degree argument in Y excludes a nonzero relation
of degree at most one in Z. Pseudo-division in Z then reduces
each remaining relation to a multiple of the cubic.
-/

namespace Uniqueness

open Polynomial Algebra
noncomputable section

abbrev XY := Polynomial (Polynomial ℚ)
abbrev XYZ := Polynomial XY

/-- Evaluation of the coefficient ring ℚ[X,Y] at x,y. -/
def atPair (x y : ℝ) : XY →+* ℝ :=
  eval₂RingHom (aeval (R := ℚ) x).toRingHom y

/-- Evaluation of ℚ[X,Y,Z] at x,y,z. -/
def atTriple (x y z : ℝ) : XYZ →+* ℝ :=
  eval₂RingHom (atPair x y) z

/-- The two-free-variable evaluation is injective by algebraic independence. -/
theorem atPair_injective {x y : ℝ}
    (h : AlgebraicIndependent ℚ (fun o : Option Unit => o.elim y (fun _ => x))) :
    Function.Injective (atPair x y) := by
  obtain ⟨hx, hy⟩ := AlgebraicIndependent.option_iff.mp h
  rw [algebraicIndependent_unique_type_iff, transcendental_iff_injective] at hx
  rw [Set.range_const, adjoin_singleton_eq_range_aeval, transcendental_iff_injective] at hy
  let f := (aeval (R := ℚ) x).rangeRestrict.toRingHom
  have hf : Function.Injective f := by
    intro p q he
    exact hx (congrArg Subtype.val he)
  have he : atPair x y =
      (aeval (R := (aeval (R := ℚ) x).range) y).toRingHom.comp (mapRingHom f) := by
    apply Polynomial.ringHom_ext
    · intro a
      rw [atPair, coe_eval₂RingHom, eval₂_C, RingHom.comp_apply, coe_mapRingHom, map_C,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C]
      rfl
    · rw [atPair, coe_eval₂RingHom, eval₂_X, RingHom.comp_apply, coe_mapRingHom, map_X,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_X]
  rw [he]
  exact hy.comp (Polynomial.map_injective f hf)

/-- The leading coefficient 2X in the Z variable. -/
def A : XY := C (2 * X)

/-- The polynomial Y(X²+Y²). -/
def B : XY := X * (C (X ^ 2) + X ^ 2)

/-- Since C embeds a coefficient ring, this is 2XZ² − Y(X²+Y²). -/
def cubic : XYZ := C A * X ^ 2 - C B

theorem eval_cubic (x y z : ℝ) :
    atTriple x y z cubic = 2 * x * z ^ 2 - y * (x ^ 2 + y ^ 2) := by
  erw [cubic, _root_.map_sub (atTriple x y z) (C A * X ^ 2) (C B), map_mul, map_pow, atTriple, coe_eval₂RingHom,
    eval₂_X, eval₂_C, eval₂_C, B, map_mul, map_add, map_pow (atPair x y) X 2, A, atPair,
    coe_eval₂RingHom, eval₂_X, eval₂_C, eval₂_C]
  change (aeval (R := ℚ) x) (2 * X) * z^2 - y*((aeval (R := ℚ) x) (X^2) + y^2) = _
  rw [map_mul, map_ofNat, aeval_X, map_pow, aeval_X]

private theorem primeA : Prime (C A : XYZ) := by
  have hu : IsUnit (2 : ℚ[X]) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℚ) ≠ 0)).map (C : ℚ →+* ℚ[X])
  rw [A, prime_C_iff, prime_C_iff, mul_comm]
  exact (associated_mul_unit_right X 2 hu).prime prime_X

/-- The prime 2X cannot divide the cubic because its Z⁰Y³ coefficient is −1. -/
private theorem not_dvd : ¬ (C A : XYZ) ∣ cubic := by
  intro h
  have hc := (C_dvd_iff_dvd_coeff _ _).mp h 0
  simp [cubic, coeff_X_pow] at hc
  have hpos : A ∣ B := (dvd_neg (a := A) (b := B)).mp hc
  have hd := (C_dvd_iff_dvd_coeff _ _).mp hpos 3
  have hx : (X : ℚ[X]) ∣ B.coeff 3 := dvd_trans (dvd_mul_left X 2) hd
  rw [X_dvd_iff] at hx
  rw [B, show 3 = 2+1 from rfl, coeff_X_mul, coeff_add, coeff_C, coeff_X_pow] at hx
  norm_num at hx

private theorem degreeB : B.natDegree = 3 := by
  have h : (C ((X : ℚ[X]) ^ 2) + X ^ 2 : XY) ≠ 0 := by
    intro h0
    have h := congrArg Polynomial.natDegree h0
    rw [natDegree_C_add, natDegree_X_pow, natDegree_zero] at h
    omega
  rw [B, natDegree_mul X_ne_zero h, natDegree_X, natDegree_C_add, natDegree_X_pow]

/-- The degree of A is zero in Y. The degree of B is three, so the
two sides cannot be equal and nonzero. -/
private theorem parity {u v : XY} (he : A * u ^ 2 = B * v ^ 2) :
    u = 0 ∧ v = 0 := by
  have ha : A ≠ 0 := (prime_C_iff.mp primeA).ne_zero
  have hb : B ≠ 0 := by
    intro h
    have := degreeB
    simp [h] at this
  by_cases hu : u = 0
  · simp [hu, hb] at he
    exact ⟨hu, he⟩
  by_cases hv : v = 0
  · simp [hv, ha, hu] at he
  have h := congrArg Polynomial.natDegree he
  rw [natDegree_mul ha (pow_ne_zero _ hu), natDegree_mul hb (pow_ne_zero _ hv),
    degreeB, natDegree_pow, natDegree_pow, A, natDegree_C] at h
  omega

/-- A pseudo-division by A Z² − B. No fractions of polynomials occur. -/
private theorem reduce (p : XYZ) :
    ∃ (n : ℕ) (u v : XY) (q : XYZ),
      C A ^ n * p = C u + C v * X + cubic * q := by
  induction p using Polynomial.recOnHorner with
  | M0 => exact ⟨0, 0, 0, 0, by simp⟩
  | MC p a _ _ ih =>
    obtain ⟨n,u,v,q,h⟩ := ih
    refine ⟨n,u+A^n*a,v,q,?_⟩
    rw [mul_add, h, map_add, map_mul, map_pow]
    ring
  | MX p _ ih =>
    obtain ⟨n,u,v,q,h⟩ := ih
    refine ⟨n+1, B*v, A*u, C A*X*q+C v,?_⟩
    rw [pow_succ, map_mul, map_mul]
    unfold cubic at *
    calc
      _ = C A * X * (C A ^ n * p) := by ring
      _ = _ := by rw [h]; ring

/-- Cancel the factors of 2X introduced by pseudo-division. -/
private theorem cancel {p : XYZ} {n : ℕ} (h : cubic ∣ C A ^ n * p) : cubic ∣ p := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ', mul_assoc] at h
    obtain ⟨r, hr⟩ := h
    have hd : C A ∣ cubic * r := ⟨_, hr.symm⟩
    obtain ⟨s, hs⟩ := (primeA.dvd_or_dvd hd).resolve_left not_dvd
    apply ih
    refine ⟨s, mul_left_cancel₀ primeA.ne_zero ?_⟩
    rw [hr, hs]
    ring

/-- Complete description of the kernel of evaluation at three real numbers.
The first two coordinates are assumed algebraically independent over ℚ. -/
theorem unique_relation {x y z : ℝ}
    (hxy : AlgebraicIndependent ℚ (fun o : Option Unit => o.elim y (fun _ => x)))
    (hc : 2*x*z^2 = y*(x^2+y^2)) (p : XYZ) :
    atTriple x y z p = 0 ↔ cubic ∣ p := by
  have h0 : atTriple x y z cubic = 0 := by rw [eval_cubic, hc, sub_self]
  constructor
  · intro hp
    obtain ⟨n,u,v,q,h⟩ := reduce p
    have he := congrArg (atTriple x y z) h
    simp only [map_mul, map_add, h0, hp, mul_zero, zero_mul, add_zero] at he
    simp only [atTriple, coe_eval₂RingHom, eval₂_C, eval₂_X] at he
    -- Squaring the linear relation and using the cubic gives a relation in x,y.
    have hsq : A * u ^ 2 = B * v ^ 2 := by
      apply atPair_injective hxy
      have hr : atPair x y A * z ^ 2 = atPair x y B := by
        unfold cubic at h0
        erw [_root_.map_sub (atTriple x y z) (C A * X ^ 2) (C B), map_mul, map_pow, sub_eq_zero] at h0
        simpa only [atTriple, coe_eval₂RingHom, eval₂_C, eval₂_X] using h0
      rw [map_mul, map_mul, map_pow, map_pow]
      linear_combination - atPair x y A * (atPair x y u - atPair x y v * z) * he +
        (atPair x y v) ^ 2 * hr
    obtain ⟨hu,hv⟩ := parity hsq
    apply cancel (n := n)
    exact ⟨q, by simpa [hu, hv] using h⟩
  · rintro ⟨q, rfl⟩
    rw [map_mul, h0, zero_mul]

#print axioms unique_relation
end
end Uniqueness
