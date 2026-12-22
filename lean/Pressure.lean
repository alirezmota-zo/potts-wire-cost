import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The width of a pressure face

This file starts at the pressure representation of the cost. Its inputs are
a strictly convex pressure on [b/2,b] and the dual formula for positive rates.
The one-sided slopes below are actual derivatives on half-lines. No smoothness
at the transition is assumed. The wire-to-pressure formula and the evaluation
of the Potts pressure are separate mathematical inputs.
-/

noncomputable section

namespace Pressure

open Set

/-- Pressure argument selected by the dual parameter. -/
def temperature (b t : ℝ) : ℝ := b * (1 + t) / (2 + t)

/-- Candidate upper bound on the cost at rate R. -/
def offer (p : ℝ → ℝ) (b R t : ℝ) : ℝ :=
  t * R + (2 + t) * p (temperature b t) - t * p b

/-- The pressure representation as a greatest lower bound, with no assumption
that the infimum is attained. -/
def IsEnvelope (p C : ℝ → ℝ) (b : ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → IsGLB (offer p b R '' Ici 0) (C R)

/-- The positive rates maximizing the tilted cost. -/
def face (C : ℝ → ℝ) (b : ℝ) : Set ℝ :=
  {R | 0 < R ∧ ∀ S : ℝ, 0 < S → C S - (b - 2) * S ≤ C R - (b - 2) * R}

/-- Horizontal extent of the full maximizing set. -/
def width (C : ℝ → ℝ) (b : ℝ) : ℝ := sSup (face C b) - sInf (face C b)

/-- Left derivative at the critical parameter. -/
def leftSlope (p : ℝ → ℝ) (b : ℝ) : ℝ := derivWithin p (Iio (b - 1)) (b - 1)

/-- Right derivative at the critical parameter. -/
def rightSlope (p : ℝ → ℝ) (b : ℝ) : ℝ := derivWithin p (Ioi (b - 1)) (b - 1)

def lowerRate (p : ℝ → ℝ) (b : ℝ) : ℝ := p b - p (b - 1) - rightSlope p b
def upperRate (p : ℝ → ℝ) (b : ℝ) : ℝ := p b - p (b - 1) - leftSlope p b

variable {p C : ℝ → ℝ} {b R t : ℝ}

lemma temperature_mem (hb : 2 < b) (ht : 0 ≤ t) :
    temperature b t ∈ Ico (b / 2) b := by
  have h : 0 < 2 + t := by linarith
  unfold temperature
  constructor
  · rw [le_div_iff₀ h]
    nlinarith
  · rw [div_lt_iff₀ h]
    linarith

/-- The substitution covers all pressure arguments except the open endpoint b. -/
lemma temperature_surj {u : ℝ} (hu : u ∈ Ico (b / 2) b) :
    ∃ t : ℝ, 0 ≤ t ∧ temperature b t = u := by
  have h : 0 < b - u := sub_pos.mpr hu.2
  have ht : 0 ≤ (2 * u - b) / (b - u) :=
    div_nonneg (by linarith [hu.1]) h.le
  refine ⟨_, ht, ?_⟩
  unfold temperature
  rw [div_eq_iff (by linarith : 2 + (2 * u - b) / (b - u) ≠ 0)]
  field_simp
  ring

lemma temperature_critical (hb : 2 < b) : temperature b (b - 2) = b - 1 := by
  unfold temperature
  rw [div_eq_iff (by linarith : 2 + (b - 2) ≠ 0)]
  ring

/-- All affine supports at the transition, obtained from the two derivatives. -/
theorem support_iff (hb : 2 < b) (hp : ConvexOn ℝ (Icc (b / 2) b) p) (m : ℝ) :
    (∀ u ∈ Ico (b / 2) b, p (b - 1) + m * (u - (b - 1)) ≤ p u) ↔
      m ∈ Icc (leftSlope p b) (rightSlope p b) := by
  have hc : b - 1 ∈ interior (Ico (b / 2) b) := by
    rw [interior_Ico]
    constructor <;> linarith
  have hconv : ConvexOn ℝ (Ico (b / 2) b) p :=
    hp.subset Ico_subset_Icc_self (convex_Ico _ _)
  constructor
  · intro h
    constructor
    · unfold leftSlope
      rw [hconv.leftDeriv_eq_sSup_slope_of_mem_interior hc]
      apply csSup_le
      · exact ⟨_, b / 2, ⟨⟨le_rfl, by linarith⟩, by linarith⟩, rfl⟩
      · rintro _ ⟨u, ⟨hu, hlt⟩, rfl⟩
        rw [slope_def_field, div_le_iff_of_neg (sub_neg.mpr hlt)]
        linarith [h u hu]
    · unfold rightSlope
      rw [hconv.rightDeriv_eq_sInf_slope_of_mem_interior hc]
      apply le_csInf
      · exact ⟨_, b - 1 / 2, ⟨⟨by linarith, by linarith⟩, by linarith⟩, rfl⟩
      · rintro _ ⟨u, ⟨hu, hlt⟩, rfl⟩
        rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)]
        linarith [h u hu]
  · rintro ⟨hl, hr⟩ u hu
    rcases lt_trichotomy u (b - 1) with h | rfl | h
    · have hs := (hconv.slope_le_leftDeriv_of_mem_interior hu hc h).trans hl
      rw [slope_comm, slope_def_field, div_le_iff_of_neg (sub_neg.mpr h)] at hs
      linarith
    · simp
    · have hs := hr.trans (hconv.rightDeriv_le_slope_of_mem_interior hc hu h)
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hs
      linarith

/-- Strict convexity rules out clipping of the interval by the constraint R > 0. -/
theorem endpoints (hb : 2 < b) (hp : StrictConvexOn ℝ (Icc (b / 2) b) p) :
    0 < lowerRate p b ∧ lowerRate p b ≤ upperRate p b := by
  have hc : b - 1 ∈ interior (Icc (b / 2) b) := by
    rw [interior_Icc]
    constructor <;> linarith
  have hs := hp.rightDeriv_lt_slope (interior_subset hc)
    (show b ∈ Icc (b / 2) b from ⟨by linarith, le_rfl⟩)
    (by linarith) (hp.convexOn.hasDerivWithinAt_rightDeriv_of_mem_interior hc).differentiableWithinAt
  rw [slope_def_field, show b - (b - 1) = 1 by ring, div_one] at hs
  have hm := hp.convexOn.leftDeriv_le_rightDeriv_of_mem_interior hc
  unfold lowerRate upperRate leftSlope rightSlope
  constructor <;> linarith

/-- The factor 2+t exactly cancels the denominator of the substitution.
This identity is why no scale factor remains in the width. -/
lemma offer_gap (hb : 2 < b) (ht : 0 ≤ t) (p : ℝ → ℝ) (R : ℝ) :
    offer p b R t - offer p b R (b - 2) =
      (2 + t) * (p (temperature b t) -
        (p (b - 1) + (p b - p (b - 1) - R) * (temperature b t - (b - 1)))) := by
  have h : (2 + t) * (temperature b t - (b - 1)) = t - (b - 2) := by
    unfold temperature
    rw [mul_sub, mul_div_cancel₀ _ (by linarith : 2 + t ≠ 0)]
    ring
  unfold offer
  rw [temperature_critical hb]
  calc
    _ = (2 + t) * (p (temperature b t) - p (b - 1)) -
        (p b - p (b - 1) - R) * (t - (b - 2)) := by ring
    _ = _ := by rw [← h]; ring

/-- The critical offer beats this particular competitor iff the pressure
lies above the indicated line at the competitor's argument. -/
lemma compare_offers (hb : 2 < b) (ht : 0 ≤ t) (p : ℝ → ℝ) (R : ℝ) :
    offer p b R (b - 2) ≤ offer p b R t ↔
      p (b - 1) + (p b - p (b - 1) - R) * (temperature b t - (b - 1)) ≤
        p (temperature b t) := by
  rw [← sub_nonneg, offer_gap hb ht p R, mul_nonneg_iff_of_pos_left (by linarith), sub_nonneg]

/-- The envelope touches the critical offer exactly on the indicated interval. -/
theorem contact_iff (hb : 2 < b) (hp : ConvexOn ℝ (Icc (b / 2) b) p)
    (hC : IsEnvelope p C b) (hR : 0 < R) :
    C R = offer p b R (b - 2) ↔ R ∈ Icc (lowerRate p b) (upperRate p b) := by
  have hcrit : b - 2 ∈ Ici (0 : ℝ) := sub_nonneg.mpr hb.le
  have hglb := hC R hR
  have heq : C R = offer p b R (b - 2) ↔
      ∀ u ∈ Ico (b / 2) b, p (b - 1) + (p b - p (b - 1) - R) * (u - (b - 1)) ≤ p u := by
    constructor
    · intro h u hu
      obtain ⟨s, hs, rfl⟩ := temperature_surj hu
      apply (compare_offers hb hs p R).mp
      rw [← h]
      exact hglb.1 ⟨s, hs, rfl⟩
    · intro h
      refine le_antisymm (hglb.1 ⟨_, hcrit, rfl⟩) (hglb.2 ?_)
      rintro _ ⟨s, hs, rfl⟩
      exact (compare_offers hb hs p R).mpr (h _ (temperature_mem hb hs))
  rw [heq, support_iff hb hp, mem_Icc, mem_Icc]
  unfold lowerRate upperRate
  constructor <;> rintro ⟨hl, hr⟩ <;> constructor <;> linarith

lemma tilted_bound (hb : 2 < b) (hC : IsEnvelope p C b) (hR : 0 < R) :
    C R - (b - 2) * R ≤ b * p (b - 1) - (b - 2) * p b := by
  have h : C R ≤ offer p b R (b - 2) :=
    (hC R hR).1 ⟨b - 2, sub_nonneg.mpr hb.le, rfl⟩
  unfold offer at h
  rw [temperature_critical hb] at h
  linarith

/-- The left endpoint is a positive rate attaining the sharp tilted bound. -/
theorem anchor (hb : 2 < b) (hp : StrictConvexOn ℝ (Icc (b / 2) b) p)
    (hC : IsEnvelope p C b) :
    0 < lowerRate p b ∧
    C (lowerRate p b) - (b - 2) * lowerRate p b = b * p (b - 1) - (b - 2) * p b := by
  obtain ⟨hpos, hle⟩ := endpoints hb hp
  refine ⟨hpos, ?_⟩
  rw [(contact_iff hb hp.convexOn hC hpos).mpr ⟨le_rfl, hle⟩]
  unfold offer
  rw [temperature_critical hb]
  ring

/-- The whole argmax, including both endpoints, with no assumption that
the pressure has different one-sided derivatives. -/
theorem face_eq_interval (hb : 2 < b) (hp : StrictConvexOn ℝ (Icc (b / 2) b) p)
    (hC : IsEnvelope p C b) :
    face C b = Icc (lowerRate p b) (upperRate p b) := by
  obtain ⟨hpos, heq⟩ := anchor hb hp hC
  apply Set.ext
  intro r
  constructor
  · rintro ⟨hr, hmax⟩
    apply (contact_iff hb hp.convexOn hC hr).mp
    have h := hmax _ hpos
    rw [heq] at h
    unfold offer
    rw [temperature_critical hb]
    linarith [tilted_bound hb hC hr]
  · intro h
    have hr := hpos.trans_le h.1
    refine ⟨hr, ?_⟩
    intro s hs
    rw [(contact_iff hb hp.convexOn hC hr).mpr h]
    unfold offer
    rw [temperature_critical hb]
    linarith [tilted_bound hb hC hs]

/-- The horizontal width equals the jump of the pressure derivative. -/
theorem width_eq_jump (hb : 2 < b) (hp : StrictConvexOn ℝ (Icc (b / 2) b) p)
    (hC : IsEnvelope p C b) :
    width C b = derivWithin p (Ioi (b - 1)) (b - 1) -
      derivWithin p (Iio (b - 1)) (b - 1) := by
  have hle := (endpoints hb hp).2
  unfold width
  rw [face_eq_interval hb hp hC, csSup_Icc hle, csInf_Icc hle]
  unfold lowerRate upperRate leftSlope rightSlope
  ring

/-- The dual cost defined directly as a real infimum. -/
def pressureCost (p : ℝ → ℝ) (b R : ℝ) : ℝ := sInf (offer p b R '' Ici 0)

/-- An upper bound K on the secants ending at b makes the infimum finite.
The square lattice has at most two bonds per site, so K = 2 suffices there. -/
theorem pressureCost_isEnvelope (hb : 2 < b) {K : ℝ}
    (hK : ∀ u ∈ Ico (b / 2) b, p b - p u ≤ K * (b - u)) :
    IsEnvelope p (pressureCost p b) b := by
  intro r hr
  apply isGLB_csInf
  · exact ⟨_, 0, mem_Ici.mpr le_rfl, rfl⟩
  · refine ⟨2 * p b - K * b, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have hs0 : 0 ≤ s := hs
    have hpos : 0 < 2 + s := by linarith
    have h := mul_le_mul_of_nonneg_left (hK _ (temperature_mem hb hs0)) hpos.le
    have hid : (2 + s) * (K * (b - temperature b s)) = K * b := by
      unfold temperature
      rw [mul_left_comm, mul_sub, mul_div_cancel₀ _ hpos.ne']
      ring
    rw [hid] at h
    unfold offer
    linarith [mul_nonneg hs0 hr.le]

/-- Specialization to the explicit infimum, with no separate cost hypothesis. -/
theorem pressureCost_width (hb : 2 < b) (hp : StrictConvexOn ℝ (Icc (b / 2) b) p)
    {K : ℝ} (hK : ∀ u ∈ Ico (b / 2) b, p b - p u ≤ K * (b - u)) :
    width (pressureCost p b) b = derivWithin p (Ioi (b - 1)) (b - 1) -
      derivWithin p (Iio (b - 1)) (b - 1) :=
  width_eq_jump hb hp (pressureCost_isEnvelope hb hK)

end Pressure

#print axioms Pressure.face_eq_interval
#print axioms Pressure.width_eq_jump
#print axioms Pressure.pressureCost_width
