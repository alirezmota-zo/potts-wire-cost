import Pressure

/-!
# The dual envelope from finite energy levels

The index can range over nonempty levels of all finite square boxes.
The two statistics are log multiplicity per site s and matches per site e.
The inputs are the pressure as a supremum over levels, the retained-level
upper estimate and the lower estimate for mixtures of two boxes. The latter
includes its boundary by continuity in mixing proportions, as in the paper.
-/

noncomputable section
namespace LevelDuality
open Set Pressure

variable {ι : Type*}

/-- Separate a family of pairs (rᵢ,wᵢ) at the budget R. -/
theorem separator (r w : ι → ℝ) (R C : ℝ) (h0 : ∃ i, r i < R)
    (mix : ∀ i j : ι, ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x+y=1 →
       x*r i + y*r j ≤ R → x*w i + y*w j ≤ C) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ i, w i + t * (R - r i) ≤ C := by
  let T : Set ℝ := {v | v = 0 ∨ ∃ i, R < r i ∧ v = (w i-C)/(r i-R)}
  have zero : (0:ℝ) ∈ T := Or.inl rfl
  have full (i : ι) (hi : r i ≤ R) : w i ≤ C := by
    simpa using mix i i 1 0 zero_le_one le_rfl (by norm_num) (by simpa using hi)
  have upper (j : ι) (hj : r j < R) : ∀ v ∈ T, v ≤ (C-w j)/(R-r j) := by
    rintro v (rfl | ⟨i, hi, rfl⟩)
    · exact div_nonneg (sub_nonneg.mpr (full j hj.le)) (sub_nonneg.mpr hj.le)
    have h : 0 < r i - r j := by linarith
    have a := mix i j ((R-r j)/(r i-r j)) ((r i-R)/(r i-r j))
      (div_nonneg (by linarith) h.le) (div_nonneg (by linarith) h.le)
      (by field_simp; ring) (by apply le_of_eq; field_simp; ring)
    rw [div_le_div_iff₀ (sub_pos.mpr hi) (sub_pos.mpr hj)]
    field_simp at a
    nlinarith only [a]
  obtain ⟨j,hj⟩ := h0
  have bd : BddAbove T := ⟨_, upper j hj⟩
  refine ⟨sSup T, le_csSup bd zero, ?_⟩
  intro i
  rcases lt_trichotomy (r i) R with hi | hi | hi
  · have h := (le_div_iff₀ (sub_pos.mpr hi)).mp (csSup_le ⟨0,zero⟩ (upper i hi))
    linarith
  · simpa [hi] using full i hi.le
  · have h := (div_le_iff₀ (sub_pos.mpr hi)).mp
      (le_csSup bd (show (w i-C)/(r i-R) ∈ T from Or.inr ⟨i,hi,rfl⟩))
    linarith

def rate (s e : ι → ℝ) (p : ℝ → ℝ) (b : ℝ) (i : ι) := p b - s i - b * e i
def cost (s e : ι → ℝ) (b : ℝ) (i : ι) := 2*s i + b*e i

/-- Inputs from counting, construction and projection. -/
structure LevelBounds (s e : ι → ℝ) (p C : ℝ → ℝ) (b : ℝ) : Prop where
  pressure : ∀ u ∈ Icc (b/2) b, IsLUB (range (fun i => s i + u * e i)) (p u)
  keep : ∀ R : ℝ, 0 < R → ∀ t : ℝ, 0 ≤ t → C R ≤ offer p b R t
  tile : ∀ R : ℝ, 0 < R → ∀ i j : ι, ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x+y=1 →
    x*rate s e p b i + y*rate s e p b j ≤ R →
    x*cost s e b i + y*cost s e b j ≤ C R

variable {s e : ι → ℝ} {p C : ℝ → ℝ} {b : ℝ}

/-- There is no gap between the upper and lower estimates. -/
theorem envelope (hb : 2 < b) (h : LevelBounds s e p C b) : IsEnvelope p C b := by
  intro R hR
  have hlo : ∃ i, rate s e p b i < R := by
    by_contra! hn
    have hh : p b ≤ p b - R := by
      apply (h.pressure b ⟨by linarith,le_rfl⟩).2
      rintro _ ⟨i,rfl⟩
      specialize hn i
      unfold rate at hn
      linarith
    linarith
  obtain ⟨t,ht,hs⟩ := separator _ _ _ _ hlo (h.tile R hR)
  have h2 : 0 < 2 + t := by linarith
  have hu : (2+t) * temperature b t = b*(1+t) := by
    unfold temperature
    field_simp
  obtain ⟨hmin,hmax⟩ := temperature_mem hb ht
  have hbound : p (temperature b t) ≤ (C R - t*R + t*p b)/(2+t) := by
    apply (h.pressure _ ⟨hmin,hmax.le⟩).2
    rintro _ ⟨i,rfl⟩
    specialize hs i
    unfold cost rate at hs
    rw [le_div_iff₀ h2, mul_comm _ (2+t), mul_add, ← mul_assoc, hu]
    linarith only [hs]
  constructor
  · rintro _ ⟨v,hv,rfl⟩
    exact h.keep R hR v hv
  · intro x hx
    have hf : x ≤ offer p b R t := hx ⟨t,ht,rfl⟩
    unfold offer at hf
    linarith only [hf, (le_div_iff₀ h2).mp hbound]

theorem width_of_levels (hb : 2 < b) (h : LevelBounds s e p C b)
    (hp : StrictConvexOn ℝ (Icc (b/2) b) p) :
    width C b = rightSlope p b - leftSlope p b :=
  width_eq_jump hb hp (envelope hb h)

#print axioms separator
#print axioms envelope
#print axioms width_of_levels
end LevelDuality
