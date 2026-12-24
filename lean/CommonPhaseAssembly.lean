import CommonPhaseFace
namespace CommonPotts
open Set
noncomputable section
/-- Actual attained entropy envelope supplies GLB input of general phase theorem. -/
theorem common_envelope_from_levels {ι:Type*} (s e:ι→ℝ) (p S:ℝ→ℝ) (b:ℝ)
    (hb:0≤b)
    (hp:∀ u∈Icc 0 b,IsLUB (range (fun i=>s i+u*e i)) (p u))
    (hS:∀ R>0,IsLUB (feasibleEntropy s e p b R) (S R)) :
    CommonEnvelope p S b := by
  intro R hR
  obtain ⟨hbound,t,ht,heq⟩:=entropy_envelope s e p b R (S R) hb hR hp (hS _ hR)
  constructor
  · rintro _ ⟨u,hu,rfl⟩
    exact hbound u hu
  · intro x hx
    rw [heq]
    exact hx ⟨t,ht,rfl⟩
/-- Adding the fixed mass cost p(b) does not change the entire entropy
face of positive rates. -/
theorem common_cost_face {p S:ℝ→ℝ} {b c:ℝ} (hc:0<c) (hcb:c<b)
    (hp:StrictConvexOn ℝ (Icc 0 b) p) (hS:CommonEnvelope p S b) :
    let C := fun R:ℝ=>p b+S R
    let face:Set ℝ:={R|0<R ∧ ∀Q:ℝ,0<Q→C Q-entropySlope b c*Q≤C R-entropySlope b c*R}
    face=Icc (rLower p b c) (rUpper p b c) ∧
    sSup face-sInf face=(b-c)*(rightSlope p c-leftSlope p c) := by
  have h:=common_phase_width hc hcb hp hS
  dsimp at h ⊢
  have he :
      {R|0<R ∧ ∀ Q:ℝ,0<Q→p b+S Q-entropySlope b c*Q≤p b+S R-entropySlope b c*R} =
      {R|0<R ∧ ∀ Q:ℝ,0<Q→S Q-entropySlope b c*Q≤S R-entropySlope b c*R} := by
    ext R
    constructor
    · rintro ⟨hR,hmax⟩
      exact ⟨hR,fun Q hQ=>by linarith [hmax Q hQ]⟩
    · rintro ⟨hR,hmax⟩
      exact ⟨hR,fun Q hQ=>by linarith [hmax Q hQ]⟩
  rw [he]
  exact h
#print axioms common_envelope_from_levels
#print axioms common_cost_face
end
end CommonPotts
