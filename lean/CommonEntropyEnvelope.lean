import Envelope
namespace CommonPotts
open Set LevelDuality
noncomputable section
variable {ι : Type*}
def entropyTemp (b t:ℝ):ℝ := b*t/(1+t)
def entropyOffer (p:ℝ→ℝ) (b R t:ℝ):ℝ :=
  t*R+(1+t)*p (entropyTemp b t)-t*p b
def feasibleEntropy (s e:ι→ℝ) (p:ℝ→ℝ) (b R:ℝ) : Set ℝ :=
  {v | ∃ i j:ι,∃ x y:ℝ, 0≤x ∧ 0≤y ∧ x+y=1 ∧
    x*rate s e p b i+y*rate s e p b j≤R ∧ v=x*s i+y*s j}
/-- The exact scalar dual with attained multiplier, from the actual
least upper bound of two-level entropy and pressure (no offer premise). -/
theorem entropy_envelope (s e : ι→ℝ) (p:ℝ→ℝ) (b R S:ℝ)
    (hb:0≤b) (hR:0<R)
    (hp:∀ u∈Icc 0 b,IsLUB (range (fun i=>s i+u*e i)) (p u))
    (hS:IsLUB (feasibleEntropy s e p b R) S) :
    (∀ t≥0,S≤entropyOffer p b R t) ∧
    ∃ t≥0, S=entropyOffer p b R t := by
  have temp (t:ℝ) (ht:0≤t) : entropyTemp b t∈Icc 0 b := by
    have h:0<1+t:=by linarith
    constructor
    · exact div_nonneg (mul_nonneg hb ht) h.le
    · unfold entropyTemp
      rw [div_le_iff₀ h]
      nlinarith
  have algebra (t:ℝ) (ht:0≤t) (i:ι) :
      s i+t*(R-rate s e p b i) =
        t*R+(1+t)*(s i+entropyTemp b t*e i)-t*p b := by
    have h:1+t≠0:=by linarith
    unfold entropyTemp rate
    field_simp
    ring
  have offer (t:ℝ) (ht:0≤t) (i:ι) : s i+t*(R-rate s e p b i)≤entropyOffer p b R t := by
    rw [algebra t ht i]
    unfold entropyOffer
    have h: s i+entropyTemp b t*e i ≤ p (entropyTemp b t) :=
      (hp _ (temp t ht)).1 ⟨i,rfl⟩
    have hh:=mul_le_mul_of_nonneg_left h (show 0≤1+t by linarith)
    linarith
  have upper (t:ℝ) (ht:0≤t) : S≤entropyOffer p b R t := by
    apply hS.2
    rintro _ ⟨i,j,x,y,hx,hy,hxy,hr,rfl⟩
    have hi:=mul_le_mul_of_nonneg_left (offer t ht i) hx
    have hj:=mul_le_mul_of_nonneg_left (offer t ht j) hy
    have hm:=mul_nonneg ht (sub_nonneg.mpr hr)
    nlinarith only [hi,hj,hm,congrArg (fun z=>z*entropyOffer p b R t) hxy,
      congrArg (fun z=>z*t*R) hxy]
  have hlo : ∃ i, rate s e p b i<R := by
    by_contra! hn
    have hh : p b≤p b-R := by
      apply (hp b ⟨hb,le_rfl⟩).2
      rintro _ ⟨i,rfl⟩
      specialize hn i
      unfold rate at hn
      linarith
    linarith
  have mix : ∀ i j:ι,∀ x y:ℝ,0≤x→0≤y→x+y=1→
      x*rate s e p b i+y*rate s e p b j≤R→x*s i+y*s j≤S := by
    intro i j x y hx hy hxy hr
    exact hS.1 ⟨i,j,x,y,hx,hy,hxy,hr,rfl⟩
  obtain ⟨t,ht,hs⟩:=separator _ _ _ _ hlo mix
  have h1:0<1+t:=by linarith
  have bound : p (entropyTemp b t)≤(S-t*R+t*p b)/(1+t) := by
    apply (hp _ (temp t ht)).2
    rintro _ ⟨i,rfl⟩
    rw [le_div_iff₀ h1,mul_comm]
    have hi:=hs i
    rw [algebra t ht i] at hi
    linarith
  refine ⟨upper,⟨t,ht,le_antisymm (upper t ht) ?_⟩⟩
  have hbound: p (entropyTemp b t)*(1+t)≤S-t*R+t*p b := (le_div_iff₀ h1).mp bound
  unfold entropyOffer
  linarith
#print axioms entropy_envelope
end
end CommonPotts
