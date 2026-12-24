import CommonEntropyEnvelope
namespace CommonPotts
open Set
noncomputable section
def entropySlope (b c : ℝ) := c/(b-c)
def leftSlope (p:ℝ→ℝ) (c:ℝ) := derivWithin p (Iio c) c
def rightSlope (p:ℝ→ℝ) (c:ℝ) := derivWithin p (Ioi c) c
def rLower (p:ℝ→ℝ) (b c:ℝ) := p b-p c-(b-c)*rightSlope p c
def rUpper (p:ℝ→ℝ) (b c:ℝ) := p b-p c-(b-c)*leftSlope p c
def CommonEnvelope (p C:ℝ→ℝ) (b:ℝ) : Prop :=
  ∀ R:ℝ,0<R→IsGLB (entropyOffer p b R '' Ici 0) (C R)
theorem entropy_temp_mem {b t:ℝ} (hb:0<b) (ht:0≤t) :
    entropyTemp b t∈ Ico 0 b := by
  have h:0<1+t:=by linarith
  unfold entropyTemp
  constructor
  · exact div_nonneg (mul_nonneg hb.le ht) h.le
  · rw [div_lt_iff₀ h]
    nlinarith
theorem entropy_temp_surj {b u:ℝ} (hu:u∈Ico 0 b) :
    ∃ t≥0,entropyTemp b t=u := by
  have h:0<b-u:=sub_pos.mpr hu.2
  refine ⟨u/(b-u),div_nonneg hu.1 h.le,?_⟩
  unfold entropyTemp
  field_simp [h.ne',show b≠0 by linarith [hu.1,hu.2],show 1+u/(b-u)≠0 by have :=div_nonneg hu.1 h.le;linarith]
  ring
theorem critical_temp {b c:ℝ} (hc:0<c) (hcb:c<b) :
    entropyTemp b (entropySlope b c)=c := by
  unfold entropyTemp entropySlope
  have h:0<b-c:=by linarith
  field_simp [h.ne',show 1+c/(b-c)≠0 by have :=div_nonneg hc.le h.le;linarith]
  ring
theorem common_support_iff {p:ℝ→ℝ} {b c m:ℝ} (hc:0<c) (hcb:c<b)
    (hp:ConvexOn ℝ (Icc 0 b) p) :
    (∀ u∈Ico 0 b,p c+m*(u-c)≤p u) ↔ m∈Icc (leftSlope p c) (rightSlope p c) := by
  have hci:c∈interior (Ico 0 b):=by rw [interior_Ico];exact ⟨hc,hcb⟩
  have hconv:ConvexOn ℝ (Ico 0 b) p:=hp.subset Ico_subset_Icc_self (convex_Ico _ _)
  constructor
  · intro h
    constructor
    · unfold leftSlope
      rw [hconv.leftDeriv_eq_sSup_slope_of_mem_interior hci]
      apply csSup_le
      · exact ⟨_,0,⟨⟨le_rfl,by linarith⟩,hc⟩,rfl⟩
      · rintro _ ⟨u,⟨hu,hlt⟩,rfl⟩
        rw [slope_def_field,div_le_iff_of_neg (sub_neg.mpr hlt)]
        linarith [h u hu]
    · unfold rightSlope
      rw [hconv.rightDeriv_eq_sInf_slope_of_mem_interior hci]
      apply le_csInf
      · exact ⟨_,(b+c)/2,⟨⟨by linarith,by linarith⟩,by linarith⟩,rfl⟩
      · rintro _ ⟨u,⟨hu,hlt⟩,rfl⟩
        rw [slope_def_field,le_div_iff₀ (sub_pos.mpr hlt)]
        linarith [h u hu]
  · rintro ⟨hl,hr⟩ u hu
    rcases lt_trichotomy u c with h|rfl|h
    · have hs:=(hconv.slope_le_leftDeriv_of_mem_interior hu hci h).trans hl
      rw [slope_comm,slope_def_field,div_le_iff_of_neg (sub_neg.mpr h)] at hs
      linarith
    · simp
    · have hs:=hr.trans (hconv.rightDeriv_le_slope_of_mem_interior hci hu h)
      rw [slope_def_field,le_div_iff₀ (sub_pos.mpr h)] at hs
      linarith
theorem common_endpoints {p:ℝ→ℝ} {b c:ℝ} (hc:0<c) (hcb:c<b)
    (hp:StrictConvexOn ℝ (Icc 0 b) p) :
    0<rLower p b c ∧ rLower p b c≤rUpper p b c := by
  have hci:c∈interior (Icc 0 b):=by rw [interior_Icc];exact ⟨hc,hcb⟩
  have h:=hp.rightDeriv_lt_slope (interior_subset hci)
    (show b∈Icc 0 b from ⟨by linarith,le_rfl⟩) hcb
    (hp.convexOn.hasDerivWithinAt_rightDeriv_of_mem_interior hci).differentiableWithinAt
  rw [slope_def_field,lt_div_iff₀ (sub_pos.mpr hcb)] at h
  have hm:=hp.convexOn.leftDeriv_le_rightDeriv_of_mem_interior hci
  unfold rLower rUpper leftSlope rightSlope
  constructor
  · linarith
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hcb.le) (sub_nonneg.mpr hm)]
theorem entropy_offer_gap {p:ℝ→ℝ} {b c R t:ℝ} (hc:0<c) (hcb:c<b) (ht:0≤t) :
    entropyOffer p b R t-entropyOffer p b R (entropySlope b c) =
    (1+t)*(p (entropyTemp b t)-
      (p c+(p b-p c-R)/(b-c)*(entropyTemp b t-c))) := by
  have h1:1+t≠0:=by linarith
  have h2:b-c≠0:=sub_ne_zero.mpr hcb.ne'
  unfold entropyOffer
  rw [critical_temp hc hcb]
  unfold entropyTemp entropySlope
  field_simp [h1,h2]
  ring
theorem common_contact_iff {p C:ℝ→ℝ} {b c R:ℝ} (hc:0<c) (hcb:c<b)
    (hp:ConvexOn ℝ (Icc 0 b) p) (hC:CommonEnvelope p C b) (hR:0<R) :
    C R=entropyOffer p b R (entropySlope b c) ↔ R∈Icc (rLower p b c) (rUpper p b c) := by
  have hcrit:entropySlope b c∈Ici (0:ℝ):=div_nonneg hc.le (sub_nonneg.mpr hcb.le)
  have hglb:=hC R hR
  have compare (t:ℝ) (ht:0≤t):
      entropyOffer p b R (entropySlope b c)≤entropyOffer p b R t ↔
      p c+(p b-p c-R)/(b-c)*(entropyTemp b t-c)≤p (entropyTemp b t) := by
    rw [←sub_nonneg,entropy_offer_gap hc hcb ht,mul_nonneg_iff_of_pos_left (by linarith),sub_nonneg]
  have heq : C R=entropyOffer p b R (entropySlope b c) ↔
      ∀ u∈Ico 0 b,p c+(p b-p c-R)/(b-c)*(u-c)≤p u := by
    constructor
    · intro h u hu
      obtain ⟨t,ht,rfl⟩:=entropy_temp_surj hu
      apply (compare t ht).mp
      rw [←h]
      exact hglb.1 ⟨t,ht,rfl⟩
    · intro h
      refine le_antisymm (hglb.1 ⟨_,hcrit,rfl⟩) (hglb.2 ?_)
      rintro _ ⟨t,ht,rfl⟩
      exact (compare t ht).mpr (h _ (entropy_temp_mem (by linarith) ht))
  rw [heq,common_support_iff hc hcb hp,mem_Icc,mem_Icc]
  rw [le_div_iff₀ (sub_pos.mpr hcb),div_le_iff₀ (sub_pos.mpr hcb)]
  unfold rLower rUpper
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
theorem common_phase_width {p C:ℝ→ℝ} {b c:ℝ} (hc:0<c) (hcb:c<b)
    (hp:StrictConvexOn ℝ (Icc 0 b) p) (hC:CommonEnvelope p C b) :
    let face: Set ℝ := {R|0<R ∧ ∀ Q:ℝ,0<Q→C Q-entropySlope b c*Q≤C R-entropySlope b c*R}
    face=Icc (rLower p b c) (rUpper p b c) ∧
    sSup face-sInf face=(b-c)*(rightSlope p c-leftSlope p c) := by
  obtain ⟨hpos,hle⟩:=common_endpoints hc hcb hp
  have hs:0≤entropySlope b c:=div_nonneg hc.le (sub_nonneg.mpr hcb.le)
  have bound (R:ℝ) (hR:0<R):
      C R-entropySlope b c*R≤(1+entropySlope b c)*p c-entropySlope b c*p b := by
    have h: C R≤entropyOffer p b R (entropySlope b c):=(hC R hR).1 ⟨_,hs,rfl⟩
    unfold entropyOffer at h
    rw [critical_temp hc hcb] at h
    linarith
  have att (R:ℝ) (hR:R∈Icc (rLower p b c) (rUpper p b c)):
      C R-entropySlope b c*R=(1+entropySlope b c)*p c-entropySlope b c*p b := by
    rw [(common_contact_iff hc hcb hp.convexOn hC (hpos.trans_le hR.1)).mpr hR]
    unfold entropyOffer
    rw [critical_temp hc hcb]
    ring
  have eqface : {R|0<R ∧ ∀ Q:ℝ,0<Q→C Q-entropySlope b c*Q≤C R-entropySlope b c*R}=
      Icc (rLower p b c) (rUpper p b c) := by
    ext R
    constructor
    · intro h
      have h' := h.2 _ hpos
      rw [att _ ⟨le_rfl,hle⟩] at h'
      apply (common_contact_iff hc hcb hp.convexOn hC h.1).mp
      unfold entropyOffer
      rw [critical_temp hc hcb]
      linarith [bound R h.1]
    · intro h
      refine ⟨hpos.trans_le h.1,?_⟩
      intro Q hQ
      rw [att R h]
      exact bound Q hQ
  dsimp
  refine ⟨eqface,?_⟩
  rw [eqface,csSup_Icc hle,csInf_Icc hle]
  unfold rUpper rLower
  ring
#print axioms common_support_iff
#print axioms common_contact_iff
#print axioms common_phase_width
end
end CommonPotts
