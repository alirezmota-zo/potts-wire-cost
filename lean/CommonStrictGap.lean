import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic
namespace CommonPotts
open Set
noncomputable section
def score (u:ℝ) (z:ℝ×ℝ):ℝ := z.1+u*z.2
def admissible (K:Set (ℝ×ℝ)) (p:ℝ→ℝ) (b R:ℝ):Set (ℝ×ℝ) :=
  K ∩ {z | p b-score b z≤R}
/-- Strict convex pressure forces a strict tradeoff between maximal mass and
maximal entropy at every positive rate. Compactness supplies actual extrema. -/
theorem common_strict_gap (K:Set (ℝ×ℝ)) (p:ℝ→ℝ) (b R:ℝ)
    (hb:0<b) (hR:0<R) (hK:IsCompact K)
    (henergy:∀ z∈K,0≤z.2∧z.2≤2)
    (hp:∀ u∈Icc 0 b, IsGreatest (score u '' K) (p u))
    (hstrict:StrictConvexOn ℝ (Icc 0 b) p) :
    ∃ x∈admissible K p b R,∃ y∈admissible K p b R,
      IsMaxOn Prod.fst (admissible K p b R) x ∧
      IsMaxOn (fun z=>2*z.1+b*z.2) (admissible K p b R) y ∧
      2*y.1+b*y.2 < x.1+p b := by
  have hbmem:b∈Icc 0 b:=⟨hb.le,le_rfl⟩
  obtain ⟨w,hw,he⟩ := (hp b hbmem).1
  have hne : (admissible K p b R).Nonempty :=
    ⟨w,hw,by change p b-score b w≤R; rw [he]; linarith⟩
  have hcl:IsClosed {z:ℝ×ℝ | p b-score b z≤R} := by
    apply isClosed_le _ continuous_const
    unfold score
    fun_prop
  have hcomp:IsCompact (admissible K p b R) := hK.inter_right hcl
  obtain ⟨x,hx,hxm⟩:=hcomp.exists_isMaxOn hne continuous_fst.continuousOn
  have hcont : Continuous (fun z:ℝ×ℝ=>2*z.1+b*z.2) := by fun_prop
  obtain ⟨y,hy,hym⟩:=hcomp.exists_isMaxOn hne hcont.continuousOn
  refine ⟨x,hx,y,hy,hxm,hym,?_⟩
  have hys : y.1≤x.1:=hxm hy
  have hymass : score b y≤p b := (hp b hbmem).2 ⟨y,hy.1,rfl⟩
  by_cases hlt:score b y<p b
  · unfold score at hlt
    linarith
  have heqb:score b y=p b:=le_antisymm hymass (le_of_not_gt hlt)
  let δ:=min (b/2) (R/4)
  let c:=b-δ
  have hδ:0<δ:=lt_min (by linarith) (by linarith)
  have hδb:δ≤b/2:=min_le_left _ _
  have hδR:δ≤R/4:=min_le_right _ _
  have hc0:0<c:=by dsimp[c];linarith
  have hcb:c<b:=by dsimp[c];linarith
  have hcmem:c∈Icc 0 b:=⟨hc0.le,hcb.le⟩
  obtain ⟨z,hz,hez⟩:=(hp c hcmem).1
  have z_b:score b z≤p b:=(hp b hbmem).2 ⟨z,hz,rfl⟩
  have y_c:score c y≤p c:=(hp c hcmem).2 ⟨y,hy.1,rfl⟩
  unfold score at z_b y_c heqb hez
  have hen : z.2≤y.2 := by
    by_contra! hh
    have hprod:0<(b-c)*(z.2-y.2):=mul_pos (by linarith) (by linarith)
    nlinarith only [hprod,z_b,y_c,heqb,hez]
  have hstrictE : z.2<y.2 := by
    by_contra! hh
    have hh':z.2=y.2:=le_antisymm hen hh
    have hmid:(c+b)/2∈Icc 0 b:=⟨by linarith,by linarith⟩
    have hsupport:score ((c+b)/2) z≤p ((c+b)/2):=(hp _ hmid).2 ⟨z,hz,rfl⟩
    have hconv:=hstrict.2 hcmem hbmem hcb.ne (show 0<(1/2:ℝ) by norm_num)
      (show 0<(1/2:ℝ) by norm_num) (by norm_num : (1/2:ℝ)+1/2=1)
    simp only [smul_eq_mul] at hconv
    have hpconv : p ((c+b)/2)<(p c+p b)/2 := by
      convert hconv using 1 <;> ring
    unfold score at hsupport
    rw [hh'] at z_b hez hsupport
    nlinarith only [z_b,y_c,heqb,hez,hsupport,hpconv]
  have hsz:y.1<z.1 := by
    have hprod:=mul_pos hc0 (sub_pos.mpr hstrictE)
    nlinarith only [hprod,y_c,hez]
  have hdiff: p b-(z.1+b*z.2)≤(b-c)*(y.2-z.2) := by
    nlinarith only [y_c,heqb,hez]
  have hyenergy:=henergy y hy.1
  have hzenergy:=henergy z hz
  have hbc:0≤b-c:=by linarith
  have hrate : p b-score b z≤R := by
    have hbound:=mul_le_mul_of_nonneg_left (show y.2-z.2≤2 by linarith [hyenergy.2,hzenergy.1]) hbc
    unfold score
    dsimp [c] at hbound
    linarith
  have hzadm:z∈admissible K p b R:=⟨hz,hrate⟩
  have hzx:z.1≤x.1:=hxm hzadm
  linarith
#print axioms common_strict_gap
end
end CommonPotts
