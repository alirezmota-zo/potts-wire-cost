import Mathlib.Tactic
namespace CommonPotts
/-- Exact integer routing with doubled GHZ rates on uniform cycles.
If a desired GHZ count is odd, u rounds its cycle requirement up;
the spare common unit covers this rounding.
v direct AB bits; r each long-path routing bit; u uniform cycle copies;
p long-path GHZ bits. -/
theorem common_capacity_routing (A B k l : ℕ) (hAB : k+l≤A+B)
    (hB : k≤2*B) :
    ∃ v r u p : ℕ, v+r=l ∧ k≤2*u+p ∧
      v+u≤A+1 ∧ r+u+p≤B+1 := by
  by_cases h : l≤A
  · let a:=A-l
    have ha:a+l=A:=by dsimp[a];omega
    by_cases h2:k≤2*a
    · refine ⟨l,0,(k+1)/2,0,by omega,by omega,?_ ,?_⟩
      all_goals omega
    · refine ⟨l,0,a,k-2*a,by omega,by omega,?_ ,?_⟩
      all_goals omega
  · refine ⟨A,l-A,0,k,by omega,by omega,?_ ,?_⟩
    all_goals omega

/-- Fixed AB and other-side capacities dominate both independent maxima. -/
theorem common_nominal_square (S T : ℝ) (hS:0≤S) (hST:S≤T) :
    ∃ a b : ℝ, 0≤a ∧ 0≤b ∧ 2*b=S ∧ a+b=T ∧ a+3*b=S+T := by
  refine ⟨T-S/2,S/2,?_,?_,?_,?_,?_⟩ <;> linarith

/-- Four singleton-cut costs count every edge exactly twice in the actual
six-edge square, including diagonals. Unit or greater lengths give the
lower bound even when different levels witness the two maximal rates. -/
theorem common_square_lower (S T a b c d ac bd : ℝ)
    (hn:0≤a∧0≤b∧0≤c∧0≤d∧0≤ac∧0≤bd)
    (hA:T≤a+d+ac) (hB:T≤a+b+bd) (hC:S≤b+c+ac) (hD:S≤c+d+bd)
    (x:ℝ) (hx:1≤x) :
    S+T≤a+b+c+d+x*ac+x*bd := by
  have ha:ac≤x*ac:=by nlinarith [hn.2.2.2.2.1]
  have hb:bd≤x*bd:=by nlinarith [hn.2.2.2.2.2]
  linarith
#print axioms common_capacity_routing
#print axioms common_nominal_square
#print axioms common_square_lower
end CommonPotts
