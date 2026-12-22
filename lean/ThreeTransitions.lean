import Blocks
import Main
import Uniqueness

/-! The exact rational ideal of relations for the three normalized widths,
conditional on the explicit system and theta inputs in Main.lean. -/
namespace ThreeWidths

theorem all_relations (S9 : System 3) (S49 : System 7) (S2209 : System 47)
    (h : ThetaInputs z₀) (p : Uniqueness.XYZ) :
    Uniqueness.atTriple (15/8 * span S9) (21/16 * span S49)
      (329/288 * span S2209) p = 0 ↔ Uniqueness.cubic ∣ p := by
  have H := cubic_and_independence S9 S49 S2209 h
  exact Uniqueness.unique_relation H.2.1 H.1 p

end ThreeWidths
#print axioms ThreeWidths.all_relations
