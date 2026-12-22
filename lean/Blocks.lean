import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Variable square blocks and exponential tilting

This file checks the quantitative estimates after stating the spectral and
direct-sum bounds as hypotheses. It does not formalize tensor geometry itself.
All sizes are real-valued to cover natural sizes by coercion. Limits are along
an arbitrary sequence indexed by the natural numbers.
-/

open Filter Topology

namespace ATG.Blocks

noncomputable section

def logTwo (x : ℝ) : ℝ := Real.log x / Real.log 2

def price (M H : ℝ) : ℝ := 2 * logTwo M + logTwo H

def alpha (ε : ℝ) : ℝ := logTwo (1 + 3 * ε)

def beta (h k : ℝ) : ℝ := h / (h + k)

theorem logTwo_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ logTwo x :=
  div_nonneg (Real.log_nonneg hx) (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le

/-- The two adjacent corners have size MH each. The other two have size M. -/
theorem log_entries {M H : ℝ} (hM : 1 ≤ M) (hH : 1 ≤ H) :
    logTwo (M ^ 4 * H ^ 2) = 4 * logTwo M + 2 * logTwo H ∧
    4 * logTwo M + 2 * logTwo H = 2 * price M H := by
  constructor
  · unfold logTwo
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  · unfold price
    ring

theorem entry_growth {M H N C : ℝ} (hM : 1 ≤ M) (hH : 1 ≤ H)
    (hsize : logTwo (M * H) ≤ C * N) :
    logTwo (M ^ 4 * H ^ 2) ≤ 4 * C * N := by
  have hprod : logTwo (M * H) = logTwo M + logTwo H := by
    unfold logTwo
    rw [Real.log_mul (by positivity) (by positivity), add_div]
  rw [(log_entries hM hH).1]
  linarith only [hsize, hprod, logTwo_nonneg hH]

/-- A uniform rate penalty. The variable a is α + β, and j is log₂(J)/N. -/
def loss (a C N j : ℝ) : ℝ :=
  (a * Real.sqrt 2 * (4 * C) + (2 * logTwo 3) / N) / (1 - a) + 2 * j

/-- Conditional finite-size bound for a possibly varying target block. -/
theorem finite_lower {M H N C B P J α β : ℝ}
    (hM : 1 ≤ M) (hH : 1 ≤ H) (hN : 0 < N)
    (hsize : logTwo (M * H) ≤ C * N)
    (ha : 0 ≤ α + β) (hsmall : α + β < 1)
    (hatg : (1 - α - β) * (price M H - P) ≤
      (α + β) * Real.sqrt 2 * logTwo (M ^ 4 * H ^ 2) + 2 * logTwo 3)
    (hsum : P ≤ B + 2 * logTwo J) :
    price M H / N - loss (α + β) C N (logTwo J / N) ≤ B / N := by
  have hden : 0 < 1 - (α + β) := sub_pos.mpr hsmall
  have hlog := entry_growth hM hH hsize
  have hmul := mul_le_mul_of_nonneg_left hlog (mul_nonneg ha (Real.sqrt_nonneg 2))
  have hraw :
      (1 - (α + β)) * (price M H - P) ≤
      (α + β) * Real.sqrt 2 * (4 * C * N) + 2 * logTwo 3 := by
    linarith only [hatg, hmul]
  have hgap :
      (price M H - P) / N ≤
      ((α + β) * Real.sqrt 2 * (4 * C) + 2 * logTwo 3 / N) / (1 - (α + β)) := by
    apply (le_div_iff₀ hden).mpr
    field_simp
    linarith only [hraw]
  have hsum' := div_le_div_of_nonneg_right hsum hN.le
  unfold loss
  rw [sub_div] at hgap
  rw [add_div, mul_div_assoc] at hsum'
  linarith only [hgap, hsum']

/-- The error parameters used in the arithmetic inequality vanish jointly. -/
theorem errors_tendsto {ε h k : ℕ → ℝ}
    (he : Tendsto ε atTop (𝓝 0))
    (hr : Tendsto (fun n => h n / k n) atTop (𝓝 0))
    (hh : ∀ᶠ n in atTop, 0 ≤ h n)
    (hk : ∀ᶠ n in atTop, 0 < k n) :
    Tendsto (fun n => alpha (ε n) + beta (h n) (k n)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => 1 + 3 * ε n) atTop (𝓝 1) := by
    simpa using (he.const_mul 3).const_add 1
  have ha : Tendsto (fun n => alpha (ε n)) atTop (𝓝 0) := by
    have hlog := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp ht
    simpa [alpha, logTwo, Function.comp_def] using hlog.div_const (Real.log 2)
  have hb : Tendsto (fun n => beta (h n) (k n)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr
    · filter_upwards [hh, hk] with n hn kn
      exact div_nonneg hn (add_nonneg hn kn.le)
    · filter_upwards [hh, hk] with n hn kn
      exact div_le_div_of_nonneg_left hn kn (le_add_of_nonneg_left hn)
  simpa using ha.add hb

theorem loss_tendsto {a N j : ℕ → ℝ} (C : ℝ)
    (ha : Tendsto a atTop (𝓝 0))
    (hN : Tendsto N atTop atTop)
    (hj : Tendsto j atTop (𝓝 0)) :
    Tendsto (fun n => loss (a n) C (N n) (j n)) atTop (𝓝 0) := by
  have hc : Tendsto (fun n => 2 * logTwo 3 / N n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  have hd : Tendsto (fun n => 1 - a n) atTop (𝓝 1) := by
    simpa using ha.const_sub 1
  have ht := ((ha.mul_const (Real.sqrt 2) |>.mul_const (4 * C)).add hc).div hd
    (by norm_num : (1 : ℝ) ≠ 0)
  simpa [loss, Pi.div_def] using ht.add (hj.const_mul 2)

/-- B/N ≥ w/N − o(1), expressed as an eventual inequality for each tolerance.
The two imported mathematical inputs are precisely hatg and hsum. -/
theorem variable_block_lower {M H N B P J ε h k : ℕ → ℝ} {C : ℝ}
    (hN : Tendsto N atTop atTop)
    (he : Tendsto ε atTop (𝓝 0))
    (hr : Tendsto (fun n => h n / k n) atTop (𝓝 0))
    (hj : Tendsto (fun n => logTwo (J n) / N n) atTop (𝓝 0))
    (he0 : ∀ᶠ n in atTop, 0 ≤ ε n)
    (hh : ∀ᶠ n in atTop, 0 ≤ h n)
    (hk : ∀ᶠ n in atTop, 0 < k n)
    (hM : ∀ᶠ n in atTop, 1 ≤ M n)
    (hH : ∀ᶠ n in atTop, 1 ≤ H n)
    (hsize : ∀ᶠ n in atTop, logTwo (M n * H n) ≤ C * N n)
    (hatg : ∀ᶠ n in atTop, alpha (ε n) + beta (h n) (k n) < 1 →
      (1 - alpha (ε n) - beta (h n) (k n)) * (price (M n) (H n) - P n) ≤
      (alpha (ε n) + beta (h n) (k n)) * Real.sqrt 2 *
        logTwo (M n ^ 4 * H n ^ 2) + 2 * logTwo 3)
    (hsum : ∀ᶠ n in atTop, P n ≤ B n + 2 * logTwo (J n)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, price (M n) (H n) / N n - δ ≤ B n / N n := by
  intro δ hδ
  have herror := errors_tendsto he hr hh hk
  have hpenalty := loss_tendsto C herror hN hj
  filter_upwards [hN.eventually (eventually_gt_atTop 0), hM, hH, hsize, he0, hh, hk,
    herror.eventually_lt_const zero_lt_one, hatg, hsum, hpenalty.eventually_lt_const hδ]
    with n hn hm hHn hsn hen hhn hkn hsmall hatgn hsum_n hδn
  have ha : 0 ≤ alpha (ε n) + beta (h n) (k n) :=
    add_nonneg (logTwo_nonneg (by linarith only [hen])) (div_nonneg hhn (add_nonneg hhn hkn.le))
  exact (sub_le_sub_left hδn.le _).trans (finite_lower hm hHn hn hsn ha hsmall
    (hatgn hsmall) hsum_n)

/-- The dual temperature for a nonnegative tilt t. -/
def tilt (b t : ℝ) : ℝ := b * (1 + t) / (2 + t)

/-- The block rate for each retained energy level lies below the tilted
pressure, with the explicit slack tδ. No regularity of p is needed. -/
theorem retained_level_upper {p : ℝ → ℝ} {s e b R δ t : ℝ}
    (ht : 0 ≤ t)
    (hlevel : s + tilt b t * e ≤ p (tilt b t))
    (hkeep : p b - s - b * e ≤ R + δ) :
    2 * s + b * e ≤ (2 + t) * p (tilt b t) - t * p b + t * R + t * δ := by
  have h2 : 0 < 2 + t := by linarith
  have hu : (2 + t) * tilt b t = b * (1 + t) := by
    unfold tilt
    field_simp
  have hm := mul_le_mul_of_nonneg_left hlevel h2.le
  have hr := mul_le_mul_of_nonneg_left hkeep ht
  rw [mul_add, ← mul_assoc, hu] at hm
  linarith only [hm, hr]

end

#print axioms log_entries
#print axioms finite_lower
#print axioms variable_block_lower
#print axioms retained_level_upper

end ATG.Blocks
