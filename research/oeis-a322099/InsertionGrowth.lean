import Mathlib

namespace SunInsertion

-- The numerator of the common absolute difference on the two outside edges.
theorem outside_identity (a b u v : ℝ) (h : a ^ 2 - b ^ 2 = u ^ 2 - v ^ 2) :
    4 * (a-b)^2 * (u^2-a^2) =
      ((a-b)^2-(u-v)^2) * ((u+v)^2-(a-b)^2) := by
  linear_combination (-3*a^2 + 4*a*b - b^2 - u^2 + v^2) * h

-- Distinct positive integer gaps differ by at least one.
theorem gap_separation (e d K : ℝ) (he : 0 < e) (hd : 0 < d) (hk : d ≤ K)
    (hsep : e + 1 ≤ d ∨ d + 1 ≤ e) : e^2 ≤ (K+1)*|e^2-d^2| := by
  rcases hsep with h | h
  · have hp : 0 ≤ d^2 - e^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ d-e-1) (by linarith : 0 ≤ d+e)]
    rw [abs_of_nonpos (by linarith : e^2-d^2 ≤ 0)]
    have hdiff : e ≤ d^2-e^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ d-e-1) (by linarith : 0 ≤ d+e)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ K+1-e) hp,
      mul_nonneg (le_of_lt he) (sub_nonneg.mpr hdiff)]
  · have hp : e ≤ e^2-d^2 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ e-d-1) (by linarith : 0 ≤ e+d)]
    rw [abs_of_nonneg (by linarith : 0 ≤ e^2-d^2)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ K-d) (by linarith : 0 ≤ e^2-d^2),
      mul_nonneg (le_of_lt hd) (by linarith : 0 ≤ e^2-d^2-d)]

-- Inserting u,v on a,b preserves the original signed difference on u,v.
-- Each outside edge starts a new family with common absolute difference E.
theorem outside_growth (a b u v K : ℝ) (hb : 0 ≤ b) (_hv : 0 ≤ v)
    (ho : b < a) (hn : v < u) (h : a^2-b^2 = u^2-v^2)
    (hk : u-v ≤ K) (hs : 2*K ≤ u+v)
    (hsep : a-b+1 ≤ u-v ∨ u-v+1 ≤ a-b) :
    (u+v)^2 ≤ 8*(K+1)*|u^2-a^2| := by
  have hid := congrArg abs (outside_identity a b u v h)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4*(a-b)^2), abs_mul] at hid
  have he : (a-b)^2 ≤ (u-v)*(u+v) := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ a-b) hb]
  have hhalf : (u+v)^2 ≤ 2*((u+v)^2-(a-b)^2) := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ u+v-2*(u-v)) (by linarith : 0 ≤ u+v)]
  have hpos : 0 ≤ (u+v)^2-(a-b)^2 := by nlinarith [sq_nonneg (u+v)]
  rw [abs_of_nonneg hpos] at hid
  have hgap := gap_separation (a-b) (u-v) K (by linarith) (by linarith) hk hsep
  have h1 := mul_le_mul_of_nonneg_right hgap hpos
  have h2 := mul_le_mul_of_nonneg_left hhalf (sq_nonneg (a-b))
  have h3 := congrArg (fun z : ℝ => 2*(K+1)*z) hid
  have h4 : (a-b)^2 * (u+v)^2 ≤ (a-b)^2 * (8*(K+1)*|u^2-a^2|) := by
    linarith only [h1, h2, h3]
  exact (le_of_mul_le_mul_left h4 (sq_pos_of_pos (by linarith)))

end SunInsertion

#print axioms SunInsertion.outside_growth
