import Q2524918Poly

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- Original fractional statement of MSE Q2524918 (https://math.stackexchange.com/q/2524918):
for non-negative reals x, y, z with x^2 + y^2 + z^2 = 12,
(x+y)/(4+yz) + (y+z)/(4+xz) + (x+z)/(4+xy) >= 3/2. -/
theorem q2524918_original (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hxyz : x ^ 2 + y ^ 2 + z ^ 2 = 12) :
    (x + y) / (4 + y * z) + (y + z) / (4 + x * z) + (x + z) / (4 + x * y) ≥ (3 : ℝ) / 2 := by
  have d1 : (0 : ℝ) < 4 + y * z := by nlinarith [mul_nonneg hy hz]
  have d2 : (0 : ℝ) < 4 + x * z := by nlinarith [mul_nonneg hx hz]
  have d3 : (0 : ℝ) < 4 + x * y := by nlinarith [mul_nonneg hx hy]
  have hu : (0 : ℝ) ≤ x / 2 := by linarith
  have hv : (0 : ℝ) ≤ y / 2 := by linarith
  have hw : (0 : ℝ) ≤ z / 2 := by linarith
  have h0 : ((-3 : ℝ) + (x / 2) ^ 2 + (y / 2) ^ 2 + (z / 2) ^ 2) = 0 := by nlinarith [hxyz]
  set Psub : ℝ := ((-3:ℝ) + ((2:ℝ) * (x / 2)) + ((2:ℝ) * (y / 2)) + ((-3:ℝ) * (y / 2) * (x / 2)) + ((y / 2) * ((x / 2) ^ 2)) + ((2:ℝ) * ((y / 2) ^ 2) * (x / 2)) + ((2:ℝ) * (z / 2)) + ((-3:ℝ) * (z / 2) * (x / 2)) + ((2:ℝ) * (z / 2) * ((x / 2) ^ 2)) + ((-3:ℝ) * (z / 2) * (y / 2)) + ((3:ℝ) * (z / 2) * (y / 2) * (x / 2)) + ((-3:ℝ) * (z / 2) * (y / 2) * ((x / 2) ^ 2)) + ((z / 2) * (y / 2) * ((x / 2) ^ 3)) + ((z / 2) * ((y / 2) ^ 2)) + ((-3:ℝ) * (z / 2) * ((y / 2) ^ 2) * (x / 2)) + ((z / 2) * ((y / 2) ^ 2) * ((x / 2) ^ 2)) + ((z / 2) * ((y / 2) ^ 3) * (x / 2)) + (((z / 2) ^ 2) * (x / 2)) + ((2:ℝ) * ((z / 2) ^ 2) * (y / 2)) + ((-3:ℝ) * ((z / 2) ^ 2) * (y / 2) * (x / 2)) + (((z / 2) ^ 2) * (y / 2) * ((x / 2) ^ 2)) + (((z / 2) ^ 2) * ((y / 2) ^ 2) * (x / 2)) + ((-3:ℝ) * ((z / 2) ^ 2) * ((y / 2) ^ 2) * ((x / 2) ^ 2)) + (((z / 2) ^ 3) * (y / 2) * (x / 2))) with hPsub_def
  have hp : 0 ≤ Psub := by
    rw [hPsub_def]
    exact dmvk_psatz (w := z / 2) (v := y / 2) (u := x / 2) (h0 := h0) (h1 := hu) (h2 := hv) (h3 := hw)
  have hprod : (0 : ℝ) < (4 + y * z) * (4 + x * z) * (4 + x * y) := by
    exact mul_pos (mul_pos d1 d2) d3
  have hfrac : (x + y) / (4 + y * z) + (y + z) / (4 + x * z) + (x + z) / (4 + x * y)
      = (3 : ℝ) / 2 + 32 * Psub / ((4 + y * z) * (4 + x * z) * (4 + x * y)) := by
    rw [hPsub_def]
    field_simp [ne_of_gt d1, ne_of_gt d2, ne_of_gt d3]
    ring
  rw [hfrac]
  have hnonneg : (0 : ℝ) ≤ 32 * Psub / ((4 + y * z) * (4 + x * z) * (4 + x * y)) :=
    div_nonneg (mul_nonneg (by norm_num) hp) hprod.le
  linarith

#print axioms q2524918_original
