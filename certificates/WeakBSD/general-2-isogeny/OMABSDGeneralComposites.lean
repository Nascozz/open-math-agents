import OMABSDGeneralDual

namespace BSDGeneralIsogenyComposites

open WeierstrassCurve WeierstrassCurve.Affine BSDGeneralIsogeny BSDTwoTorsionModel
open BSDGeneralDualAdditivity
open BSDIsogenyBaseChange (xy xy_injective)

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

private theorem xy_forward (a b : K) (hb : b ≠ 0) (hΔ : a ^ 2 - 4 * b ≠ 0) (P : (C a b).Point) :
    xy (forward a b hb hΔ P) = (xy P).bind (fun p =>
      if p.1 = 0 then none else some (X a b p.1, Y b p.1 p.2)) := by
  cases P with
  | zero => rfl
  | some x y h => by_cases hx : x = 0 <;> simp [xy, forward, hx]

private theorem xy_double {a b x y : K} (h : (C a b).Nonsingular x y) (hy : y ≠ 0) :
    xy ((2 : ℕ) • (Point.some x y h)) =
      let m := (3 * x ^ 2 + 2 * a * x + b) / (2 * y)
      let d := m ^ 2 - a - x - x
      some (d, m * (x - d) - y) := by
  dsimp only
  have ha : y ≠ (C a b).negY x y := by
    simp only [negY, C, model, zero_mul, sub_zero]
    intro he
    apply hy
    linear_combination he / 2
  rw [two_nsmul, Point.add_of_Y_ne ha]
  have ha' : y ≠ -y := by simpa [negY, C, model] using ha
  simp [xy, addY, negAddY, slope, ha', negY, C, model, show y - -y = 2 * y by ring]
  <;> ring

private theorem x_ne_of_y_ne {a b x y : K}
    (h : y ^ 2 = x * (x ^ 2 + a * x + b)) (hy : y ≠ 0) : x ≠ 0 := by
  rintro rfl
  simp [hy] at h

private theorem forward_x_formula {a b x y : K} (hx : x ≠ 0)
    (h : y ^ 2 = x * (x ^ 2 + a * x + b)) : X a b x = (y / x) ^ 2 := by
  unfold X
  field_simp
  linear_combination -h

private theorem dual_forward_coordinates {a b x y : K}
    (h : y ^ 2 = x * (x ^ 2 + a * x + b)) (hy : y ≠ 0) :
    let m := (3 * x ^ 2 + 2 * a * x + b) / (2 * y)
    let d := m ^ 2 - a - x - x
    (X (-2 * a) (a ^ 2 - 4 * b) (X a b x) / 4, Y (a ^ 2 - 4 * b) (X a b x) (Y b x y) / 8) =
      (d, m * (x - d) - y) := by
  have hx := x_ne_of_y_ne h hy
  dsimp only
  rw [forward_x_formula hx h]
  have hb : b = y ^ 2 / x - x ^ 2 - a * x := by
    rw [h, mul_div_cancel_left₀ _ hx]
    ring
  rw [hb]
  unfold X Y
  congr 1 <;> field_simp [hx, hy] <;> ring

private theorem forward_dual_coordinates {a b x y : K}
    (h : y ^ 2 = x * (x ^ 2 + (-2 * a) * x + (a ^ 2 - 4 * b))) (hy : y ≠ 0) :
    let m := (3 * x ^ 2 + 2 * (-2 * a) * x + (a ^ 2 - 4 * b)) / (2 * y)
    let d := m ^ 2 - (-2 * a) - x - x
    (X a b (X (-2 * a) (a ^ 2 - 4 * b) x / 4),
      Y b (X (-2 * a) (a ^ 2 - 4 * b) x / 4) (Y (a ^ 2 - 4 * b) x y / 8)) =
      (d, m * (x - d) - y) := by
  have hx := x_ne_of_y_ne h hy
  dsimp only
  rw [forward_x_formula hx h]
  have hb : b = (x ^ 2 + (-2 * a) * x + a ^ 2 - y ^ 2 / x) / 4 := by
    rw [h, mul_div_cancel_left₀ _ hx]
    ring
  rw [hb]
  unfold X Y
  congr 1 <;> field_simp [hx, hy] <;> ring

theorem dual_forward (a b : K) (hb : b ≠ 0) (hΔ : a ^ 2 - 4 * b ≠ 0) (P : (C a b).Point) :
    dual a b hb hΔ (forward a b hb hΔ P) = (2 : ℕ) • P := by
  apply xy_injective
  rw [xy_dual, xy_forward]
  cases P with
  | zero => rfl
  | some x y hs =>
    have h := (model_equation ..).mp hs.1
    by_cases hy : y = 0
    · subst y
      have hdouble : (2 : ℕ) • (Point.some x 0 hs) = 0 := by
        rw [two_nsmul, Point.add_self_of_Y_eq (by simp [negY, C, model])]
      rw [hdouble]
      by_cases hx : x = 0
      · simp [xy, hx]
      · simp [xy, hx, forward_x_formula hx h] <;> rfl
    · rw [xy_double hs hy]
      have hx := x_ne_of_y_ne h hy
      have hX : X a b x ≠ 0 := by
        rw [forward_x_formula hx h]
        exact pow_ne_zero _ (div_ne_zero hy hx)
      simpa [xy, hx, hX] using congrArg some (dual_forward_coordinates h hy)

theorem forward_dual (a b : K) (hb : b ≠ 0) (hΔ : a ^ 2 - 4 * b ≠ 0) (P : (C (-2 * a) (a ^ 2 - 4 * b)).Point) :
    forward a b hb hΔ (dual a b hb hΔ P) = (2 : ℕ) • P := by
  apply xy_injective
  rw [xy_forward, xy_dual]
  cases P with
  | zero => rfl
  | some x y hs =>
    have h := (model_equation ..).mp hs.1
    by_cases hy : y = 0
    · subst y
      have hdouble : (2 : ℕ) • (Point.some x 0 hs) = 0 := by
        rw [two_nsmul, Point.add_self_of_Y_eq (by simp [negY, C, model])]
      rw [hdouble]
      by_cases hx : x = 0
      · simp [xy, hx]
      · have hX : X (-(2 * a)) (a ^ 2 - 4 * b) x = 0 := by
          simpa using forward_x_formula hx h
        simp [xy, hx, hX]
    · rw [xy_double hs hy]
      have hx := x_ne_of_y_ne h hy
      have hX : X (-(2 * a)) (a ^ 2 - 4 * b) x ≠ 0 := by
        have he : X (-2 * a) (a ^ 2 - 4 * b) x ≠ 0 := by
          rw [forward_x_formula hx h]
          exact pow_ne_zero _ (div_ne_zero hy hx)
        simpa using he
      simpa [xy, hx, hX] using congrArg some (forward_dual_coordinates h hy)

#print axioms dual_forward
#print axioms forward_dual

end BSDGeneralIsogenyComposites
