import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic

namespace BSDTwoTorsionModel

open WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type*} [Field K]

/-- A Weierstrass equation with the point of order two at the origin. -/
def model (a b : K) : WeierstrassCurve.Affine K := ⟨0, a, 0, b, 0⟩

theorem model_discr (a b : K) : (model a b).Δ = 16 * b ^ 2 * (a ^ 2 - 4 * b) := by
  simp only [model, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]
  ring

theorem model_equation (a b x y : K) :
    (model a b).Equation x y ↔ y ^ 2 = x * (x ^ 2 + a * x + b) := by
  rw [equation_iff]
  simp [model]
  rw [show x * (x ^ 2 + a * x + b) = x ^ 3 + a * x ^ 2 + b * x by ring]

/-- Shift the affine two-torsion point to the origin and complete the square. -/
def normalize (W : WeierstrassCurve.Affine K) (r t : K) : VariableChange K :=
  ⟨1, r, -W.a₁ / 2, t⟩

variable [CharZero K]

theorem normalize_eq_model (W : WeierstrassCurve.Affine K) (r t : K)
    (he : W.Equation r t) (ht : t = W.negY r t) :
    normalize W r t • W =
      model (W.a₂ + W.a₁ ^ 2 / 4 + 3 * r)
        (W.a₄ + W.a₁ * W.a₃ / 2 + (2 * W.a₂ + W.a₁ ^ 2 / 2) * r + 3 * r ^ 2) := by
  rw [equation_iff] at he
  rw [negY] at ht
  ext
  · simp only [normalize, variableChange_a₁, inv_one, Units.val_one, one_mul, model]
    ring
  · simp only [normalize, variableChange_a₂, inv_one, Units.val_one, one_pow, one_mul, model]
    ring
  · simp only [normalize, variableChange_a₃, inv_one, Units.val_one, one_pow, one_mul, model]
    linear_combination ht
  · simp only [normalize, variableChange_a₄, inv_one, Units.val_one, one_pow, one_mul, model]
    ring
  · simp only [normalize, variableChange_a₆, inv_one, Units.val_one, one_pow, one_mul, model]
    linear_combination -he

theorem model_elliptic_iff (a b : K) :
    (model a b).IsElliptic ↔ b ≠ 0 ∧ a ^ 2 - 4 * b ≠ 0 := by
  rw [isElliptic_iff, isUnit_iff_ne_zero, model_discr]
  simp [mul_ne_zero_iff, pow_ne_zero_iff]

theorem exists_two_torsion_model [DecidableEq K]
    (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (P : W.Point) (hP : P ≠ 0) (h2 : (2 : ℕ) • P = 0) :
    ∃ (C : VariableChange K) (a b : K),
      C.u = 1 ∧ C • W = model a b ∧ b ≠ 0 ∧ a ^ 2 - 4 * b ≠ 0 := by
  have hneg : P = -P := by
    rw [two_nsmul] at h2
    exact eq_neg_of_add_eq_zero_left h2
  cases P with
  | zero => exact (hP rfl).elim
  | some x y h =>
    have hy : y = W.negY x y := by simpa only [Point.neg_some, Point.some.injEq, true_and] using hneg
    let C := normalize W x y
    let a := W.a₂ + W.a₁ ^ 2 / 4 + 3 * x
    let b := W.a₄ + W.a₁ * W.a₃ / 2 + (2 * W.a₂ + W.a₁ ^ 2 / 2) * x + 3 * x ^ 2
    have heq : C • W = model a b := normalize_eq_model W x y h.1 hy
    have hell : (C • W).IsElliptic := inferInstance
    exact ⟨C, a, b, rfl, heq, (model_elliptic_iff a b).mp (heq ▸ hell)⟩

#print axioms normalize_eq_model
#print axioms exists_two_torsion_model

end BSDTwoTorsionModel
