import OMABSDIsogenyBaseChange

namespace BSDDualAdditivity

open WeierstrassCurve WeierstrassCurve.Affine BSDIsogenyChord BSDIsogenyBaseChange

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def scalePoint (b : K) (hb : b ≠ 0) : (C (16 * b)).Point → (C b).Point
  | .zero => .zero
  | .some x y hs => .some (x / 4) (y / 8) (ns hb (by
      have h := (eqn _ x y).mp hs.1
      field_simp
      linear_combination 64 * h))

private theorem div4_eq {x z : K} : x / 4 = z / 4 ↔ x = z := by
  constructor
  · intro h
    field_simp at h
    exact h
  · rintro rfl
    rfl

private theorem div8_eq_neg {y t : K} : y / 8 = -(t / 8) ↔ y = -t := by
  constructor
  · intro h
    field_simp at h
    exact h
  · rintro rfl
    ring

private theorem slope_scale (b x z y t : K) :
    (C b).slope (x / 4) (z / 4) (y / 8) (t / 8) =
      (C (16 * b)).slope x z y t / 2 := by
  simp only [slope, div4_eq, negY, zero_mul, sub_zero, div8_eq_neg, mul_zero, add_zero]
  split
  · split
    · ring
    · have hden : y / 8 - -(y / 8) = (y - -y) / 8 := by ring
      rw [hden]
      have hnum : 3 * (x / 4) ^ 2 + b = (3 * x ^ 2 + 16 * b) / 16 := by ring
      rw [hnum]
      ring
  · rename_i h
    rw [show y / 8 - t / 8 = (y - t) / 8 by ring,
      show x / 4 - z / 4 = (x - z) / 4 by ring]
    field_simp [sub_ne_zero.mpr h]
    <;> ring

theorem scale_add (b : K) (hb : b ≠ 0) (P Q : (C (16 * b)).Point) :
    scalePoint b hb (P + Q) = scalePoint b hb P + scalePoint b hb Q := by
  cases P with
  | zero =>
    change scalePoint b hb (0 + Q) = 0 + scalePoint b hb Q
    rw [zero_add, zero_add]
  | some x y h =>
    cases Q with
    | zero =>
      change scalePoint b hb (.some x y h + 0) = scalePoint b hb (.some x y h) + 0
      rw [add_zero, add_zero]
    | some z t k =>
      change scalePoint b hb (Point.some x y h + Point.some z t k) =
        scalePoint b hb (.some x y h) + scalePoint b hb (.some z t k)
      have hs : (x / 4 = z / 4 ∧ y / 8 = (C b).negY (z / 4) (t / 8)) ↔
          x = z ∧ y = (C (16 * b)).negY z t := by
        simp only [negY, zero_mul, sub_zero, div4_eq, div8_eq_neg]
      by_cases ht : x = z ∧ y = (C (16 * b)).negY z t
      · rw [Point.add_of_Y_eq ht.1 ht.2]
        simp only [scalePoint]
        exact (Point.add_of_Y_eq (hs.mpr ht).1 (hs.mpr ht).2).symm
      · have ht' := fun e => ht (hs.mp e)
        rw [Point.add_some ht]
        simp only [scalePoint, Point.add_some ht', slope_scale, C_addX, C_addY,
          Point.some.injEq]
        constructor <;> ring

private theorem dual_target (b : K) : -4 * (-4 * b) = 16 * b := by ring

def dual (b : K) (hb : b ≠ 0) (P : (C (-4 * b)).Point) : (C b).Point :=
  scalePoint b hb (transport (congrArg C (dual_target b))
    (forward (-4 * b) (mul_ne_zero (by norm_num) hb) P))

@[simp] theorem dual_zero (b : K) (hb : b ≠ 0) : dual b hb 0 = 0 := by
  unfold dual
  rw [show forward (-4 * b) (mul_ne_zero (by norm_num) hb) 0 = 0 from rfl, map_zero]
  rfl

theorem dual_add (b : K) (hb : b ≠ 0)
    (P Q : (C (-4 * b)).Point) : dual b hb (P + Q) = dual b hb P + dual b hb Q := by
  unfold dual
  rw [BSDIsogenyBaseChange.forward_add, map_add, scale_add]

theorem xy_scale (b : K) (hb : b ≠ 0) (P : (C (16 * b)).Point) :
    xy (scalePoint b hb P) = (xy P).map (fun p => (p.1 / 4, p.2 / 8)) := by
  cases P <;> rfl

theorem xy_dual (b : K) (hb : b ≠ 0) (P : (C (-4 * b)).Point) :
    xy (dual b hb P) = (xy P).bind (fun p =>
      if p.1 = 0 then none else some (X (-4 * b) p.1 / 4, Y (-4 * b) p.1 p.2 / 8)) := by
  unfold dual
  rw [xy_scale, xy_transport]
  cases P with
  | zero => rfl
  | some x y h =>
    by_cases hx : x = 0 <;> simp [xy, forward, hx]

theorem dual_gal {L : Type*} [Field L] [CharZero L] [DecidableEq L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (b : K) (hb : b ≠ 0) (P : (C (-4 * algebraMap K L b)).Point) :
    let D := dual (algebraMap K L b) ((map_ne_zero (algebraMap K L)).mpr hb)
    gal σ b (D P) = D (galTarget σ b P) := by
  dsimp only
  apply xy_injective
  rw [xy_gal, xy_dual, xy_dual, xy_galTarget]
  cases hxy : xy P with
  | none => rfl
  | some p =>
    rcases p with ⟨x, y⟩
    by_cases hx : x = 0
    · simp [hx]
    · simp [hx, (map_ne_zero σ).mpr hx, X, Y, map_div₀, map_ofNat, AlgEquiv.commutes]

theorem dual_matches_scaled_coordinates {b x y : K}
    (hx : x ≠ 0) (h : y ^ 2 = x * (x ^ 2 + (-4 * b))) :
    (X (-4 * b) x / 4, Y (-4 * b) x y / 8) =
      ((y / (2 * x)) ^ 2, y * (x ^ 2 + 4 * b) / (8 * x ^ 2)) := by
  unfold X Y
  congr 1
  · field_simp [hx]
    linear_combination -4 * h
  · field_simp [hx]
    ring

#print axioms scale_add
#print axioms dual_add
#print axioms dual_gal
#print axioms dual_matches_scaled_coordinates

end BSDDualAdditivity
