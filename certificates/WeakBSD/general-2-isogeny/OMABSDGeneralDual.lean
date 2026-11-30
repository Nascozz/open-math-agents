import OMABSDGeneralIsogenyBaseChange

namespace BSDGeneralDualAdditivity

open WeierstrassCurve WeierstrassCurve.Affine BSDGeneralIsogeny BSDGeneralIsogenyBaseChange BSDTwoTorsionModel

open BSDIsogenyBaseChange (xy xy_injective transport xy_transport)

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def scalePoint (a b : K) (hb : b ≠ 0) (hΔ : a ^ 2 - 4 * b ≠ 0) : (C (4 * a) (16 * b)).Point → (C a b).Point
  | .zero => .zero
  | .some x y hs =>
    letI := (model_elliptic_iff a b).2 ⟨hb, hΔ⟩
    .some (x / 4) (y / 8) (ns (by
      have h := (model_equation _ _ x y).mp hs.1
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

private theorem slope_scale (a b x z y t : K) :
    (C a b).slope (x / 4) (z / 4) (y / 8) (t / 8) =
      (C (4 * a) (16 * b)).slope x z y t / 2 := by
  simp only [slope, C, model, div4_eq, negY, zero_mul, sub_zero, div8_eq_neg, mul_zero, add_zero]
  split
  · split
    · ring
    · have hden : y / 8 - -(y / 8) = (y - -y) / 8 := by ring
      rw [hden]
      have hnum : 3 * (x / 4) ^ 2 + 2 * a * (x / 4) + b = (3 * x ^ 2 + 2 * (4 * a) * x + 16 * b) / 16 := by ring
      rw [hnum]
      ring
  · rename_i h
    rw [show y / 8 - t / 8 = (y - t) / 8 by ring,
      show x / 4 - z / 4 = (x - z) / 4 by ring]
    field_simp [sub_ne_zero.mpr h]
    <;> ring

theorem scale_add (a b : K) (hb : b ≠ 0) (hΔ : a ^ 2 - 4 * b ≠ 0) (P Q : (C (4 * a) (16 * b)).Point) :
    scalePoint a b hb hΔ (P + Q) = scalePoint a b hb hΔ P + scalePoint a b hb hΔ Q := by
  cases P with
  | zero =>
    change scalePoint a b hb hΔ (0 + Q) = 0 + scalePoint a b hb hΔ Q
    rw [zero_add, zero_add]
  | some x y h =>
    cases Q with
    | zero =>
      change scalePoint a b hb hΔ (.some x y h + 0) = scalePoint a b hb hΔ (.some x y h) + 0
      rw [add_zero, add_zero]
    | some z t k =>
      change scalePoint a b hb hΔ (Point.some x y h + Point.some z t k) =
        scalePoint a b hb hΔ (.some x y h) + scalePoint a b hb hΔ (.some z t k)
      have hs : (x / 4 = z / 4 ∧ y / 8 = (C a b).negY (z / 4) (t / 8)) ↔
          x = z ∧ y = (C (4 * a) (16 * b)).negY z t := by
        simp only [negY, C, model, zero_mul, sub_zero, div4_eq, div8_eq_neg]
      by_cases ht : x = z ∧ y = (C (4 * a) (16 * b)).negY z t
      · rw [Point.add_of_Y_eq ht.1 ht.2]
        simp only [scalePoint]
        exact (Point.add_of_Y_eq (hs.mpr ht).1 (hs.mpr ht).2).symm
      · have ht' := fun e => ht (hs.mp e)
        rw [Point.add_some ht]
        simp only [scalePoint, Point.add_some ht', slope_scale, C_addX, C_addY,
          Point.some.injEq]
        constructor <;> ring

private theorem dual_target (a b : K) :
    C (-2 * (-2 * a)) ((-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b)) = C (4 * a) (16 * b) := by
  congr 1 <;> ring

private theorem dual_discr (a b : K) (hb : b ≠ 0) :
    (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := by
  rw [show (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = 16 * b by ring]
  exact mul_ne_zero (by norm_num) hb

def dual (a b : K) (hb : b ≠ 0) (hΔ : a ^ 2 - 4 * b ≠ 0)
    (P : (C (-2 * a) (a ^ 2 - 4 * b)).Point) : (C a b).Point :=
  scalePoint a b hb hΔ (transport (dual_target a b)
    (forward (-2 * a) (a ^ 2 - 4 * b) hΔ (dual_discr a b hb) P))

@[simp] theorem dual_zero (a b : K) (hb : b ≠ 0) (hΔ : a ^ 2 - 4 * b ≠ 0) :
    dual a b hb hΔ 0 = 0 := by
  unfold dual
  rw [show forward (-2 * a) (a ^ 2 - 4 * b) hΔ (dual_discr a b hb) 0 = 0 from rfl,
    map_zero]
  rfl

theorem dual_add (a b : K) (hb : b ≠ 0) (hΔ : a ^ 2 - 4 * b ≠ 0)
    (P Q : (C (-2 * a) (a ^ 2 - 4 * b)).Point) :
    dual a b hb hΔ (P + Q) = dual a b hb hΔ P + dual a b hb hΔ Q := by
  unfold dual
  rw [BSDGeneralIsogenyBaseChange.forward_add, map_add, scale_add]

theorem xy_scale (a b : K) (hb : b ≠ 0) (hΔ : a ^ 2 - 4 * b ≠ 0) (P : (C (4 * a) (16 * b)).Point) :
    xy (scalePoint a b hb hΔ P) = (xy P).map (fun p => (p.1 / 4, p.2 / 8)) := by
  cases P <;> rfl

theorem xy_dual (a b : K) (hb : b ≠ 0) (hΔ : a ^ 2 - 4 * b ≠ 0) (P : (C (-2 * a) (a ^ 2 - 4 * b)).Point) :
    xy (dual a b hb hΔ P) = (xy P).bind (fun p =>
      if p.1 = 0 then none else some (X (-2 * a) (a ^ 2 - 4 * b) p.1 / 4, Y (a ^ 2 - 4 * b) p.1 p.2 / 8)) := by
  unfold dual
  rw [xy_scale, xy_transport]
  cases P with
  | zero => rfl
  | some x y h =>
    by_cases hx : x = 0 <;> simp [xy, forward, hx]

theorem dual_gal {L : Type*} [Field L] [CharZero L] [DecidableEq L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (a b : K) (hb : b ≠ 0) (hΔ : a ^ 2 - 4 * b ≠ 0) (P : (C (-2 * algebraMap K L a) ((algebraMap K L a) ^ 2 - 4 * algebraMap K L b)).Point) :
    let D := dual (algebraMap K L a) (algebraMap K L b)
      ((map_ne_zero (algebraMap K L)).mpr hb)
      (by simpa only [map_sub, map_pow, map_mul, map_ofNat] using
        (map_ne_zero (algebraMap K L)).mpr hΔ)
    gal σ a b (D P) = D (galTarget σ a b P) := by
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

#print axioms scale_add
#print axioms dual_add
#print axioms dual_gal

end BSDGeneralDualAdditivity
