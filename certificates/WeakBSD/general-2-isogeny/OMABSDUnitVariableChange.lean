import OMABSDIsogenyBaseChange

namespace BSDUnitVariableChange

open WeierstrassCurve WeierstrassCurve.Affine
open BSDIsogenyBaseChange (xy xy_injective transport xy_transport)

variable {K : Type*} [Field K]

abbrev changeOf (W : WeierstrassCurve.Affine K) (r s t : K) :
    WeierstrassCurve.Affine K := VariableChange.mk 1 r s t • W

theorem equation (W : WeierstrassCurve.Affine K) (r s t x y : K) :
    (changeOf W r s t).Equation x y ↔ W.Equation (x + r) (y + s * x + t) := by
  simp only [equation_iff', changeOf, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, inv_one, Units.val_one, one_pow, one_mul]
  constructor <;> intro h <;> linear_combination h

theorem negY (W : WeierstrassCurve.Affine K) (r s t x y : K) :
    W.negY (x + r) (y + s * x + t) = (changeOf W r s t).negY x y + s * x + t := by
  simp only [Affine.negY, changeOf, variableChange_a₁, variableChange_a₃,
    inv_one, Units.val_one, one_pow, one_mul]
  ring

variable [DecidableEq K]

private theorem vertical (W : WeierstrassCurve.Affine K) (r s t x z y v : K) :
    (x + r = z + r ∧ y + s * x + t = W.negY (z + r) (v + s * z + t)) ↔
      (x = z ∧ y = (changeOf W r s t).negY z v) := by
  rw [add_left_inj, negY]
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, by linear_combination h⟩
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, by linear_combination h⟩

private theorem slope (W : WeierstrassCurve.Affine K) (r s t x z y v : K)
    (h : ¬ (x = z ∧ y = (changeOf W r s t).negY z v))
    (he : x = z → v = y) :
    W.slope (x + r) (z + r) (y + s * x + t) (v + s * z + t) =
      (changeOf W r s t).slope x z y v + s := by
  by_cases hXZ : x = z
  · subst z
    have hv := he rfl
    subst v
    have hy : y ≠ (changeOf W r s t).negY x y := fun hy => h ⟨rfl, hy⟩
    have hy' : y + s * x + t ≠ W.negY (x + r) (y + s * x + t) := by
      rw [negY]
      intro hv
      apply hy
      linear_combination hv
    simp only [Affine.slope, if_pos rfl, if_true, if_neg hy, if_neg hy']
    have hden : y + s * x + t - W.negY (x + r) (y + s * x + t) =
        y - (changeOf W r s t).negY x y := by rw [negY]; ring
    rw [hden]
    field_simp [sub_ne_zero.mpr hy]
    simp only [Affine.negY, changeOf, variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, inv_one, Units.val_one, one_pow, one_mul]
    ring
  · have hXZ' : x + r ≠ z + r := fun e => hXZ (add_right_cancel e)
    rw [Affine.slope_of_X_ne hXZ, Affine.slope_of_X_ne hXZ']
    rw [show x + r - (z + r) = x - z by ring]
    field_simp [sub_ne_zero.mpr hXZ]
    ring

private theorem addX (W : WeierstrassCurve.Affine K) (r s t x z m : K) :
    W.addX (x + r) (z + r) (m + s) = (changeOf W r s t).addX x z m + r := by
  simp only [Affine.addX, changeOf, variableChange_a₁, variableChange_a₂,
    inv_one, Units.val_one, one_pow, one_mul]
  ring

private theorem addY (W : WeierstrassCurve.Affine K) (r s t x z y m : K) :
    W.addY (x + r) (z + r) (y + s * x + t) (m + s) =
      (changeOf W r s t).addY x z y m + s * (changeOf W r s t).addX x z m + t := by
  simp only [Affine.addY, Affine.negAddY]
  rw [addX W r s t x z m]
  rw [show (m + s) * ((changeOf W r s t).addX x z m + r - (x + r)) + (y + s * x + t) =
    m * ((changeOf W r s t).addX x z m - x) + y + s * (changeOf W r s t).addX x z m + t by ring]
  rw [negY]

private theorem y_eq_of_x_eq {W : WeierstrassCurve.Affine K} {x y v : K}
    (hy : W.Equation x y) (hv : W.Equation x v) (hn : y ≠ W.negY x v) :
    v = y := by
  rw [equation_iff'] at hy hv
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
  rw [mul_zero]
  simp only [Affine.negY]
  linear_combination hv - hy

noncomputable def ofChanged (W : WeierstrassCurve.Affine K) [W.IsElliptic] (r s t : K) :
    (changeOf W r s t).Point →+ W.Point where
  toFun
    | .zero => .zero
    | .some x y h => .some (x + r) (y + s * x + t)
      (equation_iff_nonsingular.mp ((equation W r s t x y).mp h.1))
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x, y, hx⟩) (_ | ⟨z, v, hz⟩)
    any_goals rfl
    by_cases hZ : x = z ∧ y = (changeOf W r s t).negY z v
    · have hZ' := (vertical W r s t x z y v).mpr hZ
      rw [Point.add_of_Y_eq hZ.1 hZ.2]
      exact (Point.add_of_Y_eq hZ'.1 hZ'.2).symm
    · rw [Point.add_some hZ]
      have hZ' := fun h => hZ ((vertical W r s t x z y v).mp h)
      have he : x = z → v = y := by
        rintro rfl
        exact y_eq_of_x_eq hx.1 hz.1 fun hn => hZ ⟨rfl, hn⟩
      simp only [Point.add_some hZ', Point.some.injEq]
      rw [slope W r s t x z y v hZ he]
      rw [addX W r s t x z _, addY]
      exact ⟨rfl, rfl⟩

theorem xy_ofChanged (W : WeierstrassCurve.Affine K) [W.IsElliptic] (r s t : K)
    (P : (changeOf W r s t).Point) :
    xy (ofChanged W r s t P) = (xy P).map (fun p => (p.1 + r, p.2 + s * p.1 + t)) := by
  cases P <;> rfl

theorem ofChanged_bijective (W : WeierstrassCurve.Affine K) [W.IsElliptic] (r s t : K) :
    Function.Bijective (ofChanged W r s t) := by
  constructor
  · intro P Q h
    apply xy_injective
    have hc := congrArg xy h
    rw [xy_ofChanged, xy_ofChanged] at hc
    exact Option.map_injective (fun p q hpq => by
      have he := congrArg Prod.fst hpq
      have hX : p.1 = q.1 := add_right_cancel he
      have hY := congrArg Prod.snd hpq
      simp only at hY
      rw [hX] at hY
      exact Prod.ext hX (add_right_cancel (add_right_cancel hY))) hc
  · intro P
    cases P with
    | zero => exact ⟨0, rfl⟩
    | some x y h =>
      let X := x - r
      let Y := y - s * X - t
      have hX : X + r = x := by dsimp [X]; ring
      have hY : Y + s * X + t = y := by dsimp [Y]; ring
      have h' : (changeOf W r s t).Nonsingular X Y := by
        apply equation_iff_nonsingular.mp
        rw [equation, hX, hY]
        exact h.1
      refine ⟨.some X Y h', ?_⟩
      apply xy_injective
      rw [xy_ofChanged]
      change some (X + r, Y + s * X + t) = some (x, y)
      rw [hX, hY]

noncomputable def changeEquiv (W : WeierstrassCurve.Affine K) [W.IsElliptic] (r s t : K) :
    (changeOf W r s t).Point ≃+ W.Point :=
  AddEquiv.ofBijective (ofChanged W r s t) (ofChanged_bijective W r s t)

#print axioms changeEquiv

end BSDUnitVariableChange
