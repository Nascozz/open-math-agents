import OMABSDTwoTorsionModel
import OMABSDIsogenyChord

/-! Secant compatibility of the forward 2-isogeny on y² = x(x²+ax+b). -/

namespace BSDGeneralIsogeny

variable {K : Type*} [Field K]

def X (a b x : K) : K := x + a + b / x

def Y (b x y : K) : K := y * (x ^ 2 - b) / x ^ 2

theorem transport_line {a b x y m c : K} (hx : x ≠ 0) (hc : c ≠ 0)
    (h : y ^ 2 = x * (x ^ 2 + a * x + b)) (hy : y = m * x + c) :
    Y b x y = (m - b / c) * X a b x + (c + b * m ^ 2 / c - a * m) := by
  unfold X Y
  calc
    _ = (m - b / c) * (x + a + b / x) + (c + b * m ^ 2 / c - a * m) +
        b * (x ^ 3 + a * x ^ 2 + b * x - y ^ 2) / (c * x ^ 2) := by
      rw [hy]
      field_simp
      ring
    _ = _ := by
      have hz : x ^ 3 + a * x ^ 2 + b * x - y ^ 2 = 0 := by rw [h]; ring
      rw [hz, mul_zero, zero_div, add_zero]

theorem secant_vieta {a b x z m c : K} (hxd : x ≠ z)
    (hx : (m * x + c) ^ 2 = x * (x ^ 2 + a * x + b))
    (hz : (m * z + c) ^ 2 = z * (z ^ 2 + a * z + b)) :
    let w := m ^ 2 - a - x - z
    x * z * w = c ^ 2 ∧ x * z + (x + z) * w = b - 2 * m * c := by
  dsimp only
  have hh : x * z + (x + z) * (m ^ 2 - a - x - z) - b + 2 * m * c = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hxd)
    rw [mul_zero]
    linear_combination hx - hz
  constructor
  · linear_combination -hx + x * hh
  · linear_combination hh

theorem image_roots_sum {a b x z w m c : K}
    (hx : x ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0) (hc : c ≠ 0)
    (h₁ : x + z + w = m ^ 2 - a) (h₂ : x * z + (x + z) * w = b - 2 * m * c)
    (h₃ : x * z * w = c ^ 2) :
    X a b x + X a b z + X a b w = (m - b / c) ^ 2 + 2 * a := by
  have hf : b / x + b / z + b / w = b * (x * z + (x + z) * w) / (x * z * w) := by
    field_simp
    ring
  unfold X
  calc
    _ = (x + z + w) + 3 * a + (b / x + b / z + b / w) := by ring
    _ = m ^ 2 - a + 3 * a + b * (b - 2 * m * c) / c ^ 2 := by rw [h₁, hf, h₂, h₃]
    _ = _ := by field_simp; ring

theorem secant_add_coordinates {a b x y z t : K} (hx : x ≠ 0) (hz : z ≠ 0)
    (hd : x ≠ z) (hD : X a b x ≠ X a b z)
    (h₁ : y ^ 2 = x * (x ^ 2 + a * x + b)) (h₂ : t ^ 2 = z * (z ^ 2 + a * z + b)) :
    let m := (t - y) / (z - x)
    let w := m ^ 2 - a - x - z
    let M := (Y b z t - Y b x y) / (X a b z - X a b x)
    let W := M ^ 2 + 2 * a - X a b x - X a b z
    w ≠ 0 ∧ X a b w = W ∧ Y b w (m * (x - w) - y) = M * (X a b x - W) - Y b x y := by
  dsimp only
  set m := (t - y) / (z - x)
  let c := y - m * x
  set w := m ^ 2 - a - x - z
  set M := (Y b z t - Y b x y) / (X a b z - X a b x)
  set W := M ^ 2 + 2 * a - X a b x - X a b z
  have hy : y = m * x + c := by dsimp [c]; ring
  have ht : t = m * z + c := by
    have h := div_mul_cancel₀ (t - y) (sub_ne_zero.mpr hd.symm)
    change m * (z - x) = t - y at h
    dsimp [c]
    linear_combination -h
  have h₁' := h₁
  have h₂' := h₂
  rw [hy] at h₁'
  rw [ht] at h₂'
  obtain ⟨hp, hs⟩ := secant_vieta hd h₁' h₂'
  change x * z * w = c ^ 2 at hp
  change x * z + (x + z) * w = b - 2 * m * c at hs
  have hc : c ≠ 0 := by
    intro hn
    have hw : w = 0 := by
      have h := hp
      rw [hn, zero_pow (by decide)] at h
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hx hz)
    have hb : b = x * z := by simpa [hn, hw] using hs.symm
    apply hD
    unfold X
    rw [hb]
    field_simp
    ring
  have hw : w ≠ 0 := fun h => by
    rw [h, mul_zero] at hp
    exact (pow_ne_zero 2 hc) hp.symm
  have hsum : x + z + w = m ^ 2 - a := by dsimp [w]; ring
  have h3 : (m * w + c) ^ 2 = w * (w ^ 2 + a * w + b) := by
    linear_combination -w ^ 2 * hsum + w * hs - hp
  have hY₁ := transport_line hx hc h₁ hy
  have hY₂ := transport_line hz hc h₂ ht
  have hY₃ := transport_line hw hc h3 rfl
  have hM : M = m - b / c := by
    dsimp [M]
    apply (div_eq_iff (sub_ne_zero.mpr hD.symm)).mpr
    rw [hY₁, hY₂]
    ring
  have hW : X a b w = W := by
    dsimp [W]
    rw [hM]
    linear_combination image_roots_sum hx hz hw hc hsum hs hp
  refine ⟨hw, hW, ?_⟩
  have he : m * (x - w) - y = -(m * w + c) := by linear_combination -hy
  rw [← hW, hM, he, hY₁]
  calc
    Y b w (-(m * w + c)) = -Y b w (m * w + c) := by unfold Y; ring
    _ = _ := by rw [hY₃]; ring

open WeierstrassCurve WeierstrassCurve.Affine BSDTwoTorsionModel

abbrev C (a b : K) := model a b

theorem target_nonsingular [CharZero K] {a b : K}
    (hb : b ≠ 0) (hD : a ^ 2 - 4 * b ≠ 0) :
    (C (-2 * a) (a ^ 2 - 4 * b)).IsElliptic := by
  apply (model_elliptic_iff ..).mpr
  refine ⟨hD, ?_⟩
  rw [show (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = 16 * b by ring]
  exact mul_ne_zero (by norm_num) hb

theorem ns {a b x y : K} [W : (C a b).IsElliptic]
    (he : y ^ 2 = x * (x ^ 2 + a * x + b)) : (C a b).Nonsingular x y :=
  ((C a b).equation_iff_nonsingular_of_Δ_ne_zero (isUnit_Δ _).ne_zero).mp
    ((model_equation a b x y).mpr he)

theorem forward_eqn {a b x y : K} (hx : x ≠ 0) (h : y ^ 2 = x * (x ^ 2 + a * x + b)) :
    (Y b x y) ^ 2 = X a b x * ((X a b x) ^ 2 + (-2 * a) * X a b x + (a ^ 2 - 4 * b)) := by
  have he : (Y b x y) ^ 2 - X a b x * ((X a b x) ^ 2 + (-2 * a) * X a b x + (a ^ 2 - 4 * b)) =
      (y ^ 2 - x * (x ^ 2 + a * x + b)) * (x ^ 2 - b) ^ 2 / x ^ 4 := by
    unfold X Y
    field_simp
    ring
  rw [h, sub_self, zero_mul, zero_div, sub_eq_zero] at he
  exact he

def forward [CharZero K] [DecidableEq K] (a b : K)
    (hb : b ≠ 0) (hD : a ^ 2 - 4 * b ≠ 0) :
    (C a b).Point → (C (-2 * a) (a ^ 2 - 4 * b)).Point
  | .zero => .zero
  | .some x y h => if hx : x = 0 then .zero else
    letI := target_nonsingular hb hD
    .some (X a b x) (Y b x y) (ns (forward_eqn hx ((model_equation a b x y).mp h.1)))

theorem sec_slope [DecidableEq K] {a b x y z t : K} (hd : x ≠ z) :
    (C a b).slope x z y t = (t - y) / (z - x) := by
  rw [slope_of_X_ne hd]
  field_simp [sub_ne_zero.mpr hd, sub_ne_zero.mpr hd.symm]
  ring

theorem C_addX (a b x z m : K) : (C a b).addX x z m = m ^ 2 - a - x - z := by
  simp [model]

theorem C_addY (a b x z y m : K) :
    (C a b).addY x z y m = m * (x - (m ^ 2 - a - x - z)) - y := by
  simp [addY, negAddY, negY, model]
  ring

variable [CharZero K] [DecidableEq K]

theorem forward_add_secant {a b x y z t : K} (hb : b ≠ 0) (hΔ : a ^ 2 - 4 * b ≠ 0)
    {hp : (C a b).Nonsingular x y} {hq : (C a b).Nonsingular z t}
    (hx : x ≠ 0) (hz : z ≠ 0) (hd : x ≠ z) (hD : X a b x ≠ X a b z) :
    forward a b hb hΔ (Point.some x y hp + Point.some z t hq) =
      forward a b hb hΔ (Point.some x y hp) + forward a b hb hΔ (Point.some z t hq) := by
  obtain ⟨hw, hX, hY⟩ := secant_add_coordinates hx hz hd hD
    ((model_equation a b x y).mp hp.1) ((model_equation a b z t).mp hq.1)
  simp only [Point.add_of_X_ne hd, sec_slope hd, C_addX, C_addY]
  simp only [forward, dif_neg hx, dif_neg hz, dif_neg hw]
  simp only [Point.add_of_X_ne hD, sec_slope hD, C_addX, C_addY, Point.some.injEq]
  simpa only [neg_mul, sub_neg_eq_add] using And.intro hX hY

theorem forward_add_torsion {a b x y : K} (hb : b ≠ 0) (hΔ : a ^ 2 - 4 * b ≠ 0)
    {hT : (C a b).Nonsingular 0 0} {hP : (C a b).Nonsingular x y} (hx : x ≠ 0) :
    forward a b hb hΔ (Point.some 0 0 hT + Point.some x y hP) = forward a b hb hΔ (Point.some x y hP) := by
  have he := (model_equation a b x y).mp hP.1
  have hX : (y / x) ^ 2 - a - x = b / x := by
    field_simp
    linear_combination he
  simp only [Point.add_of_X_ne hx.symm, sec_slope hx.symm, C_addX, C_addY, sub_zero, hX]
  simp only [forward, dif_neg hx, dif_neg (div_ne_zero hb hx), Point.some.injEq]
  unfold X Y
  constructor <;> field_simp <;> ring

omit [CharZero K] [DecidableEq K] in
def coords {a b : K} : (C a b).Point → Option (K × K)
  | .zero => none
  | .some x y _ => some (x, y)

omit [CharZero K] [DecidableEq K] in
theorem coords_injective {a b : K} : Function.Injective (coords (a := a) (b := b)) := by
  intro P Q h
  cases P <;> cases Q <;> simp_all [coords]

omit [CharZero K] [DecidableEq K] in
def vertical (a b x : K) : Set (C a b).Point :=
  {P | ∃ y : K, ∃ h : (C a b).Nonsingular x y, P = .some x y h}

omit [CharZero K] [DecidableEq K] in
theorem finite_vertical (a b x : K) : (vertical a b x).Finite := by
  by_cases h : ∃ y : K, y ^ 2 = x * (x ^ 2 + a * x + b)
  · obtain ⟨y, hy⟩ := h
    have hf : ({some (x, y), some (x, -y)} : Set (Option (K × K))).Finite := by simp
    apply (hf.preimage coords_injective.injOn).subset
    rintro P ⟨z, hz, rfl⟩
    simp only [Set.mem_preimage, coords, Set.mem_insert_iff, Set.mem_singleton_iff,
      Option.some.injEq, Prod.mk.injEq, true_and]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (((model_equation a b x z).mp hz.1).trans hy.symm)
  · exact Set.finite_empty.subset (fun _ ⟨y, hy, _⟩ => h ⟨y, (model_equation a b x y).mp hy.1⟩)

omit [CharZero K] [DecidableEq K] in
theorem mul_eq_of_X_eq {a b x z : K} (hx : x ≠ 0) (hz : z ≠ 0) (hd : x ≠ z)
    (h : X a b x = X a b z) : x * z = b := by
  unfold X at h
  field_simp at h
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (sub_ne_zero.mpr hd)
  rw [mul_zero]
  linear_combination h

theorem forward_add_of_infinite {a b : K} (hb : b ≠ 0) (hΔ : a ^ 2 - 4 * b ≠ 0) [Infinite (C a b).Point]
    (P Q : (C a b).Point) : forward a b hb hΔ (P + Q) = forward a b hb hΔ P + forward a b hb hΔ Q := by
  apply BSDIsogenyChord.add_of_finite_exceptions
  intro A
  cases A with
  | zero => simp [forward, ← Point.zero_def]
  | some x y h =>
    apply ((((Set.finite_singleton (0 : (C a b).Point)).union (finite_vertical a b 0)).union
      (finite_vertical a b x)).union (finite_vertical a b (b / x))).subset
    intro B hB
    by_contra! hOutside
    rcases B with _ | ⟨z, t, ht⟩
    · exact hOutside (Or.inl (Or.inl (Or.inl rfl)))
    have hz : z ≠ 0 := fun hz => hOutside (Or.inl (Or.inl (Or.inr ⟨t, hz ▸ ht, by cases hz; rfl⟩)))
    by_cases hx : x = 0
    · subst x
      have e := (model_equation a b 0 y).mp h.1
      rw [zero_mul] at e
      have hy : y = 0 := by
        by_contra hn
        exact (pow_ne_zero 2 hn) e
      subst y
      exact hB (by simpa [forward, ← Point.zero_def] using forward_add_torsion hb hΔ (hT := h) (hP := ht) hz)
    have hd : x ≠ z := fun e => hOutside (Or.inl (Or.inr ⟨t, e.symm ▸ ht, by cases e; rfl⟩))
    have hD : X a b x ≠ X a b z := fun e => by
      have hz' : z = b / x := (eq_div_iff hx).mpr (by rw [mul_comm]; exact mul_eq_of_X_eq hx hz hd e)
      exact hOutside (Or.inr ⟨t, hz' ▸ ht, by cases hz'; rfl⟩)
    exact hB (forward_add_secant hb hΔ hx hz hd hD)

omit [DecidableEq K] in
theorem infinite_points [IsAlgClosed K] {a b : K} (hb : b ≠ 0) (hΔ : a ^ 2 - 4 * b ≠ 0) : Infinite (C a b).Point := by
  classical
  letI := (model_elliptic_iff a b).2 ⟨hb, hΔ⟩
  let e (x : K) := IsAlgClosed.exists_pow_nat_eq (x * (x ^ 2 + a * x + b)) (n := 2) (by decide)
  let f (x : K) : (C a b).Point := .some x (e x).choose (ns (e x).choose_spec)
  have hf : Function.Injective f := by
    intro x z h
    have hh := congrArg coords h
    change some (x, (e x).choose) = some (z, (e z).choose) at hh
    exact congrArg Prod.fst (Option.some.inj hh)
  exact Infinite.of_injective f hf

noncomputable def forwardHom [IsAlgClosed K] {a b : K} (hb : b ≠ 0) (hΔ : a ^ 2 - 4 * b ≠ 0) : (C a b).Point →+ (C (-2 * a) (a ^ 2 - 4 * b)).Point where
  toFun := forward a b hb hΔ
  map_zero' := rfl
  map_add' := letI := infinite_points hb hΔ; forward_add_of_infinite hb hΔ

#print axioms forwardHom

end BSDGeneralIsogeny
