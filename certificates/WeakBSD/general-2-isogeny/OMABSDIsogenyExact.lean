import OMABSDGeneralIsogeny

namespace BSDIsogenyExact

open WeierstrassCurve WeierstrassCurve.Affine BSDGeneralIsogeny BSDTwoTorsionModel

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def kernelPoint (a b : K) (hb : b ≠ 0) (hD : a ^ 2 - 4 * b ≠ 0) : (C a b).Point :=
  letI := (model_elliptic_iff a b).mpr ⟨hb, hD⟩
  .some 0 0 (ns (by ring))

theorem forward_eq_zero_iff (a b : K) (hb : b ≠ 0) (hD : a ^ 2 - 4 * b ≠ 0)
    (P : (C a b).Point) :
    forward a b hb hD P = 0 ↔ P = 0 ∨ P = kernelPoint a b hb hD := by
  cases P with
  | zero => simp [forward, ← Point.zero_def]
  | some x y h =>
    by_cases hx : x = 0
    · subst x
      have hy : y = 0 := by
        have he := (model_equation a b 0 y).mp h.1
        simpa using he
      subst y
      simp [forward, kernelPoint, ← Point.zero_def]
    · simp [forward, hx, kernelPoint, ← Point.zero_def]

private theorem solve_abscissa {a b u q : K} (hb : b ≠ 0)
    (hq : q ^ 2 = (u - a) ^ 2 - 4 * b) :
    let x := (u - a + q) / 2
    x ≠ 0 ∧ X a b x = u ∧ x - b / x = q := by
  let x := (u - a + q) / 2
  have hx_eq : x ^ 2 + (a - u) * x + b = 0 := by
    dsimp [x]
    linear_combination hq / 4
  have hx : x ≠ 0 := by
    intro h
    exact hb (by simpa [h] using hx_eq)
  have hX : X a b x = u := by
    unfold X
    field_simp [hx]
    linear_combination hx_eq
  refine ⟨hx, hX, ?_⟩
  have hq' : q = 2 * x + a - u := by
    dsimp [x]
    ring
  rw [hq', ← hX]
  unfold X
  ring

theorem forward_surjective [IsAlgClosed K] (a b : K) (hb : b ≠ 0) (hD : a ^ 2 - 4 * b ≠ 0) :
    Function.Surjective (forward a b hb hD) := by
  rintro (_ | ⟨u, v, hv⟩)
  · exact ⟨0, rfl⟩
  obtain ⟨q, hq⟩ := IsAlgClosed.exists_pow_nat_eq ((u - a) ^ 2 - 4 * b) zero_lt_two
  let x := (u - a + q) / 2
  obtain ⟨hx, hX, _⟩ := solve_abscissa hb hq
  change x ≠ 0 at hx
  change X a b x = u at hX
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x * (x ^ 2 + a * x + b)) zero_lt_two
  have he := forward_eqn hx hy
  rw [hX, ← (model_equation ..).mp hv.1] at he
  letI := (model_elliptic_iff a b).mpr ⟨hb, hD⟩
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ he with h | h
  · refine ⟨.some x y (ns hy), ?_⟩
    simp [forward, hx, hX, h]
  · have hneg : Y b x (-y) = v := by rw [show Y b x (-y) = -(Y b x y) by unfold Y; ring, h, neg_neg]
    refine ⟨.some x (-y) (ns (by simpa [neg_sq] using hy)), ?_⟩
    simp [forward, hx, hX, hneg]

theorem some_mem_range_forward_iff (a b : K) (hb : b ≠ 0) (hD : a ^ 2 - 4 * b ≠ 0)
    {u v : K} (hv : (C (-2 * a) (a ^ 2 - 4 * b)).Nonsingular u v) :
    (Point.some u v hv) ∈ Set.range (forward a b hb hD) ↔
      if u = 0 then (∃ q : K, q ^ 2 = a ^ 2 - 4 * b) else (∃ z : K, z ^ 2 = u) := by
  letI := (model_elliptic_iff a b).mpr ⟨hb, hD⟩
  have hve := (model_equation ..).mp hv.1
  constructor
  · intro h
    obtain ⟨P, hP⟩ := h
    cases P with
    | zero => contradiction
    | some x y hp =>
      by_cases hx : x = 0
      · simp [forward, hx] at hP
      have hs := (model_equation ..).mp hp.1
      have hx' := (show X a b x = u ∧ Y b x y = v by
        simpa only [forward, dif_neg hx, Point.some.injEq] using hP).1
      by_cases hu : u = 0
      · rw [if_pos hu]
        have h : x ^ 2 + a * x + b = 0 := by
          have hz : X a b x = 0 := hx'.trans hu
          unfold X at hz
          field_simp [hx] at hz
          linear_combination hz
        exact ⟨2 * x + a, by linear_combination 4 * h⟩
      · rw [if_neg hu]
        refine ⟨y / x, hx'.symm ▸ ?_⟩
        unfold X
        field_simp [hx]
        linear_combination hs
  · intro h
    by_cases hu : u = 0
    · subst u
      simp only [if_pos rfl] at h
      obtain ⟨q, hq⟩ := h
      have hv0 : v = 0 := by simpa using hve
      subst v
      let x := ((0 : K) - a + q) / 2
      obtain ⟨hx, hX, _⟩ := solve_abscissa (u := 0) hb (by simpa using hq)
      change x ≠ 0 at hx
      change X a b x = 0 at hX
      have hs : x ^ 2 + a * x + b = 0 := by
        unfold X at hX
        field_simp [hx] at hX
        linear_combination hX
      refine ⟨.some x 0 (ns (by simp [hs])), ?_⟩
      simp [forward, hx, hX, Y]
    · rw [if_neg hu] at h
      obtain ⟨z, hz⟩ := h
      have hz0 : z ≠ 0 := by
        rintro rfl
        exact hu (by simpa using hz.symm)
      let q := v / z
      have hq : q ^ 2 = (u - a) ^ 2 - 4 * b := by
        dsimp [q]
        field_simp [hz0]
        rw [hz]
        linear_combination hve
      let x := (u - a + q) / 2
      obtain ⟨hx, hX, hq'⟩ := solve_abscissa hb hq
      change x ≠ 0 at hx
      change X a b x = u at hX
      change x - b / x = q at hq'
      have hye : (z * x) ^ 2 = x * (x ^ 2 + a * x + b) := by
        calc
          _ = u * x ^ 2 := by rw [mul_pow, hz]
          _ = X a b x * x ^ 2 := by rw [hX]
          _ = _ := by unfold X; field_simp [hx] <;> ring
      have hY : Y b x (z * x) = v := by
        have hh : Y b x (z * x) = z * (x - b / x) := by
          unfold Y
          field_simp [hx] <;> ring
        rw [hh, hq']
        exact mul_div_cancel₀ v hz0
      refine ⟨.some x (z * x) (ns hye), ?_⟩
      simp [forward, hx, hX, hY]

#print axioms forward_eq_zero_iff
#print axioms forward_surjective
#print axioms some_mem_range_forward_iff

end BSDIsogenyExact
