import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic

namespace BSDQuadraticCharacter

open IntermediateField

variable {K : Type*} [Field K] [CharZero K]

local notation "L" => AlgebraicClosure K

/-- A quadratic character with closed kernel is represented by the action on a square root. -/
theorem exists_square_root_for_character (χ : Gal(L/K) →* Lˣ)
    (hχ : ∀ τ, χ τ = 1 ∨ χ τ = -1) (hclosed : IsClosed (χ.ker : Set (Gal(L/K)))) :
    ∃ d : K, d ≠ 0 ∧ ∃ α : L,
      α ^ 2 = algebraMap K L d ∧ ∀ τ : Gal(L/K), τ α = (χ τ : L) * α := by
  classical
  by_cases h : ∀ τ, χ τ = 1
  · exact ⟨1, one_ne_zero, 1, by simp, fun τ => by simp [h τ]⟩
  push Not at h
  obtain ⟨σ, hσ⟩ := h
  have hσneg := (hχ σ).resolve_left hσ
  let S : ClosedSubgroup (Gal(L/K)) := ⟨χ.ker, hclosed⟩
  let F := IntermediateField.fixedField S.toSubgroup
  have hF : F.fixingSubgroup = χ.ker := InfiniteGalois.fixingSubgroup_fixedField S
  have hs : σ ∉ F.fixingSubgroup := by
    rw [hF, MonoidHom.mem_ker]
    exact hσ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hs
  push Not at hs
  obtain ⟨x, hxF, hx⟩ := hs
  have fix (τ : Gal(L/K)) (hτ : χ τ = 1) : τ x = x :=
    (IntermediateField.mem_fixedField_iff χ.ker x).mp hxF τ hτ
  have move (τ : Gal(L/K)) (hτ : χ τ = -1) : τ x = σ x := by
    have hker : χ (σ⁻¹ * τ) = 1 := by rw [map_mul, map_inv, hσneg, hτ, inv_mul_cancel]
    simpa [AlgEquiv.mul_apply] using congrArg σ (fix (σ⁻¹ * τ) hker)
  let α := σ x - x
  have hα : α ≠ 0 := sub_ne_zero.mpr hx
  have hact (τ : Gal(L/K)) : τ α = (χ τ : L) * α := by
    rcases hχ τ with hplus | hminus
    · have e : (τ * σ) x = σ x := move (τ * σ) (by rw [map_mul, hplus, hσneg, one_mul])
      change τ (σ x) = σ x at e
      simp [α, map_sub, e, fix τ hplus, hplus]
    · have e : (τ * σ) x = x := fix (τ * σ) (by rw [map_mul, hminus, hσneg]; simp)
      change τ (σ x) = x at e
      simp [α, map_sub, e, move τ hminus, hminus]
  have hfixed (τ : Gal(L/K)) : τ (α ^ 2) = α ^ 2 := by
    rw [map_pow, hact, mul_pow]
    rcases hχ τ with hplus | hminus
    · simp [hplus]
    · simp [hminus]
  obtain ⟨d, hd⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (α ^ 2)).mpr hfixed
  have hd0 : d ≠ 0 := by
    intro e
    exact pow_ne_zero 2 hα (by simpa [e] using hd.symm)
  exact ⟨d, hd0, α, hd.symm, hact⟩

/-- Two nonzero square roots with the same Galois character differ by a base-field scalar. -/
theorem ratio_square_of_same_character (χ : Gal(L/K) →* Lˣ)
    {d e : K} {α β : L}
    (ha : α ^ 2 = algebraMap K L d) (hb : β ^ 2 = algebraMap K L e)
    (hα : ∀ σ : Gal(L/K), σ α = (χ σ : L) * α)
    (hβ : ∀ σ : Gal(L/K), σ β = (χ σ : L) * β) :
    ∃ t : K, t ^ 2 = d / e := by
  have hfixed (σ : Gal(L/K)) : σ (α / β) = α / β := by
    rw [map_div₀, hα, hβ]
    exact mul_div_mul_left _ _ (Units.ne_zero (χ σ))
  obtain ⟨t, ht⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (α / β)).mpr hfixed
  refine ⟨t, (algebraMap K L).injective ?_⟩
  rw [map_pow, map_div₀, ht, div_pow, ha, hb]

theorem character_trivial_iff_square (χ : Gal(L/K) →* Lˣ) {d : K} (hd : d ≠ 0) {α : L}
    (ha : α ^ 2 = algebraMap K L d)
    (hα : ∀ σ : Gal(L/K), σ α = (χ σ : L) * α) :
    (∀ σ, χ σ = 1) ↔ ∃ t : K, t ^ 2 = d := by
  constructor
  · intro h
    have hfixed (σ : Gal(L/K)) : σ α = α := by simp [hα, h]
    obtain ⟨t, ht⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) α).mpr hfixed
    refine ⟨t, (algebraMap K L).injective ?_⟩
    rw [map_pow, ht, ha]
  · rintro ⟨t, ht⟩ σ
    have hne : α ≠ 0 := by
      rintro rfl
      exact ((map_ne_zero (algebraMap K L)).mpr hd) (by simpa using ha.symm)
    have he : α ^ 2 = (algebraMap K L t) ^ 2 := by rw [ha, ← map_pow, ht]
    have hfix : σ α = α := by
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ he with h | h
      · rw [h, AlgEquiv.commutes]
      · rw [h, map_neg, AlgEquiv.commutes]
    apply Units.ext
    have hmul : (χ σ : L) * α = (1 : L) * α := by rw [← hα, hfix, one_mul]
    exact mul_right_cancel₀ hne hmul

#print axioms exists_square_root_for_character
#print axioms ratio_square_of_same_character
#print axioms character_trivial_iff_square

end BSDQuadraticCharacter
