import OMABSDQuadraticCharacter

namespace BSDDiscreteQuadraticSign

open scoped Topology Classical

variable {K A : Type*} [Field K] [CharZero K] [AddCommGroup A]
  [TopologicalSpace A] [DiscreteTopology A]

local notation "L" => AlgebraicClosure K
local notation "G" => Gal(L/K)

/-- Encode an additive character into a group with a single nonzero element as a sign. -/
noncomputable def sign (c : C(G, A))
    (hc : ∀ x y, c (x * y) = c x + c y)
    (hsame : ∀ (x y : A), x ≠ 0 → y ≠ 0 → x = y)
    (htwo : ∀ x : A, x + x = 0) : G →* Lˣ := by
  classical
  refine {
    toFun := fun x => if c x = 0 then 1 else -1
    map_one' := ?_
    map_mul' := ?_
  }
  · have h0 : c 1 = 0 := by simpa only [one_mul, htwo] using hc 1 1
    simp [h0]
  · intro x y
    have h := hc x y
    by_cases hx : c x = 0
    · simp [h, hx]
    by_cases hy : c y = 0
    · simp [h, hx, hy]
    have hz : c (x * y) = 0 := by rw [h, hsame (c x) (c y) hx hy, htwo]
    simp [hx, hy, hz]

theorem sign_character_square_root (c : C(G, A))
    (hc : ∀ x y, c (x * y) = c x + c y)
    (hsame : ∀ (x y : A), x ≠ 0 → y ≠ 0 → x = y)
    (htwo : ∀ x : A, x + x = 0) :
    ∃ d : K, d ≠ 0 ∧ ∃ α : L, α ^ 2 = algebraMap K L d ∧
      ∀ σ : G, σ α = (if c σ = 0 then α else -α) := by
  classical
  let χ := sign (K := K) c hc hsame htwo
  have hχ (τ : G) : χ τ = 1 ∨ χ τ = -1 := by
    by_cases he : c τ = 0 <;> simp [χ, sign, he]
  have hclosed : IsClosed (χ.ker : Set G) := by
    have he : (χ.ker : Set G) = c ⁻¹' {0} := by
      ext τ
      change χ τ = 1 ↔ c τ = 0
      by_cases h : c τ = 0
      · simp [χ, sign, h]
      · have hn : (-1 : Lˣ) ≠ 1 := by
          intro e
          have hv := congrArg Units.val e
          norm_num at hv
        simp [χ, sign, h, hn]
    rw [he]
    exact isClosed_singleton.preimage c.continuous
  obtain ⟨d, hd, α, he, ha⟩ := BSDQuadraticCharacter.exists_square_root_for_character χ hχ hclosed
  refine ⟨d, hd, α, he, fun σ => ?_⟩
  by_cases h : c σ = 0 <;> simpa [χ, sign, h] using ha σ

#print axioms sign_character_square_root

end BSDDiscreteQuadraticSign
