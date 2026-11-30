import OMABSDDescentLocal
import OMABSDDiscreteQuadraticSign

namespace BSDSquareClassDescent

open CategoryTheory ContinuousCohomology
open WeierstrassCurve WeierstrassCurve.Affine
open BSDGeneralIsogeny BSDGeneralRegisteredIsogeny BSDTwoTorsionModel
open BSDIsogenyCohomology BSDIsogenyExact BSDContinuousKernel BSDCrossedClasses
open BSDContinuousExactOne BSDGeometricContinuous
open scoped Classical

noncomputable section

universe u
variable {K : Type u} [Field K] [NumberField K]

local notation "L" => AlgebraicClosure K

abbrev kernelOf (a b : K) (hb : b ≠ 0) (hD : a ^ 2 - 4 * b ≠ 0) :=
  kernelRepresentation (forwardCoefficients a b hb hD)

theorem kernel_nonzero_unique (a b : K) (hb : b ≠ 0) (hD : a ^ 2 - 4 * b ≠ 0)
    (x y : kernelOf a b hb hD) (hx : x ≠ 0) (hy : y ≠ 0) : x = y := by
  have hn (z : kernelOf a b hb hD) (hz : z ≠ 0) : e₁ a b z.val ≠ 0 := by
    intro h
    apply hz
    apply Subtype.ext
    apply (e₁ a b).injective
    exact h.trans (map_zero _).symm
  have hX := (kernel_point_cases a b hb hD x).resolve_left (hn x hx)
  have hY := (kernel_point_cases a b hb hD y).resolve_left (hn y hy)
  apply Subtype.ext
  apply (e₁ a b).injective
  exact hX.trans hY.symm

theorem kernel_add_self (a b : K) (hb : b ≠ 0) (hD : a ^ 2 - 4 * b ≠ 0)
    (x : kernelOf a b hb hD) : x + x = 0 := by
  apply Subtype.ext
  apply (e₁ a b).injective
  let P : ShaCoefficientMap.GeometricPoints (C a b) := x.val
  change e₁ a b (P + P) = e₁ a b 0
  rw [(e₁ a b).map_add P P, (e₁ a b).map_zero]
  rcases kernel_point_cases a b hb hD x with h | h
  · have hp : e₁ a b P = 0 := h
    simp [hp]
  · change e₁ a b x.val = _ at h
    have hp : e₁ a b P = _ := h
    rw [hp]
    unfold kernelPoint
    exact Point.add_self_of_Y_eq (by simp [negY, model])

theorem shaForward_lifts_square_class (a b : K) (hb : b ≠ 0) (hD : a ^ 2 - 4 * b ≠ 0)
    (z : (C a b).tateShafarevich)
    (hz : ShaCoefficientMap.shaMap (forwardCoefficients a b hb hD) z = 0) :
    let p := forwardCoefficients a b hb hD
    let hρ := continuous_kernel_action p (continuous_point_action _)
    ∃ (c : Crossed (kernelOf a b hb hD)) (d : K),
      d ≠ 0 ∧ (mapOne (inclusion p)).hom (toClass _ hρ c) = z.val ∧
      ∃ α : L, α ^ 2 = algebraMap K L d ∧
        ∀ σ : Field.absoluteGaloisGroup K,
          σ.toAlgHom α = (if c.val σ = 0 then α else -α) := by
  obtain ⟨c, hc, hz'⟩ := shaForward_lifts_character a b hb hD z hz
  letI : DiscreteTopology (C a b).galoisRepresentation.V := ⟨rfl⟩
  haveI : DiscreteTopology (kernelOf a b hb hD).V :=
    inferInstanceAs (DiscreteTopology (kernel (forwardCoefficients a b hb hD)))
  obtain ⟨d, hd, α, hα, hsign⟩ := BSDDiscreteQuadraticSign.sign_character_square_root
    (K := K) c.val hc (kernel_nonzero_unique a b hb hD) (kernel_add_self a b hb hD)
  exact ⟨c, d, hd, hz', α, hα, hsign⟩

set_option maxHeartbeats 1400000 in
theorem lift_zero_iff_global_principal (a b : K) (hb : b ≠ 0) (hD : a ^ 2 - 4 * b ≠ 0)
    (z : (C a b).tateShafarevich)
    (c : Crossed (kernelOf a b hb hD))
    (hlift : (mapOne (inclusion (forwardCoefficients a b hb hD))).hom
      (toClass _ (continuous_kernel_action _ (continuous_point_action _)) c) = z.val) :
    z = 0 ↔ ∃ P : (C a b).galoisRepresentation,
      ∀ σ : Field.absoluteGaloisGroup K,
        (inclusion (forwardCoefficients a b hb hD)).hom (c.val σ) =
          (C a b).galoisRepresentation.ρ σ P - P := by
  let p := forwardCoefficients a b hb hD
  let hB := continuous_point_action (C a b)
  let hA := continuous_kernel_action p hB
  have he := BSDCrossedNaturality.toClass_map.{0, u, u} (X := kernelOf a b hb hD)
    (Y := (C a b).galoisRepresentation) hA hB
    (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K)) (inclusion p) c
  change (mapOne (inclusion p)).hom (toClass _ hA c) = _ at he
  have h0 : z = 0 ↔ z.val = 0 := ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  rw [h0, ← hlift, he, toClass_zero_iff.{0, u, u}]
  <;> rfl

theorem shaForward_nonzero_has_nonsquare_lift (a b : K) (hb : b ≠ 0) (hD : a ^ 2 - 4 * b ≠ 0)
    (z : (C a b).tateShafarevich) (hne : z ≠ 0)
    (hz : ShaCoefficientMap.shaMap (forwardCoefficients a b hb hD) z = 0) :
    let p := forwardCoefficients a b hb hD
    let hρ := continuous_kernel_action p (continuous_point_action _)
    ∃ (c : Crossed (kernelOf a b hb hD)) (d : K),
      d ≠ 0 ∧ ¬ IsSquare d ∧ (mapOne (inclusion p)).hom (toClass _ hρ c) = z.val ∧
      ∃ α : L, α ^ 2 = algebraMap K L d ∧
        ∀ σ : Field.absoluteGaloisGroup K,
          σ.toAlgHom α = (if c.val σ = 0 then α else -α) := by
  obtain ⟨c, d, hd, hclass, α, hα, hσ⟩ := shaForward_lifts_square_class a b hb hD z hz
  refine ⟨c, d, hd, ?_, hclass, α, hα, hσ⟩
  rintro ⟨t, ht⟩
  have hneα : α ≠ 0 := by
    rintro rfl
    exact ((map_ne_zero (algebraMap K L)).mpr hd) (by simpa using hα.symm)
  have hs : α ^ 2 = (algebraMap K L t) ^ 2 := by rw [hα, ← map_pow, sq, ht]
  have hc (σ : Field.absoluteGaloisGroup K) : c.val σ = 0 := by
    by_contra h
    have hfix : σ.toAlgHom α = α := by
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ hs with he | he
      · rw [he, AlgHom.commutes]
      · rw [he, map_neg, AlgHom.commutes]
    have hsign := hσ σ
    rw [if_neg h, hfix] at hsign
    exact hneα (by linear_combination hsign / 2)
  have h0 := (toClass_zero_iff.{0, u, u} (kernelOf a b hb hD)
    (continuous_kernel_action _ (continuous_point_action _)) c).mpr ⟨0, fun σ => by simp [hc σ]⟩
  rw [h0, map_zero] at hclass
  exact hne (Subtype.ext hclass.symm)

#print axioms shaForward_lifts_square_class
#print axioms lift_zero_iff_global_principal
#print axioms shaForward_nonzero_has_nonsquare_lift

end

end BSDSquareClassDescent
