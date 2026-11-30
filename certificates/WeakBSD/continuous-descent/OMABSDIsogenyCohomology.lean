import OMABSDGeneralRegisteredIsogeny
import OMABSDIsogenyExact
import OMABSDContinuousKernel
import OMABSDGeometricContinuous

namespace BSDIsogenyCohomology

open CategoryTheory WeierstrassCurve WeierstrassCurve.Affine TopRep
open BSDGeneralIsogeny BSDGeneralIsogenyBaseChange BSDGeneralRegisteredIsogeny
open BSDIsogenyExact BSDContinuousExactOne BSDContinuousKernel BSDGeometricContinuous
open BSDIsogenyBaseChange (xy xy_injective)
open BSDCrossedClasses
open ShaCoefficientMap
open scoped Classical

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

local notation "L" => AlgebraicClosure K
local notation "ι" => algebraMap K L

theorem forward_equivariant (a b : K) (hb : b ≠ 0) (hD : a ^ 2 - 4 * b ≠ 0)
    (σ : Field.absoluteGaloisGroup K) (P : GeometricPoints (C a b)) :
    BSDGeneralRegisteredIsogeny.forwardHom a b hb hD (Point.map (W' := C a b) σ.toAlgHom P) =
      Point.map (W' := C (-2 * a) (a ^ 2 - 4 * b)) σ.toAlgHom
        (BSDGeneralRegisteredIsogeny.forwardHom a b hb hD P) := by
  apply (e₂ a b).injective
  rw [e₂_map]
  simp only [BSDGeneralRegisteredIsogeny.forwardHom, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.apply_symm_apply, e₁_map]
  exact (forward_gal σ a b hb hD _).symm

theorem geometric_forward_surjective (a b : K) (hb : b ≠ 0) (hD : a ^ 2 - 4 * b ≠ 0) :
    Function.Surjective (BSDGeneralRegisteredIsogeny.forwardHom a b hb hD) := by
  intro Q
  have hB : ι b ≠ 0 := (map_ne_zero ι).mpr hb
  have hD' : (ι a) ^ 2 - 4 * ι b ≠ 0 := by
    simpa only [map_sub, map_pow, map_mul, map_ofNat] using (map_ne_zero ι).mpr hD
  obtain ⟨P, hP⟩ := forward_surjective (ι a) (ι b) hB hD' (e₂ a b Q)
  refine ⟨(e₁ a b).symm P, (e₂ a b).injective ?_⟩
  simp only [BSDGeneralRegisteredIsogeny.forwardHom, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]
  exact hP

def forwardCoefficients (a b : K) (hb : b ≠ 0) (hD : a ^ 2 - 4 * b ≠ 0) :
    (C a b).galoisRepresentation ⟶ (C (-2 * a) (a ^ 2 - 4 * b)).galoisRepresentation :=
  pointMap (BSDGeneralRegisteredIsogeny.forwardHom a b hb hD) (forward_equivariant a b hb hD)

theorem shaForward_eq_zero_iff (a b : K) (hb : b ≠ 0) (hD : a ^ 2 - 4 * b ≠ 0)
    (z : (C a b).tateShafarevich) :
    let p := forwardCoefficients a b hb hD
    shaMap p z = 0 ↔
      ∃ w : continuousCohomology 1 (kernelRepresentation p),
        (mapOne (inclusion p)).hom w = z.val := by
  let p := forwardCoefficients a b hb hD
  have h : shaMap p z = 0 ↔ (mapOne p).hom z.val = 0 :=
    ⟨fun e => congrArg Subtype.val e, fun e => by apply Subtype.ext; exact e⟩
  change shaMap p z = 0 ↔ _
  rw [h]
  letI : DiscreteTopology (C a b).galoisRepresentation.V := ⟨rfl⟩
  exact mapOne_kernel_eq_zero_iff p (geometric_forward_surjective a b hb hD)
    (continuous_point_action _) (continuous_point_action _) z.val

theorem kernel_point_cases (a b : K) (hb : b ≠ 0) (hD : a ^ 2 - 4 * b ≠ 0)
    (z : kernelRepresentation (forwardCoefficients a b hb hD)) :
    let hB : ι b ≠ 0 := (map_ne_zero ι).mpr hb
    let hD' : (ι a) ^ 2 - 4 * ι b ≠ 0 := by
      simpa only [map_sub, map_pow, map_mul, map_ofNat] using (map_ne_zero ι).mpr hD
    e₁ a b z.val = 0 ∨ e₁ a b z.val = kernelPoint (ι a) (ι b) hB hD' := by
  have hB : ι b ≠ 0 := (map_ne_zero ι).mpr hb
  have hD' : (ι a) ^ 2 - 4 * ι b ≠ 0 := by
    simpa only [map_sub, map_pow, map_mul, map_ofNat] using (map_ne_zero ι).mpr hD
  have hz : BSDGeneralRegisteredIsogeny.forwardHom a b hb hD z.val = 0 := z.property
  have hforward : forward (ι a) (ι b) hB hD' (e₁ a b z.val) = 0 := by
    calc
      _ = e₂ a b (BSDGeneralRegisteredIsogeny.forwardHom a b hb hD z.val) := by
        change _ = e₂ a b ((e₂ a b).symm
          (forward (ι a) (ι b) hB hD' (e₁ a b z.val)))
        rw [AddEquiv.apply_symm_apply]
      _ = 0 := by rw [hz, map_zero]
  exact (forward_eq_zero_iff (ι a) (ι b) hB hD' _).mp hforward

theorem kernel_action_trivial (a b : K) (hb : b ≠ 0) (hD : a ^ 2 - 4 * b ≠ 0)
    (σ : Field.absoluteGaloisGroup K)
    (z : kernelRepresentation (forwardCoefficients a b hb hD)) :
    (kernelRepresentation (forwardCoefficients a b hb hD)).ρ σ z = z := by
  apply Subtype.ext
  change Point.map (W' := C a b) σ.toAlgHom z.val = z.val
  apply (e₁ a b).injective
  refine (e₁_map a b σ z.val).trans ?_
  rcases kernel_point_cases a b hb hD z with h | h
  · rw [h, map_zero]
  · rw [h]
    apply xy_injective
    rw [xy_gal (K := K) (show L ≃ₐ[K] L from σ) a b _]
    simp [xy, kernelPoint]
    exact map_zero (show L ≃ₐ[K] L from σ)

theorem shaForward_lifts_character (a b : K) (hb : b ≠ 0) (hD : a ^ 2 - 4 * b ≠ 0)
    (z : (C a b).tateShafarevich) (hz : shaMap (forwardCoefficients a b hb hD) z = 0) :
    let p := forwardCoefficients a b hb hD
    let hρ := continuous_kernel_action p (continuous_point_action _)
    ∃ c : Crossed (kernelRepresentation p),
      (∀ σ τ, c.val (σ * τ) = c.val σ + c.val τ) ∧
      (mapOne (inclusion p)).hom (toClass _ hρ c) = z.val := by
  let p := forwardCoefficients a b hb hD
  let hρ := continuous_kernel_action p (continuous_point_action _)
  obtain ⟨w, hw⟩ := (shaForward_eq_zero_iff a b hb hD z).mp hz
  obtain ⟨c, hc⟩ := toClass_surjective (kernelRepresentation p) hρ w
  refine ⟨c, fun σ τ => ?_, ?_⟩
  · simpa [p, kernel_action_trivial] using c.property σ τ
  · rw [hc]
    exact hw

#print axioms shaForward_eq_zero_iff
#print axioms shaForward_lifts_character

end

end BSDIsogenyCohomology
