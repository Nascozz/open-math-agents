import OMABSDIsogenyComposites
import OMABSDTeamIsogenyOnSha

namespace BSDRegisteredIsogeny

open WeierstrassCurve WeierstrassCurve.Affine BSDIsogenyChord BSDIsogenyBaseChange
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

noncomputable def e₁ (b : K) :
    ShaCoefficientMap.GeometricPoints (C b) ≃+
      (C (algebraMap K (AlgebraicClosure K) b)).Point :=
  transport (C_baseChange b)

noncomputable def e₂ (b : K) :
    ShaCoefficientMap.GeometricPoints (C (-4 * b)) ≃+
      (C (-4 * algebraMap K (AlgebraicClosure K) b)).Point :=
  (transport (C_baseChange (-4 * b))).trans (transport (target_eq b))

noncomputable def forwardHom (b : K) (hb : b ≠ 0) :
    ShaCoefficientMap.GeometricPoints (C b) →+
      ShaCoefficientMap.GeometricPoints (C (-4 * b)) :=
  (e₂ b).symm.toAddMonoidHom.comp
    ((BSDIsogenyChord.forwardHom ((map_ne_zero (algebraMap K (AlgebraicClosure K))).mpr hb)).comp
      (e₁ b).toAddMonoidHom)

noncomputable def dualHom (b : K) (hb : b ≠ 0) :
    ShaCoefficientMap.GeometricPoints (C (-4 * b)) →+
      ShaCoefficientMap.GeometricPoints (C b) :=
  let B := algebraMap K (AlgebraicClosure K) b
  let hB := (map_ne_zero (algebraMap K (AlgebraicClosure K))).mpr hb
  let d : (C (-4 * B)).Point →+ (C B).Point := {
    toFun := BSDDualAdditivity.dual B hB
    map_zero' := BSDDualAdditivity.dual_zero B hB
    map_add' := BSDDualAdditivity.dual_add B hB
  }
  (e₁ b).symm.toAddMonoidHom.comp (d.comp (e₂ b).toAddMonoidHom)

theorem e₁_map (b : K) (σ : Field.absoluteGaloisGroup K)
    (P : ShaCoefficientMap.GeometricPoints (C b)) :
    e₁ b (Point.map (W' := C b) σ.toAlgHom P) = gal σ b (e₁ b P) := by
  change _ = e₁ b (Point.map (W' := C b) σ.toAlgHom ((e₁ b).symm (e₁ b P)))
  rw [AddEquiv.symm_apply_apply]

theorem e₂_map (b : K) (σ : Field.absoluteGaloisGroup K)
    (P : ShaCoefficientMap.GeometricPoints (C (-4 * b))) :
    e₂ b (Point.map (W' := C (-4 * b)) σ.toAlgHom P) = galTarget σ b (e₂ b P) := by
  change _ = transport (target_eq b) (gal σ (-4 * b)
    ((transport (target_eq b)).symm ((transport (target_eq b)) (e₁ (-4 * b) P))))
  rw [AddEquiv.symm_apply_apply, ← e₁_map]
  rfl

theorem registered_noTower_iff (b : K) (hb : b ≠ 0)
    (hgf : ∀ P, dualHom b hb (forwardHom b hb P) = (2 : ℕ) • P)
    (hfg : ∀ P, forwardHom b hb (dualHom b hb P) = (2 : ℕ) • P) :
    (¬ ShaCoefficientMap.HasTower (C b).tateShafarevich) ↔
      (¬ ShaCoefficientMap.HasTower (C (-4 * b)).tateShafarevich) := by
  refine ShaCoefficientMap.noTower_iff_of_point_maps (forwardHom b hb) (dualHom b hb)
    (fun σ P => ?_) (fun σ P => ?_) hgf hfg
  · apply (e₂ b).injective
    rw [e₂_map]
    simp only [forwardHom, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      AddEquiv.apply_symm_apply, e₁_map]
    exact (forward_gal σ b hb _).symm
  · apply (e₁ b).injective
    rw [e₁_map]
    simp only [dualHom, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      AddEquiv.apply_symm_apply, e₂_map]
    exact (BSDDualAdditivity.dual_gal σ b hb _).symm

theorem shortCurve_noTower_iff (b : K) (hb : b ≠ 0) :
    (¬ ShaCoefficientMap.HasTower (C b).tateShafarevich) ↔
      (¬ ShaCoefficientMap.HasTower (C (-4 * b)).tateShafarevich) := by
  refine registered_noTower_iff b hb (fun P => ?_) (fun P => ?_)
  · apply (e₁ b).injective
    simp only [dualHom, forwardHom, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      AddEquiv.apply_symm_apply, map_nsmul]
    exact BSDIsogenyComposites.dual_forward _ ((map_ne_zero (algebraMap K (AlgebraicClosure K))).mpr hb) _
  · apply (e₂ b).injective
    simp only [dualHom, forwardHom, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      AddEquiv.apply_symm_apply, map_nsmul]
    exact BSDIsogenyComposites.forward_dual _ ((map_ne_zero (algebraMap K (AlgebraicClosure K))).mpr hb) _

#print axioms shortCurve_noTower_iff

end BSDRegisteredIsogeny
