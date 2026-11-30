import OMABSDGeneralComposites
import OMABSDTeamIsogenyOnSha

namespace BSDGeneralRegisteredIsogeny

open WeierstrassCurve WeierstrassCurve.Affine BSDGeneralIsogeny BSDGeneralIsogenyBaseChange
open BSDIsogenyBaseChange (transport)
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

noncomputable def e₁ (a b : K) :
    ShaCoefficientMap.GeometricPoints (C a b) ≃+
      (C (algebraMap K (AlgebraicClosure K) a) (algebraMap K (AlgebraicClosure K) b)).Point :=
  transport (C_baseChange a b)

noncomputable def e₂ (a b : K) :
    ShaCoefficientMap.GeometricPoints (C (-2 * a) (a ^ 2 - 4 * b)) ≃+
      (C (-2 * algebraMap K (AlgebraicClosure K) a) ((algebraMap K (AlgebraicClosure K) a) ^ 2 - 4 * algebraMap K (AlgebraicClosure K) b)).Point :=
  (transport (C_baseChange (-2 * a) (a ^ 2 - 4 * b))).trans (transport (target_eq a b))

noncomputable def forwardHom (a b : K) (hb : b ≠ 0) (hΔ : a ^ 2 - 4 * b ≠ 0) :
    ShaCoefficientMap.GeometricPoints (C a b) →+
      ShaCoefficientMap.GeometricPoints (C (-2 * a) (a ^ 2 - 4 * b)) :=
  (e₂ a b).symm.toAddMonoidHom.comp
    ((BSDGeneralIsogeny.forwardHom ((map_ne_zero (algebraMap K (AlgebraicClosure K))).mpr hb)
      (by simpa only [map_sub, map_pow, map_mul, map_ofNat] using
        (map_ne_zero (algebraMap K (AlgebraicClosure K))).mpr hΔ)).comp
      (e₁ a b).toAddMonoidHom)

noncomputable def dualHom (a b : K) (hb : b ≠ 0) (hΔ : a ^ 2 - 4 * b ≠ 0) :
    ShaCoefficientMap.GeometricPoints (C (-2 * a) (a ^ 2 - 4 * b)) →+
      ShaCoefficientMap.GeometricPoints (C a b) :=
  let A := algebraMap K (AlgebraicClosure K) a
  let B := algebraMap K (AlgebraicClosure K) b
  let hB := (map_ne_zero (algebraMap K (AlgebraicClosure K))).mpr hb
  have hD : A ^ 2 - 4 * B ≠ 0 := by
    simpa only [A, B, map_sub, map_pow, map_mul, map_ofNat] using
      (map_ne_zero (algebraMap K (AlgebraicClosure K))).mpr hΔ
  let d : (C (-2 * A) (A ^ 2 - 4 * B)).Point →+ (C A B).Point := {
    toFun := BSDGeneralDualAdditivity.dual A B hB hD
    map_zero' := BSDGeneralDualAdditivity.dual_zero A B hB hD
    map_add' := BSDGeneralDualAdditivity.dual_add A B hB hD
  }
  (e₁ a b).symm.toAddMonoidHom.comp (d.comp (e₂ a b).toAddMonoidHom)

theorem e₁_map (a b : K) (σ : Field.absoluteGaloisGroup K)
    (P : ShaCoefficientMap.GeometricPoints (C a b)) :
    e₁ a b (Point.map (W' := C a b) σ.toAlgHom P) = gal σ a b (e₁ a b P) := by
  change _ = e₁ a b (Point.map (W' := C a b) σ.toAlgHom ((e₁ a b).symm (e₁ a b P)))
  rw [AddEquiv.symm_apply_apply]

theorem e₂_map (a b : K) (σ : Field.absoluteGaloisGroup K)
    (P : ShaCoefficientMap.GeometricPoints (C (-2 * a) (a ^ 2 - 4 * b))) :
    e₂ a b (Point.map (W' := C (-2 * a) (a ^ 2 - 4 * b)) σ.toAlgHom P) = galTarget σ a b (e₂ a b P) := by
  change _ = transport (target_eq a b) (gal σ (-2 * a) (a ^ 2 - 4 * b)
    ((transport (target_eq a b)).symm ((transport (target_eq a b)) (e₁ (-2 * a) (a ^ 2 - 4 * b) P))))
  rw [AddEquiv.symm_apply_apply, ← e₁_map]
  rfl

theorem registered_noTower_iff (a b : K) (hb : b ≠ 0) (hΔ : a ^ 2 - 4 * b ≠ 0)
    (hgf : ∀ P, dualHom a b hb hΔ (forwardHom a b hb hΔ P) = (2 : ℕ) • P)
    (hfg : ∀ P, forwardHom a b hb hΔ (dualHom a b hb hΔ P) = (2 : ℕ) • P) :
    (¬ ShaCoefficientMap.HasTower (C a b).tateShafarevich) ↔
      (¬ ShaCoefficientMap.HasTower (C (-2 * a) (a ^ 2 - 4 * b)).tateShafarevich) := by
  refine ShaCoefficientMap.noTower_iff_of_point_maps (forwardHom a b hb hΔ) (dualHom a b hb hΔ)
    (fun σ P => ?_) (fun σ P => ?_) hgf hfg
  · apply (e₂ a b).injective
    rw [e₂_map]
    simp only [forwardHom, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      AddEquiv.apply_symm_apply, e₁_map]
    exact (forward_gal σ a b hb hΔ _).symm
  · apply (e₁ a b).injective
    rw [e₁_map]
    simp only [dualHom, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      AddEquiv.apply_symm_apply, e₂_map]
    exact (BSDGeneralDualAdditivity.dual_gal σ a b hb hΔ _).symm

theorem model_noTower_iff (a b : K) (hb : b ≠ 0) (hΔ : a ^ 2 - 4 * b ≠ 0) :
    (¬ ShaCoefficientMap.HasTower (C a b).tateShafarevich) ↔
      (¬ ShaCoefficientMap.HasTower (C (-2 * a) (a ^ 2 - 4 * b)).tateShafarevich) := by
  refine registered_noTower_iff a b hb hΔ (fun P => ?_) (fun P => ?_)
  · apply (e₁ a b).injective
    simp only [dualHom, forwardHom, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      AddEquiv.apply_symm_apply, map_nsmul]
    exact BSDGeneralIsogenyComposites.dual_forward _ _ ((map_ne_zero (algebraMap K (AlgebraicClosure K))).mpr hb)
      (by simpa only [map_sub, map_pow, map_mul, map_ofNat] using
        (map_ne_zero (algebraMap K (AlgebraicClosure K))).mpr hΔ) _
  · apply (e₂ a b).injective
    simp only [dualHom, forwardHom, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      AddEquiv.apply_symm_apply, map_nsmul]
    exact BSDGeneralIsogenyComposites.forward_dual _ _ ((map_ne_zero (algebraMap K (AlgebraicClosure K))).mpr hb)
      (by simpa only [map_sub, map_pow, map_mul, map_ofNat] using
        (map_ne_zero (algebraMap K (AlgebraicClosure K))).mpr hΔ) _

#print axioms model_noTower_iff

end BSDGeneralRegisteredIsogeny
