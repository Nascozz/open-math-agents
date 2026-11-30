import OMABSDUnitVariableChange
import OMABSDGeneralRegisteredIsogeny

namespace BSDModelShaTransport

open WeierstrassCurve WeierstrassCurve.Affine BSDUnitVariableChange
open BSDIsogenyBaseChange (xy xy_injective transport xy_transport)
open ShaCoefficientMap
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

local notation "L" => AlgebraicClosure K
local notation "ι" => algebraMap K L

theorem baseChange_change (W : WeierstrassCurve.Affine K) (r s t : K) :
    (changeOf W r s t)⁄L = changeOf (W⁄L) (ι r) (ι s) (ι t) := by
  ext <;>
    simp [changeOf, variableChange_def, WeierstrassCurve.baseChange, WeierstrassCurve.map,
      map_ofNat]

local instance geometricElliptic (W : WeierstrassCurve.Affine K) [W.IsElliptic] :
    (W⁄L).IsElliptic := by
  change (WeierstrassCurve.map W (algebraMap K L)).IsElliptic
  infer_instance

noncomputable def geometricEquiv (W : WeierstrassCurve.Affine K) [W.IsElliptic] (r s t : K) :
    GeometricPoints (changeOf W r s t) ≃+ GeometricPoints W :=
  (transport (baseChange_change W r s t)).trans (changeEquiv (W⁄L) (ι r) (ι s) (ι t))

theorem xy_geometricEquiv (W : WeierstrassCurve.Affine K) [W.IsElliptic] (r s t : K)
    (P : GeometricPoints (changeOf W r s t)) :
    xy (geometricEquiv W r s t P) =
      (xy P).map (fun p => (p.1 + ι r, p.2 + ι s * p.1 + ι t)) := by
  change xy (ofChanged (W⁄L) (ι r) (ι s) (ι t) (transport (baseChange_change W r s t) P)) = _
  rw [xy_ofChanged, xy_transport]

theorem xy_map (W : WeierstrassCurve.Affine K) (σ : Field.absoluteGaloisGroup K)
    (P : GeometricPoints W) :
    xy (Point.map (W' := W) σ.toAlgHom P) =
      (xy P).map (fun p => (σ.toAlgHom p.1, σ.toAlgHom p.2)) := by
  cases P <;> rfl

theorem equivariant (W : WeierstrassCurve.Affine K) [W.IsElliptic] (r s t : K)
    (σ : Field.absoluteGaloisGroup K) (P : GeometricPoints (changeOf W r s t)) :
    geometricEquiv W r s t (Point.map (W' := changeOf W r s t) σ.toAlgHom P) =
      Point.map (W' := W) σ.toAlgHom (geometricEquiv W r s t P) := by
  apply xy_injective
  rw [xy_geometricEquiv, xy_map, xy_map, xy_geometricEquiv]
  cases xy P <;> simp [AlgHom.commutes]

theorem noTower_iff_of_equiv {E F : WeierstrassCurve.Affine K}
    (e : GeometricPoints E ≃+ GeometricPoints F)
    (h : ∀ (σ : Field.absoluteGaloisGroup K) P,
      e (Point.map (W' := E) σ.toAlgHom P) =
        Point.map (W' := F) σ.toAlgHom (e P)) :
    (¬ HasTower E.tateShafarevich) ↔ (¬ HasTower F.tateShafarevich) := by
  have hinv (σ : Field.absoluteGaloisGroup K) (P : GeometricPoints F) :
      e.symm (Point.map (W' := F) σ.toAlgHom P) =
        Point.map (W' := E) σ.toAlgHom (e.symm P) := by
    apply e.injective
    rw [e.apply_symm_apply, h, e.apply_symm_apply]
  apply noTower_iff_of_point_maps e.toAddMonoidHom
    (e.symm.toAddMonoidHom + e.symm.toAddMonoidHom) h
  · intro σ P
    simp only [AddMonoidHom.add_apply, AddEquiv.coe_toAddMonoidHom, hinv, map_add]
  · intro P
    simp [two_nsmul]
  · intro P
    simp [two_nsmul]

theorem change_noTower_iff (W : WeierstrassCurve.Affine K) [W.IsElliptic] (r s t : K) :
    (¬ HasTower (changeOf W r s t).tateShafarevich) ↔ (¬ HasTower W.tateShafarevich) :=
  noTower_iff_of_equiv (geometricEquiv W r s t) (equivariant W r s t)

theorem rationalTwoTorsion_noTower_iff (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (P : W.Point) (hP : P ≠ 0) (h2 : (2 : ℕ) • P = 0) :
    ∃ a b : K, b ≠ 0 ∧ a ^ 2 - 4 * b ≠ 0 ∧
      ((¬ HasTower W.tateShafarevich) ↔
        (¬ HasTower (BSDTwoTorsionModel.model (-2 * a) (a ^ 2 - 4 * b)).tateShafarevich)) := by
  obtain ⟨⟨u, r, s, t⟩, a, b, hu, he, hb, hD⟩ :=
    BSDTwoTorsionModel.exists_two_torsion_model W P hP h2
  change u = 1 at hu
  subst u
  change changeOf W r s t = BSDTwoTorsionModel.model a b at he
  have h := (change_noTower_iff W r s t).symm
  rw [he] at h
  exact ⟨a, b, hb, hD, h.trans (BSDGeneralRegisteredIsogeny.model_noTower_iff a b hb hD)⟩

#print axioms rationalTwoTorsion_noTower_iff

end BSDModelShaTransport
