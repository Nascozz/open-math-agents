import OMABSDCrossedClasses
import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality

namespace BSDCrossedNaturality

open CategoryTheory ContinuousCohomology TopRep ContRepresentation
open BSDContinuousCrossed BSDCrossedClasses

noncomputable section

universe u v
variable {k : Type u} {G H : Type v} [Ring k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {X : TopRep k G} {Y : TopRep k H}

def mapCrossed (φ : H →ₜ* G) (u : res φ X ⟶ Y) (f : Crossed X) : Crossed Y :=
  ⟨⟨fun h => u.hom (f.val (φ h)), u.hom.continuous.comp
    (f.val.continuous.comp φ.continuous)⟩, by
      intro x y
      change u.hom (f.val (φ (x * y))) = u.hom (f.val (φ x)) + Y.ρ x (u.hom (f.val (φ y)))
      rw [map_mul, f.property, map_add]
      exact congrArg (u.hom (f.val (φ x)) + ·) (u.hom.isIntertwining x _)⟩

theorem cochains_eval (φ : H →ₜ* G) (u : res φ X ⟶ Y)
    (f : Cochain1 X) (x y : H) :
    ev1 Y (((cochainsMap φ u).f 1).hom f) x y = u.hom (ev1 X f (φ x) (φ y)) := rfl

variable (hX : Continuous (fun p : G × X => X.ρ p.1 p.2))
variable (hY : Continuous (fun p : H × Y => Y.ρ p.1 p.2))

theorem toCycle_map (φ : H →ₜ* G) (u : res φ X ⟶ Y) (f : Crossed X) :
    (cocyclesMap φ u 1).hom (toCycle X hX f) =
      toCycle Y hY (mapCrossed φ u f) := by
  apply iCycles_injective Y
  have hi := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (cochainsMap φ u) 1) (toCycle X hX f)
  change (homogeneousCochains Y).iCycles 1 ((cocyclesMap φ u 1).hom (toCycle X hX f)) =
      ((cochainsMap φ u).f 1).hom ((homogeneousCochains X).iCycles 1 (toCycle X hX f)) at hi
  rw [hi, iCycles_toCycle, iCycles_toCycle]
  apply crossed_injective Y
  rw [crossed_homogeneous Y hY]
  ext y
  change ev1 Y (((cochainsMap φ u).f 1).hom (homogeneous X hX f.val)) 1 y = _
  rw [cochains_eval, map_one, ev1_homogeneous]
  simp [mapCrossed]

theorem toClass_map (φ : H →ₜ* G) (u : res φ X ⟶ Y) (f : Crossed X) :
    (ContinuousCohomology.map φ u 1).hom (toClass X hX f) =
      toClass Y hY (mapCrossed φ u f) := by
  have he := ConcreteCategory.congr_hom (π_map φ u 1) (toCycle X hX f)
  change (ContinuousCohomology.map φ u 1).hom (toClass X hX f) =
    (π Y 1).hom ((cocyclesMap φ u 1).hom (toCycle X hX f)) at he
  rw [he, toCycle_map hX hY]
  rfl

#print axioms toClass_map

end

end BSDCrossedNaturality
