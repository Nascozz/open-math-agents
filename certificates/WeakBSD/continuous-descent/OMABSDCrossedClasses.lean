import OMABSDContinuousCrossed
import Mathlib.Algebra.Category.ModuleCat.Topology.Homology

namespace BSDCrossedClasses

noncomputable section

open CategoryTheory CategoryTheory.Limits ContinuousCohomology TopRep
open BSDContinuousCrossed

variable {k G : Type*} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (X : TopRep k G)

private abbrev d1 := (homogeneousCochains X).d 1 2
private abbrev cycles1 := cocycles X 1
private abbrev boundary := (homogeneousCochains X).toCycles 0 1

noncomputable def cycleIso : cycles1 X ≅ TopModuleCat.ker (d1 X) :=
  KernelFork.mapIsoOfIsLimit ((homogeneousCochains X).cyclesIsKernel 1 2 (by simp))
    (TopModuleCat.isLimitKer _) (Iso.refl _)

set_option backward.isDefEq.respectTransparency false in
theorem cycleIso_comp :
    (cycleIso X).hom ≫ TopModuleCat.kerι (d1 X) = (homogeneousCochains X).iCycles 1 := by
  simpa [cycleIso, KernelFork.mapIsoOfIsLimit] using
    KernelFork.mapOfIsLimit_ι
      (KernelFork.ofι ((homogeneousCochains X).iCycles 1)
        ((homogeneousCochains X).iCycles_d 1 2))
      (TopModuleCat.isLimitKer (d1 X)) (Iso.refl (Arrow.mk (d1 X))).hom

noncomputable def classIso : continuousCohomology 1 X ≅ TopModuleCat.coker (boundary X) :=
  CokernelCofork.mapIsoOfIsColimit ((homogeneousCochains X).homologyIsCokernel 0 1 (by simp))
    (TopModuleCat.isColimitCoker _) (Iso.refl _)

set_option backward.isDefEq.respectTransparency false in
theorem classIso_comp : π X 1 ≫ (classIso X).hom = TopModuleCat.cokerπ (boundary X) := by
  simpa [classIso, CokernelCofork.mapIsoOfIsColimit] using
    CokernelCofork.π_mapOfIsColimit
      ((homogeneousCochains X).homologyIsCokernel 0 1 (by simp))
      (CokernelCofork.ofπ (TopModuleCat.cokerπ (boundary X))
        (TopModuleCat.comp_cokerπ (boundary X))) (Iso.refl (Arrow.mk (boundary X))).hom

theorem pi_surjective : Function.Surjective (π X 1).hom := by
  intro z
  obtain ⟨c, hc⟩ := (TopModuleCat.cokerπ_surjective (boundary X)) ((classIso X).hom z)
  refine ⟨c, ?_⟩
  have he := ConcreteCategory.congr_hom (classIso_comp X) c
  exact (ConcreteCategory.bijective_of_isIso (classIso X).hom).1 (he.trans hc)

theorem pi_zero_iff (c : cycles1 X) :
    (π X 1).hom c = 0 ↔ ∃ f : Cochain0 X, (boundary X).hom f = c := by
  have he := ConcreteCategory.congr_hom (classIso_comp X) c
  constructor
  · intro h
    have h0 : (TopModuleCat.cokerπ (boundary X)).hom c = 0 := by
      rw [← he]
      change (classIso X).hom.hom ((π X 1).hom c) = 0
      rw [h, map_zero]
    exact (Submodule.Quotient.mk_eq_zero _).mp h0
  · rintro ⟨f, rfl⟩
    exact ConcreteCategory.congr_hom (HomologicalComplex.toCycles_comp_homologyπ
      (K := homogeneousCochains X) (i := 0) (j := 1)) f

variable (hρ : Continuous (fun p : G × X => X.ρ p.1 p.2))

/-- The subset of continuous crossed homomorphisms, written in inhomogeneous coordinates. -/
def Crossed := {f : C(G, X) // ∀ x y, f (x * y) = f x + X.ρ x (f y)}

def subCrossed (f g : Crossed X) : Crossed X :=
  ⟨f.val - g.val, by
    intro x y
    change f.val (x * y) - g.val (x * y) =
      f.val x - g.val x + X.ρ x (f.val y - g.val y)
    rw [f.property, g.property, map_sub]
    abel⟩

def principal (v : X) : Crossed X :=
  ⟨⟨fun x => X.ρ x v - v, (hρ.comp (continuous_id.prodMk continuous_const)).sub
    continuous_const⟩, by
      intro x y
      change X.ρ (x * y) v - v = X.ρ x v - v + X.ρ x (X.ρ y v - v)
      rw [map_mul, map_sub]
      change X.ρ x (X.ρ y v) - v = _
      abel⟩

noncomputable def toCycle (f : Crossed X) : cycles1 X :=
  (cycleIso X).inv ⟨homogeneous X hρ f.val, homogeneous_cocycle X hρ f.val f.property⟩

noncomputable def toClass (f : Crossed X) : continuousCohomology 1 X :=
  (π X 1).hom (toCycle X hρ f)

private theorem cochain_toCycle (f : Crossed X) :
    (cycleIso X).hom (toCycle X hρ f) =
      (⟨homogeneous X hρ f.val, homogeneous_cocycle X hρ f.val f.property⟩ :
        TopModuleCat.ker (d1 X)) :=
  ConcreteCategory.congr_hom (Iso.inv_hom_id (cycleIso X)) _

theorem iCycles_toCycle (f : Crossed X) :
    (homogeneousCochains X).iCycles 1 (toCycle X hρ f) = homogeneous X hρ f.val := by
  have he := ConcreteCategory.congr_hom (cycleIso_comp X) (toCycle X hρ f)
  change ((cycleIso X).hom (toCycle X hρ f)).val = _ at he
  rw [cochain_toCycle] at he
  exact he.symm

theorem iCycles_injective : Function.Injective ((homogeneousCochains X).iCycles 1) := by
  intro f h he
  apply (ConcreteCategory.bijective_of_isIso (cycleIso X).hom).1
  apply Subtype.ext
  exact (ConcreteCategory.congr_hom (cycleIso_comp X) f).trans
    (he.trans (ConcreteCategory.congr_hom (cycleIso_comp X) h).symm)

theorem toClass_sub (f g : Crossed X) :
    toClass X hρ (subCrossed X f g) = toClass X hρ f - toClass X hρ g := by
  have he : toCycle X hρ (subCrossed X f g) = toCycle X hρ f - toCycle X hρ g := by
    apply iCycles_injective X
    rw [map_sub, iCycles_toCycle, iCycles_toCycle, iCycles_toCycle]
    apply crossed_injective X
    rw [crossed_homogeneous X hρ]
    ext x
    change f.val x - g.val x = crossed X (homogeneous X hρ f.val) x -
      crossed X (homogeneous X hρ g.val) x
    rw [crossed_homogeneous X hρ, crossed_homogeneous X hρ]
  simp only [toClass, he, map_sub]

theorem toClass_surjective : Function.Surjective (toClass X hρ) := by
  intro z
  obtain ⟨c, hc⟩ := pi_surjective X z
  let f := (cycleIso X).hom c
  let F : Crossed X := ⟨crossed X f.val, crossed_mul X f.val f.property⟩
  refine ⟨F, ?_⟩
  have he : toCycle X hρ F = c := by
    apply (ConcreteCategory.bijective_of_isIso (cycleIso X).hom).1
    rw [cochain_toCycle X hρ]
    apply Subtype.ext
    apply crossed_injective X
    rw [crossed_homogeneous X hρ]
  simpa [toClass, he] using hc

private theorem cochain_boundary (f : Cochain0 X) :
    ((cycleIso X).hom ((boundary X).hom f)).val =
      ((homogeneousCochains X).d 0 1).hom f := by
  have he : boundary X ≫ (cycleIso X).hom ≫ TopModuleCat.kerι (d1 X) =
      (homogeneousCochains X).d 0 1 := by
    rw [cycleIso_comp X, HomologicalComplex.toCycles_i]
  exact ConcreteCategory.congr_hom he f

theorem toClass_zero_iff (f : Crossed X) :
    toClass X hρ f = 0 ↔ ∃ v : X, ∀ g, f.val g = X.ρ g v - v := by
  rw [toClass, pi_zero_iff]
  constructor
  · rintro ⟨h, hh⟩
    have e := cochain_boundary X h
    rw [hh, cochain_toCycle X hρ] at e
    refine ⟨ev0 X h 1, fun g => ?_⟩
    have hcross := congrArg (fun F : Cochain1 X => crossed X F g) e
    rw [crossed_homogeneous X hρ, crossed_boundary X] at hcross
    exact hcross
  · rintro ⟨v, hv⟩
    refine ⟨homogeneous0 X hρ v, ?_⟩
    apply (ConcreteCategory.bijective_of_isIso (cycleIso X).hom).1
    apply Subtype.ext
    rw [cochain_boundary, cochain_toCycle]
    apply crossed_injective X
    rw [crossed_homogeneous X hρ]
    ext g
    rw [crossed_principal X hρ]
    exact (hv g).symm

#print axioms toClass_surjective
#print axioms toClass_zero_iff

end

end BSDCrossedClasses
