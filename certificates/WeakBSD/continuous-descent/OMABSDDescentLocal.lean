import OMABSDIsogenyCohomology

namespace BSDDescentLocal

open CategoryTheory ContinuousCohomology TopRep
open BSDCrossedClasses BSDCrossedNaturality BSDContinuousExactOne BSDContinuousKernel
open BSDGeneralIsogeny BSDIsogenyCohomology BSDGeometricContinuous
open WeierstrassCurve IsDedekindDomain NumberField

noncomputable section

universe u v
variable {k : Type u} {G H : Type v} [Ring k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {A B : TopRep k G}

theorem principal_after_restriction (φ : H →ₜ* G) (i : A ⟶ B)
    (hA : Continuous (fun x : G × A => A.ρ x.1 x.2))
    (hB : Continuous (fun x : G × B => B.ρ x.1 x.2)) (c : Crossed A)
    (hz : (ContinuousCohomology.map φ (𝟙 _) 1).hom
      ((mapOne i).hom (toClass A hA c)) = 0) :
    ∃ P : B, ∀ σ : H, i.hom (c.val (φ σ)) = B.ρ (φ σ) P - P := by
  have hrest : Continuous (fun p : H × res (φ : H →* G) B => (res (φ : H →* G) B).ρ p.1 p.2) :=
    hB.comp ((φ.continuous.comp continuous_fst).prodMk continuous_snd)
  let j : res (φ : H →* G) A ⟶ res (φ : H →* G) B := (resFunctor (φ : H →* G)).map i
  have h := ContinuousCohomology.map_comp (X := A) (Y := B) (Z := res (φ : H →* G) B)
    (ContinuousMonoidHom.id G) φ i (𝟙 _) 1
  have he : ContinuousCohomology.map φ j 1 = mapOne i ≫ ContinuousCohomology.map φ (𝟙 _) 1 := by
    change ContinuousCohomology.map φ (j ≫ 𝟙 _) 1 = _ at h
    rw [Category.comp_id] at h
    exact h
  have hg : (ContinuousCohomology.map φ j 1).hom (toClass A hA c) = 0 := by
    rw [he]
    exact hz
  rw [toClass_map hA hrest φ j c, toClass_zero_iff] at hg
  exact hg

variable {K : Type u} [Field K] [NumberField K]

theorem sha_character_locally_principal (a b : K) (hb : b ≠ 0) (hD : a ^ 2 - 4 * b ≠ 0)
    (z : (C a b).tateShafarevich)
    (c : Crossed (kernelRepresentation (forwardCoefficients a b hb hD)))
    (hlift : (mapOne (inclusion (forwardCoefficients a b hb hD))).hom
      (toClass _ (continuous_kernel_action _ (continuous_point_action _)) c) = z.val) :
    let p := forwardCoefficients a b hb hD
    let isPrincipal := fun {F : Type u} [Field F] [Algebra K F] =>
      ∃ P : (C a b).galoisRepresentation,
        ∀ σ : Field.absoluteGaloisGroup F,
          (inclusion p).hom (c.val (Field.absoluteGaloisGroup.map (algebraMap K F) σ)) =
            (C a b).galoisRepresentation.ρ (Field.absoluteGaloisGroup.map (algebraMap K F) σ) P - P
    (∀ v : InfinitePlace K, @isPrincipal v.Completion _ _) ∧
      (∀ v : HeightOneSpectrum (𝓞 K), @isPrincipal (v.adicCompletion K) _ _) := by
  dsimp only
  constructor
  · intro v
    apply principal_after_restriction (Field.absoluteGaloisGroup.map (algebraMap K v.Completion))
      (inclusion (forwardCoefficients a b hb hD)) (continuous_kernel_action _ (continuous_point_action _))
      (continuous_point_action _) c
    rw [hlift]
    exact (mem_tateShafarevich (fun v : InfinitePlace K => v.Completion)
      (C a b).galoisRepresentation 1 z.val).mp z.property.1 v
  · intro v
    apply principal_after_restriction (Field.absoluteGaloisGroup.map (algebraMap K (v.adicCompletion K)))
      (inclusion (forwardCoefficients a b hb hD)) (continuous_kernel_action _ (continuous_point_action _))
      (continuous_point_action _) c
    rw [hlift]
    exact (mem_tateShafarevich (fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K)
      (C a b).galoisRepresentation 1 z.val).mp z.property.2 v

#print axioms sha_character_locally_principal

end

end BSDDescentLocal
