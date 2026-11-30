import OMABSDContinuousExactOne

namespace BSDContinuousKernel

open CategoryTheory ContinuousCohomology TopRep ContRepresentation
open BSDContinuousExactOne

noncomputable section

variable {k G : Type*} [Ring k] [TopologicalSpace k] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G]
  {B C : TopRep k G}

abbrev kernel (p : B ⟶ C) : Submodule k B := p.hom.toContinuousLinearMap.ker

private theorem invariant (p : B ⟶ C) (g : G) (b : B) (hb : b ∈ kernel p) :
    B.ρ g b ∈ kernel p := by
  change p.hom b = 0 at hb
  change p.hom (B.ρ g b) = 0
  rw [p.hom.isIntertwining, hb, map_zero]

def kernelRepresentation (p : B ⟶ C) : TopRep k G :=
  .of (.ofMonoidHom {
    toFun := fun g => (B.ρ g).restrict (fun b hb => invariant p g b hb)
    map_one' := by
      ext ⟨b, hb⟩
      change _ = b
      simp [ContinuousLinearMap.coe_restrict_apply]
    map_mul' g h := by
      ext ⟨b, hb⟩
      change B.ρ (g * h) b = B.ρ g (B.ρ h b)
      rw [map_mul]
      rfl
  })

def inclusion (p : B ⟶ C) : kernelRepresentation p ⟶ B :=
  TopRep.ofHom {
    toContinuousLinearMap := ⟨Submodule.subtype _, continuous_subtype_val⟩
    isIntertwining' _ := by ext ⟨b, hb⟩; rfl
  }

theorem inclusion_apply (p : B ⟶ C) (b : kernelRepresentation p) :
    (inclusion p).hom b = b.val := rfl

theorem continuous_kernel_action (p : B ⟶ C)
    (hB : Continuous (fun z : G × B => B.ρ z.1 z.2)) :
    Continuous (fun z : G × kernelRepresentation p => (kernelRepresentation p).ρ z.1 z.2) := by
  have h : Continuous (fun z : G × kernelRepresentation p => B.ρ z.1 z.2.val) :=
    hB.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  exact h.subtype_mk (fun z => invariant p z.1 z.2.val z.2.property)

theorem mapOne_kernel_eq_zero_iff [DiscreteTopology B.V] (p : B ⟶ C)
    (hp : Function.Surjective p.hom)
    (hB : Continuous (fun z : G × B => B.ρ z.1 z.2))
    (hC : Continuous (fun z : G × C => C.ρ z.1 z.2))
    (z : continuousCohomology 1 B) :
    (mapOne p).hom z = 0 ↔
      ∃ w : continuousCohomology 1 (kernelRepresentation p), (mapOne (inclusion p)).hom w = z := by
  refine mapOne_eq_zero_iff (inclusion p) p ?_ hp (fun b => ?_) (continuous_kernel_action p hB) hB hC z
  · exact Subtype.val_injective
  · exact ⟨fun hb => ⟨⟨b, hb⟩, rfl⟩, fun ⟨w, hw⟩ => hw ▸ w.property⟩

#print axioms mapOne_kernel_eq_zero_iff

end

end BSDContinuousKernel
