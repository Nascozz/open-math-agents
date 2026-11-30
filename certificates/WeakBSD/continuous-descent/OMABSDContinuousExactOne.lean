import OMABSDCrossedNaturality

namespace BSDContinuousExactOne

open CategoryTheory ContinuousCohomology TopRep ContRepresentation
open BSDCrossedClasses BSDCrossedNaturality

noncomputable section

variable {k G : Type*} [Ring k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A B C : TopRep k G}

abbrev mapOne (f : A ⟶ B) :=
  ContinuousCohomology.map (ContinuousMonoidHom.id G) f 1

/-- Exactness at the middle term in degree one for discrete coefficients. -/
theorem mapOne_eq_zero_iff [DiscreteTopology B.V] (i : A ⟶ B) (p : B ⟶ C)
    (hi : Function.Injective i.hom) (hp : Function.Surjective p.hom)
    (he : ∀ b : B, p.hom b = 0 ↔ ∃ a : A, i.hom a = b)
    (hA : Continuous (fun z : G × A => A.ρ z.1 z.2))
    (hB : Continuous (fun z : G × B => B.ρ z.1 z.2))
    (hC : Continuous (fun z : G × C => C.ρ z.1 z.2))
    (z : continuousCohomology 1 B) :
    (mapOne p).hom z = 0 ↔ ∃ w : continuousCohomology 1 A, (mapOne i).hom w = z := by
  constructor
  · intro hz
    obtain ⟨f, rfl⟩ := toClass_surjective B hB z
    rw [mapOne, toClass_map (X := B) (Y := C) hB hC (ContinuousMonoidHom.id G) p f,
      toClass_zero_iff] at hz
    obtain ⟨v, hv⟩ := hz
    obtain ⟨u, hu⟩ := hp v
    let r := subCrossed B f (principal B hB u)
    have hr (g : G) : p.hom (r.val g) = 0 := by
      have h := hv g
      change p.hom (f.val g) = C.ρ g v - v at h
      change p.hom (f.val g - (B.ρ g u - u)) = 0
      rw [map_sub, map_sub, p.hom.isIntertwining, hu, h, sub_self]
    let X := {b : B // p.hom b = 0}
    let s : X → A := fun b => ((he b.val).mp b.property).choose
    have hs (b : X) : i.hom (s b) = b.val :=
      ((he b.val).mp b.property).choose_spec
    have hscont : Continuous s := continuous_of_discreteTopology
    have hrcont : Continuous (fun g => (⟨r.val g, hr g⟩ : X)) :=
      r.val.continuous.subtype_mk hr
    let lift : C(G, A) :=
      ⟨s ∘ (fun g => (⟨r.val g, hr g⟩ : X)), hscont.comp hrcont⟩
    have hlift (g : G) : i.hom (lift g) = r.val g := hs ⟨r.val g, hr g⟩
    let F : Crossed A := ⟨lift, by
      intro x y
      apply hi
      rw [hlift, map_add, i.hom.isIntertwining, hlift, hlift]
      exact r.property x y⟩
    have hm : mapCrossed (ContinuousMonoidHom.id G) i F = r := by
      apply Subtype.ext
      ext g
      exact hlift g
    refine ⟨toClass A hA F, ?_⟩
    rw [mapOne, toClass_map (X := A) (Y := B) hA hB (ContinuousMonoidHom.id G) i F,
      hm, toClass_sub]
    have h0 : toClass B hB (principal B hB u) = 0 :=
      (toClass_zero_iff B hB _).mpr ⟨u, fun _ => rfl⟩
    rw [h0, sub_zero]
  · rintro ⟨w, rfl⟩
    obtain ⟨f, rfl⟩ := toClass_surjective A hA w
    rw [mapOne, mapOne, toClass_map (X := A) (Y := B) hA hB (ContinuousMonoidHom.id G) i f,
      toClass_map (X := B) (Y := C) hB hC (ContinuousMonoidHom.id G) p _, toClass_zero_iff]
    refine ⟨0, fun g => ?_⟩
    change p.hom (i.hom (f.val g)) = C.ρ g 0 - 0
    simpa using (he (i.hom (f.val g))).mpr ⟨f.val g, rfl⟩

#print axioms mapOne_eq_zero_iff

end

end BSDContinuousExactOne
