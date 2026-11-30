import Mathlib.RepresentationTheory.Homological.ContCohomology.LowDegree
import Mathlib.Tactic.Group

namespace BSDContinuousCrossed

open CategoryTheory ContRepresentation ContinuousCohomology TopRep

variable {k G : Type*} [Ring k] [TopologicalSpace k] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] (X : TopRep k G)

abbrev Cochain0 := (homogeneousCochains X).X 0
abbrev Cochain1 := (homogeneousCochains X).X 1
abbrev Cochain2 := (homogeneousCochains X).X 2

def ev0 (f : Cochain0 X) (x : G) : X := f.1 x

def ev1 (f : Cochain1 X) (x y : G) : X := f.1 x y

def ev2 (f : Cochain2 X) (x y z : G) : X := f.1 x y z

theorem ev1_d0 (f : Cochain0 X) (x y : G) :
    ev1 X (((homogeneousCochains X).d 0 1).hom f) x y =
      ev0 X f y - ev0 X f x := by
  unfold ev1 ev0
  rw [homogeneousCochains.d_apply]
  simp [d_succ, d_zero, hom_sub, ContIntertwiningMap.sub_apply]

theorem ev2_d1 (f : Cochain1 X) (x y z : G) :
    ev2 X (((homogeneousCochains X).d 1 2).hom f) x y z =
      ev1 X f y z - ev1 X f x z + ev1 X f x y := by
  unfold ev2 ev1
  rw [homogeneousCochains.d_apply]
  simp [d_succ, d_zero, hom_sub, ContIntertwiningMap.sub_apply] <;> abel

theorem diagonal0 (f : Cochain0 X) (g x : G) :
    ev0 X f (g * x) = X.ρ g (ev0 X f x) := by
  have hi := DFunLike.ext_iff.1 (f.2 g) (g * x)
  simpa [ev0, ← mul_assoc] using hi.symm

theorem diagonal1 (f : Cochain1 X) (g x y : G) :
    ev1 X f (g * x) (g * y) = X.ρ g (ev1 X f x y) := by
  have hi := DFunLike.ext_iff.1 (DFunLike.ext_iff.1 (f.2 g) (g * x)) (g * y)
  simpa [ev1, ← mul_assoc] using hi.symm

/-- Evaluate at first coordinate one to read an inhomogeneous cocycle. -/
def crossed (f : Cochain1 X) : C(G, X) := f.1 1

theorem crossed_mul (f : Cochain1 X) (hf : ((homogeneousCochains X).d 1 2).hom f = 0)
    (x y : G) :
    crossed X f (x * y) = crossed X f x + X.ρ x (crossed X f y) := by
  have he := ev2_d1 X f 1 x (x * y)
  rw [hf] at he
  have hd := diagonal1 X f x 1 y
  rw [mul_one] at hd
  change 0 = ev1 X f x (x * y) - ev1 X f 1 (x * y) + ev1 X f 1 x at he
  rw [hd] at he
  change ev1 X f 1 (x * y) = ev1 X f 1 x + X.ρ x (ev1 X f 1 y)
  apply sub_eq_zero.mp
  calc
    _ = -(X.ρ x (ev1 X f 1 y) - ev1 X f 1 (x * y) + ev1 X f 1 x) := by abel
    _ = 0 := by rw [← he, neg_zero]

theorem crossed_boundary (f : Cochain0 X) (g : G) :
    crossed X (((homogeneousCochains X).d 0 1).hom f) g =
      X.ρ g (ev0 X f 1) - ev0 X f 1 := by
  change ev1 X (((homogeneousCochains X).d 0 1).hom f) 1 g = _
  rw [ev1_d0]
  simpa using congrArg (fun z : X => z - ev0 X f 1) (diagonal0 X f g 1)

theorem crossed_injective : Function.Injective (crossed X) := by
  intro f h hEq
  apply Subtype.ext
  ext x y
  have hf := diagonal1 X f x 1 (x⁻¹ * y)
  have hh := diagonal1 X h x 1 (x⁻¹ * y)
  simp only [mul_one, mul_inv_cancel_left] at hf hh
  change ev1 X f x y = ev1 X h x y
  rw [hf, hh]
  exact congrArg (fun F : C(G, X) => X.ρ x (F (x⁻¹ * y))) hEq

variable (hρ : Continuous (fun p : G × X => X.ρ p.1 p.2))

private theorem action_mul (g h : G) (v : X) :
    X.ρ (g * h) v = X.ρ g (X.ρ h v) := by
  rw [map_mul]
  rfl

/-- Recover the invariant homogeneous cochain from a continuous inhomogeneous cochain. -/
def homogeneous (f : C(G, X)) : Cochain1 X := by
  let F : C(G × G, X) :=
    ⟨fun p => X.ρ p.1 (f (p.1⁻¹ * p.2)),
      hρ.comp (continuous_fst.prodMk (f.continuous.comp
        (continuous_fst.inv.mul continuous_snd)))⟩
  refine ⟨F.curry, ?_⟩
  intro g
  ext x y
  change X.ρ g (X.ρ (g⁻¹ * x) (f ((g⁻¹ * x)⁻¹ * (g⁻¹ * y)))) =
    X.ρ x (f (x⁻¹ * y))
  rw [show (g⁻¹ * x)⁻¹ * (g⁻¹ * y) = x⁻¹ * y by group]
  rw [← action_mul]
  simp [← mul_assoc]

theorem ev1_homogeneous (f : C(G, X)) (x y : G) :
    ev1 X (homogeneous X hρ f) x y = X.ρ x (f (x⁻¹ * y)) := rfl

theorem crossed_homogeneous (f : C(G, X)) :
    crossed X (homogeneous X hρ f) = f := by
  ext x
  change X.ρ 1 (f (1⁻¹ * x)) = f x
  simp

theorem homogeneous_cocycle (f : C(G, X))
    (hf : ∀ x y, f (x * y) = f x + X.ρ x (f y)) :
    ((homogeneousCochains X).d 1 2).hom (homogeneous X hρ f) = 0 := by
  apply Subtype.ext
  ext x y z
  change ev2 X (((homogeneousCochains X).d 1 2).hom (homogeneous X hρ f)) x y z = 0
  rw [ev2_d1]
  simp only [ev1_homogeneous]
  have h := hf (x⁻¹ * y) (y⁻¹ * z)
  rw [show (x⁻¹ * y) * (y⁻¹ * z) = x⁻¹ * z by group] at h
  rw [h, map_add, ← action_mul,
    show x * (x⁻¹ * y) = y by group]
  abel

def homogeneous0 (v : X) : Cochain0 X := by
  let F : C(G, X) := ⟨fun g => X.ρ g v, hρ.comp (continuous_id.prodMk continuous_const)⟩
  refine ⟨F, ?_⟩
  intro g
  ext x
  change X.ρ g (X.ρ (g⁻¹ * x) v) = X.ρ x v
  rw [← action_mul]
  simp [← mul_assoc]

theorem crossed_principal (v : X) (g : G) :
    crossed X (((homogeneousCochains X).d 0 1).hom (homogeneous0 X hρ v)) g =
      X.ρ g v - v := by
  rw [crossed_boundary]
  change X.ρ g (X.ρ 1 v) - X.ρ 1 v = _
  simp

#print axioms crossed_mul
#print axioms crossed_boundary
#print axioms crossed_injective
#print axioms crossed_homogeneous
#print axioms homogeneous_cocycle
#print axioms crossed_principal

end BSDContinuousCrossed
