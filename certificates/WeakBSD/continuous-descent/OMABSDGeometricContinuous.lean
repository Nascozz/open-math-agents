import FormalConjecturesForMathlib.AlgebraicGeometry.EllipticCurve.TateShafarevich

namespace BSDGeometricContinuous

open WeierstrassCurve WeierstrassCurve.Affine Filter
open scoped Classical Pointwise Topology

variable {K : Type*} [Field K]

local notation "L" => AlgebraicClosure K
local notation "G" => Field.absoluteGaloisGroup K

theorem eventually_eval_eq (σ : G) (x : L) :
    ∀ᶠ τ : G in 𝓝 σ, τ.toAlgHom x = σ.toAlgHom x := by
  let S := MulAction.stabilizer (Gal(L/K)) x
  have hS : IsOpen (S : Set (Gal(L/K))) := stabilizer_isOpen_of_isIntegral x
  let σ' : Gal(L/K) := σ
  have hmem : σ' ∈ σ' • (S : Set (Gal(L/K))) := by
    rw [mem_leftCoset_iff]
    simp
  have hnear := (hS.leftCoset σ').mem_nhds hmem
  change ∀ᶠ τ : Gal(L/K) in 𝓝 σ', (τ : Gal(L/K)) x = σ' x
  filter_upwards [hnear] with τ ht
  have hs : σ'⁻¹ * τ ∈ S := (mem_leftCoset_iff _).mp ht
  change σ'⁻¹ (τ x) = x at hs
  simpa using congrArg σ' hs

theorem continuous_point_action (W : WeierstrassCurve.Affine K) :
    Continuous (fun p : G × W.galoisRepresentation.V => W.galoisRepresentation.ρ p.1 p.2) := by
  letI : DiscreteTopology W.galoisRepresentation.V := ⟨rfl⟩
  rw [continuous_iff_continuousAt]
  rintro ⟨σ,P⟩
  rw [continuousAt_prod_of_discrete_right]
  letI : TopologicalSpace (W⁄L).Point := ⊥
  change ContinuousAt (fun τ : G => Point.map (W' := W) τ.toAlgHom P) σ
  have he : (fun τ : G => Point.map (W' := W) τ.toAlgHom P) =ᶠ[𝓝 σ]
      fun _ => Point.map (W' := W) σ.toAlgHom P := by
    cases P with
    | zero => exact Eventually.of_forall (fun _ => rfl)
    | some x y h =>
      filter_upwards [eventually_eval_eq σ x, eventually_eval_eq σ y] with τ hx hy
      simp only [Point.map_some, Point.some.injEq]
      exact ⟨hx, hy⟩
  exact tendsto_const_nhds.congr' he.symm

#print axioms continuous_point_action

end BSDGeometricContinuous
