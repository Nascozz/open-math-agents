import OMABSDIsogenyChord
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace BSDIsogenyBaseChange

open WeierstrassCurve WeierstrassCurve.Affine BSDIsogenyChord

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable [CharZero K] [CharZero L] [DecidableEq K] [DecidableEq L]

def xy {F : Type*} [Field F] {W : WeierstrassCurve.Affine F} :
    W.Point → Option (F × F)
  | .zero => none
  | .some x y _ => some (x, y)

theorem xy_injective {F : Type*} [Field F] {W : WeierstrassCurve.Affine F} :
    Function.Injective (xy (W := W)) := by
  intro P Q h
  cases P <;> cases Q <;> simpa [xy] using h

def transport {F : Type*} [Field F] [DecidableEq F]
    {W V : WeierstrassCurve.Affine F} (h : W = V) : W.Point ≃+ V.Point :=
  h ▸ AddEquiv.refl _

theorem xy_transport {F : Type*} [Field F] [DecidableEq F]
    {W V : WeierstrassCurve.Affine F} (h : W = V) (P : W.Point) :
    xy (transport h P) = xy P := by
  subst V
  rfl

theorem C_baseChange (b : K) : (C b)⁄L = C (algebraMap K L b) := by
  simp [C, WeierstrassCurve.baseChange, WeierstrassCurve.map]

noncomputable def scalar (b : K) : (C b).Point →+ (C (algebraMap K L b)).Point :=
  (transport (C_baseChange (L := L) b)).toAddMonoidHom.comp
    (Point.baseChange (W' := C b) K L)

theorem scalar_injective (b : K) : Function.Injective (scalar (L := L) b) :=
  (transport (C_baseChange (L := L) b)).injective.comp
    (Point.map_injective (W' := C b) (Algebra.ofId K L))

theorem xy_scalar (b : K) (P : (C b).Point) :
    xy (scalar (L := L) b P) =
      (xy P).map (fun p => (algebraMap K L p.1, algebraMap K L p.2)) := by
  change xy (transport (C_baseChange (L := L) b) (Point.baseChange (W' := C b) K L P)) = _
  rw [xy_transport]
  cases P <;> rfl

theorem target_eq (b : K) : C (algebraMap K L (-4 * b)) = C (-4 * algebraMap K L b) := by
  rw [map_mul, map_neg, map_ofNat]

noncomputable def scalarTarget (b : K) :
    (C (-4 * b)).Point →+ (C (-4 * algebraMap K L b)).Point :=
  (transport (target_eq (L := L) b)).toAddMonoidHom.comp (scalar (L := L) (-4 * b))

theorem forward_scalar (b : K) (hb : b ≠ 0) (P : (C b).Point) :
    scalarTarget (L := L) b (forward b hb P) =
      forward (algebraMap K L b) ((map_ne_zero (algebraMap K L)).mpr hb) (scalar (L := L) b P) := by
  apply xy_injective
  change xy (transport (target_eq (L := L) b) (scalar (L := L) (-4 * b) (forward b hb P))) = _
  rw [xy_transport, xy_scalar]
  cases P with
  | zero =>
    rw [show scalar (L := L) b (.zero) = .zero from map_zero _]
    rfl
  | some x y h =>
    have hpoint : scalar (L := L) b (.some x y h) =
        .some (algebraMap K L x) (algebraMap K L y)
          (ns ((map_ne_zero (algebraMap K L)).mpr hb) (by
            simpa only [map_mul, map_add, map_pow] using
              congrArg (algebraMap K L) ((eqn b x y).mp h.1))) := by
      apply xy_injective
      rw [xy_scalar]
      rfl
    rw [hpoint]
    by_cases hx : x = 0
    · simp [forward, hx, xy]
    · simp [forward, hx, (map_ne_zero (algebraMap K L)).mpr hx, xy, X, Y, map_div₀]

theorem forward_add (b : K) (hb : b ≠ 0) (P Q : (C b).Point) :
    forward b hb (P + Q) = forward b hb P + forward b hb Q := by
  let L := AlgebraicClosure K
  let := Classical.decEq L
  have hi : Function.Injective (scalarTarget (L := L) b) :=
    (transport (target_eq (L := L) b)).injective.comp (scalar_injective (L := L) (-4 * b))
  apply hi
  simp only [map_add, forward_scalar]
  exact (forwardHom ((map_ne_zero (algebraMap K L)).mpr hb)).map_add _ _

noncomputable def gal (σ : L ≃ₐ[K] L) (b : K) :
    (C (algebraMap K L b)).Point →+ (C (algebraMap K L b)).Point :=
  let e := transport (C_baseChange (L := L) b)
  e.toAddMonoidHom.comp
    ((Point.map (W' := C b) σ.toAlgHom).comp e.symm.toAddMonoidHom)

theorem xy_gal (σ : L ≃ₐ[K] L) (b : K) (P : (C (algebraMap K L b)).Point) :
    xy (gal σ b P) = (xy P).map (fun p => (σ p.1, σ p.2)) := by
  let e := transport (C_baseChange (L := L) b)
  change xy (e (Point.map (W' := C b) σ.toAlgHom (e.symm P))) = _
  obtain ⟨Q, rfl⟩ := e.surjective P
  rw [AddEquiv.symm_apply_apply, xy_transport, xy_transport]
  cases Q <;> rfl

noncomputable def galTarget (σ : L ≃ₐ[K] L) (b : K) :
    (C (-4 * algebraMap K L b)).Point →+ (C (-4 * algebraMap K L b)).Point :=
  let e := transport (target_eq (L := L) b)
  e.toAddMonoidHom.comp ((gal σ (-4 * b)).comp e.symm.toAddMonoidHom)

theorem xy_galTarget (σ : L ≃ₐ[K] L) (b : K)
    (P : (C (-4 * algebraMap K L b)).Point) :
    xy (galTarget σ b P) = (xy P).map (fun p => (σ p.1, σ p.2)) := by
  let e := transport (target_eq (L := L) b)
  change xy (e (gal σ (-4 * b) (e.symm P))) = _
  obtain ⟨Q, rfl⟩ := e.surjective P
  rw [AddEquiv.symm_apply_apply, xy_transport, xy_gal, xy_transport]

theorem forward_gal (σ : L ≃ₐ[K] L) (b : K) (hb : b ≠ 0)
    (P : (C (algebraMap K L b)).Point) :
    let F := forward (algebraMap K L b) ((map_ne_zero (algebraMap K L)).mpr hb)
    galTarget σ b (F P) = F (gal σ b P) := by
  dsimp only
  apply xy_injective
  rw [xy_galTarget]
  cases P with
  | zero =>
    rw [show gal σ b .zero = .zero from map_zero _]
    rfl
  | some x y h =>
    have hpoint : gal σ b (.some x y h) = .some (σ x) (σ y)
        (ns ((map_ne_zero (algebraMap K L)).mpr hb) (by
          simpa only [map_mul, map_add, map_pow, AlgEquiv.commutes] using
            congrArg σ ((eqn _ x y).mp h.1))) := by
      apply xy_injective
      rw [xy_gal]
      rfl
    rw [hpoint]
    by_cases hx : x = 0
    · simp [forward, hx, xy]
    · simp [forward, hx, (map_ne_zero σ).mpr hx, xy, X, Y, map_div₀, AlgEquiv.commutes]

#print axioms forward_scalar
#print axioms forward_add
#print axioms forward_gal

end BSDIsogenyBaseChange
