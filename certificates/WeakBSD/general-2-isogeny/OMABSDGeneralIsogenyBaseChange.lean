import OMABSDGeneralIsogeny
import OMABSDIsogenyBaseChange
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace BSDGeneralIsogenyBaseChange

open WeierstrassCurve WeierstrassCurve.Affine BSDGeneralIsogeny BSDTwoTorsionModel

open BSDIsogenyBaseChange (xy xy_injective transport xy_transport)

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable [CharZero K] [CharZero L] [DecidableEq K] [DecidableEq L]

theorem C_baseChange (a b : K) : (C a b)⁄L = C (algebraMap K L a) (algebraMap K L b) := by
  simp [C, model, WeierstrassCurve.baseChange, WeierstrassCurve.map]

noncomputable def scalar (a b : K) : (C a b).Point →+ (C (algebraMap K L a) (algebraMap K L b)).Point :=
  (transport (C_baseChange (L := L) a b)).toAddMonoidHom.comp
    (Point.baseChange (W' := C a b) K L)

theorem scalar_injective (a b : K) : Function.Injective (scalar (L := L) a b) :=
  (transport (C_baseChange (L := L) a b)).injective.comp
    (Point.map_injective (W' := C a b) (Algebra.ofId K L))

theorem xy_scalar (a b : K) (P : (C a b).Point) :
    xy (scalar (L := L) a b P) =
      (xy P).map (fun p => (algebraMap K L p.1, algebraMap K L p.2)) := by
  change xy (transport (C_baseChange (L := L) a b) (Point.baseChange (W' := C a b) K L P)) = _
  rw [xy_transport]
  cases P <;> rfl

theorem target_eq (a b : K) : C (algebraMap K L (-2 * a)) (algebraMap K L (a ^ 2 - 4 * b)) = C (-2 * algebraMap K L a) ((algebraMap K L a) ^ 2 - 4 * algebraMap K L b) := by
  simp only [map_mul, map_neg, map_ofNat, map_sub, map_pow]

noncomputable def scalarTarget (a b : K) :
    (C (-2 * a) (a ^ 2 - 4 * b)).Point →+ (C (-2 * algebraMap K L a) ((algebraMap K L a) ^ 2 - 4 * algebraMap K L b)).Point :=
  (transport (target_eq (L := L) a b)).toAddMonoidHom.comp (scalar (L := L) (-2 * a) (a ^ 2 - 4 * b))

theorem forward_scalar (a b : K) (hb : b ≠ 0) (hΔ : a ^ 2 - 4 * b ≠ 0) (P : (C a b).Point) :
    scalarTarget (L := L) a b (forward a b hb hΔ P) =
      forward (algebraMap K L a) (algebraMap K L b) ((map_ne_zero (algebraMap K L)).mpr hb)
        (by simpa only [map_sub, map_pow, map_mul, map_ofNat] using (map_ne_zero (algebraMap K L)).mpr hΔ) (scalar (L := L) a b P) := by
  apply xy_injective
  change xy (transport (target_eq (L := L) a b) (scalar (L := L) (-2 * a) (a ^ 2 - 4 * b) (forward a b hb hΔ P))) = _
  rw [xy_transport, xy_scalar]
  cases P with
  | zero =>
    rw [show scalar (L := L) a b (.zero) = .zero from map_zero _]
    rfl
  | some x y h =>
    letI : (C (algebraMap K L a) (algebraMap K L b)).IsElliptic :=
      (model_elliptic_iff ..).mpr ⟨(map_ne_zero (algebraMap K L)).mpr hb, by
        simpa only [map_sub, map_pow, map_mul, map_ofNat] using (map_ne_zero (algebraMap K L)).mpr hΔ⟩
    have hpoint : scalar (L := L) a b (.some x y h) =
        .some (algebraMap K L x) (algebraMap K L y)
          (ns (by
            simpa only [map_mul, map_add, map_pow] using
              congrArg (algebraMap K L) ((model_equation a b x y).mp h.1))) := by
      apply xy_injective
      rw [xy_scalar]
      rfl
    rw [hpoint]
    by_cases hx : x = 0
    · simp [forward, hx, xy]
    · simp [forward, hx, (map_ne_zero (algebraMap K L)).mpr hx, xy, X, Y, map_div₀]

theorem forward_add (a b : K) (hb : b ≠ 0) (hΔ : a ^ 2 - 4 * b ≠ 0) (P Q : (C a b).Point) :
    forward a b hb hΔ (P + Q) = forward a b hb hΔ P + forward a b hb hΔ Q := by
  let L := AlgebraicClosure K
  let := Classical.decEq L
  have hi : Function.Injective (scalarTarget (L := L) a b) :=
    (transport (target_eq (L := L) a b)).injective.comp (scalar_injective (L := L) (-2 * a) (a ^ 2 - 4 * b))
  apply hi
  simp only [map_add, forward_scalar]
  exact (forwardHom ((map_ne_zero (algebraMap K L)).mpr hb) (by
    simpa only [map_sub, map_pow, map_mul, map_ofNat] using (map_ne_zero (algebraMap K L)).mpr hΔ)).map_add _ _

noncomputable def gal (σ : L ≃ₐ[K] L) (a b : K) :
    (C (algebraMap K L a) (algebraMap K L b)).Point →+ (C (algebraMap K L a) (algebraMap K L b)).Point :=
  let e := transport (C_baseChange (L := L) a b)
  e.toAddMonoidHom.comp
    ((Point.map (W' := C a b) σ.toAlgHom).comp e.symm.toAddMonoidHom)

theorem xy_gal (σ : L ≃ₐ[K] L) (a b : K) (P : (C (algebraMap K L a) (algebraMap K L b)).Point) :
    xy (gal σ a b P) = (xy P).map (fun p => (σ p.1, σ p.2)) := by
  let e := transport (C_baseChange (L := L) a b)
  change xy (e (Point.map (W' := C a b) σ.toAlgHom (e.symm P))) = _
  obtain ⟨Q, rfl⟩ := e.surjective P
  rw [AddEquiv.symm_apply_apply, xy_transport, xy_transport]
  cases Q <;> rfl

noncomputable def galTarget (σ : L ≃ₐ[K] L) (a b : K) :
    (C (-2 * algebraMap K L a) ((algebraMap K L a) ^ 2 - 4 * algebraMap K L b)).Point →+ (C (-2 * algebraMap K L a) ((algebraMap K L a) ^ 2 - 4 * algebraMap K L b)).Point :=
  let e := transport (target_eq (L := L) a b)
  e.toAddMonoidHom.comp ((gal σ (-2 * a) (a ^ 2 - 4 * b)).comp e.symm.toAddMonoidHom)

theorem xy_galTarget (σ : L ≃ₐ[K] L) (a b : K)
    (P : (C (-2 * algebraMap K L a) ((algebraMap K L a) ^ 2 - 4 * algebraMap K L b)).Point) :
    xy (galTarget σ a b P) = (xy P).map (fun p => (σ p.1, σ p.2)) := by
  let e := transport (target_eq (L := L) a b)
  change xy (e (gal σ (-2 * a) (a ^ 2 - 4 * b) (e.symm P))) = _
  obtain ⟨Q, rfl⟩ := e.surjective P
  rw [AddEquiv.symm_apply_apply, xy_transport, xy_gal, xy_transport]

theorem forward_gal (σ : L ≃ₐ[K] L) (a b : K) (hb : b ≠ 0) (hΔ : a ^ 2 - 4 * b ≠ 0)
    (P : (C (algebraMap K L a) (algebraMap K L b)).Point) :
    let F := forward (algebraMap K L a) (algebraMap K L b) ((map_ne_zero (algebraMap K L)).mpr hb)
        (by simpa only [map_sub, map_pow, map_mul, map_ofNat] using (map_ne_zero (algebraMap K L)).mpr hΔ)
    galTarget σ a b (F P) = F (gal σ a b P) := by
  dsimp only
  apply xy_injective
  rw [xy_galTarget]
  cases P with
  | zero =>
    rw [show gal σ a b .zero = .zero from map_zero _]
    rfl
  | some x y h =>
    letI : (C (algebraMap K L a) (algebraMap K L b)).IsElliptic :=
      (model_elliptic_iff ..).mpr ⟨(map_ne_zero (algebraMap K L)).mpr hb, by
        simpa only [map_sub, map_pow, map_mul, map_ofNat] using (map_ne_zero (algebraMap K L)).mpr hΔ⟩
    have hpoint : gal σ a b (.some x y h) = .some (σ x) (σ y)
        (ns (by
          simpa only [map_mul, map_add, map_pow, AlgEquiv.commutes] using
            congrArg σ ((model_equation _ _ x y).mp h.1))) := by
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

end BSDGeneralIsogenyBaseChange
