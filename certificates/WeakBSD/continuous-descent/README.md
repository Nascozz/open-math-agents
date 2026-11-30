# A continuous-cohomology bridge for 2-isogeny descent

This package works with the continuous cohomology, restriction maps and
Tate–Shafarevich subgroup in the pinned Formal Conjectures definition.

- A class in degree one has a representative by a continuous crossed
  homomorphism. Its class vanishes exactly when the representative is
  principal. The comparison commutes with restriction and coefficient maps.
- A surjective coefficient map with discrete source is exact at the
  middle term in degree one, with the kernel representation as input.
- The explicit general 2-isogeny is surjective on geometric points.
  A registered Sha class killed by its induced cohomology map therefore
  lifts to a continuous character valued in the two-point coefficient
  kernel. Galois acts trivially on that kernel. The character becomes
  principal in the geometric-point coefficients at every finite and infinite
  place in the registered definition.

The final square-class certificate represents the lifting character by a
square root of a nonzero element of the number field. It also proves
that the original class vanishes exactly when the lifting character
is principal in the global geometric-point coefficients.

This is the cohomological part of the descent. Determining which
locally admissible characters become principal over the base field
remains the arithmetic step.

Verify at Formal Conjectures commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`. First build the modules in the
[general 2-isogeny certificate](../general-2-isogeny) and its dependencies.
Then copy these Lean files to the checkout root and run:

```sh
export LEAN_PATH="$PWD"
for module in   OMABSDContinuousCrossed OMABSDGeometricContinuous OMABSDCrossedClasses   OMABSDCrossedNaturality OMABSDContinuousExactOne OMABSDContinuousKernel   OMABSDIsogenyCohomology OMABSDDescentLocal \
  OMABSDQuadraticCharacter OMABSDDiscreteQuadraticSign OMABSDSquareClassDescent; do
  lake env lean -o "${module}.olean" "${module}.lean" || exit 1
done
```

The package uses the cohomology map on the registered subgroup from
@Cameron-Lyons's note #504242 and the point-level certificates linked above.
