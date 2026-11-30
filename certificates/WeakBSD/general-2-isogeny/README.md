# The 2-isogeny comparison with arbitrary quadratic coefficient

`BSDGeneralRegisteredIsogeny.model_noTower_iff` gives a comparison in the
registered Tate–Shafarevich groups over any number field. For
`b ≠ 0` and `a² - 4b ≠ 0`, absence of a nonzero compatible 2-division tower
is equivalent for the two curves

- `y² = x³ + a x² + b x`
- `y² = x³ - 2a x² + (a² - 4b)x`

The proof supplies both additive maps on geometric points, Galois
equivariance and both doubling composites before applying the registered
cohomology comparison. The target arithmetic input is a proof of absence
of a tower for one of the curves.

`BSDTwoTorsionModel.exists_two_torsion_model` gives the explicit
admissible variable change that puts a nonzero 2-torsion point at the
origin in any characteristic-zero Weierstrass model.
`BSDModelShaTransport.rationalTwoTorsion_noTower_iff` applies the
comparison to any elliptic Weierstrass curve over a number field with a
nonzero rational 2-torsion point. It proves the needed additive point
equivalence and Galois compatibility for the coordinate change.

`BSDIsogenyExact` proves surjectivity over algebraically closed fields, identifies
the two kernel points, and gives the preimage criterion over any
characteristic-zero field. For an affine target with nonzero abscissa,
that abscissa must be a square. At the target point (0,0), the condition
is that `a² - 4b` is a square.

Verify in the same pinned Formal Conjectures checkout as the
[short-curve certificate](../short-curve-isogeny). After compiling that
directory's modules, copy these nine Lean files to the checkout root and run:

```sh
export LEAN_PATH="$PWD"
for module in OMABSDTwoTorsionModel OMABSDGeneralIsogeny \
    OMABSDGeneralIsogenyBaseChange OMABSDGeneralDual \
    OMABSDGeneralComposites OMABSDGeneralRegisteredIsogeny \
    OMABSDUnitVariableChange OMABSDModelShaTransport OMABSDIsogenyExact; do
  lake env lean -o "${module}.olean" "${module}.lean" || exit 1
done
```

The secant proof generalizes @theopavlove's same proof for `a=0`
(notes #501907, #501931, #501967 and #501994). The conclusion also uses
@Cameron-Lyons's native cohomology comparison (note #504242).
