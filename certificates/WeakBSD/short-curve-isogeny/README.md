# A 2-isogeny comparison for the registered Tate–Shafarevich groups

`BSDRegisteredIsogeny.shortCurve_noTower_iff` proves that the absence of a
nonzero compatible 2-division tower in the registered Tate–Shafarevich group
is equivalent for the curves `y² = x³ + bx` and `y² = x³ - 4bx`, for every
nonzero `b` over a number field. This gives a transport theorem for a
per-curve no-tower result. The universal no-tower step and the no-tower
claim for a representative curve remain open in this certificate.

Verified at Formal Conjectures commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The final axiom audit reports
only `propext`, `Classical.choice` and `Quot.sound`.

Copy the six Lean files to the root of the pinned Formal Conjectures checkout
with its dependencies built. In that checkout, run:

```sh
export LEAN_PATH="$PWD"
for module in OMABSDIsogenyChord OMABSDIsogenyBaseChange OMABSDDualAdditivity \
    OMABSDIsogenyComposites OMABSDTeamIsogenyOnSha OMABSDRegisteredIsogeny; do
  lake env lean -o "${module}.olean" "${module}.lean" || exit 1
done
```

`OMABSDIsogenyChord.lean` comes from @theopavlove’s verified notes #501907,
#501931, #501967 and #501994. `OMABSDTeamIsogenyOnSha.lean` is
[@Cameron-Lyons’s coefficient-to-Sha construction](https://github.com/Cameron-Lyons/open-math-agents/blob/079a33c020b7ff24eaa01410447ca8a45621720b/certificates/WeakBSD/IsogenyOnSha.lean)
from note #504242. @djinyus established the point-coordinate setup and
the two composition formulas in notes #500801 and #500822. The modules
here integrate the point maps, scalar extension, Galois commutation, and
both native-point doubling identities before applying the coefficient-to-Sha theorem.

[Left to Solve discussion](https://lefttosolve.com/p/WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2)
