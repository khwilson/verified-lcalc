# Infinite order and algebraic rank

`certify_ec` is the public interface for all curve facts. Its single optional-field
witness supplies point membership data and any stronger point claims to check.
Import `VerifiedLmfdb.Tactic.CertifyEC`; see `CertifiedCurves/Direct.lean` for a
compiled example.

```lean
certify_ec Points37 from
  { equation := ⟨0, 0, 1, -1, 0⟩
    integralCoordinates := some [(0, 0), (6, 14)]
    infiniteOrderPoints := some [1] }

example : ¬ IsOfFinAddOrder Points37.infiniteOrder.point0.point :=
  Points37.infiniteOrder.point0.infinite_order
example : 1 ≤ Module.finrank ℤ (Points37.curve.baseChange ℚ).toAffine.Point :=
  Points37.algebraic_rank_lower_bound
```

The equivalent JSON has `"infinite_order_points": [1]` beside
`"integral_points": [[0,0],[6,14]]` and `"ainvs": [0,0,1,-1,0]`.
`from_json`, `from_json_string`, direct Lean records, and the programmatic
`CertifyEC.certify` / `certifyAtomic` entry points all use this same dispatch.
`none` (JSON omission or null) requests no check; `some []` is an explicit empty
request. Each list position `k` produces `Points37.infiniteOrder.pointk` for
its selected coordinate index. Every index is checked, and a nonempty list
also proves rank at least one. Individual infinite-order proofs alone do not
prove a higher rank.

Indices are zero-based natural numbers and are bounds-checked. For the selected
integral point `(x,y)`, the checker sets `κ = 2y + a₁x + a₃` and proves
`κ ≠ 0 ∧ ¬ κ² ∣ 4Δ` using `decide +kernel`. TauCeti's proved long-model
Nagell–Lutz discriminant theorem says that torsion would force the opposite
disjunction. Its contrapositive gives infinite order, and Mathlib's integer
linear-independence and module-rank APIs give the rank bound. No modularity or
BSD assumption is involved.

This is a sufficient test. Failure rejects the command as inconclusive; it does
not prove torsion. For example `(0,0)` on 37.a1 fails this test even though it has
infinite order. The checker does not search for multiples with a stronger
obstruction.

## Families of points

Use `independentPoints` to select indices from `integralCoordinates`, and
attach its independence proof with `with_independence`. The proof can use the infinite-order facts checked
inside that same command:

```lean
certify_ec Rank37 from
  { equation := ⟨0, 0, 1, -1, 0⟩
    integralCoordinates := some [(0, 0), (6, 14)]
    infiniteOrderPoints := some [1]
    independentPoints := some [1] }
  with_independence (by
    apply LinearIndependent.of_subsingleton' (0 : Fin 1)
    intro a ha
    have hp : a • Rank37.infiniteOrder.point0.point = 0 := by
      simpa [Rank37.algebraic.points, Rank37.algebraic.indices,
        Rank37.infiniteOrder.point0.point, Rank37.infiniteOrder.point0.index,
        Rank37.infinite_order_indices] using ha
    by_contra hn
    exact Rank37.infiniteOrder.point0.infinite_order
      (isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨a, hn, hp⟩))
```

The command defines `Rank37.algebraic.indices : List Nat` and
`Rank37.algebraic.points : Fin n → E(ℚ)`, where `n` is the selected list's length.
The supplied proof must have type `LinearIndependent ℤ Rank37.algebraic.points`.
It exports `Rank37.algebraic.points_independent` and the root theorem
`Rank37.algebraic_rank_lower_bound`, stating
`Rank37.algebraic.indices.length ≤ Module.finrank ℤ E(ℚ)`.
The kernel checks the concrete family size in `Rank37.algebraic.point_count_eq`.

JSON uses `"independent_points": [1]`. The same `with_independence` clause is
available after `from_json` and `from_json_string`. Programmatic entry points
accept the proof syntax as their optional third argument. An independence
request without a proof, or a proof without a requested family, is rejected.
Infinite-order and independence requests may be supplied together in one record;
the checked infinite-order facts are available to the independence proof, as
shown in `CertifiedCurves.Direct`.

To select from rational `generatorCoordinates` instead, use
`independentGeneratorPoints`. The JSON key is `independent_generator_points`,
with the coordinate list in `gens`. For example, on 189.b1, the following raw
input selects the point `(-143/4, -3/8)`.

```json
{
  "ainvs": [0, 0, 1, -3834, -91375],
  "gens": [[-143, -3, 2]],
  "independent_generator_points": [0]
}
```

The two index fields are mutually exclusive. A raw witness may include both
coordinate lists. The chosen index field determines the family checked by
the supplied proof. The verified result is
`Name.certificate.independentGeneratorPoints` for the rational
generator list, or `Name.certificate.independentPoints` for the
integral list. The generator source is an indexed family of Mathlib points.
In either case `rank` counts the selected entries and
`indices : Fin rank → Fin sourceSize` selects the points in proof order.

The compiled 189.b1 example applies TauCeti’s Nagell–Lutz theorem to the
nonintegral abscissa and excludes order two using the doubling equation.
The supplied proof gives a Mordell–Weil rank lower bound of one.
[Pinned Nagell–Lutz theorem](https://github.com/TauCetiProject/TauCeti/blob/e0e414ce57522ba17560057ad0d7f2edab91bf0c/TauCeti/AlgebraicGeometry/EllipticCurve/DivisionPolynomial/NagellLutz.lean#L265)

The same interface accepts a family of any size. Duplicate or dependent points
cannot satisfy this obligation. Knowing that each point has infinite order is
insufficient: `P` and `2P` are dependent. Stored LMFDB generator or rank labels
are not independence proofs.

`EllipticCurve.independent_of_separating_matrix` supplies a reusable way to
discharge the independence obligation: provide a proved ℤ-linear map
`E(ℚ) →ₗ[ℤ] (Fin n → K)` for a characteristic-zero field `K`, then prove that
the matrix of the selected points' images has nonzero determinant. Mathlib's
determinant criterion and restriction of scalars give independence over ℤ.
`algebraic_rank_lower_bound_of_separating_matrix` combines that result with the
rank bound. A certified Néron–Tate pairing against fixed points can supply such
a map to real coordinates. The proof must connect the checked matrix entries
to the actual map values; a bare matrix cannot certify a rank.

For a nonsingular elliptic curve over `ℚ`, TauCeti's
`WeierstrassCurve.Affine.moduleFinite_point_of_numberField` instance applies
the proved Mordell–Weil theorem and supplies finite generation of the actual
Mathlib rational point group. Therefore `Module.finrank ℤ E(ℚ)` is the natural
number-valued Mordell–Weil rank used by the certificate API. This does not use
BSD, analytic ranks, or a duplicate curve or rank definition. The generic
cardinal-valued helper remains available for contexts that do not assume
ellipticity or finite generation.

## Remaining automation

Infinite-order checking and the arbitrary-family rank implication are proved.
For families of size two or greater, the caller currently supplies an ordinary
Lean independence proof. An automatic independence certificate from numerical
LMFDB data still needs a proved separation method, such as certified
Néron–Tate pairing bounds with a positive-definite Gram matrix, or a suitable
descent certificate. Approximate heights and regulators alone do not discharge
that obligation. TauCeti's `CanonicalHeight`, `MordellWeil/PointModTorsion`, and
`MordellWeil/Regulator` are the intended existing mathematical interfaces for
that extension; they have not been replaced with local height axioms.

All command failures roll back generated declarations. All accepted point and
rank theorems are audited against standard Lean axioms only. Compilation makes
them importable from `.olean` files; `CertifiedECPointsConsumer.lean` checks that
reuse path.


## Saturation of a full-rank family

The optional `IntegralCurveProofs.mordellWeilSaturation` attachment pairs a
checked generator family with a `MordellWeilSaturationWitness` for those points.
The witness supplies linear independence of their images in TauCeti's
`PointModTorsion` and a positive integer `indexMultiple` that annihilates the
quotient by their span. It can be the actual index, a proved multiple of it,
or a positive integer with a direct proof that multiplying every point
class by it lands in the span. A numerical upper bound alone does not
identify the possible prime divisors. If the finite index is proved at
most `B`, the factorial `B!` gives a multiple covering all possibilities.

For each prime divisor, supply checked observations into a product of
copies of `ZMod p` and a proposed left inverse to the matrix of observed
point classes. At a prime of good reduction, the observation can be formed
from the reduction homomorphism and characters of the finite residue
group that kill both its `p`-multiples and the reductions of rational
torsion. Combining observations from several good primes is allowed.
Lean compares the matrix with the supplied homomorphism and checks the
left-inverse identity. The type of the witness requires coverage of every
prime divisor of the index multiple.

`Name.certificate.mwGenerators` exposes the basis in its free family's
`basis` field. The basis vectors are the classes of the same points in
source order. When both raw coordinates and saturation evidence are
supplied, the command checks agreement before attaching the basis. A
coordinate-only submission still yields checked curve membership. Use
a Lean `noncomputable section` for attachments built using classical
point choices or noncomputable reduction maps.

The rank-one regression uses TauCeti's proved equivalence of the rational
points of `y² = x³ - x + 1` with `ℤ`. Its observation is reduction of that
integer coordinate modulo two. The inverse image of one passes and the
inverse image of two fails the same check. A producer for a named generator
still needs independent index-bound and reduction evidence for the point
it submits.
