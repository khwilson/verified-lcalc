# Lean and downloader regression tests

`VerifiedLmfdbTests/Fixtures/` contains the small hand-written mathematical
fixtures, separate from the certificate structures in
`VerifiedLmfdb/Certificate/Witnesses/`. The separate
`VerifiedLmfdbTests` Lake library has `srcDir := "tests"`. Production modules
must not import it. `consumers/` checks reuse of compiled fixture theorems.

The generated batch corpora and old standalone source installers are retired.
The supported certificate interface is `certify_ec`, with its example library
under `examples/certify_ec/` and three small JSON witnesses under `data/witnesses/`.
Generic request/checker types remain under `VerifiedLmfdb/Certificate*`; those
are library code, not a collection of curve certificates.

The regression tests here, in `consumers/` and in `audits/` form the
`RegressionTests` library of `lakefile.certificates.lean`. Each module passes
when it compiles; expected output, including every `#print axioms` result in an
audit, is pinned with `#guard_msgs`. Run them with
`lake -f lakefile.certificates.lean test`; Lake reruns only the modules whose
source, imports or `needs` inputs changed. A test that reads a file while it
elaborates must add that file to the library's `needs`.

Run `make test-certificates` for command rejection, JSON, precision hypotheses,
finite cardinalities and compiled proof reuse. Run `make test-lean` for the full
project build, certificate tests and arithmetic/axiom audits. Python only
orchestrates those commands; all mathematics and mathematical checks are Lean.

The 37.a1 trace-hash fixture (`VerifiedLmfdbTests/Fixtures/TraceHash.lean`) and
its consumer (`consumers/TraceHash.lean`) are opt-in examples outside both gates,
because the fixture alone takes about twelve minutes to elaborate. Run them with
`lake -f lakefile.certificates.lean build VerifiedLmfdbTests.Fixtures.TraceHash` and
`lake -f lakefile.certificates.lean env lean tests/consumers/TraceHash.lean`. The
production `trace_hash` check in `certify_ec` is unchanged.

`GlobalMinimality.lean` checks the canonical TauCeti predicate on the borderline
2-adic model 32.a4, a prime outside its witness support, and standard-only axiom
dependencies for the localization and global-minimality witness proofs.

`OddPointCount.lean` checks the faster Euler-criterion count, singular models,
characteristic-two/composite fallbacks and standard-only axiom dependencies.
`IntervalMultiplication.lean` exhaustively compares sign-based interval products
with the four-corner formula on a small endpoint grid.

`CertifyECSerialization.lean` covers the 64-coefficient 245.a1 regression, a
128-coefficient data round-trip, hostile pretty-printing limits, ordinary
mathematical use of the resulting theorem and standard-only numerical axioms.
