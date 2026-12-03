# Benchmarks

`ProduceECWitnesses.lean` is the benchmark-only Lean witness proposer behind
`verified-lmfdb produce ec-witness`. Its output is untrusted input for `certify_ec`:
no theorem or certificate comes from the executable itself. It is being replaced by Python
generators, see [the witness generation plan](../docs/WITNESS_GENERATION.md).

The dataset batch benchmark was removed. It ran the first 1,000-curve slices of the
[10,000-curve SQL snapshot](../data/lmfdb/sql-10000/README.md) through a GitHub Actions
workflow and published catalogs. A new batch runner will be designed once generated
witnesses can be stored, so that a batch runs over recorded witnesses instead of
regenerating them. The previous benchmark and its documentation are in the Git history
at `76dd0de`.
