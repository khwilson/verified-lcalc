# Benchmarks

`ProduceECWitnesses.lean` proposes abc factorization and analytic rank-zero or rank-one
enclosures for `verified-lmfdb produce ec-witness`. Its output is untrusted input to
`certify_ec`. Python supplies the finite witnesses, including minimality and wild Tate
transcripts used by the numerical search. See the
[witness generation plan](../docs/WITNESS_GENERATION.md).

The dataset batch benchmark was removed. It ran the first 1,000-curve slices of the
[10,000-curve SQL snapshot](../data/lmfdb/sql-10000/README.md) through a GitHub Actions
workflow and published catalogs. A new batch runner will be designed once generated
witnesses can be stored, so that a batch runs over recorded witnesses instead of
regenerating them. The previous benchmark and its documentation are in the Git history
at `76dd0de`.
