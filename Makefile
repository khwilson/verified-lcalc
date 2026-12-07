.PHONY: check format test certificates test-certificates

# Local Lake runs hold the build lock of the dependency directory and the local CPU
# cap (docs/BUILD.md). CI sets CI and calls Lake directly, as before.
LOCK := $(if $(CI),,uv run --locked verified-lmfdb lean lock --)
LAKE := $(LOCK) lake

check:
	uv run --locked ruff check .
	uv run --locked ruff format --check .
	uv run --locked ty check --error-on-warning

format:
	uv run --locked ruff check --fix .
	uv run --locked ruff format .

test:
	uv run --locked pytest

certificates:
	$(LAKE) -f lakefile.certificates.lean build CertifiedCurves

test-certificates: certificates
	$(LAKE) -f lakefile.certificates.lean env lean tests/CertifyEC.lean
	$(LAKE) -f lakefile.certificates.lean env lean tests/CertifyECSerialization.lean
	$(LAKE) -f lakefile.certificates.lean env lean tests/CertifyECJson.lean
	$(LAKE) -f lakefile.certificates.lean env lean tests/CertifyECData.lean
	$(LAKE) -f lakefile.certificates.lean env lean tests/CertifyECInvariants.lean
	$(LAKE) -f lakefile.certificates.lean build VerifiedLmfdbTests VerifiedLmfdb.Verification.Precision VerifiedLmfdb.Upstream.TauCeti.PointCount \
		VerifiedLmfdb.Verification.Support.SerreInvariants
	$(LAKE) -f lakefile.certificates.lean env lean tests/CertifyECPoints.lean
	$(LAKE) -f lakefile.certificates.lean env lean tests/CurveHypotheses.lean
	$(LAKE) -f lakefile.certificates.lean env lean tests/FinitePointCount.lean
	$(LAKE) -f lakefile.certificates.lean env lean tests/UpstreamCandidates.lean
	$(LAKE) -f lakefile.certificates.lean env lean tests/MathlibReuse.lean
	$(LAKE) -f lakefile.certificates.lean env lean tests/GlobalMinimality.lean
	$(LAKE) -f lakefile.certificates.lean env lean tests/IntervalMultiplication.lean
	$(LAKE) -f lakefile.certificates.lean env lean tests/OddPointCount.lean
	$(LAKE) -f lakefile.certificates.lean env lean tests/consumers/CertifiedECConsumer.lean
	$(LAKE) -f lakefile.certificates.lean env lean tests/consumers/CertifiedECDataConsumer.lean
	$(LAKE) -f lakefile.certificates.lean env lean tests/consumers/CertifiedECPointsConsumer.lean
	$(LAKE) -f lakefile.certificates.lean env lean tests/consumers/CertifiedECInvariantsConsumer.lean
	$(LAKE) -f lakefile.certificates.lean env lean tests/consumers/GaloisImage.lean
	$(LAKE) -f lakefile.certificates.lean env lean tests/consumers/SerreInvariants.lean
	$(LAKE) -f lakefile.certificates.lean env lean tests/consumers/SpecialLValue.lean
	$(LAKE) -f lakefile.certificates.lean env lean tests/consumers/BSDFields.lean
	$(LAKE) -f lakefile.certificates.lean env lean tests/consumers/Geometry.lean
	$(LAKE) -f lakefile.certificates.lean env lean tests/consumers/PeriodGeometry.lean
	$(LAKE) -f lakefile.certificates.lean env lean tests/consumers/IntrinsicTorsionFaltingsIndex.lean
	$(LAKE) -f lakefile.certificates.lean env lean tests/consumers/ModularParametrization.lean
	$(LAKE) -f lakefile.certificates.lean env lean tests/consumers/Iwasawa.lean
	$(LAKE) -f lakefile.certificates.lean env lean tests/consumers/ExtensionData.lean
	$(LAKE) -f lakefile.certificates.lean env lean tests/consumers/SpecialValueContract.lean

.PHONY: test-lean
test-lean:
	uv run --locked verified-lmfdb lean check $(CHECK_LEAN_ARGS)

.PHONY: certificate-reports test-certificate-reports test-lmfdb-ci
certificate-reports:
	$(LAKE) -f lakefile.certificates.lean build +consumers.FixtureFieldCoverage
	$(LOCK) uv run --locked verified-lmfdb reports contracts
	$(LOCK) uv run --locked verified-lmfdb reports fixture-coverage --write
	uv run --locked verified-lmfdb reports roadmap --write

test-certificate-reports: certificate-reports
	uv run --locked pytest -q tests/test_build_lmfdb_dependency_roadmap.py tests/test_report_lmfdb_field_ledger.py tests/test_checkout_root.py
	node --test tests/test_certificate_roadmap_pages.mjs

test-lmfdb-ci: test-certificate-reports
	$(LAKE) -f lakefile.certificates.lean build CertifiedCurves.Json VerifiedLmfdbTests.Fixtures.LmfdbCI
	$(LAKE) -f lakefile.certificates.lean env lean tests/consumers/LmfdbCI.lean
	$(LOCK) uv run --locked verified-lmfdb produce example
	VERIFIED_LMFDB_PRODUCER_LEAN=1 $(LOCK) uv run --locked pytest -q tests/test_produce_mellin_derivative.py
	VERIFIED_LMFDB_PRODUCER_LEAN=1 $(LOCK) uv run --locked python tests/test_produce_ec_witness.py
	VERIFIED_LMFDB_PRODUCER_LEAN=1 $(LOCK) uv run --locked pytest -q \
		tests/test_witness_store.py tests/test_populate_store.py
	VERIFIED_LMFDB_PRODUCER_LEAN=1 $(LOCK) uv run --locked pytest -q \
		tests/test_produce_real_period.py tests/test_produce_terminal_tamagawa.py \
		tests/test_repository_lint.py
	VERIFIED_LMFDB_PRODUCER_LEAN=1 $(LOCK) uv run --locked pytest -q \
		tests/test_produce_canonical_height.py tests/test_produce_mordell_weil_saturation.py \
		tests/test_produce_analytic_sha.py
	VERIFIED_LMFDB_PRODUCER_LEAN=1 $(LOCK) uv run --locked pytest -q tests/test_produce_regulator.py
	VERIFIED_LMFDB_PRODUCER_LEAN=1 $(LOCK) uv run --locked --extra pari --no-build-package cypari2 pytest -q tests/test_produce_knowl.py tests/test_produce_discriminant.py tests/test_produce_class_one.py tests/test_produce_class_two.py
