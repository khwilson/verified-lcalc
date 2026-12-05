"""Exercise the single-curve producer without running Lean in the Python suite."""

import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from typing import Any
from unittest.mock import patch

from verified_lmfdb.produce import ec_witness
from verified_lmfdb.produce.discriminant import Discriminant
from verified_lmfdb.produce.ec_witness import build_input, report_fields
from verified_lmfdb.produce.equation import Equation
from verified_lmfdb.produce.mod_two_image import propose_mod_two_image

ROOT = Path(__file__).resolve().parents[1]
JOINED = ROOT / "tests/fixtures/lmfdb/112.a2-joined.json"
CLI = [sys.executable, "-m", "verified_lmfdb"]
NATIVE = ROOT / "tests/fixtures/lmfdb/112.a2-native.json"
NATIVE_MANIFEST = NATIVE.with_suffix(".provenance.json")
TAMAGAWA_17A2 = ROOT / "tests/fixtures/lmfdb/17.a2-tamagawa-joined.json"
TAMAGAWA_TYPE_III_49A4 = ROOT / "tests/fixtures/lmfdb/49.a4-tamagawa-joined.json"
TAMAGAWA_TYPE_IV_50A1 = ROOT / "tests/fixtures/lmfdb/50.a1-tamagawa-joined.json"
TAMAGAWA_TYPE_IV_50A3 = ROOT / "tests/fixtures/lmfdb/50.a3-tamagawa-joined.json"
TAMAGAWA_TYPE_II_107200 = ROOT / "tests/fixtures/lmfdb/107200.dh1-tamagawa-joined.json"
LEAN = ["lake", "-f", "lakefile.certificates.lean", "env", "lean"]


def joined() -> dict[str, Any]:
    return json.loads(JOINED.read_text())


def rows(data: dict[str, Any], table: str) -> list[dict[str, Any]]:
    return data["data"][data["tables"].index(table)]


def produce(
    data: dict[str, Any], directory: Path, timeout: int
) -> tuple[subprocess.CompletedProcess[str], dict[str, Any], Path]:
    source = directory / "joined.json"
    source.write_text(json.dumps(data))
    output = directory / "witness.json"
    result = subprocess.run(
        [*CLI, "produce", "ec-witness", str(source), "--output", str(output)],
        cwd=ROOT,
        capture_output=True,
        text=True,
        timeout=timeout,
        check=False,
    )
    if not result.stdout:
        raise AssertionError(result.stderr)
    return result, json.loads(result.stdout), output


class ModTwoProposalChecks(unittest.TestCase):
    def test_replays_the_four_finite_witnesses(self) -> None:
        for label in ("40.a2", "1040.c2", "648.a1", "11.a2"):
            with self.subTest(curve=label):
                fixture = ROOT / f"tests/fixtures/lmfdb/{label}-mod-two-image.json"
                data = json.loads(fixture.read_text())
                self.assertEqual(
                    propose_mod_two_image(Equation(*data["ainvs"])),
                    data["mod_two_image"],
                )

    def test_preserves_the_native_mod_two_row_when_joining(self) -> None:
        data = joined()
        row = next(row for row in rows(data, "ec_galrep") if row["prime"] == 2)
        row["modell_image"] = "2B"
        witness, _, sources = build_input(data)
        self.assertEqual((witness["prime"], witness["modell_image"]), (2, "2B"))
        self.assertEqual(sources["modell_image"], ["ec_galrep[2].modell_image"])


class JoinChecks(unittest.TestCase):
    def test_real_period_proposals_replay_the_checked_fixtures(self) -> None:
        for label in ("17.a2", "37.a1"):
            with self.subTest(label=label):
                fixture = ROOT / f"tests/fixtures/lmfdb/{label}-real-period.json"
                expected = json.loads(fixture.read_text())
                claims, _, _ = build_input(
                    {"ainvs": expected["ainvs"], "real_period": expected["real_period"]}
                )
                obligations: list[str] = []
                ec_witness.propose_native(claims, obligations)
                self.assertNotIn("real_period_three_roots_inconclusive", obligations)
                for key in (
                    "real_period",
                    "real_period_three_roots",
                    "real_period_evidence",
                ):
                    self.assertEqual(claims[key], expected[key])

    def test_one_root_model_keeps_the_native_report_without_period_evidence(
        self,
    ) -> None:
        claims, _, _ = build_input(
            {"ainvs": [0, -1, 1, -7820, -263580], "real_period": "1.2"}
        )
        obligations: list[str] = []
        ec_witness.propose_native(claims, obligations)
        self.assertEqual(claims["real_period"], "1.2")
        self.assertIn("real_period_three_roots_inconclusive", obligations)
        self.assertNotIn("real_period_three_roots", claims)

    def test_out_of_scope_additive_tamagawa_is_reported_unverified(self) -> None:
        # Genuine 98.a5 arithmetic: this p=7 additive row has Kodaira code -5,
        # outside the implemented Tamagawa routes.
        source = {
            "tables": ["ec_curvedata", "ec_localdata"],
            "labels": ["98.a5", "98.a5"],
            "label_cols": ["lmfdb_label", "lmfdb_label"],
            "totals": [1, 1],
            "data": [
                [
                    {
                        "lmfdb_label": "98.a5",
                        "lmfdb_iso": "98.a",
                        "ainvs": [1, 1, 0, -25, -111],
                        "conductor": 98,
                    }
                ],
                [
                    {
                        "lmfdb_label": "98.a5",
                        "conductor": 98,
                        "prime": 7,
                        "tamagawa_number": 2,
                        "kodaira_symbol": -5,
                        "reduction_type": 0,
                        "conductor_valuation": 2,
                        "discriminant_valuation": 7,
                        "j_denominator_valuation": 1,
                    }
                ],
            ],
        }
        witness, fields, sources = build_input(source)
        self.assertEqual(witness["local_invariants"][0]["tamagawa_number"], 2)
        self.assertEqual(
            sources["local_invariants.7.tamagawa_number"],
            ["ec_localdata[7].tamagawa_number"],
        )

        # The per-row local claim can be checked while the exact Tamagawa route
        # remains unsupported for this additive type.
        report_fields(
            witness,
            fields,
            {"WitnessCheck.tamagawa_numbers": True},
            {},
            [],
        )
        self.assertEqual(
            fields["local_invariants.7.tamagawa_number"],
            {
                "status": "unsupported",
                "reason": "Exact Tamagawa checker supports good, I₁, I₂ or supplied tame II/III/IV evidence",
            },
        )

    def test_integral_count_status_requires_exact_or_checked_lower_bound(self) -> None:
        witness = {"num_int_pts": 1, "integral_points": [[0, 0]]}
        fields: dict[str, dict[str, Any]] = {}
        report_fields(
            witness,
            fields,
            {"WitnessCheck.listed_integral_count_lower_bound": True},
            {},
            [],
        )
        self.assertEqual(fields["num_int_pts"]["status"], "partial")

        fields = {}
        report_fields(
            witness,
            fields,
            {
                "WitnessCheck.listed_integral_count_lower_bound": True,
                "WitnessCheck.num_int_pts": True,
            },
            {},
            [],
        )
        self.assertEqual(fields["num_int_pts"]["status"], "checked")

    def test_accept_native_curve_and_class_labels(self) -> None:
        witness, _, sources = build_input(joined())
        self.assertEqual(witness["ainvs"], [0, 1, 0, 0, 4])
        self.assertEqual(witness["conductor"], 112)
        self.assertEqual([row["prime"] for row in witness["local_invariants"]], [2, 7])
        self.assertEqual(
            {
                source
                for source in sources["conductor"]
                if source.startswith("ec_galrep")
            },
            {"ec_galrep[0].conductor", "ec_galrep[2].conductor"},
        )

    def test_partial_aplist_still_decodes_the_omitted_values(self) -> None:
        claims = {"ainvs": [0, 0, 8, -16, 0], "aplist": ["invalid", -3]}
        with self.assertRaisesRegex(ValueError, "canonical integer in aplist"):
            ec_witness.propose_native(claims, [])

    def test_reject_flat_input_with_caller_supplied_minimality(self) -> None:
        data = {"ainvs": [0, 1, 0, 0, 4], "minimality": [999]}
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "witness.json"
            previous = b"previous witness\n"
            output.write_bytes(previous)
            result, report, _ = produce(data, Path(directory), timeout=30)
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(report["status"], "rejected")
            self.assertIn("Supply only curve claims", report["error"])
            self.assertEqual(output.read_bytes(), previous)

    def test_reject_mismatched_subject_rows_and_duplicate_prime(self) -> None:
        for corruption in (
            "isogeny class",
            "local conductor",
            "Galois conductor",
            "duplicate prime",
        ):
            with (
                self.subTest(corruption=corruption),
                tempfile.TemporaryDirectory() as d,
            ):
                directory = Path(d)
                data = joined()
                local = rows(data, "ec_localdata")
                previous = (
                    b"previous witness\n" if corruption == "isogeny class" else None
                )
                if previous is not None:
                    (directory / "witness.json").write_bytes(previous)
                if corruption == "isogeny class":
                    rows(data, "ec_classdata")[0]["lmfdb_iso"] = "112.b"
                elif corruption == "local conductor":
                    local[1]["conductor"] = 113
                elif corruption == "Galois conductor":
                    rows(data, "ec_galrep")[1]["conductor"] = 113
                else:
                    local.append({**local[0], "id": 715})
                result, report, output = produce(data, directory, timeout=30)
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(report["status"], "rejected")
                if previous is not None:
                    self.assertEqual(output.read_bytes(), previous)
                else:
                    self.assertFalse(output.exists())


@unittest.skipUnless(
    os.environ.get("VERIFIED_LMFDB_PRODUCER_LEAN") == "1", "Lean CI only"
)
class KernelReplay(unittest.TestCase):
    def test_discriminant_proposer_cannot_change_the_native_subject(self) -> None:
        equation = [0, 1, 0, 0, 4]
        original_propose = Discriminant.propose
        original_invoke = ec_witness.invoke

        def wrong_subject(ainvs: list[int]) -> Discriminant:
            ainvs[:] = [0, 0, 0, -1, 0]
            return original_propose(ainvs)

        def check_input(args: list[str]) -> str:
            if args[-1].endswith("Check.lean"):
                staged = json.loads(
                    Path(args[-1]).with_name("witness.json").read_text()
                )
                self.assertEqual(staged["ainvs"], equation)
                self.assertEqual(staged["minimality"], ["2"] * 6)
            return original_invoke(args)

        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "input.json"
            output = Path(directory) / "witness.json"
            source.write_text(json.dumps({"ainvs": equation}))
            previous = b'{"ainvs":[0,1,0,0,4],"minimality":[2,2,2,2,2,2,2,2,2,2,7]}\n'
            output.write_bytes(previous)
            with (
                patch.object(Discriminant, "propose", side_effect=wrong_subject),
                patch.object(ec_witness, "invoke", side_effect=check_input),
                self.assertRaisesRegex(ValueError, r"(?s)\.minimality\.Valid"),
            ):
                ec_witness.produce(source, output, {})
            self.assertEqual(output.read_bytes(), previous)

    def test_order_proposer_cannot_replace_submitted_native_points(self) -> None:
        equation = [0, 0, 0, -1, 0]
        original = [1, 22, 1]
        actual_invoke = ec_witness.invoke

        def replace_point(equation: Any, point: list[int], limit: int) -> int:
            self.assertEqual(point, original)
            point[:] = [0, 0, 1]
            return 2

        def check_input(args: list[str]) -> str:
            if args[-1].endswith("Check.lean"):
                witness = Path(args[-1]).with_name("witness.json")
                self.assertEqual(
                    json.loads(witness.read_text())["torsion_generators"], [original]
                )
            return actual_invoke(args)

        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "input.json"
            output = Path(directory) / "witness.json"
            source.write_text(
                json.dumps({"ainvs": equation, "torsion_generators": [original]})
            )
            previous = b"previous witness\n"
            output.write_bytes(previous)
            with (
                patch.object(ec_witness, "point_order", side_effect=replace_point),
                patch.object(ec_witness, "invoke", side_effect=check_input),
                self.assertRaisesRegex(ValueError, r"(?s)torsion_generators.*valid"),
            ):
                ec_witness.produce(source, output, {})
            self.assertEqual(output.read_bytes(), previous)

    def test_native_i2_tamagawa_projection_and_corruption(self) -> None:
        data = json.loads(TAMAGAWA_17A2.read_text(encoding="utf-8"))
        with tempfile.TemporaryDirectory() as d:
            directory = Path(d)
            result, report, output = produce(data, directory, timeout=600)
            self.assertEqual(result.returncode, 0, (report, result.stderr))
            self.assertEqual(report["status"], "checked")
            field = report["fields"]["local_invariants.17.tamagawa_number"]
            self.assertEqual(field["status"], "checked")
            self.assertEqual(field["sources"], ["ec_localdata[17].tamagawa_number"])
            witness = json.loads(output.read_text(encoding="utf-8"))
            local = witness["local_invariants"][0]
            self.assertEqual(local["tamagawa_number"], 2)
            self.assertNotIn("tamagawa_type_iii", local)

            previous = output.read_bytes()
            rows(data, "ec_localdata")[0]["tamagawa_number"] = 1
            result, report, output = produce(data, directory, timeout=600)
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(report["status"], "rejected")
            self.assertIn("tamagawa_values_valid", report["error"])
            self.assertEqual(output.read_bytes(), previous)

    def test_tame_type_iii_tamagawa_projection_and_corruption(self) -> None:
        data = json.loads(TAMAGAWA_TYPE_III_49A4.read_text(encoding="utf-8"))
        with tempfile.TemporaryDirectory() as d:
            directory = Path(d)
            result, report, output = produce(data, directory, timeout=600)
            self.assertEqual(result.returncode, 0, (report, result.stderr))
            self.assertEqual(report["status"], "checked")
            field = report["fields"]["local_invariants.7.tamagawa_number"]
            self.assertEqual(field["status"], "checked")
            self.assertEqual(field["sources"], ["ec_localdata[7].tamagawa_number"])
            witness = json.loads(output.read_text(encoding="utf-8"))
            local = witness["local_invariants"][0]
            self.assertEqual(local["tamagawa_number"], 2)
            self.assertEqual(
                {key: int(value) for key, value in local["tamagawa_type_iii"].items()},
                {"r": 2, "s": 0, "t": 6},
            )

            previous = output.read_bytes()
            rows(data, "ec_localdata")[0]["tamagawa_number"] = 1
            result, report, output = produce(data, directory, timeout=600)
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(report["status"], "rejected")
            self.assertIn("tamagawa_values_valid", report["error"])
            self.assertEqual(output.read_bytes(), previous)

    def test_type_ii_scale_one_projection_and_corruption(self) -> None:
        data = json.loads(TAMAGAWA_TYPE_II_107200.read_text(encoding="utf-8"))
        with tempfile.TemporaryDirectory() as d:
            directory = Path(d)
            result, report, output = produce(data, directory, timeout=600)
            self.assertEqual(result.returncode, 0, (report, result.stderr))
            self.assertEqual(report["status"], "checked")
            field = report["fields"]["local_invariants.5.tamagawa_number"]
            self.assertEqual(field["status"], "checked")
            self.assertEqual(field["sources"], ["ec_localdata[5].tamagawa_number"])
            witness = json.loads(output.read_text(encoding="utf-8"))
            local = witness["local_invariants"][0]
            self.assertEqual(local["tamagawa_number"], 1)
            self.assertEqual(
                {key: int(value) for key, value in local["tamagawa_type_ii"].items()},
                {"r": 2, "s": 0, "t": 0},
            )

            previous = output.read_bytes()
            rows(data, "ec_localdata")[0]["tamagawa_number"] = 2
            result, report, output = produce(data, directory, timeout=600)
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(report["status"], "rejected")
            self.assertIn("tamagawa_values_valid", report["error"])
            self.assertEqual(output.read_bytes(), previous)

    def test_tame_type_iv_root_and_nonsplit_projection_and_corruption(self) -> None:
        cases = (
            (TAMAGAWA_TYPE_IV_50A3, 3, {"r": 2, "s": 0, "t": 1, "residue_root": 0}),
            (
                TAMAGAWA_TYPE_IV_50A1,
                1,
                {"r": 2, "s": 0, "t": 1, "nonsplit_euler_power": 4},
            ),
        )
        for fixture, expected_factor, expected_evidence in cases:
            with self.subTest(fixture=fixture.name), tempfile.TemporaryDirectory() as d:
                data = json.loads(fixture.read_text(encoding="utf-8"))
                directory = Path(d)
                result, report, output = produce(data, directory, timeout=600)
                self.assertEqual(result.returncode, 0, (report, result.stderr))
                self.assertEqual(report["status"], "checked")
                field = report["fields"]["local_invariants.5.tamagawa_number"]
                self.assertEqual(field["status"], "checked")
                self.assertEqual(field["sources"], ["ec_localdata[5].tamagawa_number"])
                witness = json.loads(output.read_text(encoding="utf-8"))
                local = witness["local_invariants"][0]
                self.assertEqual(local["tamagawa_number"], expected_factor)
                self.assertEqual(
                    {
                        key: int(value)
                        for key, value in local["tamagawa_type_iv"].items()
                    },
                    expected_evidence,
                )

                previous = output.read_bytes()
                rows(data, "ec_localdata")[0]["tamagawa_number"] = (
                    1 if expected_factor == 3 else 3
                )
                result, report, output = produce(data, directory, timeout=600)
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(report["status"], "rejected")
                self.assertIn("tamagawa_values_valid", report["error"])
                self.assertEqual(output.read_bytes(), previous)

    def test_mod_two_obstruction_checks_empty_integral_count(self) -> None:
        # LMFDB 179.a1 has no points modulo two and no integral x-coordinates.
        with tempfile.TemporaryDirectory() as d:
            data = {
                "ainvs": [0, 0, 1, -1, -1],
                "xcoord_integral_points": [],
                "num_int_pts": 0,
            }
            result, report, output = produce(data, Path(d), timeout=600)
            self.assertEqual(result.returncode, 0, (report, result.stderr))
            self.assertEqual(report["fields"]["num_int_pts"]["status"], "checked")
            witness = json.loads(output.read_text())
            self.assertEqual(witness["num_int_pts"], 0)

            previous = output.read_bytes()
            data["num_int_pts"] = 1
            result, report, output = produce(data, Path(d), timeout=600)
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(report["status"], "rejected")
            self.assertEqual(output.read_bytes(), previous)

        # 37.a1 has affine points modulo two, so an empty x-coordinate claim
        # cannot trigger exact completeness; the ordinary fallback stays partial.
        with tempfile.TemporaryDirectory() as d:
            data = {
                "ainvs": [0, 0, 1, -1, 0],
                "xcoord_integral_points": [],
                "num_int_pts": 1,
            }
            result, report, _ = produce(data, Path(d), timeout=600)
            self.assertEqual(result.returncode, 0, (report, result.stderr))
            self.assertEqual(report["status"], "checked")
            self.assertEqual(report["fields"]["num_int_pts"]["status"], "unsupported")

    def test_torsion_structure_and_trivial_intrinsic_torsion(self) -> None:
        fixture = ROOT / "tests/fixtures/torsion/120.b4.json"
        data = json.loads(fixture.read_text())
        data.pop("torsion_bound", None)
        data.pop("torsion_generator_orders", None)
        with tempfile.TemporaryDirectory() as d:
            result, report, _ = produce(data, Path(d), timeout=600)
        self.assertEqual(result.returncode, 0, (report, result.stderr))
        self.assertEqual(report["fields"]["torsion"]["status"], "checked")
        self.assertEqual(report["fields"]["torsion_structure"]["status"], "checked")

        native = {"ainvs": [0, 0, 1, -1, 0], "intrinsic_torsion": 1}
        with tempfile.TemporaryDirectory() as d:
            result, report, _ = produce(native, Path(d), timeout=600)
        self.assertEqual(result.returncode, 0, (report, result.stderr))
        self.assertEqual(report["fields"]["intrinsic_torsion"]["status"], "checked")

    def test_corrupted_torsion_claim_is_rejected_without_output(self) -> None:
        fixture = ROOT / "tests/fixtures/torsion/120.b4.json"
        data = json.loads(fixture.read_text())
        data.pop("torsion_bound", None)
        data.pop("torsion_generator_orders", None)
        data["torsion_structure"] = [1, 8]
        with tempfile.TemporaryDirectory() as d:
            result, report, output = produce(data, Path(d), timeout=600)
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(report["status"], "rejected")
        self.assertFalse(output.exists())

    def test_partial_aplist_checks_retained_prime(self) -> None:
        for coefficient in (-3, -2):
            with (
                self.subTest(coefficient=coefficient),
                tempfile.TemporaryDirectory() as d,
            ):
                data = {
                    "ainvs": [0, 0, 8, -16, 0],
                    "aplist": [0, coefficient],
                    "integral_points": [[0, 0]],
                }
                result, report, output = produce(data, Path(d), timeout=600)
                if coefficient == -3:
                    self.assertEqual(result.returncode, 0, (report, result.stderr))
                    self.assertEqual(report["status"], "checked")
                    self.assertEqual(report["fields"]["aplist"]["status"], "partial")
                    integral = report["fields"]["integral_points"]
                    self.assertEqual(integral["status"], "partial")
                    self.assertIn(
                        "All supplied integral pairs lie on the curve",
                        integral["reason"],
                    )
                    self.assertIn("completeness needs evidence", integral["reason"])
                    self.assertIn(
                        "aplist_minimality_inconclusive", report["obligations"]
                    )
                    witness = json.loads(output.read_text())
                    self.assertNotIn("aplist", witness)
                    self.assertEqual(witness["ap"], [["3", "-3"]])
                else:
                    self.assertNotEqual(result.returncode, 0)
                    self.assertEqual(report["status"], "rejected")
                    self.assertIn("prime_coefficients_valid", report["error"])
                    self.assertFalse(output.exists())

    def test_native_analytic_rank_and_special_value(self) -> None:
        # Relevant fields from the joined LMFDB 37.a1 row.
        data = {
            "tables": ["ec_curvedata", "ec_mwbsd"],
            "label_cols": ["lmfdb_label", "lmfdb_label"],
            "labels": ["37.a1", "37.a1"],
            "data": [
                [
                    {
                        "lmfdb_label": "37.a1",
                        "lmfdb_iso": "37.a",
                        "ainvs": [0, 0, 1, -1, 0],
                        "conductor": 37,
                        "analytic_rank": 1,
                        "serre_invariants": [[37, 38, 1]],
                    }
                ],
                [
                    {
                        "lmfdb_label": "37.a1",
                        "conductor": 37,
                        "tamagawa_product": 1,
                        "special_value": {
                            "__RealLiteral__": 0,
                            "data": "0.30599977383405230182048368332169132525",
                            "prec": 127,
                        },
                    }
                ],
            ],
        }
        with tempfile.TemporaryDirectory() as d:
            directory = Path(d)
            result, report, output = produce(data, directory, timeout=600)
            self.assertEqual(result.returncode, 0, (report, result.stderr))
            self.assertEqual(report["fields"]["analytic_rank"]["status"], "checked")
            self.assertEqual(report["fields"]["tamagawa_product"]["status"], "checked")
            self.assertEqual(report["fields"]["serre_invariants"]["status"], "partial")
            self.assertEqual(report["fields"]["special_value"]["status"], "partial")
            self.assertIn("special_value_precision_inconclusive", report["obligations"])
            previous = output.read_bytes()
            witness = json.loads(previous)
            self.assertEqual(witness["analytic_witness"]["rank"], "1")
            self.assertEqual(
                witness["special_value"], rows(data, "ec_mwbsd")[0]["special_value"]
            )

            rows(data, "ec_curvedata")[0]["analytic_rank"] = 0
            result, report, output = produce(data, directory, timeout=600)
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(report["status"], "rejected")
            self.assertIn("catalogue_rank_value_eq", report["error"])
            self.assertEqual(output.read_bytes(), previous)

            rows(data, "ec_curvedata")[0]["analytic_rank"] = 1
            rows(data, "ec_mwbsd")[0]["special_value"]["data"] = "20.0000"
            result, report, output = produce(data, directory, timeout=600)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn(
                "special_value_disagrees_with_enclosure", report["obligations"]
            )
            self.assertIn("special_value_valid", report["error"])
            self.assertEqual(output.read_bytes(), previous)

    def test_native_join_and_importable_typed_facts(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            directory = Path(d)
            projection = directory / "projection.json"
            replay = subprocess.run(
                [
                    *CLI,
                    "lmfdb",
                    "replay",
                    str(NATIVE),
                    "--manifest",
                    str(NATIVE_MANIFEST),
                    "--output",
                    str(projection),
                ],
                cwd=ROOT,
                capture_output=True,
                text=True,
                timeout=30,
                check=False,
            )
            self.assertEqual(replay.returncode, 0, replay.stdout + replay.stderr)
            data = json.loads(projection.read_text(encoding="utf-8"), parse_float=str)
            # The separate algebraic rank report supplies no input to the analytic proof.
            rows(data, "ec_curvedata")[0]["rank"] = 99
            rows(data, "ec_mwbsd")[0]["rank_bounds"] = [99, 99]
            result, report, output = produce(data, directory, timeout=600)
            self.assertEqual(result.returncode, 0, (report, result.stderr))
            self.assertEqual(report["status"], "checked")
            self.assertEqual(report["input_provenance"], data["provenance"])
            self.assertEqual(
                set(report["fields"]["conductor"]["sources"]),
                {
                    "ec_curvedata.conductor",
                    "ec_classdata.conductor",
                    "ec_mwbsd.conductor",
                    "ec_localdata[2].conductor",
                    "ec_localdata[7].conductor",
                    "ec_galrep[0].conductor",
                    "ec_galrep[2].conductor",
                },
            )
            for field in [
                "ainvs",
                "jinv",
                "abc_quality",
                "analytic_rank",
                "torsion",
                "torsion_primes",
                "torsion_structure",
                "torsion_generators",
                "signD",
                "absD",
                "conductor",
                "bad_primes",
                "num_bad_primes",
                "potential_good_reduction",
                "semistable",
                "aplist",
                "anlist",
                "local_invariants.7.kodaira_symbol",
                "local_invariants.7.tamagawa_number",
                *(
                    f"local_invariants.{prime}.{field}"
                    for prime in (2, 7)
                    for field in (
                        "prime",
                        "conductor_valuation",
                        "discriminant_valuation",
                        "j_denominator_valuation",
                        "reduction_type",
                        "root_number",
                    )
                ),
            ]:
                with self.subTest(field=field):
                    self.assertEqual(report["fields"][field]["status"], "checked")
            for field in (
                "gens",
                "ngens",
                "xcoord_integral_points",
            ):
                self.assertEqual(report["fields"][field]["status"], "partial")
            for field in ("rank", "rank_bounds"):
                self.assertEqual(report["fields"][field]["status"], "unsupported")
            for prime in (2, 7):
                self.assertEqual(
                    report["fields"][f"local_invariants.{prime}.kodaira_symbol"][
                        "sources"
                    ],
                    [f"ec_localdata[{prime}].kodaira_symbol"],
                )
            self.assertEqual(
                report["fields"]["local_invariants.2.kodaira_symbol"]["status"],
                "partial",
            )
            self.assertEqual(
                report["fields"]["local_invariants.2.tamagawa_number"]["status"],
                "unsupported",
            )
            self.assertTrue(output.is_file())

            # Use the produced file at the public command. Check the theorem
            # types and the scope of the aggregate independently of the report.
            replay = directory / "Replay.lean"
            replay.write_text(
                """import VerifiedLmfdb.Tactic.CertifyEC
open VerifiedLmfdb
certify_ec Produced from_json "witness.json"

example : Produced.curve.Δ = -7168 := by decide +kernel
example : Produced.curve.Δ.natAbs = 7168 := Produced.minimal_discriminant_abs.2
example : Produced.curve.Δ.sign = -1 := Produced.discriminant_sign
example : (Produced.curve.baseChange ℚ).j = -4 / 7 := Produced.j_invariant
example :
    |(Produced.curve.baseChange ℚ).abcQuality Produced.abc_quality_defined -
      (10348177494302118 / 10000000000000000 : ℝ)| ≤ 1 / 1000000000000 := by
  convert Produced.abc_quality using 1 <;> norm_num [Produced.claimed_abc_quality]
example : (Produced.curve.baseChange ℚ).toAffine.Equation 0 2 :=
  Produced.generators.points_on_curve 0 2 (by decide +kernel)
example : (Produced.certificate.tamagawaNumbers.checkedPrimeRows.map fun f => ((f.prime : ℕ), f.value)) =
    [(7, 1)] := by decide +kernel
example : (Produced.certificate.analyticRank.map (·.val)) = some 1 := rfl
example : (Produced.certificate.rank.bind RankFact.exactRank).isNone = true := rfl
"""
            )
            verification = subprocess.run(
                [*LEAN, str(replay)],
                cwd=ROOT,
                capture_output=True,
                text=True,
                timeout=600,
                check=False,
            )
            self.assertEqual(
                verification.returncode, 0, verification.stdout + verification.stderr
            )

    def test_corrupt_supported_claims_have_no_output(self) -> None:
        for corruption in (
            "j-invariant",
            "abc quality",
            "prime 7 discriminant valuation",
        ):
            with (
                self.subTest(corruption=corruption),
                tempfile.TemporaryDirectory() as d,
            ):
                data = joined()
                if corruption == "j-invariant":
                    rows(data, "ec_curvedata")[0]["jinv"] = [-5, 7]
                elif corruption == "abc quality":
                    rows(data, "ec_curvedata")[0]["abc_quality"] = 2
                else:
                    rows(data, "ec_localdata")[1]["discriminant_valuation"] = 2
                result, report, output = produce(data, Path(d), timeout=600)
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(report["status"], "rejected")
                expected_check = {
                    "j-invariant": "j_invariant",
                    "abc quality": "abc_quality",
                    "prime 7 discriminant valuation": "local_invariants",
                }[corruption]
                self.assertIn(expected_check, report["error"])
                self.assertFalse(output.exists())
                self.assertEqual(
                    {path.name for path in Path(d).iterdir()}, {"joined.json"}
                )


if __name__ == "__main__":
    unittest.main()
