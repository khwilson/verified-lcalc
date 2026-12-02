"""Build Lean libraries and replay the mathematical regression and axiom audits."""

import argparse
import os
import re
import shlex
import subprocess
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
AUDITS = (
    "tests/audits/Audit.lean",
    "tests/audits/AuditArithmetic.lean",
    "tests/audits/AuditExtended.lean",
    "tests/audits/AuditTame.lean",
    "tests/audits/AuditWild.lean",
    "tests/audits/AuditGeneralModularity.lean",
    "tests/audits/AuditDerivative.lean",
    "tests/audits/AuditAssumptions.lean",
    "tests/audits/AuditLowRankBSD.lean",
    "tests/audits/AuditIntegration.lean",
    "tests/audits/AuditIntervalComponents.lean",
    "tests/VerifiedLcalcTests/Fixtures/Cubic.lean",
    "tests/consumers/Cubic.lean",
    "tests/consumers/TorsionBound.lean",
    "tests/consumers/DegreeTwoIsogeny.lean",
    "tests/consumers/IsogenyClass.lean",
    "tests/consumers/LmfdbCatalogue.lean",
    "tests/consumers/StoredPadicRegulator.lean",
    "tests/consumers/CremonaLabels.lean",
    "tests/consumers/PeriodGeometry.lean",
    "tests/consumers/IntrinsicTorsionFaltingsIndex.lean",
    "tests/consumers/ModularParametrization.lean",
    "tests/consumers/Iwasawa.lean",
    "tests/consumers/GaloisImage.lean",
    "tests/consumers/SerreInvariants.lean",
    "tests/consumers/Geometry.lean",
    "tests/consumers/SecondMellinDerivative.lean",
    "tests/consumers/Additive.lean",
    "tests/consumers/Wild.lean",
    "tests/consumers/CertificateContracts.lean",
    "tests/consumers/FieldCatalogue.lean",
    "tests/consumers/WitnessLayout.lean",
    "tests/consumers/RawWitnessImports.lean",
    "tests/consumers/CertificateCompatibility.lean",
    "tests/consumers/TorsionFacts.lean",
    "tests/consumers/TorsionBoundCompatibility.lean",
    "tests/consumers/CurveWitnessCompatibility.lean",
    "tests/consumers/RawCertificateData.lean",
    "tests/OrderCheckGenerality.lean",
    "tests/CyclicTorsionStructure.lean",
    "tests/TwoFactorTorsion.lean",
)


def jobs() -> int:
    """Number of replays to run at once. CI sets VERIFIED_LCALC_JOBS; the default is 2."""
    return max(1, int(os.environ.get("VERIFIED_LCALC_JOBS", "2")))


def environment() -> dict[str, str]:
    """Cap Lean's thread pool, and so Lake's build parallelism, at the same number."""
    return {
        **os.environ,
        "LEAN_NUM_THREADS": os.environ.get("LEAN_NUM_THREADS", str(jobs())),
    }


def niceness(args: list[str]) -> list[str]:
    """Lower the priority of local runs so the machine stays usable. CI is unchanged."""
    return args if os.environ.get("CI") else ["nice", "-n", "10", *args]


def run(args: list[str]) -> None:
    print(shlex.join(args), flush=True)
    subprocess.run(niceness(args), cwd=ROOT, env=environment(), check=True)


def replay(commands: list[list[str]]) -> None:
    """Run independent commands concurrently, printing each one's output in order."""

    def one(args: list[str]) -> tuple[list[str], int, str, float]:
        start = time.monotonic()
        done = subprocess.run(
            niceness(args),
            cwd=ROOT,
            env=environment(),
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            check=False,
        )
        return args, done.returncode, done.stdout, time.monotonic() - start

    failed = False
    with ThreadPoolExecutor(max_workers=jobs()) as pool:
        for args, code, output, seconds in pool.map(one, commands):
            print(f"{shlex.join(args)}  ({seconds:.0f}s)", flush=True)
            print(output, end="", flush=True)
            if code:
                print(f"FAILED with exit code {code}: {shlex.join(args)}", flush=True)
                failed = True
    if failed:
        raise SystemExit(1)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--skip-build", action="store_true")
    args = parser.parse_args()
    if not args.skip_build:
        run(["lake", "build"])
        run(
            [
                "lake",
                "-f",
                "lakefile.certificates.lean",
                "build",
                "CertifiedCurves",
                "VerifiedLcalc.Certificates",
                "VerifiedLcalcTests",
                "VerifiedLcalc.Verification.Precision",
                "VerifiedLcalcTests.Fixtures.LmfdbCI",
                "VerifiedLcalcTests.Fixtures.TwoFactorTorsion",
            ]
        )
        audit_modules = sorted(
            {
                module
                for source in AUDITS
                for module in re.findall(
                    r"^import (VerifiedLcalc[^\s]+)",
                    (ROOT / source).read_text(),
                    re.MULTILINE,
                )
            }
        )
        run(["lake", "build", *audit_modules])
    certificate_sources = (
        "tests/CertifyEC.lean",
        "tests/CertifyECSerialization.lean",
        "tests/CertifyECJson.lean",
        "tests/CertifyECData.lean",
        "tests/CertifyECPoints.lean",
        "tests/CertifyECInvariants.lean",
        "tests/CurveHypotheses.lean",
        "tests/FinitePointCount.lean",
        "tests/UpstreamCandidates.lean",
        "tests/MathlibReuse.lean",
        "tests/GlobalMinimality.lean",
        "tests/IntervalMultiplication.lean",
        "tests/OddPointCount.lean",
        "tests/OrderCheckGenerality.lean",
        "tests/consumers/CertifiedECConsumer.lean",
        "tests/consumers/CatalogueAnalyticRank.lean",
        "tests/consumers/FixtureFieldCoverage.lean",
        "tests/consumers/CertifiedECDataConsumer.lean",
        "tests/consumers/CertifiedECPointsConsumer.lean",
        "tests/consumers/CertifiedECInvariantsConsumer.lean",
        "tests/consumers/TwoFactorTorsion.lean",
        "tests/consumers/MordellWeilRank.lean",
        "tests/consumers/LowRankBSD.lean",
        "tests/consumers/LowRankBSDDefaultAbsent.lean",
        "tests/consumers/CompleteIntegralPoints.lean",
        "tests/consumers/CertificateCompatibility.lean",
        "tests/consumers/SpecialLValue.lean",
        "tests/consumers/BSDFields.lean",
        "tests/consumers/ExtensionData.lean",
        "tests/consumers/SpecialValueContract.lean",
    )
    replay(
        [
            ["lake", "-f", "lakefile.certificates.lean", "env", "lean", source]
            for source in certificate_sources
        ]
        + [["lake", "env", "lean", source] for source in AUDITS]
    )
    print("All Lean checks passed.", flush=True)


if __name__ == "__main__":
    main()
