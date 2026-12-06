"""Propose small congruence obstructions for affine integral points."""

from typing import TypedDict

from verified_lmfdb.produce.equation import Equation


class IntegralPointObstructionWitness(TypedDict):
    """The modulus and empty integral-point claims accepted by `certify_ec`."""

    integral_point_obstruction_modulus: int
    xcoord_integral_points: list[int]
    num_int_pts: int


def generate_complete_integral_points_from_congruence(
    equation: Equation,
) -> IntegralPointObstructionWitness | None:
    """Propose the first supported modulus with no affine residue solutions."""
    for modulus in (2, 3, 4):
        if not any(
            equation.affine_residual(x, y) % modulus == 0
            for x in range(modulus)
            for y in range(modulus)
        ):
            return {
                "integral_point_obstruction_modulus": modulus,
                "xcoord_integral_points": [],
                "num_int_pts": 0,
            }
    return None
