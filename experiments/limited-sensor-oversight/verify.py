"""Verify the frozen heater result across Python floating-point summation versions."""
import json
import math

from replay import HERE, run


def verify(actual, recorded):
    # Python versions sum the calibration fit differently. Only its unrounded
    # Celsius outputs get a tolerance. Every resulting decision stays exact.
    def calibration(values):
        return [values["alert_shift_celsius"], *values["age_radii"]]

    observed, expected = calibration(actual), calibration(recorded)
    if len(observed) != len(expected) or not all(
        type(a) is float and type(b) is float and math.isclose(a, b, rel_tol=0, abs_tol=1e-10)
        for a, b in zip(observed, expected)
    ):
        raise ValueError("unrounded calibration differs by more than 1e-10 degrees Celsius")
    discrete_and_rounded = {**actual, "alert_shift_celsius": recorded["alert_shift_celsius"],
                            "age_radii": recorded["age_radii"]}
    if json.dumps(discrete_and_rounded, sort_keys=True) != json.dumps(recorded, sort_keys=True):
        raise ValueError("replay differs from the recorded decisions or reported outcomes")


if __name__ == "__main__":
    verify(run(), json.loads((HERE / "result.json").read_text()))
    print("All decisions, event times, losses and reported metrics reproduced.")
