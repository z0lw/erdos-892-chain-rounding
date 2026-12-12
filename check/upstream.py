"""Check the attributed Phal/Gemini port against the pinned Apache-2.0 source.

This optional comparison requires Internet access. Lean needs no download from
the upstream proof repository, and checks the port in the normal build.
"""

import difflib
import hashlib
from pathlib import Path
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parents[1]
REV = "60f362be1754a361c2bca8d6663a366afc58a92b"
URL = f"https://raw.githubusercontent.com/shubhamphal/erdos-892/{REV}/"
SHA = "af240eb19562d6d8a2aa1b3495f1e4f1ce101d080998a9d651097f51d2949a1c"
LICENSE_SHA = "c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4"
HEADER = """/-
Third-party proof by Shubham Milind Phal and Gemini (Google DeepMind).
Copyright and license apply as in the upstream project, Apache-2.0.
Source https://github.com/shubhamphal/erdos-892/blob/60f362be1754a361c2bca8d6663a366afc58a92b/Erdos892.lean
Local changes for this distribution by the chain-rounding project, December 2026.
Updated Mathlib names, two induction case labels and two ring normalizations for Lean 4.36.0.
Theorem statements and mathematical arguments are unchanged.
See ../../third_party/Phal-Gemini/LICENSE and ../../check/upstream.py.
-/
"""


def port(src: str) -> str:
    for a, b in (
        ("Mathlib.Data.Real.Basic", "Mathlib.Basic.Real.Basic"),
        ("| h u ih =>", "| ind u ih =>"),
        ("| h w ih =>", "| ind w ih =>"),
        ("rw [this]; push_cast; ring", "rw [this]; push_cast; ring_nf"),
        ("dif_pos", "dite_eq_left"), ("dif_neg", "dite_eq_right"),
        ("if_pos", "ite_eq_left"), ("if_neg", "ite_eq_right"),
        ("prod_le_prod'", "prod_le_prod"),
        ("prod_le_prod_of_subset_of_one_le'", "prod_le_prod_of_subset_of_one_le"),
    ):
        if a not in src:
            raise ValueError(a)
        src = src.replace(a, b)
    return HEADER + src


def get(name: str, digest: str) -> bytes:
    with urlopen(URL + name, timeout=60) as f:
        data = f.read()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"Upstream digest mismatch for {name}")
    return data


def main():
    src = get("Erdos892.lean", SHA)
    expected = port(src.decode())
    actual = (ROOT / "lean/Erdos892/PhalGemini.lean").read_text(encoding="utf-8")
    if expected != actual:
        print("".join(difflib.unified_diff(expected.splitlines(True),
                                           actual.splitlines(True))))
        raise ValueError("Upstream port mismatch")
    if (ROOT / "third_party/Phal-Gemini/LICENSE").read_bytes() != get("LICENSE", LICENSE_SHA):
        raise ValueError("Upstream license mismatch")
    print("The port and license match the pinned Phal/Gemini sources and documented changes.")


if __name__ == "__main__":
    main()
