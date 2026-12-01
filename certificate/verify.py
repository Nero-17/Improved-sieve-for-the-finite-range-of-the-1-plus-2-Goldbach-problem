"""Check the single-sieve comparison. Requires Python 3.10+ and NumPy."""
from decimal import Decimal
from fractions import Fraction
from pathlib import Path
import argparse
import hashlib
import json
import subprocess
import sys


def run(path, *arguments):
    subprocess.run([sys.executable, "-B", str(root / path), *arguments], cwd=root, check=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so proof checks are active.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--recompute-low", action="store_true")
    parser.add_argument("--workers", type=int, default=1)
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    for line in (root / "SHA256SUMS").read_text(encoding="utf8").splitlines():
        expected, name = line.split("  ", 1)
        assert hashlib.sha256((root / name).read_bytes()).hexdigest() == expected, name
    cert = root / "section4-r016-certificate.jsonl"
    rows = [json.loads(line) for line in cert.read_text().splitlines()]
    left = Fraction("42.83")
    gaps = []
    for row in rows:
        assert Fraction(row["left"]) == left < Fraction(row["right"])
        left = Fraction(row["right"])
        gap = Decimal(row["ordinary"]) - Decimal(row["switched"])
        assert gap == Decimal(row["net"]) and Decimal(row["switched"]) < Decimal(".4")
        gaps.append(gap)
    assert len(rows) == 135 and left == 90
    assert min(gaps) == Decimal(".000352165717")
    print("135 intervals cover [42.83,90]; minimum", min(gaps), flush=True)
    run("continuous.py")
    run("upper_endpoint.py")
    if args.recompute_low:
        run("work/q248-middle/nov30-final.py", "verify", str(cert), "--workers", str(args.workers))
    print("All requested checks passed.")
