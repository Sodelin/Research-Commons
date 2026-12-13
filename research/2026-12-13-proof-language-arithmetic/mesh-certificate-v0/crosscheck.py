#!/usr/bin/env python3
"""Independent Fraction-based smoke test for the native mesh verifier."""

from fractions import Fraction
from subprocess import run
from sys import argv


def compositions(n):
    if n == 0:
        yield ()
        return
    for first in range(1, n + 1):
        for rest in compositions(n - first):
            yield (first, *rest)


def model(n, widths):
    x = Fraction()
    area = Fraction()
    for h in widths:
        step = Fraction(h, n)
        area += 2 * x * step
        x += step
    assert x == 1
    deficit = 1 - area
    a, d = (r * n * n for r in (area, deficit))
    assert a.denominator == d.denominator == 1
    return a.numerator, d.numerator, deficit


def wire(n, epsilon, a, d, widths):
    return " ".join(map(str, (n, epsilon.numerator, epsilon.denominator, a, d, *widths))) + "\n"


def main():
    executable = argv[1]
    columns = [0, 0, 0]
    expected = [(0, "VALID pass"), (0, "VALID fail"), (1, "REJECT ")]

    def expect(text, ix):
        got = run([executable], input=text, text=True, capture_output=True, timeout=5)
        code, marker = expected[ix]
        message = got.stdout.strip()
        matches = message.startswith(marker) if ix == 2 else message == marker
        if got.returncode != code or not matches:
            raise AssertionError((text, expected[ix], got.returncode, got.stdout, got.stderr))
        columns[ix] += 1

    for n in range(1, 9):
        for widths in compositions(n):
            area, defect, error = model(n, widths)
            # exact equality passes, and a strict smaller positive rational misses
            expect(wire(n, error, area, defect, widths), 0)
            expect(wire(n, error / 2, area, defect, widths), 1)
            # Preserve the telescope but forge the split between rectangle and error.
            expect(wire(n, error, area + 1, defect - 1, widths), 2)
    for malformed in ("", "1 1 0 0 1 1", "1 1 1 0 1 0 1", "-1 1 1 0 1 1",
                      "18446744073709551616 1 1 0 0 18446744073709551616",
                      f"1 {(1 << 128)} 1 0 1 1"):
        expect(malformed, 2)
    print(f"exact fractional oracle matched: pass={columns[0]} miss={columns[1]} invalid={columns[2]}")


if __name__ == "__main__":
    main()
