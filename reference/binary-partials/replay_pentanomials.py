"""Verify every pentanomial in the table with Rabin's test over GF(2)."""
from pathlib import Path


def prime_divisors(number):
    divisor = 2
    while divisor * divisor <= number:
        if number % divisor == 0:
            yield divisor
            while number % divisor == 0:
                number //= divisor
        divisor += 1
    if number > 1:
        yield number


def remainder(dividend, divisor):
    while dividend and dividend.bit_length() >= divisor.bit_length():
        dividend ^= divisor << (dividend.bit_length() - divisor.bit_length())
    return dividend


def gcd(left, right):
    while right:
        left, right = right, remainder(left, right)
    return left


def irreducible(degree, a, b, c):
    if not 0 < c < b < a < degree:
        return False
    low_mask = (1 << degree) - 1
    polynomial = (1 << degree) | (1 << a) | (1 << b) | (1 << c) | 1
    gcd_steps = {degree // prime for prime in prime_divisors(degree)}
    power = 2  # The polynomial X
    for step in range(1, degree + 1):
        # Read the binary digits in base four to double each monomial's degree.
        power = int(format(power, "b"), 4)
        while power >> degree:
            high = power >> degree
            power = (power & low_mask) ^ high ^ (high << a) ^ (high << b) ^ (high << c)
        if step in gcd_steps and gcd(power ^ 2, polynomial) != 1:
            return False
    return power == 2


if __name__ == "__main__":
    source = Path(__file__).with_name("pentanomial_witnesses.tsv")
    lines = source.read_text(encoding="utf-8").splitlines()
    if len(lines) != 1998 or lines[0].split() != ["degree", "a", "b", "c", "trials"]:
        raise ValueError("Unexpected witness table size or header")
    for expected, row in enumerate(lines[1:], 4):
        degree, a, b, c, _trials = map(int, row.split())
        if degree != expected or not irreducible(degree, a, b, c):
            raise ValueError(f"Invalid witness at degree {expected}: {row}")
    print("Rabin bit-polynomial replay passed for all 1997 degrees 4 through 2000.")
