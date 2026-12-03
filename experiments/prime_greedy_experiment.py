"""Reproduce a bounded A367082 prefix and audit first appearances."""

from functools import cache


@cache
def prime_factors(n):
    factors = set()
    d = 2
    while d * d <= n:
        if n % d == 0:
            factors.add(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        factors.add(n)
    return frozenset(factors)


def generate(length):
    terms = [1, 2]
    choices = [None, None]
    visited = set(terms)
    next_multiplier = {}
    fallbacks = []
    while len(terms) < length:
        older, newer = map(prime_factors, terms[-2:])
        difference = older ^ newer
        if difference:
            prime = max(difference)
        else:
            prime = 2
            while prime in older or prime_factors(prime) != {prime}:
                prime += 1
            fallbacks.append((len(terms) + 1, tuple(terms[-2:]), prime))
        multiplier = next_multiplier.get(prime, 1)
        while prime * multiplier in visited:
            multiplier += 1
        value = prime * multiplier
        next_multiplier[prime] = multiplier + 1
        visited.add(value)
        terms.append(value)
        choices.append(prime)
    return terms, choices, fallbacks


def main():
    limit = 30000
    terms, choices, fallbacks = generate(limit)
    assert terms[:26] == [
        1, 2, 4, 3, 6, 8, 9, 12, 10, 5, 14, 7, 16, 21, 28, 15,
        35, 42, 20, 49, 56, 18, 63, 70, 25, 77,
    ]
    assert len(set(terms)) == limit

    introduced = set()
    prime_terms = []
    direct = products = 0
    for index, value in enumerate(terms):
        if prime_factors(value) == {value}:
            prime_terms.append(value)
        fresh = prime_factors(value) - introduced
        if not fresh:
            continue
        assert len(fresh) == 1
        new_prime = next(iter(fresh))
        assert not introduced or max(introduced) < new_prime
        introduced.add(new_prime)
        if value == new_prime:
            direct += 1
        else:
            products += 1
            assert value == choices[index] * new_prime
            if index + 1 < limit:
                assert terms[index + 1] == new_prime
        if new_prime > 2:
            assert index <= (new_prime - 1) ** 2

    assert prime_terms == sorted(prime_terms)
    largest_prime = max(prime_terms)
    assert prime_terms == [k for k in range(2, largest_prime + 1)
                           if prime_factors(k) == {k}]
    print(f'{limit} terms, {len(prime_terms)} prime terms through {largest_prime}')
    print(f'Prime introductions: {direct} direct, {products} via a product')
    print(f'Fallback occurrences: {len(fallbacks)}. First five: {fallbacks[:5]}')
    visited = set(terms)
    first_omission = next((n for n in range(1, limit + 1) if n not in visited), None)
    print(f'Least integer absent from this prefix: {first_omission}')


if __name__ == '__main__':
    main()
