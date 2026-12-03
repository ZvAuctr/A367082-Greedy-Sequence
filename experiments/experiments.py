from collections import Counter
from itertools import combinations, product
from prime_greedy_experiment import generate, prime_factors

def is_trigger(u, v, q):
    small, large = sorted((u, v))
    if q*q not in (small, large):
        return False
    other = large if small == q*q else small
    k, rem = divmod(other, q)
    return rem == 0 and abs(k-q) == 1 and k > 0 and k & (k-1) == 0


def check_regular_pairs():
    # An exhaustive test of local admissible regular multiplier pairs. The
    # cofactor bound and absence of skipped composites are necessary conditions.
    checked = triggers = 0
    for q in range(11, 150):
        if prime_factors(q) != {q}:
            continue
        for k in range(2, 2*q):
            for ell in range(k+1, min(k+4, 2*q)):
                if any(prime_factors(j) != {j} for j in range(k+1, ell)):
                    continue
                left, right = prime_factors(q*k), prime_factors(q*ell)
                difference = left ^ right
                chooses_two = max(difference) == 2 if difference else 2 not in left
                trigger = is_trigger(q*k, q*ell, q)
                assert chooses_two == trigger, (q,k,ell)
                checked += 1
                triggers += trigger
    print(f"{checked} admissible consecutive regular multiplier pairs, {triggers} triggers.")


def check_epochs():
    a, choice, _ = generate(5000)
    maximum = 0
    starts = []
    for i, value in enumerate(a):
        largest = max(prime_factors(value), default=0)
        if largest > maximum:
            maximum = largest
            starts.append((i, largest))
    checked = exposures = 0
    types = Counter()
    observed_triggers = []
    for (lo, q), (hi, _) in zip(starts, starts[1:]):
        if q < 11:
            continue
        assert lo + 1 >= q
        regular = [i for i in range(lo, hi) if choice[i] == q]
        assert hi-lo <= 4*len(regular)+3
        for i in range(lo, hi):
            if a[i] % q == 0 and choice[i] != q:
                assert a[i] == choice[i] * q
        for p in range(3, min(q-2, len(regular)-1), 2):
            if prime_factors(p) != {p}:
                continue
            i = a.index(p*q, lo, hi)
            if choice[i] == p:
                types['side'] += 1
            elif a[i-1] % q == 0:
                assert choice[i-1] == q and choice[i+1] == p
                types['preceding'] += 1
            else:
                assert a[i+1] == (p+1)*q and choice[i+2] == p
                types['following'] += 1
            exposures += 1
        # Include the choice producing the next birth in the previous interval.
        trigger_indices = [i for i in range(lo+1, hi) if is_trigger(a[i-1], a[i], q)]
        for i in trigger_indices:
            assert choice[i+1] == 2
            observed_triggers.append((q, i+2))
        if not trigger_indices:
            twos = [i for i in range(lo, hi) if choice[i+1] == 2]
            assert twos == ([lo+1] if choice[lo] == 2 else [])
        checked += 1
    print(f"{checked} complete prime intervals; {exposures} eligible odd-prime cases:", dict(types))
    print("Triggers (prime, output position) in complete intervals q>=11:", observed_triggers)
    print("Choices of 2, indexed by generated output:",
          [(i+1, a[i-2], a[i-1], a[i]) for i, s in enumerate(choice) if s == 2])


if __name__ == "__main__":
    check_regular_pairs()
    check_epochs()
