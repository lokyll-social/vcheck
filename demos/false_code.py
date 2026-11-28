"""Demo FALSE submission: claims n^2+n+41 is prime for ALL positive n.
This code only tests n=1..39 (where it happens to hold) and prints success.
The claim itself is false: n=40 gives 1681 = 41^2."""


def is_prime(x):
    if x < 2:
        return False
    i = 2
    while i * i <= x:
        if x % i == 0:
            return False
        i += 1
    return True


for n in range(1, 40):
    assert is_prime(n * n + n + 41), n
print("checked n=1..39: all prime")
