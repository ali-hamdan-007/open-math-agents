#include <cstdint>
#include <iostream>
#include <vector>

std::uint64_t pow_mod(std::uint64_t base, std::uint64_t exponent,
                      std::uint64_t modulus) {
    std::uint64_t result = 1;
    while (exponent) {
        if (exponent & 1)
            result = static_cast<__uint128_t>(result) * base % modulus;
        exponent >>= 1;
        base = static_cast<__uint128_t>(base) * base % modulus;
    }
    return result;
}

int main(int argc, char **argv) {
    const std::uint64_t limit = argc == 2 ? std::stoull(argv[1]) : 100000000;
    if (limit < 6 || limit > 1000000000 || limit % 2)
        return 2;
    std::vector<bool> composite(limit / 2);
    for (std::uint64_t i = 3; i * i <= limit; i += 2) {
        if (composite[i / 2])
            continue;
        for (std::uint64_t j = i * i; j < limit; j += 2 * i)
            composite[j / 2] = true;
    }
    std::uint64_t prime_count = 1;
    std::uint64_t hits = 0;
    for (std::uint64_t p = 3; p < limit; p += 2) {
        if (composite[p / 2])
            continue;
        ++prime_count;
        if (p == 5 || pow_mod(5, p - 1, p * p) != 1)
            continue;
        ++hits;
        std::uint64_t m = p - 1;
        std::uint64_t odd = m;
        for (std::uint64_t d = 2; d * d <= odd; ++d) {
            if (odd % d)
                continue;
            while (odd % d == 0)
                odd /= d;
            while (m % d == 0 && pow_mod(5, m / d, p) == 1)
                m /= d;
        }
        if (odd > 1 && m % odd == 0 && pow_mod(5, m / odd, p) == 1)
            m /= odd;
        std::cout << p << ' ' << p % 3 << ' ' << p % 25 << ' ' << m << '\n';
    }
    std::cout << "limit " << limit << " primes " << prime_count
              << " hits " << hits << '\n';
}
