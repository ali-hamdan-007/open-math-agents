// g++ -O3 -std=c++17 search_forests.cpp -o search_forests
// ./search_forests [inclusive_limit [--list]]
// --list prints the prime, leaf mask, and order (0 outside residue 13 mod 24).
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <queue>
#include <string>
#include <utility>
#include <vector>

using Integer = std::uint64_t;
using Node = std::pair<Integer, Integer>;  // prime and mask of Mersenne leaf exponents
constexpr Integer maximum = 1000000000000000000ULL;

Integer multiply_mod(Integer a, Integer b, Integer modulus) {
    return static_cast<__uint128_t>(a) * b % modulus;
}

Integer power_mod(Integer base, Integer exponent, Integer modulus) {
    Integer result = 1;
    while (exponent) {
        if (exponent % 2) result = multiply_mod(result, base, modulus);
        base = multiply_mod(base, base, modulus);
        exponent /= 2;
    }
    return result;
}

bool is_prime(Integer n) {
    if (n < 2) return false;
    for (Integer p : {2, 3, 5, 7, 11, 13, 17}) {
        if (n % p == 0) return n == p;
    }
    Integer odd_part = n - 1;
    while (odd_part % 2 == 0) odd_part /= 2;

    // Deterministic Miller-Rabin witnesses for n < 2^64.
    for (Integer base : {2, 325, 9375, 28178, 450775, 9780504, 1795265022}) {
        if (base % n == 0) continue;
        Integer x = power_mod(base % n, odd_part, n);
        if (x == 1 || x == n - 1) continue;
        for (Integer exponent = 2 * odd_part; exponent < n - 1; exponent *= 2) {
            x = multiply_mod(x, x, n);
            if (x == n - 1) break;
        }
        if (x != n - 1) return false;
    }
    return true;
}

Integer proper_factor(Integer n) {
    if (n % 2 == 0) return 2;
    for (Integer shift = 1; ; ++shift) {
        auto next = [=](Integer x) { return (multiply_mod(x, x, n) + shift) % n; };
        Integer slow = 2, fast = 2, divisor = 1;
        while (divisor == 1) {
            slow = next(slow);
            fast = next(next(fast));
            Integer difference = std::max(slow, fast) - std::min(slow, fast);
            divisor = std::gcd(difference, n);
        }
        if (divisor < n) return divisor;
    }
}

void factor(Integer n, std::vector<Integer>& primes) {
    if (n == 1) return;
    if (is_prime(n)) {
        primes.push_back(n);
        return;
    }
    Integer divisor = proper_factor(n);
    factor(divisor, primes);
    factor(n / divisor, primes);
}

Integer order_of_minus_four(Integer p) {
    // p = 13 mod 24 implies h = (p-1)/4 is odd and (2/p) = -1.
    // Euler's criterion gives (-4)^h = -2^((p-1)/2) = 1 mod p.
    Integer order = (p - 1) / 4;
    std::vector<Integer> factors;
    factor(order, factors);
    for (Integer f : factors) {
        if (order % f == 0 && power_mod(p - 4, order / f, p) == 1) order /= f;
    }
    return order;
}

class ForestSearch {
    const Integer limit;
    const bool list;
    std::vector<Node> processed;
    std::priority_queue<Node, std::vector<Node>, std::greater<Node>> pending;
    std::map<Integer, std::vector<Node>> by_order;

    // Append an increasing sequence of smaller odd children to the largest.
    // Disjoint leaf masks guarantee disjoint trees: a shared vertex has a leaf.
    void generate(Integer odd_product, std::size_t first, Integer leaf_mask) {
        Integer exponent = 1;
        for (Integer m = 2 * odd_product; m <= limit + 1; m *= 2, ++exponent) {
            if (m % 3 == 2 && is_prime(m - 1)) {
                Integer leaves = leaf_mask;
                if (leaves == 0) leaves = Integer{1} << exponent;
                pending.emplace(m - 1, leaves);
            }
        }
        for (std::size_t j = first; j < processed.size(); ++j) {
            auto [child, leaves] = processed[j];
            if (child > (limit + 1) / 2 / odd_product) break;
            if ((leaf_mask & leaves) == 0)
                generate(odd_product * child, j + 1, leaf_mask | leaves);
        }
    }

public:
    ForestSearch(Integer limit, bool list) : limit(limit), list(list) {}

    void run() {
        generate(1, 0, 0);  // terminal primes 2^k - 1 congruent to 1 mod 3
        Integer candidates = 0, pairs = 0, disjoint_pairs = 0;
        while (!pending.empty()) {
            auto [p, leaves] = pending.top();
            pending.pop();
            Integer order = 0;
            if (p % 24 == 13) {
                ++candidates;
                order = order_of_minus_four(p);
                auto& earlier = by_order[order];
                for (auto [other, other_leaves] : earlier) {
                    ++pairs;
                    if ((leaves & other_leaves) == 0) {
                        ++disjoint_pairs;
                        std::cout << "disjoint pair " << other << ' ' << p
                                  << " order " << order << '\n';
                    }
                }
                earlier.emplace_back(p, leaves);
            }
            if (list) std::cout << p << ' ' << leaves << ' ' << order << '\n';
            // Each nonterminal is generated exactly when its largest child
            // is processed. Children are all strictly smaller than the parent.
            generate(p, 0, leaves);
            processed.emplace_back(p, leaves);
        }
        std::cerr << "trees " << processed.size() << ", candidates " << candidates
                  << ", distinct orders " << by_order.size() << ", pairs " << pairs
                  << ", disjoint pairs " << disjoint_pairs << '\n';
    }
};

int main(int argc, char** argv) {
    Integer limit = maximum;
    if (argc > 1) {
        char* end;
        limit = std::strtoull(argv[1], &end, 10);
        if (!argv[1][0] || *end || limit > maximum) return 2;
    }
    if (argc > 3 || (argc == 3 && std::string(argv[2]) != "--list")) return 2;
    ForestSearch(limit, argc == 3).run();
}
