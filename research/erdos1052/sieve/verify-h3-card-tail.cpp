// Directed rational upper bounds for simple-chain abundance, scaled by 2^44.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <iterator>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using Integer = std::int64_t;
using Wide = __int128_t;
constexpr Integer scale = Integer(1) << 44;
constexpr int cutoff = 100000;
constexpr int primality_limit = 146 * cutoff;

Integer up(Integer numerator, Integer denominator) {
    return (Wide(numerator) * scale + denominator - 1) / denominator;
}
Integer mul(Integer a, Integer b) { return (Wide(a) * b + scale - 1) / scale; }
Integer divup(Integer a, Integer b) { return (Wide(a) * scale + b - 1) / b; }
Integer per(Integer a, int b) { return (a + b - 1) / b; }
Integer trillionths(Integer a) { return (Wide(a) * 1000000000000LL + scale - 1) / scale; }

std::vector<char> prime(primality_limit + 1, true);
std::vector<int> candidates, fixed;
Integer full_discount[cutoff + 1], default_discount[cutoff + 1];

void initialize() {
    prime[0] = prime[1] = false;
    for (int k = 2; k * k <= primality_limit; ++k) {
        if (prime[k]) {
            for (int j = k * k; j <= primality_limit; j += k) prime[j] = false;
        }
    }
    for (int p = 7; p < 10000; ++p) {
        if (prime[p]) candidates.push_back(p);
    }
    for (int d = 2; d <= cutoff; d += 6) {
        int p = d - 1;
        Integer full = Wide(350) * scale / (Integer(156) * d);
        full_discount[d] = full;
        if (p < 13 || !prime[p]) {
            default_discount[d] = full;
            continue;
        }
        Integer weight;
        if (p == 19) {
            Integer after37 = std::max(up(2,294), up(1,73) + up(2,582));
            weight = up(1,19) + std::max(up(2,150), up(1,37) + after37);
        } else if (p == 31) {
            weight = up(1,31) + std::max(up(2,246), up(1,61) + up(2,486));
        } else {
            int k = 2;
            while (k < 146 && !prime[k*p-1]) k += 6;
            weight = up(1,p) + up(2,k*p-2);
        }
        default_discount[d] = std::max(Integer(0), full - weight);
    }
}

struct Core {
    Integer mass, signed_mass, abundance, discount;
    std::vector<int> smooth;
};

Core append_prime(const Core& previous, int p) {
    Core current = previous;
    current.mass = mul(previous.mass, up(p,p-1));
    current.signed_mass = mul(previous.signed_mass, up(p,p-(p%3 == 1 ? 1 : -1)));
    current.abundance = mul(previous.abundance, scale + up(1,Integer(p)*p));
    for (int d : previous.smooth) {
        if (d == p+1) current.discount += full_discount[d] - default_discount[d];
        for (Integer h = Integer(d)*p; h <= cutoff; h *= p) {
            current.smooth.push_back(h);
            current.discount += default_discount[h];
        }
    }
    return current;
}

Integer region_bound(const Core& core, int index, int remaining) {
    if (index + remaining >= static_cast<int>(candidates.size())) {
        throw std::runtime_error("prime table exhausted");
    }
    Integer product = up(257,256), abundance = core.abundance;
    for (int i = 0; i < remaining; ++i) {
        int p = candidates[index+i];
        product = mul(product, up(p,p-1));
        abundance = mul(abundance, scale + up(1,Integer(p)*p));
    }
    int d = 2 * (remaining ? std::min(257,candidates[index]) : 257);
    Integer parity = per(core.mass + per(core.signed_mass,3), 2);
    Integer outside = mul(mul(up(d,d-1) + up(d,d-2), parity), product-scale);
    Integer weight = mul(up(350,156), parity) - core.discount + outside;
    if (weight < 0 || weight >= scale) return 3 * scale; // Prevent pruning.
    Integer term = scale, sum = scale;
    for (int i = 1; i <= 4; ++i) {
        term = per(mul(term,weight),i);
        sum += term;
    }
    term = per(mul(term,weight),5);
    sum += divup(term, scale - per(weight,6));
    return mul(abundance,sum);
}

void print_row(const std::vector<int>& row, Integer value) {
    for (int p : row) std::cout << ' ' << p;
    std::cout << "; upper " << trillionths(value) << "/10^12\n";
}

// 0 uses the original chain bound, 1 uses adaptive 5-balance, and 2 also
// accounts for the forced 13 and the combined 5-adic cost of four leaves.
int balance_mode = 0;
constexpr int potential_leaves[] = {19,79,199,499};
constexpr int five_cost[] = {1,1,2,3};

Integer capacity_loss(int fixed_mask) {
    Integer best = scale;
    for (int allowed = 0; allowed < 16; ++allowed) {
        int cost = 0;
        Integer omitted = 0;
        for (int i = 0; i < 4; ++i) {
            if (fixed_mask & (1 << i)) continue;
            if (allowed & (1 << i)) cost += five_cost[i];
            else omitted += scale / potential_leaves[i];
        }
        if (cost <= 2) best = std::min(best,omitted);
    }
    return best;
}

Integer balance_bound(Integer ordinary) {
    if (balance_mode == 0 || ordinary >= 3*scale ||
        !std::binary_search(fixed.begin(),fixed.end(),7)) return ordinary;
    static const auto losses = [] {
        std::vector<Integer> table;
        for (int mask = 0; mask < 16; ++mask) table.push_back(capacity_loss(mask));
        return table;
    }();
    int fixed_mask = 0;
    Integer missing = 0;
    for (int i = 0; i < 4; ++i) {
        if (std::binary_search(fixed.begin(),fixed.end(),potential_leaves[i])) fixed_mask |= 1 << i;
        else missing += scale / potential_leaves[i];
    }
    bool use_13 = balance_mode == 2 && !std::binary_search(fixed.begin(),fixed.end(),13);
    Integer forced_13 = use_13 ? scale/51 : 0;
    Integer first = mul(ordinary,up(626*25,625*26));
    Integer second = mul(ordinary,up(344*49,343*50));
    if (balance_mode == 2) second = divup(second,scale + forced_13 + losses[fixed_mask]);
    Integer third = divup(ordinary,scale + forced_13 + missing);
    for (int p : fixed) {
        if (p == 7 || (p%5 != 2 && p%5 != 3)) continue;
        Integer square = Integer(p)*p;
        third = mul(third,up(square*p+1,p*(square+1)));
    }
    return std::max({first,second,third});
}

std::uint64_t closed_count = 0, survivor_count = 0;
Integer worst_closed = 0, worst_surviving = 0;
std::vector<int> worst_fixed;
int worst_b = 0, worst_remaining = 0, largest_survivor_prime = 0;
std::set<int> common;
bool dump_survivors = false, stop_first = false;

void record_survivor(Integer bound) {
    std::set<int> row(fixed.begin(),fixed.end());
    if (survivor_count == 0) {
        common = row;
    } else {
        std::set<int> intersection;
        std::set_intersection(row.begin(),row.end(),common.begin(),common.end(),
                              std::inserter(intersection,intersection.end()));
        common = std::move(intersection);
    }
    if (dump_survivors) { std::cout << "tuple"; print_row(fixed,bound); }
    ++survivor_count;
    largest_survivor_prime = std::max(largest_survivor_prime,fixed.back());
    worst_surviving = std::max(worst_surviving,bound);
}

bool traverse(const Core& core, int index, int remaining) {
    for (;; ++index) {
        Integer bound = balance_bound(region_bound(core,index,remaining));
        if (bound < 2*scale) {
            ++closed_count;
            if (bound > worst_closed) {
                worst_closed = bound;
                worst_fixed = fixed;
                worst_b = candidates[index];
                worst_remaining = remaining;
            }
            return true;
        }
        if (remaining == 0) {
            if (stop_first) { std::cout << "barrier"; print_row(fixed,bound); return false; }
            record_survivor(bound);
            return true;
        }
        int p = candidates[index];
        fixed.push_back(p);
        if (!traverse(append_prime(core,p),index+1,remaining-1)) return false;
        fixed.pop_back();
    }
}

int main(int argc, char** argv) {
    initialize();
    Core core{scale,scale,mul(scale+up(1,1<<16),scale+up(1,257*257)),0,{}};
    for (int d = 1; d <= cutoff; d *= 2) {
        core.smooth.push_back(d);
        core.discount += default_discount[d];
    }
    core = append_prime(core,5);
    int card = argc > 1 ? std::stoi(argv[1]) : 18;
    if (card < 14 || card > 24) throw std::invalid_argument("expected a size from 14 to 24");
    balance_mode = card < 19 ? 0 : (card <= 20 ? 1 : 2);
    if (argc > 2 && std::string(argv[2]) == "--adaptive-first") balance_mode = 1;
    dump_survivors = argc > 2 && std::string(argv[2]) == "--dump";
    stop_first = argc > 2 && (std::string(argv[2]) == "--first" ||
                              std::string(argv[2]) == "--adaptive-first");
    bool traversed = traverse(core,0,card-2);
    std::cout << "card=" << card << " traversed=" << traversed << " closed_regions=" << closed_count
              << " tail_start=" << worst_b << " remaining=" << worst_remaining << " max_closed";
    print_row(worst_fixed,worst_closed);
    std::cout << "survivors=" << survivor_count << " common=";
    for (int p : common) std::cout << p << ' ';
    std::cout << " largest prime " << largest_survivor_prime << " largest upper "
              << trillionths(worst_surviving) << "/10^12\n";
    return traversed ? 0 : 1;
}
