#include <array>
#include <cassert>
#include <iostream>
using namespace std;

long long choose(int n, int k) {
    long long value = 1;
    for (int i = 1; i <= k; ++i) value = value * (n - i + 1) / i;
    return value;
}

struct Search {
    const int m, k, center = 0;
    array<int, 100> anchors{}, counts{};
    long long rejected = 0, leaves = 0, solutions = 0;
    int deficit = 2 * m;

    void update(int t, int delta) {
        if (delta == 1 && counts[t]++ < 2) --deficit;
        if (delta == -1 && --counts[t] < 2) ++deficit;
    }

    void run(int n, int lo) {
        const int hi = center ? m / 2 : (m - 1) / 2;
        const int needed = (k - n) / 2;
        const int remaining = k * (k - 1) / 2 - n * (n - 1) / 2;
        if (deficit > remaining) {
            rejected += choose(hi - lo + 1, needed);
            return;
        }
        if (needed == 0) {
            ++leaves;
            if (deficit == 0) ++solutions;
            return;
        }
        for (int i0 = lo; i0 <= hi - needed + 1; ++i0) {
            const int a = center ? (i0 == hi ? 0 : i0 + 1) : i0;
            const int b = (m + center - a) % m;
            anchors[n] = a;
            anchors[n + 1] = b;
            update(center, 1);
            for (int i = 0; i < n; ++i) {
                update((anchors[i] + a) % m, 1);
                update((anchors[i] + b) % m, 1);
            }
            run(n + 2, i0 + 1);
            for (int i = 0; i < n; ++i) {
                update((anchors[i] + a) % m, -1);
                update((anchors[i] + b) % m, -1);
            }
            update(center, -1);
        }
    }
};


int main() {
    for (auto [center, fixed] : {pair{0, 0}, pair{0, 2}, pair{1, 0}}) {
        Search search{72, 18, center};
        if (fixed == 2) {
            search.anchors[1] = 36;
            search.update(36, 1);
        }
        search.run(fixed, 1);
        const long long total = choose(center ? 36 : 35, (18 - fixed) / 2);
        assert(search.rejected + search.leaves == total);
        cout << center << ' ' << fixed << ' ' << total << ' ' << search.rejected << ' '
             << search.leaves << ' ' << search.solutions << '\n';
    }
}
