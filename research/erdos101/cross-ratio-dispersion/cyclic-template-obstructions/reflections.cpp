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
    const int m, k;
    array<int, 100> anchors{}, counts{};
    long long rejected = 0, leaves = 0, solutions = 0;
    int deficit = 2 * m;

    void update(int t, int delta) {
        if (delta == 1 && counts[t]++ < 2) --deficit;
        if (delta == -1 && --counts[t] < 2) ++deficit;
    }

    void run(int n, int lo) {
        const int hi = (m - 1) / 2;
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
        for (int a = lo; a <= hi - needed + 1; ++a) {
            anchors[n] = a;
            anchors[n + 1] = m - a;
            update(0, 1);
            for (int i = 0; i < n; ++i) {
                update((anchors[i] + a) % m, 1);
                update((anchors[i] + m - a) % m, 1);
            }
            run(n + 2, a + 1);
            for (int i = 0; i < n; ++i) {
                update((anchors[i] + a) % m, -1);
                update((anchors[i] + m - a) % m, -1);
            }
            update(0, -1);
        }
    }
};

int main() {
    for (auto [k, m] : {pair{13, 37}, pair{14, 43}, pair{15, 50}, pair{16, 57}, pair{17, 64}, pair{17, 65}, pair{18, 73}}) {
        Search search{m, k};
        search.run(k % 2, 1);
        const long long total = choose((m - 1) / 2, k / 2);
        assert(search.rejected + search.leaves == total);
        cout << k << ' ' << m << ' ' << total << ' ' << search.rejected << ' '
             << search.leaves << ' ' << search.solutions << '\n';
    }
    Search near{64, 17};
    near.anchors[1] = 32;
    near.anchors[2] = 1;
    near.update(32, 1);
    near.update(1, 1);
    near.update(33, 1);
    near.run(3, 2);
    const long long total = choose(30, 7);
    assert(near.rejected + near.leaves == total);
    cout << "17 64 near " << total << ' ' << near.rejected << ' '
         << near.leaves << ' ' << near.solutions << '\n';
}
