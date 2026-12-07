#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

// Number of different half-Parikh vectors in the letterwise t-fold expansion.
int count_types(const std::string& word, int t) {
    const int n = static_cast<int>(word.size()) * t;
    std::vector<int> prefix(n + 1), seen(n / 2 + 1, -1);
    for (int i = 0; i < n; ++i)
        prefix[i + 1] = prefix[i] + (word[i / t] == '1');
    int count = 0;
    for (int k = 1; 2 * k <= n; ++k) {
        for (int i = 0; i + 2 * k <= n; ++i) {
            const int ones = prefix[i + k] - prefix[i];
            if (seen[ones] != k && prefix[i + 2*k] - prefix[i+k] == ones) {
                seen[ones] = k;
                ++count;
            }
        }
    }
    return count;
}

int main(int argc, char** argv) {
    const int max_n = argc > 1 ? std::atoi(argv[1]) : 18;
    if (max_n < 1 || max_n > 30) return 2;
    for (int n = 1; n <= max_n; ++n) {
        int min_odd = 2*n, min_even = 2*n;
        for (std::uint32_t mask = 0; mask < (std::uint32_t(1) << (n-1)); ++mask) {
            std::string w(n, '0');
            for (int i=1; i<n; ++i)
                if ((mask >> (i-1)) & 1u) w[i]='1';
            int c[5] = {};
            for (int t=1; t<=4; ++t) c[t] = count_types(w,t);
            const int odd = c[3] - c[1], even = c[4] - c[2];
            if (2*odd < n || 2*even < n || c[1] < n/4 || c[2] < n/2) {
                std::cout << "Candidate " << w << ' ' << c[1] << ' ' << c[2]
                          << ' ' << c[3] << ' ' << c[4] << std::endl;
                return 1;
            }
            min_odd = std::min(odd,min_odd);
            min_even = std::min(even,min_even);
        }
        std::cout << n << ' ' << (std::uint32_t(1) << (n-1)) << ' ' << min_odd
                  << ' ' << min_even << std::endl;
    }
}
