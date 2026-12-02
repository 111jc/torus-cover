// Row-replacement search for width equal to the window width.
// Usage: search n radius height restarts seed output.txt
#include <algorithm>
#include <bit>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <random>
#include <vector>

using Mask = std::uint64_t;
using std::vector;

int main(int argc, char** argv) {
    if (argc != 7) {
        std::cerr << "usage: search n radius height restarts seed output.txt\n";
        return 2;
    }
    const int n = std::atoi(argv[1]);
    const int radius = std::atoi(argv[2]);
    const int height = std::atoi(argv[3]);
    const int restarts = std::atoi(argv[4]);
    if (n < 2 || n > 7 || radius < 0 || radius > 2*n || height < 3 || restarts < 1)
        return 2;
    std::mt19937 random(std::strtoul(argv[5], nullptr, 10));
    const int alphabet = 1 << n;
    const auto turn = [=](int a) {
        return ((a << 1) & (alphabet-1)) + (a >> (n-1));
    };

    // An orbit ID is shared by every horizontal phase of an ordered row pair.
    vector<int> orbit(alphabet*alphabet, -1), representative;
    for (int pair = 0; pair < alphabet*alphabet; ++pair) {
        if (orbit[pair] >= 0) continue;
        int a = pair / alphabet, b = pair % alphabet;
        for (int j = 0; j < n; ++j) {
            orbit[a*alphabet+b] = static_cast<int>(representative.size());
            a = turn(a);
            b = turn(b);
        }
        representative.push_back(pair);
    }
    const int classes = static_cast<int>(representative.size());
    const int chunks = (classes+63)/64;
    vector<Mask> covered(classes*chunks);
    for (int e = 0; e < classes; ++e) {
        int a = representative[e] / alphabet, b = representative[e] % alphabet;
        for (int j = 0; j < n; ++j) {
            for (int t = 0; t < classes; ++t) {
                unsigned difference = static_cast<unsigned>((a*alphabet+b) ^ representative[t]);
                if (std::popcount(difference) <= radius)
                    covered[e*chunks+t/64] |= Mask(1) << (t%64);
            }
            a = turn(a);
            b = turn(b);
        }
    }

    vector<int> rows(height), bestRows(height), band(height), score(alphabet);
    vector<Mask> missing(chunks);
    const auto edge = [&](int i) {
        return orbit[rows[i]*alphabet+rows[(i+1)%height]];
    };
    int best = classes;
    for (int restart = 0; restart < restarts; ++restart) {
        for (int& a : rows) a = random()%alphabet;
        if (restart%3 != 0 && best < 20) {
            rows = bestRows;
            // Resample the stopping threshold at each perturbation.
            for (int j = 0; j < 3+static_cast<int>(random()%5); ++j)
                rows[random()%height] = random()%alphabet;
        }
        for (int i = 0; i < height; ++i) band[i] = edge(i);
        for (int step = 0; step < 4500; ++step) {
            const int i = random()%height;
            const int prev = (i+height-1)%height, next = (i+1)%height;
            std::fill(missing.begin(), missing.end(), ~Mask(0));
            if (classes%64) missing.back() = (Mask(1) << (classes%64))-1;
            for (int t = 0; t < height; ++t) {
                if (t == i || t == prev) continue;
                const Mask* mask = &covered[band[t]*chunks];
                for (int k = 0; k < chunks; ++k) missing[k] &= ~mask[k];
            }
            int optimum = classes, choice = -1, ties = 0;
            for (int a = 0; a < alphabet; ++a) {
                const Mask* first = &covered[orbit[rows[prev]*alphabet+a]*chunks];
                const Mask* second = &covered[orbit[a*alphabet+rows[next]]*chunks];
                int value = 0;
                for (int k = 0; k < chunks; ++k)
                    value += std::popcount(missing[k] & ~(first[k] | second[k]));
                score[a] = value;
                if (a == rows[i]) continue;
                if (value < optimum) {
                    optimum = value;
                    choice = a;
                    ties = 1;
                } else if (value == optimum && random()%++ties == 0) {
                    choice = a;
                }
            }
            int current = score[rows[i]];
            double temperature = 0.23+1.7*(1.0-(step%500)/500.0);
            if (optimum <= current ||
                std::generate_canonical<double,32>(random) < std::exp((current-optimum)/temperature)) {
                rows[i] = choice;
                band[i] = edge(i);
                band[prev] = edge(prev);
                current = optimum;
            }
            if (current < best) {
                best = current;
                bestRows = rows;
                if (best == 0) {
                    std::ofstream out(argv[6]);
                    if (!out) return 2;
                    out << n << ' ' << radius << ' ' << height << '\n';
                    for (int a : rows) out << a << ' ';
                    out << '\n';
                    if (!out) return 2;
                    std::cout << "Covered at restart " << restart << ", step " << step << ".\n";
                    return 0;
                }
            }
        }
    }
    std::cout << "Best number of missing target orbits: " << best << '\n';
    return 1;
}
