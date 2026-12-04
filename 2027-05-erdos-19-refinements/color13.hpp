#pragma once
#include <algorithm>
#include <array>
#include <random>
#include <stdexcept>
#include <vector>

namespace color13 {
// A witness is accepted only by check_coloring, independently of how it was found.
constexpr int plane = (1<<13)-1;
constexpr int palette = plane;
inline int size(int v) { return __builtin_popcount(static_cast<unsigned>(v)); }
inline int index(int v) { return __builtin_ctz(static_cast<unsigned>(v)); }
inline int low(int v) { return v & -v; }
inline void require(bool ok, const char* why) {
    if (!ok) throw std::runtime_error(why);
}

class Verifier {
    int previous[1<<13]{};
    void check_coloring(const std::vector<int>& lines, const std::array<int,79>& color) {
        int occupied[13]{}, covered[13]{};
        for (int i = 0; i < int(lines.size()); ++i) {
            int e = lines[i], c = color[i];
            require(e > 0 && e <= plane && size(e) >= 2, "line mask");
            require(c >= 0 && c < 13 && !(occupied[c] & e), "invalid coloring");
            occupied[c] |= e;
            for (int m = e; m; m ^= low(m)) {
                int v = index(low(m)), others = e ^ low(m);
                require(!(covered[v] & others), "repeated pair");
                covered[v] |= others;
            }
            previous[e] = c+1;
        }
        for (int v = 0; v < 13; ++v) require(covered[v] == (plane ^ (1<<v)), "uncovered pair");
    }

    struct Search {
        const std::vector<int>& lines;
        explicit Search(const std::vector<int>& edges) : lines(edges) {}
        std::array<int,79> color{};
        int at[13]{};
        int options(int e) const {
            int unavailable = 0;
            for (int m = e; m; m ^= low(m)) unavailable |= at[index(low(m))];
            return palette ^ unavailable;
        }
        void toggle(int i, int bit) {
            for (int m = lines[i]; m; m ^= low(m)) at[index(low(m))] ^= bit;
        }
        bool extend(int remaining, int& budget) {
            if (!remaining) return true;
            if (budget == 0) return false;
            if (budget > 0) --budget;
            int best = -1, opts = 0, least = 14;
            for (int i = 0; i < int(lines.size()); ++i) if (color[i] < 0) {
                int available = options(lines[i]), count = size(available);
                if (!count) return false;
                if (count < least || (count == least && size(lines[i]) > size(lines[best]))) {
                    best = i; opts = available; least = count;
                }
            }
            for (; opts; opts ^= low(opts)) {
                int bit = low(opts);
                color[best] = index(bit);
                toggle(best, bit);
                if (extend(remaining-1, budget)) return true;
                toggle(best, bit);
                color[best] = -1;
                if (!budget) break;
            }
            return false;
        }
    };

public:
    void certify(const std::vector<int>& lines) {
        require(lines.size() <= 78, "too many lines");
        Search search(lines);
        search.color.fill(-1);
        int left = lines.size();
        for (int i = 0; i < int(lines.size()); ++i) {
            require(lines[i] > 0 && lines[i] <= plane && size(lines[i]) >= 2, "line mask");
            int old = previous[lines[i]];
            if (old && (search.options(lines[i]) & (1<<(old-1)))) {
                search.color[i] = old-1;
                search.toggle(i, 1<<(old-1));
                --left;
            }
        }
        int budget = 60;
        if (!search.extend(left, budget)) {
            Search fresh(lines);
            fresh.color.fill(-1);
            // Break color symmetry by fixing all lines through a highest-degree point.
            std::array<int,13> degree{};
            for (int e : lines) for (int m = e; m; m ^= low(m)) ++degree[index(low(m))];
            int point = std::max_element(degree.begin(), degree.end()) - degree.begin();
            require(degree[point] <= 13, "point degree exceeds palette");
            int used = 0;
            for (int i = 0; i < int(lines.size()); ++i) if (lines[i] & (1<<point)) {
                fresh.color[i] = used;
                fresh.toggle(i, 1<<used++);
            }
            int fresh_budget = 4096;
            if (!fresh.extend(int(lines.size())-used, fresh_budget)) {
                // Dense pair leaves can be hard for generic branching. Try the
                // cyclic coloring of the pairs before falling back to exhaustive search.
                Search cyclic(lines);
                cyclic.color.fill(-1);
                int left = lines.size();
                for (int i = 0; i < int(lines.size()); ++i) if (size(lines[i]) == 2) {
                    int x = index(low(lines[i])), y = index(lines[i] ^ low(lines[i]));
                    int c = (x+y)%13;
                    cyclic.color[i] = c;
                    cyclic.toggle(i, 1<<c);
                    --left;
                }
                int repair_budget = 1024;
                if (cyclic.extend(left, repair_budget)) {
                    check_coloring(lines, cyclic.color);
                    return;
                }
                std::mt19937 random(19);
                std::vector<int> order = lines;
                for (int trial = 0; trial < 24; ++trial) {
                    std::shuffle(order.begin(), order.end(), random);
                    Search retry(order);
                    retry.color.fill(-1);
                    int node_budget = 4096;
                    if (retry.extend(int(order.size()), node_budget)) {
                        check_coloring(order, retry.color);
                        return;
                    }
                }
                int unlimited = -1;
                require(fresh.extend(int(lines.size())-used, unlimited), "uncolorable completion");
            }
            search.color = fresh.color;
        }
        check_coloring(lines, search.color);
    }
};
}
