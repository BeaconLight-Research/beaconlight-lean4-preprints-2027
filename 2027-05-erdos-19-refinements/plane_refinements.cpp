// Line i is {0,1,3,9}+i modulo 13. On each line there are six local refinements.
#include "color13.hpp"
#include <cstdint>
#include <iostream>

namespace {
using Count = std::uint64_t;
using Action = std::array<int,13>;
using Options = std::array<std::vector<int>,6>;
Options refined[13];
int plane_lines[13];
Action actions[2];
Count checked[14]{}, covered[14]{};
color13::Verifier verifier;
std::vector<int> edges;

int translate(int x, int i) { return (x+i)%13; }
void prepare() {
    for (int i = 0; i < 13; ++i) {
        for (int x : {0,1,3,9}) plane_lines[i] |= 1<<translate(x,i);
        refined[i][0] = {plane_lines[i]};
        int choice = 2;
        for (int a = 0; a < 13; ++a) if (plane_lines[i] & (1<<a)) {
            refined[i][choice].push_back(plane_lines[i] ^ (1<<a));
            for (int b = 0; b < 13; ++b) if (a != b && (plane_lines[i] & (1<<b))) {
                int pair = (1<<a) | (1<<b);
                refined[i][choice].push_back(pair);
                if (a < b) refined[i][1].push_back(pair);
            }
            ++choice;
        }
    }
    Action shift;
    for (int i = 0; i < 13; ++i) shift[i] = translate(i,1);
    const Action points[] = {shift, {0,1,5,3,8,2,10,12,4,9,6,11,7}};
    for (int j = 0; j < 2; ++j) {
        Action sorted = points[j];
        std::sort(sorted.begin(), sorted.end());
        for (int i = 0; i < 13; ++i) {
            color13::require(sorted[i] == i, "point permutation");
            int mapped = 0;
            for (int x = 0; x < 13; ++x)
                if (plane_lines[i] & (1<<x)) mapped |= 1<<points[j][x];
            auto dest = std::find(plane_lines, plane_lines+13, mapped);
            color13::require(dest != plane_lines+13, "plane automorphism");
            actions[j][i] = dest-plane_lines;
        }
    }
}

void expand(int mask, int i, int t, int weight) {
    if (i == 13) {
        verifier.certify(edges);
        ++checked[t];
        covered[t] += weight;
        return;
    }
    bool triple = mask & (1<<i);
    for (int j = triple ? 2 : 0; j < (triple ? 6 : 2); ++j) {
        auto before = edges.size();
        const auto& local = refined[i][j];
        edges.insert(edges.end(), local.begin(), local.end());
        expand(mask,i+1,t,weight);
        edges.resize(before);
    }
}
}
int main() {
    prepare();
    std::array<bool,8192> seen{};
    for (int mask = 0; mask < 8192; ++mask) if (!seen[mask]) {
        std::vector<int> orbit{mask};
        seen[mask] = true;
        for (std::size_t i = 0; i < orbit.size(); ++i) for (const auto& perm : actions) {
            int mapped = 0;
            for (int j = 0; j < 13; ++j) if (orbit[i] & (1<<j)) mapped |= 1<<perm[j];
            if (!seen[mapped]) { orbit.push_back(mapped); seen[mapped] = true; }
        }
        std::cerr << "refining triple support " << mask << std::endl;
        expand(mask,0,color13::size(mask),orbit.size());
    }
    Count choose = 1;
    std::cout << "lines_with_a_triple checked_refinements labeled_refinements\n";
    for (int t = 0; t <= 13; ++t) {
        color13::require(covered[t] == choose*(Count(1)<<(13+t)), "incomplete refinements");
        std::cout << t << ' ' << checked[t] << ' ' << covered[t] << '\n';
        choose = choose*(13-t)/(t+1);
    }
}
