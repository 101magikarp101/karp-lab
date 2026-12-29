// Exact replacement of one column and either one or two rows.
#define main same_axis_main
#include "z18_replace_rows.cpp"
#undef main

namespace {
struct Triple {
    Mask columns, rows;
};

void addUpperClosure(std::vector<unsigned char>& table) {
    for (Mask stride = 1; stride < limit; stride <<= 1)
        for (Mask base = 0; base < limit; base += 2 * stride)
            for (Mask i = base; i < base + stride; ++i)
                table[i + stride] |= table[i];
}

struct Mixed {
    Grid base, columns;
    const int target;
    std::vector<Triple> triples;
    std::vector<Quad> quads;
    std::vector<unsigned char> rowFlags = std::vector<unsigned char>(limit);
    std::vector<unsigned char> colFlags = std::vector<unsigned char>(limit);
    std::vector<Mask> rowOptions, colOptions;
    std::array<std::vector<Mask>, order + 1> masks;
    std::uint64_t nodes = 0;

    Mixed(const Grid& input, int goal) : base(input), columns(transpose(input)), target(goal) {
        for (Mask m = 0; m < limit; ++m) masks[std::popcount(m)].push_back(m);
        for (int c = 2; c < order; ++c)
            for (int b = 1; b < c; ++b)
                for (int a = 0; a < b; ++a) {
                    Mask mask = (1u << a) | (1u << b) | (1u << c);
                    Mask rows = columns[a] & columns[b] & columns[c];
                    triples.push_back({mask, rows});
                    for (int d = c + 1; d < order; ++d)
                        quads.push_back({mask | (1u << d), rows & columns[d]});
                }
    }

    int configure(Mask erasedRows, Mask erasedColumn) {
        Mask remainingRows = (limit - 1) ^ erasedRows;
        int weight = target;
        for (Mask bits = remainingRows; bits; bits &= bits - 1)
            weight -= std::popcount(base[std::countr_zero(bits)] & ~erasedColumn);
        std::fill(rowFlags.begin(), rowFlags.end(), 0);
        std::fill(colFlags.begin(), colFlags.end(), 0);
        for (const auto& q : quads) {
            if (q.columns & erasedColumn) continue;
            int count = std::popcount(q.rows & remainingRows);
            if (count > 3) return -1;
            if (count >= 2) rowFlags[q.columns] = count == 3 ? 3 : 2;
        }
        for (const auto& t : triples) {
            if (t.columns & erasedColumn) continue;
            Mask support = t.rows & remainingRows;
            if (std::popcount(support) < 4) continue;
            for (Mask a = support; a; a &= a - 1)
                for (Mask b = a & (a - 1); b; b &= b - 1)
                    for (Mask c = b & (b - 1); c; c &= c - 1)
                        for (Mask d = c & (c - 1); d; d &= d - 1)
                            colFlags[(a & -a) | (b & -b) | (c & -c) | (d & -d)] = 1;
        }
        addUpperClosure(rowFlags);
        addUpperClosure(colFlags);
        return weight;
    }

    bool repair(Mask rows, int col, Grid& output) {
        nodes = 0;
        Mask erasedColumn = 1u << col;
        int need = configure(rows, erasedColumn);
        if (need < 0) return false;
        int lineCount = std::popcount(rows);
        rowOptions.clear();
        colOptions.clear();
        int highestRow = -1, highestCol = -1;
        for (int d = order; d >= 0 && (highestRow < 0 || highestCol < 0); --d)
            for (Mask candidate : masks[d]) {
                if (highestRow < 0 && !(candidate & erasedColumn) && !(rowFlags[candidate] & 1))
                    highestRow = d;
                if (highestCol < 0 && !(candidate & rows) && !colFlags[candidate]) highestCol = d;
                if (highestRow >= 0 && highestCol >= 0) break;
            }
        for (int d = highestRow; d >= std::max(0, need - highestCol - (lineCount - 1) * highestRow - lineCount); --d)
            for (Mask candidate : masks[d])
                if (!(candidate & erasedColumn) && !(rowFlags[candidate] & 1)) rowOptions.push_back(candidate);
        for (int d = highestCol; d >= std::max(0, need - lineCount * (highestRow + 1)); --d)
            for (Mask candidate : masks[d])
                if (!(candidate & rows) && !colFlags[candidate]) colOptions.push_back(candidate);
        for (Mask c : colOptions) {
            int afterColumn = need - std::popcount(c);
            std::vector<Mask> saturated, usedTwice;
            for (const auto& t : triples) if (!(t.columns & erasedColumn)) {
                int shared = std::popcount(t.rows & c);
                if (shared >= 3) saturated.push_back(t.columns);
                if (shared >= 2) usedTwice.push_back(t.columns);
            }
            auto avoids = [](Mask row, const std::vector<Mask>& blocked) {
                for (Mask set : blocked) if ((set & row) == set) return false;
                return true;
            };
            std::vector<bool> mayAttach(rowOptions.size());
            for (int i = 0; i < int(rowOptions.size()); ++i)
                mayAttach[i] = avoids(rowOptions[i], saturated);
            for (int i = 0; i < int(rowOptions.size()); ++i) {
                Mask a = rowOptions[i];
                int aDegree = std::popcount(a);
                if ((aDegree + 1) * lineCount < afterColumn) break;
                if (lineCount == 1) {
                    if (aDegree + mayAttach[i] < afterColumn) continue;
                    output = base;
                    output[std::countr_zero(rows)] = a | (mayAttach[i] ? erasedColumn : 0);
                } else {
                    bool found = false;
                    for (int j = i; j < int(rowOptions.size()); ++j) {
                        ++nodes;
                        Mask b = rowOptions[j];
                        int weight = aDegree + std::popcount(b);
                        if (weight + 2 < afterColumn) break;
                        Mask common = a & b;
                        if (rowFlags[common] & 2) continue;
                        bool attachA = mayAttach[i], attachB = mayAttach[j];
                        if (attachA && attachB && !avoids(common, usedTwice)) attachB = false;
                        if (weight + attachA + attachB < afterColumn) continue;
                        output = base;
                        output[std::countr_zero(rows)] = a | (attachA ? erasedColumn : 0);
                        output[std::countr_zero(rows & (rows - 1))] = b | (attachB ? erasedColumn : 0);
                        found = true;
                        break;
                    }
                    if (!found) continue;
                }
                for (int r = 0; r < order; ++r) if (!(rows >> r & 1))
                    output[r] = (output[r] & ~erasedColumn) | ((c >> r & 1) ? erasedColumn : 0);
                return true;
            }
        }
        return false;
    }
};
}

int main(int argc, char** argv) {
    if (argc != 7) throw std::invalid_argument("usage: z18_replace_mixed matrix rows target begin end output");
    Grid base = read(argv[1]);
    int lines = std::stoi(argv[2]), target = std::stoi(argv[3]);
    int begin = std::stoi(argv[4]), end = std::stoi(argv[5]);
    if ((lines != 1 && lines != 2) || begin < 0 || begin >= end) throw std::invalid_argument("invalid range");
    std::vector<Mask> groups;
    for (Mask m = 1; m < limit; ++m)
        if (std::popcount(m) == lines) groups.push_back(m);
    int perSide = groups.size() * order;
    int sides = lines == 1 ? 1 : 2;
    if (end > sides * perSide) throw std::invalid_argument("range outside group table");
    for (int side = 0; side < sides; ++side) {
        Mixed check(side ? transpose(base) : base, target);
        for (int id = std::max(begin, side * perSide); id < std::min(end, (side + 1) * perSide); ++id) {
            int local = id % perSide;
            Grid result;
            bool found = check.repair(groups[local / order], local % order, result);
            std::cerr << id << '\t' << check.nodes << '\t' << found << '\n';
            if (found) {
                save(argv[6], side ? transpose(result) : result);
                return 0;
            }
        }
    }
}
