// Independent checker. Compute directed differences without forming lists of marks.
#include <charconv>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
#include <stdexcept>

namespace {
int number(const std::string &s, int maximum) {
    int n = -1;
    auto result = std::from_chars(s.data(), s.data()+s.size(), n);
    if (result.ec != std::errc{} || std::to_string(n) != s || n < 0 || n > maximum)
        throw std::runtime_error("integer outside format");
    return n;
}

int check(const std::string &line, int limit) {
    std::istringstream in(line);
    std::string kind, a, b, c, w, more;
    if (!(in >> kind >> a >> b >> c >> w) || (in >> more))
        throw std::runtime_error("need five fields");
    int n = number(a,10000), k = number(b,36), j = number(c,n);
    if (n == 0 || k == 0 || int(w.size()) != n) throw std::runtime_error("bad length");
    const bool cycle = kind == "cyclic", pack = kind == "rulers";
    if ((!cycle && !pack && kind != "interval") || (pack != (j != 0)))
        throw std::runtime_error("bad problem or mark count");
    const std::string symbols = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ";
    std::vector<int> count(k,0);
    for (char x : w) {
        if (x == '.' && pack) continue;
        auto p = symbols.find(x);
        if (p >= count.size()) throw std::runtime_error("bad label");
        ++count[p];
    }
    for (int m : count)
        if (pack && m != j) throw std::runtime_error("bad multiplicity");
    // For each displacement record colours seen on edges x -> x+d.
    for (int d=1; d<n; ++d) {
        bool seen[256] = {};
        for (int x=0; x<(cycle ? n : n-d); ++x) {
            unsigned char label = w[x];
            if (label == '.' || w[(x+d)%n] != w[x]) continue;
            if (seen[label]) throw std::runtime_error("duplicate displacement "+std::to_string(d));
            seen[label] = true;
        }
    }
    return cycle && k<=limit ? n : 0;
}
}

int main(int argc, char** argv) try {
    if (argc!=1 && argc!=3) throw std::runtime_error("usage: differences [through colours] < data");
    int top = argc==3 ? number(argv[1],10000) : 0, limit = argc==3 ? number(argv[2],36) : 0;
    if (argc==3 && (!top || !limit)) throw std::runtime_error("bad range");
    std::vector<bool> valid(10001);
    std::string s;
    int records=0;
    while (std::getline(std::cin,s)) {
        ++records;
        try { valid[check(s, limit)]=true; }
        catch (const std::exception& e) {
            std::cerr << "line " << records << ": ";
            throw;
        }
    }
    if (!std::cin.eof() || !records) throw std::runtime_error("stream failed or empty");
    for (int n=1; n<=top; ++n)
        if (!valid[n]) throw std::runtime_error("missing order "+std::to_string(n));
    std::cout << "PASS " << records << " certificates by displacements";
    if (top) std::cout << ", all orders 1.." << top << " with <= " << limit << " colours";
    std::cout << '\n';
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
