// Fixed-margin parallel tempering. Each update samples an unordered
// row pair then a checkerboard switch or no change by noisy descent.
#define main pair_driver
#include "z18_pair_A.cpp"
#undef main

struct Chain {
    Grid a{};
    int energy{};
};
array<int,18> degreeProfile(int n) {
    array<int,18> d;
    d.fill(11);
    fill_n(d.begin(),n,12);
    fill_n(d.end()-n-1,n+1,10);
    return d;
}

Grid realize(int rows,int cols,mt19937 &rng) {
    Grid a{};
    auto d=degreeProfile(cols);
    array<int,18> order;
    iota(order.begin(),order.end(),0);
    int i=0;
    for(int r:degreeProfile(rows)) {
        shuffle(order.begin(),order.end(),rng);
        stable_sort(order.begin(),order.end(),[&](int x,int y){return d[x]>d[y];});
        for(int k=0;k<r;k++) {
            int j=order[k];
            a[i]|=1u<<j;
            if(--d[j]<0) abort();
        }
        ++i;
    }
    for(int k=0;k<500;k++) {
        int x=rng()%18,y=rng()%18;
        Word l=a[x]&~a[y],r=a[y]&~a[x];
        if(!l || !r) continue;
        auto bit=[&](Word m) {
            for(int t=rng()%popcount(m);t;t--) m&=m-1;
            return m&-m;
        };
        Word mask=bit(l)|bit(r);
        a[x]^=mask;
        a[y]^=mask;
    }
    return a;
}

Grid readGrid(const char* file, int rows, int cols) {
    std::ifstream input(file);
    Grid result{};
    std::string line;
    for (auto& row : result) {
        if (!(input >> line) || line.size() != 18 || line.find_first_not_of("01") != std::string::npos)
            throw std::invalid_argument("invalid start matrix");
        for (int j = 0; j < 18; ++j) row |= Word(line[j] == '1') << j;
    }
    auto matches = [](const Grid& grid, int k) {
        auto expected = degreeProfile(k);
        array<int,18> actual;
        for (int i = 0; i < 18; ++i) actual[i] = std::popcount(grid[i]);
        std::sort(actual.rbegin(), actual.rend());
        return actual == expected;
    };
    if (!matches(result, rows) || !matches(transpose(result), cols))
        throw std::invalid_argument("start matrix has different margins");
    return result;
}

int main(int argc,char **argv) {
    bool seeded = argc == 8 && std::string(argv[6]) == "--init";
    if (argc != 6 && !seeded) {
        cerr << "switch seed seconds output row12 col12 [--init matrix]\n";
        return 2;
    }
    mt19937 rng(stoul(argv[1]));
    auto uniform=[&](){return (rng()+.5)/4294967296.;};
    int seconds=stoi(argv[2]),rows=stoi(argv[4]),cols=stoi(argv[5]);
    if(min(rows,cols)<0 || max(rows,cols)>8 || seconds<0) return 2;
    auto start=Clock::now();
    auto elapsed=[&]{return chrono::duration<double>(Clock::now()-start).count();};
    constexpr double temp[]={.43,.55,.66,.78,.91,1.07,1.27,1.55};
    Chain p[8];
    int best = 1000000;
    Grid elite{};
    if (seeded) {
        elite = readGrid(argv[7], rows, cols);
        best = count44(elite);
        save(elite, argv[3], best);
    }
    long steps=0,moves=0,exchanges=0,attempts=0;
    for(int sweep=0;best && (seconds?elapsed()<seconds:sweep<3);sweep++) {
        for(int h=0;h<8 && best;h++) {
            auto &[a,e]=p[h];
            if(sweep%3000==0) {
                a = seeded && (sweep == 0 || h < 4) ? elite : realize(rows,cols,rng);
                e=count44(a);
            }
            for(int k=0;k<48 && best;k++) {
                ++steps;
                int i=rng()%18,j=(i+1+rng()%17)%18;
                Neighborhood hood(a,i,j);
                int old=hood.score(a[i]);
                double value=-temp[h]*log(-log(uniform()));
                int delta=0;
                Word move=0;
                for(Word l=a[i]&~a[j];l;l&=l-1)
                    for(Word r=a[j]&~a[i];r;r&=r-1) {
                        Word mask=(l&-l)|(r&-r);
                        int d=hood.score(a[i]^mask)-old;
                        if(!seconds) {
                            auto b=a;
                            b[i]^=mask;
                            b[j]^=mask;
                            if(count44(b)!=e+d) abort();
                        }
                        double score=d-temp[h]*log(-log(uniform()));
                        if(score<value) {
                            value=score;
                            delta=d;
                            move=mask;
                        }
                    }
                moves+=move!=0;
                a[i]^=move;
                a[j]^=move;
                e+=delta;
                if(e<best) {
                    best=e;
                    elite=a;
                    save(a,argv[3],e);
                }
            }
        }
        for(int i=sweep%2;i<7;i+=2) {
            ++attempts;
            if(log(uniform())<(1/temp[i]-1/temp[i+1])*(p[i].energy-p[i+1].energy)) {
                swap(p[i],p[i+1]);
                ++exchanges;
            }
        }
    }
    cout<<"seed "<<argv[1]<<" seconds "<<elapsed()<<" best "<<best<<" steps "<<steps
        <<" moves "<<moves<<" exchanges "<<exchanges<<"/"<<attempts<<endl;
}
