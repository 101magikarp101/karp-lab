import RunsA12
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
piece A111 99 2 32 33
rest A111 99 1876 65
whole A111 100 1877
piece A111 101 1 39 0
piece A111 101 2 32 39
piece A111 101 3 54 71
piece A111 101 4 5 125
rest A111 101 1890 130
piece A111 102 1 38 0
piece A111 102 2 34 38
rest A111 102 1891 72
whole A111 103 1892
whole A111 104 1895
whole A111 105 1899
whole A111 106 1906
piece A111 107 1 63 0
join A111 99 1877 2
join A111 100 1890 0
join A111 101 1891 4
join A111 102 1892 2
join A111 103 1895 0
join A111 104 1899 0
join A111 105 1906 0
join A111 106 1908 0
end Karp.K11
