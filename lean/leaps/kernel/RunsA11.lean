import RunsA10
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
whole A111 85 1767
whole A111 86 1772
whole A111 87 1773
whole A111 88 1797
whole A111 89 1850
piece A111 90 1 35 0
piece A111 90 2 29 35
piece A111 90 3 41 64
piece A111 90 4 64 105
rest A111 90 1851 169
piece A111 91 1 4 0
piece A111 91 2 6 4
piece A111 91 3 8 10
piece A111 91 4 7 18
piece A111 91 5 4 25
rest A111 91 1852 29
join A111 85 1772 0
join A111 86 1773 0
join A111 87 1797 0
join A111 88 1850 0
join A111 89 1851 0
join A111 90 1852 4
join A111 91 1853 5
end Karp.K11
