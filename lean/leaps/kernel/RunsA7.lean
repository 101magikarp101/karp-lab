import RunsA6
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
piece A111 51 1 22 0
piece A111 51 2 45 22
piece A111 51 3 58 67
piece A111 51 4 40 125
piece A111 51 5 46 165
rest A111 51 1599 211
whole A111 52 1600
whole A111 53 1602
whole A111 54 1604
whole A111 55 1605
piece A111 56 1 28 0
piece A111 56 2 67 28
rest A111 56 1611 95
whole A111 57 1612
whole A111 58 1614
piece A111 59 1 48 0
join A111 51 1600 5
join A111 52 1602 0
join A111 53 1604 0
join A111 54 1605 0
join A111 55 1611 0
join A111 56 1612 2
join A111 57 1614 0
join A111 58 1616 0
end Karp.K11
