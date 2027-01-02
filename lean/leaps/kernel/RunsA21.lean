import RunsA20
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
rest A111 169 3478 66
whole A111 170 3479
whole A111 171 3539
piece A111 172 1 20 0
piece A111 172 2 28 20
rest A111 172 3544 48
whole A111 173 3545
whole A111 174 3553
whole A111 175 3660
piece A111 176 1 19 0
piece A111 176 2 23 19
piece A111 176 3 44 42
piece A111 176 4 24 86
piece A111 176 5 6 110
rest A111 176 3698 116
whole A111 177 3699
join A111 169 3479 2
join A111 170 3539 0
join A111 171 3544 0
join A111 172 3545 2
join A111 173 3553 0
join A111 174 3660 0
join A111 175 3698 0
join A111 176 3699 5
join A111 177 3703 0
end Karp.K11
