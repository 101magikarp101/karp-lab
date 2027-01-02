import RunsA2
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
piece A111 12 11 6 28
piece A111 12 12 2 34
piece A111 12 13 13 36
piece A111 12 14 3 49
piece A111 12 15 2 52
rest A111 12 380 54
whole A111 13 381
piece A111 14 1 35 0
piece A111 14 2 41 35
piece A111 14 3 42 76
piece A111 14 4 29 118
piece A111 14 5 33 147
piece A111 14 6 39 180
piece A111 14 7 37 219
rest A111 14 382 256
whole A111 15 383
join A111 12 381 15
join A111 13 382 0
join A111 14 383 7
join A111 15 385 0
end Karp.K11
