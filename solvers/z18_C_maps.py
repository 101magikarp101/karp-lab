"""Export B's benchmark permutations for optional C search reduction."""
from z18_B_aut import A, maps

for transpose, rows in enumerate((A, list(zip(*A)))):
    for p, q in maps(rows):
        print(transpose, *p, *q)
