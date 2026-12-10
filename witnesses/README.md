# Witnesses for STOPS.md

Data for the refuted statements and the barrier numbers in [`../STOPS.md`](../STOPS.md). Each file is checked by a
script in [`../checkers/`](../checkers/); `sh checkers/run_all.sh` runs them all.

| file | item in STOPS.md | contents |
|---|---|---|
| `clean-domino-m4.json` | R1 | two families of 9 words at m = 4 |
| `clean-domino-m27.json` | R2 | a family of 165 words at m = 27 with one realisation |
| `half-domino-m30.json` | R3 | a family of 366 words at m = 30 with one realisation |
| `blank-support-m6.json` | R4 | blank words x, z, a complete cube of 64 words at m = 6, and a realisation of the cube |
| `lift-m4.json` | R5 | a family of 6 words at m = 4 |
| `averaging-m5-m8.json` | Barrier B | the standard extremal family at m = 5, 6, 7, 8 with one realisation each |

Format: JSON. A word is a string of length L = 2(2m + 1) over F, T and '.', position 0 first. A realisation is given as
rows: row p lists s[p][q] for q = p + 1, ..., N − 1, members numbered from 0 in the order of the word list, and
s[q][p] = s[p][q] + M (mod L).
