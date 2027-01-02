import SphericalRips.RipsSpecCertProg

/-!
# The seven graphs of Appendix A and the five construction programs

The graphs are those of the graph6 codes `GCp`f{`, `GCrbds`, `GEhvAw` (eight vertices) and
`H?`vAqz`, `H?q`v`]`, `HCp`fa]`, `HCrb`qi` (nine vertices), with the vertex labels of these codes
(edge lists decoded from the graph6 strings). The programs are the rows of the table of
Appendix A: apex, ring paths and reflections `(i; j, k; l)`.
-/

namespace SphericalRips.Ival

/-- `GCp`f{`: vertex `7` is adjacent to all others, which form a seven-cycle. -/
def edgesA : List (ℕ × ℕ) := [(0, 3), (0, 4), (0, 7), (1, 4), (1, 5), (1, 7), (2, 5), (2, 6),
  (2, 7), (3, 6), (3, 7), (4, 7), (5, 7), (6, 7)]

/-- `GEhvAw`: contains the complete graph on `{1, 3, 5, 7}`. -/
def edgesK : List (ℕ × ℕ) := [(0, 3), (0, 4), (0, 6), (1, 3), (1, 5), (1, 6), (1, 7), (2, 4),
  (2, 5), (2, 6), (3, 5), (3, 7), (4, 7), (5, 7)]

/-- `GCrbds`. -/
def prog0 : Prog := ⟨8, 7, [4, 0, 3, 6, 2], [], [(1, 4, 6, 7), (5, 0, 2, 7)],
  [(0, 3), (0, 4), (0, 5), (0, 7), (1, 4), (1, 5), (1, 6), (2, 5), (2, 6), (2, 7), (3, 6),
   (3, 7), (4, 7), (6, 7)]⟩

/-- `H?`vAqz`. -/
def prog1 : Prog := ⟨9, 8, [2, 6, 0, 4, 7, 3], [], [(1, 6, 7, 8), (5, 2, 3, 8)],
  [(0, 4), (0, 6), (0, 8), (1, 5), (1, 6), (1, 7), (2, 5), (2, 6), (2, 8), (3, 5), (3, 7),
   (3, 8), (4, 7), (4, 8), (6, 8), (7, 8)]⟩

/-- `H?q`v`]`. -/
def prog2 : Prog := ⟨9, 8, [1, 4, 6, 3], [], [(7, 1, 3, 8), (0, 4, 7, 1), (2, 6, 7, 3),
  (5, 0, 2, 7)],
  [(0, 4), (0, 5), (0, 7), (1, 4), (1, 7), (1, 8), (2, 5), (2, 6), (2, 7), (3, 6), (3, 7),
   (3, 8), (4, 6), (4, 8), (5, 8), (6, 8)]⟩

/-- `HCp`fa]`. -/
def prog3 : Prog := ⟨9, 8, [4, 0, 3, 6], [], [(7, 0, 3, 8), (1, 4, 7, 0), (2, 6, 7, 3),
  (5, 1, 2, 7)],
  [(0, 3), (0, 4), (0, 7), (0, 8), (1, 4), (1, 5), (1, 7), (2, 5), (2, 6), (2, 7), (3, 6),
   (3, 7), (3, 8), (4, 8), (5, 8), (6, 8)]⟩

/-- `HCrb`qi`: two ring paths `0, 4` and `2, 6`. -/
def prog4 : Prog := ⟨9, 8, [0, 4], [2, 6], [(5, 0, 2, 8), (3, 0, 6, 8), (1, 4, 6, 8),
  (7, 2, 4, 8)],
  [(0, 3), (0, 4), (0, 5), (0, 8), (1, 4), (1, 5), (1, 6), (2, 5), (2, 6), (2, 7), (2, 8),
   (3, 6), (3, 7), (4, 7), (4, 8), (6, 8)]⟩

/-- The `a`-box `[⌊0.4734 · 2^45⌋, ⌈0.4845 · 2^45⌉] / 2^45 ⊇ [a₇, a₉]`. -/
def aBox : Iv := ⟨16656281746853, 17046828277040⟩

/-- The `t`-box `[-1, 1]`. -/
def tBox : Iv := ⟨-35184372088832, 35184372088832⟩

end SphericalRips.Ival
