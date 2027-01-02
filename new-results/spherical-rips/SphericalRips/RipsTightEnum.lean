import SphericalRips.RipsTightSound
import SphericalRips.RipsTightData8
import SphericalRips.RipsTightData9A
import SphericalRips.RipsTightData9B
import SphericalRips.RipsTightData9C

/-!
# The graph enumeration of Appendix A: the search is complete

Manuscript, Appendix A, §"Reduction to graphs". Assembling the kernel-checked certificate trees
of `RipsTightData8` and `RipsTightData9A`–`RipsTightData9C` with the soundness of the checker
(`chk_sound`): every good bit sequence on `q = 8` or `q = 9` vertices (`Good`: `2q - 2` edges,
minimum degree three, at most two common neighbours, lexicographically largest labelling) has a
leaf certificate, i.e. its bipartite double cover has a `K_{3,3}` minor or it contains one of the
seven graphs of Appendix A (`leafB`).
-/

namespace SphericalRips.TightEnum

open Finset Tr

theorem pairOK8 : PairOK 8 := by decide

theorem pairOK9 : PairOK 9 := by decide

theorem nodeSound_of_chk {q m p e : ℕ} (hq : PairOK q) {t : Tr} (h : chk q [] t m p e = true)
    (hm : m ≤ nP q) (hp : p < 2 ^ m)
    (he : e = ((range m).filter fun k => p.testBit k = true).card) : NodeSound q m p :=
  chk_sound hq (by simp) t m p e h hm hp he

/-- **The search for `q = 8`.** -/
theorem nodeSound8 : NodeSound 8 0 0 :=
  nodeSound_of_chk pairOK8 tree8_chk (by decide) (by decide) (by decide)

/-- The top of the search tree for `q = 9`; the subtrees `cut` are in `RipsTightData9A`–`C`. -/
def tree9 : Tr :=
  (br (br (br (br (br (br cut (br (lx [0, 1, 2, 3, 4, 5, 7, 6, 8]) (br (lx [0, 1, 2, 3, 4, 5, 6,
    8, 7]) (br (br (br (cd 0 1 2 3 4) (br (cd 0 1 2 3 5) (br (br cut cut) cut))) cut) cut)))) (br
    (lx [0, 1, 2, 3, 4, 6, 5, 7, 8]) (br (lx [0, 1, 2, 3, 4, 5, 7, 6, 8]) (br (lx [0, 1, 2, 3, 4,
    5, 6, 8, 7]) (br (br cut cut) cut))))) cut) cut) cut) cut)

/-- The nodes of the subtrees `tree9_0`, …, `tree9_12`. -/
def cuts9 : List (ℕ × ℕ) :=
  [(6, 63), (14, 13087), (14, 4895), (13, 799), (10, 287), (9, 31), (10, 783), (10, 271), (9,
    15), (4, 7), (3, 3), (2, 1), (1, 0)]

theorem tree9_chk : chk 9 cuts9 tree9 0 0 0 = true := by decide +kernel

theorem nodeSound9_cuts : ∀ c ∈ cuts9, NodeSound 9 c.1 c.2 := by
  intro c hc
  simp only [cuts9, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact nodeSound_of_chk pairOK9 tree9_0_chk (by decide) (by decide) (by decide)
  · exact nodeSound_of_chk pairOK9 tree9_1_chk (by decide) (by decide) (by decide)
  · exact nodeSound_of_chk pairOK9 tree9_2_chk (by decide) (by decide) (by decide)
  · exact nodeSound_of_chk pairOK9 tree9_3_chk (by decide) (by decide) (by decide)
  · exact nodeSound_of_chk pairOK9 tree9_4_chk (by decide) (by decide) (by decide)
  · exact nodeSound_of_chk pairOK9 tree9_5_chk (by decide) (by decide) (by decide)
  · exact nodeSound_of_chk pairOK9 tree9_6_chk (by decide) (by decide) (by decide)
  · exact nodeSound_of_chk pairOK9 tree9_7_chk (by decide) (by decide) (by decide)
  · exact nodeSound_of_chk pairOK9 tree9_8_chk (by decide) (by decide) (by decide)
  · exact nodeSound_of_chk pairOK9 tree9_9_chk (by decide) (by decide) (by decide)
  · exact nodeSound_of_chk pairOK9 tree9_10_chk (by decide) (by decide) (by decide)
  · exact nodeSound_of_chk pairOK9 tree9_11_chk (by decide) (by decide) (by decide)
  · exact nodeSound_of_chk pairOK9 tree9_12_chk (by decide) (by decide) (by decide)

/-- **The search for `q = 9`.** -/
theorem nodeSound9 : NodeSound 9 0 0 :=
  chk_sound pairOK9 nodeSound9_cuts tree9 0 0 0 tree9_chk (by decide) (by decide) (by decide)

end SphericalRips.TightEnum
