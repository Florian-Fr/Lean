module

public import TopComb.ConvexPosition.Holes
public import TopComb.ConvexPosition.ConvexPolygons
import Mathlib.Data.Finset.Sort
import TopComb.ConvexPosition.OrientationCertificates
import TopComb.KSets.Planar

/-!
# Holes with five points among ten points

The theorem of H. Harborth: every set of at least ten points in the plane, no three on a line, has a
`5`-hole, that is, five of the points are the vertices of a convex pentagon that contains no other
points of the set.

## The proof

A hole in the subset of the first ten points in some direction is a hole in the whole set, so ten
points suffice. They are numbered such that `p 0` is a vertex of the convex hull and the others are
ordered by their directions from `p 0`. The orientations of the triples `p 0, p i, p j` are then
known, and the remaining 84 orientations are treated by the certificate `pentagonSteps` in the sense
of `TopComb.ConvexPosition.check`, which is verified by the kernel. The list `pentagonRecords`
contains the 374 relations that are used: 175 of them are relations between the signed areas of five
points, and 199 say that five given points are not the vertices of a convex pentagon without further
points, where for each other point a line is given that separates it from the pentagon.

## Main results

* `TopComb.ConvexPosition.exists_isHole_card_five_of_ten_le`: the existence of a `5`-hole.
* `TopComb.ConvexPosition.exists_forall_signedArea_pos`: the points of a finite set in the order of
  their directions from a vertex of the convex hull.

## References

* H. Harborth, *Konvexe Fünfecke in ebenen Punktmengen*, Elem. Math. 33 (1978), 116–118.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  p. 37.
-/

public section

noncomputable section

open Finset TopComb.Incidences

namespace TopComb.ConvexPosition

/-- The plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Points in the order of their directions -/

/-- **The directions from a vertex of the convex hull.** The points of a finite set without three
points on a line can be numbered such that `p 0, p i, p j` are in counterclockwise order for all
`0 < i < j`. -/
theorem exists_forall_signedArea_pos {X : Finset ℝ²} {n : ℕ} (hn : #X = n + 1)
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z}) :
    ∃ p : ℕ → ℝ², p '' {i | i < n + 1} = X ∧ Set.InjOn p {i | i < n + 1} ∧
      ∀ i j, 0 < i → i < j → j < n + 1 → 0 < signedArea (p 0) (p i) (p j) := by
  classical
  obtain ⟨t, ht, a, b, h⟩ := exists_forall_pos (card_pos.1 (by omega : 0 < #X))
  have hinj := injOn_direction ht hX h
  have hXt : ((X.erase t : Finset ℝ²) : Set ℝ²) = {x | x ∈ X ∧ x ≠ t} := by
    ext x
    simp [and_comm]
  set S := (X.erase t).image (direction a b t) with hS
  have hSn : #S = n := by
    rw [hS, card_image_of_injOn (hXt ▸ hinj), card_erase_of_mem ht, hn, Nat.add_sub_cancel]
  have hmem (i : Fin n) : ∃ x ∈ X.erase t, direction a b t x = S.orderEmbOfFin hSn i :=
    mem_image.1 (S.orderEmbOfFin_mem hSn i)
  choose q hq hqi using hmem
  have hqX (i) : q i ∈ X := mem_of_mem_erase (hq i)
  have hqt (i) : q i ≠ t := ne_of_mem_erase (hq i)
  have hlt {i j : Fin n} (hij : i < j) : 0 < signedArea t (q i) (q j) := by
    rw [← direction_lt_iff (h _ (hqX i) (hqt i)) (h _ (hqX j) (hqt j)), hqi, hqi]
    exact (S.orderEmbOfFin hSn).strictMono hij
  let p : ℕ → ℝ² := fun i => if h : 0 < i ∧ i - 1 < n then q ⟨i - 1, h.2⟩ else t
  have hp0 : p 0 = t := dite_eq_right (by simp)
  have hp {i : ℕ} (hi : 0 < i) (hin : i < n + 1) : p i = q ⟨i - 1, by omega⟩ :=
    dite_eq_left ⟨hi, by omega⟩
  have hpos (i j : ℕ) (hi : 0 < i) (hij : i < j) (hj : j < n + 1) :
      0 < signedArea (p 0) (p i) (p j) := by
    rw [hp0, hp hi (hij.trans hj), hp (hi.trans hij) hj]
    exact hlt (Fin.mk_lt_mk.2 (by omega))
  refine ⟨p, ?_, ?_, hpos⟩
  · ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · rwa [hp0]
      · rw [hp h0 hi]
        exact hqX _
    · intro hx
      rcases eq_or_ne x t with rfl | hxt
      · exact ⟨0, Nat.succ_pos n, hp0⟩
      · have h1 : direction a b t x ∈ S := mem_image_of_mem _ (mem_erase.2 ⟨hxt, hx⟩)
        obtain ⟨i, hi⟩ := (S.range_orderEmbOfFin hSn).symm ▸ mem_coe.2 h1
        have h2 : (i : ℕ) + 1 < n + 1 := Nat.succ_lt_succ i.isLt
        refine ⟨i + 1, h2, ?_⟩
        rw [hp (Nat.succ_pos _) h2]
        exact hinj ⟨hqX _, hqt _⟩ ⟨hx, hxt⟩ ((hqi _).trans hi)
  · have key {i j : ℕ} (hij : i < j) (hj : j < n + 1) : p i ≠ p j := by
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · rw [hp0, hp hij hj]
        exact (hqt _).symm
      · intro h1
        have h2 := hpos i j h0 hij hj
        rw [h1, signedArea_self_right] at h2
        exact lt_irrefl _ h2
    intro i hi j hj hij
    by_contra hne
    rcases Ne.lt_or_gt hne with h1 | h1
    · exact key h1 hj hij
    · exact key h1 hi hij.symm

/-! ### The relations of the certificate -/

/-- The digit of the number `m` that is followed by `i` digits. -/
private def decimalDigit (m i : ℕ) : ℕ :=
  m / 10 ^ i % 10

/-- The line that separates the point `x` from a pentagon `q 0, …, q 4`: the edge that begins at
`q k`, or the line through `x` and the point `0`. The triples form the negation of this property. -/
private def separationTriples (q : ℕ → ℕ) (x k : ℕ) : List (ℕ × ℕ × ℕ) :=
  bif k.blt 5 then [(q k, q ((k + 1) % 5), x)] else
    (List.range 5).map fun i => bif k.beq 5 then (x, 0, q i) else (0, x, q i)

/-- The clause for a pentagon `q 0, …, q 4` that is not convex or contains a further point. -/
private def pentagonTriples (q : ℕ → ℕ) (w : ℕ) : List (ℕ × ℕ × ℕ) :=
  [(q 1, q 0, q 2), (q 1, q 0, q 3), (q 1, q 0, q 4), (q 2, q 0, q 3), (q 3, q 0, q 4),
    (q 2, q 1, q 3), (q 3, q 2, q 4)] ++
  (List.range 10).flatMap fun x =>
    bif (List.range 5).any fun i => x.beq (q i) then [] else
      separationTriples q x (decimalDigit w (9 - x))

/-- The clause of a relation `(k, m, w)`. The digits of `m` are the numbers of five points. For
`k = 0` and `k = 1` this is a relation between the signed areas; for `k = 2` the digits of `w` give
the lines that separate the ten points from the pentagon. -/
private def recordTriples (r : ℕ × ℕ × ℕ) : List (ℕ × ℕ × ℕ) :=
  let q := fun i => decimalDigit r.2.1 (4 - i)
  match r.1 with
  | 0 => [(q 0, q 2, q 1), (q 0, q 3, q 2), (q 0, q 1, q 3), (q 0, q 4, q 1), (q 0, q 4, q 2),
      (q 0, q 4, q 3)]
  | 1 => [(q 0, q 2, q 1), (q 0, q 3, q 2), (q 0, q 1, q 3), (q 0, q 1, q 4), (q 0, q 2, q 4),
      (q 0, q 3, q 4)]
  | _ => pentagonTriples q r.2.2

/-- The literals that are false for points in the order of their directions from `p 0`. -/
private def falseLiterals : List ℕ :=
  (List.range 10).flatMap fun j => (List.range j).flatMap fun i =>
    bif i.beq 0 then [] else [literalIndex 120 0 j i]

/-- The relations that are used. -/
private def pentagonRecords : List (ℕ × ℕ × ℕ) :=
  [(0, 80194, 0), (2, 74329, 500000040), (1, 96180, 0), (0, 60573, 0), (1, 30279, 0),
  (2, 1368, 10220304), (2, 57964, 2555000010), (2, 3458, 3304), (1, 84260, 0), (2, 76421, 2010066),
  (2, 38642, 1500020106), (2, 79853, 1550302000), (2, 3568, 100304), (0, 80193, 0), (0, 80394, 0),
  (0, 60583, 0), (1, 84250, 0), (0, 60391, 0), (1, 20137, 0), (0, 80793, 0), (0, 60572, 0),
  (1, 20139, 0), (1, 20134, 0), (2, 42157, 4066), (2, 58763, 1550300006), (0, 40382, 0),
  (2, 39854, 1550002200), (2, 3578, 102004), (0, 80495, 0), (2, 79864, 1555030000),
  (2, 48763, 1550030006), (1, 40269, 0), (2, 37854, 2550002006), (1, 30146, 0),
  (2, 23754, 2500002066), (2, 53197, 10004030), (2, 54236, 500000666), (2, 43256, 500000666),
  (2, 3579, 102030), (1, 60479, 0), (2, 35421, 1000006666), (2, 43275, 500003066),
  (2, 65247, 501000066), (2, 46753, 2550000066), (1, 40368, 0), (2, 4789, 11000), (2, 6789, 0),
  (1, 85370, 0), (2, 87549, 555001000), (2, 21983, 333300), (2, 25743, 2500002066),
  (2, 58764, 1555000006), (2, 1356, 10200444), (0, 50492, 0), (2, 2469, 1020330), (1, 20136, 0),
  (2, 2356, 200444), (2, 73219, 40), (2, 5679, 30), (2, 98432, 500011100), (2, 57632, 1500400066),
  (2, 54328, 500004406), (2, 38542, 1500001106), (0, 50371, 0), (2, 47853, 2550000006),
  (2, 4689, 10200), (2, 76528, 502200006), (2, 2567, 1100044), (2, 1358, 10203304), (1, 60389, 0),
  (2, 54276, 501000066), (0, 50372, 0), (2, 86543, 550000006), (2, 75389, 550100000),
  (1, 84270, 0), (1, 86570, 0), (2, 57642, 1503000066), (2, 32146, 40666), (1, 30249, 0),
  (2, 69875, 1555500000), (0, 40351, 0), (0, 40352, 0), (0, 40371, 0), (2, 64358, 550000406),
  (2, 28431, 1000011106), (1, 60278, 0), (0, 40372, 0), (1, 40389, 0), (2, 2468, 1020304),
  (2, 89765, 1555500000), (2, 43267, 500040066), (1, 20135, 0), (1, 50478, 0),
  (2, 76198, 11110000), (0, 50361, 0), (0, 60483, 0), (2, 2479, 1022030), (1, 30259, 0),
  (1, 60489, 0), (2, 54387, 550004006), (2, 43986, 550040300), (2, 3467, 20044), (1, 50468, 0),
  (2, 53219, 4440), (2, 68753, 1550300006), (2, 2357, 203044), (0, 50463, 0), (1, 93150, 0),
  (1, 85360, 0), (2, 24531, 2000006666), (0, 80492, 0), (2, 1234, 44444), (0, 70694, 0),
  (1, 50378, 0), (2, 73198, 10000000), (1, 60478, 0), (0, 80493, 0), (0, 46590, 0), (0, 60473, 0),
  (2, 32148, 44406), (2, 2346, 30444), (2, 69874, 1555030000), (2, 4579, 2030), (0, 70591, 0),
  (2, 2457, 1003044), (2, 46752, 2504000066), (2, 4679, 10030), (2, 19432, 1000011110),
  (2, 2467, 1020044), (0, 80597, 0), (2, 15632, 2000200666), (1, 50467, 0), (2, 32154, 6666),
  (1, 50368, 0), (2, 35642, 2500000666), (2, 3678, 110004), (2, 87653, 550300006),
  (2, 2579, 1102030), (1, 82170, 0), (2, 76432, 500010066), (0, 80694, 0), (0, 60593, 0),
  (2, 87642, 503020006), (1, 40359, 0), (1, 92180, 0), (2, 67543, 1550000066),
  (2, 87629, 502220000), (1, 74160, 0), (1, 30258, 0), (1, 50367, 0), (1, 75360, 0),
  (2, 89763, 1550330000), (2, 52397, 500004030), (1, 64250, 0), (1, 70389, 0), (1, 70589, 0),
  (1, 30256, 0), (2, 35742, 2500001066), (2, 53216, 666), (2, 3567, 100044), (2, 1468, 11020304),
  (2, 16432, 1000010666), (1, 50268, 0), (1, 50379, 0), (2, 68753, 1550400006),
  (2, 98751, 33302000), (0, 70685, 0), (0, 60385, 0), (1, 40357, 0), (1, 40378, 0), (1, 30248, 0),
  (2, 63219, 440), (0, 30251, 0), (2, 47532, 1500001066), (1, 30267, 0), (0, 80497, 0),
  (2, 48653, 1550000106), (2, 37521, 1000201066), (2, 42367, 500020066), (2, 42169, 40440),
  (2, 57643, 1550000066), (2, 52367, 500200066), (2, 87651, 33300006), (0, 80291, 0),
  (2, 68754, 1555000006), (0, 40392, 0), (2, 5789, 1000), (2, 25431, 1000006666), (1, 40356, 0),
  (0, 80397, 0), (0, 30241, 0), (1, 40367, 0), (1, 50267, 0), (2, 27431, 1000011066),
  (2, 4569, 330), (0, 50473, 0), (2, 5689, 200), (1, 40379, 0), (1, 30289, 0),
  (2, 37654, 1550000066), (2, 1357, 10203044), (1, 30247, 0), (1, 84360, 0),
  (2, 48632, 1500020106), (2, 74689, 555010000), (1, 96280, 0), (2, 85479, 555002000),
  (1, 20138, 0), (1, 96780, 0), (1, 50389, 0), (2, 63578, 550100006), (0, 24350, 0), (0, 26390, 0),
  (0, 70482, 0), (2, 76324, 500040066), (1, 40268, 0), (0, 80496, 0), (1, 30245, 0), (1, 70489, 0),
  (2, 75298, 501100000), (2, 2347, 33044), (2, 87435, 550004006), (0, 30261, 0), (1, 30257, 0),
  (0, 80392, 0), (2, 21743, 22066), (0, 50483, 0), (0, 70682, 0), (1, 40358, 0),
  (2, 29543, 1500001110), (0, 38490, 0), (2, 31245, 6666), (2, 49863, 1550030200), (1, 60379, 0),
  (2, 3457, 3044), (2, 26431, 1000010666), (2, 59876, 1555500000), (2, 64578, 555000006),
  (0, 50482, 0), (1, 96470, 0), (2, 86479, 555020000), (2, 87643, 550020006), (0, 30271, 0),
  (0, 60492, 0), (1, 97480, 0), (2, 75329, 500100040), (2, 65387, 550100006), (0, 40362, 0),
  (0, 40271, 0), (1, 40279, 0), (2, 89642, 1503020100), (2, 42186, 40306), (0, 30291, 0),
  (2, 3468, 20304), (2, 54367, 550000066), (2, 68975, 2555500000), (1, 96170, 0),
  (2, 43296, 500040330), (2, 32184, 33306), (1, 60589, 0), (0, 70583, 0), (1, 93170, 0),
  (0, 40261, 0), (2, 4678, 10004), (2, 54396, 550000330), (2, 65487, 555000006),
  (2, 32654, 500000666), (2, 24631, 2000010666), (0, 60584, 0), (2, 86435, 550000406),
  (1, 60279, 0), (2, 37865, 2550400006), (2, 2456, 1000444), (2, 64589, 555000200), (1, 86470, 0),
  (2, 53467, 550000066), (0, 40391, 0), (2, 4568, 304), (2, 68743, 1550040006),
  (2, 58974, 2555000000), (2, 86359, 550100000), (2, 31256, 200666), (2, 42167, 40066),
  (2, 1236, 330444), (2, 65478, 555000006), (0, 80596, 0), (0, 70683, 0), (2, 3469, 20330),
  (0, 50472, 0), (2, 4567, 44), (2, 87641, 33020006), (0, 70695, 0), (2, 53247, 500003066),
  (1, 84370, 0), (0, 40361, 0), (1, 50279, 0), (2, 76523, 500200066), (0, 70584, 0), (0, 70684, 0),
  (1, 40369, 0), (2, 86432, 500010006), (2, 69754, 1555000000), (1, 30145, 0),
  (2, 63478, 550020006), (1, 95280, 0), (2, 4578, 2004), (2, 54286, 501000306), (2, 3689, 110200),
  (2, 59742, 1503002010), (2, 98536, 550200100), (2, 32158, 404406), (2, 5678, 4), (1, 40167, 0),
  (1, 40257, 0), (2, 98753, 550302000), (0, 80695, 0), (2, 68543, 1550000106), (0, 60372, 0),
  (2, 57642, 1504000066), (2, 3456, 444), (2, 76498, 555010000), (1, 30269, 0), (2, 2345, 4444),
  (2, 65489, 555000400), (2, 2368, 220304), (1, 53140, 0), (0, 80196, 0), (0, 47590, 0),
  (2, 25641, 2000000666), (1, 50369, 0), (1, 40179, 0), (0, 50362, 0), (2, 46532, 1500000666),
  (0, 70391, 0), (0, 70593, 0), (2, 47521, 1002001066), (0, 80796, 0), (1, 97180, 0),
  (0, 80395, 0), (0, 80396, 0), (2, 98763, 550330000), (0, 60574, 0), (0, 60482, 0), (1, 30246, 0),
  (2, 76489, 555010000), (0, 60472, 0), (2, 26754, 2504000066), (0, 50391, 0),
  (2, 59874, 1555003000), (2, 53468, 550000306), (0, 70483, 0), (2, 98654, 555000100),
  (0, 80593, 0), (0, 50291, 0), (0, 70592, 0), (1, 70689, 0), (1, 50469, 0), (1, 95680, 0),
  (0, 80795, 0), (0, 70491, 0), (1, 60578, 0), (2, 3589, 102200), (2, 98741, 33022000),
  (0, 70492, 0), (2, 1346, 10030444), (1, 30268, 0), (2, 86579, 555500000), (2, 1235, 304444),
  (2, 75321, 100066), (2, 64298, 501000400), (2, 64357, 550000066), (2, 53287, 500004006),
  (2, 1345, 10004444), (2, 47653, 1550000066)]

/-- The steps of the certificate: a clause, and the positions of the clauses from which it follows.
-/
private def pentagonSteps : List (List ℕ × List ℕ) :=
  [([34, 55, 83], [360, 341, 268, 102, 298, 265]), ([184, 223, 65, 75, 154, 231, 238], [215, 25,
  54]), ([148, 223, 154, 231, 238], [287, 54, 247]), ([9, 68, 70, 19, 76, 82], [228, 81, 217, 170,
  61]), ([223, 153, 70, 81, 75, 54, 154, 76, 82, 55, 231, 238], [319, 228, 226, 287, 370, 375, 16,
  74, 376, 377, 272, 134, 62, 371]), ([231, 235, 238, 239], [46, 58, 166, 360, 374, 194, 319, 126,
  115, 298, 51, 226, 228, 47, 108, 246, 99, 378, 6, 73, 180, 120, 81, 377, 238]), ([55, 111, 237,
  238, 239], [46, 360, 89]), ([233, 89, 114, 139, 65, 9, 81, 70, 75], [170, 25, 144, 183, 21, 84,
  372]), ([123, 72, 63, 168, 65, 9, 76, 175, 83], [289, 268, 102, 202, 72, 159, 25, 8, 170, 300,
  105, 332, 16, 306, 274, 372, 200, 84, 231, 251]), ([65, 9, 76, 175, 235, 236, 238, 239], [379,
  289, 268, 102, 323, 46, 274, 344, 202, 25, 170, 72, 8, 300, 159, 234, 43, 38, 105, 301, 156, 332,
  243, 250, 212, 381, 0, 13, 326, 382, 207, 258]), ([185, 76, 175, 83], [289, 102, 268, 228, 176,
  159]), ([76, 175, 235, 236, 238, 239], [289, 46, 268, 102, 384, 202, 383, 72, 322]), ([19, 174,
  75, 49, 175, 235, 238, 239], [289, 379, 46, 106, 188, 145, 95, 151]), ([235, 236, 237, 238, 239],
  [46, 379, 380, 289, 186, 385, 255, 122, 297, 184, 344, 386, 322, 159, 38, 275, 44, 95, 247, 170,
  342, 300]), ([149, 174, 230, 33, 175, 239], [289, 188, 275, 38]), ([9, 29, 75, 34, 74, 65, 83],
  [25, 170, 8, 300]), ([61, 3, 74, 69, 80, 65, 115], [198, 224, 207, 21, 183, 49]), ([196, 69, 115,
  236, 238, 239], [339, 189, 14, 46, 360, 167, 58, 289, 186, 255, 122, 297, 184, 344, 388, 389, 111,
  322, 390, 148, 365, 10, 36, 125, 137]), ([34, 19, 76, 74, 65, 83], [268, 102, 72]), ([129, 236,
  237, 238, 239], [46, 387, 338, 391, 75, 339, 189, 14, 111, 322, 390, 392, 289, 272, 89, 62, 126,
  51]), ([154, 236, 237, 238, 239], [393, 46, 387, 338, 391, 75, 289, 319, 89, 81, 126, 51, 238,
  377]), ([236, 237, 238, 239], [46, 387, 14, 189, 338, 339, 230, 391, 393, 170, 78, 224, 390, 394,
  374, 268, 102, 392, 58, 274, 344, 389, 159, 381, 275, 0, 326, 382]), ([65, 9, 75, 81, 70, 116],
  [87, 116, 25, 78, 59, 110]), ([184, 173, 230, 139, 185, 9, 75, 239], [44, 46, 319, 374, 159, 384,
  186, 38, 164, 215, 203, 332, 211, 67, 137, 181]), ([9, 237, 238, 239], [395, 216, 175, 28, 46,
  396, 44, 228, 319, 374, 58, 186, 384, 159, 255, 38, 388, 260, 113, 164, 30, 397, 74, 142, 332,
  211, 367, 67, 137, 190, 22, 181, 365, 77, 207, 119, 290, 138]), ([196, 237, 238, 239], [395, 216,
  28, 398, 322, 228, 202, 116, 111, 175, 293, 226, 390, 365, 148, 46, 360, 167, 58, 289, 255, 188,
  10, 36, 122, 241, 137, 125]), ([237, 238, 239], [46, 395, 28, 175, 216, 398, 111, 322, 226, 228,
  116, 202, 293, 390, 399, 75, 392, 62, 272]), ([70, 181, 18, 65, 129, 76, 82], [322, 226, 62]),
  ([69, 28, 181, 154, 80, 129, 76, 82, 83], [120, 289, 322, 136, 148, 134]), ([189, 29, 154, 75, 19,
  76, 83], [133, 83]), ([75, 65, 129, 76, 82, 117, 83], [322, 111, 274, 202, 293, 392, 289, 120,
  403, 209, 352, 230, 390, 26, 402, 51, 128]), ([181, 65, 129, 238, 239], [400, 285, 46, 129, 404,
  268, 272, 120, 289, 115, 128, 401, 92, 45, 220, 204, 293, 96, 402, 133, 24, 278, 178, 365]),
  ([189, 65, 129, 238, 239], [111, 405, 207, 400, 285, 46, 129, 404, 268, 120, 289, 115, 128, 322,
  113, 133, 24, 195, 134, 45, 220, 172, 91, 204, 293, 278, 325, 310, 96, 213, 178, 138, 222, 130,
  182]), ([65, 129, 238, 239], [111, 400, 285, 129, 405, 406, 352, 47, 108, 390]), ([129, 238, 239],
  [400, 285, 129, 46, 322, 407, 228, 384, 92, 102, 51, 45, 220, 169]), ([185, 9, 76, 82, 83], [384,
  374, 319, 81, 217, 228, 51, 101, 37, 20, 192, 162, 227, 66]), ([32, 15, 18, 55, 76, 83], [20, 192,
  162, 227, 66]), ([154, 9, 76, 82, 83], [289, 319, 81, 217, 410, 37, 101, 51, 238, 377]), ([238,
  239], [46, 400, 129, 285, 357, 408, 409, 411, 374, 268, 102, 58, 274, 323, 396]), ([76, 9, 239],
  [412, 46, 75, 259, 315, 411, 268, 356, 140, 351]), ([28, 75, 9, 239], [412, 140, 98, 46, 413, 360,
  289, 215, 243, 31, 110, 369]), ([75, 9, 239], [46, 413, 360, 186, 289, 412, 208, 98, 140, 239,
  117, 414, 247, 188, 159, 332, 105, 367, 164, 190, 232, 276, 78, 252, 21, 127]), ([9, 239], [46,
  413, 360, 289, 186, 415, 184, 234, 217, 106, 156, 331, 266]), ([15, 33, 129], [322, 111, 156, 172,
  91, 55, 94, 158]), ([102, 25, 34, 239], [416, 111, 55, 222, 322, 188, 106, 412, 208, 321, 17, 21,
  171]), ([222, 34, 239], [416, 322, 106, 417, 46, 374, 186, 188, 412, 208, 69, 233, 15, 104, 95,
  316, 118, 254, 122, 45, 220, 350, 169, 157, 221, 96, 279, 209, 352, 309]), ([75, 115, 34, 239],
  [416, 322, 46, 374, 186, 106, 417, 419, 418, 36, 124, 92, 228, 230, 188, 412, 140, 100]), ([195,
  49, 82, 34, 83], [374, 268, 184]), ([34, 239], [416, 322, 412, 46, 374, 106, 186, 417, 419, 418,
  36, 124, 92, 228, 421, 140, 420, 116]), ([189, 239], [412, 46, 422, 289, 360, 315, 259, 208, 291,
  166, 416, 120, 322, 111, 113, 133, 83, 195, 370, 45, 220, 128, 278, 134, 280, 172, 91, 97, 347,
  21, 103]), ([15, 239], [412, 46, 422, 289, 360, 315, 423, 209, 259, 208, 291, 416, 322, 111, 172,
  91, 97, 347, 21, 103]), ([239], [46, 412, 416, 322, 422, 289, 120, 166, 360, 315, 423, 47, 136,
  424, 134, 128, 115, 44, 404]), ([82, 110, 97, 117, 48, 154], [425, 319, 289, 260, 314, 19]),
  ([110, 97, 117, 48, 148, 135, 129, 154], [425, 120, 128, 191, 118, 272, 111, 289, 334, 426, 166,
  88, 237, 288, 295, 34, 152, 242, 18, 21, 333, 57]), ([230, 117, 48, 148, 135, 129, 154], [425,
  120, 128, 191, 118, 272, 111, 319, 289, 155, 166, 277, 88, 44, 95, 237, 269, 288, 11, 34, 242, 18,
  4, 333, 57, 21]), ([117, 48, 154, 148, 135, 129], [428, 163, 427]), ([108, 40, 48, 44, 53, 3],
  [425, 18, 242, 4, 333, 21, 57]), ([135, 153, 129, 154], [425, 272, 120, 111, 319, 289, 134, 128,
  118, 191, 370, 429, 358, 166, 277, 88, 315, 44, 95, 237, 269, 288, 34, 430, 154, 334, 32, 291,
  273, 54]), ([48, 15, 3, 154], [172, 319, 289, 223, 71, 63, 18, 368]), ([83, 55], [425, 336, 355,
  166, 360, 259, 315, 291, 236]), ([48, 82, 117, 110, 154], [163, 426]), ([3, 9, 19], [217, 190,
  172, 91, 80, 132]), ([47, 114, 110, 15, 55, 107, 82, 18], [425, 219, 295]), ([216, 109, 43, 18, 9,
  169, 110, 54], [425, 53, 308]), ([46, 95, 117, 14, 110, 55, 12, 82, 17], [425, 165, 123, 337]),
  ([224, 117, 76], [259, 357]), ([98, 96, 9, 104, 117, 110, 19], [81, 143, 185, 78, 229]), ([47, 82,
  110, 15, 55, 114, 18], [436, 354]), ([49, 9, 154], [319, 217, 81, 289, 195, 168, 288, 313, 223,
  41]), ([29, 9, 110, 154], [425, 442, 319, 217, 81, 289, 433, 263, 191, 180, 86, 201, 50, 334, 354,
  4, 245]), ([47, 82, 15, 18, 117, 110, 55], [441, 295, 304]), ([96, 9, 117, 110, 154], [425, 442,
  319, 81, 289, 433, 263, 217, 443, 253, 237, 444, 76, 434, 149, 135, 435, 283, 174, 317, 214, 50,
  364, 187, 302, 80, 277, 439, 440, 353, 348, 438, 303, 23, 5, 267]), ([9, 117, 110, 154], [425,
  289, 433, 263, 319, 81, 217, 435, 442, 443, 253, 237, 434, 149, 135, 283, 174, 317, 214, 444, 50,
  445, 53, 437, 348, 240, 303, 307]), ([169, 117, 110, 154], [425, 289, 433, 263, 446, 120, 191,
  118, 272, 111, 277, 319, 180, 334, 163, 434, 432, 430, 427, 237, 431, 345, 318, 15, 296, 295, 152,
  271, 304, 252, 21, 107, 261, 144, 35, 114, 302, 40, 177, 160, 328]), ([117, 110, 154], [289, 433,
  263, 319, 446, 111, 120, 272, 118, 191, 447, 195, 288, 334, 432, 34, 430]), ([110, 154], [425,
  289, 433, 277, 263, 319, 448, 358, 315, 65, 237, 195, 168, 442, 150, 334, 111, 272, 430, 432, 288,
  34]), ([154], [425, 289, 319, 433, 263, 277, 449, 155, 366, 65, 237, 195, 168, 442, 150, 111, 120,
  272, 432, 95, 288, 431, 271, 34, 154, 430]), ([55, 19], [450, 188, 106, 341, 3, 149, 191, 199]),
  ([53, 115, 19], [450, 425, 451, 311, 355, 336, 188, 106, 233, 340]), ([104, 93, 19], [425, 450,
  451, 311, 355, 336, 106, 356, 141, 329, 264]), ([53, 19], [425, 451, 311, 286, 452, 19]), ([19],
  [425, 450, 106, 188, 451, 311, 336, 355, 454, 254, 305, 79, 356, 453, 143]), ([129], [455, 322]),
  ([52, 101, 29, 83], [456, 450, 425, 336, 205, 247, 153, 343, 85, 227, 146]), ([18, 172, 28, 175],
  [455, 450, 456, 153, 234, 288, 346]), ([3, 29], [450, 456, 343, 190, 222, 55, 294, 161]), ([223,
  100, 172, 29, 83], [450, 455, 456, 425, 355, 256, 336, 2, 433, 247, 458, 234, 343, 345, 90, 459,
  372, 235, 33, 294, 367, 159, 98, 121, 268, 421, 27, 7, 292, 64, 68, 231, 94, 282, 93]), ([103,
  101, 29, 83], [425, 450, 456, 343, 212, 247, 355, 336, 299, 31, 257]), ([223, 172, 29, 83], [450,
  455, 425, 456, 433, 247, 458, 234, 343, 345, 90, 459, 372, 235, 294, 367, 355, 336, 98, 121, 460,
  268, 421, 27, 7, 292, 64, 361, 68, 206, 231, 244, 327, 249, 179]), ([103, 29, 83], [456, 247, 243,
  461]), ([29, 83], [425, 355, 463, 462, 270, 457]), ([223, 83], [425, 450, 455, 464, 433, 234, 355,
  336, 39, 98, 43, 421, 27]), ([83], [425, 455, 450, 456, 336, 355, 433, 159, 234, 464, 465, 239,
  244, 320, 43, 27, 105, 421, 332, 215, 243, 31, 110, 369]), ([175], [466, 311]), ([174], [467, 450,
  341]), ([169], [467, 450, 131]), ([82, 116, 98], [467, 469, 425, 297, 92, 48]), ([144, 194, 153,
  149], [466, 324, 222, 5]), ([42, 6, 8, 113, 81, 109], [468, 469, 425, 244, 330, 362]), ([18, 52],
  [456, 467, 469, 450, 288, 313, 70]), ([109, 44], [425, 468, 469, 456, 201, 86, 197, 363, 78, 1]),
  ([123, 189, 196, 202, 149], [466, 467, 469, 450, 468, 455, 456, 12, 373, 201, 86, 3, 372, 367, 68,
  82, 193, 156, 332, 147, 317, 9, 473, 109]), ([201, 231, 149], [467, 425, 466, 450, 455, 468, 456,
  469, 297, 284, 196, 12, 373, 86, 201, 474, 29, 349, 475, 190, 22, 18, 82, 225]), ([6, 8, 109, 42,
  81], [425, 472, 359, 337]), ([3, 43, 81], [425, 456, 218, 190, 22, 248, 477]), ([43, 81, 149],
  [425, 469, 467, 468, 450, 466, 455, 456, 218, 474, 373, 135, 478, 372, 52, 283, 317, 473, 231,
  248, 477]), ([162, 6, 47, 24, 163, 153], [469, 468, 467, 450, 455, 313, 56, 312, 335, 262, 91, 42,
  52, 281]), ([128], [455, 456, 372, 190]), ([6, 81], [466, 425, 469, 468, 450, 455, 456, 467, 481,
  218, 474, 373, 56, 191, 479, 173, 135, 313, 327, 244, 470, 210, 324, 60, 471, 480, 477]), ([81],
  [425, 450, 468, 467, 469, 456, 455, 218, 474, 191, 373, 479, 56, 313, 482, 22, 109, 52]), ([76],
  [483, 467, 469, 450, 468, 466, 284]), ([153], [484, 455, 466, 12]), ([173], [485, 467, 3]),
  ([164], [485, 469, 467, 468, 450, 455, 373]), ([160], [487, 456, 201]), ([109], [487, 474]),
  ([111], [489, 468, 112]), ([149], [490, 483, 476]), ([148], [491, 456, 247]), ([52], [491, 456,
  488, 486, 487, 468, 450, 139]), ([], [493, 492, 468, 345])]

/-! ### Ten points -/

section Ten

variable {p : ℕ → ℝ²}

private theorem exists_pos_of_pentagon {q : ℕ → ℕ} {w : ℕ}
    (hno : ¬ ∃ q : Fin 5 → ℝ², IsConvexPolygon q ∧ IsHole (p '' {i | i < 10}) (Set.range q))
    (hq : ∀ i < 5, q i < 10) (hq0 : ∀ t ∈ pentagonTriples q w, tripleArea p t < 0) : False := by
  have hneg {a b c : ℕ} (h : tripleArea p (a, b, c) < 0) : 0 < signedArea (p b) (p a) (p c) := by
    rw [KSets.signedArea_swap]
    exact neg_pos.2 h
  unfold pentagonTriples at hq0
  have h1 := fun t ht => hq0 t (List.mem_append_left _ ht)
  have h2 := fun t ht => hq0 t (List.mem_append_right _ ht)
  simp only [List.forall_mem_cons] at h1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, -⟩ := h1
  have hpoly := isConvexPolygon_five_of_fan (hneg e1) (hneg e2) (hneg e3) (hneg e4) (hneg e5)
    (hneg e6) (hneg e7)
  have hrange : Set.range ![p (q 0), p (q 1), p (q 2), p (q 3), p (q 4)] =
      {z | ∃ i < 5, z = p (q i)} := by
    ext z
    simp only [Set.mem_range, Fin.exists_fin_succ, Set.mem_ofPred_eq]
    constructor
    · rintro (h | h | h | h | h | ⟨i, -⟩)
      exacts [⟨0, by norm_num, h.symm⟩, ⟨1, by norm_num, h.symm⟩, ⟨2, by norm_num, h.symm⟩,
        ⟨3, by norm_num, h.symm⟩, ⟨4, by norm_num, h.symm⟩, i.elim0]
    · rintro ⟨i, hi, rfl⟩
      interval_cases i <;> simp
  refine hno ⟨_, hpoly, .of_forall_mem ?_ (hpoly.convexIndependent (by norm_num)).range ?_⟩
  · rw [hrange]
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨_, hq i hi, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩ hxq
    by_contra hx'
    have hxi (i) (hi : i < 5) : x ≠ q i := fun h => hx' (hrange ▸ ⟨i, hi, by rw [h]⟩)
    have h3 (t) (ht : t ∈ separationTriples q x (decimalDigit w (9 - x))) :
        tripleArea p t < 0 := by
      refine h2 t (List.mem_flatMap.2 ⟨x, List.mem_range.2 hx, ?_⟩)
      have : ((List.range 5).any fun i => x.beq (q i)) = false := by
        rw [List.any_eq_false]
        intro i hi h
        exact hxi i (List.mem_range.1 hi) (Nat.eq_of_beq_eq_true h)
      rwa [this]
    generalize decimalDigit w (9 - x) = k at h3
    unfold separationTriples at h3
    -- a half-plane that contains the pentagon
    have key (u v : ℝ²) (h4 : ∀ i < 5, 0 ≤ signedArea u v (p (q i))) :
        0 ≤ signedArea u v (p x) := by
      refine convexHull_min ?_ (convex_setOf_signedArea_nonneg u v) hxq
      rw [hrange]
      rintro _ ⟨i, hi, rfl⟩
      exact h4 i hi
    have key' (u v : ℝ²) (h4 : ∀ i < 5, 0 < signedArea u v (p (q i))) :
        0 < signedArea u v (p x) := by
      refine convexHull_min ?_ (convex_setOf_signedArea_pos u v) hxq
      rw [hrange]
      rintro _ ⟨i, hi, rfl⟩
      exact h4 i hi
    cases h5 : k.blt 5 <;> rw [h5] at h3
    · cases h6 : k.beq 5 <;> rw [h6] at h3
      · refine absurd (key' (p x) (p 0) fun i hi => hneg (h3 _ (List.mem_map.2 ?_))) (by simp)
        exact ⟨i, List.mem_range.2 hi, rfl⟩
      · refine absurd (key' (p 0) (p x) fun i hi => hneg (h3 _ (List.mem_map.2 ?_))) (by simp)
        exact ⟨i, List.mem_range.2 hi, rfl⟩
    · rw [Nat.blt_eq] at h5
      have h6 : signedArea (p (q k)) (p (q ((k + 1) % 5))) (p x) < 0 := h3 _ List.mem_cons_self
      refine h6.not_ge (key _ _ fun i hi => ?_)
      have h7 : ∀ k i : Fin 5, i = k ∨ i = k + 1 ∨
          (k < k + 1 ∧ k + 1 < i ∨ k + 1 < i ∧ i < k ∨ i < k ∧ k < k + 1) := by decide
      have h8 (k i : Fin 5) : 0 ≤ signedArea (![p (q 0), p (q 1), p (q 2), p (q 3), p (q 4)] k)
          (![p (q 0), p (q 1), p (q 2), p (q 3), p (q 4)] (k + 1))
          (![p (q 0), p (q 1), p (q 2), p (q 3), p (q 4)] i) := by
        rcases h7 k i with rfl | rfl | h
        · simp
        · simp
        · exact (hpoly.pos h).le
      have h9 := h8 ⟨k, h5⟩ ⟨i, hi⟩
      interval_cases k <;> interval_cases i <;> exact h9

/-- The relations of the certificate are true. -/
private theorem exists_pos_of_record
    (hno : ¬ ∃ q : Fin 5 → ℝ², IsConvexPolygon q ∧ IsHole (p '' {i | i < 10}) (Set.range q))
    {r : ℕ × ℕ × ℕ} (hr : ∀ t ∈ recordTriples r, tripleArea p t < 0) : False := by
  have hneg {a b c : ℕ} (h : tripleArea p (a, b, c) < 0) : 0 < signedArea (p a) (p c) (p b) := by
    rw [signedArea_swap_right]
    exact neg_pos.2 h
  obtain ⟨k, m, w⟩ := r
  match k with
  | 0 =>
    simp only [recordTriples, List.forall_mem_cons] at hr
    obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hr
    exact not_sink (hneg h1) (hneg h2) (hneg h3) (hneg h4) (hneg h5) (hneg h6)
  | 1 =>
    simp only [recordTriples, List.forall_mem_cons] at hr
    obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hr
    exact not_source (hneg h1) (hneg h2) (hneg h3) (hneg h4) (hneg h5) (hneg h6)
  | _ + 2 =>
    exact exists_pos_of_pentagon (q := fun i => decimalDigit m (4 - i)) (w := w) hno
      (fun i _ => Nat.mod_lt _ (by norm_num)) hr

private theorem all_isTriple :
    (pentagonRecords.all fun r => (recordTriples r).all (isTriple 10)) = true := by
  decide +kernel

private theorem check_pentagonSteps :
    check 120 (digitSum falseLiterals) pentagonSteps 374
      (ClauseTree.ofList (pentagonRecords.map fun r => clause 120 (recordTriples r)) 0 .nil) =
      true := by
  decide +kernel

/-- Ten points without three on a line, in the order of their directions from `p 0`, have a hole
with five points. -/
private theorem exists_isHole_of_order
    (hgen : ∀ i j k, i < 10 → j < 10 → k < 10 → i ≠ j → i ≠ k → j ≠ k →
      signedArea (p i) (p j) (p k) ≠ 0)
    (hp : ∀ i j, 0 < i → i < j → j < 10 → 0 < signedArea (p 0) (p i) (p j)) :
    ∃ q : Fin 5 → ℝ², IsConvexPolygon q ∧ IsHole (p '' {i | i < 10}) (Set.range q) := by
  by_contra hno
  refine false_of_check (P := IsTrueLiteral p 10) (N := 120)
    (fun i hi => hi.not_flipIndex) (fun i hi => ?_) (ClauseTree.All.ofList (T := .nil) ?_ trivial 0)
    check_pentagonSteps
  · rw [testBit_digitSum, falseLiterals, List.mem_flatMap] at hi
    obtain ⟨k, hk, hi⟩ := hi
    obtain ⟨j, hj, hi⟩ := List.mem_flatMap.1 hi
    rw [List.mem_range] at hk hj
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · simp at hi
    rw [show j.beq 0 = false by rw [← Bool.not_eq_true, Nat.beq_eq]; omega, Bool.cond_false,
      List.mem_singleton] at hi
    subst hi
    have h1 := (isTrueLiteral_literalIndex (n := 10) (by norm_num) (hj.trans hk) hk h0.ne
      (h0.trans hj).ne hj.ne (hp j k h0 hj hk)).not_flipIndex
    convert h1 using 1
    have h2 {x y : ℕ} (h : x < y) : x.blt y = true := by rwa [Nat.blt_eq]
    have h3 : k.blt j = false := by
      rw [← Bool.not_eq_true, Nat.blt_eq]
      omega
    have h4 : tripleIndex 0 j k < 120 := tripleIndex_lt (n := 10) h0 hj hk
    rw [literalIndex, literalIndex, h2 (h0.trans hj), h2 h0, h3, h2 hj]
    simp only [Bool.cond_true, Bool.cond_false, flipIndex]
    rw [show tripleCount 10 = 120 from rfl, h2 h4, Bool.cond_true, Nat.add_comm]
  · intro C hC
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hC
    have h1 := List.all_eq_true.1 (List.all_eq_true.1 all_isTriple r hr)
    refine isTrueClause_clause h1 ?_
    by_contra! h2
    refine exists_pos_of_record hno (r := r) fun t ht => lt_of_le_of_ne (h2 t ht) ?_
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := isTriple_iff.1 (h1 t ht)
    exact hgen _ _ _ e1 e2 e3 e4 e5 e6

end Ten

/-! ### The theorem -/

/-- **The theorem of Harborth.** Every set of at least ten points in the plane, no three on a line,
has a `5`-hole: five of the points are the vertices of a convex pentagon that contains no other
points of the set. H. Harborth, *Konvexe Fünfecke in ebenen Punktmengen*; quoted in J. Matoušek,
*Lectures on Discrete Geometry*, p. 37. -/
theorem exists_isHole_card_five_of_ten_le {X : Finset ℝ²}
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z})
    (hc : 10 ≤ #X) : ∃ Y ⊆ X, #Y = 5 ∧ IsHole (X : Set ℝ²) Y := by
  classical
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hc
  clear hc
  induction m generalizing X with
  | zero =>
    obtain ⟨p, hpX, hinj, hp⟩ := exists_forall_signedArea_pos (n := 9) hm hX
    have hpX' {i : ℕ} (hi : i < 10) : p i ∈ X := by
      rw [← mem_coe, ← hpX]
      exact ⟨i, hi, rfl⟩
    obtain ⟨q, hq, hqX⟩ := exists_isHole_of_order (fun i j k hi hj hk hij hik hjk =>
      signedArea_ne_zero (hinj.ne hi hj hij) (hX _ (hpX' hi) _ (hpX' hj) _ (hpX' hk)
        (hinj.ne hi hj hij) (hinj.ne hi hk hik) (hinj.ne hj hk hjk))) hp
    rw [hpX] at hqX
    refine ⟨univ.image q, image_subset_iff.2 fun i _ => hqX.subset ⟨i, rfl⟩,
      hq.card_image (by norm_num), ?_⟩
    rwa [coe_image, coe_univ, Set.image_univ]
  | succ m ih =>
    -- the last point in some direction does not belong to the hull of the others
    obtain ⟨t, ht, a, b, h⟩ := exists_forall_pos (card_pos.1 (by omega : 0 < #X))
    obtain ⟨Y, hY, hY5, hYX⟩ := ih (X := X.erase t)
      (fun x hx y hy z hz => hX x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) z
        (mem_of_mem_erase hz)) (by rw [card_erase_of_mem ht]; omega)
    refine ⟨Y, hY.trans (erase_subset _ _), hY5, .of_forall_mem
      (coe_subset.2 (hY.trans (erase_subset _ _))) hYX.convexIndependent fun x hx hxY => ?_⟩
    have hxt : x ≠ t := by
      rintro rfl
      have h1 : Convex ℝ {z : ℝ² | 0 < a * (z 0 - x 0) + b * (z 1 - x 1)} := by
        have h2 : IsLinearMap ℝ fun z : ℝ² => a * z 0 + b * z 1 :=
          ⟨fun u v => by simp only [PiLp.add_apply]; ring,
            fun r u => by simp only [PiLp.smul_apply, smul_eq_mul]; ring⟩
        convert convex_halfSpace_gt h2 (a * x 0 + b * x 1) using 1
        ext z
        simp only [Set.mem_ofPred_eq]
        constructor <;> intro h3 <;> linarith
      have h2 := convexHull_min (fun y hy => h y (mem_of_mem_erase (hY hy))
        (ne_of_mem_erase (hY hy))) h1 hxY
      simp at h2
    exact hYX.convexHull_inter.subset ⟨hxY, mem_coe.2 (mem_erase.2 ⟨hxt, hx⟩)⟩

end TopComb.ConvexPosition
