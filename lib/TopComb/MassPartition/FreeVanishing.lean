module

public import TopComb.Cohomology.OpenComplement
public import TopComb.MassPartition.DiagonalNeighborhood
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Noncompact

@[expose] public section

/-!
# The homological dimension bound for the free configuration space

For `d ≥ 2` and `2 ≤ k ≤ d + 1`, the singular homology of `Z_{d,k}` vanishes above degree
`(d − 1)k + 1` with coefficients in any abelian group. In the range through `dk`, this follows
from Poincaré duality and excision. The ambient space `(S^d)^k` is `(d − 1)`-connected and the
union of the signed diagonals has a basis of `(k − 3)`-connected neighbourhoods. This gives the
vanishing used in the proof of Theorem 6.1 of arXiv:1502.02975.
-/

noncomputable section

open TopologicalSpace

namespace TopComb.MassPartition

variable {d k : ℕ}

/-- **Vanishing for the free configuration space**, with coefficients in any abelian group
(arXiv:1502.02975, Section 6). -/
theorem subsingleton_homology_freeOpens_of_lt (hd : 2 ≤ d) (hk : 2 ≤ k) (hkd : k ≤ d + 1)
    (F : ModuleCat.{0} ℤ) {m : ℕ} (hm : (d - 1) * k + 1 < m) :
    Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj F).obj
      (TopCat.of (freeOpens d k))) := by
  have hn := SphereDegree.finrank_spherePowModel k d
  rcases lt_or_ge (k * d) m with hgt | hle
  · exact ModuleCat.subsingleton_of_isZero
      (TauCeti.isZero_singularHomology_of_lt (M := ↥(freeOpens d k)) F hn hgt)
  obtain ⟨o⟩ := SphereDegree.nonempty_orientation_spherePow k hd
  have hM : IsConnBelow (k - 2 + 1) (Fin k → Examples.Sphere d) :=
    (isConnBelow_pi (Examples.isConnBelow_sphere d)).mono (by omega)
  refine OpenComplement.subsingleton_singularHomology_of_isOpen o hn F (freeOpens d k) hM
    (exists_compact_superset_isConnBelow hk (by omega)) (i := k * d - m) ?_
    (Nat.sub_add_cancel hle)
  rw [Nat.sub_mul, one_mul, Nat.mul_comm d k] at hm
  omega

/-- **Vanishing for the free configuration space** over every ring (arXiv:1502.02975,
Section 6). -/
theorem subsingleton_homology_freeOpens_ring_of_lt (hd : 2 ≤ d) (hk : 2 ≤ k)
    (hkd : k ≤ d + 1) (R : Type) [Ring R] {m : ℕ} (hm : (d - 1) * k + 1 < m) :
    Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) m).obj
      (ModuleCat.of R R)).obj (TopCat.of (freeOpens d k))) :=
  CodimOne.subsingleton_singularHomology_of_restrictScalars R _ _
    (subsingleton_homology_freeOpens_of_lt hd hk hkd _ hm)

end TopComb.MassPartition
