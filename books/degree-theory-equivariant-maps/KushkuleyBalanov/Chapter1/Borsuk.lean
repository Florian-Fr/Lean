module

public import KushkuleyBalanov.Chapter1.Dimension
public import TopComb.Dimension.RelativeExtension

/-!
# Extension of maps from closed subsets

A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*,
Chapter 1, §1.3, Theorem 1.2 (p. 25). We take the target to be a Euclidean neighborhood
retract, hence locally contractible. The dimension bound for global extension is imposed
only on the complement of the closed domain.
-/

@[expose] public section

open Set TopologicalSpace TopComb

namespace KushkuleyBalanov

variable {X Y : Type*} [TopologicalSpace X] [MetrizableSpace X]
  [TopologicalSpace Y] {A : Set X}

/-- **Theorem 1.2**, local conclusion for Euclidean neighborhood retracts.
In this case no dimension bound on the complement is required. -/
theorem theorem_1_2_local (hY : IsENR Y) (hA : IsClosed A) (f : C(A, Y)) :
    ∃ (U : Set X) (_ : IsOpen U) (h : A ⊆ U) (F : C(U, Y)),
      ∀ a : A, F (inclusion h a) = f a :=
  hY.isANR X A hA f

/-- **Theorem 1.2**, global conclusion for compact Euclidean neighborhood retracts.
If the target is connected through dimension `n` and `dim (X ∖ A) ≤ n + 1`,
a map from `A` into the target extends over `X`. -/
theorem theorem_1_2 [CompactSpace Y] {n : ℕ} (hY : IsENR Y) (hc : IsKConnected n Y)
    (hA : IsClosed A) (hdim : HasCoveringDimLE (Aᶜ : Set X) (n + 1)) (f : C(A, Y)) :
    ∃ F : C(X, Y), ∀ a : A, F a = f a := by
  let _ := metrizableSpaceMetric X
  have : Nonempty Y := hc.1
  exact exists_extension_of_hasCoveringDimLE_compl_of_isEuclideanNeighborhoodRetract
    hdim (isENR_iff.mp hY) hc hA f

end KushkuleyBalanov
