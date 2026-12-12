module

public import ProjectiveCodes.CaratheodoryResults
public import TopComb.OddMaps.AntipodalCover

@[expose] public section

/-!
# A Lyusternik--Shnirel'man--Borsuk theorem for small-set covers

Theorem 15 of arXiv:2106.14677, both at the Carathéodory number and at the
projective-code bound. The first `n` members of the cover may independently be
open or closed; the last member has no regularity requirement.
-/

noncomputable section
open scoped BigOperators
open TopComb TopComb.Rips TopComb.OddMaps
namespace ProjectiveCodes

/-- The distance-coordinate map is continuous, also when some cover sets are empty. -/
def distanceCoordinates {d n : ℕ} (A : Fin (n+1) → Set (S d)) :
    C(S d, Fin n → ℝ) :=
  ⟨fun x i => Metric.infDist x (A i.castSucc),
    continuous_pi (fun i => Metric.continuous_infDist_pt (A i.castSucc))⟩

/-- Theorem 15 of arXiv:2106.14677 at `c_n(S^d)`, without the dimension and cover hypotheses,
which the small-set hypothesis makes unnecessary. -/
theorem antipodal_pair_of_small_cover {d n : ℕ} (A : Fin (n+1) → Set (S d))
    (hoc : ∀ i : Fin n, IsOpen (A i.castSucc) ∨ IsClosed (A i.castSucc))
    (hsmall : ∀ X : Set (S d),
      (∀ a ∈ X, ∀ b ∈ X, θ a b ≤ caraNum d n) → ∃ i, X ⊆ A i) :
    ∃ i x, x ∈ A i ∧ -x ∈ A i := by
  obtain ⟨X, w, hX, _, hw, _, hd, he⟩ :=
    corollary_4_4_cara (distanceCoordinates A) le_rfl
  apply antipodal_pair_of_distance_balance A hoc hsmall X hX w hw hd
  intro i
  have h := congrFun he i
  simpa [distanceCoordinates] using h

/-- Theorem 15 of arXiv:2106.14677, with the paper's hypotheses. -/
theorem theorem_15 {d n : ℕ} (_hd : 1 ≤ d) (_hdn : d ≤ n)
    (A : Fin (n+1) → Set (S d)) (_hcov : ∀ x, ∃ i, x ∈ A i)
    (hoc : ∀ i : Fin n, IsOpen (A i.castSucc) ∨ IsClosed (A i.castSucc))
    (hsmall : ∀ X : Set (S d),
      (∀ a ∈ X, ∀ b ∈ X, θ a b ≤ caraNum d n) → ∃ i, X ⊆ A i) :
    ∃ i x, x ∈ A i ∧ -x ∈ A i :=
  antipodal_pair_of_small_cover A hoc hsmall

/-- The projective-code version needs no compactness or continuity of an auxiliary map. -/
theorem antipodal_pair_of_small_cover_code {d n : ℕ} (hn : 1 ≤ n)
    (A : Fin (n+1) → Set (S d))
    (hoc : ∀ i : Fin n, IsOpen (A i.castSucc) ∨ IsClosed (A i.castSucc))
    (hsmall : ∀ X : Set (S d),
      (∀ a ∈ X, ∀ b ∈ X, θ a b ≤ Real.pi - projCode d (n+1)) → ∃ i, X ⊆ A i) :
    ∃ i x, x ∈ A i ∧ -x ∈ A i := by
  obtain ⟨X, w, hX, _, hw, _, hd, he⟩ :=
    corollary_4_4 hn (distanceCoordinates A) le_rfl
  apply antipodal_pair_of_distance_balance A hoc hsmall X hX w hw hd
  intro i
  have h := congrFun he i
  simpa [distanceCoordinates] using h

/-- The "in particular" clause of Theorem 15 of arXiv:2106.14677. -/
theorem theorem_15_code {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    (A : Fin (n+1) → Set (S d)) (_hcov : ∀ x, ∃ i, x ∈ A i)
    (hoc : ∀ i : Fin n, IsOpen (A i.castSucc) ∨ IsClosed (A i.castSucc))
    (hsmall : ∀ X : Set (S d),
      (∀ a ∈ X, ∀ b ∈ X, θ a b ≤ Real.pi - projCode d (n+1)) → ∃ i, X ⊆ A i) :
    ∃ i x, x ∈ A i ∧ -x ∈ A i :=
  antipodal_pair_of_small_cover_code (hd.trans hdn) A hoc hsmall

end ProjectiveCodes
