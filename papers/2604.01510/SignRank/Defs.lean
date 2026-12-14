module

public import TopologicalFLM.Sign
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Analysis.Convex.Combination

@[expose] public section

/-!
# Sign rank, the sign complex and Gap Hamming Distance

A partial sign matrix is a real matrix `A : I → J → ℝ` whose entries `1` and `-1` are specified;
every other value stands for a star. Its sign complex `S(A)` lives on the signed columns
`Label J = J ⊕ J` (`inl j = j⁺`, `inr j = j⁻`); a signed row `a : Label I` hits the signed columns
of its sign pattern (`Sign.hit`). In barycentric coordinates `S(A)` is `Sign.points A`, with the
involution `Sign.neg A`.

* `SignRankLE A d`, `signRank A`: realizations of the sign pattern by inner products of nonzero
  vectors of `ℝ^d`, and their least dimension.
* `kappa`, `realization A`: the crosspolytope realization `j^± ↦ ±e_j` of `S(A)` in `ℝ^J`, and
  `kappa_image_points`: the image of `Sign.points A` under `kappa` is the union of the simplices
  `conv {±e_j}` of the faces.
* `LinIndexLE A d`, `linIndex A`: the linear index `ind^lin(S(A))`.
* `faces A`: `S(A)` as a precomplex on `Label J`.
* `ghd n k`: the Gap Hamming Distance matrix `GHD_k^n` on `{0,1}^n`.
-/

noncomputable section
open Set Finset
open scoped RealInnerProductSpace

namespace SignRank
open TopComb TopologicalFLM Signed

variable {I J : Type*}

/-! ### Sign rank -/

/-- `A` is realized in `ℝ^d`: nonzero vectors `u i` for the rows and `v j` for the columns whose
inner products have the sign of every specified entry. -/
def SignRankLE (A : I → J → ℝ) (d : ℕ) : Prop :=
  ∃ (u : I → EuclideanSpace ℝ (Fin d)) (v : J → EuclideanSpace ℝ (Fin d)),
    (∀ i, u i ≠ 0) ∧ (∀ j, v j ≠ 0) ∧
      ∀ i j, (A i j = 1 → 0 < ⟪u i, v j⟫) ∧ (A i j = -1 → ⟪u i, v j⟫ < 0)

/-- The sign rank `rank^±(A)`: the least `d` with `SignRankLE A d`. -/
def signRank (A : I → J → ℝ) : ℕ := sInf {d | SignRankLE A d}

theorem signRank_le {A : I → J → ℝ} {d : ℕ} (h : SignRankLE A d) : signRank A ≤ d :=
  Nat.sInf_le h

/-- The signed column `j⁺` if `c` holds and `j⁻` otherwise. -/
def signed (c : Bool) (j : J) : Label J := if c then .inl j else .inr j

@[simp] theorem signed_true (j : J) : signed true j = .inl j := rfl

@[simp] theorem signed_false (j : J) : signed false j = .inr j := rfl

/-! ### The crosspolytope realization and the linear index -/

/-- The point `e_j` for `j⁺` and `-e_j` for `j⁻`. -/
def vtx [DecidableEq J] : Label J → J → ℝ
  | .inl j => Pi.single j 1
  | .inr j => -Pi.single j 1

/-- Barycentric coordinates on the signed columns to the crosspolytope realization in `ℝ^J`:
`p ↦ ∑ p(j⁺) e_j - p(j⁻) e_j`. -/
def kappa (p : Label J → ℝ) : J → ℝ := fun j => p (.inl j) - p (.inr j)

/-- `kappa` as a linear map. -/
def kappaL : (Label J → ℝ) →ₗ[ℝ] (J → ℝ) where
  toFun := kappa
  map_add' p q := by funext j; simp only [kappa, Pi.add_apply]; ring
  map_smul' c p := by
    funext j; simp only [kappa, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem kappa_flip (p : Label J → ℝ) : kappa (p ∘ flip J) = -kappa p := by
  funext j; simp [kappa]

/-- The sign complex `S(A)` as a precomplex on the signed columns: the nonempty sets of signed
columns hit by one signed row. -/
def faces (A : I → J → ℝ) : PreAbstractSimplicialComplex (Label J) where
  faces := {σ | σ.Nonempty ∧ ∃ a : Label I, ∀ x ∈ σ, Sign.hit A a x}
  isRelLowerSet_faces := fun {_} ⟨hne, a, ha⟩ =>
    ⟨hne, fun _ hτ hτne => ⟨hτne, a, fun x hx => ha x (hτ hx)⟩⟩

theorem mem_faces {A : I → J → ℝ} {σ : Finset (Label J)} :
    σ ∈ faces A ↔ σ.Nonempty ∧ ∃ a : Label I, ∀ x ∈ σ, Sign.hit A a x := Iff.rfl

theorem vtx_injective [DecidableEq J] : Function.Injective (vtx (J := J)) := by
  have cross (x y : J) : (Pi.single x 1 : J → ℝ) ≠ -Pi.single y 1 := fun h => by
    have h' := congrFun h x
    simp only [Pi.single_eq_same, Pi.neg_apply, Pi.single_apply] at h'
    split_ifs at h' <;> norm_num at h'
  intro x y h
  rcases x with x | x <;> rcases y with y | y <;> simp only [vtx] at h
  · rw [(Pi.single_left_inj one_ne_zero).mp h]
  · exact absurd h (cross x y)
  · exact absurd h.symm (cross y x)
  · rw [(Pi.single_left_inj one_ne_zero).mp (neg_inj.mp h)]

variable [Fintype J]

/-- The crosspolytope realization `|S(A)| ⊆ ℝ^J`: the union of the simplices `conv {±e_j}` of the
faces of `S(A)`. -/
def realization [DecidableEq J] (A : I → J → ℝ) : Set (J → ℝ) :=
  ⋃ σ ∈ faces A, convexHull ℝ (vtx '' (σ : Set (Label J)))

theorem kappa_eq_sum [DecidableEq J] (p : Label J → ℝ) : kappa p = ∑ x, p x • vtx x := by
  funext j
  simp only [kappa, Finset.sum_apply, Fintype.sum_sum_type, vtx, Pi.smul_apply, smul_eq_mul,
    Pi.neg_apply, mul_neg, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.sum_neg_distrib]
  ring

/-- The image of the barycentric realization `Sign.points A` under `kappa` is the printed
crosspolytope realization of `S(A)`. -/
theorem kappa_image_points [DecidableEq J] (A : I → J → ℝ) :
    kappa '' Sign.points A = realization A := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p, ⟨hp, a, ha⟩, rfl⟩
    let σ := Finset.univ.filter (fun x => p x ≠ 0)
    have hσ : σ.Nonempty := by
      by_contra h
      have h0 : ∀ x, p x = 0 := fun x => by
        by_contra hx
        exact h ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
      have := hp.2
      simp [h0] at this
    refine Set.mem_biUnion (x := σ) ⟨hσ, a, fun x hx => ha x (Finset.mem_filter.mp hx).2⟩ ?_
    have hsum : kappa p = ∑ x ∈ σ, p x • vtx x := by
      rw [kappa_eq_sum]
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx => ?_).symm
      have : p x = 0 := by simpa [σ] using hx
      simp [this]
    rw [hsum]
    refine (convex_convexHull ℝ _).sum_mem (fun x _ => hp.1 x) ?_
      (fun x hx => subset_convexHull ℝ _ (Set.mem_image_of_mem _ hx))
    rw [← hp.2]
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
    simpa [σ] using hx
  · intro y hy
    obtain ⟨σ, ⟨hne, a, ha⟩, hy⟩ := Set.mem_iUnion₂.mp hy
    rw [← Finset.coe_image, Finset.mem_convexHull'] at hy
    obtain ⟨w, hw0, hw1, rfl⟩ := hy
    let p : Label J → ℝ := fun x => if x ∈ σ then w (vtx x) else 0
    have hinj : Set.InjOn vtx (σ : Set (Label J)) := vtx_injective.injOn
    have hs : ∑ x, p x = 1 := by
      rw [← hw1, Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
      simp [p, Finset.sum_ite_mem]
    refine ⟨p, ⟨⟨fun x => ?_, hs⟩, a, fun x hx => ?_⟩, ?_⟩
    · by_cases hx : x ∈ σ
      · simpa [p, hx] using hw0 _ (Finset.mem_image_of_mem _ hx)
      · simp [p, hx]
    · by_cases h : x ∈ σ
      · exact ha x h
      · simp [p, h] at hx
    · rw [kappa_eq_sum, Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
      simp [p, ite_smul, Finset.sum_ite_mem]

/-- `ind^lin(S(A)) ≤ d`: a linear map `ℝ^J → ℝ^{d+1}` that does not vanish on `|S(A)|`. -/
def LinIndexLE (A : I → J → ℝ) (d : ℕ) : Prop :=
  ∃ g : (J → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)), ∀ p ∈ Sign.points A, g (kappa p) ≠ 0

/-- The linear index `ind^lin(S(A))`: the least `d` with `LinIndexLE A d`. -/
def linIndex (A : I → J → ℝ) : ℕ := sInf {d | LinIndexLE A d}

/-! ### Gap Hamming Distance -/

/-- `GHD_k^n(x, y)`: `1` if `d_H(x, y) ≤ k`, `-1` if `d_H(x, y) ≥ n - k`, a star otherwise. -/
def ghd (n k : ℕ) (x y : Fin n → Bool) : ℝ :=
  if hammingDist x y ≤ k then 1 else if n - k ≤ hammingDist x y then -1 else 0

end SignRank
