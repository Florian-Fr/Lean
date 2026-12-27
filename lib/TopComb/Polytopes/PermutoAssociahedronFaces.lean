module

public import TopComb.Polytopes.PermutoAssociahedron
public import TopComb.Polytopes.Facets

/-!
# The faces of the permuto-associahedron

* `TopComb.Polytopes.permutoFace A`: the face of a partially bracketed ordered partition `A`: the
  inequalities of the ordered partitions `φ` above `A` are equalities. It is the convex hull of the
  points of the completely bracketed permutations below `A` (`permutoFace_eq_convexHull`).
* `TopComb.Polytopes.permutoAssociahedronFaceOrderIso`: **the face lattice of the
  permuto-associahedron is the poset of the partially bracketed ordered partitions, with a least
  element added.**
* `TopComb.Polytopes.mem_permutoAssociahedron_iff`: **the description by one equation and by one
  inequality for each ordered partition with at least two blocks.**
* `TopComb.Polytopes.isFacet_permutoAssociahedron_iff`: each of the inequalities defines a facet,
  and all facets are of this form.
* `TopComb.Polytopes.affineDim_permutoAssociahedron`: the dimension is `n - 1`.
* `TopComb.Polytopes.affineDim_permutoFace`: the face of an ordered partition with at least two
  blocks and with `b` pairs of brackets has the dimension `n - 2 - b`.
* `TopComb.Polytopes.bijOn_permutedTreeVector`,
  `TopComb.Polytopes.ncard_extremePoints_permutoAssociahedron`: the vertices are the points of the
  completely bracketed permutations; their number is `n!` times the Catalan number `C_(n - 1)`.

## References

* V. Reiner, G. M. Ziegler, *Coxeter-associahedra*, Mathematika 41 (1994).
* G. M. Ziegler, *Lectures on Polytopes*, Definition 9.13 and Theorem 9.15.
-/

@[expose] public section

namespace TopComb.Polytopes

open Finset Convex OrderedPartition BracketedPartition

variable {n : ℕ}

/-- The face of a bracketed partition `A`: the points of the polytope at which the inequalities of
the ordered partitions above `A` are equalities. -/
def permutoFace (A : BracketedPartition n) : Set (Fin n → ℝ) :=
  {x ∈ permutoAssociahedron n | ∀ φ : OrderedPartition n, φ.IsProper → A ≤ ofPartition φ →
    partitionForm φ x = partitionBound φ}

theorem permutoFace_subset (A : BracketedPartition n) : permutoFace A ⊆ permutoAssociahedron n :=
  fun _ hx => hx.1

theorem permutoFace_mono {A B : BracketedPartition n} (h : A ≤ B) :
    permutoFace A ⊆ permutoFace B := fun _ hx => ⟨hx.1, fun φ h1 h2 => hx.2 φ h1 (h.trans h2)⟩

/-- **The vertices of the face of `A`** are the points of the completely bracketed permutations
below `A`. -/
theorem permutedTreeVector_mem_permutoFace_iff (hn : 2 ≤ n) {A : BracketedPartition n}
    {σ : Equiv.Perm (Fin n)} {t : BinaryTree Unit} (ht : t.numNodes + 1 = n) :
    permutedTreeVector σ t ∈ permutoFace A ↔ bracketedPermutation σ t ht ≤ A := by
  rw [le_iff_forall_partition]
  exact ⟨fun h φ h1 h2 => (partitionForm_eq_partitionBound_iff hn φ σ ht).1 (h.2 φ h1 h2),
    fun h => ⟨permutedTreeVector_mem σ ht, fun φ h1 h2 =>
      (partitionForm_eq_partitionBound_iff hn φ σ ht).2 (h φ h1 h2)⟩⟩

theorem permutoFace_nonempty (hn : 2 ≤ n) (A : BracketedPartition n) :
    (permutoFace A).Nonempty := by
  obtain ⟨σ, t, ht, h⟩ := exists_bracketedPermutation_le (by omega) A
  exact ⟨_, (permutedTreeVector_mem_permutoFace_iff hn ht).2 h⟩

theorem permutoFace_top : permutoFace (⊤ : BracketedPartition n) = permutoAssociahedron n := by
  refine Set.Subset.antisymm (permutoFace_subset _) fun x hx => ⟨hx, fun φ h1 h2 => ?_⟩
  exact (eq_top_iff_partition.1 (top_le_iff.1 h2) h1).elim

theorem isFace_permutoFace (hn : 2 ≤ n) (A : BracketedPartition n) :
    IsFace (permutoAssociahedron n) (permutoFace A) := by
  classical
  let N : Finset (OrderedPartition n) :=
    (Set.toFinite {φ : OrderedPartition n | φ.IsProper ∧ A ≤ ofPartition φ}).toFinset
  have hN : permutoFace A =
      tightFace (permutoAssociahedron n) partitionForm partitionBound N := by
    ext x
    refine and_congr_right fun _ => ?_
    simp [N]
  intro _
  refine ⟨(-∑ φ ∈ N, partitionForm φ).toContinuousLinearMap, ?_⟩
  rw [hN]
  refine (maximizers_eq_tightFace (fun φ x hx => partitionBound_le_of_mem hn φ hx)
    (hN ▸ permutoFace_nonempty hn A) (l := -∑ φ ∈ N, partitionForm φ) (μ := 1) (c := 0)
    (fun _ _ => one_pos) fun x _ => ?_).symm
  simp

theorem permutoFace_subset_iff (hn : 2 ≤ n) {A B : BracketedPartition n} :
    permutoFace A ⊆ permutoFace B ↔ A ≤ B :=
  ⟨fun h => le_of_forall_bracketedPermutation (by omega) fun _ _ ht hA =>
    (permutedTreeVector_mem_permutoFace_iff hn ht).1
      (h ((permutedTreeVector_mem_permutoFace_iff hn ht).2 hA)), permutoFace_mono⟩

theorem permutoFace_injective (hn : 2 ≤ n) : Function.Injective (permutoFace (n := n)) :=
  fun _ _ h => le_antisymm ((permutoFace_subset_iff hn).1 h.le) ((permutoFace_subset_iff hn).1 h.ge)

/-- A face of the polytope is the convex hull of the points of completely bracketed permutations. -/
theorem eq_convexHull_of_isFace {F : Set (Fin n → ℝ)} (hF : IsFace (permutoAssociahedron n) F) :
    F = convexHull ℝ {v ∈ F | ∃ (σ : Equiv.Perm (Fin n)) (t : BinaryTree Unit),
      t.numNodes + 1 = n ∧ permutedTreeVector σ t = v} := by
  refine Set.Subset.antisymm ?_ (convexHull_min (fun _ h => h.1)
    ((isPolytope_permutoAssociahedron n).of_isFace hF).convex)
  conv_lhs => rw [hF.eq_convexHull_extremePoints (isPolytope_permutoAssociahedron n)]
  exact convexHull_mono fun v hv => ⟨hv.2, extremePoints_convexHull_subset hv.1⟩

/-- **The face of `A` is the convex hull of the points of the completely bracketed permutations
below `A`.** -/
theorem permutoFace_eq_convexHull (hn : 2 ≤ n) (A : BracketedPartition n) :
    permutoFace A = convexHull ℝ {v | ∃ (σ : Equiv.Perm (Fin n)) (t : BinaryTree Unit)
      (ht : t.numNodes + 1 = n), bracketedPermutation σ t ht ≤ A ∧ permutedTreeVector σ t = v} := by
  conv_lhs => rw [eq_convexHull_of_isFace (isFace_permutoFace hn A)]
  congr 1
  ext v
  constructor
  · rintro ⟨h, σ, t, ht, rfl⟩
    exact ⟨σ, t, ht, (permutedTreeVector_mem_permutoFace_iff hn ht).1 h, rfl⟩
  · rintro ⟨σ, t, ht, h, rfl⟩
    exact ⟨(permutedTreeVector_mem_permutoFace_iff hn ht).2 h, σ, t, ht, rfl⟩

/-! ### All faces -/

/-- Every functional is a multiple of the sum of the coordinates minus a positive combination of the
functionals of a chain of ordered partitions, and there is a bracketed partition with the same
completely bracketed permutations below it as below the chain. -/
theorem exists_partitionForm_decomposition (l : (Fin n → ℝ) →ₗ[ℝ] ℝ) :
    ∃ (Φ : Finset (OrderedPartition n)) (μ : OrderedPartition n → ℝ) (a : ℝ)
      (A : BracketedPartition n),
      (∀ φ ∈ Φ, φ.IsProper ∧ A ≤ ofPartition φ ∧ 0 < μ φ) ∧
      (∀ B, (∀ φ ∈ Φ, B ≤ ofPartition φ) → B ≤ A) ∧
      ∀ x, l x = a * ∑ k, x k - ∑ φ ∈ Φ, μ φ * partitionForm φ x := by
  obtain ⟨Φ, μ, a, h1, h2, h3, h4⟩ := exists_chain_letterWeight fun k => -l (Pi.single k 1)
  set r := levelPartition fun k => -l (Pi.single k 1) with hr
  refine ⟨Φ, μ, -a, ofChain r Φ (fun φ hφ => (h1 φ hφ).2.1) h2,
    fun φ hφ => ⟨(h1 φ hφ).1, ofChain_le hφ, (h1 φ hφ).2.2⟩, fun B hB => ?_, fun x => ?_⟩
  · refine le_ofChain ?_ hB
    by_cases hp : r.IsProper
    · exact hB r (h3 hp)
    · rw [eq_top_iff_partition.2 (show ¬(ofPartition r).partition.IsProper from hp)]
      exact le_top
  · have h5 : l x = ∑ k, x k * l (Pi.single k 1) := by
      conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
    have h6 : ∑ φ ∈ Φ, μ φ * partitionForm φ x =
        ∑ k, (∑ φ ∈ Φ, μ φ * letterWeight φ k) * x k := by
      simp_rw [partitionForm_apply, mul_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun k _ => sum_congr rfl fun φ _ => by ring
    rw [h5, h6, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    have := h4 k
    linear_combination (-x k) * this

/-- **Every nonempty face is the face of a bracketed partition.** -/
theorem exists_permutoFace_eq (hn : 2 ≤ n) {F : Set (Fin n → ℝ)}
    (hF : IsFace (permutoAssociahedron n) F) (hne : F.Nonempty) : ∃ A, permutoFace A = F := by
  obtain ⟨l, hl⟩ := hF hne
  obtain ⟨Φ, μ, a, A, h1, h2, h3⟩ := exists_partitionForm_decomposition l.toLinearMap
  have hsub : permutoFace A ⊆ tightFace (permutoAssociahedron n) partitionForm partitionBound Φ :=
    fun x hx => ⟨hx.1, fun φ hφ => hx.2 φ (h1 φ hφ).1 (h1 φ hφ).2.1⟩
  have h4 := maximizers_eq_tightFace (fun φ x hx => partitionBound_le_of_mem hn φ hx)
    ((permutoFace_nonempty hn A).mono hsub) (l := l.toLinearMap) (μ := μ)
    (c := a * (((n : ℝ) ^ 4 - n ^ 2) / 4)) (fun φ hφ => (h1 φ hφ).2.2) fun x hx => by
      rw [h3, sum_eq_of_mem_permutoAssociahedron hn hx]
  have h5 : F = tightFace (permutoAssociahedron n) partitionForm partitionBound Φ := hl.trans h4
  refine ⟨A, (hsub.trans h5.ge).antisymm ?_⟩
  rw [eq_convexHull_of_isFace hF]
  refine convexHull_min ?_ ((isPolytope_permutoAssociahedron n).of_isFace
    (isFace_permutoFace hn A)).convex
  rintro _ ⟨hv, σ, t, ht, rfl⟩
  rw [h5] at hv
  exact (permutedTreeVector_mem_permutoFace_iff hn ht).2 (h2 _ fun φ hφ =>
    (partitionForm_eq_partitionBound_iff hn φ σ ht).1 (hv.2 φ hφ))

/-- The face of a bracketed partition, and the empty face for the added least element. -/
noncomputable def permutoFaceMap (hn : 2 ≤ n) :
    WithBot (BracketedPartition n) → FaceLattice (permutoAssociahedron n)
  | ⊥ => ⊥
  | (A : BracketedPartition n) => ⟨permutoFace A, isFace_permutoFace hn A⟩

/-- **The face lattice of the permuto-associahedron** is the poset of the partially bracketed
ordered partitions of `n` letters, with a least element added. -/
noncomputable def permutoAssociahedronFaceOrderIso (hn : 2 ≤ n) :
    WithBot (BracketedPartition n) ≃o FaceLattice (permutoAssociahedron n) :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff (permutoFaceMap hn) (by
    intro A B
    cases A with
    | bot => exact iff_of_true (bot_le (α := FaceLattice (permutoAssociahedron n))) bot_le
    | coe A =>
      cases B with
      | bot =>
        refine iff_of_false (fun h => ?_) (by simp)
        obtain ⟨x, hx⟩ := permutoFace_nonempty hn A
        exact h hx
      | coe B => exact (permutoFace_subset_iff hn).trans WithBot.coe_le_coe.symm)) (by
    intro F
    rcases F.1.eq_empty_or_nonempty with h | h
    · exact ⟨⊥, Subtype.ext h.symm⟩
    · obtain ⟨A, hA⟩ := exists_permutoFace_eq hn F.2 h
      exact ⟨A, Subtype.ext hA⟩)

@[simp] theorem permutoAssociahedronFaceOrderIso_coe (hn : 2 ≤ n) (A : BracketedPartition n) :
    (permutoAssociahedronFaceOrderIso hn A).1 = permutoFace A := rfl

theorem permutoAssociahedronFaceOrderIso_bot (hn : 2 ≤ n) :
    (permutoAssociahedronFaceOrderIso hn ⊥).1 = ∅ := rfl

/-! ### Vertices -/

/-- The face of a completely bracketed permutation is a vertex. -/
theorem permutoFace_bracketedPermutation (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n))
    {t : BinaryTree Unit} (ht : t.numNodes + 1 = n) :
    permutoFace (bracketedPermutation σ t ht) = {permutedTreeVector σ t} := by
  rw [permutoFace_eq_convexHull hn, ← convexHull_singleton (𝕜 := ℝ) (permutedTreeVector σ t)]
  congr 1
  ext v
  constructor
  · rintro ⟨τ, s, hs, h, rfl⟩
    obtain ⟨rfl, rfl⟩ := bracketedPermutation_le_bracketedPermutation_iff.1 h
    rfl
  · rintro rfl
    exact ⟨σ, t, ht, le_rfl, rfl⟩

/-- **The vertices** are the points of the completely bracketed permutations, and different
completely bracketed permutations have different points. -/
theorem bijOn_permutedTreeVector (hn : 2 ≤ n) :
    Set.BijOn (fun x : Equiv.Perm (Fin n) × BinaryTree Unit => permutedTreeVector x.1 x.2)
      {x | x.2.numNodes + 1 = n} ((permutoAssociahedron n).extremePoints ℝ) := by
  refine ⟨fun x hx => ?_, fun x hx y hy h => ?_, fun v hv => ?_⟩
  · rw [← isFace_singleton_iff (isPolytope_permutoAssociahedron n),
      ← permutoFace_bracketedPermutation hn x.1 hx]
    exact isFace_permutoFace hn _
  · have h1 := permutoFace_bracketedPermutation hn x.1 hx
    have h2 := permutoFace_bracketedPermutation hn y.1 hy
    simp only at h
    rw [h, ← h2] at h1
    obtain ⟨h3, h4⟩ := bracketedPermutation_le_bracketedPermutation_iff.1
      (permutoFace_injective hn h1).le
    exact Prod.ext h3 h4
  · obtain ⟨σ, t, ht, h⟩ := extremePoints_convexHull_subset hv
    exact ⟨(σ, t), ht, h⟩

/-- **The number of the vertices** is `n!` times the Catalan number `C_(n - 1)`. -/
theorem ncard_extremePoints_permutoAssociahedron (hn : 2 ≤ n) :
    ((permutoAssociahedron n).extremePoints ℝ).ncard = n.factorial * catalan (n - 1) := by
  have h : {x : Equiv.Perm (Fin n) × BinaryTree Unit | x.2.numNodes + 1 = n} =
      ((univ ×ˢ BinaryTree.treesOfNumNodesEq (n - 1) :
        Finset (Equiv.Perm (Fin n) × BinaryTree Unit)) : Set _) := by
    ext x
    simp only [Set.mem_ofPred_eq, coe_product, coe_univ, Set.mem_prod, Set.mem_univ, true_and,
      mem_coe, BinaryTree.mem_treesOfNumNodesEq]
    omega
  rw [← (bijOn_permutedTreeVector hn).image_eq, (bijOn_permutedTreeVector hn).injOn.ncard_image, h,
    Set.ncard_coe_finset,
    card_product, card_univ, Fintype.card_perm, Fintype.card_fin,
    BinaryTree.treesOfNumNodesEq_card_eq_catalan]

/-! ### Dimensions and facets -/

private theorem affineDim_permutoFace_of_covBy (hn : 2 ≤ n) {A B : BracketedPartition n}
    (h : A ⋖ B) : affineDim (permutoFace B) = affineDim (permutoFace A) + 1 := by
  have h1 := faceRank_covBy (isPolytope_permutoAssociahedron n)
    ((apply_covBy_apply_iff (permutoAssociahedronFaceOrderIso hn)).2 (WithBot.coe_covBy_coe.2 h))
  rw [permutoAssociahedronFaceOrderIso_coe, permutoAssociahedronFaceOrderIso_coe,
    faceRank_of_nonempty (permutoFace_nonempty hn A),
    faceRank_of_nonempty (permutoFace_nonempty hn B)] at h1
  omega

private theorem affineDim_permutoFace_add (hn : 2 ≤ n) {A : BracketedPartition n}
    (hA : A.partition.IsProper) :
    affineDim (permutoFace A) + A.brackets.card + 1 = affineDim (permutoAssociahedron n) := by
  induction hm : A.brackets.card generalizing A with
  | zero =>
    have h := affineDim_permutoFace_of_covBy hn
      (covBy_top_iff.2 (BracketedPartition.isCoatom_iff.2 ⟨hA, card_eq_zero.1 hm⟩))
    rw [permutoFace_top] at h
    omega
  | succ m ih =>
    obtain ⟨S, hS⟩ := card_pos.1 (by omega : 0 < A.brackets.card)
    have h1 := affineDim_permutoFace_of_covBy hn (covBy_eraseBracket hS)
    have h2 := ih (A := A.eraseBracket S) hA (by
      change (A.brackets.erase S).card = m
      rw [card_erase_of_mem hS]
      omega)
    omega

/-- **The dimension of the permuto-associahedron** in `ℝ ^ n` is `n - 1`. -/
theorem affineDim_permutoAssociahedron (hn : 2 ≤ n) :
    affineDim (permutoAssociahedron n) = n - 1 := by
  obtain ⟨σ, t, ht, -⟩ := exists_bracketedPermutation_le (n := n) (by omega) ⊤
  have hp : (bracketedPermutation σ t ht).partition.IsProper := by
    refine ⟨σ ⟨1, by omega⟩, σ ⟨0, by omega⟩, ?_⟩
    change ¬(ofPerm σ).1 _ _
    rw [ofPerm_rel, σ.symm_apply_apply, σ.symm_apply_apply, Fin.le_def]
    simp
  have h := affineDim_permutoFace_add hn hp
  rw [permutoFace_bracketedPermutation hn, affineDim_singleton,
    card_brackets_bracketedPermutation hn] at h
  omega

/-- **The dimension of the face** of an ordered partition with at least two blocks and with `b`
pairs of brackets is `n - 2 - b`. -/
theorem affineDim_permutoFace (hn : 2 ≤ n) {A : BracketedPartition n}
    (hA : A.partition.IsProper) : affineDim (permutoFace A) + A.brackets.card + 2 = n := by
  have h := affineDim_permutoFace_add hn hA
  rw [affineDim_permutoAssociahedron hn] at h
  omega

/-- The face of an ordered partition without brackets is given by one inequality. -/
theorem permutoFace_ofPartition {φ : OrderedPartition n} (hφ : φ.IsProper) :
    permutoFace (ofPartition φ) =
      {x ∈ permutoAssociahedron n | partitionForm φ x = partitionBound φ} := by
  refine Set.Subset.antisymm (fun x hx => ⟨hx.1, hx.2 φ hφ le_rfl⟩) fun x hx =>
    ⟨hx.1, fun ψ hψ hle => ?_⟩
  rcases (isCoatom_ofPartition_iff.2 hφ).le_iff.1 hle with h | h
  · exact (eq_top_iff_partition.1 h hψ).elim
  · rw [ofPartition_injective h]
    exact hx.2

/-- **The facets** are the faces of the ordered partitions with at least two blocks, each given by
equality in one inequality. -/
theorem isFacet_permutoAssociahedron_iff (hn : 2 ≤ n) {F : Set (Fin n → ℝ)} :
    IsFacet (permutoAssociahedron n) F ↔ ∃ φ : OrderedPartition n, φ.IsProper ∧
      F = {x ∈ permutoAssociahedron n | partitionForm φ x = partitionBound φ} := by
  have hd := affineDim_permutoAssociahedron hn
  constructor
  · rintro ⟨hF, hne, hneq, hdim⟩
    obtain ⟨A, rfl⟩ := exists_permutoFace_eq hn hF hne
    have hA : A.partition.IsProper := by
      by_contra h
      rw [eq_top_iff_partition.2 h, permutoFace_top] at hneq
      exact hneq rfl
    have h := affineDim_permutoFace hn hA
    have h1 : A = ofPartition A.partition :=
      BracketedPartition.ext rfl (card_eq_zero.1 (by omega))
    refine ⟨A.partition, hA, ?_⟩
    rw [← permutoFace_ofPartition hA, ← h1]
  · rintro ⟨φ, hφ, rfl⟩
    rw [← permutoFace_ofPartition hφ]
    have h := affineDim_permutoFace hn (A := ofPartition φ) hφ
    rw [brackets_ofPartition, card_empty] at h
    refine ⟨isFace_permutoFace hn _, permutoFace_nonempty hn _, fun h1 => ?_, by omega⟩
    rw [h1] at h
    omega

/-- **The linear description of the permuto-associahedron**: one equation, and one inequality for
each ordered partition with at least two blocks. -/
theorem mem_permutoAssociahedron_iff (hn : 2 ≤ n) {x : Fin n → ℝ} :
    x ∈ permutoAssociahedron n ↔ ∑ k, x k = ((n : ℝ) ^ 4 - n ^ 2) / 4 ∧
      ∀ φ : OrderedPartition n, φ.IsProper → partitionBound φ ≤ partitionForm φ x := by
  refine ⟨fun hx => ⟨sum_eq_of_mem_permutoAssociahedron hn hx, fun φ _ =>
    partitionBound_le_of_mem hn φ hx⟩, fun ⟨h1, h2⟩ => ?_⟩
  by_contra hx
  have hP := isPolytope_permutoAssociahedron n
  obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point hP.convex hP.isCompact.isClosed hx
  obtain ⟨Φ, μ, a, A, h3, -, h4⟩ := exists_partitionForm_decomposition f.toLinearMap
  obtain ⟨v, hv⟩ := permutoFace_nonempty hn A
  have h5 : f x ≤ f v := by
    refine (h4 x).trans_le (le_of_le_of_eq ?_ (h4 v).symm)
    rw [h1, sum_eq_of_mem_permutoAssociahedron hn hv.1]
    refine sub_le_sub_left (sum_le_sum fun φ hφ => ?_) _
    rw [hv.2 φ (h3 φ hφ).1 (h3 φ hφ).2.1]
    exact mul_le_mul_of_nonneg_left (h2 φ (h3 φ hφ).1) (h3 φ hφ).2.2.le
  linarith [hf v hv.1]

/-- The affine hull is a hyperplane. -/
theorem mem_affineSpan_permutoAssociahedron_iff (hn : 2 ≤ n) {x : Fin n → ℝ} :
    x ∈ affineSpan ℝ (permutoAssociahedron n) ↔ ∑ k, x k = ((n : ℝ) ^ 4 - n ^ 2) / 4 := by
  let l : Module.Dual ℝ (Fin n → ℝ) := ∑ k, LinearMap.proj k
  have hl (y : Fin n → ℝ) : l y = ∑ k, y k := by simp [l]
  have hl0 : l ≠ 0 := fun h => by
    have := hl (Pi.single ⟨0, by omega⟩ 1)
    rw [h] at this
    simp at this
  obtain ⟨v, hv⟩ := permutoFace_nonempty hn (⊤ : BracketedPartition n)
  have hv := hv.1
  have hvs := sum_eq_of_mem_permutoAssociahedron hn hv
  have h1 : vectorSpan ℝ (permutoAssociahedron n) = LinearMap.ker l := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨y, hy, z, hz, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      change l (y - z) = 0
      rw [map_sub, hl, hl,
        sum_eq_of_mem_permutoAssociahedron hn hy, sum_eq_of_mem_permutoAssociahedron hn hz,
        sub_self]
    · have h2 := Module.Dual.finrank_ker_add_one_of_ne_zero hl0
      rw [Module.finrank_fin_fun] at h2
      have h3 : Module.finrank ℝ (vectorSpan ℝ (permutoAssociahedron n)) = n - 1 :=
        affineDim_permutoAssociahedron hn
      omega
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem (subset_affineSpan ℝ _ hv),
    direction_affineSpan, h1, LinearMap.mem_ker, vsub_eq_sub, map_sub, hl, hl, hvs, sub_eq_zero]

end TopComb.Polytopes
