module

public import TopComb.Laplacian.MatrixTree

/-!
# Critical groups of simplicial complexes

Let `S` be a finite simplicial complex. The critical group `K_i(S)` in dimension `i` is the quotient
of the group of the integral `i`-cycles by the image of the Laplacian `L = ∂ ∂*` on the integral
`i`-chains, where `∂*` is the transpose of the boundary map from the chains in dimension `i + 1`.
For a connected graph and `i = 0` this is the critical group of the graph, also called its sandpile
group.

Let `U` be a set of `i`-dimensional faces that supports no nonzero cycle and such that every
boundary of an `i`-chain is the boundary of a chain on `U`. For example `U` can be a spanning tree
in dimension `i` whose complex has no reduced integral homology in degree `i - 1`. Then `K_i(S)` is
the cokernel of the reduced Laplacian, which arises from the matrix of `L` by deleting the rows and
columns for the elements of `U`.

As in `TopComb.Laplacian.MatrixTree`, dimensions are counted by the number of vertices: a face of
dimension `i` has `i + 1` vertices, and `criticalGroup S m` is the critical group in dimension
`m - 1`.

## Main results

* `TopComb.Laplacian.criticalGroup`: the definition.
* `TopComb.Laplacian.nonempty_criticalGroup_equiv`: **critical groups as cokernels of reduced
  Laplacians**, for a spanning tree in dimension at least one.
* `TopComb.Laplacian.nonempty_criticalGroup_one_equiv`: the same for a vertex, the spanning tree in
  dimension zero.

## References

* A. M. Duval, C. J. Klivans, J. L. Martin, *Critical groups of simplicial complexes*,
  arXiv:1101.3981.
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace TopComb.Laplacian

open SetChain

variable {α : Type*} [LinearOrder α] [Fintype α] {S : Set (Finset α)}

/-- The coboundary map `∂*` on the integral chains: the transpose of the boundary map from the
chains on the faces of `S` with `m + 1` vertices. -/
def coboundary (S : Set (Finset α)) (m : ℕ) : (Finset α →₀ ℤ) →ₗ[ℤ] (Finset α →₀ ℤ) :=
  ∑ t ∈ facesFin S (m + 1), (LinearMap.toSpanSingleton ℤ _ (Finsupp.single t 1)).comp
    (∑ s, bdFace ℤ t s • Finsupp.lapply s)

/-- The Laplacian `∂ ∂*` on the integral chains. -/
def chainLaplacian (S : Set (Finset α)) (m : ℕ) : (Finset α →₀ ℤ) →ₗ[ℤ] (Finset α →₀ ℤ) :=
  (bd ℤ).comp (coboundary S m)

/-- The group of the integral cycles on the faces of `S` with `m` vertices. -/
def cycleGroup (S : Set (Finset α)) (m : ℕ) : Submodule ℤ (Finset α →₀ ℤ) :=
  Finsupp.supported ℤ ℤ (faces S m) ⊓ LinearMap.ker (bd ℤ)

/-- The image of the Laplacian on the integral chains on the faces of `S` with `m` vertices. -/
def laplacianImage (S : Set (Finset α)) (m : ℕ) : Submodule ℤ (Finset α →₀ ℤ) :=
  (Finsupp.supported ℤ ℤ (faces S m)).map (chainLaplacian S m)

/-- **The critical group** of the finite complex `S` on the faces with `m` vertices, that is, in
dimension `m - 1`: the quotient of the group of the integral cycles by the image of the
Laplacian. -/
abbrev criticalGroup (S : Set (Finset α)) (m : ℕ) : Type _ :=
  ↥(cycleGroup S m) ⧸ (laplacianImage S m).submoduleOf (cycleGroup S m)

/-! ### The Laplacian on chains -/

theorem coboundary_apply (a : Finset α →₀ ℤ) (m : ℕ) (t : Finset α) :
    coboundary S m a t = if t ∈ facesFin S (m + 1) then ∑ s, bdFace ℤ t s * a s else 0 := by
  classical
  simp only [coboundary, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
    LinearMap.smul_apply, Finsupp.lapply_apply, smul_eq_mul, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, Finsupp.single_apply]
  simp

theorem coboundary_mem_supported (a : Finset α →₀ ℤ) (m : ℕ) :
    coboundary S m a ∈ Finsupp.supported ℤ ℤ (faces S (m + 1)) := by
  refine (supp_iff ℤ).2 fun t ht => ?_
  rw [coboundary_apply] at ht
  exact mem_facesFin.1 (by_contra fun h => ht (ite_eq_right h))

/-- The boundary of a chain on the faces with `m + 1` vertices, evaluated on a set. -/
theorem bd_apply_eq_sum {c : Finset α →₀ ℤ} {m : ℕ}
    (hc : c ∈ Finsupp.supported ℤ ℤ (faces S (m + 1))) (s : Finset α) :
    bd ℤ c s = ∑ t ∈ facesFin S (m + 1), c t * bdFace ℤ t s := by
  rw [bd_eq_sum fun t ht => mem_facesFin.2 ((supp_iff ℤ).1 hc t ht), Finsupp.finsetSum_apply]
  rfl

theorem chainLaplacian_apply (a : Finset α →₀ ℤ) (m : ℕ) (s : Finset α) :
    chainLaplacian S m a s =
      ∑ t ∈ facesFin S (m + 1), (∑ s', bdFace ℤ t s' * a s') * bdFace ℤ t s := by
  rw [chainLaplacian, LinearMap.comp_apply, bd_apply_eq_sum (coboundary_mem_supported a m)]
  exact Finset.sum_congr rfl fun t ht => by rw [coboundary_apply, ite_eq_left ht]

omit [Fintype α] in
theorem bdFace_mem_cycleGroup (hS : IsLowerSet S) {m : ℕ} {t : Finset α}
    (ht : t ∈ faces S (m + 1)) : bdFace ℤ t ∈ cycleGroup S m := by
  refine ⟨?_, bd_bdFace ℤ t⟩
  rw [← bd_single_one]
  exact supp_bd ℤ (fun s hs t ht => hS ht hs) (Finsupp.single_mem_supported ℤ 1 ht)

theorem chainLaplacian_mem_cycleGroup (hS : IsLowerSet S) (a : Finset α →₀ ℤ) (m : ℕ) :
    chainLaplacian S m a ∈ cycleGroup S m :=
  ⟨supp_bd ℤ (fun _ hs _ ht => hS ht hs) (coboundary_mem_supported a m), bd_bd ℤ _⟩

theorem laplacianImage_le (hS : IsLowerSet S) (m : ℕ) : laplacianImage S m ≤ cycleGroup S m := by
  rintro _ ⟨a, -, rfl⟩
  exact chainLaplacian_mem_cycleGroup hS a m

/-! ### The cokernel of the reduced Laplacian -/

variable {k : ℕ} {U : Finset (Finset α)}

/-- The coordinates of a cycle on the faces that are not in `U`. -/
def cycleCoordinates (S : Set (Finset α)) (k : ℕ) (U : Finset (Finset α)) :
    ↥(cycleGroup S (k + 1)) →ₗ[ℤ] (↥(facesFin S (k + 1) \ U) → ℤ) :=
  (LinearMap.pi fun s : ↥(facesFin S (k + 1) \ U) => Finsupp.lapply (s : Finset α)).comp
    (cycleGroup S (k + 1)).subtype

/-- If every boundary is the boundary of a chain on `U`, and there are no nonzero cycles on `U`,
then the coordinates outside of `U` give an isomorphism of the group of the cycles with the group of
integral functions on the faces that are not in `U`. -/
theorem bijective_cycleGroup_coordinates (hU : ∀ u ∈ U, u ∈ faces S (k + 1))
    (hU0 : ∀ z : Finset α →₀ ℤ, (∀ s, z s ≠ 0 → s ∈ U) → bd ℤ z = 0 → z = 0)
    (hc : relTorsion S U k = 1) : Function.Bijective (cycleCoordinates S k U) := by
  classical
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    refine Subtype.ext (hU0 z (fun s hs => ?_) z.2.2)
    by_contra hsU
    exact hs (congrFun hz ⟨s, mem_sdiff.2 ⟨mem_facesFin.2 ((supp_iff ℤ).1 z.2.1 s hs), hsU⟩⟩)
  · intro f
    let c : Finset α →₀ ℤ := ∑ s : ↥(facesFin S (k + 1) \ U), Finsupp.single (s : Finset α) (f s)
    have hcS : c ∈ Finsupp.supported ℤ ℤ (faces S (k + 1)) := Submodule.sum_mem _ fun s _ =>
      Finsupp.single_mem_supported ℤ _ (mem_facesFin.1 (mem_sdiff.1 s.2).1)
    have hle := AddSubgroup.relIndex_eq_one.1 hc
    obtain ⟨u, hu, hub⟩ := hle ⟨c, hcS, rfl⟩
    have huU : ∀ s, u s ≠ 0 → s ∈ U := fun s hs =>
      (Finsupp.mem_supported ℤ u).1 hu (Finsupp.mem_support_iff.2 hs)
    have huS : u ∈ Finsupp.supported ℤ ℤ (faces S (k + 1)) :=
      (supp_iff ℤ).2 fun s hs => hU s (huU s hs)
    refine ⟨⟨c - u, Submodule.sub_mem _ hcS huS, ?_⟩, ?_⟩
    · change bd ℤ (c - u) = 0
      rw [map_sub, sub_eq_zero]
      exact hub.symm
    · funext s
      change c s - u s = f s
      have h1 : u s = 0 := by_contra fun h => (mem_sdiff.1 s.2).2 (huU s h)
      rw [h1, sub_zero]
      simp only [c, Finsupp.finsetSum_apply, Finsupp.single_apply]
      rw [Finset.sum_eq_single s]
      · simp
      · exact fun s' _ h => ite_eq_right fun h' => h (Subtype.ext h')
      · exact fun h => (h (mem_univ s)).elim

/-- The coordinates of the Laplacian of a chain `a` outside of `U` are given by the reduced
Laplacian if `a` and a function `θ` have the same pairing with the boundaries of the faces. -/
theorem chainLaplacian_apply_eq_mulVec {a : Finset α →₀ ℤ}
    {θ : ↥(facesFin S (k + 1) \ U) → ℤ}
    (h : ∀ t ∈ facesFin S (k + 2), ∑ s, bdFace ℤ t s * a s = ∑ s, bdFace ℤ t s.1 * θ s)
    (s : ↥(facesFin S (k + 1) \ U)) :
    chainLaplacian S (k + 1) a s = (reducedLaplacian ℤ S U k 1 *ᵥ θ) s := by
  rw [chainLaplacian_apply]
  change _ = ∑ s' : ↥(facesFin S (k + 1) \ U), (∑ t ∈ facesFin S (k + 2),
    1 * (bdFace ℤ t s.1 * bdFace ℤ t s'.1)) * θ s'
  simp_rw [Finset.sum_mul _ _ (θ _)]
  rw [Finset.sum_comm (s := univ)]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [h t ht, Finset.sum_mul]
  exact Finset.sum_congr rfl fun s' _ => by ring

/-- **The critical group is the cokernel of the reduced Laplacian** (A. M. Duval, C. J. Klivans and
J. L. Martin). Let `U` be a set of faces with `k + 1` vertices that supports no nonzero cycle, such
that every boundary of a chain on these faces is the boundary of a chain on `U`. Then the critical
group in dimension `k` is isomorphic to the cokernel of the reduced Laplacian for `U`. The
isomorphism is given by the coordinates outside of `U`. -/
theorem nonempty_criticalGroup_equiv_of_relTorsion_eq_one (hS : IsLowerSet S)
    (hU : ∀ u ∈ U, u ∈ faces S (k + 1))
    (hU0 : ∀ z : Finset α →₀ ℤ, (∀ s, z s ≠ 0 → s ∈ U) → bd ℤ z = 0 → z = 0)
    (hc : relTorsion S U k = 1) : Nonempty (criticalGroup S (k + 1) ≃ₗ[ℤ]
      (↥(facesFin S (k + 1) \ U) → ℤ) ⧸
        LinearMap.range (reducedLaplacian ℤ S U k 1).mulVecLin) := by
  classical
  let r : ↥(cycleGroup S (k + 1)) ≃ₗ[ℤ] (↥(facesFin S (k + 1) \ U) → ℤ) :=
    LinearEquiv.ofBijective (cycleCoordinates S k U) (bijective_cycleGroup_coordinates hU hU0 hc)
  have hr : ∀ (z : ↥(cycleGroup S (k + 1))) s, r z s = (z : Finset α →₀ ℤ) s := fun _ _ => rfl
  refine ⟨Submodule.Quotient.equiv _ _ r (le_antisymm ?_ ?_)⟩
  · rintro _ ⟨z, ⟨a, -, ha⟩, rfl⟩
    -- the pairing with `a` in the coordinates outside of `U`
    let p : ↥(cycleGroup S (k + 1)) →ₗ[ℤ] ℤ :=
      (∑ s, a s • (Finsupp.lapply s : (Finset α →₀ ℤ) →ₗ[ℤ] ℤ)).comp (cycleGroup S (k + 1)).subtype
    refine ⟨fun s => p (r.symm (Pi.single s 1)), funext fun s => ?_⟩
    change (reducedLaplacian ℤ S U k 1 *ᵥ _) s = r z s
    rw [hr, show (z : Finset α →₀ ℤ) = chainLaplacian S (k + 1) a from ha.symm]
    refine (chainLaplacian_apply_eq_mulVec (fun t ht => ?_) s).symm
    let y : ↥(cycleGroup S (k + 1)) := ⟨bdFace ℤ t, bdFace_mem_cycleGroup hS (mem_facesFin.1 ht)⟩
    have h1 : p y = ∑ s, bdFace ℤ t s * a s := by
      simp only [p, y, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, Finsupp.lapply_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun s _ => mul_comm _ _
    have h2 := LinearMap.pi_apply_eq_sum_univ (p.comp r.symm.toLinearMap) (r y)
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, r.symm_apply_apply, h1] at h2
    rw [h2]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [hr, smul_eq_mul, LinearMap.comp_apply, LinearEquiv.coe_coe]
    congr 4
    ext s''
    simp [Pi.single_apply, eq_comm]
  · rintro _ ⟨θ, rfl⟩
    let a : Finset α →₀ ℤ := ∑ s : ↥(facesFin S (k + 1) \ U), Finsupp.single (s : Finset α) (θ s)
    have haS : a ∈ Finsupp.supported ℤ ℤ (faces S (k + 1)) := Submodule.sum_mem _ fun s _ =>
      Finsupp.single_mem_supported ℤ _ (mem_facesFin.1 (mem_sdiff.1 s.2).1)
    refine ⟨⟨chainLaplacian S (k + 1) a, chainLaplacian_mem_cycleGroup hS a _⟩, ⟨a, haS, rfl⟩,
      funext fun s => ?_⟩
    change chainLaplacian S (k + 1) a s = (reducedLaplacian ℤ S U k 1 *ᵥ θ) s
    refine chainLaplacian_apply_eq_mulVec (fun t _ => ?_) s
    simp only [a, Finsupp.finsetSum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [Finset.sum_eq_single (s' : Finset α)]
    · rw [Finsupp.single_eq_same]
    · intro s'' _ h
      rw [Finsupp.single_apply, ite_eq_right h.symm, mul_zero]
    · exact fun h => (h (mem_univ _)).elim

omit [Fintype α] in
/-- If the reduced integral homology in degree `k` of the complex of a set `U` of faces with `k + 2`
vertices vanishes, then every boundary is the boundary of a chain on `U`. -/
theorem relTorsion_eq_one (hS : IsLowerSet S) (hU : ∀ u ∈ U, u ∈ S ∧ #u = k + 2)
    (h : Subsingleton (RedHom ℤ (skeletonWith S U k) k)) : relTorsion S U (k + 1) = 1 := by
  have h1 := relTorsion_mul_card hS hU
  rw [Nat.card_of_subsingleton (0 : RedHom ℤ (skeletonWith S U k) k)] at h1
  exact Nat.eq_one_of_mul_eq_one_right h1

/-- For a vertex `v` every boundary in degree `-1` is the boundary of a chain on `v`. -/
theorem relTorsion_singleton (S : Set (Finset α)) (v : α) : relTorsion S {{v}} 0 = 1 := by
  refine AddSubgroup.relIndex_eq_one.2 ?_
  have hpt : ∀ w : α, bdFace ℤ ({w} : Finset α) = Finsupp.single ∅ 1 := fun w => by
    rw [bdFace, Finset.sum_singleton]
    simp [sgn, pos, Finset.filter_singleton]
  rintro _ ⟨c, hc, rfl⟩
  have h1 : ∀ d : Finset α →₀ ℤ, d ∈ Finsupp.supported ℤ ℤ (faces S (0 + 1)) →
      ∃ n : ℤ, bd ℤ d = n • Finsupp.single ∅ 1 := fun d hd => by
    refine ⟨∑ t ∈ facesFin S (0 + 1), d t, ?_⟩
    rw [bd_eq_sum fun t ht => mem_facesFin.2 ((supp_iff ℤ).1 hd t ht), Finset.sum_smul]
    refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨w, rfl⟩ := card_eq_one.1 (mem_facesFin.1 ht).2
    rw [hpt]
  obtain ⟨n, hn⟩ := h1 c hc
  refine ⟨Finsupp.single {v} n, Finsupp.single_mem_supported ℤ _ (by simp), ?_⟩
  rw [hn, bd_single, hpt]

omit [Fintype α] in
/-- There are no nonzero cycles on a vertex. -/
theorem eq_zero_of_singleton {v : α} {z : Finset α →₀ ℤ}
    (hz : ∀ s, z s ≠ 0 → s ∈ ({{v}} : Finset (Finset α))) (hbd : bd ℤ z = 0) : z = 0 := by
  have h1 : z = Finsupp.single {v} (z {v}) := by
    ext s
    by_cases hs : s = {v}
    · rw [hs, Finsupp.single_eq_same]
    · rw [Finsupp.single_apply, ite_eq_right (Ne.symm hs)]
      exact by_contra fun h => hs (mem_singleton.1 (hz s h))
  rw [h1, bd_single] at hbd
  have h2 := DFunLike.congr_fun hbd ∅
  rw [bdFace, Finset.sum_singleton] at h2
  have h3 : z {v} = 0 := by simpa [sgn, pos, Finset.filter_singleton] using h2
  rw [h1, h3, Finsupp.single_zero]

/-- **Theorem 3.4 of arXiv:1101.3981** (A. M. Duval, C. J. Klivans and J. L. Martin). Let `U` be a
spanning tree of the finite complex `S` in dimension `k + 1` whose complex has no reduced integral
homology in degree `k`. Then the critical group of `S` in dimension `k + 1` is isomorphic to the
cokernel of the reduced Laplacian. -/
theorem nonempty_criticalGroup_equiv (hS : IsLowerSet S) (hU : IsSpanningTree S U k)
    (h : Subsingleton (RedHom ℤ (skeletonWith S U k) k)) : Nonempty (criticalGroup S (k + 2) ≃ₗ[ℤ]
      (↥(facesFin S (k + 2) \ U) → ℤ) ⧸
        LinearMap.range (reducedLaplacian ℤ S U (k + 1) 1).mulVecLin) :=
  nonempty_criticalGroup_equiv_of_relTorsion_eq_one hS hU.subset hU.eq_zero
    (relTorsion_eq_one hS hU.subset h)

/-- The case of dimension zero, in which the spanning trees are the vertices: the critical group of
a finite complex in dimension zero is the cokernel of the reduced Laplacian that arises by deleting
the row and the column of a vertex. -/
theorem nonempty_criticalGroup_one_equiv (hS : IsLowerSet S) {v : α} (hv : {v} ∈ S) :
    Nonempty (criticalGroup S 1 ≃ₗ[ℤ] (↥(facesFin S 1 \ {{v}}) → ℤ) ⧸
      LinearMap.range (reducedLaplacian ℤ S {{v}} 0 1).mulVecLin) :=
  nonempty_criticalGroup_equiv_of_relTorsion_eq_one hS
    (fun u hu => by rw [mem_singleton.1 hu]; exact ⟨hv, card_singleton v⟩)
    (fun _ => eq_zero_of_singleton) (relTorsion_singleton S v)

end TopComb.Laplacian
