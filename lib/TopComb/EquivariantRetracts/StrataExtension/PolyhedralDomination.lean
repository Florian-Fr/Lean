module

public import TopComb.EquivariantRetracts.Basic

/-!
# Compact subsets of Euclidean neighborhood retracts and polyhedra of small dimension

Let `Z` be a Euclidean neighborhood retract and `C ⊆ Z` a compact subset of covering dimension at
most `n`. The inclusion `C → Z` is homotopic to a composite `C → T → Z` with a finite polyhedron `T`
of dimension at most `n`, the nerve of a fine covering of `C`.

* `TopComb.simplexUnion S`: the union of the simplices `σ ∈ S`, in barycentric coordinates.
* `TopComb.IsENR.exists_polyhedral_domination`: the statement above, with control on a closed subset
  `D ⊆ C` with a neighbourhood `O`: the homotopy moves the points of `D` inside `O`, and the simplex
  which carries the image of a point of `D` is mapped into `O`.
-/

@[expose] public section

open Set Topology Metric

local notation "I" => unitInterval

namespace TopComb

/-- The union of the simplices with vertex sets `σ ∈ S`, in barycentric coordinates. -/
def simplexUnion {ι : Type*} (S : Set (Finset ι)) : Set (ι → ℝ) :=
  ⋃ σ ∈ S, simplexFace σ

theorem mem_simplexUnion {ι : Type*} {S : Set (Finset ι)} {w : ι → ℝ} :
    w ∈ simplexUnion S ↔ ∃ σ ∈ S, w ∈ simplexFace σ := by
  simp [simplexUnion]

theorem simplexFace_subset_simplexUnion {ι : Type*} {S : Set (Finset ι)} {σ : Finset ι}
    (h : σ ∈ S) : simplexFace σ ⊆ simplexUnion S :=
  fun _ hw ↦ mem_simplexUnion.2 ⟨σ, h, hw⟩

theorem simplexUnion_mono {ι : Type*} {S S' : Set (Finset ι)} (h : S ⊆ S') :
    simplexUnion S ⊆ simplexUnion S' :=
  biUnion_subset_biUnion_left h

/-- A convex combination of points of a ball lies in the ball. -/
private theorem sum_smul_mem_ball {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {σ : Finset ι} {w : ι → ℝ} (hw : w ∈ simplexFace σ) {v : ι → E} {c : E}
    {ε : ℝ} (h : ∀ i ∈ σ, v i ∈ ball c ε) : ∑ i, w i • v i ∈ ball c ε := by
  rw [← Finset.sum_subset (Finset.subset_univ σ) fun i _ hi ↦ by rw [hw.2.1 i hi, zero_smul]]
  exact (convex_ball c ε).sum_mem (fun i _ ↦ hw.1 i) hw.2.2 h

/-- **Domination by polyhedra.** Let `Z` be a Euclidean neighborhood retract, `C ⊆ Z` compact of
covering dimension at most `n`, `D ⊆ C` closed and `O` an open neighbourhood of `D`. There are a
finite complex `S` of dimension at most `n`, a map `p` from `C` to its polyhedron, a map `r` from
the polyhedron to `Z`, and a homotopy `k` from the inclusion `C → Z` to `r ∘ p` which moves the
points of `D` inside `O`. For `z ∈ D` the point `p z` lies in a simplex which `r` maps into `O`. -/
theorem IsENR.exists_polyhedral_domination {Z : Type*} [TopologicalSpace Z] [Nonempty Z]
    (hZ : IsENR Z) {C D O : Set Z} (hC : IsCompact C) {n : ℕ} (hn : HasCoveringDimLE C n)
    (hD : IsClosed D) (hDC : D ⊆ C) (hO : IsOpen O) (hDO : D ⊆ O) :
    ∃ (m : ℕ) (S : Set (Finset (Fin m))) (p : C(C, Fin m → ℝ)) (r : (Fin m → ℝ) → Z)
      (k : C(C × I, Z)), (∀ σ ∈ S, σ.Nonempty ∧ σ.card ≤ n + 1) ∧
      (∀ σ ∈ S, ∀ τ ⊆ σ, τ.Nonempty → τ ∈ S) ∧ ContinuousOn r (simplexUnion S) ∧
      (∀ z, p z ∈ simplexUnion S) ∧ (∀ z, k (z, 0) = z) ∧ (∀ z, k (z, 1) = r (p z)) ∧
      (∀ z : C, (z : Z) ∈ D → ∀ t, k (z, t) ∈ O) ∧
      ∀ z : C, (z : Z) ∈ D → ∃ σ ∈ S, p z ∈ simplexFace σ ∧ MapsTo r (simplexFace σ) O := by
  classical
  have := hZ.metrizableSpace
  obtain ⟨N, e, U, ρ, he, hU, heU, hρ, hρe⟩ := hZ.resolve_left (not_isEmpty_iff.2 ‹_›)
  -- the radius
  obtain ⟨ε, hε, hεU, hεO⟩ : ∃ ε > 0, (∀ z ∈ C, ball (e z) ε ⊆ U) ∧
      ∀ z ∈ D, ball (e z) ε ⊆ U ∩ ρ ⁻¹' O := by
    obtain ⟨ε₁, hε₁, h₁⟩ := (hC.image he.continuous).exists_thickening_subset_open hU
      ((image_subset_range _ _).trans heU)
    obtain ⟨ε₂, hε₂, h₂⟩ := ((hC.of_isClosed_subset hD hDC).image
      he.continuous).exists_thickening_subset_open (hρ.isOpen_inter_preimage hU hO) (by
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨heU ⟨z, rfl⟩, by rw [mem_preimage, hρe]; exact hDO hz⟩)
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · exact (ball_subset_ball (min_le_left _ _)).trans
        ((ball_subset_thickening (mem_image_of_mem e hz) _).trans h₁)
    · exact (ball_subset_ball (min_le_right _ _)).trans
        ((ball_subset_thickening (mem_image_of_mem e hz) _).trans h₂)
  have := isCompact_iff_compactSpace.1 hC
  -- a finite covering by small sets
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun c : C ↦ {z : C | e z ∈ ball (e c) ε}) (fun c ↦ isOpen_ball.preimage (by
      have := he.continuous
      fun_prop)) fun z _ ↦ mem_iUnion.2 ⟨z, mem_ball_self hε⟩
  let b : Fin t.card → C := fun i ↦ (t.equivFin.symm i : C)
  let V : Fin t.card → Set C := fun i ↦ {z | e z ∈ ball (e (b i)) ε}
  obtain ⟨l, hl, hlc⟩ := exists_partitionOfUnity_card_finsupport_le hn V
    (fun i ↦ isOpen_ball.preimage (by have := he.continuous; fun_prop)) (by
      refine eq_univ_of_forall fun z ↦ ?_
      obtain ⟨c, hc, hz⟩ := mem_iUnion₂.1 (ht (mem_univ z))
      refine mem_iUnion.2 ⟨t.equivFin ⟨c, hc⟩, ?_⟩
      change e z ∈ ball (e (t.equivFin.symm (t.equivFin ⟨c, hc⟩) : C)) ε
      rw [Equiv.symm_apply_apply]
      exact hz)
  have hlV : ∀ z i, l i z ≠ 0 → e (b i) ∈ ball (e z) ε := fun z i hi ↦ by
    have : z ∈ V i := hl i (subset_tsupport _ hi)
    exact mem_ball_comm.1 this
  let v : Fin t.card → EuclideanSpace ℝ (Fin N) := fun i ↦ e (b i)
  let q : (Fin t.card → ℝ) → EuclideanSpace ℝ (Fin N) := fun w ↦ ∑ i, w i • v i
  have hq : Continuous q := by fun_prop
  let p : C(C, Fin t.card → ℝ) := ⟨fun z i ↦ l i z, by fun_prop⟩
  let S : Set (Finset (Fin t.card)) := {σ | σ.Nonempty ∧ ∃ z : C, ∀ i ∈ σ, l i z ≠ 0}
  let s : C → Finset (Fin t.card) := fun z ↦ Finset.univ.filter fun i ↦ l i z ≠ 0
  have hps : ∀ z, p z ∈ simplexFace (s z) := fun z ↦ by
    refine ⟨fun i ↦ l.nonneg i z, fun i hi ↦ ?_, ?_⟩
    · by_contra h
      exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
    · have h1 := l.sum_eq_one (mem_univ z)
      rw [finsum_eq_sum_of_fintype] at h1
      rw [← h1]
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      by_contra h
      exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
  have hsS : ∀ z, s z ∈ S := fun z ↦
    ⟨simplexFace_nonempty_of_mem (hps z), z, fun i hi ↦ (Finset.mem_filter.1 hi).2⟩
  have hqball : ∀ σ : Finset (Fin t.card), ∀ z : C, (∀ i ∈ σ, l i z ≠ 0) → ∀ w ∈ simplexFace σ,
      q w ∈ ball (e z) ε := fun σ z h w hw ↦
    sum_smul_mem_ball hw fun i hi ↦ hlV z i (h i hi)
  have hqU : MapsTo q (simplexUnion S) U := fun w hw ↦ by
    obtain ⟨σ, ⟨-, z, hz⟩, hw⟩ := mem_simplexUnion.1 hw
    exact hεU z z.2 (hqball σ z hz w hw)
  let κ : C × I → EuclideanSpace ℝ (Fin N) :=
    fun x ↦ (1 - (x.2 : ℝ)) • e x.1 + (x.2 : ℝ) • q (p x.1)
  have hκ : Continuous κ := by
    have := he.continuous
    fun_prop
  have hκball : ∀ (z : C) (t : I), κ (z, t) ∈ ball (e (z : Z)) ε := fun z t ↦
    (convex_ball _ _) (mem_ball_self hε)
      (hqball (s z) z (fun i hi ↦ (Finset.mem_filter.1 hi).2) _ (hps z))
      (by linarith [t.2.2]) t.2.1 (by ring)
  let k : C(C × I, Z) := ⟨fun x ↦ ρ (κ x), hρ.comp_continuous hκ fun x ↦
    hεU x.1 x.1.2 (hκball x.1 x.2)⟩
  have hk0 : ∀ z : C, k (z, 0) = z := fun z ↦ by
    have : κ (z, 0) = e z := by simp [κ]
    exact (congrArg ρ this).trans (hρe _)
  have hk1 : ∀ z : C, k (z, 1) = ρ (q (p z)) := fun z ↦ by
    have : κ (z, 1) = q (p z) := by simp [κ]
    exact congrArg ρ this
  have hkO : ∀ z : C, (z : Z) ∈ D → ∀ t, k (z, t) ∈ O := fun z hz t ↦
    (hεO (z : Z) hz (hκball z t)).2
  have hSO : ∀ z : C, (z : Z) ∈ D → ∃ σ ∈ S, p z ∈ simplexFace σ ∧
      MapsTo (fun w ↦ ρ (q w)) (simplexFace σ) O := fun z hz ↦
    ⟨s z, hsS z, hps z, fun w hw ↦
      (hεO (z : Z) hz (hqball (s z) z (fun i hi ↦ (Finset.mem_filter.1 hi).2) w hw)).2⟩
  have hcard : ∀ σ ∈ S, σ.Nonempty ∧ σ.card ≤ n + 1 := fun σ hσ ↦ by
    refine ⟨hσ.1, ?_⟩
    obtain ⟨-, z, hz⟩ := hσ
    refine (Finset.card_le_card fun i hi ↦ ?_).trans (hlc z)
    rw [PartitionOfUnity.mem_finsupport]
    exact hz i hi
  have hface : ∀ σ ∈ S, ∀ τ ⊆ σ, τ.Nonempty → τ ∈ S := fun σ ⟨_, z, hz⟩ τ hτ hne ↦
    ⟨hne, z, fun i hi ↦ hz i (hτ hi)⟩
  exact ⟨t.card, S, p, fun w ↦ ρ (q w), k, hcard, hface, hρ.comp hq.continuousOn hqU,
    fun z ↦ mem_simplexUnion.2 ⟨s z, hsS z, hps z⟩, hk0, hk1, hkO, hSO⟩

end TopComb
