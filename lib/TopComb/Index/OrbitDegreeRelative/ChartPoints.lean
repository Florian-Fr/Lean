module

public import TopComb.Index.OrbitDegreeCompactCorollaries.GenericVectors

/-!
# Isotropy groups of vectors and of points outside a closed set

Let `a` be a point outside a closed set `A` in a `G`-space `M`, with the isotropy group `L` and a
linear chart, and let the points of `M^H` have only finitely many isotropy groups.

* `TopComb.OrbitDegreeCompact.exists_notMem_stabilizer_iff`: the isotropy group in `L` of a vector
  of the chart which is fixed by `H` is the isotropy group of a point outside `A`;
* `TopComb.OrbitDegreeCompact.exists_notMem_stabilizer_inter`: the same holds for the intersections
  of these groups with an isotropy group `K ⊆ L` with connected fixed set `M^K`.

The points are found by scaling the vectors. The statements are used for the relative forms of the
corollaries in Section 3.1 of Kushkuley and Balanov, *Geometric Methods in Degree Theory for
Equivariant Maps* (1996), where all conditions concern the points outside `A`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Metric Module TauCeti MulAction TopologicalSpace

namespace TopComb.OrbitDegreeCompact

open OrbitDegree

variable {G : Type*} [Group G] [TopologicalSpace G] {M T : Type} [TopologicalSpace M]
  [T2Space M] [MulAction G M] [ContinuousSMul G M] [NormedAddCommGroup T] [InnerProductSpace ℝ T]
  {H K L : Subgroup G} {a : M} {A : Set M}

/-- **Isotropy groups of vectors and of points outside a closed set.** Let `a` be a point outside
the closed set `A` with isotropy group `L ⊇ H`, and let the points of `M^H` have only finitely many
isotropy groups. The isotropy group in `L` of each vector of a linear chart at `a` which is fixed by
`H` is the isotropy group of a point outside `A`. -/
theorem exists_notMem_stabilizer_iff (hA : IsClosed A) (haA : a ∉ A)
    (hf : (stabilizer G '' (fixedSubMulAction H M : Set M)).Finite) (hHL : H ≤ L)
    (ha : stabilizer G a = L) (τ : LinearTube M T L a) {t : T} (ht : t ∈ τ.fixAt H 1) :
    ∃ x ∉ A, ∀ g, g ∈ stabilizer G x ↔ ∃ hg : g ∈ L, τ.rep ⟨g, hg⟩ t = t := by
  have h₁ : Tendsto (fun l : ℝ => τ.e (l • t)) (𝓝 0) (𝓝 a) := by
    have h : Continuous fun l : ℝ => τ.e (l • t) := by fun_prop
    have h₂ := h.tendsto 0
    rwa [zero_smul, τ.apply_zero] at h₂
  obtain ⟨l, ⟨hl, hlA⟩, hl₀⟩ := (((h₁.eventually ((eventually_stabilizer_le hf a).and
    (hA.isOpen_compl.mem_nhds haA))).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))).exists
  have hmem {g : G} (hg : g ∈ L) :
      g ∈ stabilizer G (τ.e (l • t)) ↔ τ.rep ⟨g, hg⟩ t = t := by
    rw [mem_stabilizer_iff, ← τ.apply_smul ⟨g, hg⟩, τ.isOpenEmbedding.injective.eq_iff, map_smul]
    exact (smul_right_injective T (show l ≠ 0 from hl₀)).eq_iff
  have hle := hl fun h hh => (hmem (hHL hh)).mpr (ht ⟨h, hHL hh⟩ (by
    change (1 : G) * h * 1⁻¹ ∈ H
    simpa using hh))
  rw [ha] at hle
  exact ⟨τ.e (l • t), hlA, fun g => ⟨fun hg => ⟨hle hg, (hmem (hle hg)).mp hg⟩,
    fun ⟨hg, h⟩ => (hmem hg).mpr h⟩⟩

variable [CompactSpace G]

/-- **Intersections of isotropy groups at points outside a closed set.** Let `H ⊆ K ⊆ L`, where `L`
is the isotropy group of the point `a` outside the closed set `A`, and `K` is an isotropy group with
connected fixed set `M^K`, and let the points of `M^H` have only finitely many isotropy groups. For
each vector `t` of a linear chart at `a` which is fixed by `H` there is a point outside `A` whose
isotropy group consists of the elements of `K` which fix `t`. -/
theorem exists_notMem_stabilizer_inter
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hM : IsLocallySmooth G M) (hA : IsClosed A)
    (haA : a ∉ A) (hf : (stabilizer G '' (fixedSubMulAction H M : Set M)).Finite) (hHK : H ≤ K)
    (hKL : K ≤ L) (ha : stabilizer G a = L) (hK : ∃ x : M, stabilizer G x = K)
    (hKc : IsPreconnected (fixedSubMulAction K M : Set M)) (τ : LinearTube M T L a) {t : T}
    (ht : t ∈ τ.fixAt H 1) :
    ∃ x ∉ A, ∀ g, g ∈ stabilizer G x ↔ g ∈ K ∧ ∃ hg : g ∈ L, τ.rep ⟨g, hg⟩ t = t := by
  obtain ⟨y, hy⟩ := hK
  obtain ⟨u, hu⟩ := exists_chart_isotropy_eq hG hM hf hHK hKc hy τ hKL
  obtain ⟨v, hv⟩ := exists_chart_isotropy_inter hf hHK hKL τ hu ht
  have hmem {g : G} (hg : g ∈ L) : τ.rep ⟨g, hg⟩ v = v ↔ g ∈ stabilizer G (τ.e v) := by
    rw [mem_stabilizer_iff, ← τ.apply_smul ⟨g, hg⟩, τ.isOpenEmbedding.injective.eq_iff]
  obtain ⟨x, hx, hxv⟩ := exists_notMem_stabilizer_iff hA haA hf (hHK.trans hKL) ha τ (t := v)
    fun l hl => by
      have hl' : (l : G) ∈ H := by
        change (1 : G) * l * 1⁻¹ ∈ H at hl
        simpa using hl
      exact (hmem l.2).mpr ((hv l).mpr ⟨hHK hl', l.2, ht l hl⟩)
  refine ⟨x, hx, fun g => (hxv g).trans ⟨fun ⟨hg, h⟩ => (hv g).mp ((hmem hg).mp h), fun h => ?_⟩⟩
  exact ⟨hKL h.1, (hmem (hKL h.1)).mpr ((hv g).mpr h)⟩

end TopComb.OrbitDegreeCompact
