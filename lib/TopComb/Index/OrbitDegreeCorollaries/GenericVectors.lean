module

public import TopComb.Index.OrbitDegree.FixedDimension
public import TopComb.Index.OrbitDegree.TypeSum

/-!
# Isotropy groups of the vectors in a linear tube

Let a finite group `G` act locally linearly on `M`, let `K` be an isotropy group whose fixed set
`M^K` is connected, and let `a` be a point of `M^K` with isotropy group `L`. Each linear tube at `a`
contains points with isotropy group `K`: the points with this isotropy group are dense in `M^K`. If
`u` is such a vector of the tube and `t` is another vector, the isotropy group of `t + λ u` is the
intersection of those of `t` and of `u` for small `λ ≠ 0`. So the isotropy group in `K` of each
vector of the tube is an isotropy group of `M`. This is used for the comparison of the numbers
`α(K, H)` in Section 3.6 of Kushkuley and Balanov, *Geometric Methods in Degree Theory for
Equivariant Maps*.

* `TopComb.OrbitDegree.LinearTube.exists_isotropy_eq`: vectors with isotropy group `K`;
* `TopComb.OrbitDegree.LinearTube.IsTube.exists_isotropy_inter`: the intersections;
* `TopComb.OrbitDegree.LinearTube.IsTube.eq_or_finrank_lt`: the isotropy groups in `K` of the
  vectors fixed by `H`, if no isotropy group with equal dimensions lies strictly between `H` and
  `K`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Metric Module TauCeti MulAction

namespace TopComb.OrbitDegree

/-- Let a finite group act linearly. For all small `λ ≠ 0` the isotropy group of `w + λ u` is
contained in those of `w` and of `u`. -/
theorem eventually_isotropy_inter {J T : Type*} [Group J] [Finite J] [NormedAddCommGroup T]
    [InnerProductSpace ℝ T] (θ : J →* (T ≃ₗᵢ[ℝ] T)) (w u : T) :
    ∀ᶠ l : ℝ in 𝓝[≠] 0, ∀ j, θ j (w + l • u) = w + l • u → θ j w = w ∧ θ j u = u := by
  refine eventually_all.mpr fun j => ?_
  by_cases hu : θ j u = u
  · refine Eventually.of_forall fun l hl => ⟨?_, hu⟩
    rw [map_add, map_smul, hu] at hl
    exact add_right_cancel hl
  · -- at most one `λ` satisfies the equation
    let S : Set ℝ := {l | θ j (w + l • u) = w + l • u}
    have hS : S.Subsingleton := by
      intro l hl l' hl'
      by_contra hne
      have h₁ : θ j (w + l • u) = w + l • u := hl
      have h₂ : θ j (w + l' • u) = w + l' • u := hl'
      rw [map_add, map_smul] at h₁ h₂
      have h₃ : (l - l') • θ j u = (l - l') • u := by
        have h₄ := congrArg₂ (· - ·) h₁ h₂
        simp only [add_sub_add_left_eq_sub, ← sub_smul] at h₄
        exact h₄
      exact hu (smul_right_injective T (sub_ne_zero.mpr hne) h₃)
    have hc : (S \ {0})ᶜ ∈ 𝓝 (0 : ℝ) :=
      ((hS.finite.subset sdiff_subset).isClosed.isOpen_compl).mem_nhds fun h => h.2 rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds hc, self_mem_nhdsWithin] with l h₁ h₂ h₃
    exact (h₁ ⟨h₃, h₂⟩).elim

variable {G : Type*} [Group G] [Finite G] {M T : Type} [TopologicalSpace M] [MulAction G M]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] {K L H : Subgroup G} {a : M}

omit [Finite G] in
/-- The isotropy group of a point of a linear tube. -/
theorem LinearTube.IsTube.mem_stabilizer_iff {τ : LinearTube M T L a} (hτ : τ.IsTube) (t : T)
    (g : G) : g ∈ stabilizer G (τ.e t) ↔ ∃ hg : g ∈ L, τ.rep ⟨g, hg⟩ t = t := by
  rw [MulAction.mem_stabilizer_iff]
  constructor
  · intro h
    refine ⟨hτ g t t h, τ.isOpenEmbedding.injective ?_⟩
    rw [τ.apply_smul]
    exact h
  · rintro ⟨hg, h⟩
    have := τ.apply_smul ⟨g, hg⟩ t
    rw [h] at this
    exact this.symm

/-- **Intersections of isotropy groups.** Let `u` be a vector of a linear tube for `L` with isotropy
group `K`. For each vector `t` there is a vector near `t` whose isotropy group consists of the
elements of `K` which fix `t`. -/
theorem LinearTube.IsTube.exists_isotropy_inter {τ : LinearTube M T L a} (hτ : τ.IsTube) {u : T}
    (hu : stabilizer G (τ.e u) = K) (t : T) {U : Set T} (hU : U ∈ 𝓝 t) :
    ∃ v ∈ U, ∀ g, g ∈ stabilizer G (τ.e v) ↔ g ∈ K ∧ ∃ hg : g ∈ L, τ.rep ⟨g, hg⟩ t = t := by
  have h₁ : ∀ᶠ l : ℝ in 𝓝[≠] 0, t + l • u ∈ U := by
    refine mem_nhdsWithin_of_mem_nhds ?_
    refine (by fun_prop : Continuous fun l : ℝ => t + l • u).continuousAt.preimage_mem_nhds ?_
    rwa [zero_smul, add_zero]
  obtain ⟨l, hl, hl'⟩ := ((eventually_isotropy_inter τ.rep t u).and h₁).exists
  refine ⟨t + l • u, hl', fun g => ?_⟩
  rw [hτ.mem_stabilizer_iff, ← hu, hτ.mem_stabilizer_iff]
  constructor
  · rintro ⟨hg, h⟩
    exact ⟨⟨hg, (hl _ h).2⟩, hg, (hl _ h).1⟩
  · rintro ⟨⟨hg, h⟩, _, h'⟩
    exact ⟨hg, by rw [map_add, map_smul, h, h']⟩

/-- **Vectors with a given isotropy group.** Let `K` be an isotropy group of a locally linear action
with connected fixed set `M^K`, and let `K ⊆ L`. Each linear chart for `L` contains a point with
the isotropy group `K`. -/
theorem LinearTube.exists_isotropy_eq (hM : IsLocallyLinear G M)
    (hK : IsPreconnected (fixedSubMulAction K M : Set M)) {x : M} (hx : stabilizer G x = K)
    (τ : LinearTube M T L a) (hKL : K ≤ L) : ∃ u : T, stabilizer G (τ.e u) = K := by
  have : PreconnectedSpace (fixedSubMulAction K M) := isPreconnected_iff_preconnectedSpace.mp hK
  let S : Set (fixedSubMulAction K M) := {y | stabilizer G (y : M) = K}
  have hle (y : fixedSubMulAction K M) : K ≤ stabilizer G (y : M) := fun k hk => y.2 k hk
  -- the points with isotropy group `K` near a point
  have hnear {R : Type} [NormedAddCommGroup R] [InnerProductSpace ℝ R] {N : Subgroup G}
      {y : fixedSubMulAction K M} (χ : LinearTube M R N y) (hy : y ∈ closure S) :
      ∃ u : R, stabilizer G (χ.e u) = K := by
    have h₁ : ((↑) : fixedSubMulAction K M → M) ⁻¹' range χ.e ∈ 𝓝 y :=
      (χ.isOpenEmbedding.isOpen_range.preimage continuous_subtype_val).mem_nhds
        ⟨0, χ.apply_zero⟩
    obtain ⟨z, ⟨u, hu⟩, hz⟩ := mem_closure_iff_nhds.mp hy _ h₁
    exact ⟨u, by rw [hu]; exact hz⟩
  have ho : IsOpen (closure S) := by
    refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
    obtain ⟨R, _, _, _, χ, hχ⟩ := hM y
    obtain ⟨u, hu⟩ := hnear χ hy
    have h₁ : ((↑) : fixedSubMulAction K M → M) ⁻¹' range χ.e ∈ 𝓝 y :=
      (χ.isOpenEmbedding.isOpen_range.preimage continuous_subtype_val).mem_nhds
        ⟨0, χ.apply_zero⟩
    refine mem_of_superset h₁ ?_
    rintro z ⟨t, ht⟩
    refine mem_closure_iff_nhds.mpr fun U hU => ?_
    obtain ⟨U', hU', hUU⟩ := mem_nhds_subtype _ _ _ |>.mp hU
    have h₂ : χ.e ⁻¹' U' ∈ 𝓝 t := χ.e.continuous.continuousAt.preimage_mem_nhds (by rwa [ht])
    obtain ⟨v, hv, hv'⟩ := hχ.exists_isotropy_inter hu t h₂
    have h₃ : stabilizer G (χ.e v) = K := by
      ext g
      rw [hv']
      refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
      rw [← hχ.mem_stabilizer_iff, ht]
      exact hle z h
    exact ⟨⟨χ.e v, fun k hk => (h₃.symm ▸ hk : k ∈ stabilizer G (χ.e v))⟩, hUU hv, h₃⟩
  have hu : closure S = univ := IsClopen.eq_univ ⟨isClosed_closure, ho⟩
    ⟨⟨x, fun k hk => (hx.symm ▸ hk : k ∈ stabilizer G x)⟩, subset_closure hx⟩
  exact hnear (y := ⟨a, fun k hk => τ.center_mem k (hKL hk)⟩) τ (hu.ge (mem_univ _))

variable [T2Space M] [ContinuousConstSMul G M] [FiniteDimensional ℝ T] {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ρ : G →* (V ≃ₗᵢ[ℝ] V)}

omit [Finite G] [T2Space M] in
/-- The dimension of the fixed space of `J` in a tube, computed at a point with isotropy group
`J`. -/
theorem LinearTube.IsTube.finrank_fixAt {τ : LinearTube M T L a} (hτ : τ.IsTube) {v : T}
    {R : Type} [NormedAddCommGroup R] [InnerProductSpace ℝ R] [FiniteDimensional ℝ R]
    (χ : LinearTube M R (stabilizer G (τ.e v)) (τ.e v)) :
    finrank ℝ (τ.fixAt (stabilizer G (τ.e v)) 1) = finrank ℝ χ.fix := by
  let J := stabilizer G (τ.e v)
  have hJ (g : G) (hg : g ∈ J) : g ∈ L := ((hτ.mem_stabilizer_iff v g).mp hg).1
  have h₀ : ∀ h ∈ J, (1 : G)⁻¹ * h * 1 ∈ L := fun h hh => by simpa using hJ h hh
  have hv : v ∈ τ.fixAt J 1 := fun k hk => by
    have hk' : (k : G) ∈ J := by
      change (1 : G) * k * 1⁻¹ ∈ J at hk
      simpa using hk
    exact ((hτ.mem_stabilizer_iff v k).mp hk').2
  exact finrank_eq_of_isOpenEmbedding_of_eq (τ.isOpenEmbedding_fixAt h₀) χ.isOpenEmbedding_fix
    (u := ⟨v, hv⟩) (v := 0) (Subtype.ext ((one_smul G _).trans χ.apply_zero.symm))

omit [T2Space M] in
/-- **The isotropy groups between `H` and `K`.** Let `u` be a vector of a linear tube for `L` with
isotropy group `K`. Suppose that each isotropy group of `M` between `H` and `K` is equal to `H` or
to `K`, or that the dimension of its fixed set is smaller than that in the unit sphere of `V`. Let
`t` be a vector which is fixed by `H` but not by `K`, and let `J` be the group of the elements of
`K` which fix `t`. Then `J = H` or `dim T^J + 1 < dim V^J`. -/
theorem LinearTube.IsTube.eq_or_finrank_lt (hM : IsLocallyLinear G M) (hd : ∀ x : M, DimLE ρ x)
    {τ : LinearTube M T L a} (hτ : τ.IsTube) {u : T} (hu : stabilizer G (τ.e u) = K)
    (hKL : K ≤ L) (hHK : H ≤ K) (hb : ∀ x : M, H ≤ stabilizer G x → stabilizer G x ≤ K →
      stabilizer G x = H ∨ stabilizer G x = K ∨ ¬ DimEq ρ x) {t : T} (ht : t ∈ τ.fixAt H 1)
    (htK : ∃ k : L, (k : G) ∈ K ∧ τ.rep k t ≠ t) {J : Subgroup G}
    (hJ : ∀ g, g ∈ J ↔ g ∈ K ∧ ∃ hg : g ∈ L, τ.rep ⟨g, hg⟩ t = t) :
    J = H ∨ finrank ℝ (τ.fixAt J 1) + 1 < finrank ℝ (fixedVec ρ J) := by
  obtain ⟨v, -, hv⟩ := hτ.exists_isotropy_inter hu t univ_mem
  have hJ' : stabilizer G (τ.e v) = J := Subgroup.ext fun g => (hv g).trans (hJ g).symm
  have hHJ : H ≤ J := fun h hh => (hJ h).mpr ⟨hHK hh, hKL (hHK hh), ht _ (by
    change (1 : G) * h * 1⁻¹ ∈ H
    simpa using hh)⟩
  rcases hb (τ.e v) (hJ' ▸ hHJ) (hJ' ▸ fun g hg => ((hJ g).mp hg).1) with h | h | h
  · exact Or.inl (hJ'.symm.trans h)
  · obtain ⟨k, hk, hk'⟩ := htK
    obtain ⟨-, hg, h₁⟩ := (hJ k).mp (hJ'.symm.trans h ▸ hk)
    exact (hk' h₁).elim
  · obtain ⟨R, i₁, i₂, i₃, χ, -⟩ := hM (τ.e v)
    have h₁ : finrank ℝ (τ.fixAt J 1) = finrank ℝ χ.fix := by
      rw [← hJ']
      exact hτ.finrank_fixAt χ
    refine Or.inr (lt_of_le_of_ne ?_ fun h₂ => h ⟨R, i₁, i₂, i₃, χ, ?_⟩)
    · have h₂ := hd (τ.e v) R i₁ i₂ i₃ χ
      rw [h₁, ← hJ']
      exact h₂
    · rw [← h₁, h₂, hJ']

end TopComb.OrbitDegree
