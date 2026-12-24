module

public import TopComb.EquivariantHopf.OrientedEquivalences.UnitaryHopf

/-!
# Oriented homotopy equivalences of representation spheres of a finite group

Let `V`, `W`, `U` be unitary representations of a finite group `G`. The spheres `S(V)` and `S(W)`
are oriented homotopy equivalent if there is a `G`-map `f : S(V) → S(W)` with `d(f^H) = 1` for all
subgroups `H`, for the canonical orientations. For `V^H = W^H = 0` the map `f^H` of empty spheres
has degree `1` by definition, and `d(f^H) = 0` if the dimensions of `V^H` and `W^H` are different.

* `TopComb.UnitaryRep.exists_forall_fixedDegree_eq_one`: the induction over the orbit types;
* `TopComb.UnitaryRep.exists_forall_fixedDegree_eq_one_of_sum`: if `S(V ⊕ U)` and `S(W ⊕ U)` are
  oriented homotopy equivalent, so are `S(V)` and `S(W)`
  (T. tom Dieck, *Transformation Groups*, II(5.19), Exercise 2);
* `TopComb.UnitaryRep.isGHomotopic_of_fixedDegree_eq`: `G`-maps with the same degrees are
  `G`-homotopic;
* `TopComb.UnitaryRep.exists_oriented_inverse`: a map with all degrees `1` is a `G`-homotopy
  equivalence, and the inverse has the same property.
-/

@[expose] public section

noncomputable section

open Set Metric Module MulAction

namespace TopComb.UnitaryRep

open HomotopyRep

section Identity

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The identity of `S(V)`. -/
def idMap (ρ : G →* (V ≃ₗᵢ[ℂ] V)) : EquivariantMap G (Sphere ρ) (Sphere ρ) :=
  ofRadial (RadialMap.id V) fun _ _ ↦ rfl

/-- The identity has degree one on all fixed point sets. -/
theorem fixedDegree_idMap [FiniteDimensional ℂ V] {ρ : G →* (V ≃ₗᵢ[ℂ] V)} (H : Subgroup G) :
    fixedDegree (idMap ρ) H = 1 := fixedDegree_id H

end Identity

variable {G V W : Type} [Group G] [Finite G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : G →* (V ≃ₗᵢ[ℂ] V)} {σ : G →* (W ≃ₗᵢ[ℂ] W)}

/-- **Induction over the orbit types.** Let `dim V^H = dim W^H` for all `H`. Suppose that for every
isotropy group `H` of `S(V)` and every `G`-map `g : S(V) → S(W)` with `d(g^L) = 1` for all `L` in a
closed family which contains the groups larger than `H`, we have `d(g^H) ≡ 1` modulo `|WH|`. Then
there is a `G`-map `g` with `d(g^H) = 1` for all `H`. -/
theorem exists_forall_fixedDegree_eq_one
    (h : ∀ H, finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H))
    (hstep : ∀ (𝔉 : Set (Subgroup G)) (H : Subgroup G), IsClosedFamily 𝔉 → (∀ L, H < L → L ∈ 𝔉) →
      H ∈ isotropyTypes G (Sphere ρ) → ∀ g : EquivariantMap G (Sphere ρ) (Sphere σ),
        (∀ L ∈ 𝔉, fixedDegree g L = 1) →
          fixedDegree g H ≡ 1 [ZMOD Nat.card (NormalizerQuotient H)]) :
    ∃ g : EquivariantMap G (Sphere ρ) (Sphere σ), ∀ H, fixedDegree g H = 1 := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have h0 : IsClosedFamily (∅ : Set (Subgroup G)) :=
    ⟨fun _ h ↦ absurd h (notMem_empty _), fun _ h ↦ absurd h (notMem_empty _)⟩
  obtain ⟨g₀⟩ := nonempty_equivariantMap h
  obtain ⟨g, hg⟩ := h0.induction
    (P := fun 𝔉 ↦ ∃ g : EquivariantMap G (Sphere ρ) (Sphere σ), ∀ L ∈ 𝔉, fixedDegree g L = 1)
    ⟨g₀, fun _ h ↦ absurd h (notMem_empty _)⟩ (by
    rintro 𝔉 H h𝔉 hH hH' - ⟨g, hg⟩
    suffices hs : ∃ k : EquivariantMap G (Sphere ρ) (Sphere σ), fixedDegree k H = 1 ∧
        ∀ L ∈ 𝔉, fixedDegree k L = 1 by
      obtain ⟨k, h1, h2⟩ := hs
      refine ⟨k, ?_⟩
      rintro L (hL | ⟨a, rfl⟩)
      · exact h2 L hL
      · exact (fixedDegree_mapConjSubgroup k a H).trans h1
    have hX := geometric_sphere ρ
    rcases Nat.eq_zero_or_pos (realDim ρ H) with hz | hz
    · have h1 : finrank ℂ (fixed ρ H) = 0 := by
        rw [realDim_eq] at hz
        omega
      exact ⟨g, fixedDegree_of_finrank_eq_zero g h1 ((h H).symm.trans h1), hg⟩
    obtain ⟨x, hx⟩ := hX.exists_stabilizer_eq_dimHull hz
    obtain ⟨⟨hle, hd⟩, -⟩ := hX.isGreatest_dimHull H
    rcases hle.eq_or_lt with he | hlt
    · have hi : H ∈ isotropyTypes G (Sphere ρ) := ⟨x, hx.trans he.symm⟩
      obtain ⟨k, h1, h2⟩ := exists_fixedDegree_eq_of_family h g hi h𝔉 hH hH'
        (hstep 𝔉 H h𝔉 hH' hi g hg).symm
      exact ⟨k, h1, fun L hL ↦ (h2 L hL).trans (hg L hL)⟩
    · have h1 : finrank ℂ (fixed ρ (dimHull (realDim ρ) H)) = finrank ℂ (fixed ρ H) := by
        rw [realDim_eq, realDim_eq] at hd
        omega
      exact ⟨g, (fixedDegree_eq_of_finrank_eq g hle h1 (by rw [← h, h1, h])).trans
        (hg _ (hH' _ hlt)), hg⟩)
  exact ⟨g, fun H ↦ hg H (mem_univ H)⟩

/-- **The equivariant Hopf theorem for representation spheres** (II(4.11)(iv)). If two `G`-maps
`f₀, f₁ : S(V) → S(W)` have the same degrees `d(f₀^H) = d(f₁^H)` for all `H`, and
`dim V^H = dim W^H` for all `H`, then `f₀` and `f₁` are `G`-homotopic. -/
theorem isGHomotopic_of_fixedDegree_eq (h : ∀ H, finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H))
    {f₀ f₁ : EquivariantMap G (Sphere ρ) (Sphere σ)}
    (hd : ∀ H, fixedDegree f₀ H = fixedDegree f₁ H) :
    IsGHomotopic G f₀.toContinuousMap f₁.toContinuousMap := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have hX := geometric_sphere ρ
  have := hX.continuous
  have := (geometric_sphere σ).continuous
  have := hX.toGeneralized.t2Space
  obtain ⟨K, -⟩ := hX.bounded
  obtain ⟨O, hO⟩ := exists_complexOrientation h
  have hdim : ∀ L ∈ hopfSupport (Sphere ρ) (Sphere σ) fun H ↦ realDim ρ H - 1,
      0 < realDim ρ L - 1 ∧ fixedAbove L (Sphere ρ) ⊆ K.skeletonLT (realDim ρ L - 1 - 1) :=
    fun L hL ↦ by
      have := two_le_realDim hL.1
      exact ⟨by omega, fixedAbove_subset_skeletonLT K hL.1⟩
  let F₀ : GMap G (Sphere ρ) (Sphere σ) := ⟨f₀.toContinuousMap, f₀.map_smul⟩
  let F₁ : GMap G (Sphere ρ) (Sphere σ) := ⟨f₁.toContinuousMap, f₁.map_smul⟩
  have key : IsGHomotopic G F₀.1 F₁.1 ↔ _ :=
    (hopfAssumptions_sphere h K).isGHomotopic_iff_of_pos O hdim F₀ F₁
  refine key.2 fun L hL ↦ ?_
  have h0 : O.degree hL (hdim L hL).1 F₀ = fixedDegree f₀ L := hO L hL _ F₀
  have h1 : O.degree hL (hdim L hL).1 F₁ = fixedDegree f₁ L := hO L hL _ F₁
  exact h0.trans ((hd L).trans h1.symm)

/-- **Oriented homotopy equivalences.** A `G`-map `f : S(V) → S(W)` with `d(f^H) = 1` for all `H` is
a `G`-homotopy equivalence. There is a `G`-homotopy inverse `g` with `d(g^H) = 1` for all `H`. -/
theorem exists_oriented_inverse (f : EquivariantMap G (Sphere ρ) (Sphere σ))
    (hf : ∀ H, fixedDegree f H = 1) :
    ∃ g : EquivariantMap G (Sphere σ) (Sphere ρ), (∀ H, fixedDegree g H = 1) ∧
      IsGHomotopic G (compMap g f).toContinuousMap (idMap ρ).toContinuousMap ∧
      IsGHomotopic G (compMap f g).toContinuousMap (idMap σ).toContinuousMap := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have h (H) : finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H) :=
    finrank_fixed_eq_of_fixedDegree_ne_zero (by rw [hf]; exact one_ne_zero)
  obtain ⟨g, hg⟩ := exists_forall_fixedDegree_eq_one (ρ := σ) (σ := ρ) (fun H ↦ (h H).symm)
    fun 𝔉 H h𝔉 hH' hi g hg ↦ by
      have hc (L) : fixedDegree (compMap f g) L = fixedDegree g L := by
        rw [fixedDegree_compMap (h L).symm (h L), hf, one_mul]
      have h1 := fixedDegree_modEq_of_family (fun _ ↦ rfl) (compMap f g) (idMap σ) hi h𝔉 hH'
        fun L hL ↦ by rw [hc, hg L hL, fixedDegree_idMap]
      rwa [hc, fixedDegree_idMap] at h1
  refine ⟨g, hg, isGHomotopic_of_fixedDegree_eq (fun _ ↦ rfl) fun H ↦ ?_,
    isGHomotopic_of_fixedDegree_eq (fun _ ↦ rfl) fun H ↦ ?_⟩
  · rw [fixedDegree_compMap (h H) (h H).symm, hf, hg, fixedDegree_idMap, one_mul]
  · rw [fixedDegree_compMap (h H).symm (h H), hf, hg, fixedDegree_idMap, one_mul]

section Sum

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
  {τ : G →* (U ≃ₗᵢ[ℂ] U)}

omit [Finite G] [FiniteDimensional ℂ V] [FiniteDimensional ℂ U] in
/-- The isotropy groups of `S(V)` are isotropy groups of `S(V ⊕ U)`. -/
theorem isotropyTypes_sumRep {H : Subgroup G} (hH : H ∈ isotropyTypes G (Sphere ρ)) :
    H ∈ isotropyTypes G (Sphere (sumRep ρ τ)) := by
  obtain ⟨x, rfl⟩ := hH
  let y : Sphere (sumRep ρ τ) := ⟨WithLp.toLp 2 ((x : V), (0 : U)), by
    rw [mem_sphere_zero_iff_norm, WithLp.norm_toLp_fst]
    exact Sphere.norm_coe x⟩
  refine ⟨y, Subgroup.ext fun g ↦ ?_⟩
  rw [mem_stabilizer_iff, mem_stabilizer_iff]
  constructor
  · intro h
    exact Sphere.ext (congrArg (fun z : Sphere (sumRep ρ τ) ↦ (z : WithLp 2 (V × U)).fst) h)
  · intro h
    refine Sphere.ext (congrArg (WithLp.toLp 2) (Prod.ext ?_ (map_zero (τ g))))
    exact congrArg (fun z : Sphere ρ ↦ (z : V)) h

/-- **Cancellation of a summand** for a finite group (tom Dieck, II(5.19), Exercise 2). If there is
a `G`-map `f : S(V ⊕ U) → S(W ⊕ U)` with `d(f^H) = 1` for all `H`, then there is a `G`-map
`g : S(V) → S(W)` with `d(g^H) = 1` for all `H`. -/
theorem exists_forall_fixedDegree_eq_one_of_sum
    (f : EquivariantMap G (Sphere (sumRep ρ τ)) (Sphere (sumRep σ τ)))
    (hf : ∀ H, fixedDegree f H = 1) :
    ∃ g : EquivariantMap G (Sphere ρ) (Sphere σ), ∀ H, fixedDegree g H = 1 := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have h' (H) : finrank ℂ (fixed (sumRep ρ τ) H) = finrank ℂ (fixed (sumRep σ τ) H) :=
    finrank_fixed_eq_of_fixedDegree_ne_zero (by rw [hf]; exact one_ne_zero)
  have h (H) : finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H) := by
    have := h' H
    rwa [finrank_fixed_sumRep, finrank_fixed_sumRep, Nat.add_right_cancel_iff] at this
  refine exists_forall_fixedDegree_eq_one h fun 𝔉 H h𝔉 hH' hi g hg ↦ ?_
  have hj (L) : fixedDegree (joinMap g (idMap τ)) L = fixedDegree g L := by
    rw [fixedDegree_joinMap (h L) rfl, fixedDegree_idMap, mul_one]
  have h1 := fixedDegree_modEq_of_family h' (joinMap g (idMap τ)) f
    (isotropyTypes_sumRep hi) h𝔉 hH' fun L hL ↦ by rw [hj, hg L hL, hf]
  rwa [hj, hf] at h1

end Sum

end TopComb.UnitaryRep
