module

public import Mathlib.Analysis.Convex.Contractible
public import PaperLib.AlgebraicTopology.PersistentHomology.SimplicialFiltration
public import TopComb.EquivariantRetracts.Basic
public import TopComb.Nerve.CofibrationNerve
public import TopComb.Nerve.Polyhedron

/-!
# The nerve theorem for finite closed convex covers

Let `A i` be finitely many closed convex subsets of a finite-dimensional real normed space `E`.

* `TopComb.IsENR.hasHomotopyExtensionProperty`: a closed subset `A` of a metrizable space `X` has
  the homotopy extension property if `{0} × X ∪ I × A` is a Euclidean neighbourhood retract.
* `TopComb.isENR_iUnion_of_convex`: the union `⋃ i, A i` is a Euclidean neighbourhood retract, since
  a small ball around one of its points meets the union in a star-shaped set.
* `TopComb.Nerve.nonempty_homotopyEquiv_iUnion_of_convex`: **the union `⋃ i, A i` is homotopy
  equivalent to the nerve of the cover.** Some of the sets may be empty; then they are not vertices
  of the nerve.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Subsection 9.1.6, p. 135.
* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, Theorem 10.6.
-/

@[expose] public section

noncomputable section

open Set Topology Metric TopologicalSpace TauCeti
open scoped unitInterval ContinuousMap

namespace TopComb

/-- **Extension from Euclidean neighbourhood retracts.** A Euclidean neighbourhood retract that is a
closed subset `D` of a normal space `Y` is a retract of an open neighbourhood. -/
theorem IsENR.exists_retraction_of_isClosed {Y : Type*} [TopologicalSpace Y] [NormalSpace Y]
    {D : Set Y} (hD : IsClosed D) (h : IsENR D) :
    ∃ U : Set Y, IsOpen U ∧ D ⊆ U ∧ ∃ r : U → D, Continuous r ∧ ∀ u : U, ∀ hu : (u : Y) ∈ D,
      r u = ⟨u, hu⟩ := by
  rcases h with h | ⟨N, e, V, r, he, hV, heV, hr, hre⟩
  · exact ⟨∅, isOpen_empty, fun x hx => (h.false ⟨x, hx⟩).elim, fun u => u.2.elim,
      continuous_of_const fun x => x.2.elim, fun u => u.2.elim⟩
  · obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hD (⟨e, he.continuous⟩ : C(D, _))
    have hg' : ∀ x : D, g x = e x := fun x => congrArg (fun f : C(D, _) => f x) hg
    refine ⟨g ⁻¹' V, hV.preimage g.continuous, fun x hx => ?_, fun u => r (g u), ?_, fun u hu => ?_⟩
    · exact mem_preimage.2 (hg' ⟨x, hx⟩ ▸ heV (mem_range_self _))
    · exact hr.comp_continuous (g.continuous.comp continuous_subtype_val) fun u => u.2
    · exact (congrArg r (hg' ⟨u, hu⟩)).trans (hre _)

/-- A closed subset `A` of a metrizable space `X` has the homotopy extension property if the space
`{0} × X ∪ I × A` is a Euclidean neighbourhood retract. -/
theorem IsENR.hasHomotopyExtensionProperty {X : Type*} [TopologicalSpace X] [MetrizableSpace X]
    {A : Set X} (hA : IsClosed A) (h : IsENR (cylinderExtensionDomain A)) :
    HasHomotopyExtensionProperty A := by
  have hD : IsClosed (cylinderExtensionDomain A) := by
    have : cylinderExtensionDomain A = Prod.fst ⁻¹' {0} ∪ Prod.snd ⁻¹' A :=
      ext fun _ => mem_cylinderExtensionDomain_iff
    rw [this]
    exact (isClosed_singleton.preimage continuous_fst).union (hA.preimage continuous_snd)
  obtain ⟨U, hU, hDU, r, hr, hrD⟩ := h.exists_retraction_of_isClosed hD
  -- a neighbourhood `V` of `A` with `I × V ⊆ U`
  let V : Set X := {x | ∀ t : I, (t, x) ∈ U}
  have hV : IsOpen V := by
    have : Vᶜ = Prod.snd '' Uᶜ := by
      ext x
      simp only [V, mem_compl_iff, mem_ofPred_eq, not_forall, mem_image, Prod.exists]
      exact ⟨fun ⟨t, ht⟩ => ⟨t, x, ht, rfl⟩, fun ⟨t, _, ht, h⟩ => ⟨t, h ▸ ht⟩⟩
    rw [← isClosed_compl_iff, this]
    exact isClosedMap_snd_of_compactSpace _ hU.isClosed_compl
  have hAV : A ⊆ V := fun x hx t => hDU (mem_cylinderExtensionDomain_iff.2 (Or.inr hx))
  obtain ⟨φ, hφ0, hφ1, hφ⟩ := exists_continuous_zero_one_of_isClosed hV.isClosed_compl hA
    (disjoint_compl_left_iff_subset.2 hAV)
  let c : X → I := fun x => ⟨φ x, hφ x⟩
  have hc : Continuous c := φ.continuous.subtype_mk _
  have hmem : ∀ p : I × X, (p.1 * c p.2, p.2) ∈ U := by
    rintro ⟨t, x⟩
    by_cases hx : x ∈ V
    · exact hx _
    · refine hDU (mem_cylinderExtensionDomain_iff.2 (Or.inl ?_))
      have : c x = 0 := Subtype.ext (hφ0 hx)
      simp [this]
  let R : C(I × X, I × X) := ⟨fun p => r ⟨(p.1 * c p.2, p.2), hmem p⟩,
    continuous_subtype_val.comp (hr.comp (by fun_prop))⟩
  refine hasHomotopyExtensionProperty_of_retraction hA (r := R) (fun p => (r _).2) fun p hp => ?_
  have hp' : (p.1 * c p.2, p.2) = p := by
    rcases mem_cylinderExtensionDomain_iff.1 hp with hp | hp
    · exact Prod.ext (by simp [hp]) rfl
    · have : c p.2 = 1 := Subtype.ext (hφ1 hp)
      exact Prod.ext (by simp [this]) rfl
  have := hrD ⟨(p.1 * c p.2, p.2), hmem p⟩ (by
    change (p.1 * c p.2, p.2) ∈ _
    rwa [hp'])
  exact (congrArg Subtype.val this).trans hp'

section Convex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {κ : Type*} [Finite κ]

/-- **A finite union of closed convex subsets** of a finite-dimensional real normed space is a
Euclidean neighbourhood retract. -/
theorem isENR_iUnion_of_convex {A : κ → Set E} (hcl : ∀ i, IsClosed (A i))
    (hconv : ∀ i, Convex ℝ (A i)) : IsENR ↥(⋃ i, A i) := by
  have hX : IsClosed (⋃ i, A i) := isClosed_iUnion_of_finite hcl
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  refine isENR_iff.2 ⟨inferInstance, inferInstance, hX.locallyCompactSpace,
    ⟨Module.finrank ℝ E, ?_⟩, ?_⟩
  · let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := toEuclidean
    exact (e.toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal).hasCoveringDimLE
      (hasCoveringDimLE_euclideanSpace _)
  · rintro ⟨x, hx⟩ U hU
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
    -- a ball that meets only the sets containing `x`
    have h1 : ∀ᶠ y in 𝓝 x, ∀ i, y ∈ A i → x ∈ A i := by
      refine Filter.eventually_all.2 fun i => ?_
      by_cases hi : x ∈ A i
      · exact .of_forall fun _ _ => hi
      · filter_upwards [(hcl i).isOpen_compl.mem_nhds hi] with y hy h using (hy h).elim
    obtain ⟨δ, hδ, hδx⟩ := Metric.eventually_nhds_iff_ball.1 h1
    let V : Set ↥(⋃ i, A i) := ball ⟨x, hx⟩ (min ε δ)
    have hVU : V ⊆ U := (ball_subset_ball (min_le_left _ _)).trans hεU
    have hstar : ∀ y : V, ∀ t : I, (1 - (t : ℝ)) • (y.1.1 : E) + (t : ℝ) • x ∈ ⋃ i, A i ∧
        (1 - (t : ℝ)) • (y.1.1 : E) + (t : ℝ) • x ∈ ball x (min ε δ) := by
      intro y t
      have hy : y.1.1 ∈ ball x (min ε δ) := y.2
      obtain ⟨i, hi⟩ := mem_iUnion.1 y.1.2
      have hxi := hδx _ (ball_subset_ball (min_le_right _ _) hy) i hi
      have h0 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
      exact ⟨mem_iUnion.2 ⟨i, hconv i hi hxi h0 t.2.1 (by ring)⟩,
        convex_ball x _ hy (mem_ball_self (lt_min hε hδ)) h0 t.2.1 (by ring)⟩
    refine ⟨V, hVU, ball_mem_nhds _ (lt_min hε hδ), ⟨⟨x, hx⟩, mem_of_mem_nhds hU⟩, ⟨?_⟩⟩
    refine
      { toFun := fun p => ⟨⟨(1 - (p.1 : ℝ)) • (p.2.1.1 : E) + (p.1 : ℝ) • x, (hstar p.2 p.1).1⟩,
          hVU (hstar p.2 p.1).2⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun y => Subtype.ext (Subtype.ext (by simp))
        map_one_left := fun y => Subtype.ext (Subtype.ext (by simp)) }

/-- **Convex pairs are cofibrations.** Let `X` be a finite union of closed convex subsets of a
finite-dimensional real normed space. A closed convex subset `C ⊆ X` has the homotopy extension
property in `X`. -/
theorem hasHomotopyExtensionProperty_of_convex {A : κ → Set E} (hcl : ∀ i, IsClosed (A i))
    (hconv : ∀ i, Convex ℝ (A i)) {C : Set E} (hC : IsClosed C) (hC' : Convex ℝ C)
    (hCA : C ⊆ ⋃ i, A i) :
    HasHomotopyExtensionProperty (Subtype.val ⁻¹' C : Set ↥(⋃ i, A i)) := by
  refine IsENR.hasHomotopyExtensionProperty (hC.preimage continuous_subtype_val) ?_
  -- the space `{0} × X ∪ I × C` as a union of convex sets in `ℝ × E`
  let B : Option κ → Set (ℝ × E) := fun o => o.elim (Icc 0 1 ×ˢ C) fun i => {0} ×ˢ A i
  have hB : IsENR ↥(⋃ o, B o) := by
    refine isENR_iUnion_of_convex ?_ ?_
    · rintro (_ | i)
      exacts [isClosed_Icc.prod hC, isClosed_singleton.prod (hcl i)]
    · rintro (_ | i)
      exacts [(convex_Icc 0 1).prod hC', (convex_singleton 0).prod (hconv i)]
  let f : I × ↥(⋃ i, A i) → ℝ × E := fun p => (p.1, p.2)
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
  have himg : f '' cylinderExtensionDomain (Subtype.val ⁻¹' C) = ⋃ o, B o := by
    ext ⟨t, x⟩
    rw [iUnion_option]
    constructor
    · rintro ⟨⟨s, y⟩, h, hsy⟩
      rcases mem_cylinderExtensionDomain_iff.1 h with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsy
        obtain ⟨i, hi⟩ := mem_iUnion.1 y.2
        exact Or.inr (mem_iUnion.2 ⟨i, congrArg Subtype.val h, hi⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsy
        exact Or.inl ⟨s.2, h⟩
    · rintro (⟨ht, hx⟩ | h)
      · exact ⟨(⟨t, ht⟩, ⟨x, hCA hx⟩),
          mem_cylinderExtensionDomain_iff.2 (Or.inr hx), rfl⟩
      · obtain ⟨i, ht, hx⟩ := mem_iUnion.1 h
        obtain rfl : t = 0 := ht
        exact ⟨(0, ⟨x, mem_iUnion.2 ⟨i, hx⟩⟩),
          mem_cylinderExtensionDomain_iff.2 (Or.inl rfl), rfl⟩
  exact hB.of_homeomorph ((Homeomorph.setCongr himg.symm).trans (hf.homeomorphImage _).symm)

namespace Nerve

/-- **The nerve theorem for finite closed convex covers.** Let `A i`, for `i` in a finite set, be
closed convex subsets of a finite-dimensional real normed space. Their union is homotopy equivalent
to the nerve: the complex of the nonempty sets of indices `σ` for which `⋂ i ∈ σ, A i` is nonempty.
The sets `A i` that are empty are not vertices of the nerve. -/
theorem nonempty_homotopyEquiv_iUnion_of_convex {A : κ → Set E} (hcl : ∀ i, IsClosed (A i))
    (hconv : ∀ i, Convex ℝ (A i)) :
    Nonempty (↥(⋃ i, A i) ≃ₕ Poly (PreAbstractSimplicialComplex.nerve univ A)) := by
  classical
  let B : {i // (A i).Nonempty} → Set E := fun i => A i
  have hX : ⋃ i, A i = ⋃ i, B i := by
    ext x
    simp only [mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ => ⟨⟨i, ⟨x, hi⟩⟩, hi⟩, fun ⟨i, hi⟩ => ⟨i, hi⟩⟩
  let C : {i // (A i).Nonempty} → Set ↥(⋃ i, B i) := fun i => Subtype.val ⁻¹' B i
  have hC : ∀ i, (C i).Nonempty := fun i =>
    ⟨⟨i.2.some, mem_iUnion.2 ⟨i, i.2.some_mem⟩⟩, i.2.some_mem⟩
  have hCJ : ∀ J : Finset {i // (A i).Nonempty}, ⋂ i ∈ J, C i = Subtype.val ⁻¹' ⋂ i ∈ J, B i :=
    fun J => by simp only [C, preimage_iInter]
  have hsub : ∀ J : Finset {i // (A i).Nonempty}, J.Nonempty → ⋂ i ∈ J, B i ⊆ ⋃ i, B i :=
    fun J ⟨j, hj⟩ x hx => mem_iUnion.2 ⟨j, mem_iInter₂.1 hx j hj⟩
  have hclJ : ∀ J : Finset {i // (A i).Nonempty}, IsClosed (⋂ i ∈ J, B i) :=
    fun J => isClosed_biInter fun i _ => hcl i
  have hconvJ : ∀ J : Finset {i // (A i).Nonempty}, Convex ℝ (⋂ i ∈ J, B i) :=
    fun J => convex_iInter₂ fun i _ => hconv i
  obtain ⟨e, -⟩ := exists_homotopyEquiv_nerve_of_isClosed hC
    (fun i => (hcl i).preimage continuous_subtype_val)
    (by
      ext x
      obtain ⟨i, hi⟩ := mem_iUnion.1 x.2
      exact iff_of_true (mem_iUnion.2 ⟨i, hi⟩) (mem_univ x))
    (fun J hJ => by
      rw [hCJ]
      exact hasHomotopyExtensionProperty_of_convex (A := B) (fun i => hcl i) (fun i => hconv i)
        (hclJ J) (hconvJ J) (hsub J hJ))
    (fun J hJ hne => by
      rw [hCJ] at hne ⊢
      have h1 : Subtype.val '' (Subtype.val ⁻¹' (⋂ i ∈ J, B i) : Set ↥(⋃ i, B i)) =
          ⋂ i ∈ J, B i := by
        rw [Subtype.image_preimage_coe, inter_eq_right.2 (hsub J hJ)]
      have := (hconvJ J).contractibleSpace (hne.elim fun x hx => ⟨x.1, hx⟩)
      exact ((IsEmbedding.subtypeVal.homeomorphImage _).trans
        (Homeomorph.setCongr h1)).contractibleSpace)
  have hN : (AbstractSimplicialComplex.nerve C hC).toPreAbstractSimplicialComplex.map
      (Function.Embedding.subtype fun i => (A i).Nonempty) =
      PreAbstractSimplicialComplex.nerve univ A := by
    refine SetLike.ext fun ρ => ?_
    rw [PreAbstractSimplicialComplex.mem_map_iff, PreAbstractSimplicialComplex.mem_nerve_iff]
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      obtain ⟨hne, x, hx⟩ := AbstractSimplicialComplex.mem_nerve_iff.1 hτ
      refine ⟨hne.image _, subset_univ _, x.1, mem_iInter₂.2 fun i hi => ?_⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
      exact mem_iInter₂.1 hx j hj
    · rintro ⟨hne, -, x, hx⟩
      have hx' : ∀ i ∈ ρ, x ∈ A i := mem_iInter₂.1 hx
      have h2 : (ρ.subtype fun i => (A i).Nonempty).map (Function.Embedding.subtype _) = ρ :=
        Finset.subtype_map_of_mem fun i hi => ⟨x, hx' i hi⟩
      refine ⟨ρ.subtype fun i => (A i).Nonempty, AbstractSimplicialComplex.mem_nerve_iff.2
        ⟨?_, ?_⟩, by rw [← Finset.map_eq_image, h2]⟩
      · rw [← Finset.map_nonempty (f := Function.Embedding.subtype _), h2]
        exact hne
      · obtain ⟨i, hi⟩ := hne
        exact ⟨⟨x, mem_iUnion.2 ⟨⟨i, ⟨x, hx' i hi⟩⟩, hx' i hi⟩⟩,
          mem_iInter₂.2 fun j hj => hx' j (Finset.mem_subtype.1 hj)⟩
  exact ⟨(Homeomorph.setCongr hX).toHomotopyEquiv.trans (e.trans
    ((realizationHomeomorph _).trans ((relabelHomeomorph _ (Function.Embedding.subtype _)).trans
      (congrHomeomorph hN))).toHomotopyEquiv)⟩

end Nerve

end Convex

end TopComb
