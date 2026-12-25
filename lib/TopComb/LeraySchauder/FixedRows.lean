module

public import TopComb.Index.OrbitDegree.Model
public import PaperLib.Analysis.BrouwerDegree.Basic
import TopComb.Obstruction.DegreeCalculus

/-!
# Degrees of an equivariant map on the fixed vectors of subgroups

A group `G` acts by linear isometries `τ` on a Euclidean space `V` and `ρ` on a Euclidean space `W`.
An equivariant map `Φ` takes the vectors of `V` fixed by a subgroup `H` to vectors of `W` fixed by
`H`. If the two spaces of fixed vectors have the same dimension, a linear isomorphism `L` between
them turns the restriction of `Φ` into a self-map of `V^H`, with a Brouwer degree. A different
choice of `L` changes the degree by the sign of a determinant.

* `TopComb.LeraySchauder.isotropyGroup τ x`: the isotropy group of a point;
* `TopComb.LeraySchauder.rowMap L Φ`: the map `L⁻¹ ∘ Φ` on `V^H`;
* `TopComb.LeraySchauder.rowDegree L Φ U`: its Brouwer degree at zero on `U ∩ V^H`.
-/

@[expose] public section

noncomputable section

open Set Metric Module TauCeti TopComb.OrbitDegree

namespace TopComb.LeraySchauder

section Isotropy

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The isotropy group of a point under an action by linear isometries. -/
def isotropyGroup (τ : G →* (V ≃ₗᵢ[ℝ] V)) (x : V) : Subgroup G where
  carrier := {g | τ g x = x}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    change τ (a * b) x = x
    rw [map_mul]
    change τ a (τ b x) = x
    rw [show τ b x = x from hb, show τ a x = x from ha]
  inv_mem' := fun {a} ha => by
    change τ a⁻¹ x = x
    rw [map_inv]
    exact (τ a).symm_apply_eq.2 (show τ a x = x from ha).symm

theorem mem_isotropyGroup {τ : G →* (V ≃ₗᵢ[ℝ] V)} {x : V} {g : G} :
    g ∈ isotropyGroup τ x ↔ τ g x = x := Iff.rfl

theorem isotropyGroup_apply (τ : G →* (V ≃ₗᵢ[ℝ] V)) (g : G) (x : V) :
    isotropyGroup τ (τ g x) = (isotropyGroup τ x).map (MulAut.conj g).toMonoidHom := by
  have hmul (a b : G) (y : V) : τ (a * b) y = τ a (τ b y) := by rw [map_mul]; rfl
  ext k
  rw [Subgroup.mem_map_equiv]
  change τ k (τ g x) = τ g x ↔ τ ((MulAut.conj g).symm k) x = x
  rw [MulAut.conj_symm_apply, hmul, hmul, map_inv]
  exact (τ g).symm_apply_eq.symm

theorem isotropyGroup_zero (τ : G →* (V ≃ₗᵢ[ℝ] V)) : isotropyGroup τ 0 = ⊤ :=
  eq_top_iff.2 fun g _ => map_zero (τ g)

/-- The isotropy group is constant along open rays. -/
theorem isotropyGroup_smul (τ : G →* (V ≃ₗᵢ[ℝ] V)) {t : ℝ} (ht : t ≠ 0) (x : V) :
    isotropyGroup τ (t • x) = isotropyGroup τ x := by
  ext g
  rw [mem_isotropyGroup, mem_isotropyGroup, map_smul]
  exact smul_right_injective V ht |>.eq_iff

end Isotropy

variable {G V W : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] {τ : G →* (V ≃ₗᵢ[ℝ] V)} {ρ : G →* (W ≃ₗᵢ[ℝ] W)}

theorem mem_fixedVec_iff_le_isotropyGroup {H : Subgroup G} {x : V} :
    x ∈ fixedVec τ H ↔ H ≤ isotropyGroup τ x := Iff.rfl

/-- An equivariant map takes fixed vectors to fixed vectors. -/
theorem map_mem_fixedVec {H : Subgroup G} {Φ : V → W} {x : V} (hx : x ∈ fixedVec τ H)
    (h : ∀ g, Φ (τ g x) = ρ g (Φ x)) : Φ x ∈ fixedVec ρ H := fun g hg => by
  rw [← h, hx g hg]

/-- Translation by `g` takes the vectors fixed by `K` to vectors fixed by `H` if
`g⁻¹ H g ≤ K`. -/
theorem apply_mem_fixedVec {H K : Subgroup G} {g : G} (hg : ∀ a ∈ H, g⁻¹ * a * g ∈ K) {u : V}
    (hu : u ∈ fixedVec τ K) : τ g u ∈ fixedVec τ H := fun a ha => by
  have h := hu _ (hg a ha)
  rw [rep_mul_apply, rep_mul_apply] at h
  have h1 := congrArg (τ g) h
  rwa [rep_apply_inv_self] at h1

variable [FiniteDimensional ℝ W] {H : Subgroup G}

/-- The restriction of `Φ` to the vectors fixed by `H`, composed with the inverse of an isomorphism
`L` of the two spaces of fixed vectors. The values of `Φ` on `V^H` are meant to lie in `W^H`. The
orthogonal projection to `W^H` in the definition gives a meaning to the expression in general. -/
def rowMap (L : fixedVec τ H ≃L[ℝ] fixedVec ρ H) (Φ : V → W) (x : fixedVec τ H) : fixedVec τ H :=
  L.symm ((fixedVec ρ H).orthogonalProjectionOnto (Φ x))

variable (L : fixedVec τ H ≃L[ℝ] fixedVec ρ H) {Φ Ψ : V → W} {U : Set V}

theorem rowMap_eq_of_mem {x : fixedVec τ H} (h : Φ x ∈ fixedVec ρ H) :
    rowMap L Φ x = L.symm ⟨Φ x, h⟩ := by
  rw [rowMap]
  congr 1
  exact (fixedVec ρ H).orthogonalProjectionOnto_mem_subspace_eq_self ⟨Φ x, h⟩

theorem rowMap_eq_zero_iff {x : fixedVec τ H} (h : Φ x ∈ fixedVec ρ H) :
    rowMap L Φ x = 0 ↔ Φ x = 0 := by
  rw [rowMap_eq_of_mem L h, map_eq_zero_iff _ L.symm.injective, Subtype.ext_iff]
  rfl

theorem continuousOn_rowMap (h : ContinuousOn Φ U) :
    ContinuousOn (rowMap L Φ) (((↑) : fixedVec τ H → V) ⁻¹' U) :=
  L.symm.continuous.comp_continuousOn
    ((fixedVec ρ H).orthogonalProjectionOnto.continuous.comp_continuousOn
      (h.comp continuous_subtype_val.continuousOn fun _ hx => hx))

theorem continuousOn_rowMap_closure (h : ContinuousOn Φ (closure U)) :
    ContinuousOn (rowMap L Φ) (closure (((↑) : fixedVec τ H → V) ⁻¹' U)) :=
  (continuousOn_rowMap L h).mono (continuous_subtype_val.closure_preimage_subset U)

theorem isBounded_preimage_coe {F : Submodule ℝ V} (hb : Bornology.IsBounded U) :
    Bornology.IsBounded (((↑) : F → V) ⁻¹' U) :=
  F.subtypeₗᵢ.isometry.antilipschitzWith.isBounded_preimage hb

variable [FiniteDimensional ℝ V]

/-- **The degree on the fixed vectors.** The Brouwer degree at zero, on the part of `U` in `V^H`, of
the restriction of `Φ` to `V^H`, where `W^H` is identified with `V^H` by `L`. -/
def rowDegree (Φ : V → W) (U : Set V) : ℤ :=
  brouwerDegree (rowMap L Φ) (((↑) : fixedVec τ H → V) ⁻¹' U) 0

theorem rowDegree_congr (h : EqOn Φ Ψ U) : rowDegree L Φ U = rowDegree L Ψ U :=
  brouwerDegree_congr_on fun x hx => by simp only [rowMap, h hx]

theorem isCompact_zeros_rowMap (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hc : ContinuousOn Φ (closure U)) (he : ∀ x ∈ closure U, ∀ g, Φ (τ g x) = ρ g (Φ x))
    (h0 : ∀ x ∈ frontier U, Φ x ≠ 0) :
    IsCompact {x ∈ ((↑) : fixedVec τ H → V) ⁻¹' U | rowMap L Φ x = 0} := by
  refine isCompact_zeros_of_notMem_image_frontier (hU.preimage continuous_subtype_val)
    (isBounded_preimage_coe hb) (continuousOn_rowMap_closure L hc) ?_
  rintro ⟨x, hx, h⟩
  have hx' := continuous_subtype_val.frontier_preimage_subset U hx
  exact h0 x hx' ((rowMap_eq_zero_iff L
    (map_mem_fixedVec x.2 (he x (frontier_subset_closure hx')))).1 h)

/-- The degree depends only on the values on the frontier. -/
theorem rowDegree_congr_frontier (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hΦ : ContinuousOn Φ (closure U)) (hΨ : ContinuousOn Ψ (closure U))
    (he : ∀ x ∈ frontier U, ∀ g, Φ (τ g x) = ρ g (Φ x)) (h0 : ∀ x ∈ frontier U, Φ x ≠ 0)
    (h : EqOn Φ Ψ (frontier U)) : rowDegree L Φ U = rowDegree L Ψ U := by
  refine brouwerDegree_eq_of_segment_ne (hU.preimage continuous_subtype_val)
    (isBounded_preimage_coe hb) (continuousOn_rowMap_closure L hΦ)
    (continuousOn_rowMap_closure L hΨ) fun t _ x hx => ?_
  have hx' := continuous_subtype_val.frontier_preimage_subset U hx
  have h1 : rowMap L Ψ x = rowMap L Φ x := by simp only [rowMap, h hx']
  rw [h1, ← add_smul, sub_add_cancel, one_smul, ne_eq,
    rowMap_eq_zero_iff L (map_mem_fixedVec x.2 (he x hx'))]
  exact h0 x hx'

/-- **Additivity.** -/
theorem rowDegree_eq_add {U₁ U₂ : Set V} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hΦ : ContinuousOn Φ (closure U)) (he : ∀ x ∈ closure U, ∀ g, Φ (τ g x) = ρ g (Φ x))
    (h0 : ∀ x ∈ frontier U, Φ x ≠ 0) (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (h₁ : U₁ ⊆ U)
    (h₂ : U₂ ⊆ U) (hcov : ∀ x ∈ U, Φ x = 0 → x ∈ U₁ ∪ U₂) (hd : Disjoint U₁ U₂) :
    rowDegree L Φ U = rowDegree L Φ U₁ + rowDegree L Φ U₂ := by
  refine TopComb.brouwerDegree_eq_add (hU.preimage continuous_subtype_val)
    (hU₁.preimage continuous_subtype_val) (hU₂.preimage continuous_subtype_val)
    (preimage_mono h₁) (preimage_mono h₂)
    ((continuousOn_rowMap_closure L hΦ).mono subset_closure)
    (isCompact_zeros_rowMap L hU hb hΦ he h0) (fun x hx h => ?_)
    fun x hx hx' => (disjoint_left.1 hd hx hx').elim
  exact hcov x hx ((rowMap_eq_zero_iff L
    (map_mem_fixedVec x.2 (he x (subset_closure hx)))).1 h)

/-- The degree is zero if there are no zeros among the vectors fixed by `H`. -/
theorem rowDegree_eq_zero_of_forall_ne (he : ∀ x ∈ U, ∀ g, Φ (τ g x) = ρ g (Φ x))
    (h0 : ∀ x ∈ U, x ∈ fixedVec τ H → Φ x ≠ 0) : rowDegree L Φ U = 0 :=
  brouwerDegree_eq_zero_of_forall_ne fun x hx h =>
    h0 x hx x.2 ((rowMap_eq_zero_iff L (map_mem_fixedVec x.2 (he x hx))).1 h)

/-- **Excision.** Only a neighbourhood of the zeros matters. -/
theorem rowDegree_eq_of_subset {U₁ : Set V} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hΦ : ContinuousOn Φ (closure U)) (he : ∀ x ∈ closure U, ∀ g, Φ (τ g x) = ρ g (Φ x))
    (h0 : ∀ x ∈ frontier U, Φ x ≠ 0) (hU₁ : IsOpen U₁) (h₁ : U₁ ⊆ U)
    (hcov : ∀ x ∈ U, Φ x = 0 → x ∈ U₁) : rowDegree L Φ U = rowDegree L Φ U₁ := by
  rw [rowDegree_eq_add L hU hb hΦ he h0 hU₁ isOpen_empty h₁ (empty_subset _)
    (fun x hx h => Or.inl (hcov x hx h)) (disjoint_empty _),
    rowDegree_eq_zero_of_forall_ne L (U := ∅) (by simp) (by simp), add_zero]

/-- **Additivity for finitely many disjoint open sets.** -/
theorem rowDegree_biUnion {J : Type*} (s : Finset J) {B : J → Set V} (hB : ∀ j ∈ s, IsOpen (B j))
    (hb : ∀ j ∈ s, Bornology.IsBounded (B j)) (hd : (s : Set J).PairwiseDisjoint B)
    (hΦ : Continuous Φ) (he : ∀ x g, Φ (τ g x) = ρ g (Φ x))
    (h0 : ∀ j ∈ s, ∀ x ∈ frontier (B j), Φ x ≠ 0) :
    rowDegree L Φ (⋃ j ∈ s, B j) = ∑ j ∈ s, rowDegree L Φ (B j) := by
  classical
  have key : ∀ t ⊆ s, (∀ x ∈ frontier (⋃ j ∈ t, B j), Φ x ≠ 0) ∧
      rowDegree L Φ (⋃ j ∈ t, B j) = ∑ j ∈ t, rowDegree L Φ (B j) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨by simp, ?_⟩
      rw [Finset.sum_empty]
      exact rowDegree_eq_zero_of_forall_ne L (fun x _ => he x) (by simp)
    | insert j t hj ih =>
      intro ht
      have hjs := ht (Finset.mem_insert_self j t)
      have hts : t ⊆ s := fun i hi => ht (Finset.mem_insert_of_mem hi)
      obtain ⟨h1, h2⟩ := ih hts
      rw [Finset.set_biUnion_insert, Finset.sum_insert hj, ← h2]
      have h3 : ∀ x ∈ frontier (B j ∪ ⋃ i ∈ t, B i), Φ x ≠ 0 := fun x hx =>
        (frontier_union_subset _ _ hx).elim (fun h => h0 j hjs x h.1) fun h => h1 x h.2
      have h4 : IsOpen (⋃ i ∈ t, B i) := isOpen_biUnion fun i hi => hB i (hts hi)
      refine ⟨h3, rowDegree_eq_add L ((hB j hjs).union h4) ((hb j hjs).union
        ((Bornology.isBounded_biUnion_finset t).2 fun i hi => hb i (hts hi))) hΦ.continuousOn
        (fun x _ => he x) h3 (hB j hjs) h4 subset_union_left subset_union_right
        (fun x hx _ => hx) ?_⟩
      rw [disjoint_iUnion₂_right]
      exact fun i hi => hd hjs (hts hi) fun h => hj (h ▸ hi)
  exact (key s subset_rfl).2

end TopComb.LeraySchauder
