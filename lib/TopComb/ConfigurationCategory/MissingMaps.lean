module

public import TopComb.ConfigurationCategory.OrbitCovering
public import TopComb.Index.GroupGenusJoin
public import Mathlib.GroupTheory.CosetCover
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Topology.Homotopy.LusternikSchnirelmann.Category

@[expose] public section

/-!
# Lower bounds for the category from missing equivariant maps

Let a finite group `G` act on a normal space `X`, and let `W` be a real representation of `G` of the
dimension `d`. If `X` is covered by the translates of `n ≤ d` open slices, then there is a `G`-map
`X → W ∖ 0` (`exists_equivariant_ne_zero_of_genusLE`): `X` maps to the join `G^{*n}`, and
`∑ x_{i,g} • g ↦ ∑ x_{i,g} • g wᵢ` has no zeros on the join if `w₁, …, wₙ ∈ W` are chosen such that
`g₁ w₁, …, gₙ wₙ` are linearly independent for all `g₁, …, gₙ ∈ G`
(`exists_linearIndependent_translates`).

* `finrank_lt_genus`: if there is no `G`-map `X → W ∖ 0`, then the genus of `X` is at least `d + 1`;
* `finrank_lt_lsCategoryCount`, `finrank_le_normalizedLSCategory`: **if there is no `G`-map from `X`
  to `W ∖ 0`, then the Lusternik–Schnirelmann category of `Y/G` is at least `d` for every free
  Hausdorff `G`-space `Y` with a `G`-map `X → Y`**, in particular for `Y = X`;
* `finrank_le_normalizedLSCategory_of_sphere`: the same for the unit sphere `S(W)` of an orthogonal
  representation.

The lower bounds are part of a theorem in Section 5 of P. V. M. Blagojević, W. Lück and
G. M. Ziegler. The proof there uses equivariant obstruction theory and assumes that a `p`-Sylow
subgroup of `G` preserves the orientation of `S(W)` and that the torsion of the group that contains
the primary obstruction has `p`-power order. The argument with the join does not use these
hypotheses.

## References

* P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration spaces*,
  J. Topology 8 (2015), 414–456, arXiv:1207.2852.
-/

noncomputable section

open Set Topology MulAction TauCeti Module

namespace TopComb.ConfigurationCategory

variable {G : Type*} [Group G] [Finite G]

/-! ### Vectors with independent translates -/

/-- **Vectors with independent translates.** For a finite group `G` acting linearly on a real vector
space `W` and `n ≤ dim W` there are `w₁, …, wₙ` such that `g₁ w₁, …, gₙ wₙ` are linearly independent
for all `g₁, …, gₙ ∈ G`: `w_{k+1}` is chosen outside finitely many proper subspaces. -/
theorem exists_linearIndependent_translates {W : Type*} [AddCommGroup W] [Module ℝ W]
    (ρ : Representation ℝ G W) {n : ℕ} (hn : n ≤ finrank ℝ W) :
    ∃ w : Fin n → W, ∀ g : Fin n → G, LinearIndependent ℝ fun i => ρ (g i) (w i) := by
  classical
  induction n with
  | zero => exact ⟨Fin.elim0, fun g => linearIndependent_empty_type⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih (by omega)
    have := Fintype.ofFinite G
    let S : Finset (Submodule ℝ W) := Finset.univ.image fun p : (Fin n → G) × G =>
      (Submodule.span ℝ (range fun i => ρ (p.1 i) (w i))).comap (ρ p.2)
    have hS : (⊤ : Submodule ℝ W) ∉ S := fun h => by
      obtain ⟨p, -, hp⟩ := Finset.mem_image.1 h
      have h1 : Submodule.span ℝ (range fun i => ρ (p.1 i) (w i)) = ⊤ := by
        refine eq_top_iff.2 fun v _ => ?_
        have h2 : ρ p.2⁻¹ v ∈ (Submodule.span ℝ (range fun i => ρ (p.1 i) (w i))).comap (ρ p.2) :=
          hp ▸ Submodule.mem_top
        rwa [Submodule.mem_comap, ρ.self_inv_apply] at h2
      have h3 := finrank_range_le_card (R := ℝ) fun i => ρ (p.1 i) (w i)
      rw [Set.finrank, h1, finrank_top, Fintype.card_fin] at h3
      omega
    obtain ⟨v, hv⟩ : ∃ v, ∀ p : (Fin n → G) × G,
        ρ p.2 v ∉ Submodule.span ℝ (range fun i => ρ (p.1 i) (w i)) := by
      by_contra! hc
      refine Subspace.biUnion_ne_univ_of_top_notMem hS (eq_univ_of_forall fun v => ?_)
      obtain ⟨p, hp⟩ := hc v
      exact mem_iUnion₂.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ p), hp⟩
    refine ⟨Fin.snoc w v, fun g => ?_⟩
    have h : (fun i => ρ (g i) ((Fin.snoc w v : Fin (n + 1) → W) i)) =
        Fin.snoc (fun i => ρ (Fin.init g i) (w i)) (ρ (g (Fin.last n)) v) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simp [Fin.init]
    rw [h, linearIndependent_finSnoc]
    exact ⟨hw _, hv (Fin.init g, g (Fin.last n))⟩

/-! ### Maps to representations -/

variable {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

section Representation

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [ContinuousAdd W]
  [ContinuousSMul ℝ W]

/-- **Equivariant maps from a bound for the genus.** If a normal `G`-space `X` is covered by the
translates of `n ≤ dim W` open slices, then there is a `G`-map `X → W ∖ 0`. -/
theorem exists_equivariant_ne_zero_of_genusLE [NormalSpace X] (ρ : Representation ℝ G W) {n : ℕ}
    (h : GroupGenus.GenusLE G X n) (hn : n ≤ finrank ℝ W) :
    ∃ f : C(X, W), (∀ (g : G) x, f (g • x) = ρ g (f x)) ∧ ∀ x, f x ≠ 0 := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨w, hw⟩ := exists_linearIndependent_translates ρ hn
  obtain ⟨φ, hφ⟩ := h.exists_indexedJoin_map
  let K := indexedJoin (fun _ : Fin n => G)
  have hcoord (i : Fin n) (g : G) : Continuous fun x => (φ x).1 ⟨i, g⟩ :=
    ((continuous_apply (⟨i, g⟩ : Σ _ : Fin n, G)).comp
      (AbstractSimplicialComplex.continuous_realization_coe K)).comp φ.continuous
  refine ⟨⟨fun x => ∑ i, ∑ g : G, (φ x).1 ⟨i, g⟩ • ρ g (w i), continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun g _ => (hcoord i g).smul continuous_const⟩, fun g x => ?_,
    fun x h0 => ?_⟩
  · simp only [ContinuousMap.coe_mk, map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ =>
      (Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => ?_).symm
    rw [Equiv.coe_mulLeft, hφ, inv_mul_cancel_left, map_mul, mul_apply_eq_comp]
  · obtain ⟨v, hv⟩ := (mem_indexedJoin_iff.mp (K.support_mem (φ x))).1
    have huniq : ∀ i : Fin n, ∃ a : G, ∀ b, b ≠ a → (φ x).1 ⟨i, b⟩ = 0 := fun i => by
      by_cases hi : ∃ a, (φ x).1 ⟨i, a⟩ ≠ 0
      · obtain ⟨a, ha⟩ := hi
        refine ⟨a, fun b hb => ?_⟩
        by_contra hb0
        have heq := realization_support_injOn_fst (φ x) (Finsupp.mem_support_iff.mpr ha)
          (Finsupp.mem_support_iff.mpr hb0) rfl
        exact hb (congrArg (fun v : Σ _ : Fin n, G => v.2) heq.symm)
      · push Not at hi
        exact ⟨1, fun b _ => hi b⟩
    choose a ha using huniq
    have h1 : ∑ i, (φ x).1 ⟨i, a i⟩ • ρ (a i) (w i) = 0 := by
      rw [← h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (Finset.sum_eq_single (f := fun g => (φ x).1 ⟨i, g⟩ • ρ g (w i)) (a i)
        (fun b _ hb => by rw [ha i b hb, zero_smul]) fun h => absurd (Finset.mem_univ _) h).symm
    have h2 := Fintype.linearIndependent_iff.1 (hw a) _ h1 v.1
    refine Finsupp.mem_support_iff.mp hv ?_
    by_cases hva : v.2 = a v.1
    · exact (congrArg (fun b => (φ x).1 ⟨v.1, b⟩) hva).trans h2
    · exact ha v.1 v.2 hva

/-- **A lower bound for the genus**: if there is no `G`-map from a normal `G`-space `X` to `W ∖ 0`,
then the genus of `X` is at least `dim W + 1`. -/
theorem finrank_lt_genus [NormalSpace X] (ρ : Representation ℝ G W)
    (h : ¬∃ f : C(X, W), (∀ (g : G) x, f (g • x) = ρ g (f x)) ∧ ∀ x, f x ≠ 0) :
    ((finrank ℝ W + 1 : ℕ) : ℕ∞) ≤ GroupGenus.genus G X := by
  refine le_of_not_gt fun hlt => h ?_
  rw [Nat.cast_add, Nat.cast_one, ENat.lt_add_one_iff (ENat.natCast_ne_top _),
    GroupGenus.genus_le_iff] at hlt
  exact exists_equivariant_ne_zero_of_genusLE ρ hlt le_rfl

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousConstSMul G Y]

/-- **A lower bound for the Lusternik–Schnirelmann category.** Let a finite group `G` act on a
normal space `X` and freely on a Hausdorff space `Y`, let `X → Y` be a `G`-map and `W` a real
representation of `G`. If there is no `G`-map `X → W ∖ 0`, then a cover of `Y/G` by open sets with
nullhomotopic inclusions into `Y/G` has at least `dim W + 1` members. -/
theorem finrank_lt_lsCategoryCount [NormalSpace X] (hfree : IsFreeAction G Y)
    (e : EquivariantMap G X Y) (ρ : Representation ℝ G W)
    (h : ¬∃ f : C(X, W), (∀ (g : G) x, f (g • x) = ρ g (f x)) ∧ ∀ x, f x ≠ 0) :
    ((finrank ℝ W + 1 : ℕ) : ℕ∞) ≤ lsCategoryCount (orbitRel.Quotient G Y) univ :=
  (finrank_lt_genus ρ h).trans <| (GroupGenus.genus_mono e.toContinuousMap e.map_smul').trans <|
    genus_le_lsCategoryCount hfree.isQuotientCoveringMap_of_finite

/-- **A lower bound for the normalized Lusternik–Schnirelmann category**: under the hypotheses of
`finrank_lt_lsCategoryCount` the category of `Y/G` is at least `dim W`. -/
theorem finrank_le_normalizedLSCategory [NormalSpace X] (hfree : IsFreeAction G Y)
    (e : EquivariantMap G X Y) (ρ : Representation ℝ G W)
    (h : ¬∃ f : C(X, W), (∀ (g : G) x, f (g • x) = ρ g (f x)) ∧ ∀ x, f x ≠ 0) :
    (finrank ℝ W : ℕ∞) ≤ normalizedLSCategory (orbitRel.Quotient G Y) := by
  rw [normalizedLSCategory_def]
  refine ENat.le_sub_of_add_le_left ENat.one_ne_top ?_
  rw [add_comm]
  exact_mod_cast finrank_lt_lsCategoryCount hfree e ρ h

end Representation

/-! ### Unit spheres of orthogonal representations -/

section Sphere

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- For an orthogonal representation there is a `G`-map `X → W ∖ 0` if and only if there is a
`G`-map to the unit sphere `S(W)`. -/
theorem exists_equivariant_ne_zero_iff_sphere {G : Type*} [Group G] [MulAction G X]
    (ρ : G →* (W ≃ₗᵢ[ℝ] W)) :
    (∃ f : C(X, W), (∀ (g : G) x, f (g • x) = ρ g (f x)) ∧ ∀ x, f x ≠ 0) ↔
      ∃ f : C(X, Metric.sphere (0 : W) 1), ∀ (g : G) x, (f (g • x) : W) = ρ g (f x) := by
  constructor
  · rintro ⟨f, hf, h0⟩
    have hn (x : X) : ‖f x‖ ≠ 0 := norm_ne_zero_iff.2 (h0 x)
    refine ⟨⟨fun x => ⟨‖f x‖⁻¹ • f x, ?_⟩, ?_⟩, fun g x => ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hn x)]
    · exact ((f.continuous.norm.inv₀ hn).smul f.continuous).subtype_mk _
    · simp only [ContinuousMap.coe_mk, hf, LinearIsometryEquiv.norm_map, map_smul]
  · rintro ⟨f, hf⟩
    refine ⟨⟨fun x => (f x : W), by fun_prop⟩, hf, fun x h0 => ?_⟩
    have h1 := mem_sphere_zero_iff_norm.1 (f x).2
    exact one_ne_zero (h1.symm.trans (by rw [show (f x : W) = 0 from h0, norm_zero]))

/-- **Lower bound for the category, with spheres of orthogonal representations** (Section 5 of
P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration spaces*, J.
Topology 8 (2015), arXiv:1207.2852). Let a finite group `G` act on a normal space `X` and freely on
a Hausdorff space `Y`, let `X → Y` be a `G`-map and `W` an orthogonal representation of `G`. If
there is no `G`-map `X → S(W)`, then `cat(Y/G) ≥ dim W`. -/
theorem finrank_le_normalizedLSCategory_of_sphere [NormalSpace X] {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] [MulAction G Y] [ContinuousConstSMul G Y] (hfree : IsFreeAction G Y)
    (e : EquivariantMap G X Y) (ρ : G →* (W ≃ₗᵢ[ℝ] W))
    (h : ¬∃ f : C(X, Metric.sphere (0 : W) 1), ∀ (g : G) x, (f (g • x) : W) = ρ g (f x)) :
    (finrank ℝ W : ℕ∞) ≤ normalizedLSCategory (orbitRel.Quotient G Y) := by
  let ρ' : Representation ℝ G W :=
    { toFun := fun g => (ρ g).toLinearEquiv.toLinearMap
      map_one' := by rw [map_one]; rfl
      map_mul' := fun g h => by rw [map_mul]; rfl }
  exact finrank_le_normalizedLSCategory hfree e ρ'
    fun h1 => h ((exists_equivariant_ne_zero_iff_sphere ρ).1 h1)

end Sphere

end TopComb.ConfigurationCategory
