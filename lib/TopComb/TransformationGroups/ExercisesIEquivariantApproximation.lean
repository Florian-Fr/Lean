module

public import TopComb.TransformationGroups.ExercisesISimplicialApproximation
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The equivariant simplicial approximation theorem

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Exercise I.6
(p. 68), the **Equivariant Simplicial Approximation Theorem**: let a discrete group `G` act
simplicially on `K` and `L`, where `L` satisfies the condition `(*)`
(`TopComb.FixesInvariantFaces`), and let `f : |K| → |L|` be an equivariant map. For suitable `r`
there is a simplicial approximation `g : K⁽ʳ⁾ → L` of `f` which is equivariant and such that `|g|`
is equivariantly homotopic to `f`. Here `K` has finitely many vertices, and `L` is arbitrary.

* `iteratedSubdivision r K`: the `r`-th barycentric subdivision `K⁽ʳ⁾`, on the vertex type
  `IteratedVertex r V K`, with the homeomorphism `iteratedSubdivisionHomeomorph r K` of `|K⁽ʳ⁾|`
  with `|K|` and the induced action of `G`, for which it is equivariant
  (`iteratedSubdivisionHomeomorph_smul`);
* `exists_iteratedSubdivision_mesh`: if a map `|K| → E` to a normed space is affine on the simplices
  and has diameter at most `d` on them, then it has diameter at most `(1 - 1/D)ʳ d` on the simplices
  of `K⁽ʳ⁾`, where `D` bounds the number of vertices of the simplices of `K`;
* `exists_iteratedSubdivision_star_subset`: for an open covering of `|K|`, the open stars of the
  vertices of `K⁽ʳ⁾` are contained in members of the covering, for suitable `r`;
* `exists_equivariant_simplicial_approximation_iteratedSubdivision`: the theorem.
-/

@[expose] public section

noncomputable section

open Set Topology AbstractSimplicialComplex TauCeti.SetLike

open TauCeti.PreAbstractSimplicialComplex
  (card_le_of_mem_barycentricSubdivision subset_or_subset_of_mem_barycentricSubdivision)

namespace TopComb

universe u w

attribute [local instance] faceMulAction realizationMulAction
  IsSimplicialAction.barycentricSubdivision Classical.decEq

/-! ### Iterated barycentric subdivisions -/

section Iterated

/-- The vertices of the `r`-th barycentric subdivision of `K`. -/
def IteratedVertex : ℕ → (V : Type u) → AbstractSimplicialComplex V → Type u
  | 0, V, _ => V
  | r + 1, _, K => IteratedVertex r (Face K) K.barycentricSubdivision

/-- **The `r`-th barycentric subdivision** `K⁽ʳ⁾` of `K`. -/
def iteratedSubdivision : (r : ℕ) → {V : Type u} → (K : AbstractSimplicialComplex V) →
    AbstractSimplicialComplex (IteratedVertex r V K)
  | 0, _, K => K
  | r + 1, _, K => iteratedSubdivision r K.barycentricSubdivision

/-- **The homeomorphism `|K⁽ʳ⁾| ≅ |K|`**, affine on the simplices of `K⁽ʳ⁾`. -/
def iteratedSubdivisionHomeomorph : (r : ℕ) → {V : Type u} → (K : AbstractSimplicialComplex V) →
    (iteratedSubdivision r K).Realization ≃ₜ K.Realization
  | 0, _, K => Homeomorph.refl K.Realization
  | r + 1, _, K => (iteratedSubdivisionHomeomorph r K.barycentricSubdivision).trans
      K.barycentricSubdivisionRealizationHomeomorph

theorem iteratedSubdivisionHomeomorph_zero_apply {V : Type u} (K : AbstractSimplicialComplex V)
    (x : (iteratedSubdivision 0 K).Realization) : iteratedSubdivisionHomeomorph 0 K x = x := rfl

theorem iteratedSubdivisionHomeomorph_succ_apply (r : ℕ) {V : Type u}
    (K : AbstractSimplicialComplex V) (x : (iteratedSubdivision (r + 1) K).Realization) :
    iteratedSubdivisionHomeomorph (r + 1) K x =
      K.barycentricSubdivisionRealizationHomeomorph
        (iteratedSubdivisionHomeomorph r K.barycentricSubdivision x) := rfl

variable (G : Type w) [Group G]

/-- The action of `G` on the vertices of `K⁽ʳ⁾`. -/
@[instance_reducible]
def iteratedVertexMulAction : (r : ℕ) → {V : Type u} → (K : AbstractSimplicialComplex V) →
    [MulAction G V] → [K.IsSimplicialAction G] → MulAction G (IteratedVertex r V K)
  | 0, _, _, a, _ => a
  | r + 1, _, K, _, _ => iteratedVertexMulAction r K.barycentricSubdivision

attribute [local instance] iteratedVertexMulAction

/-- The action of `G` on `K⁽ʳ⁾` is simplicial. -/
theorem isSimplicialAction_iteratedSubdivision : (r : ℕ) → {V : Type u} →
    (K : AbstractSimplicialComplex V) → [MulAction G V] → [K.IsSimplicialAction G] →
    (iteratedSubdivision r K).IsSimplicialAction G
  | 0, _, _, _, h => h
  | r + 1, _, K, _, _ => isSimplicialAction_iteratedSubdivision r K.barycentricSubdivision

attribute [local instance] isSimplicialAction_iteratedSubdivision

variable {G}

/-- The homeomorphism `|K⁽ʳ⁾| ≅ |K|` is equivariant. -/
theorem iteratedSubdivisionHomeomorph_smul (g : G) : ∀ (r : ℕ) {V : Type u}
    (K : AbstractSimplicialComplex V) [MulAction G V] [K.IsSimplicialAction G]
    (x : (iteratedSubdivision r K).Realization),
    iteratedSubdivisionHomeomorph r K (g • x) = g • iteratedSubdivisionHomeomorph r K x
  | 0, _, _, _, _, _ => rfl
  | r + 1, _, K, _, _, x => by
    have h := iteratedSubdivisionHomeomorph_smul g r K.barycentricSubdivision x
    rw [iteratedSubdivisionHomeomorph_succ_apply, iteratedSubdivisionHomeomorph_succ_apply,
      ← barycentricSubdivisionRealizationHomeomorph_smul]
    exact congrArg _ h

end Iterated

/-! ### The mesh -/

section Mesh

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem linearCombination_faceBarycenter {V : Type u} (K : AbstractSimplicialComplex V) (p : V → E)
    (σ : Face K) :
    Finsupp.linearCombination ℝ p (K.faceBarycenter σ) = ∑ v ∈ σ.1, (σ.1.card : ℝ)⁻¹ • p v := by
  have h : K.faceBarycenter σ = ∑ v ∈ σ.1, Finsupp.single v (σ.1.card : ℝ)⁻¹ := by
    ext v
    rw [faceBarycenter_apply, Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]
  rw [h, map_sum]
  simp

theorem linearCombination_mem_of_convex {V : Type u} {K : AbstractSimplicialComplex V} {p : V → E}
    {S : Set E} (hS : Convex ℝ S) {x : K.Realization} (h : ∀ v ∈ x.1.support, p v ∈ S) :
    Finsupp.linearCombination ℝ p x.1 ∈ S := by
  rw [Finsupp.linearCombination_apply]
  exact hS.sum_mem (fun v _ => Realization.nonneg K x v) (Realization.sum_eq_one K x) h

theorem barycenter_mem_of_convex {V : Type u} {K : AbstractSimplicialComplex V} {p : V → E}
    {S : Set E} (hS : Convex ℝ S) (σ : Face K) (h : ∀ v ∈ σ.1, p v ∈ S) :
    Finsupp.linearCombination ℝ p (K.faceBarycenter σ) ∈ S := by
  have hc : (σ.1.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_pos.2 (K.isRelLowerSet_faces.prop_of_mem σ.2)).ne'
  rw [linearCombination_faceBarycenter]
  refine hS.sum_mem (fun _ _ => by positivity) ?_ h
  rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc]

/-- The distance of a vertex of a simplex from its barycenter. -/
theorem norm_sub_barycenter_le {V : Type u} (K : AbstractSimplicialComplex V) (p : V → E)
    (σ : Face K) {d : ℝ} (hd : ∀ u ∈ σ.1, ∀ v ∈ σ.1, ‖p u - p v‖ ≤ d) {u : V} (hu : u ∈ σ.1) :
    ‖p u - Finsupp.linearCombination ℝ p (K.faceBarycenter σ)‖ ≤ (1 - (σ.1.card : ℝ)⁻¹) * d := by
  have hc : (0 : ℝ) < σ.1.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨u, hu⟩)
  have h1 : p u - Finsupp.linearCombination ℝ p (K.faceBarycenter σ) =
      ∑ v ∈ σ.1.erase u, (σ.1.card : ℝ)⁻¹ • (p u - p v) := by
    rw [Finset.sum_erase _ (by rw [sub_self, smul_zero]), linearCombination_faceBarycenter]
    simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  rw [h1]
  calc ‖∑ v ∈ σ.1.erase u, (σ.1.card : ℝ)⁻¹ • (p u - p v)‖
      ≤ ∑ v ∈ σ.1.erase u, (σ.1.card : ℝ)⁻¹ * d := norm_sum_le_of_le _ fun v hv => by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le)]
        exact mul_le_mul_of_nonneg_left (hd u hu v (Finset.mem_of_mem_erase hv))
          (inv_nonneg.2 hc.le)
    _ = (1 - (σ.1.card : ℝ)⁻¹) * d := by
        rw [Finset.sum_const, Finset.card_erase_of_mem hu, nsmul_eq_mul,
          Nat.cast_sub (Finset.card_pos.2 ⟨u, hu⟩), Nat.cast_one]
        field_simp

/-- **The mesh of the iterated subdivisions.** Let the simplices of `K` have at most `D` vertices,
and let `p : V → E` have `‖p(u) - p(v)‖ ≤ d` for the vertices `u, v` of every simplex. The affine
extension of `p` to `|K|` is, on `|K⁽ʳ⁾| ≅ |K|`, the affine extension of a map `q` of the vertices
of `K⁽ʳ⁾`, and `‖q(u) - q(v)‖ ≤ (1 - 1/D)ʳ d` for the vertices `u, v` of every simplex of
`K⁽ʳ⁾`. -/
theorem exists_iteratedSubdivision_mesh {D : ℕ} : ∀ (r : ℕ) {V : Type u}
    (K : AbstractSimplicialComplex V) (_ : ∀ σ ∈ K, σ.card ≤ D) (p : V → E) {d : ℝ} (_ : 0 ≤ d)
    (_ : ∀ σ ∈ K, ∀ u ∈ σ, ∀ v ∈ σ, ‖p u - p v‖ ≤ d),
    ∃ q : IteratedVertex r V K → E,
      (∀ x : (iteratedSubdivision r K).Realization, Finsupp.linearCombination ℝ q x.1 =
        Finsupp.linearCombination ℝ p (iteratedSubdivisionHomeomorph r K x).1) ∧
      ∀ σ ∈ iteratedSubdivision r K, ∀ u ∈ σ, ∀ v ∈ σ,
        ‖q u - q v‖ ≤ (1 - (D : ℝ)⁻¹) ^ r * d
  | 0, _, K, _, p, d, _, hp => ⟨p, fun _ => rfl, fun σ hσ u hu v hv => by
      rw [pow_zero, one_mul]
      exact hp σ hσ u hu v hv⟩
  | r + 1, V, K, hD, p, d, hd, hp => by
    let p' : Face K → E := fun σ => Finsupp.linearCombination ℝ p (K.faceBarycenter σ)
    have hbound : ∀ (σ τ : Face K), σ.1 ⊆ τ.1 → ‖p' σ - p' τ‖ ≤ (1 - (D : ℝ)⁻¹) * d := by
      intro σ τ hστ
      have hτ : (0 : ℝ) < τ.1.card :=
        Nat.cast_pos.2 (Finset.card_pos.2 (K.isRelLowerSet_faces.prop_of_mem τ.2))
      have h1 : (1 - (τ.1.card : ℝ)⁻¹) * d ≤ (1 - (D : ℝ)⁻¹) * d := by
        refine mul_le_mul_of_nonneg_right (sub_le_sub_left ?_ _) hd
        exact inv_anti₀ hτ (Nat.cast_le.2 (hD τ.1 τ.2))
      have h2 : p' σ ∈ Metric.closedBall (p' τ) ((1 - (D : ℝ)⁻¹) * d) :=
        barycenter_mem_of_convex (convex_closedBall _ _) σ fun v hv => by
          rw [mem_closedBall_iff_norm]
          exact (norm_sub_barycenter_le K p τ (hp τ.1 τ.2) (hστ hv)).trans h1
      exact mem_closedBall_iff_norm.1 h2
    have hD0 : ∀ σ : Face K, 0 ≤ (1 - (D : ℝ)⁻¹) := fun σ => by
      have h1 : 1 ≤ D := (Finset.card_pos.2 (K.isRelLowerSet_faces.prop_of_mem σ.2)).trans_le
        (hD σ.1 σ.2)
      exact sub_nonneg.2 (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 h1))
    by_cases hne : Nonempty (Face K)
    · obtain ⟨σ₀⟩ := hne
      obtain ⟨q, hq, hqd⟩ := exists_iteratedSubdivision_mesh r K.barycentricSubdivision
        (fun ρ hρ => card_le_of_mem_barycentricSubdivision
          hD hρ) p' (mul_nonneg (hD0 σ₀) hd) fun ρ hρ σ hσ τ hτ => by
            rcases subset_or_subset_of_mem_barycentricSubdivision
              hρ hσ hτ with h | h
            · exact hbound σ τ h
            · rw [norm_sub_rev]
              exact hbound τ σ h
      refine ⟨q, fun x => (hq x).trans ?_, fun σ hσ u hu v hv => ?_⟩
      · rw [iteratedSubdivisionHomeomorph_succ_apply,
          barycentricSubdivisionRealizationHomeomorph_apply,
          barycentricSubdivisionRealizationMap_val,
          barycentricSubdivisionLinearMap_eq_linearCombination]
        change _ = ((Finsupp.linearCombination ℝ p).comp
          (Finsupp.linearCombination ℝ K.faceBarycenter)) _
        congr 1
        ext σ
        simp [p']
      · rw [pow_succ, mul_assoc]
        exact hqd σ hσ u hu v hv
    · have hV : IsEmpty V := ⟨fun v => hne ⟨⟨{v}, K.singleton_mem v⟩⟩⟩
      have hF : IsEmpty (iteratedSubdivision (r + 1) K).Realization := by
        refine ⟨fun x => ?_⟩
        obtain ⟨v, -⟩ := K.isRelLowerSet_faces.prop_of_mem
          (support_mem K (iteratedSubdivisionHomeomorph (r + 1) K x))
        exact hV.false v
      exact ⟨fun _ => 0, fun x => (hF.false x).elim, fun σ hσ u _ =>
        (hF.false (vertex _ u)).elim⟩

/-- **Fine subdivisions.** For an open covering `𝒰` of the polyhedron of a complex `K` with finitely
many vertices there is an `r` such that the open star of every vertex of `K⁽ʳ⁾` is contained in a
member of `𝒰`. -/
theorem exists_iteratedSubdivision_star_subset {V : Type u} [Finite V]
    (K : AbstractSimplicialComplex V) {ι : Type*} (U : ι → Set K.Realization)
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) :
    ∃ r, ∀ v, ∃ i, (iteratedSubdivision r K).openStarRealization v ⊆
      iteratedSubdivisionHomeomorph r K ⁻¹' U i := by
  have := Fintype.ofFinite V
  have he := K.isClosedEmbedding_realization_coe (Set.toFinite K.faces)
  choose W hW hWU using fun i => he.isInducing.isOpen_iff.1 (hU i)
  have hcpt : IsCompact (range fun x : K.Realization => (x.1 : V → ℝ)) :=
    isCompact_range he.continuous
  obtain ⟨δ, hδ, hδW⟩ := lebesgue_number_lemma_of_metric hcpt hW (by
    rintro _ ⟨x, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov.symm ▸ mem_univ x : x ∈ ⋃ i, U i)
    rw [← hWU i] at hi
    exact mem_iUnion.2 ⟨i, hi⟩)
  let p : V → V → ℝ := fun v => Pi.single v 1
  have hp : ∀ x : V →₀ ℝ, Finsupp.linearCombination ℝ p x = (x : V → ℝ) := fun x => by
    funext v
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ fun i => zero_smul ℝ (p i)]
    simp [p, Finset.sum_apply, Pi.single_apply]
  have hpd : ∀ u v, ‖p u - p v‖ ≤ 2 := fun u v => by
    refine (norm_sub_le _ _).trans ?_
    have h1 : ∀ v, ‖p v‖ = 1 := fun v => by
      rw [Pi.norm_single, norm_one]
    rw [h1, h1]
    norm_num
  -- the mesh tends to zero
  let D : ℕ := Fintype.card V + 1
  have hD : (0 : ℝ) < D := Nat.cast_pos.2 (Nat.succ_pos _)
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (1 - (D : ℝ)⁻¹) ^ r < δ / 2 :=
    exists_pow_lt_of_lt_one (half_pos hδ) (sub_lt_self _ (inv_pos.2 hD))
  obtain ⟨q, hq, hqd⟩ := exists_iteratedSubdivision_mesh (D := D) r K
    (fun σ _ => (Finset.card_le_univ σ).trans (Nat.le_succ _)) p zero_le_two
      fun σ _ u _ v _ => hpd u v
  refine ⟨r, fun v => ?_⟩
  let y := iteratedSubdivisionHomeomorph r K (vertex _ v)
  obtain ⟨i, hi⟩ := hδW _ ⟨y, rfl⟩
  refine ⟨i, fun x hx => ?_⟩
  have hv : v ∈ x.1.support := (mem_openStarRealization_iff_mem_support _).1 hx
  have h1 : Finsupp.linearCombination ℝ q x.1 ∈
      Metric.closedBall (q v) ((1 - (D : ℝ)⁻¹) ^ r * 2) :=
    linearCombination_mem_of_convex (convex_closedBall _ _) fun u hu => by
      rw [mem_closedBall_iff_norm]
      exact hqd _ (support_mem _ x) u hu v hv
  have h2 : ((y.1 : V →₀ ℝ) : V → ℝ) = q v := by
    rw [← hp, ← hq, vertex_val, Finsupp.linearCombination_single, one_smul]
  rw [hq, hp, ← h2] at h1
  have h3 := hi (Metric.closedBall_subset_ball (by linarith) h1)
  rw [mem_preimage, ← hWU i]
  exact h3

end Mesh

/-! ### The theorem -/

section Theorem

attribute [local instance] iteratedVertexMulAction isSimplicialAction_iteratedSubdivision

/-- **The Equivariant Simplicial Approximation Theorem** (Bredon, *Introduction to Compact
Transformation Groups*, Exercise I.6, p. 68). Let the discrete group `G` act simplicially on `K` and
`L`, where `K` has finitely many vertices and `L` satisfies `(*)`: if `g(σ) = σ` for a simplex `σ`
of `L`, then `g` leaves `σ` pointwise fixed. Let `f : |K| → |L|` be an equivariant map. For suitable
`r` there is an equivariant simplicial map `φ : K⁽ʳ⁾ → L` that is a simplicial approximation of `f`:
for `x` in `|K| = |K⁽ʳ⁾|`, `|φ|(x)` lies in the carrier of `f(x)`; and `|φ|` is equivariantly
homotopic to `f`. -/
theorem exists_equivariant_simplicial_approximation_iteratedSubdivision {V : Type u} [Finite V]
    {W : Type*} [DecidableEq W] {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    {G : Type w} [Group G] [MulAction G V] [MulAction G W] [K.IsSimplicialAction G]
    [L.IsSimplicialAction G] (hL : FixesInvariantFaces L G) (f : C(K.Realization, L.Realization))
    (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    ∃ (r : ℕ) (φ : PreAbstractSimplicialComplex.SimplicialMap
        (iteratedSubdivision r K).toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex),
      (∀ (g : G) v, φ (g • v) = g • φ v) ∧
      (∀ x : K.Realization,
        (φ.realizationMap ((iteratedSubdivisionHomeomorph r K).symm x)).1.support ⊆
          (f x).1.support) ∧
      ∃ H : (φ.realizationMap.comp ⟨(iteratedSubdivisionHomeomorph r K).symm,
          (iteratedSubdivisionHomeomorph r K).symm.continuous⟩).Homotopy f,
        ∀ (g : G) t x, H (t, g • x) = g • H (t, x) := by
  obtain ⟨r, hr⟩ := exists_iteratedSubdivision_star_subset K
    (fun w => f ⁻¹' L.openStarRealization w)
    (fun w => (isOpen_openStarRealization L w).preimage f.continuous) (by
      rw [← preimage_iUnion, iUnion_openStarRealization, preimage_univ])
  let h := iteratedSubdivisionHomeomorph r K
  have hh : ∀ (g : G) x, h (g • x) = g • h x := fun g x =>
    iteratedSubdivisionHomeomorph_smul g r K x
  have hh' : ∀ (g : G) x, h.symm (g • x) = g • h.symm x := fun g x => by
    rw [h.symm_apply_eq, hh, h.apply_symm_apply]
  obtain ⟨φ, hφ, hs, H, hH⟩ := exists_equivariant_simplicial_approximation (G := G) hL
    (f.comp ⟨h, h.continuous⟩) (fun g x => by
      change f (h (g • x)) = g • f (h x)
      rw [hh, hf]) hr
  refine ⟨r, φ, hφ, fun x => ?_, ?_⟩
  · have h1 : (f (h (h.symm x))).1.support = (f x).1.support := by rw [h.apply_symm_apply]
    exact (hs (h.symm x)).trans h1.subset
  · refine ⟨{ toFun := fun p => H (p.1, h.symm p.2)
              continuous_toFun := H.continuous.comp
                (continuous_fst.prodMk (h.symm.continuous.comp continuous_snd))
              map_zero_left := fun x => H.apply_zero _
              map_one_left := fun x => (H.apply_one _).trans
                (congrArg f (h.apply_symm_apply x)) }, fun g t x => ?_⟩
    change H (t, h.symm (g • x)) = g • H (t, h.symm x)
    rw [hh', hH]

end Theorem

end TopComb
