module

public import TopComb.FaceNumbers.PolytopeShelling
public import TopComb.Convex.ConicCaratheodory
public import PaperLib.AlgebraicTopology.SimplicialComplex.Contiguity

/-!
# Polytopal simplicial complexes and vectors with supporting functionals

A simplicial complex is **polytopal** if it is isomorphic to the boundary complex of a simplicial
polytope. If the polytope has dimension `n - 1`, the points `(x, 1)` for its vertices `x` are
vectors in a space of dimension `n`, and for each face there is a linear functional that vanishes
at the vertices of the face and is negative at the other vertices. This property passes to links,
if the dimension is lowered by the number of vertices of the face. It is used to show that a complex
is not polytopal.

## Main results

* `TopComb.IsPolytopal`: polytopal complexes.
* `TopComb.IsConicSupport`, `TopComb.HasConicSupport`: vectors with supporting functionals.
* `TopComb.IsPolytopal.hasConicSupport`: polytopal complexes have this property.
* `TopComb.HasConicSupport.of_union_mem`: the property passes to links of faces.
* `TopComb.IsConicSupport.linearIndependent`: the vectors of a face are linearly independent.
-/

@[expose] public section

open Finset Module PreAbstractSimplicialComplex TauCeti.SetLike TauCeti.PreAbstractSimplicialComplex

namespace TopComb

open Polytope

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- A simplicial complex is **polytopal** if it is isomorphic to the boundary complex of a
simplicial polytope: there are a simplicial polytope `P` and a map `f` that is injective on the
vertices of `K` such that the images of the faces of `K` are the faces of the boundary complex. -/
def IsPolytopal (K : PreAbstractSimplicialComplex V) : Prop :=
  ∃ (n : ℕ) (P : Set (EuclideanSpace ℝ (Fin n))), Convex.IsPolytope P ∧ IsSimplicial P ∧
    ∃ f : V → EuclideanSpace ℝ (Fin n), Set.InjOn f K.vertices ∧ K.map f = boundaryComplex P

/-- The vectors `v i` support the complex `K`: for each face `σ` of `K`, the empty face included,
some linear functional vanishes at the vectors of `σ` and is negative at the vectors of the other
vertices. -/
def IsConicSupport {E : Type*} [AddCommGroup E] [Module ℝ E] (K : PreAbstractSimplicialComplex V)
    (v : V → E) : Prop :=
  ∀ σ : Finset V, σ = ∅ ∨ σ ∈ K →
    ∃ g : Dual ℝ E, (∀ i ∈ σ, g (v i) = 0) ∧ ∀ i ∈ K.vertices, i ∉ σ → g (v i) < 0

/-- There are vectors in `ℝ ^ n` that support the complex `K`. -/
def HasConicSupport (K : PreAbstractSimplicialComplex V) (n : ℕ) : Prop :=
  ∃ v : V → Fin n → ℝ, IsConicSupport K v

variable {K : PreAbstractSimplicialComplex V} {n : ℕ}

omit [DecidableEq V] in
/-- The vectors can be given in any space of dimension at most `n`. -/
theorem HasConicSupport.of_finrank_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (hn : finrank ℝ E ≤ n) (v : V → E)
    (h : IsConicSupport K v) : HasConicSupport K n := by
  obtain ⟨φ, hφ⟩ : ∃ φ : E →ₗ[ℝ] (Fin n → ℝ), Function.Injective φ :=
    finrank_le_iff_exists_linearMap.mp (by simpa using hn)
  obtain ⟨ψ, hψ⟩ := φ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hφ)
  refine ⟨φ ∘ v, fun σ hσ => ?_⟩
  obtain ⟨g, h₁, h₂⟩ := h σ hσ
  have e : ∀ x, g (ψ (φ x)) = g x := fun x => congrArg g (LinearMap.congr_fun hψ x)
  exact ⟨g ∘ₗ ψ, fun i hi => (e _).trans (h₁ i hi), fun i hi hi' => (e _).trans_lt (h₂ i hi hi')⟩

omit [DecidableEq V] in
/-- Subsets of faces are faces, the empty face included. -/
theorem mem_or_eq_empty_of_subset {σ τ : Finset V} (hτ : τ = ∅ ∨ τ ∈ K) (h : σ ⊆ τ) :
    σ = ∅ ∨ σ ∈ K := by
  rcases σ.eq_empty_or_nonempty with hσ | hσ
  · exact .inl hσ
  · rcases hτ with rfl | hτ
    · exact .inl (subset_empty.mp h)
    · exact .inr ((K.isRelLowerSet_faces hτ).2 h hσ)

/-- The vectors of the vertices of a face are linearly independent. -/
theorem IsConicSupport.linearIndependent {E : Type*} [AddCommGroup E] [Module ℝ E] {v : V → E}
    (h : IsConicSupport K v)
    {σ : Finset V} (hσ : σ = ∅ ∨ σ ∈ K) : LinearIndependent ℝ fun i : σ => v i := by
  refine linearIndependent_iff'.mpr fun s c hc j hj => ?_
  obtain ⟨g, h₁, h₂⟩ := h (σ.erase j) (mem_or_eq_empty_of_subset hσ (erase_subset _ _))
  have hjv : (j : V) ∈ K.vertices := by
    rcases hσ with rfl | hσ
    · exact (notMem_empty _ j.2).elim
    · exact (K.isRelLowerSet_faces hσ).2 (singleton_subset_iff.mpr j.2) (singleton_nonempty _)
  have h₃ := congrArg g hc
  rw [map_sum, map_zero, sum_eq_single_of_mem j hj fun i _ hij => by
    rw [map_smul, h₁ i (mem_erase.mpr ⟨fun e => hij (Subtype.ext e), i.2⟩), smul_zero], map_smul,
    smul_eq_mul] at h₃
  exact (mul_eq_zero.mp h₃).resolve_right (h₂ j hjv (notMem_erase _ _)).ne

omit [DecidableEq V] in
/-- The coordinates can be indexed by any set with `n` elements. -/
theorem HasConicSupport.exists_vectors (h : HasConicSupport K n) {R : Type*} [Fintype R]
    (hR : Fintype.card R = n) : ∃ v : V → R → ℝ, IsConicSupport K v := by
  obtain ⟨v, hv⟩ := h
  let φ : (Fin n → ℝ) ≃ₗ[ℝ] (R → ℝ) := LinearEquiv.ofFinrankEq _ _ (by simp [hR])
  refine ⟨φ ∘ v, fun σ hσ => ?_⟩
  obtain ⟨g, h₁, h₂⟩ := hv σ hσ
  exact ⟨g ∘ₗ φ.symm.toLinearMap, fun i hi => by simp [h₁ i hi], fun i hi hi' => by
    simpa using h₂ i hi hi'⟩

omit [DecidableEq W] in
/-- **Links.** Let `F` be a face of `K` and let `L` be a complex such that `F ∪ σ` is a face of `K`
for all faces `σ` of `L`, for instance the link of `F`. If there are vectors for `K` in `ℝ ^ n`,
then there are vectors for `L` in dimension `n - |F|`. -/
theorem HasConicSupport.of_union_mem (h : HasConicSupport K n) {F : Finset V} (hF : F = ∅ ∨ F ∈ K)
    {L : PreAbstractSimplicialComplex W} (e : W ↪ V) (hL : ∀ σ ∈ L, F ∪ σ.map e ∈ K)
    (hd : ∀ i ∈ L.vertices, e i ∉ F) : HasConicSupport L (n - F.card) := by
  obtain ⟨v, hv⟩ := h
  let S : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range fun i : F => v i)
  have hS : finrank ℝ S = F.card := by
    rw [finrank_span_eq_card (hv.linearIndependent hF), Fintype.card_coe]
  have hq := S.finrank_quotient_add_finrank
  rw [hS, finrank_fin_fun] at hq
  refine .of_finrank_le (E := (Fin n → ℝ) ⧸ S) (by omega) (fun i => S.mkQ (v (e i))) fun σ hσ => ?_
  have hσ' : F ∪ σ.map e = ∅ ∨ F ∪ σ.map e ∈ K := by
    rcases hσ with rfl | hσ
    · simpa using hF
    · exact .inr (hL σ hσ)
  obtain ⟨g, h₁, h₂⟩ := hv _ hσ'
  have hg : S ≤ LinearMap.ker g := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact h₁ i (mem_union_left _ i.2)
  refine ⟨S.liftQ g hg, fun i hi => ?_, fun i hi hiσ => ?_⟩
  · exact h₁ _ (mem_union_right _ (mem_map_of_mem e hi))
  · refine h₂ _ ((K.isRelLowerSet_faces (hL _ hi)).2 (by simp) (singleton_nonempty _)) ?_
    rw [mem_union, not_or, mem_map' e]
    exact ⟨hd i hi, hiσ⟩

omit [DecidableEq V] in
/-- **Polytopal complexes have supporting functionals.** If all faces of `K` have at most `n`
vertices, there are vectors in `ℝ ^ (n + 1)`. -/
theorem IsPolytopal.hasConicSupport (h : IsPolytopal K) (hn : ∀ σ ∈ K, σ.card ≤ n) :
    HasConicSupport K (n + 1) := by
  classical
  obtain ⟨m, P, hP, hsimp, f, hf, hK⟩ := h
  have hmem : ∀ σ ∈ K, σ.image f ∈ boundaryComplex P := fun σ hσ => hK ▸ ⟨σ, hσ, rfl⟩
  have hsub : ∀ σ ∈ K, (σ : Set V) ⊆ K.vertices := fun σ hσ i hi =>
    (K.isRelLowerSet_faces hσ).2 (singleton_subset_iff.mpr hi) (singleton_nonempty _)
  have hvP : ∀ i ∈ K.vertices, f i ∈ P.extremePoints ℝ := fun i hi => by
    have := (hmem _ hi).2.1
    exact this (by simp)
  -- the dimension of `P`
  have hdim : finrank ℝ (vectorSpan ℝ P) ≤ n := by
    by_contra hcon
    obtain ⟨d, hd⟩ : ∃ d, finrank ℝ (vectorSpan ℝ P) = d + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
    have hsph := isCombinatorialSphere_boundaryComplex hP hsimp (Nat.le_add_left 1 d) hd
    rw [Nat.add_sub_cancel] at hsph
    obtain ⟨σ, hσ⟩ : ∃ σ, σ ∈ boundaryComplex P := by
      by_contra hcon
      push Not at hcon
      exact FaceNumbers.boundaryComplex_ne_bot hP hsimp hd
        (SetLike.ext fun σ => iff_of_false (hcon σ) id)
    obtain ⟨τ, hτ, -, hc⟩ := (isClosedWeakPseudomanifold_iff.mp
      hsph.isClosedWeakPseudomanifold).1.isPure.exists_coface hσ
    rw [← hK] at hτ
    obtain ⟨ρ, hρ, rfl⟩ := hτ
    have := hn ρ hρ
    rw [card_image_of_injOn (hf.mono (hsub ρ hρ))] at hc
    omega
  let E := EuclideanSpace ℝ (Fin m)
  let T : Submodule ℝ (E × ℝ) := Submodule.span ℝ ((fun x : E => (x, (1 : ℝ))) '' P)
  rcases P.eq_empty_or_nonempty with rfl | hne
  · -- there are no vertices
    have hv : ∀ i, i ∉ K.vertices := fun i hi => by simpa using hvP i hi
    refine ⟨0, fun σ hσ => ⟨0, fun i _ => rfl, fun i hi => (hv i hi).elim⟩⟩
  have hT : finrank ℝ T ≤ n + 1 := by
    rw [finrank_span_prod_one hne]
    omega
  let w : V → T := fun i => if hi : f i ∈ P then ⟨(f i, 1), Submodule.subset_span ⟨_, hi, rfl⟩⟩
    else 0
  have hw : ∀ i ∈ K.vertices, (w i : E × ℝ) = (f i, 1) := fun i hi => by
    simp only [w, dite_eq_left (hvP i hi).1]
  refine .of_finrank_le hT w fun σ hσ => ?_
  rcases hσ with rfl | hσ
  · refine ⟨-(LinearMap.snd ℝ E ℝ ∘ₗ T.subtype), by simp, fun i hi _ => ?_⟩
    rw [LinearMap.neg_apply, LinearMap.comp_apply, Submodule.subtype_apply, hw i hi]
    simp
  · obtain ⟨hF, -, -⟩ := isFace_convexHull hP hsimp (hmem σ hσ)
    have hFne : (convexHull ℝ ((σ.image f : Finset E) : Set E)).Nonempty :=
      (coe_nonempty.mpr (hmem σ hσ).1).convexHull
    rw [Convex.isFace_def] at hF
    obtain ⟨l, hl⟩ := hF hFne
    obtain ⟨j, hj⟩ := (K.isRelLowerSet_faces hσ).1
    have hin : ∀ i ∈ σ, f i ∈ convexHull ℝ ((σ.image f : Finset E) : Set E) := fun i hi =>
      subset_convexHull ℝ _ (mem_coe.mpr (mem_image_of_mem f hi))
    have hmax : ∀ i ∈ σ, ∀ y ∈ P, l y ≤ l (f i) := fun i hi => by
      have := hin i hi
      rw [hl] at this
      exact this.2
    refine ⟨((l : E →ₗ[ℝ] ℝ) ∘ₗ LinearMap.fst ℝ E ℝ - l (f j) • LinearMap.snd ℝ E ℝ) ∘ₗ T.subtype,
      fun i hi => ?_, fun i hi hiσ => ?_⟩
    · have hiv := hsub σ hσ hi
      have h₁ := le_antisymm (hmax i hi _ (hvP j (hsub σ hσ hj)).1) (hmax j hj _ (hvP i hiv).1)
      simp [hw i hiv, h₁]
    · have h₁ : l (f i) < l (f j) := by
        refine lt_of_le_of_ne (hmax j hj _ (hvP i hi).1) fun he => hiσ ?_
        have h₂ : f i ∈ convexHull ℝ ((σ.image f : Finset E) : Set E) := by
          rw [hl]
          exact ⟨(hvP i hi).1, fun y hy => he ▸ hmax j hj y hy⟩
        have h₃ : f i ∈ ((σ.image f : Finset E) : Set E) := by
          rw [← extremePoints_inter_convexHull hP (hmem σ hσ)]
          exact ⟨hvP i hi, h₂⟩
        obtain ⟨k, hk, hk'⟩ := mem_image.mp (mem_coe.mp h₃)
        rwa [← hf (hsub σ hσ hk) hi hk']
      simpa [hw i hi] using h₁

end TopComb
