module

public import TopComb.TopologicalPach.GenericCertificate
public import TopComb.TopologicalPach.NoncompactDiagonal
public import TopComb.TopologicalPach.RelativeManifoldOverlap
public import TopComb.TopologicalPach.Covering
public import TopComb.TopologicalPach.CriterionAssembly
public import TopComb.TopologicalPach.CochainSharp

/-!
# The relative intersection certificate for an arbitrary manifold

Use the supported diagonal class and the relative fundamental class
along the compact image of the colorful join. This supplies the entire
geometric step of the overlap theorem for noncompact targets.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology Limits MonoidalCategory HomologicalComplex TauCeti Finset
open scoped Simplicial

namespace TopComb.TopologicalPach

open Expansion AbstractSimplicialComplex Set Module Topology TopologicalSpace Real
open TopComb.HyperplaneCut TopComb.ConePair
open TopComb.Postnikov (H pull)

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- A dense exact point-intersection cochain when all lower faces have
small hitting density. The target need not be compact or orientable. -/
theorem relative_diagonal_dense_coboundary_of_small_lower {B E : Type}
    [TopologicalSpace B] [T2Space B] [ConnectedSpace B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E B]
    {d : ℕ} (hd : 2 ≤ d) (hdE : finrank ℝ E = d) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ (n : ℕ) [NeZero n]
      (f : C((complex d n).Realization, (TopCat.of B))),
      (∀ u : H (TopCat.of B) coeffTwo d, pull f coeffTwo d u = 0) →
      (∀ (p : (TopCat.of B)) (r : ℕ), 1 ≤ r → r ≤ d →
        (normalizedNorm (multipartite (Fin (d+1)) (Fin n))).norm
          (multipartite (Fin (d+1)) (Fin n)) r (faceHitIndicator f p) ≤ μ) →
      ∃ (p : (TopCat.of B)) (z : Finset (Vert d n) → ZMod 2),
        IsCoboundary (multipartite (Fin (d+1)) (Fin n)) (d+1) z ∧
        μ ≤ (normalizedNorm (multipartite (Fin (d+1)) (Fin n))).norm
          (multipartite (Fin (d+1)) (Fin n)) (d+1) z ∧
        ∀ a : Fin (d+1) → Fin n, z (transversal a) ≠ 0 → a ∈ hitIn f p := by
  classical
  let M := TopCat.of B
  obtain ⟨Δ,hΔ⟩ := exists_noncompact_manifold_diagonal_class (B := B) hdE (by omega)
  let L : ℝ := (d+1 : ℝ) * 4^(d+1)
  let scale : ℝ := max 1 ((d+1 : ℝ) * L)
  let μ : ℝ := 1 / (2 * scale^d * (1+(d:ℝ)))
  have hL : 0 ≤ L := by positivity
  have hScale : 0 < scale := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hμ : 0 < μ := by positivity
  have hconst : max 1 ((d+1 : ℝ) * L)^d * (μ + d*μ) < 1 := by
    change scale^d * (μ + d*μ) < 1
    calc
      _ = (1/2 : ℝ) := by
        dsimp only [μ]
        field_simp [ne_of_gt (pow_pos hScale d)]
      _ < 1 := by norm_num
  refine ⟨μ, hμ, fun n _ f hpull hsmall => ?_⟩
  let _ : LinearOrder (Vert d n) := linearOrderOfSTO WellOrderingRel
  let S := multipartite (Fin (d+1)) (Fin n)
  let N := normalizedNorm S
  have hcof : ∀ r, 1 ≤ r → r ≤ d → IsCofilling N S r L := by
    intro r _ hr
    have h := (multipartite_uniform_cofilling (κ := Fin (d+1)) (β := Fin n)
      (show r < Fintype.card (Fin (d+1)) by simpa using Nat.lt_succ_of_le hr)).1
    simpa [N,S,L, Nat.cast_add] using h
  have hvan : ∀ r, 1 ≤ r → r ≤ d → CohomologyVanishes S r := by
    intro r _ hr
    exact (multipartite_uniform_cofilling (κ := Fin (d+1)) (β := Fin n)
      (show r < Fintype.card (Fin (d+1)) by simpa using Nat.lt_succ_of_le hr)).2
  have hN : N.norm S 1 1 = 1 := by
    apply normalizedNorm_norm_one
    exact ⟨{(0,0)}, SetChain.mem_facesFin.2 ⟨by simp [S,multipartite], by simp⟩⟩
  obtain ⟨u, hu⟩ := HomologicalComplex.moduleCat_homologyπ_surjective (diagCochains M) d Δ
  let U := diagonalRepresentative M d u
  have hUc := diagonalRepresentative_cocycle M d u
  have hUr := diagonalRepresentative_relative M d u
  let O := faceImageNeighborhood f
  have hO : ∀ y, IsOpen (O y) := isOpen_faceImageNeighborhood f
  have hcov : ⋃ y, O y = Set.univ := iUnion_faceImageNeighborhood f
  let K : Set B := Set.range f
  have : CompactSpace (complex d n).Realization :=
    (complex d n).compactSpace_realization_of_finite_faces (Set.toFinite _)
  have hK : IsCompact K := isCompact_range f.continuous
  obtain ⟨m,hm⟩ := exists_modTwo_localFundamentalClass hdE hK
  let P := TopPair.ofSubset (Kᶜ : Set M)
  let T := M.smallSingularSubcomplex O
  let Q := (TopPair.toSSetPair.obj P).restrict T
  let D : SSet := T
  let jQ : Q ⟶ TopPair.toSSetPair.obj P := (TopPair.toSSetPair.obj P).restrictι T
  obtain ⟨F,c,hc,hcm⟩ := exists_small_relative_sSet_cycle P O hO hcov d m
  let j : D ⟶ TopCat.toSSet.obj M := T.ι
  let V := fun i : ℕ => D _⦋i⦌
  let bdy : ∀ i, V (i+1) → Fin (i+2) → V i := fun i t a => D.δ a t
  let I : ∀ i, V i → Finset (Vert d n) → ZMod 2 :=
    fun i t => genericFaceIntersection f U i (j.app _ t)
  have hdd : ∀ i (z : V i → ZMod 2) (t : V (i+2)),
      ∑ v : Fin (i+3), ∑ w : Fin (i+2), z (bdy i (bdy (i+1) t v) w) = 0 :=
    sSet_face_sum_sq_zero D
  let A (i : ℕ) : Set (V i) := Set.range (Q.hom.app _)
  have hA : ∀ i (t : V (i+1)), t ∈ A (i+1) → ∀ v, bdy i t v ∈ A i := by
    intro i t ht v
    obtain ⟨s,rfl⟩ := ht
    refine ⟨Q.left.δ v s, ?_⟩
    exact NatTrans.naturality_apply Q.hom _ s
  have hI : ∀ i (t : V i), t ∈ A i → I i t = 0 := by
    intro i t ht
    have ht' : j.app _ t ∈ Set.range ((TopPair.toSSetPair.obj P).hom.app _) :=
      (SSetPair.mem_range_restrict_hom_app_iff (TopPair.toSSetPair.obj P) T t).1 ht
    have hsub : Set.range (M.toSSetObjEquiv _ (j.app _ t)) ⊆ Kᶜ :=
      (TopCat.mem_range_toSSet_subtypeVal_iff (Kᶜ : Set M) _ (j.app _ t)).1 ht'
    funext s
    by_cases hs : s ∈ complex d n ∧ s.card = d-i+1
    · let cell : RealizationCell (complex d n) (d-i) := ⟨⟨s,hs.1⟩,hs.2⟩
      change intersectionEval U (orderedFaceChain f (d-i) s)
        ((TopCat.toSSet.obj M).ιChainComplex (j.app _ t)) = 0
      rw [orderedFaceChain_cell f cell]
      by_contra h
      obtain ⟨x,hx,hy⟩ := intersectionEval_simplex_support U hUr (cellSingular f cell) (j.app _ t) h
      apply hsub hy
      obtain ⟨v,rfl⟩ := hx
      refine ⟨cellSimplexMap cell v, ?_⟩
      change f (cellSimplexMap cell v) = (M.toSSetObjEquiv _ (cellSingular f cell)) v
      unfold cellSingular
      change _ = (M.toSSetObjEquiv _ ((M.toSSetObjEquiv _).symm (f.comp (cellSimplexMap cell)))) v
      rw [Equiv.apply_symm_apply]
      rfl
    · change intersectionEval U (orderedFaceChain f (d-i) s)
        ((TopCat.toSSet.obj M).ιChainComplex (j.app _ t)) = 0
      unfold orderedFaceChain
      rw [dite_eq_right hs]
      unfold intersectionEval shufflePair RelativeProduct.tensorChain
      split <;> simp
  have hchain : ∀ i < d, ∀ t : V (i+1), ∀ s ∈ S, #s = d+1-i →
      cobdTwo (I (i+1) t) s = ∑ v, I i (bdy i t v) s := by
    intro i hi t s hs hsc
    have h := genericFaceIntersection_chain f U hUc hi (j.app _ t) s hs hsc
    change cobdTwo (genericFaceIntersection f U (i+1) (j.app _ t)) s = _
    rw [h]
    rfl
  have hv : ∀ t : V 0, IsCoboundary S (d+1) (I 0 t) := by
    intro t
    exact genericFaceIntersection_vertex_coboundary (show 0 < d by omega) f hpull U hUc (j.app _ t)
  have hsl : ∀ i, 1 ≤ i → i ≤ d → ∀ t : V i, N.norm S (d+1-i) (I i t) ≤ μ := by
    intro i hi hid t
    obtain ⟨y, hy⟩ := (TopCat.mem_smallSingularSubcomplex_iff
      M O (j.app _ t)).1 t.property
    have h := orderedFaceIntersection_norm_le (p := d-i) f U hUr (j.app _ t) y hy N
    have he : (Set.ofPred fun s : Finset (Vert d n) => s = ∅ ∨ s ∈ complex d n) = S := aug_eq d n
    rw [he, show d-i+1=d+1-i by omega] at h
    have hh : faceImageHit f y = faceHitIndicator f y := by rfl
    rw [hh] at h
    exact h.trans (hsmall y (d+1-i) (by omega) (by omega))
  have hcycle : ∀ g : ∀ i, V i → ZMod 2, (∀ i (t : V i), t ∈ A i → g i t = 0) →
      ∑ t ∈ F, targetFaceSum bdy g d t = 0 := by
    intro g hg
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
    exact sSet_relativeCycle_face_sum_zero Q F c hc (g k) (fun t => hg k _ ⟨t,rfl⟩)
  have hdegree : ∀ s ∈ S, s.card = 1 → ∑ t ∈ F, I d t s = 1 := by
    intro s hs hsc
    have hs' : s ∈ complex d n := ⟨Finset.card_pos.1 (by omega), hs⟩
    let cell : RealizationCell (complex d n) 0 := ⟨⟨s,hs'⟩,hsc⟩
    have ha : orderedFaceChain f 0 s =
        (TopCat.toSSet.obj M).ιChainComplex (R := coeffTwo) (cellSingular f cell) :=
      orderedFaceChain_cell f cell
    have hpoint : TopCat.toSSetObj₀Equiv (cellSingular f cell) ∈ K := by
      rw [TopCat.toSSetObj₀Equiv_apply]
      exact ⟨cellSimplexMap cell default, by simp [cellSingular]⟩
    have h := relative_diagonal_intersection_degree hdE hΔ u hu jQ F c hc hcm
      (cellSingular f cell) hpoint (hm _ hpoint)
    unfold I genericFaceIntersection
    rw [Nat.sub_self, ha]
    have hj : jQ.right = j := SSetPair.restrictι_right _ _
    rw [hj] at h
    exact h
  obtain ⟨t, ht⟩ := exists_large_relative_singular_vertex_intersection
    bdy hdd A hA hN hL hμ.le hμ.le hcof hvan I hI hchain hv hsl F hcycle hdegree hconst
  let b := j.app _ t
  let p := TopCat.toSSetObj₀Equiv b
  refine ⟨p, I 0 t, hv t, ht.le, fun a ha => ?_⟩
  have hs : transversal a ∈ S := (transversal_mem a).2
  have hsc : (transversal a).card = d+1 := card_transversal a
  have h := genericFaceIntersection_support f U hUr (i := 0) (by omega) b (transversal a)
    hs hsc ha
  obtain ⟨q, hq, hq'⟩ := h
  have hqeq : q = p := by
    obtain ⟨w, rfl⟩ := hq'
    dsimp only [p]
    rw [TopCat.toSSetObj₀Equiv_apply]
    exact congrArg (M.toSSetObjEquiv _ b) (Subsingleton.elim w default)
  exact (mem_hitIn f p a).2 ((mem_originalFaceImage f _ p).1 (hqeq ▸ hq))

/-- The sharp logarithmic bound for any connected Hausdorff topological
manifold on maps whose mod-two top cohomology pullback vanishes. No compactness,
orientability, triangulation, or geometric certificate is assumed. -/
theorem sharp_pach_relative_criterion {B E : Type}
    [TopologicalSpace B] [T2Space B] [ConnectedSpace B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E B]
    {d : ℕ} (hd : 2 ≤ d) (hdE : finrank ℝ E = d) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) [NeZero n]
      (f : C((complex d n).Realization, (TopCat.of B))),
      (∀ u : H (TopCat.of B) coeffTwo d, pull f coeffTwo d u = 0) →
      ∃ (p : (TopCat.of B)) (s : ℕ), c * (log n) ^ ((d-1:ℕ):ℝ)⁻¹ ≤ s ∧
        ∃ P : Fin (d+1) → Finset (Fin n), (∀ i, #(P i) = s) ∧
          ∀ a : Fin (d+1) → Fin n, (∀ i, a i ∈ P i) →
            ∃ x, x.val.support ⊆ transversal a ∧ f x = p := by
  classical
  let M := TopCat.of B
  obtain ⟨μ, hμ, hcertificate⟩ := relative_diagonal_dense_coboundary_of_small_lower (B := B) hd hdE
  obtain ⟨c₁, hc₁, hlow⟩ := exists_uniform_lower_face_bound hd hμ
  obtain ⟨c₂, hc₂, htop⟩ := sharp_Pach_of_dense_coboundary hd hμ
  let c := min 1 (min c₁ c₂)
  have hc : 0 < c := lt_min zero_lt_one (lt_min hc₁ hc₂)
  have hc1 : c ≤ c₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hc2 : c ≤ c₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hcOne : c ≤ 1 := min_le_left _ _
  refine ⟨c, hc, ?_⟩
  intro n _ f hpull
  have hlog0 : 0 ≤ log (n : ℝ) := log_nonneg (by exact_mod_cast NeZero.pos n)
  have hpow0 : 0 ≤ (log (n : ℝ)) ^ ((d-1:ℕ):ℝ)⁻¹ := rpow_nonneg hlog0 _
  by_cases hlog : 1 ≤ log (n : ℝ)
  · by_cases hsmall : ∀ (p : M) (r : ℕ), 1 ≤ r → r ≤ d →
        (normalizedNorm (multipartite (Fin (d+1)) (Fin n))).norm
          (multipartite (Fin (d+1)) (Fin n)) r (faceHitIndicator f p) ≤ μ
    · obtain ⟨p, z, hz, hden, hhit⟩ := hcertificate n f hpull hsmall
      obtain ⟨s, hs, hP⟩ := htop n f p z hz hden hhit
      exact ⟨p, s, (mul_le_mul_of_nonneg_right hc2 hpow0).trans hs, hP⟩
    · push Not at hsmall
      obtain ⟨p, r, hr, hrd, hden⟩ := hsmall
      obtain ⟨s, hs, hbox⟩ := hlow n M f p r hr hrd hlog hden.le
      exact ⟨p, s, (mul_le_mul_of_nonneg_right hc1 hpow0).trans hs,
        exists_PachFamily_of_hasBox_hitIn hbox⟩
  · obtain ⟨p, hp⟩ := exists_hitIn_hasBox_one f
    refine ⟨p, 1, ?_, exists_PachFamily_of_hasBox_hitIn hp⟩
    have hpow : (log (n : ℝ)) ^ ((d-1:ℕ):ℝ)⁻¹ ≤ 1 :=
      rpow_le_one hlog0 (le_of_not_ge hlog) (by positivity)
    exact_mod_cast (calc
      c * (log (n : ℝ)) ^ ((d-1:ℕ):ℝ)⁻¹ ≤ 1 * 1 :=
        mul_le_mul hcOne hpow hpow0 zero_le_one
      _ = 1 := one_mul 1)

/-- The noncompact case of the nonspherical-manifold Pach lower bound,
valid even without a PL structure, since ordinary top cohomology vanishes. -/
theorem sharp_pach_noncompact_manifold {B E : Type}
    [TopologicalSpace B] [T2Space B] [ConnectedSpace B] [NoncompactSpace B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E B]
    {d : ℕ} (hd : 2 ≤ d) (hdE : finrank ℝ E = d) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) [NeZero n]
      (f : C((complex d n).Realization, B)),
      ∃ (p : B) (s : ℕ), c * (log n) ^ ((d-1:ℕ):ℝ)⁻¹ ≤ s ∧
        ∃ P : Fin (d+1) → Finset (Fin n), (∀ i, #(P i) = s) ∧
          ∀ a : Fin (d+1) → Fin n, (∀ i, a i ∈ P i) →
            ∃ x, x.val.support ⊆ transversal a ∧ f x = p := by
  obtain ⟨c,hc,h⟩ := sharp_pach_relative_criterion (B := B) hd hdE
  have := subsingleton_H_top_noncompact (Y := B) (k := F₂) hdE
  exact ⟨c,hc,fun n _ f => h n f (fun u => by rw [Subsingleton.elim u 0,map_zero])⟩

end TopComb.TopologicalPach
