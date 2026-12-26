module

public import TopComb.SubcomplexBounds.Subcomplexes

/-!
# Complete skeleta in triangulated spheres

Let `W` be a finite set of vertices and `K` a complex on vertices in `W` that contains all nonempty
subsets of `W` with at most `e` elements. Up to degree `e` the reduction of its face ring by `D`
linear forms is a polynomial ring in `|W| - D` variables.

* `TopComb.SubcomplexBounds.completeSkeleton`: the complex of the nonempty subsets of `W` with at
  most `e` elements.
* `TopComb.SubcomplexBounds.finrank_gradedPiece_of_complete`: the dimension of the part of degree
  `e` of the reduction is `multichoose (|W| - D) e = binom (|W| - D + e - 1) e`, for every field.
* `TopComb.SubcomplexBounds.card_le_of_surjective`: over every field, if the reduction of `S` by `D`
  linear forms has a Lefschetz element from degree `e` to degree `e + 1`, and all subsets of `W`
  with `e + 1` elements are faces of `S`, then `|W| ≤ D + 1`.
* `TopComb.SubcomplexBounds.card_le_of_isGorensteinStar`,
  `TopComb.SubcomplexBounds.card_le_of_homeomorph_sphere`: if all subsets of `W` with `e + 1`
  elements are faces of a triangulated sphere of dimension `d`, where `e ≤ d ≤ 2 e`, then
  `|W| ≤ d + 2`.
* `TopComb.SubcomplexBounds.not_completeSkeleton_le`: **the `d`-skeleton of the simplex with
  `2 d + 3` vertices is not a subcomplex of a triangulation of the sphere `S^{2d}`.** For `d = 1`
  this is the graph `K_5`.

The last statement is the case of simplicial embeddings of the theorem of E. R. van Kampen and
A. Flores, which is in the library for continuous maps (`TopComb.van_kampen_flores`). The proof here
is algebraic: it uses the Lefschetz property instead of the van Kampen obstruction. That the
Lefschetz property excludes this complex was shown by G. Kalai, with algebraic shifting; see
Remark 4.9 of K. Adiprasito, arXiv:1812.10454.
-/

@[expose] public section

open MvPolynomial PreAbstractSimplicialComplex TopComb.FaceRing TopComb.GTheorem Module

namespace TopComb.SubcomplexBounds

universe u v

/-- The complex of the nonempty subsets of `W` with at most `e` elements: the skeleton of dimension
`e - 1` of the simplex on `W`. -/
def completeSkeleton {ι : Type*} (W : Finset ι) (e : ℕ) : PreAbstractSimplicialComplex ι where
  faces := {σ | σ ⊆ W ∧ σ.Nonempty ∧ σ.card ≤ e}
  isRelLowerSet_faces := fun _ hσ => ⟨hσ.2.1, fun _ hτ hne =>
    ⟨hτ.trans hσ.1, hne, (Finset.card_le_card hτ).trans hσ.2.2⟩⟩

theorem mem_completeSkeleton {ι : Type*} {W : Finset ι} {e : ℕ} {σ : Finset ι} :
    σ ∈ completeSkeleton W e ↔ σ ⊆ W ∧ σ.Nonempty ∧ σ.card ≤ e := Iff.rfl

/-! ### The dimensions -/

section Dimension

variable {ι k : Type*} [Fintype ι] [DecidableEq ι] [Field k] {D : ℕ}
  {K : PreAbstractSimplicialComplex ι} {Θ : Matrix (Fin D) ι k}

/-- **The reduction of a complex with complete skeleton.** Let `K` be a complex with all vertices in
`W`, and suppose that all nonempty subsets of `W` with at most `e` elements are faces of `K`. If the
`D` linear forms `Θ` restrict to a basis of the linear forms on some set `τ ⊆ W` with `D` elements,
the part of degree `e` of the face ring modulo `Θ` has the dimension
`multichoose (|W| - D) e = binom (|W| - D + e - 1) e`. -/
theorem finrank_gradedPiece_of_complete {W τ : Finset ι} {e : ℕ} (hKW : ∀ σ ∈ K, σ ⊆ W)
    (hK : ∀ σ ⊆ W, σ.Nonempty → σ.card ≤ e → σ ∈ K) (hτW : τ ⊆ W) (hτ : τ.card = D)
    (hΘ : SpansFace Θ τ) :
    finrank k (gradedPiece K Θ e) = (W.card - D).multichoose e := by
  let κ := {v : ι // v ∈ W ∧ v ∉ τ}
  set V := Submodule.span k (Set.range Θ) with hV
  -- The forms are determined by their restrictions to `τ`.
  have hinj : ∀ a ∈ V, (∀ v ∈ τ, a v = 0) → a = 0 := by
    intro a ha h0
    have h1 := finrank_vanishing_le hΘ hτ
    rw [Nat.sub_self, Nat.le_zero, Submodule.finrank_eq_zero] at h1
    have h2 : a ∈ V ⊓ LinearMap.ker (LinearMap.funLeft k k ((↑) : τ → ι)) :=
      ⟨ha, funext fun v => h0 v v.2⟩
    rw [h1] at h2
    exact (Submodule.mem_bot k).mp h2
  have hδ : ∀ u : ι, ∃ a : ι → k, u ∈ τ → a ∈ V ∧ ∀ v ∈ τ, a v = if v = u then 1 else 0 :=
    fun u => by
      by_cases hu : u ∈ τ
      · obtain ⟨a, h1, h2⟩ := hΘ.exists_dual hu
        exact ⟨a, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨0, fun h => absurd h hu⟩
  choose δ hδ using hδ
  have hexp : ∀ a ∈ V, a = ∑ u ∈ τ, a u • δ u := by
    intro a ha
    refine sub_eq_zero.mp (hinj _ (sub_mem ha (Submodule.sum_mem _ fun u hu =>
      Submodule.smul_mem _ _ (hδ u hu).1)) fun v hv => ?_)
    rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_eq_single v, Pi.smul_apply,
      (hδ v hv).2 v hv, ite_eq_left rfl, smul_eq_mul, mul_one, sub_self]
    · intro u hu huv
      rw [Pi.smul_apply, (hδ u hu).2 v hv, ite_eq_right huv.symm, smul_zero]
    · exact fun h => absurd hv h
  -- The elimination homomorphism.
  let g : ι → MvPolynomial κ k := fun v =>
    if h : v ∈ W ∧ v ∉ τ then X ⟨v, h⟩ else
      if v ∈ τ then - ∑ w : κ, δ v w • X w else 0
  have hg1 : ∀ w : κ, g w = X w := fun w => dite_eq_left w.2
  have hg2 : ∀ v ∈ τ, g v = - ∑ w : κ, δ v w • X w := fun v hv =>
    (dite_eq_right fun h => h.2 hv).trans (ite_eq_left hv)
  have hg3 : ∀ v ∉ W, g v = 0 := fun v hv =>
    (dite_eq_right fun h => hv h.1).trans (ite_eq_right fun h => hv (hτW h))
  have hgh : ∀ v, (g v).IsHomogeneous 1 := by
    intro v
    by_cases h1 : v ∈ W ∧ v ∉ τ
    · rw [hg1 ⟨v, h1⟩]
      exact isHomogeneous_X _ _
    · by_cases h2 : v ∈ τ
      · rw [hg2 v h2]
        exact (IsHomogeneous.sum _ _ _ fun w _ => by
          rw [smul_eq_C_mul]; exact isHomogeneous_C_mul_X _ _).neg
      · rw [hg3 v fun h => h1 ⟨h, h2⟩]
        exact isHomogeneous_zero _ _ _
  set Ψ : MvPolynomial ι k →ₐ[k] MvPolynomial κ k := aeval g with hΨ
  have hΨX : ∀ v, Ψ (X v) = g v := fun v => aeval_X _ _
  -- The linear forms are eliminated.
  have hsplit : ∀ {M : Type _} [AddCommMonoid M] (F : ι → M), (∀ v ∉ W, F v = 0) →
      ∑ v, F v = ∑ v ∈ τ, F v + ∑ w : κ, F w := by
    intro M _ F hF
    rw [← Finset.sum_subset (Finset.subset_univ W) fun v _ hv => hF v hv,
      ← Finset.sum_sdiff hτW, add_comm]
    congr 1
    exact Finset.sum_subtype _ (fun v => Finset.mem_sdiff) F
  have hΨδ : ∀ u ∈ τ, Ψ (linForm ι k (δ u)) = 0 := by
    intro u hu
    rw [linForm_apply, map_sum, hsplit _ fun v hv => by rw [map_smul, hΨX, hg3 v hv, smul_zero],
      Finset.sum_eq_single u, map_smul, hΨX, hg2 u hu, (hδ u hu).2 u hu, ite_eq_left rfl, one_smul,
      neg_add_eq_zero]
    · exact Finset.sum_congr rfl fun w _ => by rw [map_smul, hΨX, hg1]
    · intro v hv hvu
      rw [(hδ u hu).2 v hv, ite_eq_right hvu, zero_smul, map_zero]
    · exact fun h => absurd hu h
  have hΨV : ∀ a ∈ V, Ψ (linForm ι k a) = 0 := by
    intro a ha
    rw [hexp a ha, map_sum, map_sum]
    exact Finset.sum_eq_zero fun u hu => by rw [map_smul, map_smul, hΨδ u hu, smul_zero]
  have hΨm : ∀ m : ι →₀ ℕ, m.degree = e → m.support ∉ augFaces K → Ψ (monomial m 1) = 0 := by
    intro m hm hmK
    have h1 : ¬ m.support ⊆ W := fun h => hmK (m.support.eq_empty_or_nonempty.imp id fun hne =>
      hK _ h hne ((card_support_le_degree m).trans_eq hm))
    obtain ⟨v, hv, hvW⟩ := Finset.not_subset.mp h1
    rw [hΨ, aeval_monomial, Finsupp.prod, Finset.prod_eq_zero hv, mul_zero]
    rw [hg3 v hvW, zero_pow (Finsupp.mem_support_iff.mp hv)]
  -- The kernels of the two maps agree in degree `e`.
  have hker1 : ∀ p : MvPolynomial ι k, p.IsHomogeneous e → reduction K Θ p = 0 → Ψ p = 0 := by
    intro p hp h
    cases e with
    | zero =>
      obtain ⟨r, q, hr, hpr⟩ := reduction_eq_zero_iff.mp h
      have h1 : constantCoeff p = 0 := by
        rw [hpr, map_add, map_sum, Finset.sum_eq_zero, add_zero]
        · by_contra h0
          exact hr 0 (MvPolynomial.mem_support_iff.mpr h0) (.inl Finsupp.support_zero)
        · intro j _
          rw [map_mul, toMvPolynomial_eq_linForm, linForm_apply, map_sum,
            Finset.sum_eq_zero fun v _ => ?_, mul_zero]
          rw [smul_eq_C_mul, map_mul, constantCoeff_X, mul_zero]
      rw [← homogeneousComponent_eq_self hp, homogeneousComponent_zero]
      change Ψ (C (constantCoeff p)) = 0
      rw [h1, C_0, map_zero]
    | succ e =>
      exact mem_of_reduction_eq_zero (Θ := Θ) (W := LinearMap.ker Ψ.toLinearMap) hΨm
        (fun m _ j => (map_mul Ψ _ _).trans (by
          rw [hΨV _ (Submodule.subset_span ⟨j, rfl⟩), zero_mul])) hp h
  have hcomp : (reduction K Θ).comp ((rename ((↑) : κ → ι)).comp Ψ) = reduction K Θ := by
    ext v : 1
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hΨX]
    have h0 : ∀ v ∉ W, reduction K Θ (X v) = 0 := fun v hv => by
      refine reduction_monomial_eq_zero Θ fun h => hv ?_
      rw [Finsupp.support_single _ one_ne_zero] at h
      exact hKW _ ((mem_augFaces_of_nonempty (Finset.singleton_nonempty v)).mp h)
        (Finset.mem_singleton_self v)
    by_cases h1 : v ∈ W ∧ v ∉ τ
    · rw [hg1 ⟨v, h1⟩, rename_X]
    · by_cases h2 : v ∈ τ
      · have h3 := reduction_linForm_eq_zero K (hδ v h2).1
        rw [linForm_apply, map_sum, hsplit _ fun v hv => by rw [map_smul, h0 v hv, smul_zero],
          Finset.sum_eq_single v, map_smul, (hδ v h2).2 v h2, ite_eq_left rfl, one_smul,
          add_eq_zero_iff_eq_neg] at h3
        · rw [hg2 v h2, map_neg, map_neg, h3, map_sum, map_sum]
          refine congrArg _ (Finset.sum_congr rfl fun w _ => ?_)
          rw [map_smul, map_smul, map_smul, rename_X]
        · intro w hw hwv
          rw [(hδ v h2).2 w hw, ite_eq_right hwv, zero_smul, map_zero]
        · exact fun h => absurd h2 h
      · have h3 : v ∉ W := fun h => h1 ⟨h, h2⟩
        rw [hg3 v h3, map_zero, map_zero, h0 v h3]
  have hker2 : ∀ p : MvPolynomial ι k, Ψ p = 0 → reduction K Θ p = 0 := fun p h => by
    rw [← hcomp, AlgHom.comp_apply, AlgHom.comp_apply, h, map_zero, map_zero]
  -- Comparison of the ranks.
  have hmap : (homogeneousSubmodule ι k e).map Ψ.toLinearMap = homogeneousSubmodule κ k e := by
    refine le_antisymm ?_ fun q hq => ⟨rename (↑) q, IsHomogeneous.rename_isHomogeneous hq, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      have := IsHomogeneous.aeval hp g hgh
      rwa [one_mul] at this
    · change Ψ (rename (↑) q) = q
      rw [hΨ, aeval_rename]
      have : g ∘ ((↑) : κ → ι) = X := funext hg1
      rw [this, aeval_X_left_apply]
  have hP : FiniteDimensional k (homogeneousSubmodule ι k e) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)
  have h1 := ((reduction K Θ).toLinearMap.domRestrict
    (homogeneousSubmodule ι k e)).finrank_range_add_finrank_ker
  have h2 := (Ψ.toLinearMap.domRestrict (homogeneousSubmodule ι k e)).finrank_range_add_finrank_ker
  have h3 : LinearMap.ker ((reduction K Θ).toLinearMap.domRestrict (homogeneousSubmodule ι k e)) =
      LinearMap.ker (Ψ.toLinearMap.domRestrict (homogeneousSubmodule ι k e)) :=
    le_antisymm (fun (p : homogeneousSubmodule ι k e) hp => hker1 p.1 p.2 hp)
      fun (p : homogeneousSubmodule ι k e) hp => hker2 p.1 hp
  rw [h3, LinearMap.range_domRestrict, ← h2, LinearMap.range_domRestrict, hmap,
    Nat.add_right_cancel_iff, TauCeti.finrank_homogeneousSubmodule_eq_multichoose] at h1
  have h4 : Fintype.card κ = W.card - D := by
    rw [Fintype.card_of_subtype (W \ τ) fun v => Finset.mem_sdiff, Finset.card_sdiff_of_subset hτW,
      hτ]
  rw [h4] at h1
  exact h1

omit [Fintype ι] in
/-- If all maximal minors of the matrix are not zero, the linear forms restrict to a basis of the
linear forms on each set of `D` vertices. -/
theorem spansFace_of_det_ne_zero
    (hΘ : ∀ g : Fin D → ι, Function.Injective g → (facetMatrix Θ g).det ≠ 0) {τ : Finset ι}
    (hτ : τ.card = D) : SpansFace Θ τ := by
  cases D with
  | zero =>
    rw [Finset.card_eq_zero] at hτ
    subst hτ
    exact spansFace_iff.mpr ⟨0, Subsingleton.elim _ _⟩
  | succ d =>
    refine spansFace_of_isPure (L := completeSkeleton τ (d + 1)) (isPure_iff.mpr fun σ hσ =>
      ⟨τ, ⟨subset_rfl, hσ.2.1.mono hσ.1, hτ.le⟩, hσ.1, hτ⟩) hΘ τ
      ⟨subset_rfl, Finset.card_pos.mp (by omega), hτ.le⟩

end Dimension

/-! ### Complete skeleta in spheres -/

theorem multichoose_lt_succ {m : ℕ} (hm : 2 ≤ m) (e : ℕ) :
    m.multichoose e < m.multichoose (e + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Nat.multichoose_succ_succ]
  refine Nat.lt_add_of_pos_left ?_
  rw [Nat.multichoose_eq]
  exact Nat.choose_pos (by omega)

/-- **A bound for complete skeleta from surjectivity.** Let `Θ` be `D` linear forms that restrict to
a basis of the linear forms on each set of `D` vertices, and suppose that multiplication by some
polynomial maps the part of degree `e` of the reduction of `S` onto the part of degree `e + 1`,
where `e ≤ D`. If all subsets with `e + 1` elements of a set `W` of vertices are faces of `S`, then
`|W| ≤ D + 1`. -/
theorem card_le_of_surjective {ι k : Type*} [Fintype ι] [DecidableEq ι] [Field k] {D : ℕ}
    {S : PreAbstractSimplicialComplex ι} {Θ : Matrix (Fin D) ι k}
    (hΘ : ∀ τ : Finset ι, τ.card = D → SpansFace Θ τ) {l : MvPolynomial ι k} {e : ℕ}
    (hS : ∀ x ∈ gradedPiece S Θ (e + 1), ∃ y ∈ gradedPiece S Θ e, reduction S Θ l * y = x)
    (hed : e ≤ D) {W : Finset ι} (hW : ∀ σ ⊆ W, σ.card = e + 1 → σ ∈ S) : W.card ≤ D + 1 := by
  by_contra! hlt
  have hle : completeSkeleton W (e + 1) ≤ S := by
    rintro σ ⟨h1, h2, h3⟩
    obtain ⟨τ, hτ, hτW, hτc⟩ := Finset.exists_subsuperset_card_eq h1 h3
      (by omega : e + 1 ≤ W.card)
    exact (S.isRelLowerSet_faces (hW τ hτW hτc)).2 hτ h2
  obtain ⟨τ, hτW, hτ⟩ := Finset.exists_subset_card_eq (s := W) (n := D) (by omega)
  have h1 := finrank_gradedPiece_le_of_le hle hS
  rw [finrank_gradedPiece_of_complete (K := completeSkeleton W (e + 1)) (W := W) (fun σ hσ => hσ.1)
      (fun σ h1 h2 h3 => ⟨h1, h2, h3⟩) hτW hτ (hΘ τ hτ),
    finrank_gradedPiece_of_complete (K := completeSkeleton W (e + 1)) (W := W) (fun σ hσ => hσ.1)
      (fun σ h1 h2 h3 => ⟨h1, h2, h3.trans (Nat.le_succ e)⟩) hτW hτ (hΘ τ hτ)] at h1
  exact absurd h1 (not_le.mpr (multichoose_lt_succ (by omega) e))

section GorensteinStar

variable {k : Type u} [Field k] [CharP k 2] {ι : Type v} [DecidableEq ι]
  {S : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- Let `S` be a Gorenstein* complex of dimension `d` in characteristic two, on a finite set of
vertices, and `e ≤ d ≤ 2 e`. If all subsets with `e + 1` elements of a set `W` of vertices are faces
of `S`, then `|W| ≤ d + 2`. -/
theorem card_le_of_isGorensteinStar [Finite ι] (hS : IsGorensteinStar k S d) {e : ℕ}
    (he : d ≤ 2 * e) (hed : e ≤ d) {W : Finset ι}
    (hW : ∀ σ ⊆ W, σ.card = e + 1 → σ ∈ S) : W.card ≤ d + 2 := by
  have := Fintype.ofFinite ι
  have hspan : ∀ τ : Finset ι, τ.card = d + 1 → SpansFace (genericMatrix k ι (d + 1)) τ :=
    fun τ hτ => spansFace_of_det_ne_zero (Θ := genericMatrix k ι (d + 1))
      (fun g hg => det_genericMatrix_ne_zero hg) hτ
  exact card_le_of_surjective hspan (exists_genericForm_mul_eq hS he hed) (by omega) hW

end GorensteinStar

section Sphere

variable {ι : Type v} [DecidableEq ι] {S : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- **Complete skeleta in triangulated spheres.** Let `S` be a finite simplicial complex whose
polyhedron is homeomorphic to the sphere `S^d`, and let `e ≤ d ≤ 2 e`. If all subsets with `e + 1`
elements of a set `W` of vertices are faces of `S`, then `|W| ≤ d + 2`. -/
theorem card_le_of_homeomorph_sphere (hS : S.faces.Finite)
    (s : Nerve.Poly S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) {e : ℕ}
    (he : d ≤ 2 * e) (hed : e ≤ d) {W : Finset ι}
    (hW : ∀ σ ⊆ W, σ.card = e + 1 → σ ∈ S) : W.card ≤ d + 2 := by
  classical
  obtain ⟨κ, _, f, L, rfl⟩ := exists_map_eq_of_finite hS
  by_contra! hlt
  have hL : ∀ v ∈ W, ∃ a, f a = v := by
    intro v hv
    obtain ⟨σ, hvσ, hσW, hσ⟩ := Finset.exists_subsuperset_card_eq
      (Finset.singleton_subset_iff.mpr hv) (n := e + 1) (by simp) (by omega)
    obtain ⟨t, -, rfl⟩ := mem_map_iff.mp (hW σ hσW hσ)
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp (Finset.singleton_subset_iff.mp hvσ)
    exact ⟨a, ha⟩
  have hWf : (W.preimage f f.injective.injOn).map f = W := by
    ext v
    rw [Finset.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact Finset.mem_preimage.mp ha
    · intro hv
      obtain ⟨a, rfl⟩ := hL v hv
      exact ⟨a, Finset.mem_preimage.mpr hv, rfl⟩
  have := card_le_of_isGorensteinStar
    (LocalHomology.isGorensteinStar_of_homeomorph_sphere (k := ZMod 2)
      ((Nerve.relabelHomeomorph L f).trans s)) he hed (W := W.preimage f f.injective.injOn)
    fun σ hσ hc => by
      have h1 := hW (σ.map f) (by rw [← hWf]; exact Finset.map_subset_map.mpr hσ)
        ((Finset.card_map f).trans hc)
      obtain ⟨t, ht, hts⟩ := mem_map_iff.mp h1
      rw [← Finset.map_eq_image] at hts
      rwa [← Finset.map_injective f hts]
  rw [← hWf, Finset.card_map] at hlt
  omega

/-- **The theorem of van Kampen and Flores for subcomplexes of triangulated spheres.** The
`d`-skeleton of the simplex with `2 d + 3` vertices is not a subcomplex of a finite simplicial
complex whose polyhedron is homeomorphic to the sphere `S^{2d}`. For `d = 1`: the complete graph
`K_5` is not a subcomplex of a triangulation of `S^2`. -/
theorem not_completeSkeleton_le (hS : S.faces.Finite)
    (s : Nerve.Poly S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * d + 1))) 1) {W : Finset ι}
    (hW : W.card = 2 * d + 3) : ¬ completeSkeleton W (d + 1) ≤ S := fun h => by
  have := card_le_of_homeomorph_sphere hS s (e := d) le_rfl (by omega) (W := W)
    fun σ hσ hc => h ⟨hσ, Finset.card_pos.mp (by omega), hc.le⟩
  omega

end Sphere

end TopComb.SubcomplexBounds
