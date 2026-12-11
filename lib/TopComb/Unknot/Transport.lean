module

public import TopComb.Unknot.SunnyChain
public import TopComb.Unknot.SimplicialStep
public import TopComb.Unknot.NonverticalSimplex
public import TopComb.Unknot.PrismComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Basic
public import Mathlib.Data.Finset.Grade

@[expose] public section

/-!
# Simplicial collapses transported through a PL embedding

In Zeeman's Lemma 23 every collapse happens in an abstract cone `C ⊆ E`, inside one geometric
simplicial complex `J`, and is carried to the ball `X ⊆ F × ℝ` by a PL embedding `g = f⁻¹`, affine
on every simplex of `J`.

* `TopComb.subSpace P`: the underlying set of a precomplex `P` of finite subsets of `E`.
* `TopComb.linStep_image_of_isFreePair`: an elementary simplicial collapse of a subcomplex
  `P ≤ J` (TauCeti's `IsFreePair`, `deletion`) maps to a linear collapse step
  (`TopComb.LinStep`): the image of the removed simplex is a non-vertical linear simplex, and the
  cell condition holds. Non-verticality comes from the finite vertical fibres of `g |J|`
  (Lemma 22 (ii)), as in `TopComb.affineIndependent_fst_of_finite_fibres`.
* `TopComb.isNonverticalPoly_image`: the image of every subcomplex is a finite union of non-vertical
  simplices.
* `TopComb.sunnyChain_image_of_collapsesTo`: a simplicial collapse `P ↘ P'` whose total removed set
  is sunny maps to a sunny chain (`TopComb.SunnyChain`).
* `TopComb.collapsesTo_of_le`: a collapse of a subcomplex `A ≤ P` whose removed faces have all their
  cofaces in `A` is a collapse of `P`.

## The setting (`TopComb.IsPLEmbedding J g`)

`g : E → F × ℝ` is affine on each simplex of `J` and injective on `|J|`.
-/

noncomputable section

open Set Geometry

namespace TopComb

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ### Affine images of simplices -/

theorem affineMap_simplexBaryMap {k : ℕ} (A : E →ᵃ[ℝ] G) (v : Fin (k + 1) → E)
    {w : Fin (k + 1) → ℝ} (hw : ∑ i, w i = 1) :
    A (simplexBaryMap v w) = simplexBaryMap (fun i => A (v i)) w := by
  rw [simplexBaryMap_eq_affineCombination _ hw, simplexBaryMap_eq_affineCombination _ hw,
    Finset.map_affineCombination _ _ _ hw]
  rfl

/-- An affine map injective on a simplex keeps its vertices affinely independent. -/
theorem affineIndependent_comp_of_injOn {k : ℕ} {v : Fin (k + 1) → E}
    (hv : AffineIndependent ℝ v) (B : E →ᵃ[ℝ] G)
    (hB : InjOn B (convexHull ℝ (range v))) : AffineIndependent ℝ fun i => B (v i) := by
  rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq]
  intro w₁ w₂ h₁ h₂ heq
  set d : Fin (k + 1) → ℝ := w₁ - w₂
  set M : ℝ := 1 + ∑ i, |d i|
  have hM : 0 < M := by
    have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => abs_nonneg (d i))
    simp only [M]; linarith
  have hk : (0 : ℝ) < k + 1 := by positivity
  set t : ℝ := 1 / ((k + 1) * M)
  have ht : 0 < t := by positivity
  set β : Fin (k + 1) → ℝ := fun _ => 1 / (k + 1)
  have hβ : β ∈ modelSimplex k := ⟨fun _ => by simp only [β]; positivity, by
    simp only [β, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp⟩
  have hdsum : ∑ i, d i = 0 := by simp [d, Finset.sum_sub_distrib, h₁, h₂]
  have hu : β + t • d ∈ modelSimplex k := by
    refine ⟨fun i => ?_, ?_⟩
    · have hdi : |d i| ≤ M := by
        have := Finset.single_le_sum (fun j _ => abs_nonneg (d j)) (Finset.mem_univ i)
        simp only [M]
        linarith
      have h1 : t * |d i| ≤ 1 / (k + 1) := by
        calc t * |d i| ≤ t * M := mul_le_mul_of_nonneg_left hdi ht.le
          _ = 1 / (k + 1) := by simp only [t]; field_simp
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, β]
      nlinarith [neg_abs_le (d i), mul_le_mul_of_nonneg_left (neg_abs_le (d i)) ht.le]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hdsum, mul_zero, add_zero]
      exact hβ.2
  have hlin : ∀ (p : Fin (k + 1) → G) (x y : Fin (k + 1) → ℝ) (s : ℝ),
      simplexBaryMap p (x + s • y) = simplexBaryMap p x + s • simplexBaryMap p y := by
    intro p x y s
    simp only [simplexBaryMap_apply, Pi.add_apply, Pi.smul_apply, add_smul, smul_eq_mul,
      Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
  have hlinE : ∀ (p : Fin (k + 1) → G) (x y : Fin (k + 1) → ℝ),
      simplexBaryMap p (x - y) = simplexBaryMap p x - simplexBaryMap p y := by
    intro p x y
    simp only [simplexBaryMap_apply, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
  have hd0 : simplexBaryMap (fun i => B (v i)) d = 0 := by
    rw [hlinE, simplexBaryMap_eq_affineCombination _ h₁, simplexBaryMap_eq_affineCombination _ h₂]
    exact sub_eq_zero.2 heq
  have hmem : ∀ x ∈ modelSimplex k, simplexBaryMap v x ∈ convexHull ℝ (range v) := fun x hx => by
    rw [← simplexBaryMap_image_modelSimplex]; exact ⟨x, hx, rfl⟩
  have hBeq : B (simplexBaryMap v (β + t • d)) = B (simplexBaryMap v β) := by
    rw [affineMap_simplexBaryMap _ _ hu.2, affineMap_simplexBaryMap _ _ hβ.2, hlin, hd0,
      smul_zero, add_zero]
  have := injOn_simplexBaryMap hv hu hβ (hB (hmem _ hu) (hmem _ hβ) hBeq)
  have htd : t • d = 0 := by
    have h2 : β + t • d = β + 0 := by rw [add_zero]; exact this
    exact add_left_cancel h2
  have hd : d = 0 := (smul_eq_zero.1 htd).resolve_left ht.ne'
  exact sub_eq_zero.1 hd

/-! ### Subcomplexes of a geometric complex -/

/-- The underlying set of a precomplex of finite subsets of `E`. -/
def subSpace (P : PreAbstractSimplicialComplex E) : Set E :=
  ⋃ s ∈ P.faces, convexHull ℝ (s : Set E)

theorem subSpace_mono {P P' : PreAbstractSimplicialComplex E} (h : P' ≤ P) :
    subSpace P' ⊆ subSpace P :=
  biUnion_mono (fun _ hs => h hs) fun _ _ => subset_rfl

/-- A subcomplex of a geometric simplicial complex, as a geometric simplicial complex. -/
def subComplex (J : SimplicialComplex ℝ E) (P : PreAbstractSimplicialComplex E)
    (hP : P ≤ J.toPreAbstractSimplicialComplex) : SimplicialComplex ℝ E where
  toPreAbstractSimplicialComplex := P
  indep hs := J.indep (hP hs)
  inter_subset_convexHull hs ht := J.inter_subset_convexHull (hP hs) (hP ht)

theorem space_subComplex (J : SimplicialComplex ℝ E) (P : PreAbstractSimplicialComplex E)
    (hP : P ≤ J.toPreAbstractSimplicialComplex) : (subComplex J P hP).space = subSpace P := rfl

theorem subSpace_le_space {J : SimplicialComplex ℝ E} {P : PreAbstractSimplicialComplex E}
    (hP : P ≤ J.toPreAbstractSimplicialComplex) : subSpace P ⊆ J.space :=
  subSpace_mono (P := J.toPreAbstractSimplicialComplex) hP

/-- **`g` is a PL embedding of `|J|`**: affine on every simplex of `J`, injective on `|J|`. -/
structure IsPLEmbedding (J : SimplicialComplex ℝ E) (g : E → F × ℝ) : Prop where
  affine : ∀ s ∈ J.faces, ∃ A : E →ᵃ[ℝ] F × ℝ, EqOn g A (convexHull ℝ (s : Set E))
  injOn : InjOn g J.space

section Embedding

variable {J : SimplicialComplex ℝ E} {g : E → F × ℝ}

/-- With finite vertical fibres, `g` is injective on the projection of each simplex: two points
of a simplex with the same projection agree. -/
theorem IsPLEmbedding.eq_of_fst_eq (hg : IsPLEmbedding J g)
    (hfin : ∀ y : F, {q ∈ g '' J.space | q.1 = y}.Finite) {s : Finset E} (hs : s ∈ J.faces)
    {A : E →ᵃ[ℝ] F × ℝ} (hA : EqOn g A (convexHull ℝ (s : Set E))) {x y : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) (hy : y ∈ convexHull ℝ (s : Set E))
    (hxy : (g x).1 = (g y).1) : x = y := by
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap x y t ∈ convexHull ℝ (s : Set E) :=
    fun t ht => (convex_convexHull ℝ _).lineMap_mem hx hy ht
  have hsJ : convexHull ℝ (s : Set E) ⊆ J.space := SimplicialComplex.convexHull_subset_space hs
  by_contra hne
  have hAne : A x ≠ A y := fun h => hne (hg.injOn (hsJ hx) (hsJ hy) (by rw [hA hx, hA hy, h]))
  have hsub : (fun t => AffineMap.lineMap (A x) (A y) t) '' Icc (0 : ℝ) 1 ⊆
      {q ∈ g '' J.space | q.1 = (g x).1} := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨⟨AffineMap.lineMap x y t, hsJ (hseg t ht), ?_⟩, ?_⟩
    · rw [hA (hseg t ht), AffineMap.apply_lineMap]
    · have hxy' : (A y).1 = (A x).1 := by rw [← hA hx, ← hA hy, hxy]
      show (AffineMap.lineMap (A x) (A y) t).1 = (g x).1
      rw [hA hx, AffineMap.lineMap_apply]
      simp [hxy']
  have hinf : ((fun t => AffineMap.lineMap (A x) (A y) t) '' Icc (0 : ℝ) 1).Infinite :=
    (Set.Icc_infinite zero_lt_one).image (AffineMap.lineMap_injective ℝ hAne).injOn
  exact hinf ((hfin _).subset hsub)

/-- The vertices of a simplex of `J`, mapped by `g`, project to affinely independent points. -/
theorem IsPLEmbedding.affineIndependent_fst (hg : IsPLEmbedding J g)
    (hfin : ∀ y : F, {q ∈ g '' J.space | q.1 = y}.Finite) {s : Finset E} (hs : s ∈ J.faces)
    {k : ℕ} {v : Fin (k + 1) → E} (hv : AffineIndependent ℝ v)
    (hvs : range v = s) : AffineIndependent ℝ fun i => (g (v i)).1 := by
  obtain ⟨A, hA⟩ := hg.affine s hs
  have hvA : ∀ i, (g (v i)).1 = ((LinearMap.fst ℝ F ℝ).toAffineMap.comp A) (v i) := fun i => by
    have : v i ∈ convexHull ℝ (s : Set E) := subset_convexHull ℝ _ (hvs ▸ mem_range_self i)
    simp [hA this]
  simp_rw [hvA]
  refine affineIndependent_comp_of_injOn hv _ fun x hx y hy hxy => ?_
  rw [hvs] at hx hy
  refine hg.eq_of_fst_eq hfin hs hA hx hy ?_
  rw [hA hx, hA hy]
  exact hxy

/-- **The image of a subcomplex is a finite union of non-vertical simplices.** -/
theorem isNonverticalPoly_image [DecidableEq E] (hg : IsPLEmbedding J g) (hJ : J.faces.Finite)
    (hfin : ∀ y : F, {q ∈ g '' J.space | q.1 = y}.Finite) {Q : Set F}
    (hQ : ∀ q ∈ g '' J.space, q.1 ∈ Q) {P : PreAbstractSimplicialComplex E}
    (hP : P ≤ J.toPreAbstractSimplicialComplex) : IsNonverticalPoly Q (g '' subSpace P) := by
  have hfP : (P.faces).Finite := hJ.subset fun s hs => hP hs
  obtain ⟨S, hS⟩ := hfP.exists_finset_coe
  set n := S.card
  set e : Fin n ≃ S := S.equivFin.symm
  have heP : ∀ i, (e i : Finset E) ∈ P.faces := fun i => by
    rw [← hS]; exact Finset.mem_coe.2 (e i).2
  have hcard : ∀ i, (e i : Finset E).card = ((e i : Finset E).card - 1) + 1 := fun i => by
    have := (J.nonempty_of_mem_faces (hP (heP i))).card_pos
    omega
  refine ⟨n, fun i => (e i : Finset E).card - 1, fun i j => g (enum (hcard i) j), fun i => ?_,
    fun i => ?_, ?_⟩
  · have hmem : (e i : Finset E) ∈ J.faces := hP (heP i)
    exact hg.affineIndependent_fst hfin hmem (affineIndependent_enum _ (J.indep hmem))
      (range_enum _)
  · have hmem : (e i : Finset E) ∈ J.faces := hP (heP i)
    intro y hy
    rw [projHull, ← simplexBaryMap_image_modelSimplex] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    obtain ⟨A, hA⟩ := hg.affine _ hmem
    have hv : ∀ j, enum (hcard i) j ∈ convexHull ℝ ((e i : Finset E) : Set E) := fun j =>
      subset_convexHull ℝ _ (enum_mem _ j)
    have hpt : simplexBaryMap (fun j => (g (enum (hcard i) j))) w =
        g (simplexBaryMap (enum (hcard i)) w) := by
      have hx : simplexBaryMap (enum (hcard i)) w ∈ convexHull ℝ ((e i : Finset E) : Set E) := by
        rw [← range_enum (hcard i), ← simplexBaryMap_image_modelSimplex]; exact ⟨w, hw, rfl⟩
      rw [hA hx, affineMap_simplexBaryMap _ _ hw.2]
      exact congrArg (fun p => simplexBaryMap p w) (funext fun j => hA (hv j))
    rw [← fst_simplexBaryMap, hpt]
    refine hQ _ ⟨_, SimplicialComplex.convexHull_subset_space hmem ?_, rfl⟩
    rw [← range_enum (hcard i), ← simplexBaryMap_image_modelSimplex]
    exact ⟨w, hw, rfl⟩
  · ext q
    simp only [mem_image, mem_iUnion, subSpace]
    constructor
    · rintro ⟨x, ⟨s, hs, hx⟩, rfl⟩
      obtain ⟨i, hi⟩ : ∃ i, (e i : Finset E) = s :=
        ⟨e.symm ⟨s, by rw [← Finset.mem_coe, hS]; exact hs⟩, by simp⟩
      subst hi
      have hmem : (e i : Finset E) ∈ J.faces := hP hs
      obtain ⟨A, hA⟩ := hg.affine _ hmem
      refine ⟨i, ?_⟩
      rw [← range_enum (hcard i), ← simplexBaryMap_image_modelSimplex] at hx
      obtain ⟨w, hw, rfl⟩ := hx
      rw [← simplexBaryMap_image_modelSimplex]
      refine ⟨w, hw, ?_⟩
      have hx : simplexBaryMap (enum (hcard i)) w ∈ convexHull ℝ ((e i : Finset E) : Set E) := by
        rw [← range_enum (hcard i), ← simplexBaryMap_image_modelSimplex]; exact ⟨w, hw, rfl⟩
      rw [hA hx, affineMap_simplexBaryMap _ _ hw.2]
      exact congrArg (fun p => simplexBaryMap p w)
        (funext fun j => (hA (subset_convexHull ℝ _ (enum_mem _ j))))
    · rintro ⟨i, hq⟩
      have hmem : (e i : Finset E) ∈ J.faces := hP (heP i)
      obtain ⟨A, hA⟩ := hg.affine _ hmem
      rw [← simplexBaryMap_image_modelSimplex] at hq
      obtain ⟨w, hw, rfl⟩ := hq
      have hx : simplexBaryMap (enum (hcard i)) w ∈ convexHull ℝ ((e i : Finset E) : Set E) := by
        rw [← range_enum (hcard i), ← simplexBaryMap_image_modelSimplex]; exact ⟨w, hw, rfl⟩
      refine ⟨_, ⟨e i, heP i, hx⟩, ?_⟩
      rw [hA hx, affineMap_simplexBaryMap _ _ hw.2]
      exact congrArg (fun p => simplexBaryMap p w)
        (funext fun j => (hA (subset_convexHull ℝ _ (enum_mem _ j))).symm)

/-- **An elementary simplicial collapse is a linear collapse step after transport.** If
`P ≤ J` and `(σ, τ)` is a free pair of `P`, then `g |P| ↘ g |P − σ|` is a `LinStep`: the removed
simplex is `g (conv τ)`, with apex the vertex of `τ` outside `σ`. -/
theorem linStep_image_of_isFreePair [DecidableEq E] (hg : IsPLEmbedding J g)
    (hfin : ∀ y : F, {q ∈ g '' J.space | q.1 = y}.Finite) {P : PreAbstractSimplicialComplex E}
    (hP : P ≤ J.toPreAbstractSimplicialComplex) {σ τ : Finset E} (h : P.IsFreePair σ τ) :
    LinStep (g '' subSpace P) (g '' subSpace (P.deletion σ)) := by
  have hP' : P.deletion σ ≤ J.toPreAbstractSimplicialComplex :=
    PreAbstractSimplicialComplex.deletion_le.trans hP
  set K := subComplex J P hP
  set L := subComplex J (P.deletion σ) hP'
  have hfree : K.toPreAbstractSimplicialComplex.IsFreePair σ τ := h
  have hKL : L.toPreAbstractSimplicialComplex = K.toPreAbstractSimplicialComplex.deletion σ := rfl
  have hspace : subSpace P = subSpace (P.deletion σ) ∪ convexHull ℝ (τ : Set E) :=
    space_eq_union_of_isFreePair hfree hKL
  have hinter : convexHull ℝ (τ : Set E) ∩ subSpace (P.deletion σ) =
      ⋃ x ∈ σ, convexHull ℝ ((τ.erase x : Finset E) : Set E) :=
    convexHull_inter_space_of_isFreePair hfree hKL
  -- the apex
  obtain ⟨a, haσ, hτ⟩ := Finset.covBy_iff_exists_insert.1 h.covBy
  have hσne : σ.Nonempty := J.nonempty_of_mem_faces (hP h.lower_mem)
  set d := σ.card - 1
  have hd : σ.card = d + 1 := by have := hσne.card_pos; omega
  set v : Fin (d + 2) → E := Fin.cons a (enum hd)
  have hτJ : τ ∈ J.faces := hP h.upper_mem
  have hrange : range v = τ := by
    rw [Fin.range_cons, range_enum, ← hτ, Finset.coe_insert]
  have hvinj : Function.Injective v := by
    refine Fin.cons_injective_iff.2 ⟨?_, enum_injective hd⟩
    rw [range_enum]
    exact haσ
  have hv : AffineIndependent ℝ v := by
    have := (J.indep hτJ).comp_embedding ⟨fun i => (⟨v i, by
      rw [← Finset.mem_coe, ← hrange]; exact mem_range_self i⟩ : τ), fun i j hij => hvinj
        (congrArg Subtype.val hij)⟩
    exact this
  obtain ⟨A, hA⟩ := hg.affine τ hτJ
  have hvτ : ∀ i, v i ∈ convexHull ℝ (τ : Set E) := fun i =>
    subset_convexHull ℝ _ (by rw [← hrange]; exact mem_range_self i)
  set c : Fin (d + 2) → F × ℝ := fun i => g (v i)
  have hcA : c = fun i => A (v i) := funext fun i => hA (hvτ i)
  have hbary : ∀ w ∈ modelSimplex (d + 1), simplexBaryMap v w ∈ convexHull ℝ (τ : Set E) :=
    fun w hw => by rw [← hrange, ← simplexBaryMap_image_modelSimplex]; exact ⟨w, hw, rfl⟩
  have hgbary : ∀ w ∈ modelSimplex (d + 1), g (simplexBaryMap v w) = simplexBaryMap c w :=
    fun w hw => by rw [hA (hbary w hw), affineMap_simplexBaryMap _ _ hw.2, hcA]
  have hτsub : convexHull ℝ (τ : Set E) ⊆ J.space := SimplicialComplex.convexHull_subset_space hτJ
  have hP'J : subSpace (P.deletion σ) ⊆ J.space := subSpace_le_space hP'
  -- membership of a point of `conv τ` in `|P − σ|`, in barycentric coordinates
  have hfacet : ∀ w ∈ modelSimplex (d + 1),
      simplexBaryMap v w ∈ subSpace (P.deletion σ) ↔ ∃ l : Fin (d + 1), w l.succ = 0 := by
    intro w hw
    constructor
    · intro hmem
      have : simplexBaryMap v w ∈ convexHull ℝ (τ : Set E) ∩ subSpace (P.deletion σ) :=
        ⟨hbary w hw, hmem⟩
      rw [hinter] at this
      simp only [mem_iUnion] at this
      obtain ⟨y, hyσ, hy⟩ := this
      obtain ⟨l, rfl⟩ := exists_enum_eq hd hyσ
      have herase : ((τ.erase (enum hd l) : Finset E) : Set E) =
          v '' ↑(Finset.univ.erase l.succ) := by
        ext z
        constructor
        · intro hz
          obtain ⟨hzne, hzτ⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hz)
          obtain ⟨i, rfl⟩ : z ∈ range v := by rw [hrange]; exact Finset.mem_coe.2 hzτ
          refine ⟨i, Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun hi => hzne ?_,
            Finset.mem_univ _⟩), rfl⟩
          rw [hi]; rfl
        · rintro ⟨i, hi, rfl⟩
          have hi' := (Finset.mem_erase.1 (Finset.mem_coe.1 hi)).1
          refine Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun h' => hi' (hvinj (h'.trans rfl)), ?_⟩)
          rw [← Finset.mem_coe, ← hrange]; exact mem_range_self i
      rw [herase, convexHull_image_eq] at hy
      obtain ⟨w', ⟨hw', hw'0⟩, hw'eq⟩ := hy
      have := injOn_simplexBaryMap hv hw' hw hw'eq
      refine ⟨l, ?_⟩
      rw [← this]
      exact hw'0 _ (by simp)
    · rintro ⟨l, hl⟩
      have : simplexBaryMap v w ∈ convexHull ℝ (τ : Set E) ∩ subSpace (P.deletion σ) := by
        rw [hinter]
        simp only [mem_iUnion]
        refine ⟨enum hd l, enum_mem hd l, ?_⟩
        have hsub : v '' ↑(Finset.univ.erase l.succ) ⊆ ((τ.erase (enum hd l) : Finset E) : Set E) := by
          rintro _ ⟨i, hi, rfl⟩
          have hi' := (Finset.mem_erase.1 (Finset.mem_coe.1 hi)).1
          refine Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun h' => hi' (hvinj (h'.trans rfl)), ?_⟩)
          rw [← Finset.mem_coe, ← hrange]; exact mem_range_self i
        refine convexHull_mono hsub ?_
        rw [convexHull_image_eq]
        refine ⟨w, ⟨hw, fun j hj => ?_⟩, rfl⟩
        have : j = l.succ := by
          by_contra hne
          exact hj (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩))
        rw [this]; exact hl
      exact this.2
  refine ⟨d, c, ?_, ?_, ?_, ?_⟩
  · rw [hspace, image_union]
    congr 1
    rw [← hrange, ← simplexBaryMap_image_modelSimplex, ← simplexBaryMap_image_modelSimplex,
      image_image]
    exact image_congr fun w hw => hgbary w hw
  · exact hg.affineIndependent_fst hfin hτJ hv hrange
  · intro w hw hl
    rw [← hgbary w hw]
    exact mem_image_of_mem g ((hfacet w hw).2 hl)
  · intro w hw hmem
    rw [← hgbary w hw] at hmem
    obtain ⟨x, hx, hxeq⟩ := hmem
    have := hg.injOn (hP'J hx) (hτsub (hbary w hw)) hxeq
    exact (hfacet w hw).1 (this ▸ hx)

theorem exists_isFreePair_eq_deletion {ι : Type*} {K L : PreAbstractSimplicialComplex ι}
    (h : PreAbstractSimplicialComplex.ElementaryCollapsesTo K L) :
    ∃ σ τ : Finset ι, K.IsFreePair σ τ ∧ L = K.deletion σ := by
  obtain ⟨σ, τ, hfree, -, hmem⟩ := h.exists_pair
  refine ⟨σ, τ, hfree, SetLike.ext fun ω => ?_⟩
  rw [hmem, ← PreAbstractSimplicialComplex.mem_deletion_of_isFreePair K hfree]
  exact PreAbstractSimplicialComplex.mem_deletion.symm

theorem reflTransGen_of_collapsesTo {ι : Type*} {K L : PreAbstractSimplicialComplex ι}
    (h : PreAbstractSimplicialComplex.CollapsesTo K L) :
    Relation.ReflTransGen PreAbstractSimplicialComplex.ElementaryCollapsesTo K L :=
  PreAbstractSimplicialComplex.CollapsesTo.trans_induction_on h (fun _ => .refl)
    (fun h => .single h) fun _ _ a b => a.trans b

theorem collapsesTo_of_reflTransGen {ι : Type*} {K L : PreAbstractSimplicialComplex ι}
    (h : Relation.ReflTransGen PreAbstractSimplicialComplex.ElementaryCollapsesTo K L) :
    PreAbstractSimplicialComplex.CollapsesTo K L := by
  induction h with
  | refl => exact .refl _
  | tail _ h ih => exact ih.tail h

/-- **A simplicial collapse is a chain of linear steps after transport.** -/
theorem linChain_image_of_collapsesTo [DecidableEq E] (hg : IsPLEmbedding J g)
    (hfin : ∀ y : F, {q ∈ g '' J.space | q.1 = y}.Finite) {P P' : PreAbstractSimplicialComplex E}
    (hP : P ≤ J.toPreAbstractSimplicialComplex)
    (h : PreAbstractSimplicialComplex.CollapsesTo P P') :
    Relation.ReflTransGen (fun Y Y' => LinStep Y Y' ∧ ∃ P₁ : PreAbstractSimplicialComplex E,
      P' ≤ P₁ ∧ P₁ ≤ P ∧ Y' = g '' subSpace P₁) (g '' subSpace P) (g '' subSpace P') := by
  have hle' := h.le
  replace h := reflTransGen_of_collapsesTo h
  clear hle'
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | @head P₀ P₁ hstep hrest ih =>
    obtain ⟨σ, τ, hfree, rfl⟩ := exists_isFreePair_eq_deletion hstep
    have hle : P₀.deletion σ ≤ P₀ := PreAbstractSimplicialComplex.deletion_le
    refine Relation.ReflTransGen.head ⟨linStep_image_of_isFreePair hg hfin hP hfree,
      _, (collapsesTo_of_reflTransGen hrest).le, hle, rfl⟩ ?_
    refine Relation.ReflTransGen.mono (fun Y Y' hY => ?_) _ _ (ih (hle.trans hP))
    obtain ⟨hs, P₂, h1, h2, h3⟩ := hY
    exact ⟨hs, P₂, h1, h2.trans hle, h3⟩

/-- **A sunny simplicial collapse is a sunny chain after transport.** If the total removed set
`g |P| \ g |P'|` contains no point lying strictly below a point of `g |P|`, then every step is
sunny. -/
theorem sunnyChain_image_of_collapsesTo [DecidableEq E] (hg : IsPLEmbedding J g)
    (hJ : J.faces.Finite) (hfin : ∀ y : F, {q ∈ g '' J.space | q.1 = y}.Finite) {Q : Set F}
    (hQ : ∀ q ∈ g '' J.space, q.1 ∈ Q) {P P' : PreAbstractSimplicialComplex E}
    (hP : P ≤ J.toPreAbstractSimplicialComplex)
    (h : PreAbstractSimplicialComplex.CollapsesTo P P')
    (hsunny : SunnyRemoval (g '' subSpace P) (g '' subSpace P')) :
    SunnyChain Q (g '' subSpace P) (g '' subSpace P') := by
  have hchain := linChain_image_of_collapsesTo hg hfin hP h
  -- strengthen the chain with the invariant `Y ⊆ g |P|` and `g |P'| ⊆ Y`
  suffices H : ∀ Y, Relation.ReflTransGen (fun Y Y' => LinStep Y Y' ∧ ∃ P₁ : PreAbstractSimplicialComplex E,
      P' ≤ P₁ ∧ P₁ ≤ P ∧ Y' = g '' subSpace P₁) Y (g '' subSpace P') →
      Y ⊆ g '' subSpace P → SunnyChain Q Y (g '' subSpace P') from H _ hchain subset_rfl
  intro Y hY
  induction hY using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun _ => Relation.ReflTransGen.refl
  | @head Y₀ Y₁ hstep hrest ih =>
    intro hY₀
    obtain ⟨hlin, P₁, h1, h2, rfl⟩ := hstep
    have hY₁ : g '' subSpace P₁ ⊆ g '' subSpace P := image_mono (subSpace_mono h2)
    refine Relation.ReflTransGen.head ⟨hlin, fun q hq hq' p hp hpq => ?_,
      isNonverticalPoly_image hg hJ hfin hQ (h2.trans hP)⟩ (ih hY₁)
    refine hsunny q (hY₀ hq) (fun h' => hq' ?_) p (hY₀ hp) hpq
    exact image_mono (subSpace_mono h1) h'

/-- **Collapsing a subcomplex inside a larger one.** If `A ≤ P`, `A ↘ A'`, and every face of `P`
containing a removed face of `A` lies in `A`, then `P` collapses onto `P` with the removed faces
deleted. -/
theorem collapsesTo_of_le {ι : Type*} {P A A' : PreAbstractSimplicialComplex ι} (hAP : A ≤ P)
    (h : PreAbstractSimplicialComplex.CollapsesTo A A')
    (hcof : ∀ ρ ∈ A, ρ ∉ A' → ∀ ω ∈ P, ρ ⊆ ω → ω ∈ A) :
    ∃ P' : PreAbstractSimplicialComplex ι, PreAbstractSimplicialComplex.CollapsesTo P P' ∧
      ∀ ω, ω ∈ P' ↔ ω ∈ P ∧ (ω ∈ A → ω ∈ A') := by
  replace h := reflTransGen_of_collapsesTo h
  induction h using Relation.ReflTransGen.head_induction_on generalizing P with
  | refl => exact ⟨P, .refl _, fun ω => ⟨fun h => ⟨h, id⟩, fun h => h.1⟩⟩
  | @head A₀ A₁ hstep hrest ih =>
    obtain ⟨σ, τ, hfree, rfl⟩ := exists_isFreePair_eq_deletion hstep
    have hA1A0 : A₀.deletion σ ≤ A₀ := PreAbstractSimplicialComplex.deletion_le
    have hA'A1 := (collapsesTo_of_reflTransGen hrest).le
    -- `(σ, τ)` is free in `P`
    have hσA' : σ ∉ A' := fun h' =>
      (PreAbstractSimplicialComplex.mem_deletion.1 (hA'A1 h')).2 subset_rfl
    have hfreeP : P.IsFreePair σ τ := by
      refine ⟨hAP hfree.lower_mem, hAP hfree.upper_mem, hfree.lower_ssubset_upper,
        fun ω hω hσω => hfree.eq_lower_or_eq_upper (hcof σ hfree.lower_mem hσA' ω hω hσω) hσω⟩
    have hle1 : A₀.deletion σ ≤ P.deletion σ := fun ω hω => by
      obtain ⟨hωA, hσω⟩ := PreAbstractSimplicialComplex.mem_deletion.1 hω
      exact PreAbstractSimplicialComplex.mem_deletion.2 ⟨hAP hωA, hσω⟩
    have hcof1 : ∀ ρ ∈ A₀.deletion σ, ρ ∉ A' → ∀ ω ∈ P.deletion σ, ρ ⊆ ω → ω ∈ A₀.deletion σ := by
      intro ρ hρ hρA' ω hω hρω
      obtain ⟨hωP, hσω⟩ := PreAbstractSimplicialComplex.mem_deletion.1 hω
      obtain ⟨hρA, hσρ⟩ := PreAbstractSimplicialComplex.mem_deletion.1 hρ
      exact PreAbstractSimplicialComplex.mem_deletion.2
        ⟨hcof ρ hρA (fun h' => hρA' h') ω hωP hρω, hσω⟩
    obtain ⟨P', hcol, hP'⟩ := ih hle1 hcof1
    refine ⟨P', PreAbstractSimplicialComplex.CollapsesTo.head (.of_isFreePair hfreeP rfl) hcol,
      fun ω => ?_⟩
    rw [hP', PreAbstractSimplicialComplex.mem_deletion]
    constructor
    · rintro ⟨⟨hωP, hσω⟩, himp⟩
      exact ⟨hωP, fun hωA => himp (PreAbstractSimplicialComplex.mem_deletion.2 ⟨hωA, hσω⟩)⟩
    · rintro ⟨hωP, himp⟩
      refine ⟨⟨hωP, fun hσω => ?_⟩, fun hω1 => himp (hA1A0 hω1)⟩
      rcases hfreeP.eq_lower_or_eq_upper hωP hσω with rfl | rfl
      · exact hσA' (himp hfree.lower_mem)
      · exact (PreAbstractSimplicialComplex.mem_deletion.1 (hA'A1 (himp hfree.upper_mem))).2
          hfree.lower_ssubset_upper.subset

end Embedding

end TopComb
