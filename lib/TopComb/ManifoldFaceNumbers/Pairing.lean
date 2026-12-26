module

public import TopComb.ManifoldFaceNumbers.DehnSommerville
public import TopComb.ManifoldFaceNumbers.Elimination

/-!
# Poincaré duality for the face rings of homology manifolds in characteristic two

Let `L` be a closed homology manifold of dimension `d ≥ 1` over a field `F` of characteristic two,
`D = d + 1`, and let `H = F[L] / (Θ)` be the reduction of its face ring by `D` linear forms in
general position. The degree map defines a pairing `H_i × H_{D-i} → F`. For a homology sphere it is
perfect. For a homology manifold its radical in the degrees `1 ≤ i ≤ D - 1` consists of the
elements that vanish on the stars of all vertices.

* `TopComb.ManifoldFaceNumbers.exists_degreeMap_ne_zero`: **the radical of the pairing.** For a
  polynomial `p` of degree `i ≤ d` whose class is not in the kernel of the restrictions to the stars
  there is a monomial `x^m` of degree `D - i` with `deg(p x^m) ≠ 0`.
* `TopComb.ManifoldFaceNumbers.degreeMap_mul_eq_zero`: the converse.
* `TopComb.ManifoldFaceNumbers.novikSwartzNumber_sub_of_charTwo`: **the Dehn–Sommerville equations**
  `h''_{D-s} = h''_s` for `1 ≤ s ≤ D - 1` for all closed homology manifolds over a field of
  characteristic two.
* `TopComb.ManifoldFaceNumbers.hasBettiSymmetry_of_charTwo`: **Poincaré duality for the Betti
  numbers** `β_i = β_{d-i}` of a closed homology manifold over a field of characteristic two.

The proof uses the Poincaré duality of the face rings of the vertex links, which are homology
spheres: if `p` does not vanish on the star of `v`, then the class of `p` in the reduction of the
face ring of the link has a nonzero product with a monomial, and the degree map of the link is the
degree map of `L` after the multiplication by `x_v`. No orientation and no topological duality is
needed. The results on the numbers `h''` are due to I. Novik and E. Swartz, *Gorenstein rings
through face rings of manifolds*, arXiv:0806.1017, for all fields and orientable homology manifolds.
-/

@[expose] public section

open MvPolynomial PreAbstractSimplicialComplex TopComb.FaceRing TopComb.GTheorem Module

namespace TopComb.ManifoldFaceNumbers

variable {ι F : Type*} [LinearOrder ι] [Fintype ι] [Field F] {L : PreAbstractSimplicialComplex ι}
  {e : ℕ} {Θ : Matrix (Fin (e + 1 + 1)) ι F} {t : Fin (e + 1 + 1) → F}

/-- The assumptions for the degree map hold for a closed homology manifold of positive dimension. -/
theorem isFacetSystem_of_isHomologyManifold (hL : IsHomologyManifold F L (e + 1)) (hne : L ≠ ⊥)
    (hΘ : ∀ g : Fin (e + 1 + 1) → ι, Function.Injective g → (facetMatrix Θ g).det ≠ 0)
    (ht : ∀ g : Fin (e + 1 + 1) → ι, Function.Injective g → ∀ a, facetPoint Θ t g (g a) ≠ 0) :
    IsFacetSystem L Θ t (facetList L (e + 1 + 1)) :=
  isFacetSystem_of_isPure hL.isPure hne
    (fun _ hσ hc => hL.ncard_facets (Nat.succ_ne_zero e) hσ hc) hΘ ht

/-- If a homogeneous polynomial of degree `i ≤ e + 1` does not vanish on the star of `v`, its class
in the reduction of the face ring of the link of `v` has a product of nonzero degree with a monomial
of degree `e + 1 - i` that does not contain `x_v`. -/
theorem exists_link_monomial [CharP F 2] (hL : IsHomologyManifold F L (e + 1))
    (hΘ : ∀ g : Fin (e + 1 + 1) → ι, Function.Injective g → (facetMatrix Θ g).det ≠ 0)
    (ht : ∀ g : Fin (e + 1 + 1) → ι, Function.Injective g → ∀ a, facetPoint Θ t g (g a) ≠ 0)
    {v : ι} (hvL : {v} ∈ L) (hv : Θ 0 v ≠ 0) {i : ℕ} (hi : i ≤ e + 1) {p : MvPolynomial ι F}
    (hp : p.IsHomogeneous i) (h : p ∉ starIdeal F L {v} ⊔ formIdeal Θ) :
    ∃ m : ι →₀ ℕ, m.degree = e + 1 - i ∧ v ∉ m.support ∧
      degreeMap (elimMatrix Θ v) (elimVector Θ t v) (facetList (link L {v}) (e + 1))
        (elimHom Θ v p * monomial m 1) ≠ 0 := by
  have hlk : IsGorensteinStar F (link L {v}) e :=
    hL.isGorensteinStar_link hvL (by rw [Finset.card_singleton, add_comm])
  have hsys := isFacetSystem_elimMatrix (t := t) hlk hv hΘ ht
  have hspan : ∀ σ ∈ link L {v}, SpansFace (elimMatrix Θ v) σ := fun σ hσ => by
    obtain ⟨-, hdis, hσL⟩ := mem_link.mp hσ
    refine spansFace_elimMatrix hv (Finset.disjoint_singleton_right.mp hdis) ?_
    rw [Finset.insert_eq, Finset.union_comm]
    exact spansFace_of_isPure hL.isPure hΘ _ hσL
  have hrank := finrank_gradedPiece_of_spansFace hlk.isCohenMacaulay hlk.isPure hlk.ne_bot hspan
  have hsum : ∑ i ∈ Finset.range (e + 1 + 1),
      finrank F (gradedPiece (link L {v}) (elimMatrix Θ v) i) =
        Fintype.card (Facets (link L {v}) (e + 1)) := by
    have h := sum_hNumber (K := link L {v}) (d := e + 1) (Nat.succ_le_succ (Nat.zero_le e))
    rw [card_facets]
    simp only [← hrank] at h
    exact_mod_cast h
  have hsymm : ∀ i ≤ e + 1, finrank F (gradedPiece (link L {v}) (elimMatrix Θ v) (e + 1 - i)) =
      finrank F (gradedPiece (link L {v}) (elimMatrix Θ v) i) := fun i hi => by
    have h := hlk.hNumber_sub_eq hi
    rw [← hrank, ← hrank] at h
    exact_mod_cast h
  obtain ⟨m, hm, hne⟩ := hsys.exists_degreeMap_ne_zero hsum hsymm hi (isHomogeneous_elimHom hp)
    fun h0 => h (mem_of_reduction_elimHom_eq_zero hvL hv h0)
  refine ⟨m, hm, fun hvm => hne ?_, hne⟩
  rw [degreeMap_apply]
  refine Finset.sum_eq_zero fun f _ => ?_
  have h1 : facetPoint (elimMatrix Θ v) (elimVector Θ t v) (facetList (link L {v}) (e + 1) f) v =
      0 := by
    refine facetPoint_of_notMem fun a ha => ?_
    have h1 : facetList (link L {v}) (e + 1) f a ∈
        Finset.univ.image (facetList (link L {v}) (e + 1) f) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ a)
    rw [ha, image_facetList f] at h1
    exact notMem_of_facets_link f h1
  rw [map_mul, eval_monomial_eq_zero hvm h1, mul_zero, mul_zero]

/-- If the class of a homogeneous polynomial `p` of degree `i ≤ e + 1` does not vanish on the star
of the vertex `v`, there is a monomial of degree `e + 2 - i` that contains `x_v` such that the
degree of the product is not zero. -/
theorem exists_degreeMap_ne_zero_of_notMem [CharP F 2] (hL : IsHomologyManifold F L (e + 1))
    (hne : L ≠ ⊥)
    (hΘ : ∀ g : Fin (e + 1 + 1) → ι, Function.Injective g → (facetMatrix Θ g).det ≠ 0)
    (ht : ∀ g : Fin (e + 1 + 1) → ι, Function.Injective g → ∀ a, facetPoint Θ t g (g a) ≠ 0)
    (h0 : ∀ v, Θ 0 v ≠ 0) {i : ℕ} (hi : i ≤ e + 1) {p : MvPolynomial ι F} (hp : p.IsHomogeneous i)
    {v : ι} (hvL : {v} ∈ L) (hpv : p ∉ starIdeal F L {v} ⊔ formIdeal Θ) :
    ∃ m : ι →₀ ℕ, m.degree = e + 1 + 1 - i ∧ m v ≠ 0 ∧
      degreeMap Θ t (facetList L (e + 1 + 1)) (p * monomial m 1) ≠ 0 := by
  obtain ⟨m, hm, hvm, hdeg⟩ := exists_link_monomial hL hΘ ht hvL (h0 v) hi hp hpv
  refine ⟨m + Finsupp.single v 1, by rw [map_add, Finsupp.degree_single, hm]; omega, by simp, ?_⟩
  have hq : ∀ x c, eval (Function.update x v c) (elimHom Θ v p * monomial m 1) =
      eval x (elimHom Θ v p * monomial m 1) := fun x c => by
    rw [map_mul, map_mul, eval_update_elimHom, eval_monomial, eval_monomial]
    refine congrArg (fun y => _ * (1 * y)) (Finsupp.prod_congr fun w hw => ?_)
    rw [Function.update_of_ne fun h : w = v => hvm (h ▸ hw)]
  have h1 := degreeMap_X_mul (L := L) (Nat.succ_ne_zero e) (h0 v) hΘ ht hq
  have h2 : p * monomial (m + Finsupp.single v 1) 1 =
      MvPolynomial.X v * (elimHom Θ v p * monomial m 1) +
        (p - elimHom Θ v p) * (MvPolynomial.X v * monomial m 1) := by
    rw [monomial_add_single, pow_one]
    ring
  have h3 : degreeMap Θ t (facetList L (e + 1 + 1))
      ((p - elimHom Θ v p) * (MvPolynomial.X v * monomial m 1)) = 0 := by
    refine (isFacetSystem_of_isHomologyManifold hL hne hΘ ht).degreeMap_eq_zero_of_isHomogeneous
      ?_ ?_
    · have := (hp.sub (isHomogeneous_elimHom (Θ := Θ) (v := v) hp)).mul
        ((isHomogeneous_X F v).mul (isHomogeneous_monomial (1 : F) hm))
      rwa [show i + (1 + (e + 1 - i)) = e + 1 + 1 by omega] at this
    · exact (reduction_eq_zero_iff_mem Θ).mpr (Ideal.mul_mem_right _ _
        (Ideal.mem_sup_right (sub_elimHom_mem (h0 v) p)))
  rw [h2, map_add, h3, add_zero, h1]
  exact mul_ne_zero (inv_ne_zero (h0 v)) hdeg

/-- **The radical of the pairing.** Let `L` be a closed homology manifold of dimension `e + 1` over
a field `F` of characteristic two and `Θ` a matrix of `e + 2` linear forms in general position. If
the class of a homogeneous polynomial `p` of degree `i ≤ e + 1` does not vanish on the stars of all
vertices, there is a monomial of degree `e + 2 - i` such that the degree of the product is not
zero. -/
theorem exists_degreeMap_ne_zero [CharP F 2] (hL : IsHomologyManifold F L (e + 1)) (hne : L ≠ ⊥)
    (hΘ : ∀ g : Fin (e + 1 + 1) → ι, Function.Injective g → (facetMatrix Θ g).det ≠ 0)
    (ht : ∀ g : Fin (e + 1 + 1) → ι, Function.Injective g → ∀ a, facetPoint Θ t g (g a) ≠ 0)
    (h0 : ∀ v, Θ 0 v ≠ 0) {i : ℕ} (hi : i ≤ e + 1) {p : MvPolynomial ι F} (hp : p.IsHomogeneous i)
    (h : p ∉ starKernelLift L Θ) :
    ∃ m : ι →₀ ℕ, m.degree = e + 1 + 1 - i ∧
      degreeMap Θ t (facetList L (e + 1 + 1)) (p * monomial m 1) ≠ 0 := by
  rw [mem_starKernelLift_iff] at h
  push Not at h
  obtain ⟨v, hvL, hpv⟩ := h
  obtain ⟨m, hm, -, hdeg⟩ := exists_degreeMap_ne_zero_of_notMem hL hne hΘ ht h0 hi hp hvL hpv
  exact ⟨m, hm, hdeg⟩

/-- The elements that vanish on the stars of all vertices are in the radical of the pairing. -/
theorem degreeMap_mul_eq_zero [CharP F 2] (hL : IsHomologyManifold F L (e + 1)) (hne : L ≠ ⊥)
    (hΘ : ∀ g : Fin (e + 1 + 1) → ι, Function.Injective g → (facetMatrix Θ g).det ≠ 0)
    (ht : ∀ g : Fin (e + 1 + 1) → ι, Function.Injective g → ∀ a, facetPoint Θ t g (g a) ≠ 0)
    {i j : ℕ} (hj : j ≠ 0) (hij : i + j = e + 1 + 1) {p q : MvPolynomial ι F}
    (hp : p.IsHomogeneous i) (hq : q.IsHomogeneous j) (h : p ∈ starKernelLift L Θ) :
    degreeMap Θ t (facetList L (e + 1 + 1)) (p * q) = 0 := by
  refine (isFacetSystem_of_isHomologyManifold hL hne hΘ ht).degreeMap_eq_zero_of_isHomogeneous
    (hij ▸ hp.mul hq) ?_
  rw [q.as_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hd : m.degree = j := by
    by_contra hne'
    exact mem_support_iff.mp hm (hq.coeff_eq_zero hne')
  obtain ⟨u, hu⟩ : ∃ u, m u ≠ 0 := by
    by_contra h'
    push Not at h'
    rw [show m = 0 from Finsupp.ext h', map_zero] at hd
    exact hj hd.symm
  have hmm : m - Finsupp.single u 1 + Finsupp.single u 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
  have hcomm : ∀ a : F, p * (monomial (m - Finsupp.single u 1) a * MvPolynomial.X u) =
      MvPolynomial.X u * p * monomial (m - Finsupp.single u 1) a := fun a => by ring
  rw [← hmm, monomial_add_single, pow_one, hcomm, map_mul,
    reduction_X_mul_eq_zero Θ h, zero_mul]

/-! ### Dimensions -/

/-- The left and the right rank of a pairing agree. -/
theorem finrank_range_flip_eq {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W]
    [Module F W] [FiniteDimensional F W] (B : V →ₗ[F] W →ₗ[F] F) :
    finrank F (LinearMap.range B.flip) = finrank F (LinearMap.range B) := by
  have h1 : B.flip = B.dualMap.comp (Module.evalEquiv F W).toLinearMap := by
    ext w v
    rfl
  rw [h1, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
    LinearMap.finrank_range_dualMap_eq_finrank_range]

/-- The number `h''_s` does not depend on the field in a tower of fields. -/
theorem novikSwartzNumber_ringHom {k : Type*} [Field k] (φ : k →+* F) (D s : ℕ) :
    novikSwartzNumber F L D s = novikSwartzNumber k L D s := by
  have h1 : ∀ j, finrank F (homologyOfCard F (augFaces L) j) =
      finrank k (homologyOfCard k (augFaces L) j) :=
    FaceRingLocalCohomology.finrank_homologyOfCard_ringHom φ
      (FaceRingLocalCohomology.isLowerSet_augFaces L)
  simp only [novikSwartzNumber, FaceRingLocalCohomology.schenzelNumber, h1]

/-- The number `h''_s` is the dimension of a quotient of the face ring in degree `s`. -/
theorem finrank_map_truncatedKernel_eq (hL : IsHomologyManifold F L (e + 1)) (hne : L ≠ ⊥)
    (hΘ : ∀ g : Fin (e + 1 + 1) → ι, Function.Injective g → (facetMatrix Θ g).det ≠ 0) (s : ℕ) :
    (finrank F ((homogeneousSubmodule ι F s).map
      ((truncatedKernel L Θ {s | s < e + 1 + 1}).restrictScalars F).mkQ) : ℤ) =
        novikSwartzNumber F L (e + 1 + 1) s := by
  have hspan := spansFace_of_isPure hL.isPure hΘ
  have h1 := finrank_map_truncatedKernel {s | s < e + 1 + 1} hL.isBuchsbaum hL.isPure hne hspan s
  rw [novikSwartzNumber, ← FaceRingLocalCohomology.finrank_gradedPiece_of_isBuchsbaum
    hL.isBuchsbaum hL.isPure hne hspan, ← h1]
  simp only [Set.mem_ofPred_eq]
  split_ifs <;> push_cast <;> ring

/-- The kernel of the pairing in the degrees `1 ≤ i ≤ e + 1`. -/
theorem forall_degreeMap_eq_zero_iff [CharP F 2] (hL : IsHomologyManifold F L (e + 1)) (hne : L ≠ ⊥)
    (hΘ : ∀ g : Fin (e + 1 + 1) → ι, Function.Injective g → (facetMatrix Θ g).det ≠ 0)
    (ht : ∀ g : Fin (e + 1 + 1) → ι, Function.Injective g → ∀ a, facetPoint Θ t g (g a) ≠ 0)
    (h0 : ∀ v, Θ 0 v ≠ 0) {i j : ℕ} (hj : j ≠ 0) (hij : i + j = e + 1 + 1) {p : MvPolynomial ι F}
    (hp : p.IsHomogeneous i) : (∀ q : MvPolynomial ι F, q.IsHomogeneous j →
      degreeMap Θ t (facetList L (e + 1 + 1)) (p * q) = 0) ↔
        p ∈ truncatedKernel L Θ {s | s < e + 1 + 1} := by
  refine Iff.trans ?_ ((mem_truncatedKernel_iff Θ _ hp).trans
    (and_iff_left fun h => absurd (show i < e + 1 + 1 by omega) h)).symm
  refine ⟨fun h => ?_, fun h q hq => degreeMap_mul_eq_zero hL hne hΘ ht hj hij hp hq h⟩
  by_contra hker
  obtain ⟨m, hm, hdeg⟩ := exists_degreeMap_ne_zero hL hne hΘ ht h0 (by omega) hp hker
  exact hdeg (h _ (isHomogeneous_monomial _ (by omega)))

/-- The symmetry of the dimensions in complementary degrees. -/
theorem finrank_map_truncatedKernel_symm [CharP F 2] (hL : IsHomologyManifold F L (e + 1))
    (hne : L ≠ ⊥)
    (hΘ : ∀ g : Fin (e + 1 + 1) → ι, Function.Injective g → (facetMatrix Θ g).det ≠ 0)
    (ht : ∀ g : Fin (e + 1 + 1) → ι, Function.Injective g → ∀ a, facetPoint Θ t g (g a) ≠ 0)
    (h0 : ∀ v, Θ 0 v ≠ 0) {i j : ℕ} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i + j = e + 1 + 1) :
    finrank F ((homogeneousSubmodule ι F i).map
      ((truncatedKernel L Θ {s | s < e + 1 + 1}).restrictScalars F).mkQ) =
    finrank F ((homogeneousSubmodule ι F j).map
      ((truncatedKernel L Θ {s | s < e + 1 + 1}).restrictScalars F).mkQ) := by
  have hfin : ∀ s, FiniteDimensional F (homogeneousSubmodule ι F s) := fun s =>
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ s)
  let B : homogeneousSubmodule ι F i →ₗ[F] homogeneousSubmodule ι F j →ₗ[F] F :=
    ((LinearMap.mul F (MvPolynomial ι F)).compr₂
      (degreeMap Θ t (facetList L (e + 1 + 1)))).domRestrict₁₂ _ _
  have key : ∀ {V : Type _} [AddCommGroup V] [Module F V] {s : ℕ}
      (b : homogeneousSubmodule ι F s →ₗ[F] V),
      (∀ p, b p = 0 ↔ (p : MvPolynomial ι F) ∈ truncatedKernel L Θ {s | s < e + 1 + 1}) →
      finrank F (LinearMap.range b) = finrank F ((homogeneousSubmodule ι F s).map
        ((truncatedKernel L Θ {s | s < e + 1 + 1}).restrictScalars F).mkQ) := by
    intro V _ _ s b hb
    set a := ((truncatedKernel L Θ {s | s < e + 1 + 1}).restrictScalars F).mkQ.domRestrict
      (homogeneousSubmodule ι F s) with ha
    have hker : LinearMap.ker a = LinearMap.ker b := by
      ext p
      rw [LinearMap.mem_ker, LinearMap.mem_ker, hb]
      exact Submodule.Quotient.mk_eq_zero _
    rw [← LinearMap.range_domRestrict]
    exact le_antisymm (finrank_range_le_of_ker_le a b hker.le).1
      (finrank_range_le_of_ker_le b a hker.ge).1
  refine (key B fun p => ?_).symm.trans ((finrank_range_flip_eq B).symm.trans
    (key B.flip fun q => ?_))
  · rw [← forall_degreeMap_eq_zero_iff hL hne hΘ ht h0 hj hij p.2]
    exact ⟨fun h q hq => LinearMap.congr_fun h ⟨q, hq⟩, fun h => LinearMap.ext fun q => h q q.2⟩
  · rw [← forall_degreeMap_eq_zero_iff hL hne hΘ ht h0 hi (by omega : j + i = e + 1 + 1) q.2]
    refine ⟨fun h p hp => ?_, fun h => LinearMap.ext fun p => ?_⟩
    · rw [mul_comm]
      exact LinearMap.congr_fun h ⟨p, hp⟩
    · have := h p p.2
      rwa [mul_comm] at this

/-! ### Homology manifolds over a field of characteristic two -/

section Generic

variable {k : Type*} [Field k] [CharP k 2] {d : ℕ}

omit [CharP k 2] [LinearOrder ι] [Fintype ι] in
theorem genericMatrix_zero_ne_zero {n : ℕ} (v : ι) : genericMatrix k ι (n + 1) 0 v ≠ 0 := by
  rw [genericMatrix, Ne, FaithfulSMul.algebraMap_eq_zero_iff]
  exact X_ne_zero _

/-- **The Dehn–Sommerville equations for the numbers `h''` in characteristic two.** For every closed
homology manifold `L` of dimension `d` over a field of characteristic two,
`h''_{d+1-s}(L) = h''_s(L)` for `1 ≤ s ≤ d`. -/
theorem novikSwartzNumber_sub_of_charTwo (hL : IsHomologyManifold k L d) (hne : L ≠ ⊥) {s : ℕ}
    (hs : 1 ≤ s) (hsd : s ≤ d) :
    novikSwartzNumber k L (d + 1) (d + 1 - s) = novikSwartzNumber k L (d + 1) s := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  have φ := algebraMap k (GenericField k ι (e + 1 + 1))
  have hL' := hL.ringHom φ
  have hΘ : ∀ g : Fin (e + 1 + 1) → ι, Function.Injective g →
      (facetMatrix (genericMatrix k ι (e + 1 + 1)) g).det ≠ 0 :=
    fun _ hg => det_genericMatrix_ne_zero hg
  rw [← novikSwartzNumber_ringHom φ, ← novikSwartzNumber_ringHom φ,
    ← finrank_map_truncatedKernel_eq hL' hne hΘ, ← finrank_map_truncatedKernel_eq hL' hne hΘ]
  exact_mod_cast finrank_map_truncatedKernel_symm hL' hne hΘ
    (fun _ hg => facetPoint_genericMatrix_ne_zero hg) genericMatrix_zero_ne_zero (by omega)
    (by omega) (by omega)

/-- **Poincaré duality for the Betti numbers in characteristic two.** The Betti numbers of every
closed homology manifold `L` of dimension `d` over a field of characteristic two satisfy
`β_i = β_{d-i}`. -/
theorem hasBettiSymmetry_of_charTwo (hL : IsHomologyManifold k L d) (hne : L ≠ ⊥) :
    HasBettiSymmetry k L (d + 1) :=
  hL.isSemiEulerian.hasBettiSymmetry hne fun _ h1 h2 =>
    novikSwartzNumber_sub_of_charTwo hL hne h1 (Nat.lt_succ_iff.mp h2)

end Generic

end TopComb.ManifoldFaceNumbers
