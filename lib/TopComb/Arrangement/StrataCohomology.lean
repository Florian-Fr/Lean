module

public import TopComb.Arrangement.ChainConeCohomology
public import TopComb.Arrangement.ConeComparison
public import TopComb.Arrangement.ConeStrata
public import TopComb.Cech.FiniteDisjointUnion

/-!
# The cohomology of the union of a system of subspaces

Let `A` be a system of subspaces `W x` of `V`, indexed by a finite partially ordered set `L` with a
largest element `⊤` and `W ⊤ = V`. The cohomology of the pair formed by the one-point
compactification of `V` and the union of the subspaces `W x`, `x ≠ ⊤`, together with `∞`, is a
product over the elements of `L` (`TopComb.FlatSystem.nonempty_pairCohomologyEquiv`). The factor of
`⊤` is the cohomology with compact supports of `V` (`TopComb.Cech.normedEquiv`), and the factor of
`x ≠ ⊤` in degree `p` is the reduced cohomology in degree `p - dim W x - 2` of the order complex of
the open interval `(x, ⊤)` (`TopComb.FlatSystem.nonempty_stratumEquiv`).
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Limits Topology Module Opposite SSet
open scoped OnePoint

namespace TopComb

namespace Cech

section Pieces

variable {R : Type} [CommRing R]

/-- A product over `insert a s` is the product of the factor of `a` and the product over `s`. -/
theorem nonempty_piInsertEquiv {ι : Type*} [DecidableEq ι] {s : Finset ι} {a : ι} (ha : a ∉ s)
    (B : ι → Type*) [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)] :
    Nonempty ((∀ j : ↥(insert a s), B j) ≃ₗ[R] B a × ∀ j : s, B j) := by
  refine ⟨LinearEquiv.ofBijective (LinearMap.prod
    (LinearMap.proj (⟨a, Finset.mem_insert_self a s⟩ : ↥(insert a s)))
    (LinearMap.pi fun j : s =>
      LinearMap.proj (⟨j, Finset.mem_insert_of_mem j.2⟩ : ↥(insert a s)))) ⟨?_, ?_⟩⟩
  · intro f g hfg
    funext j
    obtain ⟨j, hj⟩ := j
    rcases Finset.mem_insert.1 hj with rfl | hj'
    · exact congrArg Prod.fst hfg
    · exact congrFun (congrArg Prod.snd hfg) ⟨j, hj'⟩
  · rintro ⟨x, f⟩
    refine ⟨fun j => if h : j.1 = a then cast (congrArg B h.symm) x else
      f ⟨j.1, (Finset.mem_insert.1 j.2).resolve_left h⟩, Prod.ext ?_ (funext fun j => ?_)⟩
    · exact dite_eq_left rfl
    · exact dite_eq_right fun h : j.1 = a => ha (h ▸ j.2)

/-- **Čech cohomology of a finite disjoint union of closed sets**: if finitely many pairwise
disjoint closed sets `F j` cover the paracompact Hausdorff space `Y` and `A` is closed, then
`Ȟⁿ(Y, A; M)` is the product of the groups `Ȟⁿ(F j, A ∩ F j; M)`. -/
theorem nonempty_piEquiv_of_pairwiseDisjoint {ι : Type*} (s : Finset ι) :
    ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y]
      (M : ModuleCat.{0} R) (F : ι → Set Y) {A : Set Y}, IsClosed A →
      (∀ j ∈ s, IsClosed (F j)) → (s : Set ι).PairwiseDisjoint F → (⋃ j ∈ s, F j) = univ →
      ∀ n : ℕ, Nonempty (cohomology PUnit.{1} Y A M n ≃ₗ[R]
        ∀ j : s, cohomology PUnit.{1} ↥(F j) (Subtype.val ⁻¹' A) M n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro Y _ _ _ M F A _ _ _ hcov n
    have : IsEmpty Y := ⟨fun y => by simpa using (hcov.symm ▸ mem_univ y : y ∈ ⋃ j ∈ (∅ :
      Finset ι), F j)⟩
    have := subsingleton_cohomology_of_isEmpty (G := PUnit.{1}) A .rel M n
    have h : IsEmpty ↥(∅ : Finset ι) := inferInstance
    exact ⟨0, 0, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
  | insert a s ha ih =>
    intro Y _ _ _ M F A hA hF hdisj hcov n
    set C : Set Y := ⋃ j ∈ s, F j with hCdef
    have hFa : IsClosed (F a) := hF a (Finset.mem_insert_self a s)
    have hC : IsClosed C :=
      isClosed_biUnion_finset fun j hj => hF j (Finset.mem_insert_of_mem hj)
    have hcov' : F a ∪ C = univ := by
      rw [← hcov, Finset.set_biUnion_insert]
    have hdisj' : F a ∩ C = ∅ := by
      refine eq_empty_of_forall_notMem fun y ⟨hya, hyC⟩ => ?_
      obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hyC
      have hne : a ≠ j := fun h => ha (h ▸ hj)
      exact (hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hj) hne).le_bot
        ⟨hya, hyj⟩
    have : ParacompactSpace ↥C := hC.isClosedEmbedding_subtypeVal.paracompactSpace
    obtain ⟨e⟩ := ih (Y := ↥C) M (fun j => Subtype.val ⁻¹' F j)
      (hA.preimage continuous_subtype_val)
      (fun j hj => (hF j (Finset.mem_insert_of_mem hj)).preimage continuous_subtype_val)
      (fun i hi j hj hij => ((hdisj (Finset.mem_insert_of_mem hi)
        (Finset.mem_insert_of_mem hj) hij).preimage _))
      (by
        refine eq_univ_of_forall fun y => ?_
        obtain ⟨j, hj, hy⟩ := mem_iUnion₂.1 y.2
        exact mem_iUnion₂.2 ⟨j, hj, hy⟩) n
    let e' : ∀ j : s, cohomology PUnit.{1} ↥(Subtype.val ⁻¹' F j : Set ↥C)
        (Subtype.val ⁻¹' (Subtype.val ⁻¹' A : Set ↥C)) M n ≃ₗ[R]
          cohomology PUnit.{1} ↥(F j) (Subtype.val ⁻¹' A) M n := fun j => by
      have hjC : F j ⊆ C := subset_biUnion_of_mem (u := F) j.2
      have hAB : (preimageValHomeomorphOfSubset hjC) ⁻¹' (Subtype.val ⁻¹' A : Set ↥(F j)) =
          (Subtype.val ⁻¹' (Subtype.val ⁻¹' A : Set ↥C) : Set ↥(Subtype.val ⁻¹' F j : Set ↥C)) :=
        rfl
      exact (cohomologyIsoOfHomeomorph .rel M n
        (preimageValHomeomorphOfSubset hjC) hAB).toLinearEquiv.symm
    obtain ⟨f⟩ := nonempty_piInsertEquiv (R := R) ha fun j =>
      cohomology PUnit.{1} ↥(F j) (Subtype.val ⁻¹' A) M n
    have g₁ := disjointUnionEquiv hA hFa hC hcov' M hdisj' n
    have g₂ := e ≪≫ₗ LinearEquiv.piCongrRight e'
    have g₃ := (LinearEquiv.refl R (cohomology PUnit.{1} ↥(F a) (Subtype.val ⁻¹' A) M n)).prodCongr
      g₂
    exact ⟨(g₁ ≪≫ₗ g₃) ≪≫ₗ f.symm⟩

end Pieces

section Suspension

variable {R : Type} [CommRing R] (M : ModuleCat.{0} R) (X : Type) [TopologicalSpace X]
  [LocallyCompactSpace X] [T2Space X]

/-- The cohomology with compact supports of `X × ℝ` vanishes in degree zero. -/
theorem subsingleton_cohomology_prod_real_zero :
    Subsingleton (cohomology PUnit.{1} (OnePoint (X × ℝ)) {∞} M 0) :=
  have := subsingleton_cohomology_seg_zero (C := OnePoint X) (C' := {∞})
    OnePoint.isClosed_infty M
  (bijective_cohomologyMap_suspCollapse M 0 (mem_singleton _)
    preimage_suspCollapse_infty).injective.subsingleton

/-- The cohomology with compact supports of `X × ℝᵏ` vanishes in degrees less than `k`. -/
theorem subsingleton_cohomology_prod_euclidean (k : ℕ) : ∀ i : ℕ, i < k →
    Subsingleton (cohomology PUnit.{1} (OnePoint (X × EuclideanSpace ℝ (Fin k))) {∞} M i) := by
  induction k with
  | zero => exact fun i h => absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    intro i h
    cases i with
    | zero =>
      have := subsingleton_cohomology_prod_real_zero M (X × EuclideanSpace ℝ (Fin k))
      exact (onePointEquiv M 0 (prodEuclideanSuccHomeomorph X k)).symm.injective.subsingleton
    | succ i =>
      have := ih i (Nat.lt_of_succ_lt_succ h)
      exact ((onePointEquiv M (i + 1) (prodEuclideanSuccHomeomorph X k)).symm ≪≫ₗ
        suspInftyMap M i).injective.subsingleton

/-- **The iterated suspension isomorphism**: `Ȟ_c^{i+k}(X × ℝᵏ; M) ≅ Ȟ_c^i(X; M)`. -/
theorem nonempty_prodEuclideanEquiv (i k : ℕ) :
    Nonempty (cohomology PUnit.{1} (OnePoint (X × EuclideanSpace ℝ (Fin k))) {∞} M (i + k) ≃ₗ[R]
      cohomology PUnit.{1} (OnePoint X) {∞} M i) := by
  induction k with
  | zero => exact ⟨(onePointEquiv M i (Homeomorph.prodUnique X (EuclideanSpace ℝ (Fin 0)))).symm⟩
  | succ k ih =>
    obtain ⟨e⟩ := ih
    exact ⟨(onePointEquiv M (i + k + 1) (prodEuclideanSuccHomeomorph X k)).symm ≪≫ₗ
      suspInftyMap M (i + k) ≪≫ₗ e⟩

variable (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The product with a real vector space of dimension `k` is the product with `ℝᵏ`. -/
def prodNormedHomeomorph {k : ℕ} (h : finrank ℝ V = k) :
    X × V ≃ₜ X × EuclideanSpace ℝ (Fin k) :=
  (Homeomorph.refl X).prodCongr (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ)
    (h.trans finrank_euclideanSpace_fin.symm)).toHomeomorph

/-- The cohomology with compact supports of `X × V` vanishes in degrees less than the dimension
of `V`. -/
theorem subsingleton_cohomology_prod_normed {i : ℕ} (h : i < finrank ℝ V) :
    Subsingleton (cohomology PUnit.{1} (OnePoint (X × V)) {∞} M i) :=
  have := subsingleton_cohomology_prod_euclidean M X (finrank ℝ V) i h
  (onePointEquiv M i (prodNormedHomeomorph X V rfl)).symm.injective.subsingleton

/-- `Ȟ_c^p(X × V; M) ≅ Ȟ_c^i(X; M)` for a real vector space `V` and `p = i + dim V`. -/
theorem nonempty_prodNormedEquiv {i p : ℕ} (h : i + finrank ℝ V = p) :
    Nonempty (cohomology PUnit.{1} (OnePoint (X × V)) {∞} M p ≃ₗ[R]
      cohomology PUnit.{1} (OnePoint X) {∞} M i) := by
  subst h
  obtain ⟨e⟩ := nonempty_prodEuclideanEquiv M X i (finrank ℝ V)
  exact ⟨(onePointEquiv M _ (prodNormedHomeomorph X V rfl)).symm ≪≫ₗ e⟩

/-- **The cohomology with compact supports of a real vector space** `V` is the module of the
coefficients in the degree `dim V`. -/
theorem nonempty_normedEquiv :
    Nonempty (cohomology PUnit.{1} (OnePoint V) {∞} M (finrank ℝ V) ≃ₗ[R] M) := by
  obtain ⟨e⟩ := nonempty_prodNormedEquiv M PUnit.{1} V (zero_add (finrank ℝ V))
  exact ⟨onePointEquiv M _ (Homeomorph.punitProd V) ≪≫ₗ e ≪≫ₗ compactSpaceEquiv M 0 ≪≫ₗ
    pointEquiv M⟩

/-- The cohomology with compact supports of a real vector space `V` vanishes in the degrees
different from `dim V`. -/
theorem subsingleton_cohomology_normed {p : ℕ} (hp : p ≠ finrank ℝ V) :
    Subsingleton (cohomology PUnit.{1} (OnePoint V) {∞} M p) := by
  rcases lt_or_gt_of_ne hp with h | h
  · have := subsingleton_cohomology_prod_normed M PUnit.{1} V h
    exact (onePointEquiv M p (Homeomorph.punitProd V)).injective.subsingleton
  · obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_lt h
    obtain ⟨e⟩ := nonempty_prodNormedEquiv M PUnit.{1} V (i := i + 1) (p := p) (by lia)
    have := ModuleCat.subsingleton_of_isZero (isZero_cohomology_point.{0} M i)
    exact (onePointEquiv M p (Homeomorph.punitProd V) ≪≫ₗ e ≪≫ₗ
      compactSpaceEquiv M (i + 1)).injective.subsingleton

end Suspension

end Cech

namespace FlatSystem

variable {L V : Type} [PartialOrder L] [Fintype L] [OrderTop L] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] (A : FlatSystem L V) [TopologicalSpace L]
  [DiscreteTopology L]

/-- The strata are open subsets of the sets of the points `(x, v, s)` with fixed `x`. The
cohomology of the set of these points relative to the part over `L ∖ {⊤}` is the cohomology with
compact supports of the stratum. -/
theorem nonempty_fibreEquiv {R : Type} [CommRing R] (M : ModuleCat.{0} R) (x : L) (n : ℕ) :
    Nonempty (Cech.cohomology PUnit.{1} ↥{p : A.model | p.1.1 = x}
      (Subtype.val ⁻¹' A.part (Iio ⊤)) M n ≃ₗ[R]
        Cech.cohomology PUnit.{1} (OnePoint (A.stratum x)) {∞} M n) := by
  have hF : IsClosed {p : A.model | p.1.1 = x} :=
    (isClosed_discrete {x}).preimage (continuous_fst.comp continuous_subtype_val)
  have : CompactSpace ↥{p : A.model | p.1.1 = x} := isCompact_iff_compactSpace.1 hF.isCompact
  let j : A.stratum x → ↥{p : A.model | p.1.1 = x} := fun p => ⟨p.1, p.2.1⟩
  have hr : range j = (Subtype.val ⁻¹' A.part (Iio ⊤))ᶜ := by
    ext p
    exact ⟨fun ⟨q, hq⟩ => hq ▸ q.2.2, fun hp => ⟨⟨p.1, p.2, hp⟩, rfl⟩⟩
  have hj : IsOpenEmbedding j := by
    refine ⟨Topology.IsEmbedding.of_comp (g := Subtype.val)
      (continuous_subtype_val.subtype_mk _) continuous_subtype_val
      Topology.IsEmbedding.subtypeVal, ?_⟩
    · rw [hr]
      exact ((A.isClosed_part _).preimage continuous_subtype_val).isOpen_compl
  exact ⟨(Cech.openEmbeddingEquiv M n hj (by rw [hr, compl_compl])).symm⟩

omit [DiscreteTopology L] in
/-- **The cohomology of the stratum of an element `x ≠ ⊤`**: in degree `p` it is the reduced
cohomology in degree `p - dim W x - 2` of the order complex of the open interval `(x, ⊤)`,
which is written with the reversed order. -/
theorem nonempty_stratumEquiv {x : L} (hx : x ≠ ⊤) (p : ℕ) :
    Nonempty (Cech.cohomology PUnit.{1} (OnePoint (A.stratum x)) {∞} (ModuleCat.of ℤ ℤ) p ≃ₗ[ℤ]
      augCellCohomology ℤ ℤ (nerve (Ioo x ⊤)ᵒᵈ) ((p : ℤ) - finrank ℝ (A.space x) - 2)) := by
  classical
  have : Fintype (Ioo x ⊤) := Fintype.ofFinite _
  have : Fintype (Ioo x ⊤)ᵒᵈ := Fintype.ofFinite _
  have : LocallyCompactSpace (chainCone (Ioo x ⊤)) := isClosed_chainCone.locallyCompactSpace
  have hd : finrank ℝ (A.space x × ℝ) = finrank ℝ (A.space x) + 1 := by
    rw [finrank_prod, finrank_self]
  let e := Cech.onePointEquiv (ModuleCat.of ℤ ℤ) p (A.stratumHomeomorph hx).symm
  rcases lt_or_ge p (finrank ℝ (A.space x) + 1) with h | h
  · have h₁ := Cech.subsingleton_cohomology_prod_normed (ModuleCat.of ℤ ℤ)
      (chainCone (Ioo x ⊤)) (A.space x × ℝ) (hd ▸ h)
    have h₂ := e.injective.subsingleton
    have h₃ := subsingleton_augCellCohomology_of_lt ℤ ℤ (nerve (Ioo x ⊤)ᵒᵈ)
      (d := (p : ℤ) - finrank ℝ (A.space x) - 2) (by lia)
    exact ⟨0, 0, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
  · obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨f⟩ := Cech.nonempty_prodNormedEquiv (ModuleCat.of ℤ ℤ) (chainCone (Ioo x ⊤))
      (A.space x × ℝ) (i := i) (p := p) (by lia)
    obtain ⟨g⟩ := nonempty_chainConeCohomologyEquiv (Ioo x ⊤)ᵒᵈ i
    exact ⟨e ≪≫ₗ f ≪≫ₗ (Cech.onePointEquiv (ModuleCat.of ℤ ℤ) i
      (chainConeDualHomeomorph (Ioo x ⊤))).symm ≪≫ₗ g ≪≫ₗ augCellCohomologyCongr ℤ ℤ _ (by lia)⟩

/-- **The cohomology of the union of a system of subspaces**: the cohomology of the one-point
compactification of `V` relative to the union of the subspaces `W x`, `x ≠ ⊤`, and `∞` is the
product over `x ∈ L` of the cohomology with compact supports of the strata. -/
theorem nonempty_unionPartEquiv (htop : A.space ⊤ = ⊤) {R : Type} [CommRing R]
    (M : ModuleCat.{0} R) (n : ℕ) :
    Nonempty (Cech.cohomology PUnit.{1} (OnePoint V) (A.unionPart (Iio ⊤)) M n ≃ₗ[R]
      ∀ x : L, Cech.cohomology PUnit.{1} (OnePoint (A.stratum x)) {∞} M n) := by
  classical
  obtain ⟨e⟩ := Cech.nonempty_piEquiv_of_pairwiseDisjoint (Finset.univ : Finset L) M
    (fun x => {p : A.model | p.1.1 = x}) (A.isClosed_part (Iio ⊤))
    (fun x _ => (isClosed_discrete {x}).preimage (continuous_fst.comp continuous_subtype_val))
    (fun x _ y _ hxy => disjoint_left.2 fun p hx hy => hxy (hx.symm.trans hy))
    (eq_univ_of_forall fun p => mem_iUnion₂.2 ⟨p.1.1, Finset.mem_univ _, rfl⟩) n
  have f := fun x : L => (A.nonempty_fibreEquiv M x n).some
  exact ⟨LinearEquiv.ofBijective _ (A.bijective_cohomologyMap_part M htop (IsLowerSet.Iio ⊤) n) ≪≫ₗ
    e ≪≫ₗ LinearEquiv.piCongrRight (fun x => f x.1) ≪≫ₗ
      LinearEquiv.piCongrLeft R (fun x : L => Cech.cohomology PUnit.{1} (OnePoint (A.stratum x))
        {∞} M n) (Equiv.subtypeUnivEquiv fun x => Finset.mem_univ x)⟩

end FlatSystem

end TopComb
