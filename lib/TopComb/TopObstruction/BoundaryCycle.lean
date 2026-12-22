module

public import TopComb.Simplicial.SubcomplexHomology
public import TauCeti.AlgebraicTopology.SimplicialComplex.Skeleton

@[expose] public section

/-!
# The relation on the boundaries of the facets of a simplex

In dimension `q = n + 2`, an integral generator of the homology of the boundary of a
`(q + 1)`-simplex can be chosen so that the alternating sum of its images in the `q`-skeleton
of the `(q + 2)`-simplex is zero. We use the boundary of the increasing simplex as a cycle,
prove generation by coning in the simplex and use the naturality of the comparison of
simplicial and singular homology. This is the relation used for the cocycle property of the
obstruction in Theorem 6.3 of arXiv:1502.02975.
-/

noncomputable section

open CategoryTheory TauCeti AbstractSimplicialComplex Finsupp Finset

namespace TopComb.TopObstruction

/-- The boundary of the `(n + 3)`-simplex. -/
abbrev obBoundary (n : ℕ) :=
  ((⊤ : AbstractSimplicialComplex (Fin (n + 4))).skeleton (n + 2)).Realization

/-- The `(n + 2)`-skeleton of the `(n + 4)`-simplex. -/
abbrev obSkeleton (n : ℕ) :=
  ((⊤ : AbstractSimplicialComplex (Fin (n + 5))).skeleton (n + 2)).Realization

/-- The inclusion of the boundary of facet `i` into the codimension-two skeleton. -/
def obCofaceMap {n : ℕ} (i : Fin (n + 5)) :
    PreAbstractSimplicialComplex.SimplicialMap
     ((⊤ : AbstractSimplicialComplex (Fin (n + 4))).skeleton (n + 2)).toPreAbstractSimplicialComplex
     ((⊤ : AbstractSimplicialComplex (Fin (n + 5))).skeleton (n + 2)).toPreAbstractSimplicialComplex
    where
  toFun := i.succAbove
  map_face' := by
    intro s hs
    change s ∈ (⊤ : AbstractSimplicialComplex (Fin (n + 4))).skeleton (n + 2) at hs
    change s.image i.succAbove ∈ (⊤ : AbstractSimplicialComplex (Fin (n + 5))).skeleton (n + 2)
    rw [mem_skeleton, TauCeti.AbstractSimplicialComplex.mem_top_iff] at hs ⊢
    exact ⟨hs.1.image _, card_image_le.trans hs.2⟩

/-- The realization of the coface inclusion on the skeleton. -/
def obCoface {n : ℕ} (i : Fin (n + 5)) : C(obBoundary n, obSkeleton n) :=
  (obCofaceMap i).realizationMap

namespace BoundaryCycle

open SetChain

variable {α β : Type} [LinearOrder α] [LinearOrder β]
  {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}

/-- Ordered cycles in positive degree. -/
abbrev Cyc (K : AbstractSimplicialComplex α) (m : ℕ) :=
  LinearMap.ker (OrderedSimplicialChain.boundary (K := K) ℤ m)

variable (K) (m : ℕ)

/-- Passing from an ordered cycle to the singular homology of the realization. -/
def cl : Cyc K m →ₗ[ℤ] ((AlgebraicTopology.singularHomologyFunctor
    (ModuleCat.{0} ℤ) (m + 1)).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of K.Realization) :=
  (orderedSimplicialHomologyIsoSingularHomology K ℤ (m + 1)).hom.hom ∘ₗ
    (orderedSimplicialChainComplex K ℤ).moduleCatKerHomologyClass
      (show (ComplexShape.down ℕ).next (m + 1) = m by simp) ∘ₗ
    (((eqToHom (orderedSimplicialChainComplex_X (K := K) ℤ (m + 1)).symm).hom ∘ₗ
      (Cyc K m).subtype).codRestrict _ fun z => by
        have hz : OrderedSimplicialChain.boundary ℤ m z.1 = 0 := z.2
        change toC K (m + 1) z.1 ∈ LinearMap.ker _
        rw [LinearMap.mem_ker, orderedD_toC, hz]
        exact map_zero _)

theorem cl_surjective : Function.Surjective (cl K m) := by
  intro y
  obtain ⟨x, rfl⟩ :=
    (ConcreteCategory.bijective_of_isIso
      (orderedSimplicialHomologyIsoSingularHomology K ℤ (m + 1)).hom).2 y
  obtain ⟨z, rfl⟩ :=
    (orderedSimplicialChainComplex K ℤ).moduleCatKerHomologyClass_surjective
      (show (ComplexShape.down ℕ).next (m + 1) = m by simp) x
  have hz : OrderedSimplicialChain.boundary ℤ m (ofC K (m + 1) z.1) = 0 := by
    apply toC_injective K m
    rw [← orderedD_toC, toC_ofC, LinearMap.mem_ker.1 z.2]
    exact (map_zero _).symm
  refine ⟨⟨_, hz⟩, ?_⟩
  simp only [cl, LinearMap.comp_apply]
  congr 2
  exact Subtype.ext (toC_ofC K (m + 1) z.1)

variable {K m} (f : PreAbstractSimplicialComplex.SimplicialMap
  K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)

/-- The cycle induced by a simplicial map. -/
def push (z : Cyc K m) : Cyc L m :=
  ⟨OrderedSimplicialChain.map ℤ f (m + 1) z.1, by
    have hz : OrderedSimplicialChain.boundary ℤ m z.1 = 0 := z.2
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, OrderedSimplicialChain.boundary_comp_map,
      LinearMap.comp_apply, hz, map_zero]⟩

theorem cl_push (hf : StrictMono f) (z : Cyc K m) :
    cl L m (push f z) =
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom f.realizationMap) (cl K m z) := by
  have hnat := orderedSimplicialHomologyIsoSingularHomology_hom_naturality
    f (fun _ _ => hf.strictMonoOn _) ℤ (m + 1)
  simp only [cl, LinearMap.comp_apply]
  rw [← ModuleCat.comp_apply, ← hnat, ModuleCat.comp_apply,
    HomologicalComplex.homologyMap_moduleCatKerHomologyClass]
  congr 2
  apply Subtype.ext
  change toC L (m + 1) (OrderedSimplicialChain.map ℤ f (m + 1) z.1) =
    ((orderedSimplicialChainComplexMap ℤ f).f (m + 1)).hom (toC K (m + 1) z.1)
  unfold toC
  rw [orderedSimplicialChainComplexMap_f]
  simp only [ModuleCat.comp_apply]
  rw [← ModuleCat.comp_apply (eqToHom _) (eqToHom _), eqToHom_trans, eqToHom_refl,
    ModuleCat.id_apply]
  rfl

theorem chainMap_single_of_strictMono {g : α → β} (hg : StrictMono g)
    (s : Finset α) (r : ℤ) :
    chainMap ℤ g (single s r) = single (s.image g) r := by
  have hs : ((s.sort (· ≤ ·)).map g).Pairwise (· < ·) :=
    ((List.sortedLT_iff_pairwise.1 (sortedLT_sort s)).map _ fun _ _ h => hg h)
  have he : ((s.sort (· ≤ ·)).map g).toFinset = s.image g := by ext; simp
  rw [chainMap_single, oriented_of_pairwise ℤ hs, he, smul_single, smul_eq_mul, mul_one]

theorem toSet_map (hf : StrictMono f) (z : OrderedSimplicialChain K ℤ m) :
    toSet L ℤ m (OrderedSimplicialChain.map ℤ f m z) = chainMap ℤ f (toSet K ℤ m z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single c r =>
    rw [OrderedSimplicialChain.map_single_of_strictMonoOn f c (hf.strictMonoOn _),
      toSet_single, toSet_single, chainMap_single_of_strictMono hf]
    congr 1
    apply Finset.coe_injective
    rw [RealizationCell.coe_map_face, Finset.coe_image]

/-- The set-indexed boundary is supported on the facets. -/
theorem exists_cycle (n : ℕ) :
    ∃ z : Cyc ((⊤ : AbstractSimplicialComplex (Fin (n + 4))).skeleton (n + 2)) (n + 1),
      toSet _ ℤ (n + 2) z.1 = bdFace ℤ univ := by
  let B := (⊤ : AbstractSimplicialComplex (Fin (n + 4))).skeleton (n + 2)
  have h : bdFace ℤ (univ : Finset (Fin (n + 4))) ∈ LinearMap.range (toSet B ℤ (n + 2)) := by
    rw [range_toSet, bdFace]
    refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
    refine Finsupp.single_mem_supported ℤ _ ?_
    have hcard : (univ.erase i).card = n + 3 := by
      rw [card_erase_of_mem hi, card_univ, Fintype.card_fin]
      omega
    refine ⟨Or.inr ?_, hcard⟩
    unfold B
    rw [mem_skeleton, TauCeti.AbstractSimplicialComplex.mem_top_iff]
    exact ⟨card_pos.mp (by omega), hcard.le⟩
  obtain ⟨w, hw⟩ := h
  refine ⟨⟨w, ?_⟩, hw⟩
  rw [LinearMap.mem_ker]
  apply toSet_injective ℤ (n + 1)
  rw [toSet_boundary, hw, bd_bdFace, map_zero]

/-- Coning any cycle in the simplex gives a chain supported on its unique top face. -/
theorem generates {n : ℕ}
    (z : Cyc ((⊤ : AbstractSimplicialComplex (Fin (n + 4))).skeleton (n + 2)) (n + 1))
    (hz : toSet _ ℤ (n + 2) z.1 = bdFace ℤ univ) :
    Function.Surjective (fun a : ℤ => a • z) := by
  intro y
  let B := (⊤ : AbstractSimplicialComplex (Fin (n + 4))).skeleton (n + 2)
  let c := toSet B ℤ (n + 2) y.1
  have hcy : bd ℤ c = 0 := by
    have hy : OrderedSimplicialChain.boundary ℤ (n + 1) y.1 = 0 := y.2
    rw [show c = toSet B ℤ (n + 2) y.1 from rfl, ← toSet_boundary, hy, map_zero]
  have hs : SetChain.supp ℤ (cxFaces B) (n + 3) c := by
    rw [SetChain.supp, ← range_toSet]
    exact LinearMap.mem_range_self _ _
  let a := cone ℤ 0 c univ
  have he : cone ℤ 0 c = single univ a := by
    ext s
    by_cases h : s = univ
    · subst s; exact (single_eq_same).symm
    rw [single_eq_of_ne h]
    by_contra hne
    obtain ⟨t, ht, hv, rfl⟩ := exists_of_cone_apply_ne_zero ℤ hne
    exact h (Finset.eq_univ_of_card _ (by
      rw [card_insert_of_notMem hv, ((supp_iff ℤ).1 hs _ ht).2, Fintype.card_fin]))
  refine ⟨a, Subtype.ext ?_⟩
  apply toSet_injective ℤ (n + 2)
  change toSet B ℤ (n + 2) (a • z.1) = c
  rw [map_smul, hz, ← bd_single, ← he, bd_cone_eq, hcy, map_zero, sub_zero]

theorem faces_sum {n : ℕ}
    (z : Cyc ((⊤ : AbstractSimplicialComplex (Fin (n + 4))).skeleton (n + 2)) (n + 1))
    (hz : toSet _ ℤ (n + 2) z.1 = bdFace ℤ univ) :
    ∑ i : Fin (n + 5), (-1 : ℤ) ^ i.val • push (obCofaceMap i) z = 0 := by
  apply Subtype.ext
  apply toSet_injective ℤ (n + 2)
  simp only [Submodule.coe_sum, SetLike.val_smul, Submodule.coe_zero, map_sum, map_smul, map_zero]
  refine Eq.trans ?_ (bd_bdFace ℤ (univ : Finset (Fin (n + 5))))
  conv_rhs => rw [bdFace, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hm : StrictMono (obCofaceMap i) := Fin.strictMono_succAbove i
  have hp : pos univ i = i.val := by
    unfold pos
    simp only [Fin.lt_def]
    rw [Fin.card_filter_val_lt]
    omega
  have him : univ.image (obCofaceMap i) = univ.erase i := by
    change univ.image i.succAbove = _
    rw [Fin.image_succAbove_univ]
    ext; simp
  simp only [push]
  rw [toSet_map _ hm, hz, ← bd_single_one, ← bd_chainMap ℤ hm.injective,
    chainMap_single_of_strictMono hm, him, map_smul, sgn, hp]

end BoundaryCycle

open BoundaryCycle

/-- **Relation between the fundamental classes of simplex boundaries.** In the codimension-two
skeleton of a simplex, the alternating sum of the classes of its facets' boundaries vanishes.
This is the relation for the obstruction cocycle of arXiv:1502.02975, Theorem 6.3. -/
theorem exists_boundaryCycle (n : ℕ) :
    ∃ z : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of (obBoundary n)),
      Function.Surjective (fun a : ℤ => a • z) ∧
      ∑ i : Fin (n + 5), (-1 : ℤ) ^ i.val •
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj
          (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (obCoface i)) z = 0 := by
  let B := (⊤ : AbstractSimplicialComplex (Fin (n + 4))).skeleton (n + 2)
  let D := (⊤ : AbstractSimplicialComplex (Fin (n + 5))).skeleton (n + 2)
  obtain ⟨w, hw⟩ := exists_cycle n
  refine ⟨cl B (n + 1) w, ?_, ?_⟩
  · intro x
    obtain ⟨y, rfl⟩ := cl_surjective B (n + 1) x
    obtain ⟨a, rfl⟩ := generates w hw y
    exact ⟨a, (map_zsmul (cl B (n + 1)) a w).symm⟩
  · have h := congrArg (cl D (n + 1)) (faces_sum w hw)
    rw [map_sum, map_zero] at h
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
    rw [map_zsmul, cl_push _ (show StrictMono (obCofaceMap i) from Fin.strictMono_succAbove i)]
    rfl

end TopComb.TopObstruction
