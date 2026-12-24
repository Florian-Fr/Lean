module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import TauCeti.Algebra.Homology.HomologySequenceLemmas
public import TauCeti.AlgebraicTopology.Cellular.Comparison
public import TauCeti.AlgebraicTopology.Cellular.Coproduct
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Relative.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.StdSimplex
public import TauCeti.AlgebraicTopology.Singular.Contractible
public import TopComb.Trisp.RelativeChains
public import TopComb.Trisp.SkeletonRealization

/-!
# Simplicial and singular homology of a simplicial set

Let `X` be a simplicial set. The unit `X ⟶ Sing |X|` induces isomorphisms from the homology of `X`
to the singular homology of its realization, with coefficients in an object of an abelian category
in which coproducts and sequential colimits are exact, for example in a module over a ring
(`TopComb.isIso_homologyMap_unit`). The isomorphism is natural in `X`.

The proof is by induction on the skeleta. The relative homology of two consecutive skeleta is, on
both sides, the coproduct of the relative homology of the corresponding pairs for the standard
simplices, taken over the nondegenerate simplices
(`TopComb.isColimitCofanSkeletonPairHomology`, `TopComb.isColimitCofanRealizationPairHomology`).
For a standard simplex the comparison follows from the previous step, because the simplex and its
realization are contractible.
-/

@[expose] public noncomputable section

universe v u u'

open CategoryTheory Limits Opposite Convexity Topology SSet Metric Set TauCeti

open scoped Simplicial

namespace TopComb

variable {X Y : SSet.{u}}

/-! ### Simplices outside of a skeleton -/

/-- A degeneracy of a simplex lies in a skeleton if and only if the simplex does. -/
theorem map_epi_mem_skeleton_iff {m n d : ℕ} (p : ⦋n⦌ ⟶ ⦋m⦌) [Epi p] (x : X _⦋m⦌) :
    X.map p.op x ∈ (X.skeleton d).obj (op ⦋n⦌) ↔ x ∈ (X.skeleton d).obj (op ⦋m⦌) := by
  refine ⟨fun hx => ?_, fun hx => (X.skeleton d).map p.op hx⟩
  obtain ⟨⟨i⟩⟩ := isSplitEpi_of_epi p
  have h := (X.skeleton d).map i.section_.op hx
  rwa [Set.mem_preimage, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, i.id,
    op_id, X.map_id, ConcreteCategory.id_apply] at h

/-- The simplices in the skeleton of dimension `< d + 1`, but not in the one of dimension `< d`,
are the degeneracies of the nondegenerate simplices of dimension `d`. -/
theorem exists_of_mem_skeleton_succ {n d : ℕ} {x : X _⦋n⦌}
    (hx : x ∈ (X.skeleton (d + 1)).obj (op ⦋n⦌)) (hx' : x ∉ (X.skeleton d).obj (op ⦋n⦌)) :
    ∃ (p : ⦋n⦌ ⟶ ⦋d⦌) (_ : Epi p) (y : X.nonDegenerate d), X.map p.op y.1 = x := by
  obtain ⟨m, p, hp, y, rfl⟩ := X.exists_nonDegenerate x
  rw [map_epi_mem_skeleton_iff, X.mem_skeleton_obj_iff_of_nonDegenerate] at hx hx'
  obtain rfl : m = d := by lia
  exact ⟨p, hp, y, rfl⟩

/-- The degeneracies of a nondegenerate simplex of dimension `d` do not lie in the skeleton of
dimension `< d`. -/
theorem map_epi_notMem_skeleton {n d : ℕ} (p : ⦋n⦌ ⟶ ⦋d⦌) [Epi p] (y : X.nonDegenerate d) :
    X.map p.op y.1 ∉ (X.skeleton d).obj (op ⦋n⦌) := by
  rw [map_epi_mem_skeleton_iff, X.mem_skeleton_obj_iff_of_nonDegenerate]
  exact lt_irrefl d

/-- The top simplex of the standard simplex. -/
def stdSimplexTop (d : ℕ) : (Δ[d] : SSet.{u}).nonDegenerate d :=
  ⟨stdSimplex.objEquiv.symm (𝟙 _), by
    rw [stdSimplex.mem_nonDegenerate_iff_mono, Equiv.apply_symm_apply]
    infer_instance⟩

instance uniqueNonDegenerateStdSimplex (d : ℕ) : Unique ((Δ[d] : SSet.{u}).nonDegenerate d) where
  default := stdSimplexTop d
  uniq y := by
    have hy := (stdSimplex.mem_nonDegenerate_iff_mono _).mp y.2
    apply Subtype.ext
    apply stdSimplex.objEquiv.injective
    exact (SimplexCategory.eq_id_of_mono _).trans (Equiv.apply_symm_apply _ _).symm

/-- A simplex of `Δ[d]` outside of the skeleton of dimension `< d` is a degeneracy of the top
simplex. -/
theorem epi_objEquiv_of_notMem_skeleton {n d : ℕ} {x : (Δ[d] : SSet.{u}) _⦋n⦌}
    (hx' : x ∉ ((Δ[d] : SSet.{u}).skeleton d).obj (op ⦋n⦌)) :
    Epi (stdSimplex.objEquiv x) := by
  obtain ⟨m, p, hp, y, rfl⟩ := (Δ[d] : SSet.{u}).exists_nonDegenerate x
  rw [map_epi_mem_skeleton_iff, SSet.mem_skeleton_obj_iff_of_nonDegenerate] at hx'
  have hy := (stdSimplex.mem_nonDegenerate_iff_mono _).mp y.2
  have hm : m ≤ d := SimplexCategory.len_le_of_mono (stdSimplex.objEquiv y.1)
  obtain rfl : m = d := by lia
  have h : stdSimplex.objEquiv ((Δ[m] : SSet.{u}).map p.op y.1) =
      p ≫ stdSimplex.objEquiv y.1 := rfl
  rw [h, SimplexCategory.eq_id_of_mono (stdSimplex.objEquiv y.1), Category.comp_id]
  exact hp

/-- The map `Δ[d] ⟶ X` of a simplex `c` sends an operator to the corresponding face or degeneracy of
`c`. -/
theorem yonedaEquiv_symm_app_eq_map {n d : ℕ} (c : X _⦋d⦌) (x : (Δ[d] : SSet.{u}) _⦋n⦌) :
    (yonedaEquiv.symm c).app _ x = X.map (stdSimplex.objEquiv x).op c := rfl

/-! ### The relative homology of consecutive skeleta -/

variable {A : Type u'} [Category.{v} A] [HasCoproducts.{u} A] [Abelian A]

/-- The simplices of the subobject in a pair of consecutive skeleta. -/
theorem mem_range_simplicialSkeletonPair_hom_iff {n d : ℕ}
    {x : (simplicialSkeletonPair X d).right _⦋n⦌} :
    x ∈ Set.range ((simplicialSkeletonPair X d).hom.app (op ⦋n⦌)) ↔
      x.1 ∈ (X.skeleton d).obj (op ⦋n⦌) :=
  ⟨by rintro ⟨y, rfl⟩; exact y.2, fun h => ⟨⟨x.1, h⟩, rfl⟩⟩

/-- **The relative homology of consecutive skeleta of a simplicial set** is the coproduct, over the
nondegenerate simplices of dimension `d`, of the relative homology of the corresponding pair for
the standard simplex `Δ[d]`. -/
def isColimitCofanSkeletonPairHomology (X : SSet.{u}) (R : A) (d k : ℕ)
    [HasExactColimitsOfShape (Discrete (X.nonDegenerate d)) A] :
    IsColimit (Cofan.mk ((simplicialSkeletonPair X d).homology R k)
      fun c : X.nonDegenerate d =>
        SSetPair.homologyMap (simplicialSkeletonPairMap (yonedaEquiv.symm c.1) d) R k) := by
  refine isColimitCofanRelativeHomology R _ ?_ ?_ ?_ k
  · intro c n x hx h
    rw [mem_range_simplicialSkeletonPair_hom_iff] at hx h
    have := epi_objEquiv_of_notMem_skeleton hx
    exact map_epi_notMem_skeleton (stdSimplex.objEquiv x.1) c h
  · intro n c c' x hx x' hx' h
    rw [mem_range_simplicialSkeletonPair_hom_iff] at hx hx'
    have := epi_objEquiv_of_notMem_skeleton hx
    have := epi_objEquiv_of_notMem_skeleton hx'
    have h' : X.map (stdSimplex.objEquiv x.1).op c.1 =
      X.map (stdSimplex.objEquiv x'.1).op c'.1 := congrArg Subtype.val h
    obtain rfl := X.unique_nonDegenerate_simplex _ _ c rfl _ c' h'
    have h2 := X.unique_nonDegenerate_map _ _ c rfl _ c h'
    exact congrArg (Sigma.mk c) (Subtype.ext (stdSimplex.objEquiv.injective h2))
  · intro n z hz
    rw [mem_range_simplicialSkeletonPair_hom_iff] at hz
    obtain ⟨p, hp, y, hy⟩ := exists_of_mem_skeleton_succ z.2 hz
    have h := map_epi_notMem_skeleton p (stdSimplexTop.{u} d)
    refine ⟨y, ⟨(Δ[d] : SSet.{u}).map p.op (stdSimplexTop.{u} d).1, ?_⟩, ?_, Subtype.ext ?_⟩
    · rw [map_epi_mem_skeleton_iff]
      exact SSet.mem_skeleton _ _
    · exact fun h' => h (mem_range_simplicialSkeletonPair_hom_iff.mp h')
    · exact (congrArg (fun q : ⦋n⦌ ⟶ ⦋d⦌ => X.map q.op y.1) (Category.comp_id p)).trans hy

/-- The characteristic map of a nondegenerate simplex as a map from the pair of a disk and its
boundary to a pair of consecutive skeleta. -/
def diskToSkeletonPair (X : SSet.{u}) (d : ℕ) (c : X.nonDegenerate d) :
    diskBoundaryPair.{u} d ⟶ skeletonPair (univ : Set |X|) d :=
  TopPair.sigmaι (fun _ : X.nonDegenerate d => diskBoundaryPair.{u} d) c ≫
    (sigmaDiskBoundaryPairIso (X.nonDegenerate d) d).hom ≫
      characteristicPairMap (univ : Set |X|) d

/-- The relative homology of consecutive skeleta of a realization as a coproduct over the
nondegenerate simplices, by means of the characteristic maps. -/
def isColimitCofanDiskToSkeletonPair (X : SSet.{u}) (R : A) (d k : ℕ)
    [HasExactColimitsOfShape (Discrete (X.nonDegenerate d)) A] :
    IsColimit (Cofan.mk ((skeletonPair (univ : Set |X|) d).singularHomology R k)
      fun c => TopPair.singularHomologyMap (diskToSkeletonPair X d c) R k) :=
  have : IsIso (TopPair.singularHomologyMap ((sigmaDiskBoundaryPairIso (X.nonDegenerate d) d).hom ≫
      characteristicPairMap (univ : Set |X|) d) R k) := by
    rw [TopPair.singularHomologyMap_comp]
    infer_instance
  IsColimit.ofIsoColimit
    (TopPair.isColimitCofanSingularHomology
      (fun _ : X.nonDegenerate d => diskBoundaryPair.{u} d) A R k)
    (Cofan.ext (asIso (TopPair.singularHomologyMap
      ((sigmaDiskBoundaryPairIso (X.nonDegenerate d) d).hom ≫
        characteristicPairMap (univ : Set |X|) d) R k)) fun c =>
      (TopPair.singularHomologyMap_comp _ _ _ _).symm)

/-- The values of `TopComb.diskToSkeletonPair`. -/
theorem coe_diskToSkeletonPair_fst_apply {d : ℕ} (c : X.nonDegenerate d)
    (x : (diskBoundaryPair.{u} d).fst) :
    (TopPair.Hom.fst (diskToSkeletonPair X d c) x :
      skeletonObj (univ : Set |X|) (d + 1)).1 =
      ballToRealization c.1 ((EuclideanSpace.equiv (Fin d) ℝ).unitBallHomeomorph
        ((x : ULift.{u} (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).down :
          EuclideanSpace ℝ (Fin d))) := by
  let q := TopPair.Hom.fst (TopPair.sigmaι (fun _ : X.nonDegenerate d => diskBoundaryPair.{u} d) c)
    x
  have h₁ := sigmaDiskBoundaryPairIso_hom_fst_apply_fst (X.nonDegenerate d) d q
  have h₂ := coe_sigmaDiskBoundaryPairIso_hom_fst_apply_snd (X.nonDegenerate d) d q
  refine (characteristicPairMap_fst_apply (univ : Set |X|) d
    (TopPair.Hom.fst (sigmaDiskBoundaryPairIso (X.nonDegenerate d) d).hom q)).trans ?_
  generalize TopPair.Hom.fst (sigmaDiskBoundaryPairIso (X.nonDegenerate d) d).hom q = r at h₁ h₂ ⊢
  obtain ⟨i, y⟩ := r
  obtain rfl : i = c := h₁
  exact congrArg (ballToRealization i.1) h₂

/-- The characteristic map of a simplex factors through the one of the standard simplex. -/
theorem diskToSkeletonPair_comp {d : ℕ} (c : X.nonDegenerate d) :
    diskToSkeletonPair (Δ[d] : SSet.{u}) d (stdSimplexTop d) ≫
      realizationSkeletonPairMap (yonedaEquiv.symm c.1) d = diskToSkeletonPair X d c := by
  apply TopPair.hom_ext_of_fst
  ext x
  apply Subtype.ext
  refine Eq.trans ?_ (coe_diskToSkeletonPair_fst_apply c x).symm
  have h := coe_diskToSkeletonPair_fst_apply (stdSimplexTop.{u} d) x
  refine (congrArg (SSet.toTop.map (yonedaEquiv.symm c.1)) h).trans ?_
  refine (SSet.toTop_map_toTopObjMk _ _ _).trans ?_
  congr 1
  exact yonedaEquiv.apply_symm_apply c.1

omit [HasCoproducts.{u} A] [Abelian A] in
/-- The inclusion of the only summand of a coproduct is an isomorphism. -/
theorem isIso_inj_of_unique {ι : Type*} [Unique ι] {F : ι → A} {c : Cofan F} (hc : IsColimit c) :
    IsIso (c.inj default) := by
  let r : c.pt ⟶ F default := Cofan.IsColimit.desc hc fun i => eqToHom (by
    rw [Unique.eq_default i])
  have hr : c.inj default ≫ r = 𝟙 _ := by simp [r]
  refine ⟨r, hr, Cofan.IsColimit.hom_ext hc _ _ fun i => ?_⟩
  obtain rfl := Unique.eq_default i
  rw [reassoc_of% hr, Category.comp_id]

omit [HasCoproducts.{u} A] [Abelian A] in
/-- Precomposition of the inclusions of a coproduct with isomorphisms. -/
def isColimitCofanOfIsoComp {ι : Type*} {F G : ι → A} {c : A} (e : ∀ i, F i ⟶ G i)
    [∀ i, IsIso (e i)] (g : ∀ i, G i ⟶ c) (f : ∀ i, F i ⟶ c) (hf : ∀ i, e i ≫ g i = f i)
    (hc : IsColimit (Cofan.mk c f)) : IsColimit (Cofan.mk c g) :=
  Cofan.IsColimit.mk _ (fun s => Cofan.IsColimit.desc hc fun i => e i ≫ s.inj i)
    (fun s i => by
      have h := Cofan.IsColimit.fac hc (fun i => e i ≫ s.inj i) i
      rw [← cancel_epi (e i), ← h, ← Category.assoc]
      exact congrArg (· ≫ _) (hf i))
    (fun s m hm => Cofan.IsColimit.hom_ext hc _ _ fun i => by
      rw [Cofan.IsColimit.fac, ← hm i, ← Category.assoc]
      exact congrArg (· ≫ m) (hf i).symm)

/-- For a standard simplex the characteristic map of the top simplex induces isomorphisms on
relative homology, because it is the only cell of its dimension. -/
theorem isIso_diskToSkeletonPair_stdSimplex (R : A) (d k : ℕ)
    [HasExactColimitsOfShape (Discrete ((Δ[d] : SSet.{u}).nonDegenerate d)) A] :
    IsIso (TopPair.singularHomologyMap
      (diskToSkeletonPair (Δ[d] : SSet.{u}) d (stdSimplexTop d)) R k) :=
  isIso_inj_of_unique (isColimitCofanDiskToSkeletonPair (Δ[d] : SSet.{u}) R d k)

/-- **The relative homology of consecutive skeleta of a realization** is the coproduct, over the
nondegenerate simplices of dimension `d`, of the relative homology of the corresponding pair for
the standard simplex `Δ[d]`. -/
def isColimitCofanRealizationPairHomology (X : SSet.{u}) (R : A) (d k : ℕ)
    [HasExactColimitsOfShape (Discrete (X.nonDegenerate d)) A]
    [HasExactColimitsOfShape (Discrete ((Δ[d] : SSet.{u}).nonDegenerate d)) A] :
    IsColimit (Cofan.mk ((skeletonPair (univ : Set |X|) d).singularHomology R k)
      fun c : X.nonDegenerate d =>
        TopPair.singularHomologyMap (realizationSkeletonPairMap (yonedaEquiv.symm c.1) d) R k) :=
  have := isIso_diskToSkeletonPair_stdSimplex R d k
  isColimitCofanOfIsoComp (fun _ => TopPair.singularHomologyMap
      (diskToSkeletonPair (Δ[d] : SSet.{u}) d (stdSimplexTop d)) R k) _ _
    (fun c => by rw [← TopPair.singularHomologyMap_comp, diskToSkeletonPair_comp])
    (isColimitCofanDiskToSkeletonPair X R d k)

/-! ### The standard simplices -/

instance subsingleton_realization_stdSimplex_zero : Subsingleton |(Δ[0] : SSet.{u})| :=
  (SimplexCategory.toTopHomeo.{u} ⦋0⦌).toEquiv.subsingleton

instance contractibleSpace_realization_stdSimplex (d : ℕ) :
    ContractibleSpace |(Δ[d] : SSet.{u})| :=
  (SimplexCategory.toTopHomeo.{u} ⦋d⦌).contractibleSpace

instance isIso_unit_stdSimplex_zero : IsIso (sSetTopAdj.unit.app (Δ[0] : SSet.{u})) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  rw [isIso_iff_bijective]
  have h : Subsingleton ((TopCat.toSSet.obj |(Δ[0] : SSet.{u})|).obj n) :=
    (TopCat.toSSetObjEquiv _ n).subsingleton
  have h' : Subsingleton ((Δ[0] : SSet.{u}).obj n) :=
    (stdSimplex.objEquiv (n := ⦋0⦌) (m := n)).subsingleton
  have h'' : Nonempty ((Δ[0] : SSet.{u}).obj n) := ⟨stdSimplex.objEquiv.symm (n.unop.const _ 0)⟩
  exact ⟨fun x y _ => h'.elim x y, fun y => ⟨h''.some, h.elim _ y⟩⟩

/-- The initial vertex of a standard simplex induces isomorphisms on homology. -/
theorem isIso_homologyMap_const_stdSimplex (R : A) (d k : ℕ) :
    IsIso (SSet.homologyMap (SSet.const (stdSimplex.obj₀Equiv.symm 0) :
      (Δ[0] : SSet.{u}) ⟶ Δ[d]) R k) := by
  let p : (Δ[d] : SSet.{u}) ⟶ Δ[0] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  refine ⟨SSet.homologyMap p R k, ?_, ?_⟩
  · rw [← SSet.homologyMap_comp, ← SSet.homologyMap_id]
    congr 1
    ext
  · rw [← SSet.homologyMap_comp, ← SSet.homologyMap_id]
    exact (stdSimplex.contraction.{u} d).congr_homologyMap R k

/-- The unit of a simplex is a homology isomorphism, because both sides are contractible. -/
theorem isIso_homologyMap_unit_stdSimplex (R : A) (d k : ℕ) :
    IsIso (SSet.homologyMap (sSetTopAdj.unit.app (Δ[d] : SSet.{u})) R k) := by
  let c : (Δ[0] : SSet.{u}) ⟶ Δ[d] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  have h₁ : IsIso (SSet.homologyMap c R k) := isIso_homologyMap_const_stdSimplex R d k
  have h₂ : IsIso (SSet.homologyMap (TopCat.toSSet.map (SSet.toTop.map c)) R k) :=
    inferInstanceAs (IsIso (((AlgebraicTopology.singularHomologyFunctor A k).obj R).map
      (SSet.toTop.map c)))
  have h₃ : IsIso (SSet.homologyMap (sSetTopAdj.unit.app (Δ[0] : SSet.{u})) R k) :=
    inferInstanceAs (IsIso ((SSet.homologyFunctor R k).map (sSetTopAdj.unit.app Δ[0])))
  have h := congrArg (fun f => SSet.homologyMap f R k) (sSetTopAdj.unit.naturality c)
  dsimp only [Functor.id_map, Functor.comp_map] at h
  rw [SSet.homologyMap_comp, SSet.homologyMap_comp] at h
  have h₄ : IsIso (SSet.homologyMap c R k ≫
      SSet.homologyMap (sSetTopAdj.unit.app (Δ[d] : SSet.{u})) R k) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_left (SSet.homologyMap c R k) _

/-! ### The comparison for the skeleta -/

/-- A map of simplicial sets is a quasi-isomorphism on chains if and only if it induces isomorphisms
on homology. -/
theorem quasiIso_chainComplexMap_iff {X Y : SSet.{u}} (f : X ⟶ Y) (R : A) :
    QuasiIso (SSet.chainComplexMap f R) ↔ ∀ k, IsIso (SSet.homologyMap f R k) := by
  rw [quasiIso_iff]
  exact forall_congr' fun k => quasiIsoAt_iff_isIso_homologyMap _ _

/-- A map of pairs of simplicial sets is a quasi-isomorphism on relative chains if and only if it
induces isomorphisms on relative homology. -/
theorem quasiIso_sSetPair_chainComplexMap_iff {P Q : SSetPair.{u}} (f : P ⟶ Q) (R : A) :
    QuasiIso (SSetPair.chainComplexMap f R) ↔ ∀ k, IsIso (SSetPair.homologyMap f R k) := by
  rw [quasiIso_iff]
  exact forall_congr' fun k => quasiIsoAt_iff_isIso_homologyMap _ _

/-- The unit of a standard simplex is a quasi-isomorphism on chains. -/
theorem quasiIso_unit_stdSimplex (R : A) (d : ℕ) :
    QuasiIso (SSet.chainComplexMap (sSetTopAdj.unit.app (Δ[d] : SSet.{u})) R) :=
  (quasiIso_chainComplexMap_iff _ R).mpr (isIso_homologyMap_unit_stdSimplex R d)

/-- If a skeleton contains all simplices, then its comparison map is a homology isomorphism if the
unit is one. -/
theorem quasiIso_skeletonToSingular_of_eq_top (R : A) {d : ℕ} (hd : X.skeleton d = ⊤)
    (h : QuasiIso (SSet.chainComplexMap (sSetTopAdj.unit.app X) R)) :
    QuasiIso (SSet.chainComplexMap (skeletonToSingular X d) R) := by
  have hs : (RelCWComplex.skeletonLT (univ : Set |X|) (d : ℕ∞) : Set |X|) = univ := by
    refine eq_univ_of_forall fun z => ?_
    obtain ⟨n, x, t, rfl⟩ := exists_toTopObjMk z
    exact toTopObjMk_mem_skeletonLT_of_mem (by rw [hd]; trivial) t
  let i := TopCat.ofHom (ContinuousMap.subtypeVal (RelCWComplex.skeletonLT (univ : Set |X|)
        (d : ℕ∞) : Set |X|))
  have hi : IsIso i := by
    let e : skeletonObj (univ : Set |X|) d ≅ |X| :=
      TopCat.isoOfHomeo ((Homeomorph.setCongr hs).trans (Homeomorph.Set.univ |X|))
    exact (inferInstance : IsIso e.hom)
  have hι : IsIso (X.skeleton d).ι := by
    rw [hd]
    exact (Subcomplex.topIso X).isIso_hom
  have h₁ : QuasiIso (SSet.chainComplexMap (TopCat.toSSet.map i) R) :=
    inferInstanceAs (QuasiIso (((SSet.chainComplexFunctor A).obj R).map (TopCat.toSSet.map i)))
  have h₂ : QuasiIso (SSet.chainComplexMap (X.skeleton d).ι R) :=
    inferInstanceAs (QuasiIso (((SSet.chainComplexFunctor A).obj R).map (X.skeleton d).ι))
  have h₃ := congrArg (((SSet.chainComplexFunctor A).obj R).map ·)
    (skeletonToSingular_comp (X := X) d)
  rw [Functor.map_comp, Functor.map_comp] at h₃
  have h₄ : QuasiIso (((SSet.chainComplexFunctor A).obj R).map (skeletonToSingular X d) ≫
      ((SSet.chainComplexFunctor A).obj R).map (TopCat.toSSet.map i)) := by
    rw [h₃]
    exact quasiIso_comp _ _
  exact (quasiIso_iff_comp_right _ (((SSet.chainComplexFunctor A).obj R).map (TopCat.toSSet.map i))
    (hφ' := h₁)).mp h₄

/-- The standard simplex `Δ[d]` has dimension `d`. -/
theorem skeleton_stdSimplex_eq_top (d : ℕ) : (Δ[d] : SSet.{u}).skeleton (d + 1) = ⊤ := by
  rw [← top_le_iff, Subcomplex.le_iff_contains_nonDegenerate]
  intro m y _
  have := (stdSimplex.mem_nonDegenerate_iff_mono _).mp y.2
  have hm : m ≤ d := SimplexCategory.len_le_of_mono (stdSimplex.objEquiv y.1)
  exact SSet.mem_skeleton _ _

/-- The skeleton of dimension `< 0` is empty. -/
theorem isEmpty_skeleton_zero (n : SimplexCategoryᵒᵖ) :
    IsEmpty ((X.skeleton 0 : SSet).obj n) := by
  rw [skeleton_zero]
  exact ⟨fun x => x.2⟩

omit [HasCoproducts.{u} A] [Abelian A] in
/-- A map between coproducts that is given by isomorphisms of the summands is an isomorphism. -/
theorem isIso_of_isColimit_cofan {ι : Type*} {F G : ι → A} {a b : A} {f : ∀ i, F i ⟶ a}
    {g : ∀ i, G i ⟶ b} (hf : IsColimit (Cofan.mk a f)) (hg : IsColimit (Cofan.mk b g))
    (e : ∀ i, F i ⟶ G i) [∀ i, IsIso (e i)] (φ : a ⟶ b) (h : ∀ i, f i ≫ φ = e i ≫ g i) :
    IsIso φ := by
  have hf' (i : ι) : f i ≫ Cofan.IsColimit.desc hf (fun i => e i ≫ g i) = e i ≫ g i :=
    Cofan.IsColimit.fac hf (fun i => e i ≫ g i) i
  have hg' (i : ι) : g i ≫ Cofan.IsColimit.desc hg (fun i => inv (e i) ≫ f i) = inv (e i) ≫ f i :=
    Cofan.IsColimit.fac hg (fun i => inv (e i) ≫ f i) i
  refine ⟨Cofan.IsColimit.desc hg fun i => inv (e i) ≫ f i, ?_, ?_⟩
  · refine Cofan.IsColimit.hom_ext hf _ _ fun i => ?_
    change f i ≫ _ = f i ≫ _
    rw [reassoc_of% (h i), hg', IsIso.hom_inv_id_assoc, Category.comp_id]
  · refine Cofan.IsColimit.hom_ext hg _ _ fun i => ?_
    change g i ≫ _ = g i ≫ _
    rw [← Category.assoc, hg', Category.assoc, h, IsIso.inv_hom_id_assoc, Category.comp_id]

variable [AB4OfSize.{u} A]

/-- The comparison map of a skeleton is a homology isomorphism. -/
theorem quasiIso_skeletonToSingular (X : SSet.{u}) (R : A) (d : ℕ) :
    QuasiIso (SSet.chainComplexMap (skeletonToSingular X d) R) := by
  induction d generalizing X with
  | zero =>
    have : IsIso (skeletonToSingular X 0) := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro n
      rw [isIso_iff_bijective]
      have h : IsEmpty ((TopCat.toSSet.obj (skeletonObj (univ : Set |X|) 0)).obj n) := by
        refine ⟨fun x => ?_⟩
        have h := (TopCat.toSSetObjEquiv _ n x default).2
        obtain ⟨m, hm, -⟩ := mem_skeletonLT_realization.mp h
        exact absurd hm (Nat.not_lt_zero m)
      have := isEmpty_skeleton_zero (X := X) n
      exact ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩
    exact inferInstanceAs (QuasiIso (((SSet.chainComplexFunctor A).obj R).map
      (skeletonToSingular X 0)))
  | succ d ih =>
    have h₁ : QuasiIso
        (SSetPair.chainComplexMap (skeletonPairToSingular (Δ[d] : SSet.{u}) d) R) := by
      have h₃ : QuasiIso
          (SSet.chainComplexMap (skeletonPairToSingular (Δ[d] : SSet.{u}) d).left R) := ih _
      have h₄ : QuasiIso
          (SSet.chainComplexMap (skeletonPairToSingular (Δ[d] : SSet.{u}) d).right R) :=
        quasiIso_skeletonToSingular_of_eq_top R (skeleton_stdSimplex_eq_top d)
          (quasiIso_unit_stdSimplex R d)
      exact SSetPair.quasiIso_chainComplexMap _ R
    have h₂ : QuasiIso (SSetPair.chainComplexMap (skeletonPairToSingular X d) R) := by
      rw [quasiIso_sSetPair_chainComplexMap_iff] at h₁ ⊢
      intro k
      have := h₁ k
      refine isIso_of_isColimit_cofan (isColimitCofanSkeletonPairHomology X R d k)
        (isColimitCofanRealizationPairHomology X R d k)
        (fun _ => SSetPair.homologyMap (skeletonPairToSingular (Δ[d] : SSet.{u}) d) R k) _
        fun c => ?_
      exact (SSetPair.homologyMap_comp _ _ _ _).symm.trans ((congrArg
        (fun f => SSetPair.homologyMap f R k) (skeletonPairToSingular_naturality _ d)).trans
          (SSetPair.homologyMap_comp _ _ _ _))
    have h₅ := HomologicalComplex.HomologySequence.quasiIso_τ₂
      (SSetPair.chainComplexShortComplexMap (skeletonPairToSingular X d) R)
      (SSetPair.shortExact_chainComplexShortComplex _ R)
      (SSetPair.shortExact_chainComplexShortComplex _ R)
      (by rw [SSetPair.chainComplexShortComplexMap_τ₁]; exact ih X)
      (by rw [SSetPair.chainComplexShortComplexMap_τ₃]; exact h₂)
    rwa [SSetPair.chainComplexShortComplexMap_τ₂] at h₅

/-! ### Passage to the whole simplicial set -/

omit [AB4OfSize.{u} A] in
/-- A map of simplicial sets that is bijective on `n`-simplices induces an isomorphism on
`n`-chains. -/
theorem isIso_chainComplexMap_f_of_bijective (f : X ⟶ Y) (R : A) (n : ℕ)
    (hf : Function.Bijective (f.app (op ⦋n⦌))) : IsIso ((SSet.chainComplexMap f R).f n) := by
  let e : X _⦋n⦌ ≃ Y _⦋n⦌ := Equiv.ofBijective _ hf
  let r : (Y.chainComplex R).X n ⟶ (X.chainComplex R).X n :=
    Cofan.IsColimit.desc (Y.isColimitChainComplexXCofan R n) fun y => X.ιChainComplex (e.symm y)
  have hr (y : Y _⦋n⦌) : Y.ιChainComplex y ≫ r = X.ιChainComplex (e.symm y) :=
    Cofan.IsColimit.fac (Y.isColimitChainComplexXCofan R n) _ y
  refine ⟨r, ?_, ?_⟩
  · ext x
    rw [SSet.ι_chainComplexMap_f_assoc, Category.comp_id, hr]
    exact congrArg (X.ιChainComplex (R := R)) (e.symm_apply_apply x)
  · ext y
    rw [reassoc_of% (hr y), SSet.ι_chainComplexMap_f, Category.comp_id]
    exact congrArg (Y.ιChainComplex (R := R)) (e.apply_symm_apply y)

omit [AB4OfSize.{u} A] in
/-- The homology of a simplicial set in degree `k` is the one of its skeleton of dimension `< d` if
`k + 1 < d`. -/
theorem isIso_homologyMap_skeleton_ι (X : SSet.{u}) (R : A) {d k : ℕ} (hk : k + 1 < d) :
    IsIso (SSet.homologyMap (X.skeleton d).ι R k) := by
  have h (n : ℕ) (hn : n ≤ k + 1) : IsIso ((SSet.chainComplexMap (X.skeleton d).ι R).f n) := by
    refine isIso_chainComplexMap_f_of_bijective _ R n
      ⟨fun x y hxy => Subtype.ext hxy, fun x => ⟨⟨x, X.mem_skeleton x (by lia)⟩, rfl⟩⟩
  have h₀ : (ComplexShape.down ℕ).prev k = k + 1 := ChainComplex.prev _ k
  have h₂ : (ComplexShape.down ℕ).next k ≤ k + 1 := by
    cases k with
    | zero => rw [ChainComplex.next_nat_zero]; lia
    | succ k => rw [ChainComplex.next_nat_succ]; lia
  change IsIso (HomologicalComplex.homologyMap _ _)
  rw [← quasiIsoAt_iff_isIso_homologyMap, quasiIsoAt_iff' _ (k + 1) k _ h₀ rfl]
  let φ := (HomologicalComplex.shortComplexFunctor' A (ComplexShape.down ℕ) (k + 1) k
    ((ComplexShape.down ℕ).next k)).map (SSet.chainComplexMap (X.skeleton d).ι R)
  have : IsIso φ.τ₁ := h (k + 1) le_rfl
  have : IsIso φ.τ₂ := h k (by lia)
  have : IsIso φ.τ₃ := h _ h₂
  exact ShortComplex.quasiIso_of_epi_of_isIso_of_mono φ

variable [HasColimitsOfShape ℕ A] [HasExactColimitsOfShape ℕ A]

/-- **Simplicial and singular homology**: the unit `X ⟶ Sing |X|` induces isomorphisms from the
homology of a simplicial set to the singular homology of its realization. -/
theorem isIso_homologyMap_unit (X : SSet.{u}) (R : A) (k : ℕ) :
    IsIso (SSet.homologyMap (sSetTopAdj.unit.app X) R k) := by
  have h₁ := isIso_homologyMap_skeleton_ι X R (d := k + 2) (k := k) (by lia)
  have h₂ := (quasiIso_chainComplexMap_iff _ R).mp (quasiIso_skeletonToSingular X R (k + 2)) k
  have h₃ := isIso_homologyMap_skeletonBasePairToComplex_fst (univ : Set |X|) R
    (m := k + 1) (k := k) (by lia) fun j _ => inferInstance
  let e : TopCat.of (univ : Set |X|) ≅ |X| := TopCat.isoOfHomeo (Homeomorph.Set.univ |X|)
  have h₄ : IsIso (SSet.homologyMap (TopCat.toSSet.map e.hom) R k) :=
    inferInstanceAs (IsIso ((SSet.homologyFunctor R k).map (TopCat.toSSet.map e.hom)))
  have h₅ : skeletonToSingular X (k + 2) ≫ TopCat.toSSet.map
      (TopPair.Hom.fst (skeletonBasePairToComplex (univ : Set |X|) (k + 1))) ≫
        TopCat.toSSet.map e.hom = (X.skeleton (k + 2)).ι ≫ sSetTopAdj.unit.app X := by
    rw [← skeletonToSingular_comp, skeletonBasePairToComplex_fst]
    exact congrArg (skeletonToSingular X (k + 2) ≫ ·) (TopCat.toSSet.map_comp _ _).symm
  have h₆ := congrArg (fun f => SSet.homologyMap f R k) h₅
  rw [SSet.homologyMap_comp, SSet.homologyMap_comp, SSet.homologyMap_comp] at h₆
  have h₇ : IsIso (SSet.homologyMap (X.skeleton (k + 2)).ι R k ≫
      SSet.homologyMap (sSetTopAdj.unit.app X) R k) := by
    rw [← h₆]
    exact IsIso.comp_isIso' h₂ (IsIso.comp_isIso' h₃ h₄)
  exact IsIso.of_isIso_comp_left (SSet.homologyMap (X.skeleton (k + 2)).ι R k) _

end TopComb
