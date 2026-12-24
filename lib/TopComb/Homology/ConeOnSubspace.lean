module

public import PaperLib.AlgebraicTopology.SingularHomology.MappingCone
public import TauCeti.AlgebraicTopology.Singular.ReducedRelative
public import TauCeti.AlgebraicTopology.Singular.Excision
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.Singular.Contractible
import Mathlib.CategoryTheory.Abelian.Refinements

@[expose] public section

/-!
# The cone on a closed subspace as a model of relative homology

Let `A` be a closed subset of a space `X` and let `Q` be `X` with a cone attached along `A`, that is
the mapping cone of the inclusion `A ⟶ X`. Then `H̃ₙ(Q) ≅ Hₙ(X, A)` for all `n`.

* `TopComb.isIso_reducedToRelative`: if `C` is a contractible subspace of a space `Y`, then the map
  `H̃ₙ(Y) ⟶ Hₙ(Y, C)` is an isomorphism for all `n`, also for `n = 0`.
* `TopComb.coneOnSubspace`: the space `Q`, and `TopComb.closedCone`, the closed cone in it.
* `TopComb.isIso_singularHomologyMap_toClosedConePair`: the inclusion of pairs `(X, A) ⟶ (Q, C)`,
  where `C` is the closed cone, induces isomorphisms on relative singular homology.
* `TopComb.reducedHomologyConeIso`: the isomorphism `H̃ₙ(Q) ≅ Hₙ(X, A)`, and
  `TopComb.reducedHomologyConeIso_hom_comp`, which describes it by the maps of pairs.

The coefficients are an object of an abelian category with coproducts. No condition on the pair is
needed except that `A` is closed; if `A` is empty, then `Q` is `X` together with an isolated point.
See A. Hatcher, *Algebraic Topology*, the discussion after Proposition 2.22.
-/

noncomputable section

open CategoryTheory Limits Set Topology TauCeti
open scoped ContinuousMap unitInterval

universe w v u

namespace TopComb

/-! ### Reduced homology relative to a contractible subspace -/

section Reduced

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)

/-- The map `H̃ₙ(Y) ⟶ Hₙ(Y, C)` from reduced homology to the relative homology of a pair. -/
def reducedToRelative (P : TopPair.{w}) (n : ℕ) :
    (reducedSingularHomologyFunctor R n).obj P.fst ⟶ P.singularHomology R n :=
  (reducedSingularHomologyι R n).app P.fst ≫ P.singularHomologyπ R n

/-- The map from reduced homology to relative homology is natural in the pair. -/
theorem reducedToRelative_naturality {P P' : TopPair.{w}} (f : P ⟶ P') (n : ℕ) :
    (reducedSingularHomologyFunctor R n).map (TopPair.Hom.fst f) ≫ reducedToRelative R P' n =
      reducedToRelative R P n ≫ TopPair.singularHomologyMap f R n := by
  have h := (reducedSingularHomologyι R n).naturality (TopPair.Hom.fst f)
  have h' := TopPair.singularHomologyπ_naturality f R n
  exact (Category.assoc _ _ _).symm.trans (((congrArg (· ≫ P'.singularHomologyπ R n) h).trans
    (Category.assoc _ _ _)).trans ((congrArg ((reducedSingularHomologyι R n).app P.fst ≫ ·)
      h').trans (Category.assoc _ _ _).symm))

omit [HasCoproducts.{w} C] in
/-- If `ι` is the kernel of `ε`, the exact sequence `H' ⟶ H ⟶ H''` is given by `i` and `π`, and
`i ≫ ε` is an isomorphism, then `ι ≫ π` is an isomorphism. -/
private theorem isIso_comp_of_splitting {K H H' H'' S : C} (ι : K ⟶ H) (ε : H ⟶ S) (i : H' ⟶ H)
    (π : H ⟶ H'') (s : S ⟶ H) (r : H ⟶ K) [Mono ι] (hπ : Epi π) (hι : ι ≫ ε = 0)
    (hr : r ≫ ι = 𝟙 H - ε ≫ s) (hi : IsIso (i ≫ ε)) (hiπ : i ≫ π = 0)
    (hex : (ShortComplex.mk i π hiπ).Exact) (hs : s ≫ π = 0) : IsIso (ι ≫ π) := by
  have hm : Mono (ι ≫ π) := by
    refine Preadditive.mono_of_cancel_zero _ fun {Z} z hz => ?_
    obtain ⟨Z', e, he, y, hy⟩ := hex.exact_up_to_refinements (z ≫ ι) (by
      rw [Category.assoc]
      exact hz)
    have hy : e ≫ z ≫ ι = y ≫ i := hy
    have h0 : y ≫ i ≫ ε = 0 := by
      rw [← Category.assoc, ← hy, Category.assoc, Category.assoc, hι, comp_zero, comp_zero]
    rw [← cancel_epi e, ← cancel_mono ι, Category.assoc, hy, (cancel_mono (i ≫ ε)).1
      (h0.trans zero_comp.symm), zero_comp, comp_zero, zero_comp]
  have he : Epi (ι ≫ π) := by
    refine Preadditive.epi_of_cancel_zero _ fun {Z} g hg => ?_
    have h : (r ≫ ι) ≫ π ≫ g = 0 := by
      rw [Category.assoc, ← Category.assoc ι, hg, comp_zero]
    rw [hr, Preadditive.sub_comp, Category.id_comp, Category.assoc, ← Category.assoc s, hs,
      zero_comp, comp_zero, sub_zero] at h
    exact (cancel_epi π).1 (h.trans comp_zero.symm)
  exact isIso_of_mono_of_epi _

private theorem isIso_reducedToRelative_zero (P : TopPair.{w}) [ContractibleSpace P.snd] :
    IsIso (reducedToRelative R P 0) := by
  obtain ⟨c⟩ : Nonempty P.snd := inferInstance
  have hε : IsIso (P.snd.singularHomology₀ε R) :=
    ⟨singularHomology₀Section R c, singularHomology₀ε_singularHomology₀Section R c,
      singularHomology₀Section_singularHomology₀ε R c⟩
  have hεc : SSet.homologyMap (TopCat.toSSet.map P.map) R 0 ≫ P.fst.singularHomology₀ε R =
      P.snd.singularHomology₀ε R := singularHomologyMap_singularHomology₀ε R P.map
  have hπ : Epi (P.singularHomologyπ R 0) := inferInstance
  exact isIso_comp_of_splitting ((reducedSingularHomologyι R 0).app P.fst)
    (P.fst.singularHomology₀ε R) (SSet.homologyMap (TopCat.toSSet.map P.map) R 0)
    (P.singularHomologyπ R 0) (singularHomology₀Section R (P.map c))
    ((kernel.lift _ (𝟙 _ - P.fst.singularHomology₀ε R ≫ singularHomology₀Section R (P.map c))
      (by simp [Preadditive.sub_comp])) ≫
        eqToHom (reducedSingularHomologyFunctor_zero_obj R P.fst).symm) hπ
    (by simp) (by simp) (hεc ▸ hε) (P.homologyMap_comp_singularHomologyπ R 0)
    (P.singularHomology_exact_space R 0)
    (P.singularHomology₀Section_comp_singularHomologyπ R c)

/-- **Reduced homology relative to a contractible subspace.** If the subspace of a pair `(Y, C)` is
contractible, then `H̃ₙ(Y) ⟶ Hₙ(Y, C)` is an isomorphism for every `n`. -/
theorem isIso_reducedToRelative (P : TopPair.{w}) [ContractibleSpace P.snd] (n : ℕ) :
    IsIso (reducedToRelative R P n) := by
  cases n with
  | zero => exact isIso_reducedToRelative_zero R P
  | succ k =>
    have h := isZero_reducedSingularHomologyFunctor_of_contractibleSpace R P.snd
    have h₁ : IsIso (P.singularHomologyπ R (k + 1)) :=
      P.isIso_singularHomologyπ R (h (k + 1)) (h k)
    have h₂ : IsIso ((reducedSingularHomologyι R (k + 1)).app P.fst) := by
      rw [reducedSingularHomologyι_succ_app]
      infer_instance
    exact IsIso.comp_isIso' h₂ h₁

end Reduced

/-! ### The cone on a closed subspace -/

section Cone

variable {X : Type w} [TopologicalSpace X] (A : Set X)

/-- The space obtained from `X` by attaching a cone along the subspace `A`: the mapping cone of the
inclusion. -/
abbrev coneOnSubspace : Type w := MappingCone (ContinuousMap.subtypeVal A)

/-- The canonical map from the cone over `A` to `X` with a cone attached along `A`. -/
def closedConeIncl : C(TopologicalCone A, coneOnSubspace A) :=
  MappingCone.lift (MappingCone.apex _) (MappingCone.mkCyl _)
    ((MappingCone.mkBase _).comp (ContinuousMap.subtypeVal A))
    (fun x => MappingCone.mkCyl_zero x) (fun x => MappingCone.mkCyl_one x)

/-- The closed cone inside `X` with a cone attached along `A`. -/
def closedCone : Set (coneOnSubspace A) := range (closedConeIncl A)

variable {A}

private theorem closedConeIncl_apex : closedConeIncl A (MappingCone.apex _) = MappingCone.apex _ :=
  MappingCone.lift_apex _ _

private theorem closedConeIncl_mkCyl (p : I × A) :
    closedConeIncl A (MappingCone.mkCyl _ p) = MappingCone.mkCyl _ p :=
  MappingCone.lift_mkCyl _ _ p

private theorem closedConeIncl_mkBase (a : A) :
    closedConeIncl A (MappingCone.mkBase _ a) = MappingCone.mkBase _ (a : X) :=
  MappingCone.lift_mkBase _ _ a

/-- A point of `X` lies in the closed cone if and only if it lies in `A`. -/
theorem mkBase_mem_closedCone_iff {x : X} :
    MappingCone.mkBase (ContinuousMap.subtypeVal A) x ∈ closedCone A ↔ x ∈ A := by
  constructor
  · rintro ⟨z, hz⟩
    induction z using MappingCone.ind with
    | hapex => exact absurd (closedConeIncl_apex.symm.trans hz) (MappingCone.apex_ne_mkBase x)
    | hcyl q =>
      exact (MappingCone.mkCyl_eq_mkBase_iff.1 ((closedConeIncl_mkCyl q).symm.trans hz)).2 ▸ q.2.2
    | hbase a => exact MappingCone.mkBase_inj.1 ((closedConeIncl_mkBase a).symm.trans hz) ▸ a.2
  · exact fun hx => ⟨MappingCone.mkBase _ ⟨x, hx⟩, closedConeIncl_mkBase _⟩

/-- The points of the cylinder over `A` lie in the closed cone. -/
theorem mkCyl_mem_closedCone (p : I × A) :
    MappingCone.mkCyl (ContinuousMap.subtypeVal A) p ∈ closedCone A :=
  ⟨MappingCone.mkCyl _ p, closedConeIncl_mkCyl p⟩

/-- The apex lies in the closed cone. -/
theorem apex_mem_closedCone : MappingCone.apex (ContinuousMap.subtypeVal A) ∈ closedCone A :=
  ⟨MappingCone.apex _, closedConeIncl_apex⟩

/-- The cone over `A` is mapped injectively. -/
theorem closedConeIncl_injective : Function.Injective (closedConeIncl A) := by
  intro z z' h
  induction z using MappingCone.ind with
  | hapex =>
    rw [closedConeIncl_apex] at h
    induction z' using MappingCone.ind with
    | hapex => rfl
    | hcyl q =>
      rw [closedConeIncl_mkCyl] at h
      exact MappingCone.apex_eq_mkCyl_iff.2 (MappingCone.apex_eq_mkCyl_iff.1 h)
    | hbase a =>
      rw [closedConeIncl_mkBase] at h
      exact absurd h (MappingCone.apex_ne_mkBase _)
  | hcyl p =>
    rw [closedConeIncl_mkCyl] at h
    induction z' using MappingCone.ind with
    | hapex =>
      rw [closedConeIncl_apex] at h
      exact MappingCone.mkCyl_eq_apex_iff.2 (MappingCone.mkCyl_eq_apex_iff.1 h)
    | hcyl q =>
      rw [closedConeIncl_mkCyl] at h
      refine MappingCone.mkCyl_eq_mkCyl_iff.2 ?_
      obtain h | h | ⟨h₁, h₂, h₃⟩ := MappingCone.mkCyl_eq_mkCyl_iff.1 h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨h₁, h₂, Subtype.ext h₃⟩)
    | hbase a =>
      rw [closedConeIncl_mkBase] at h
      obtain ⟨h₁, h₂⟩ := MappingCone.mkCyl_eq_mkBase_iff.1 h
      exact MappingCone.mkCyl_eq_mkBase_iff.2 ⟨h₁, Subtype.ext h₂⟩
  | hbase a =>
    rw [closedConeIncl_mkBase] at h
    induction z' using MappingCone.ind with
    | hapex =>
      rw [closedConeIncl_apex] at h
      exact absurd h (MappingCone.mkBase_ne_apex _)
    | hcyl q =>
      rw [closedConeIncl_mkCyl] at h
      obtain ⟨h₁, h₂⟩ := MappingCone.mkBase_eq_mkCyl_iff.1 h
      exact MappingCone.mkBase_eq_mkCyl_iff.2 ⟨h₁, Subtype.ext h₂⟩
    | hbase b =>
      rw [closedConeIncl_mkBase] at h
      exact congrArg _ (Subtype.ext (MappingCone.mkBase_inj.1 h))

/-- If `A` is closed, the cone over `A` is embedded as a closed subspace. -/
theorem isClosedEmbedding_closedConeIncl (hA : IsClosed A) :
    IsClosedEmbedding (closedConeIncl A) := by
  refine .of_continuous_injective_isClosedMap (closedConeIncl A).continuous closedConeIncl_injective
    fun F hF => ?_
  obtain ⟨h₁, h₂⟩ := MappingCone.isClosed_iff_preimages.1 hF
  refine MappingCone.isClosed_iff_preimages.2 ⟨?_, ?_⟩
  · convert h₁ using 1
    ext p
    constructor
    · rintro ⟨z, hz, h⟩
      obtain rfl := closedConeIncl_injective (h.trans (closedConeIncl_mkCyl p).symm)
      exact hz
    · exact fun h => ⟨_, h, closedConeIncl_mkCyl p⟩
  · convert hA.isClosedMap_subtype_val _ h₂ using 1
    ext x
    constructor
    · rintro ⟨z, hz, h⟩
      have hx : x ∈ A := mkBase_mem_closedCone_iff.1 ⟨z, h⟩
      obtain rfl := closedConeIncl_injective (h.trans (closedConeIncl_mkBase ⟨x, hx⟩).symm)
      exact ⟨⟨x, hx⟩, hz, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨_, ha, closedConeIncl_mkBase a⟩

/-- If `A` is closed, then the closed cone in `X` with a cone attached along `A` is contractible. -/
theorem contractibleSpace_closedCone (hA : IsClosed A) : ContractibleSpace (closedCone A) :=
  (isClosedEmbedding_closedConeIncl hA).isEmbedding.toHomeomorph.symm.contractibleSpace

/-- The open upper cone lies in the closed cone. -/
theorem upperConeSet_subset_closedCone :
    MappingCone.upperConeSet (ContinuousMap.subtypeVal A) ⊆ closedCone A := by
  rw [MappingCone.upperConeSet_def]
  rintro z (rfl | ⟨t, a, -, rfl⟩)
  · exact apex_mem_closedCone
  · exact mkCyl_mem_closedCone (t, a)

end Cone

/-! ### Pushing the cone to its base -/

section Push

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))

private def push : C(I × I, I) where
  toFun p := projIcc 0 1 zero_le_one ((1 + 3 * (p.1 : ℝ)) * p.2)
  continuous_toFun := by fun_prop

private theorem coe_push (s t : I) : (push (s, t) : ℝ) = min 1 ((1 + 3 * (s : ℝ)) * t) := by
  have h : 0 ≤ (1 + 3 * (s : ℝ)) * t :=
    mul_nonneg (by linarith [s.2.1]) t.2.1
  change max 0 (min 1 _) = _
  exact max_eq_right (le_min zero_le_one h)

private theorem le_push (s t : I) : t ≤ push (s, t) := by
  rw [← Subtype.coe_le_coe, coe_push]
  exact le_min t.2.2 (by nlinarith [s.2.1, t.2.1])

private theorem push_zero (s : I) : push (s, 0) = 0 := Subtype.ext (by rw [coe_push]; simp)

private theorem push_one (s : I) : push (s, 1) = 1 := Subtype.ext (by
  rw [coe_push]
  refine min_eq_left ?_
  simp only [Icc.coe_one]
  linarith [s.2.1])

private theorem push_start (t : I) : push (0, t) = t :=
  Subtype.ext (by rw [coe_push]; simpa using t.2.2)

private theorem push_end {t : I} (ht : 1 / 4 ≤ (t : ℝ)) : push (1, t) = 1 :=
  Subtype.ext (by
    rw [coe_push]
    refine min_eq_left ?_
    simp only [Icc.coe_one]
    linarith)

private theorem pushCone_aux (s : I) (p : I × X) :
    MappingCone.lift (MappingCone.apex f)
      ((MappingCone.mkCyl f).comp ⟨fun q => (push (s, q.1), q.2), by fun_prop⟩)
      (MappingCone.mkBase f) (fun x => by simp [push_zero]) (fun x => by simp [push_one])
        (MappingCone.mkCyl f p) = MappingCone.mkCyl f (push (s, p.1), p.2) :=
  MappingCone.lift_mkCyl _ _ p

/-- The homotopy of the mapping cone that stretches the cone away from its apex. -/
private def pushCone : C(I × MappingCone f, MappingCone f) where
  toFun p := MappingCone.lift (MappingCone.apex f)
    ((MappingCone.mkCyl f).comp ⟨fun q => (push (p.1, q.1), q.2), by fun_prop⟩)
    (MappingCone.mkBase f) (fun x => by simp [push_zero]) (fun x => by simp [push_one]) p.2
  continuous_toFun := by
    refine MappingCone.continuous_prod_iff.2 ⟨?_, ?_, ?_⟩
    · exact (continuous_const (y := MappingCone.apex f)).congr fun s =>
        (MappingCone.lift_apex _ _).symm
    · exact ((MappingCone.mkCyl f).continuous.comp
        (f := fun q : I × (I × X) => (push (q.1, q.2.1), q.2.2)) (by fun_prop)).congr fun q =>
          (pushCone_aux f q.1 q.2).symm
    · exact ((MappingCone.mkBase f).continuous.comp continuous_snd).congr fun q =>
        (MappingCone.lift_mkBase _ _ q.2).symm

private theorem pushCone_apex (s : I) : pushCone f (s, MappingCone.apex f) = MappingCone.apex f :=
  MappingCone.lift_apex _ _

private theorem pushCone_mkCyl (s : I) (p : I × X) :
    pushCone f (s, MappingCone.mkCyl f p) = MappingCone.mkCyl f (push (s, p.1), p.2) :=
  pushCone_aux f s p

private theorem pushCone_mkBase (s : I) (y : Y) :
    pushCone f (s, MappingCone.mkBase f y) = MappingCone.mkBase f y :=
  MappingCone.lift_mkBase _ _ y

private theorem pushCone_zero (z : MappingCone f) : pushCone f (0, z) = z := by
  induction z using MappingCone.ind with
  | hapex => exact pushCone_apex f 0
  | hcyl p => rw [pushCone_mkCyl, push_start]
  | hbase y => exact pushCone_mkBase f 0 y

private theorem pushCone_notMem {z : MappingCone f} (s : I)
    (hz : z ∉ MappingCone.lowerClosedSet f) :
    pushCone f (s, z) ∉ MappingCone.lowerClosedSet f := by
  induction z using MappingCone.ind with
  | hapex => rwa [pushCone_apex]
  | hcyl p =>
    rw [pushCone_mkCyl, MappingCone.mkCyl_mem_lowerClosedSet_iff]
    rw [show p = (p.1, p.2) from rfl, MappingCone.mkCyl_mem_lowerClosedSet_iff, not_le] at hz
    exact not_le.2 (hz.trans_le (le_push s p.1))
  | hbase y => rwa [pushCone_mkBase]

private theorem pushCone_one {z : MappingCone f} (hz : z ∉ MappingCone.lowerClosedSet f) :
    pushCone f (1, z) ∈ range (MappingCone.mkBase f) := by
  induction z using MappingCone.ind with
  | hapex => exact absurd (MappingCone.apex_mem_lowerClosedSet f) hz
  | hcyl p =>
    rw [show p = (p.1, p.2) from rfl, MappingCone.mkCyl_mem_lowerClosedSet_iff, not_le] at hz
    rw [pushCone_mkCyl, push_end hz.le, MappingCone.mkCyl_one]
    exact mem_range_self _
  | hbase y => exact ⟨y, (pushCone_mkBase f 1 y).symm⟩

/-- An embedding `j` is a homotopy equivalence if its target can be deformed into its image. -/
private theorem exists_equiv {X : Type u} {Z : Type v} [TopologicalSpace X] [TopologicalSpace Z]
    (j : C(X, Z)) (hj : IsEmbedding j) (K : C(I × Z, Z)) (h₀ : ∀ z, K (0, z) = z)
    (h₁ : ∀ z, K (1, z) ∈ range j) (hK : ∀ s x, K (s, j x) = j x) :
    ∃ e : X ≃ₕ Z, e.toFun = j := by
  let r : C(Z, X) := ⟨fun z => hj.toHomeomorph.symm ⟨K (1, z), h₁ z⟩, by fun_prop⟩
  have hr : ∀ z, j (r z) = K (1, z) := fun z =>
    congrArg Subtype.val (hj.toHomeomorph.apply_symm_apply ⟨K (1, z), h₁ z⟩)
  refine ⟨⟨j, r, ?_, ?_⟩, rfl⟩
  · have : r.comp j = ContinuousMap.id X := ContinuousMap.ext fun x =>
      hj.injective ((hr (j x)).trans (hK 1 x))
    rw [this]
  · refine ContinuousMap.Homotopic.symm ⟨⟨K, h₀, fun z => (hr z).symm⟩⟩

end Push

section Main

private theorem isIso_homologyMap {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
    (R : C) {X Y : TopCat.{w}} (f : X ⟶ Y) (h : ∃ e : X ≃ₕ Y, e.toFun = f.hom) (n : ℕ) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map f) R n) := by
  obtain ⟨e, he⟩ := h
  obtain rfl : f = TopCat.ofHom e.toFun := TopCat.hom_ext he.symm
  have h : IsIso (((AlgebraicTopology.singularHomologyFunctor C n).obj R).map
      (TopCat.ofHom e.toFun)) := by
    rw [← e.singularHomologyIso_hom R n]
    infer_instance
  exact h

private theorem pushCone_mem_closedCone {X : Type w} [TopologicalSpace X] {A : Set X}
    {z : coneOnSubspace A} (s : I) (hz : z ∈ closedCone A) :
    pushCone (ContinuousMap.subtypeVal A) (s, z) ∈ closedCone A := by
  obtain ⟨z, rfl⟩ := hz
  induction z using MappingCone.ind with
  | hapex =>
    rw [closedConeIncl_apex, pushCone_apex]
    exact apex_mem_closedCone
  | hcyl p =>
    rw [closedConeIncl_mkCyl, pushCone_mkCyl]
    exact mkCyl_mem_closedCone _
  | hbase a =>
    rw [closedConeIncl_mkBase, pushCone_mkBase]
    exact mkBase_mem_closedCone_iff.2 a.2

variable {X : Type w} [TopologicalSpace X] (A : Set X)

/-- The pair `(Q, C)` of `X` with a cone attached along `A` and the closed cone. -/
abbrev closedConePair : TopPair.{w} :=
  TopPair.ofSubset (X := TopCat.of (coneOnSubspace A)) (closedCone A)

/-- The inclusion of pairs `(X, A) ⟶ (Q, C)`. -/
def toClosedConePair : TopPair.ofSubset (X := TopCat.of X) A ⟶ closedConePair A :=
  TopPair.ofHom (TopCat.ofHom (MappingCone.mkBase _))
    (TopCat.ofHom ⟨fun a : A => (⟨MappingCone.mkBase _ (a : X), mkBase_mem_closedCone_iff.2 a.2⟩ :
      closedCone A), by fun_prop⟩)

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)

/-- **Excision of the apex.** For a subset `A` of `X`, the inclusion of pairs `(X, A) ⟶ (Q, C)` into
`X` with a cone attached along `A` and the closed cone induces isomorphisms on relative singular
homology. -/
theorem isIso_singularHomologyMap_toClosedConePair (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (toClosedConePair A) R n) := by
  let f := ContinuousMap.subtypeVal A
  let L := MappingCone.lowerClosedSet f
  have hexc := TopPair.isIso_singularHomologyMap_excisionMap_compl
    (X := TopCat.of (coneOnSubspace A)) R (closedCone A) L (by
      rw [(MappingCone.isClosed_lowerClosedSet f).closure_eq]
      exact (MappingCone.lowerClosedSet_subset_upperConeSet f).trans
        (interior_maximal upperConeSet_subset_closedCone (MappingCone.isOpen_upperConeSet f))) n
  have hb : ∀ x : X, MappingCone.mkBase f x ∈ Lᶜ := MappingCone.mkBase_notMem_lowerClosedSet f
  have hemb : IsEmbedding (MappingCone.mkBase f) := MappingCone.isClosedEmbedding_mkBase.isEmbedding
  -- the inclusion of `(X, A)` into the complement of the smaller cone `L`
  let j : C(X, (Lᶜ : Set (coneOnSubspace A))) :=
    ⟨fun x => ⟨MappingCone.mkBase f x, hb x⟩, by fun_prop⟩
  let j' : C(A, (Subtype.val ⁻¹' closedCone A : Set (Lᶜ : Set (coneOnSubspace A)))) :=
    ⟨fun a => ⟨j a, mkBase_mem_closedCone_iff.2 a.2⟩, by fun_prop⟩
  let K : C(I × (Lᶜ : Set (coneOnSubspace A)), (Lᶜ : Set (coneOnSubspace A))) :=
    ⟨fun p => ⟨pushCone f (p.1, p.2), pushCone_notMem f p.1 p.2.2⟩, by fun_prop⟩
  let K' : C(I × (Subtype.val ⁻¹' closedCone A : Set (Lᶜ : Set (coneOnSubspace A))),
      (Subtype.val ⁻¹' closedCone A : Set (Lᶜ : Set (coneOnSubspace A)))) :=
    ⟨fun p => ⟨K (p.1, p.2), pushCone_mem_closedCone p.1 p.2.2⟩, by fun_prop⟩
  have hj : IsEmbedding j := hemb.codRestrict _ hb
  have hj' : IsEmbedding j' := by
    refine IsEmbedding.of_comp j'.continuous continuous_subtype_val ?_
    exact hj.comp IsEmbedding.subtypeVal
  have e : ∃ e : X ≃ₕ (Lᶜ : Set (coneOnSubspace A)), e.toFun = j := by
    refine exists_equiv j hj K (fun z => Subtype.ext (pushCone_zero f z)) (fun z => ?_)
      fun s x => Subtype.ext (pushCone_mkBase f s x)
    obtain ⟨x, hx⟩ := pushCone_one f z.2
    exact ⟨x, Subtype.ext hx⟩
  have e' : ∃ e : A ≃ₕ (Subtype.val ⁻¹' closedCone A : Set (Lᶜ : Set (coneOnSubspace A))),
      e.toFun = j' := by
    refine exists_equiv j' hj' K' (fun z => Subtype.ext (Subtype.ext (pushCone_zero f z)))
      (fun z => ?_) fun s x => Subtype.ext (Subtype.ext (pushCone_mkBase f s x))
    obtain ⟨x, hx⟩ := pushCone_one f z.1.2
    have hxA : x ∈ A := mkBase_mem_closedCone_iff.1 (hx ▸ pushCone_mem_closedCone 1 z.2)
    exact ⟨⟨x, hxA⟩, Subtype.ext (Subtype.ext hx)⟩
  let g : TopPair.ofSubset (X := TopCat.of X) A ⟶
      TopPair.interPair (X := TopCat.of (coneOnSubspace A)) Lᶜ (closedCone A) :=
    TopPair.ofHom (TopCat.ofHom j) (TopCat.ofHom j')
  have hg : IsIso (TopPair.singularHomologyMap g R n) :=
    TopPair.isIso_singularHomologyMap_of_isIso R g n (isIso_homologyMap R _ e n)
      (isIso_homologyMap R _ e' n) (fun m _ => isIso_homologyMap R _ e m)
      fun m _ => isIso_homologyMap R _ e' m
  have hfac : toClosedConePair A = g ≫
      TopPair.excisionMap (X := TopCat.of (coneOnSubspace A)) Lᶜ (closedCone A) := by
    ext x : 2
    · exact Subtype.ext (TopPair.excisionMap_snd_apply (X := TopCat.of (coneOnSubspace A)) Lᶜ
        (closedCone A) (j' x)).symm
    · exact (TopPair.excisionMap_fst_apply (X := TopCat.of (coneOnSubspace A)) Lᶜ (closedCone A)
        (j x)).symm
  rw [hfac, TopPair.singularHomologyMap_comp]
  exact IsIso.comp_isIso

/-- **The cone on a subspace and relative homology.** For a closed subset `A` of a space `X`, the
reduced homology of `X` with a cone attached along `A` is the relative homology of `(X, A)`. -/
def reducedHomologyConeIso (hA : IsClosed A) (n : ℕ) :
    (reducedSingularHomologyFunctor R n).obj (TopCat.of (coneOnSubspace A)) ≅
      (TopPair.ofSubset (X := TopCat.of X) A).singularHomology R n :=
  (@asIso _ _ _ _ (reducedToRelative R (closedConePair A) n)
    (@isIso_reducedToRelative _ _ _ _ R (closedConePair A) (contractibleSpace_closedCone hA) n)) ≪≫
    (@asIso _ _ _ _ (TopPair.singularHomologyMap (toClosedConePair A) R n)
      (isIso_singularHomologyMap_toClosedConePair A R n)).symm

/-- The isomorphism `H̃ₙ(Q) ≅ Hₙ(X, A)` followed by the map `Hₙ(X, A) ⟶ Hₙ(Q, C)` is the canonical
map `H̃ₙ(Q) ⟶ Hₙ(Q, C)`. -/
theorem reducedHomologyConeIso_hom_comp (hA : IsClosed A) (n : ℕ) :
    (reducedHomologyConeIso A R hA n).hom ≫ TopPair.singularHomologyMap (toClosedConePair A) R n =
      reducedToRelative R (closedConePair A) n := by
  have := isIso_singularHomologyMap_toClosedConePair A R n
  change (reducedToRelative R (closedConePair A) n ≫
    inv (TopPair.singularHomologyMap (toClosedConePair A) R n)) ≫ _ = _
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- The isomorphism `H̃ₙ(Q) ≅ Hₙ(X, A)` is compatible with the maps from `H̃ₙ(X)`. -/
theorem reducedHomologyConeIso_mkBase (hA : IsClosed A) (n : ℕ) :
    (reducedSingularHomologyFunctor R n).map
        (TopCat.ofHom (MappingCone.mkBase (ContinuousMap.subtypeVal A))) ≫
      (reducedHomologyConeIso A R hA n).hom =
        reducedToRelative R (TopPair.ofSubset (X := TopCat.of X) A) n := by
  have := isIso_singularHomologyMap_toClosedConePair A R n
  refine (cancel_mono (TopPair.singularHomologyMap (toClosedConePair A) R n)).1 ?_
  rw [Category.assoc, reducedHomologyConeIso_hom_comp]
  exact reducedToRelative_naturality R (toClosedConePair A) n

end Main

end TopComb
