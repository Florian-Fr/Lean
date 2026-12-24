module

public import TopComb.Nerve.CofibrationNerve
public import TopComb.Nerve.TwoOutOfThree
public import Mathlib.Topology.PartitionOfUnity

/-!
# The gluing lemma for finite open covers of normal spaces

Let `X` and `Y` be normal spaces with finite open covers `U` and `V` indexed by the same set.

* `TopComb.Nerve.exists_homotopyEquiv_of_isOpen_cover`: **the gluing lemma.** If a map `f : X → Y`
  restricts to a homotopy equivalence `⋂ i ∈ J, U i → ⋂ i ∈ J, V i` for every nonempty set `J` of
  indices, then `f` is a homotopy equivalence.
* `TopComb.Nerve.exists_homotopyEquiv_of_isOpen_union`: the case of two open sets.
* `TopComb.Nerve.nonempty_homotopyEquiv_nerve_of_isOpen_cover`: **the nerve lemma.** If all nonempty
  intersections of the sets `U i` are contractible, then `X` is homotopy equivalent to the nerve.

The proof replaces `X` by the space `TopComb.Nerve.coverCylinder U` of pairs `(x, t)`, where `t` is
a point of the simplex on the indices that is supported on indices `i` with `x ∈ U i`. This is a
model of the homotopy colimit of the intersections of the cover. A partition of unity shows that its
projection to `X` is a homotopy equivalence. It is covered by the closed sets
`TopComb.Nerve.coverPiece U J` of pairs `(x, t)` such that the coordinates of `t` with index in `J`
are largest coordinates. These sets are cofibrations, they are homotopy equivalent to the
intersections `⋂ i ∈ J, U i`, and the gluing lemma for closed cofibrations applies to them.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Theorem 15.25 and Remark 15.27,
  p. 271.
* R. Brown, *Topology and Groupoids*, 2006, Section 7.4.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex Set TauCeti TopComb.Simplicial unitInterval
open scoped ContinuousMap

namespace TopComb

universe u v w

section TwoOutOfThree

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y] {Z : Type w}
  [TopologicalSpace Z]

/-- A map is a homotopy equivalence `S → T` when its restriction is a homotopy equivalence. -/
theorem isHomotopyEquivOn_iff {f : C(X, Y)} {S : Set X} {T : Set Y} (h : MapsTo f S T) :
    IsHomotopyEquivOn f S T ↔
      ∃ e : S ≃ₕ T, e.toFun = ⟨h.restrict, f.continuous.restrict h⟩ :=
  ⟨fun ⟨e, he⟩ => ⟨e, ContinuousMap.ext fun x => Subtype.ext (he x)⟩,
    fun ⟨e, he⟩ => ⟨e, fun x => congrArg Subtype.val (DFunLike.congr_fun he x)⟩⟩

/-- Homotopy equivalences `S → T` and `T → R` compose. -/
theorem IsHomotopyEquivOn.comp {f : X → Y} {g : Y → Z} {S : Set X} {T : Set Y} {R : Set Z}
    (hg : IsHomotopyEquivOn g T R) (hf : IsHomotopyEquivOn f S T) :
    IsHomotopyEquivOn (g ∘ f) S R :=
  let ⟨e, he⟩ := hf
  let ⟨e', he'⟩ := hg
  ⟨e.trans e', fun x => (he' (e x)).trans (congrArg g (he x))⟩

/-- **Two out of three.** If `g : T → R` and `g ∘ f : S → R` are homotopy equivalences, then so is
`f : S → T`. -/
theorem IsHomotopyEquivOn.of_comp_left {f : C(X, Y)} {g : C(Y, Z)} {S : Set X} {T : Set Y}
    {R : Set Z} (h : MapsTo f S T) (hg : IsHomotopyEquivOn g T R)
    (hgf : IsHomotopyEquivOn (g.comp f) S R) : IsHomotopyEquivOn f S T :=
  (isHomotopyEquivOn_iff h).2 (Nerve.exists_homotopyEquiv_of_comp_left
    ((isHomotopyEquivOn_iff hg.mapsTo).1 hg) ((isHomotopyEquivOn_iff hgf.mapsTo).1 hgf))

end TwoOutOfThree

namespace Nerve

/-! ### The cylinder of a finite cover -/

section Cylinder

variable {ι : Type v} {X : Type u} [TopologicalSpace X]

/-- The space of pairs `(x, t)`, where `x` is a point of `X` and `t` is a point of the simplex on
the set of indices, supported on indices `i` with `x ∈ U i`: a model of the homotopy colimit of the
intersections of the finite cover `U`. -/
def coverCylinder (U : ι → Set X) : Set (X × (⊤ : AbstractSimplicialComplex ι).Realization) :=
  {p | ∀ i ∈ p.2.1.support, p.1 ∈ U i}

/-- The projection from the cylinder of a cover to the space. -/
def coverProj (U : ι → Set X) : C(coverCylinder U, X) :=
  ⟨fun z => z.1.1, continuous_fst.comp continuous_subtype_val⟩

/-- The pairs `(x, t)` in the cylinder of a cover such that the coordinates of `t` with index in `J`
are largest coordinates. -/
def coverPiece (U : ι → Set X) (J : Finset ι) : Set (coverCylinder U) :=
  {z | z.1.2 ∈ maximalCoord ⊤ J}

omit [TopologicalSpace X] in
theorem mem_coverPiece {U : ι → Set X} {J : Finset ι} {z : coverCylinder U} :
    z ∈ coverPiece U J ↔ z.1.2 ∈ maximalCoord ⊤ J := Iff.rfl

variable (U : ι → Set X)

omit [TopologicalSpace X] in
/-- The piece for `J` is the intersection of the pieces for the elements of `J`. -/
theorem biInter_coverPiece (J : Finset ι) : ⋂ i ∈ J, coverPiece U {i} = coverPiece U J := by
  ext z
  rw [mem_coverPiece, ← biInter_maximalCoord, mem_iInter₂, mem_iInter₂]
  rfl

/-- The pieces of the cylinder are closed. -/
theorem isClosed_coverPiece (J : Finset ι) : IsClosed (coverPiece U J) :=
  (isClosed_maximalCoord J).preimage (continuous_snd.comp continuous_subtype_val)

variable [Finite ι]

omit [TopologicalSpace X] in
/-- The pieces for the single indices cover the cylinder. -/
theorem iUnion_coverPiece : ⋃ i, coverPiece U {i} = univ := by
  refine eq_univ_of_forall fun z => ?_
  obtain ⟨i, hi⟩ := mem_iUnion.1
    ((iUnion_maximalCoord (K := (⊤ : AbstractSimplicialComplex ι))).symm ▸ mem_univ z.1.2)
  exact mem_iUnion.2 ⟨i, hi⟩

/-- The pieces of the cylinder are cofibrations. -/
theorem hasHomotopyExtensionProperty_coverPiece {J : Finset ι} (hJ : J.Nonempty) :
    HasHomotopyExtensionProperty (coverPiece U J) := by
  obtain ⟨N, hN⟩ := exists_ndrPair_maximalCoord (K := (⊤ : AbstractSimplicialComplex ι)) hJ
  have hc : Continuous fun z : coverCylinder U => z.1.2 :=
    continuous_snd.comp continuous_subtype_val
  let M : NDRPair (coverPiece U J) := {
    control := N.control.comp ⟨_, hc⟩
    control_eq_zero_iff := fun z => N.control_eq_zero_iff z.1.2
    deformation := ⟨fun p => ⟨(p.2.1.1, N.deformation (p.1, p.2.1.2)),
        fun i hi => p.2.2 i (hN _ hi)⟩,
      ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
        (N.deformation.continuous.comp
          (continuous_fst.prodMk (hc.comp continuous_snd)))).subtype_mk _⟩
    deformation_zero := fun z => Subtype.ext (Prod.ext rfl (N.deformation_zero z.1.2))
    deformation_of_mem := fun t {z} hz =>
      Subtype.ext (Prod.ext rfl (N.deformation_of_mem t hz))
    deformation_one_mem := fun {z} hz => N.deformation_one_mem (x := z.1.2) hz }
  exact (nonempty_ndrPair_iff.1 ⟨M⟩).2

/-- The projection from the piece for `J` to the intersection `⋂ i ∈ J, U i` is a homotopy
equivalence. -/
theorem isHomotopyEquivOn_coverProj {J : Finset ι} (hJ : J.Nonempty) :
    IsHomotopyEquivOn (coverProj U) (coverPiece U J) (⋂ i ∈ J, U i) := by
  obtain ⟨b, H, hb, hH⟩ := exists_contraction_maximalCoord
    (K := (⊤ : AbstractSimplicialComplex ι)) (J := J) hJ
  have hm : ∀ z ∈ coverPiece U J, z.1.1 ∈ ⋂ i ∈ J, U i := fun z hz => mem_iInter₂.2 fun i hi =>
    z.2 i (subset_support_of_mem_maximalCoord hz hi)
  let p : C(coverPiece U J, ↥(⋂ i ∈ J, U i)) := ⟨fun z => ⟨z.1.1.1, hm z.1 z.2⟩,
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _⟩
  let s : C(↥(⋂ i ∈ J, U i), coverPiece U J) :=
    ⟨fun x => ⟨⟨(x.1, b.1), fun i hi => mem_iInter₂.1 x.2 i (hb hi)⟩, b.2⟩,
      ((continuous_subtype_val.prodMk continuous_const).subtype_mk _).subtype_mk _⟩
  have hc : Continuous fun q : I × coverPiece U J =>
      ((q.1, ⟨q.2.1.1.2, q.2.2⟩) : I × maximalCoord ⊤ J) :=
    continuous_fst.prodMk ((continuous_snd.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _)
  have hh : (ContinuousMap.id (coverPiece U J)).Homotopic (s.comp p) := ⟨{
    toFun := fun q => ⟨⟨(q.2.1.1.1, (H (q.1, ⟨q.2.1.1.2, q.2.2⟩)).1),
      fun i hi => q.2.1.2 i (hH _ hi)⟩, (H (q.1, ⟨q.2.1.1.2, q.2.2⟩)).2⟩
    continuous_toFun := (((continuous_fst.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_snd))).prodMk (continuous_subtype_val.comp
        (H.continuous.comp hc))).subtype_mk _).subtype_mk _
    map_zero_left := fun z => Subtype.ext (Subtype.ext (Prod.ext rfl
      (congrArg Subtype.val (H.map_zero_left ⟨z.1.1.2, z.2⟩))))
    map_one_left := fun z => Subtype.ext (Subtype.ext (Prod.ext rfl
      (congrArg Subtype.val (H.map_one_left ⟨z.1.1.2, z.2⟩)))) }⟩
  exact ⟨{ toFun := p, invFun := s, left_inv := hh.symm, right_inv := .refl _ }, fun _ => rfl⟩

variable {U}

/-- The point of the simplex on a finite set with given barycentric coordinates. -/
private def simplexPoint [Fintype ι] (t : ι → ℝ) (h0 : ∀ i, 0 ≤ t i) (h1 : ∑ i, t i = 1) :
    (⊤ : AbstractSimplicialComplex ι).Realization :=
  realizationMk (Finsupp.equivFunOnFinite.symm t) (Finsupp.equivFunOnFinite.symm t).support
    (Finset.nonempty_iff_ne_empty.2 fun h => by
      have h2 : t = 0 := by simpa using h
      simp [h2] at h1) h0 (by rw [Finsupp.sum_fintype _ _ fun _ => rfl]; exact h1) subset_rfl

/-- **The projection lemma for finite open covers of normal spaces.** The projection from the
cylinder of the cover to the space is a homotopy equivalence. -/
theorem exists_homotopyEquiv_coverProj [NormalSpace X] (hU : ∀ i, IsOpen (U i))
    (hcover : ⋃ i, U i = univ) : ∃ e : coverCylinder U ≃ₕ X, e.toFun = coverProj U := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite isClosed_univ U hU
    (locallyFinite_of_finite U) hcover.symm.subset
  have hρ1 : ∀ x, ∑ i, ρ i x = 1 := fun x => by
    rw [← finsum_eq_sum_of_fintype]; exact ρ.sum_eq_one (mem_univ x)
  have hρU : ∀ x i, ρ i x ≠ 0 → x ∈ U i := fun x i h => hρ i (subset_tsupport _ h)
  have hsum : ∀ t : (⊤ : AbstractSimplicialComplex ι).Realization, ∑ i, t.1 i = 1 := fun t => by
    rw [← Realization.sum_eq_one _ t, Finsupp.sum_fintype _ _ fun _ => rfl]
  have hc : ∀ i, Continuous fun z : coverCylinder U => z.1.2.1 i := fun i =>
    ((continuous_apply i).comp (continuous_realization_coe _)).comp
      (continuous_snd.comp continuous_subtype_val)
  -- the section `x ↦ (x, ρ(x))`
  let s : C(X, coverCylinder U) :=
    ⟨fun x => ⟨(x, simplexPoint (fun i => ρ i x) (fun i => ρ.nonneg i x) (hρ1 x)),
        fun i hi => hρU x i (Finsupp.mem_support_iff.1 hi)⟩,
      (continuous_id.prodMk (continuous_realization_of_finite_faces (Set.toFinite _)
        fun i => (ρ i).continuous)).subtype_mk _⟩
  -- the straight-line homotopy from `(x, t)` to `(x, ρ(x))`
  let h : I × coverCylinder U → ι → ℝ := fun q i =>
    (1 - (q.1 : ℝ)) * q.2.1.2.1 i + (q.1 : ℝ) * ρ i q.2.1.1
  have h0 : ∀ q i, 0 ≤ h q i := fun q i =>
    add_nonneg (mul_nonneg (sub_nonneg.2 q.1.2.2) (Realization.nonneg _ _ i))
      (mul_nonneg q.1.2.1 (ρ.nonneg i _))
  have h1 : ∀ q, ∑ i, h q i = 1 := fun q => by
    simp only [h]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum, hρ1]
    ring
  have hI : Continuous fun q : I × coverCylinder U => (q.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hx : Continuous fun q : I × coverCylinder U => q.2.1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have hhom : (ContinuousMap.id (coverCylinder U)).Homotopic (s.comp (coverProj U)) := ⟨{
    toFun := fun q => ⟨(q.2.1.1, simplexPoint (h q) (h0 q) (h1 q)), fun i hi => by
      by_contra hxi
      have h2 : q.2.1.2.1 i = 0 := Finsupp.notMem_support_iff.1 fun h' => hxi (q.2.2 i h')
      have h3 : ρ i q.2.1.1 = 0 := by_contra fun h' => hxi (hρU _ i h')
      refine Finsupp.mem_support_iff.1 hi ?_
      change h q i = 0
      simp only [h, h2, h3, mul_zero, add_zero]⟩
    continuous_toFun := (hx.prodMk (continuous_realization_of_finite_faces (Set.toFinite _)
      fun i => ((continuous_const.sub hI).mul ((hc i).comp continuous_snd)).add
        (hI.mul ((ρ i).continuous.comp hx)))).subtype_mk _
    map_zero_left := fun z => Subtype.ext (Prod.ext rfl (Subtype.ext (Finsupp.ext fun i => by
      change h (0, z) i = z.1.2.1 i
      simp [h])))
    map_one_left := fun z => Subtype.ext (Prod.ext rfl (Subtype.ext (Finsupp.ext fun i => by
      change h (1, z) i = ρ i z.1.1
      simp [h]))) }⟩
  exact ⟨{ toFun := coverProj U, invFun := s, left_inv := hhom.symm, right_inv := .refl _ }, rfl⟩

end Cylinder

/-! ### The gluing lemma and the nerve lemma -/

section Gluing

variable {X : Type u} [TopologicalSpace X] [NormalSpace X] {Y : Type v} [TopologicalSpace Y]
  {ι : Type w} [Finite ι]

/-- **The gluing lemma for finite open covers.** Let `X` and `Y` be normal spaces with finite open
covers `U` and `V`, and let `f : X → Y` be a map that restricts to a homotopy equivalence
`⋂ i ∈ J, U i → ⋂ i ∈ J, V i` for every nonempty set `J` of indices. Then `f` is a homotopy
equivalence. -/
theorem exists_homotopyEquiv_of_isOpen_cover [NormalSpace Y] {f : C(X, Y)} {U : ι → Set X}
    {V : ι → Set Y} (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i)) (hX : ⋃ i, U i = univ)
    (hY : ⋃ i, V i = univ)
    (hf : ∀ J : Finset ι, J.Nonempty → IsHomotopyEquivOn f (⋂ i ∈ J, U i) (⋂ i ∈ J, V i)) :
    ∃ e : X ≃ₕ Y, e.toFun = f := by
  have hm : ∀ i, MapsTo f (U i) (V i) := fun i => by
    simpa using (hf {i} (Finset.singleton_nonempty i)).mapsTo
  let F : C(coverCylinder U, coverCylinder V) :=
    ⟨fun z => ⟨(f z.1.1, z.1.2), fun i hi => hm i (z.2 i hi)⟩,
      ((f.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩
  have hF : ∃ e : coverCylinder U ≃ₕ coverCylinder V, e.toFun = F := by
    refine exists_homotopyEquiv_of_iUnion_eq_univ (A := fun i => coverPiece U {i})
      (C := fun i => coverPiece V {i}) (iUnion_coverPiece U) (iUnion_coverPiece V)
      (fun i => isClosed_coverPiece U {i}) (fun i => isClosed_coverPiece V {i})
      (fun J hJ => ?_) (fun J hJ => ?_) fun J hJ => ?_
    · rw [biInter_coverPiece]
      exact hasHomotopyExtensionProperty_coverPiece U hJ
    · rw [biInter_coverPiece]
      exact hasHomotopyExtensionProperty_coverPiece V hJ
    · rw [biInter_coverPiece, biInter_coverPiece]
      exact .of_comp_left (g := coverProj V) (fun _ hz => hz) (isHomotopyEquivOn_coverProj V hJ)
        ((hf J hJ).comp (isHomotopyEquivOn_coverProj U hJ))
  obtain ⟨eF, hF⟩ := hF
  obtain ⟨eV, hV'⟩ := exists_homotopyEquiv_coverProj hV hY
  exact exists_homotopyEquiv_of_comp_right (exists_homotopyEquiv_coverProj hU hX)
    ⟨eF.trans eV, ContinuousMap.ext fun z => by
      change eV.toFun (eF.toFun z) = _
      rw [hF, hV']
      rfl⟩

/-- **The gluing lemma for two open sets.** Let the normal space `X` be the union of the open sets
`A` and `B`, and the normal space `Y` that of `C` and `D`. If a map `f : X → Y` restricts to
homotopy equivalences `A → C`, `B → D` and `A ∩ B → C ∩ D`, then `f` is a homotopy equivalence. -/
theorem exists_homotopyEquiv_of_isOpen_union [NormalSpace Y] {f : C(X, Y)} {A B : Set X}
    {C D : Set Y} (hAo : IsOpen A) (hBo : IsOpen B) (hCo : IsOpen C) (hDo : IsOpen D)
    (hX : A ∪ B = univ) (hY : C ∪ D = univ) (hA : IsHomotopyEquivOn f A C)
    (hB : IsHomotopyEquivOn f B D) (hI : IsHomotopyEquivOn f (A ∩ B) (C ∩ D)) :
    ∃ e : X ≃ₕ Y, e.toFun = f := by
  refine exists_homotopyEquiv_of_isOpen_cover (U := fun b : Bool => bif b then A else B)
    (V := fun b : Bool => bif b then C else D) (Bool.forall_bool.2 ⟨hBo, hAo⟩)
    (Bool.forall_bool.2 ⟨hDo, hCo⟩) (by rw [← union_eq_iUnion, hX]) (by rw [← union_eq_iUnion, hY])
    fun J hJ => ?_
  have h : ∀ J : Finset Bool, J.Nonempty → J = {true} ∨ J = {false} ∨ J = {true, false} := by
    decide
  rcases h J hJ with rfl | rfl | rfl
  · simpa using hA
  · simpa using hB
  · rw [Finset.set_biInter_insert, Finset.set_biInter_insert, Finset.set_biInter_singleton,
      Finset.set_biInter_singleton]
    exact hI

/-- **The nerve lemma for finite open covers of normal spaces.** Let the normal space `X` be covered
by finitely many nonempty open sets `U i` such that every nonempty intersection of them is
contractible. Then `X` is homotopy equivalent to the nerve of the cover. -/
theorem nonempty_homotopyEquiv_nerve_of_isOpen_cover {U : ι → Set X} (hne : ∀ i, (U i).Nonempty)
    (hU : ∀ i, IsOpen (U i)) (hcover : ⋃ i, U i = univ)
    (hcontr : ∀ J : Finset ι, J.Nonempty → (⋂ i ∈ J, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ J, U i)) :
    Nonempty (X ≃ₕ (nerve U hne).Realization) := by
  classical
  let F : C(coverCylinder U, (nerve U hne).Realization) :=
    ⟨fun z => realizationMk z.1.2.1 z.1.2.1.support
        (mem_nerve_iff.2 ⟨AbstractSimplicialComplex.support_mem _ z.1.2,
          z.1.1, mem_iInter₂.2 z.2⟩)
        (Realization.nonneg _ _) (Realization.sum_eq_one _ _) subset_rfl,
      continuous_realization_of_finite_faces (Set.toFinite _) fun i =>
        ((continuous_apply i).comp
          (continuous_realization_coe (⊤ : AbstractSimplicialComplex ι))).comp
            (continuous_snd.comp continuous_subtype_val)⟩
  have hF : ∃ e : coverCylinder U ≃ₕ (nerve U hne).Realization, e.toFun = F := by
    refine exists_homotopyEquiv_of_iUnion_eq_univ (A := fun i => coverPiece U {i})
      (C := fun i => maximalCoord (nerve U hne) {i}) (iUnion_coverPiece U) iUnion_maximalCoord
      (fun i => isClosed_coverPiece U {i}) (fun i => isClosed_maximalCoord {i})
      (fun J hJ => ?_) (fun J hJ => ?_) fun J hJ => ?_
    · rw [biInter_coverPiece]
      exact hasHomotopyExtensionProperty_coverPiece U hJ
    · rw [biInter_maximalCoord]
      exact hasHomotopyExtensionProperty_maximalCoord hJ
    · rw [biInter_coverPiece, biInter_maximalCoord]
      have hm : MapsTo F (coverPiece U J) (maximalCoord (nerve U hne) J) := fun _ hz => hz
      obtain ⟨e, -⟩ := isHomotopyEquivOn_coverProj U hJ
      by_cases hJN : J ∈ nerve U hne
      · have := hcontr J hJ (mem_nerve_iff.1 hJN).2
        have : ContractibleSpace (coverPiece U J) := e.contractibleSpace
        have := contractibleSpace_maximalCoord hJN
        exact isHomotopyEquivOn_of_contractibleSpace F hm
      · have h2 : IsEmpty (maximalCoord (nerve U hne) J) :=
          isEmpty_coe_sort.2 (maximalCoord_eq_empty hJ hJN)
        have h1 : IsEmpty (coverPiece U J) := ⟨fun z => h2.false ⟨F z, hm z.2⟩⟩
        exact ⟨(Homeomorph.empty (X := coverPiece U J)
          (Y := maximalCoord (nerve U hne) J)).toHomotopyEquiv, fun x => isEmptyElim x⟩
  obtain ⟨eF, -⟩ := hF
  obtain ⟨e, -⟩ := exists_homotopyEquiv_coverProj hU hcover
  exact ⟨e.symm.trans eF⟩

end Gluing

end Nerve

end TopComb
