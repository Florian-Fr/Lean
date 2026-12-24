module

public import TopComb.TransformationGroups.PrincipalOrbit
public import TopComb.TransformationGroups.LocallySmoothDifferentiable
public import TopComb.TransformationGroups.LieRank
public import TopComb.TransformationGroups.MaximalTori

/-!
# The principal orbit type of the conjugation action

A compact connected Lie group `G` acts on itself by conjugation. The isotropy group of `x` is the
centralizer of `x`. We show that the principal isotropy groups are the maximal tori, so the
principal orbit type is `G/T` for a maximal torus `T`, and that the elements whose centralizer is a
maximal torus form an open dense subset of `G` with connected orbit space
(T. tom Dieck, *Transformation Groups*, Exercise I.(5.18) 7, p. 45).

* `ConjugationSpace G`: the space `G` with the action by conjugation;
* `stabilizer_conjugationSpace`: the isotropy groups are the centralizers;
* `isPrincipalIsotropy_conjugationSpace_iff`: the principal isotropy groups are the maximal tori;
* `isOpen_dense_pointsOfType_conjugationSpace`: the principal orbit bundle.
-/

@[expose] public section

open Set Topology MulAction Manifold TauCeti TauCeti.Lie Function

open scoped ContDiff Manifold

namespace TopComb

/-- The space `G` with the action of `G` by conjugation. -/
def ConjugationSpace (G : Type*) : Type _ := G

namespace ConjugationSpace

variable {G : Type*}

/-- The point of the `G`-space `G` given by an element of `G`. -/
def mk (x : G) : ConjugationSpace G := x

/-- The element of `G` given by a point of the `G`-space `G`. -/
def val (x : ConjugationSpace G) : G := x

/-- The `G`-space `G` has the topology of `G`. -/
instance [TopologicalSpace G] : TopologicalSpace (ConjugationSpace G) :=
  inferInstanceAs (TopologicalSpace G)

/-- The `G`-space `G` has the charts of `G`. -/
instance {HG : Type*} [TopologicalSpace HG] [TopologicalSpace G] [ChartedSpace HG G] :
    ChartedSpace HG (ConjugationSpace G) :=
  inferInstanceAs (ChartedSpace HG G)

/-- The action of a group on itself by conjugation, `g • x = g x g⁻¹`. -/
instance [Group G] : MulAction G (ConjugationSpace G) where
  smul g x := mk (g * x.val * g⁻¹)
  one_smul x := by
    change 1 * x.val * 1⁻¹ = x.val
    group
  mul_smul g h x := by
    change g * h * x.val * (g * h)⁻¹ = g * (h * x.val * h⁻¹) * g⁻¹
    group

@[simp]
theorem val_smul [Group G] (g : G) (x : ConjugationSpace G) :
    (g • x).val = g * x.val * g⁻¹ := rfl

end ConjugationSpace

open ConjugationSpace

/-- For the action by conjugation, the isotropy group of `x` is the centralizer of `x`. -/
theorem stabilizer_conjugationSpace {G : Type*} [Group G] (x : ConjugationSpace G) :
    stabilizer G x = Subgroup.centralizer {x.val} := by
  ext g
  rw [mem_stabilizer_iff, Subgroup.mem_centralizer_singleton_iff]
  change g * x.val * g⁻¹ = x.val ↔ _
  rw [mul_inv_eq_iff_eq_mul]
  exact Iff.rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]

omit [FiniteDimensional ℝ E] in
/-- The action of a Lie group on itself by conjugation is smooth. -/
theorem contMDiffSMul_conjugationSpace : ContMDiffSMul I I ∞ G (ConjugationSpace G) := by
  refine ⟨?_⟩
  change ContMDiff (I.prod I) I ∞ fun p : G × G ↦ p.1 * p.2 * p.1⁻¹
  exact (contMDiff_fst.mul contMDiff_snd).mul contMDiff_fst.inv

variable [CompactSpace G] [ConnectedSpace G]

include I

/-- **The principal orbit type of the conjugation action** (T. tom Dieck, *Transformation Groups*,
Exercise I.(5.18) 7, p. 45). For the action of a compact connected Lie group `G` on itself by
conjugation, the principal isotropy groups are exactly the maximal tori of `G`. -/
theorem isPrincipalIsotropy_conjugationSpace_iff {T : Subgroup G} :
    IsPrincipalIsotropy G (ConjugationSpace G) T ↔ IsMaximalTorus T := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : IsManifold I ∞ (ConjugationSpace G) := inferInstanceAs (IsManifold I ∞ G)
  have : T2Space (ConjugationSpace G) := inferInstanceAs (T2Space G)
  have : ContMDiffSMul I I ∞ G (ConjugationSpace G) := contMDiffSMul_conjugationSpace I
  have : ContinuousSMul G (ConjugationSpace G) := ContMDiffSMul.continuousSMul (I := I) (I' := I) ∞
  -- A maximal torus is a principal isotropy group.
  have key {T : Subgroup G} (hT : IsMaximalTorus T) :
      IsPrincipalIsotropy G (ConjugationSpace G) T := by
    refine ⟨?_, fun x ↦ ?_⟩
    · obtain ⟨t, htT, ht⟩ := hT.isTorus.exists_closedZpowers_eq I
      refine ⟨ConjugationSpace.mk t, ?_⟩
      rw [stabilizer_conjugationSpace]
      refine le_antisymm (fun g hg ↦ ?_) fun g hg ↦ ?_
      · -- The centralizer of `g` is closed and contains `t`, so it contains `T`.
        have h1 : closedZpowers t ≤ Subgroup.centralizer {g} := by
          rw [closedZpowers_def]
          refine Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 ?_)
            (Set.isClosed_centralizer _)
          exact Subgroup.mem_centralizer_singleton_iff.2
            (Subgroup.mem_centralizer_singleton_iff.1 hg).symm
        rw [ht] at h1
        -- So `g` and `T` lie in a common maximal torus, which is `T`.
        obtain ⟨S, hS, hTS, hgS⟩ :=
          TopComb.Lie.IsTorus.exists_isMaximalTorus_le_mem_of_commute I hT.isTorus
          (g := g) fun s hs ↦ (Subgroup.mem_centralizer_singleton_iff.1 (h1 hs)).symm
        exact (hT.eq_of_le hS.isTorus hTS).ge hgS
      · have h1 := hT.isTorus.isMulCommutative
        exact Subgroup.mem_centralizer_singleton_iff.2
          (congrArg Subtype.val (mul_comm' (⟨g, hg⟩ : T) ⟨t, htT⟩))
    · obtain ⟨a, ha⟩ := mem_iUnion.1 ((hT.iUnion_map_conj_eq_univ I).ge (mem_univ x.val))
      refine ⟨a, fun g hg ↦ ?_⟩
      rw [stabilizer_conjugationSpace]
      have h1 := (hT.map_conj a).isTorus.isMulCommutative
      exact Subgroup.mem_centralizer_singleton_iff.2
        (congrArg Subtype.val (mul_comm' (⟨g, hg⟩ : T.map (MulAut.conj a).toMonoidHom) ⟨x.val, ha⟩))
  refine ⟨fun h ↦ ?_, key⟩
  obtain ⟨S, hS⟩ := exists_isMaximalTorus (I := I) (G := G)
  obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 ((key hS).mk_eq h)
  rw [← ha]
  exact hS.map_conj a

/-- **Regular elements.** Let the compact connected Lie group `G` act on itself by conjugation, and
let `T` be a maximal torus. The set `G_(T)` of the elements whose centralizer is conjugate to `T` is
open and dense in `G`, and its orbit space is connected. -/
theorem isOpen_dense_pointsOfType_conjugationSpace [I.Boundaryless] {T : Subgroup G}
    (hT : IsMaximalTorus T) :
    IsOpen (pointsOfType G T : Set (ConjugationSpace G)) ∧
      Dense (pointsOfType G T : Set (ConjugationSpace G)) ∧
      IsConnected (Quotient.mk (orbitRel G (ConjugationSpace G)) '' pointsOfType G T) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : IsManifold I ∞ (ConjugationSpace G) := inferInstanceAs (IsManifold I ∞ G)
  have : T2Space (ConjugationSpace G) := inferInstanceAs (T2Space G)
  have : ContMDiffSMul I I ∞ G (ConjugationSpace G) := contMDiffSMul_conjugationSpace I
  have : ContinuousSMul G (ConjugationSpace G) := ContMDiffSMul.continuousSMul (I := I) (I' := I) ∞
  have : SecondCountableTopology G := by
    have := metrizableSpace_of_isFiniteDimRealLieGroup (isFiniteDimRealLieGroup_of_lieGroup I G)
    let _ := TopologicalSpace.metrizableSpaceMetric G
    infer_instance
  have : SecondCountableTopology (ConjugationSpace G) :=
    inferInstanceAs (SecondCountableTopology G)
  have : ConnectedSpace (ConjugationSpace G) := inferInstanceAs (ConnectedSpace G)
  obtain ⟨H, hH, h1, h2, h3⟩ := exists_isPrincipalIsotropy_of_isLocallySmooth
    (isFiniteDimRealLieGroup_of_lieGroup I G)
    (isLocallySmooth_of_contMDiffSMul I I G (ConjugationSpace G))
  have h4 : (pointsOfType G T : Set (ConjugationSpace G)) = pointsOfType G H := by
    have h5 := ((isPrincipalIsotropy_conjugationSpace_iff I).2 hT).mk_eq hH
    ext x
    change orbitTypeOf G x = _ ↔ orbitTypeOf G x = _
    rw [h5]
  rw [h4]
  exact ⟨h1, h2, h3⟩

end TopComb
