module

public import TopComb.TransformationGroups.TwistedBundleNumerable
public import TopComb.TransformationGroups.BorelComparisonNatural
public import TopComb.ClassifyingSpaces.Circle.CircleGysin

/-!
# The vector bundle of a numerable principal space and a representation

Let `G` be a topological group, `P` a numerable principal `G`-space and `V` a finite-dimensional
complex representation of `G`. The orbit space `P ×_G V` is the total space of a complex vector
bundle over `P/G` with a countable partition of unity subordinate to trivializing sets. For the
circle and `V` with scalar multiplication this is `TopComb.CircleNumeration.scalarBundle`.

* `TopComb.PrincipalNumeration`, `TopComb.PrincipalNumeration.nonempty`: a countable invariant
  partition of unity on `P` with equivariant coordinates in `G`;
* `TopComb.PrincipalNumeration.change`: the changes of coordinates;
* `TopComb.PrincipalNumeration.bundle`: the vector bundle over `P/G` with fibre `V`;
* `TopComb.PrincipalNumeration.totalHomeomorph`: the homeomorphism of `(P × V)/G` with the total
  space;
* `TopComb.PrincipalNumeration.isCountablyNumerable_bundle`: the partition of unity.

This is used for the Thom isomorphism in equivariant cohomology, T. tom Dieck, *Transformation
Groups*, de Gruyter 1987, III.(1.10).
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology MulAction TauCeti Bundle Module

namespace TopComb

/-! ### Numerations -/

/-- A **numeration** of a `G`-space `P`: a countable invariant partition of unity, together with an
equivariant map to `G` on the positive set of each of its members. -/
structure PrincipalNumeration (G P : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace P]
    [MulAction G P] where
  /-- The partition of unity on the total space. -/
  rho : PartitionOfUnity ℕ P
  rho_smul : ∀ n (g : G) x, rho n (g • x) = rho n x
  /-- The equivariant coordinate on the positive set of the `n`-th function. -/
  coord : ∀ n, C({x : P // 0 < rho n x}, G)
  coord_smul : ∀ n (g : G) x (hx : 0 < rho n (g • x.val)), coord n ⟨g • x.val, hx⟩ = g * coord n x

namespace PrincipalNumeration

variable {G P : Type} [Group G] [TopologicalSpace G] [TopologicalSpace P] [MulAction G P]

/-- A numerable principal `G`-space has a numeration. -/
theorem nonempty (h : MilnorJoin.IsNumerablePrincipal G P) :
    Nonempty (PrincipalNumeration G P) := by
  obtain ⟨ρ, hi, hs⟩ := MilnorJoin.isNumerablePrincipal_iff.1 h
  choose s he using hs
  exact ⟨⟨ρ, hi, s, he⟩⟩

variable (N : PrincipalNumeration G P)

/-- The orbit projection. -/
abbrev proj (x : P) : orbitRel.Quotient G P := Quotient.mk (orbitRel G P) x

/-- The `n`-th coordinate as a function on the total space, with value `1` outside of its domain. -/
def c (n : ℕ) (x : P) : G := by
  classical exact if h : 0 < N.rho n x then N.coord n ⟨x, h⟩ else 1

/-- On the positive set the extended coordinate is the coordinate. -/
theorem c_of_pos {n : ℕ} {x : P} (h : 0 < N.rho n x) : N.c n x = N.coord n ⟨x, h⟩ := by
  simp only [c, dite_eq_left h]

/-- The coordinates are equivariant on their domain. -/
theorem c_smul {n : ℕ} {x : P} (h : 0 < N.rho n x) (g : G) : N.c n (g • x) = g * N.c n x := by
  have h' : 0 < N.rho n (g • x) := by rwa [N.rho_smul]
  rw [N.c_of_pos h, N.c_of_pos h']
  exact N.coord_smul n g ⟨x, h⟩ h'

/-- The coordinate is continuous on the positive set. -/
theorem continuousOn_c (n : ℕ) : ContinuousOn (N.c n) {x | 0 < N.rho n x} := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (N.coord n).continuous.congr fun x ↦ (N.c_of_pos x.2).symm

/-- The positive sets are open. -/
theorem isOpen_pos (n : ℕ) : IsOpen {x | 0 < N.rho n x} :=
  isOpen_lt continuous_const (N.rho n).continuous

/-- Every point lies in a positive set. -/
theorem exists_pos (x : P) : ∃ n, 0 < N.rho n x := by
  by_contra! h
  have := N.rho.sum_eq_one (mem_univ x)
  rw [finsum_eq_zero_of_forall_eq_zero fun n ↦ le_antisymm (h n) (N.rho.nonneg n x)] at this
  exact zero_ne_one this

/-- The `n`-th function on the orbit space. -/
def weight (n : ℕ) : C(orbitRel.Quotient G P, ℝ) where
  toFun := Quotient.lift (N.rho n) fun _ y ⟨g, hg⟩ ↦ by rw [← hg]; exact N.rho_smul n g y
  continuous_toFun := (N.rho n).continuous.quotient_lift _

/-- The coordinate domain on the orbit space. -/
def base (n : ℕ) : Set (orbitRel.Quotient G P) := {b | 0 < N.weight n b}

/-- The charts of the orbit space are open. -/
theorem isOpen_base (n : ℕ) : IsOpen (N.base n) :=
  isOpen_lt continuous_const (N.weight n).continuous

/-- The charts cover the orbit space. -/
theorem exists_mem_base (b : orbitRel.Quotient G P) : ∃ n, b ∈ N.base n :=
  Quotient.inductionOn b N.exists_pos

/-- The partition of unity on the orbit space. -/
def partition [ContinuousConstSMul G P] : PartitionOfUnity ℕ (orbitRel.Quotient G P) where
  toFun := N.weight
  locallyFinite' b := by
    induction b using Quotient.inductionOn with | _ x
    obtain ⟨U, hU, hfin⟩ := N.rho.locallyFinite x
    refine ⟨proj '' U, isOpenQuotientMap_quotientMk.isOpenMap.image_mem_nhds hU, hfin.subset ?_⟩
    rintro n ⟨_, hb, y, hy, rfl⟩
    exact ⟨y, hb, hy⟩
  nonneg' n b := Quotient.inductionOn b fun x ↦ N.rho.nonneg n x
  sum_eq_one' b _ := Quotient.inductionOn b fun x ↦ N.rho.sum_eq_one (mem_univ x)
  sum_le_one' b := Quotient.inductionOn b fun x ↦ N.rho.sum_le_one x

/-- The change of coordinates `c_j⁻¹ c_i` on the orbit space. -/
def change (i j : ℕ) (b : orbitRel.Quotient G P) : G := (N.c j b.out)⁻¹ * N.c i b.out

/-- The change of coordinates can be computed at every point of the orbit. -/
theorem change_proj {i j : ℕ} {x : P} (hi : 0 < N.rho i x) (hj : 0 < N.rho j x) :
    N.change i j (proj x) = (N.c j x)⁻¹ * N.c i x := by
  obtain ⟨g, hg⟩ : ∃ g : G, g • x = (proj x : orbitRel.Quotient G P).out :=
    Quotient.mk_out (s := orbitRel G P) x
  rw [change, ← hg, N.c_smul hi, N.c_smul hj, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

variable [IsTopologicalGroup G]

/-- The changes of coordinates are continuous. -/
theorem continuousOn_change (i j : ℕ) : ContinuousOn (N.change i j) (N.base i ∩ N.base j) := by
  refine (isQuotientMap_quotient_mk'.continuousOn_isOpen_iff
    ((N.isOpen_base i).inter (N.isOpen_base j))).2 ?_
  have h : ContinuousOn (fun x ↦ (N.c j x)⁻¹ * N.c i x)
      ({x | 0 < N.rho i x} ∩ {x | 0 < N.rho j x}) :=
    ((N.continuousOn_c j).mono inter_subset_right).inv.mul
      ((N.continuousOn_c i).mono inter_subset_left)
  exact h.congr fun x hx ↦ N.change_proj hx.1 hx.2

/-! ### The vector bundle -/

variable (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [DistribMulAction G V] [SMulCommClass G ℂ V] [ContinuousSMul G V]

omit [IsTopologicalGroup G] in
/-- The operators of a complex representation depend continuously on the group element. -/
theorem continuous_repOperator : Continuous fun g : G ↦
    LinearMap.toContinuousLinearMap (DistribSMul.toLinearMap ℂ V g) :=
  continuous_clm_apply.2 fun v ↦ (continuous_id.smul continuous_const :
    Continuous fun g : G ↦ g • v)

/-- **The vector bundle** over `P/G` with fibre `V` whose transition functions are the operators of
the changes of coordinates. -/
def bundle : VectorBundleCore ℂ (orbitRel.Quotient G P) V ℕ where
  baseSet := N.base
  isOpen_baseSet := N.isOpen_base
  indexAt b := (N.exists_mem_base b).choose
  mem_baseSet_at b := (N.exists_mem_base b).choose_spec
  coordChange i j b := LinearMap.toContinuousLinearMap
    (DistribSMul.toLinearMap ℂ V (N.change i j b))
  coordChange_self i b _ z := by
    change ((N.c i b.out)⁻¹ * N.c i b.out) • z = z
    rw [inv_mul_cancel, one_smul]
  continuousOn_coordChange i j :=
    (continuous_repOperator V).comp_continuousOn (N.continuousOn_change i j)
  coordChange_comp i j k b _ z := by
    change ((N.c k b.out)⁻¹ * N.c j b.out) • ((N.c j b.out)⁻¹ * N.c i b.out) • z =
      ((N.c k b.out)⁻¹ * N.c i b.out) • z
    rw [smul_smul, mul_assoc, mul_inv_cancel_left]

variable {V}

/-- The map `P × V → P ×_G V` onto the total space of the bundle: the vector over `[x]` with
coordinate `c_i(x)⁻¹ z`. -/
def toTotal (y : P × V) : TotalSpace V (N.bundle V).Fiber :=
  ⟨proj y.1, (N.c ((N.bundle V).indexAt (proj y.1)) y.1)⁻¹ • y.2⟩

/-- The map to the total space in the `i`-th trivialization. -/
theorem localTriv_toTotal {i : ℕ} (y : P × V) (hi : 0 < N.rho i y.1) :
    (N.bundle V).localTriv i (N.toTotal y) = (proj y.1, (N.c i y.1)⁻¹ • y.2) := by
  refine Prod.ext rfl ?_
  have h : 0 < N.rho ((N.bundle V).indexAt (proj y.1)) y.1 := (N.bundle V).mem_baseSet_at (proj y.1)
  change N.change ((N.bundle V).indexAt (proj y.1)) i (proj y.1) •
    ((N.c ((N.bundle V).indexAt (proj y.1)) y.1)⁻¹ • y.2) = (N.c i y.1)⁻¹ • y.2
  rw [smul_smul, N.change_proj h hi, mul_inv_cancel_right]

/-- The map to the total space is constant on orbits. -/
theorem toTotal_smul (g : G) (y : P × V) : N.toTotal (g • y) = N.toTotal y := by
  obtain ⟨i, hi⟩ := N.exists_pos y.1
  have hi' : 0 < N.rho i (g • y).1 := by rwa [Prod.smul_fst, N.rho_smul]
  refine ((N.bundle V).localTriv i).injOn hi' hi ?_
  refine (N.localTriv_toTotal _ hi').trans (Eq.trans ?_ (N.localTriv_toTotal _ hi).symm)
  refine Prod.ext (Quotient.sound ⟨g, rfl⟩) ?_
  change (N.c i (g • y.1))⁻¹ • (g • y.2) = _
  rw [smul_smul, N.c_smul hi, mul_inv_rev, inv_mul_cancel_right]

/-- Two points have the same image in the total space exactly if they lie in one orbit. -/
theorem toTotal_eq_iff {y z : P × V} : N.toTotal y = N.toTotal z ↔ ∃ g : G, g • z = y := by
  refine ⟨fun h ↦ ?_, fun ⟨g, hg⟩ ↦ by rw [← hg, N.toTotal_smul]⟩
  obtain ⟨g, hg⟩ : ∃ g : G, g • z.1 = y.1 :=
    Quotient.exact (s := orbitRel G P) (congrArg TotalSpace.proj h)
  refine ⟨g, Prod.ext hg ?_⟩
  obtain ⟨i, hi⟩ := N.exists_pos y.1
  have hi' : 0 < N.rho i (g • z).1 := by rwa [Prod.smul_fst, hg]
  have h' := congrArg (fun v ↦ ((N.bundle V).localTriv i v).2) ((N.toTotal_smul g z).trans h.symm)
  rw [congrArg Prod.snd (N.localTriv_toTotal _ hi'), congrArg Prod.snd (N.localTriv_toTotal _ hi),
    show (g • z).1 = y.1 from hg] at h'
  exact smul_left_cancel _ h'

/-- The map to the total space is onto. -/
theorem toTotal_surjective : Function.Surjective (N.toTotal (V := V)) := by
  rintro ⟨b, z⟩
  induction b using Quotient.inductionOn with | _ x
  let w : G := N.c ((N.bundle V).indexAt (proj x)) x
  let z' : V := z
  refine ⟨(x, w • z'), congrArg (TotalSpace.mk (proj x)) ?_⟩
  change w⁻¹ • (w • z') = z'
  rw [inv_smul_smul]

/-- The map to the total space is continuous. -/
theorem continuous_toTotal : Continuous (N.toTotal (V := V)) := by
  refine continuous_iff_continuousAt.2 fun y ↦ ?_
  obtain ⟨i, hi⟩ := N.exists_pos y.1
  let D : Set (P × V) := {y | 0 < N.rho i y.1}
  have hD : IsOpen D := (N.isOpen_pos i).preimage continuous_fst
  let f : P × V → orbitRel.Quotient G P × V := fun y ↦ (proj y.1, (N.c i y.1)⁻¹ • y.2)
  have hf : ContinuousOn f D :=
    (continuous_quotient_mk'.comp continuous_fst).continuousOn.prodMk
      (((N.continuousOn_c i).comp continuousOn_fst fun _ h ↦ h).inv.smul continuousOn_snd)
  have h : ContinuousOn (N.toTotal (V := V)) D := by
    refine (((N.bundle V).localTriv i).toOpenPartialHomeomorph.continuousOn_symm.comp hf
      fun y hy ↦ ((N.bundle V).mem_localTriv_target i _).2 hy).congr fun y hy ↦ ?_
    refine (((N.bundle V).localTriv i).toOpenPartialHomeomorph.left_inv
      (x := N.toTotal y) hy).symm.trans (congrArg _ (N.localTriv_toTotal y hy))
  exact h.continuousAt (hD.mem_nhds hi)

variable [ContinuousSMul G P]

/-- The map `P × V → P ×_G V` is open. -/
theorem isOpenMap_toTotal : IsOpenMap (N.toTotal (V := V)) := by
  intro W hW
  let T := (N.bundle V).localTriv
  let D (i : ℕ) : Set (P × V) := {y | 0 < N.rho i y.1}
  let f (i : ℕ) (y : P × V) : orbitRel.Quotient G P × V := (proj y.1, (N.c i y.1)⁻¹ • y.2)
  have hf (i : ℕ) : IsOpen (f i '' (W ∩ D i)) := by
    let E : Set P := {x | 0 < N.rho i x}
    let a : E × V → P × V := fun z ↦ (z.1.1, N.c i z.1 • z.2)
    have ha : Continuous a := (continuous_subtype_val.comp continuous_fst).prodMk
      (((continuousOn_iff_continuous_domRestrict.1 (N.continuousOn_c i)).comp
        continuous_fst).smul continuous_snd)
    have ho : IsOpenMap (Prod.map (fun x : E ↦ (proj x.1 : orbitRel.Quotient G P)) (id : V → V)) :=
      (isOpenQuotientMap_quotientMk.isOpenMap.comp (N.isOpen_pos i).isOpenMap_subtype_val).prodMap
        .id
    convert ho _ (hW.preimage ha) using 1
    ext ⟨b, z⟩
    constructor
    · rintro ⟨⟨x, w⟩, ⟨hx, hi⟩, hxz⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hxz
      refine ⟨(⟨x, hi⟩, _), ?_, rfl⟩
      change (x, N.c i x • ((N.c i x)⁻¹ • w)) ∈ W
      rwa [smul_inv_smul]
    · rintro ⟨⟨⟨x, hi⟩, w⟩, hw, hxz⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hxz
      exact ⟨_, ⟨hw, hi⟩, Prod.ext rfl (inv_smul_smul _ _)⟩
  have hu : N.toTotal '' W = ⋃ i, (T i).source ∩ T i ⁻¹' (f i '' (W ∩ D i)) := by
    ext v
    simp only [mem_iUnion]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i, hi⟩ := N.exists_pos y.1
      exact ⟨i, hi, y, ⟨hy, hi⟩, (N.localTriv_toTotal y hi).symm⟩
    · rintro ⟨i, hv, y, ⟨hy, hi⟩, hyv⟩
      exact ⟨y, hy, (T i).injOn hi hv ((N.localTriv_toTotal y hi).trans hyv)⟩
  rw [hu]
  exact isOpen_iUnion fun i ↦
    (T i).toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage (T i).open_source (hf i)

variable (V) in
/-- **The total space** of the bundle is `(P × V)/G`. -/
def totalHomeomorph : orbitRel.Quotient G (P × V) ≃ₜ TotalSpace V (N.bundle V).Fiber :=
  (Equiv.ofBijective
    (Quotient.lift N.toTotal fun _ _ h ↦ by
      obtain ⟨g, hg⟩ := h
      exact N.toTotal_eq_iff.2 ⟨g, hg⟩)
    ⟨fun a b ↦ Quotient.inductionOn₂ a b fun y z h ↦ by
      obtain ⟨g, hg⟩ := N.toTotal_eq_iff.1 h
      exact Quotient.sound ⟨g, hg⟩,
      fun v ↦ by
        obtain ⟨y, hy⟩ := N.toTotal_surjective v
        exact ⟨Quotient.mk _ y, hy⟩⟩).toHomeomorphOfContinuousOpen
    (N.continuous_toTotal.quotient_lift _)
    (IsOpenMap.of_comp (f := Quotient.mk (orbitRel G (P × V)))
      continuous_quotient_mk' Quotient.mk_surjective N.isOpenMap_toTotal)

/-- The homeomorphism onto the total space on the class of a point. -/
@[simp] theorem totalHomeomorph_mk (y : P × V) :
    N.totalHomeomorph V (Quotient.mk _ y) = N.toTotal y := rfl

omit [ContinuousSMul G P] in
/-- The image of `(x, z)` is a nonzero vector exactly if `z ≠ 0`. -/
theorem toTotal_mem_zeroSectionCompl (y : P × V) :
    N.toTotal y ∈ zeroSectionCompl V (N.bundle V).Fiber ↔ y.2 ≠ 0 :=
  mem_zeroSectionCompl.trans (not_congr (smul_eq_zero_iff_eq (β := V) _))

variable (V) in
/-- The bundle has a countable partition of unity subordinate to trivializing sets. -/
theorem isCountablyNumerable_bundle : IsCountablyNumerable V (N.bundle V).Fiber :=
  ⟨N.partition, fun i ↦ ⟨(N.bundle V).localTriv i,
    Trivialization.isLinear_restrictScalars ℝ ℂ _, fun _ h ↦ h⟩⟩

end PrincipalNumeration

end TopComb
