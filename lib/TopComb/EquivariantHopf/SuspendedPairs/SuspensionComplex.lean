module

public import TopComb.AdditiveInvariant.PointedClasses.AdjunctionComplex
public import TopComb.EquivariantHopf.SuspensionMaps.Degrees
public import TopComb.GCW.HopfTheorem.Classification

/-!
# The suspensions of a `G`-complex as `G`-complexes

T. tom Dieck, *Transformation Groups*, p. 129. Let `X` be a `G`-complex.

* `TopComb.GUSuspension.complex`: the unreduced suspension `σX` is a relative `G`-complex over its
  base point. Its cells are the other pole and the products of the cells of `X` with the open
  interval.
* `TopComb.iteratedSuspensionComplex`: the iterated suspension `Σⁿ(σX)` is a relative `G`-complex
  over its base point.
* `TopComb.stabilizer_subset_iteratedSuspension`: if the points of `X` with isotropy groups in a set
  `𝔖` lie in the skeleton `X_{m-1}`, then the points of `Σⁿ(σX)` with isotropy groups in `𝔖` lie in
  the skeleton of dimension `m + n`.
* `TopComb.isotropyTypes_iteratedSuspension`: the isotropy groups of `Σⁿ(σX)` are those of `X` and
  the group `G`.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

namespace TopComb

variable {G : Type} [Group G]

namespace SuspensionPole

variable [TopologicalSpace G]

/-- The two poles as a relative complex over the pole of height `0`. The other pole is a
`0`-cell. -/
def complex : RelGCWComplex.{0, 0} G (univ : Set SuspensionPole) {⟨false⟩} where
  skeletonLT n := if n = 0 then {⟨false⟩} else univ
  skeletonLT_zero := ite_eq_left rfl
  isGCellAttachment n := by
    rcases n with _ | n
    · have h1 : IsClosed ({⟨false⟩} : Set SuspensionPole) := isClosed_discrete _
      exact ⟨{
        ι := PUnit
        isotropy _ := ⊤
        isClosed_isotropy _ := isClosed_univ
        charMap _ := ContinuousMap.const _ ⟨true⟩
        smul_charMap _ _ _ _ := rfl
        subset := subset_univ _
        smul_mem_base _ _ h := h
        smul_charMap_mem _ _ _ := trivial
        charMap_mem_base _ x hx := absurd hx (by simp [CubeDisk.norm_eq_zero x])
        charMap_notMem_base _ _ _ h := Bool.noConfusion (congrArg SuspensionPole.top h)
        injective _ _ _ := ⟨rfl, Subsingleton.elim _ _, Subgroup.mem_top _⟩
        exists_eq y _ hy := ⟨PUnit.unit, 1, CubeDisk.center 0, by simp, by
          obtain ⟨b⟩ := y
          cases b
          · exact absurd rfl hy
          · rfl⟩
        isClosed_of _ _ _ _ := isClosed_discrete _ }⟩
    · exact ⟨{
        ι := PEmpty
        isotropy := PEmpty.elim
        isClosed_isotropy := nofun
        charMap := PEmpty.elim
        smul_charMap := nofun
        subset := subset_rfl
        smul_mem_base _ _ _ := trivial
        smul_charMap_mem := nofun
        charMap_mem_base := nofun
        charMap_notMem_base := nofun
        injective := fun {j} ↦ nomatch j
        exists_eq _ _ hy := absurd trivial hy
        isClosed_of _ _ _ _ := isClosed_discrete _ }⟩
  isClosed_base := isClosed_discrete _
  iUnion_skeletonLT := eq_univ_of_forall fun _ ↦ mem_iUnion.2 ⟨1, trivial⟩
  isClosed_of_inter _ _ _ := isClosed_discrete _

end SuspensionPole

/-! ### The unreduced suspension -/

namespace GUSuspension

variable {X : Type} [TopologicalSpace X]

theorem continuous_suspensionEndsMap : Continuous (suspensionEndsMap X) := by
  classical
  let c : suspensionEnds X → ({0, 1} : Set I) := fun p ↦ ⟨(GCyl.homeomorphProd p.1).1, p.2⟩
  have hc : Continuous c := Continuous.subtype_mk
    (continuous_fst.comp (GCyl.homeomorphProd.continuous.comp continuous_subtype_val)) _
  have : DiscreteTopology ({0, 1} : Set I) := (toFinite _).isDiscrete.to_subtype
  exact (continuous_of_discreteTopology
    (f := fun t : ({0, 1} : Set I) ↦ (⟨decide (t.1 = 1)⟩ : SuspensionPole))).comp hc

/-- The unreduced suspension of a Hausdorff space is a Hausdorff space. -/
instance [T2Space X] : T2Space (GUSuspension X) := by
  refine ⟨fun z w hzw ↦ ?_⟩
  by_cases h : height z = height w
  · have hz : z ∈ cylinderPart X := by
      constructor
      · intro h0
        exact hzw ((height_eq_zero_iff.1 h0).trans (height_eq_zero_iff.1 (h ▸ h0)).symm)
      · intro h1
        exact hzw ((height_eq_one_iff.1 h1).trans (height_eq_one_iff.1 (h ▸ h1)).symm)
    have hw : w ∈ cylinderPart X := by
      rw [mem_ofPred_eq, ← h]
      exact hz
    have hc : coordinate X ⟨z, hz⟩ ≠ coordinate X ⟨w, hw⟩ := fun hc ↦ hzw
      ((mk_coordinate ⟨z, hz⟩).symm.trans (((congrArg (mk _) hc).trans
        (congrArg (mk · _) h)).trans (mk_coordinate ⟨w, hw⟩)))
    have ho : IsOpen (cylinderPart X) :=
      (isOpen_ne_fun height.continuous continuous_const).inter
        (isOpen_ne_fun height.continuous continuous_const)
    obtain ⟨U, V, hU, hV, hzU, hwV, hd⟩ := t2_separation hc
    refine ⟨_, _, ho.isOpenMap_subtype_val _ (hU.preimage (coordinate X).continuous),
      ho.isOpenMap_subtype_val _ (hV.preimage (coordinate X).continuous),
      ⟨_, hzU, rfl⟩, ⟨_, hwV, rfl⟩, disjoint_left.2 ?_⟩
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    rw [Subtype.ext hab] at hb
    exact hd.le_bot ⟨ha, hb⟩
  · obtain ⟨U, V, hU, hV, hzU, hwV, hd⟩ := t2_separation h
    exact ⟨_, _, hU.preimage height.continuous, hV.preimage height.continuous, hzU, hwV,
      hd.preimage _⟩

variable [TopologicalSpace G] [MulAction G X] [ContinuousSMul G X]
  (K : RelGCWComplex.{0, 0} G (univ : Set X) ∅)

omit [TopologicalSpace X] in
theorem cylBase_eq_suspensionEnds :
    RelGCWComplex.cylBase (C := (univ : Set X)) (D := ∅) = suspensionEnds X := by
  ext p
  exact ⟨fun h ↦ h.elim And.left False.elim, fun h ↦ .inl ⟨h, trivial⟩⟩

/-- The cylinder of `X` as a relative complex over `{0, 1} × X`. -/
def cylinderComplex : RelGCWComplex.{0, 0} G (univ : Set (GCyl X)) (suspensionEnds X) where
  skeletonLT := K.cylinder.skeletonLT
  skeletonLT_zero := cylBase_eq_suspensionEnds
  isGCellAttachment := K.cylinder.isGCellAttachment
  isClosed_base := isClosed_suspensionEnds
  iUnion_skeletonLT := K.cylinder.iUnion_skeletonLT
  isClosed_of_inter := K.cylinder.isClosed_of_inter

/-- **The unreduced suspension of a `G`-complex** is a relative `G`-complex over its base point
(tom Dieck, p. 129). -/
def complex : RelGCWComplex.{0, 0} G (univ : Set (GUSuspension X)) {pole X false} :=
  let K' : RelGCWComplex.{0, 0} G (univ : Set (GUSuspension X)) _ :=
    AdjunctionSpace.relGCWComplex (KB := cylinderComplex K) (KY := SuspensionPole.complex)
      (isEquivariantGluing_suspension G X) continuous_suspensionEndsMap (cylinderComplex K).cells
      fun n j x hx _ ↦ by
        rcases n with _ | n
        · simp [CubeDisk.norm_eq_zero x] at hx
        · exact trivial
  { skeletonLT := K'.skeletonLT
    skeletonLT_zero := K'.skeletonLT_zero.trans image_singleton
    isGCellAttachment := K'.isGCellAttachment
    isClosed_base := image_singleton (f := AdjunctionSpace.inr) ▸ K'.isClosed_base
    iUnion_skeletonLT := K'.iUnion_skeletonLT
    isClosed_of_inter := K'.isClosed_of_inter }

theorem pole_mem_complex (b : Bool) (m : ℕ) : pole X b ∈ (complex K).skeletonLT (m + 1) :=
  .inl ⟨⟨b⟩, trivial, rfl⟩

/-- The product of a cell of `X` with `I` lies in the skeleton of the next dimension. -/
theorem mk_mem_complex {m : ℕ} {x : X} (hx : x ∈ K.skeletonLT m) (t : I) :
    mk t x ∈ (complex K).skeletonLT (m + 1) := by
  by_cases h : t = 0 ∨ t = 1
  · rcases h with rfl | rfl
    · rw [mk_zero]
      exact pole_mem_complex K _ _
    · rw [mk_one]
      exact pole_mem_complex K _ _
  · exact .inr ⟨(t, x), ⟨.inr hx, h⟩, rfl⟩

omit [TopologicalSpace X] [TopologicalSpace G] [ContinuousSMul G X] in
theorem stabilizer_mk {t : I} (h0 : t ≠ 0) (h1 : t ≠ 1) (x : X) :
    MulAction.stabilizer G (mk t x) = MulAction.stabilizer G x := by
  ext g
  exact (mk_eq_mk_iff h0 h1).trans (and_iff_right rfl)

omit [TopologicalSpace X] [TopologicalSpace G] [ContinuousSMul G X] in
theorem stabilizer_pole (b : Bool) : MulAction.stabilizer G (pole X b) = ⊤ :=
  eq_top_iff.2 fun g _ ↦ smul_pole g b

/-- The dimension of the part of `σX` with prescribed isotropy groups. -/
theorem stabilizer_subset_complex {𝔖 : Set (Subgroup G)} {m : ℕ}
    (h : {x : X | MulAction.stabilizer G x ∈ 𝔖} ⊆ K.skeletonLT m) :
    {z : GUSuspension X | MulAction.stabilizer G z ∈ 𝔖} ⊆ (complex K).skeletonLT (m + 1) := by
  intro z hz
  rcases mk_or_pole z with ⟨t, x, rfl⟩ | ⟨b, rfl⟩
  · by_cases h0 : t = 0
    · rw [h0, mk_zero]
      exact pole_mem_complex K _ _
    by_cases h1 : t = 1
    · rw [h1, mk_one]
      exact pole_mem_complex K _ _
    · refine mk_mem_complex K (h ?_) t
      rwa [mem_ofPred_eq, stabilizer_mk h0 h1] at hz
  · exact pole_mem_complex K _ _

omit [TopologicalSpace X] [TopologicalSpace G] [ContinuousSMul G X] in
/-- The isotropy groups of `σX` are those of `X` and the group `G`. -/
theorem isotropyTypes_eq : isotropyTypes G (GUSuspension X) = insert ⊤ (isotropyTypes G X) := by
  ext H
  constructor
  · rintro ⟨z, rfl⟩
    rcases mk_or_pole z with ⟨t, x, rfl⟩ | ⟨b, rfl⟩
    · by_cases h0 : t = 0
      · exact .inl (by rw [h0, mk_zero, stabilizer_pole])
      by_cases h1 : t = 1
      · exact .inl (by rw [h1, mk_one, stabilizer_pole])
      · exact .inr ⟨x, (stabilizer_mk h0 h1 x).symm⟩
    · exact .inl (stabilizer_pole b)
  · rintro (rfl | ⟨x, rfl⟩)
    · exact ⟨pole X false, stabilizer_pole _⟩
    · refine ⟨mk middlePoint x, stabilizer_mk (fun h ↦ ?_) (fun h ↦ ?_) x⟩
      all_goals
        have h' : (1 : ℝ) / 2 = _ := congrArg Subtype.val h
        norm_num at h'

end GUSuspension

/-! ### The reduced suspension -/

namespace GSuspension

variable {A : Type} [TopologicalSpace A] [MulAction G A] {a₀ : A} (ha : ∀ g : G, g • a₀ = a₀)

section Isotropy

omit [TopologicalSpace A]

theorem stabilizer_pt : MulAction.stabilizer G (pt ha) = ⊤ :=
  eq_top_iff.2 fun g _ ↦ smul_pt ha g

end Isotropy

theorem stabilizer_q {t : I} {a : A} (h : q ha t a ≠ pt ha) :
    MulAction.stabilizer G (q ha t a) = MulAction.stabilizer G a := by
  ext g
  refine ⟨fun hg ↦ ?_, fun hg ↦ congrArg (q ha t) hg⟩
  exact (congrArg Prod.snd (q_injOn ha (p := (t, a)) (p' := (t, g • a)) (Eq.symm hg) h)).symm

variable [TopologicalSpace G] [ContinuousSMul G A]
  (K : RelGCWComplex.{0, 0} G (univ : Set A) {a₀})

theorem pt_mem_relComplex (m : ℕ) : pt ha ∈ (relComplex ha K).skeletonLT m := .inr rfl

theorem q_mem_relComplex {m : ℕ} {a : A} (h : a ∈ K.skeletonLT m) (t : I) :
    q ha t a ∈ (relComplex ha K).skeletonLT (m + 1) :=
  .inl ⟨(t, a), .inr h, rfl⟩

/-- The dimension of the part of `ΣA` with prescribed isotropy groups. -/
theorem stabilizer_subset_relComplex {𝔖 : Set (Subgroup G)} {m : ℕ}
    (h : {a : A | MulAction.stabilizer G a ∈ 𝔖} ⊆ K.skeletonLT m) :
    {z : GSuspension ha | MulAction.stabilizer G z ∈ 𝔖} ⊆
      (relComplex ha K).skeletonLT (m + 1) := by
  intro z hz
  obtain ⟨t, a, rfl⟩ := exists_q ha z
  by_cases h0 : q ha t a = pt ha
  · rw [h0]
    exact pt_mem_relComplex ha K _
  · refine q_mem_relComplex ha K (h ?_) t
    rwa [mem_ofPred_eq, stabilizer_q ha h0] at hz

omit [TopologicalSpace G] [ContinuousSMul G A] in
/-- The isotropy groups of `ΣA` are those of `A`. -/
theorem isotropyTypes_eq : isotropyTypes G (GSuspension ha) = isotropyTypes G A := by
  have h0 : MulAction.stabilizer G a₀ = ⊤ := eq_top_iff.2 fun g _ ↦ ha g
  ext H
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨t, a, rfl⟩ := exists_q ha z
    by_cases h : q ha t a = pt ha
    · exact ⟨a₀, by rw [h, h0, stabilizer_pt]⟩
    · exact ⟨a, (stabilizer_q ha h).symm⟩
  · rintro ⟨a, rfl⟩
    by_cases h : a = a₀
    · exact ⟨pt ha, by rw [h, h0, stabilizer_pt]⟩
    · refine ⟨q ha GUSuspension.middlePoint a, stabilizer_q ha fun h' ↦ ?_⟩
      rcases (q_eq_pt_iff ha).1 h' with (h' | h') | h'
      · have h' : (1 : ℝ) / 2 = _ := congrArg Subtype.val h'
        norm_num at h'
      · have h' : (1 : ℝ) / 2 = _ := congrArg Subtype.val h'
        norm_num at h'
      · exact h h'

end GSuspension

/-! ### The iterated suspension -/

section Iterated

variable [TopologicalSpace G] [LocallyCompactSpace G] {X : Type} [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] (K : RelGCWComplex.{0, 0} G (univ : Set X) ∅)

/-- **The iterated suspension** `Σⁿ(σX)` of a `G`-complex `X` is a relative `G`-complex over its
base point (tom Dieck, p. 129). -/
def iteratedSuspensionComplex : ∀ n, RelGCWComplex.{0, 0} G
    (univ : Set (iteratedSuspension G X n).carrier) {(iteratedSuspension G X n).base}
  | 0 => GUSuspension.complex K
  | n + 1 => GSuspension.relComplex (iteratedSuspension G X n).smul_base
      (iteratedSuspensionComplex n)

/-- If the points of `X` with isotropy groups in `𝔖` lie in `X_{m-1}`, then the points of `Σⁿ(σX)`
with isotropy groups in `𝔖` lie in the skeleton of dimension `m + n`. -/
theorem stabilizer_subset_iteratedSuspension {𝔖 : Set (Subgroup G)} {m : ℕ}
    (h : {x : X | MulAction.stabilizer G x ∈ 𝔖} ⊆ K.skeletonLT m) : ∀ n,
    {z : (iteratedSuspension G X n).carrier | MulAction.stabilizer G z ∈ 𝔖} ⊆
      (iteratedSuspensionComplex K n).skeletonLT (m + n + 1)
  | 0 => GUSuspension.stabilizer_subset_complex K h
  | n + 1 => GSuspension.stabilizer_subset_relComplex _ _
      (stabilizer_subset_iteratedSuspension h n)

variable (G X) in
/-- **The isotropy groups of `Σⁿ(σX)`** are those of `X` and the group `G` (tom Dieck, p. 129). -/
theorem isotropyTypes_iteratedSuspension : ∀ n,
    isotropyTypes G (iteratedSuspension G X n).carrier = insert ⊤ (isotropyTypes G X)
  | 0 => GUSuspension.isotropyTypes_eq
  | n + 1 => (GSuspension.isotropyTypes_eq (iteratedSuspension G X n).smul_base).trans
      (isotropyTypes_iteratedSuspension n)

variable (G X) in
theorem t2Space_iteratedSuspension [T2Space X] : ∀ n, T2Space (iteratedSuspension G X n).carrier
  | 0 => inferInstanceAs (T2Space (GUSuspension X))
  | n + 1 =>
    have := t2Space_iteratedSuspension n
    inferInstanceAs (T2Space (GSuspension (iteratedSuspension G X n).smul_base))

end Iterated

end TopComb
