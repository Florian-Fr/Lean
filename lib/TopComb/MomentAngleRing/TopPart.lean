module

public import TopComb.MomentAngleRing.RealTopPart
public import TopComb.PolyhedralProducts.MomentAngle

/-!
# The top part of the cohomology of coordinate complements

The part of the cohomology of the complement of the complex coordinate subspaces for the set of all
coordinates is computed from the real case (`TopComb.MomentAngleRing.RealTopPart`), one coordinate
after the other. The set `ℂ ∖ {0}` is the union of the complements of two opposite rays, which are
contractible, and the intersection is the complement `{Re ≠ 0}` of a line. For a polyhedral product
the Mayer–Vietoris sequence of the corresponding cover, restricted to the top part, consists of
isomorphisms, since the top part vanishes for polyhedral products with a contractible pair.

## Main statements

* `TopComb.MomentAngleRing.SplitCoordinate.splitEquiv`: the isomorphism for one coordinate, for
  polyhedral products of arbitrary spaces.
* `TopComb.MomentAngleRing.realTopEquiv`, `TopComb.MomentAngleRing.complexTopEquiv`: the
  isomorphisms with the reduced cohomology of the polyhedron of `K`.
* `TopComb.MomentAngleRing.augmentedMap_complexTopEquiv`: they are natural for subcomplexes.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory TauCeti TopComb.PolyhedralProducts

namespace TopComb.MomentAngleRing

variable {ι : Type} [DecidableEq ι] {X : ι → Type}

/-! ### One coordinate -/

section Step

variable [∀ i, TopologicalSpace (X i)] {K : PreAbstractSimplicialComplex ι} {a : ∀ i, X i}
  (R : Type) [CommRing R]

/-- If the pair `(X i, A i)` is contractible, then the map that replaces the coordinate `i` by the
base point is homotopic to the identity. -/
theorem homotopic_resetOn_of_contraction {A : ∀ i, Set (X i)} (haA : ∀ i, a i ∈ A i) {i : ι}
    (h : (ContinuousMap.id (X i)).HomotopicWith (.const _ (a i)) fun u => MapsTo u (A i) (A i)) :
    (ContinuousMap.id (polyhedralProduct K A)).Homotopic
      (resetOn (resetClosed_polyhedralProduct K haA) {i}) := by
  obtain ⟨H⟩ := h
  refine ⟨⟨⟨fun p => ⟨Function.update p.2.1 i (H (p.1, p.2.1 i)), ?_⟩, ?_⟩, fun x => ?_,
    fun x => ?_⟩⟩
  · obtain ⟨t, x, σ, hσ, hx⟩ := p
    refine ⟨σ, hσ, fun j hj => ?_⟩
    change Function.update x i (H (t, x i)) j ∈ A j
    rcases eq_or_ne j i with rfl | hne
    · rw [Function.update_self]
      exact H.prop t (hx j hj)
    · rw [Function.update_of_ne hne]
      exact hx j hj
  · exact ((continuous_subtype_val.comp continuous_snd).update i (H.continuous.comp
      (continuous_fst.prodMk ((continuous_apply i).comp
        (continuous_subtype_val.comp continuous_snd))))).subtype_mk _
  · refine Subtype.ext ?_
    change Function.update x.1 i (H (0, x.1 i)) = x.1
    rw [H.apply_zero]
    exact Function.update_eq_self i x.1
  · refine Subtype.ext ?_
    change Function.update x.1 i (H (1, x.1 i)) = Finset.piecewise {i} a x.1
    rw [H.apply_one, Finset.piecewise_singleton]
    rfl

variable [Fintype ι]

/-- If the pair `(X i, A i)` is contractible for one `i`, then the top part vanishes. -/
theorem degreePart_univ_eq_bot {A : ∀ i, Set (X i)} (haA : ∀ i, a i ∈ A i) {i : ι}
    (h : (ContinuousMap.id (X i)).HomotopicWith (.const _ (a i)) fun u => MapsTo u (A i) (A i))
    (n : ℕ) : degreePart R (resetClosed_polyhedralProduct K haA) Finset.univ n = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun z hz => ?_
  have h₁ := mem_degreePart_univ.mp hz i
  rwa [← degPull_homotopic R (homotopic_resetOn_of_contraction haA h), degPull_id] at h₁

variable {AI AU AV AW : ∀ i, Set (X i)} {i : ι}

omit [DecidableEq ι] [∀ i, TopologicalSpace (X i)] [Fintype ι] in
theorem mem_polyhedralProduct_iff_of_eq_off {A B : ∀ i, Set (X i)} (h : ∀ j ≠ i, A j = B j)
    {x : ∀ i, X i} (hx : x i ∈ A i ↔ x i ∈ B i) :
    x ∈ polyhedralProduct K A ↔ x ∈ polyhedralProduct K B := by
  have : ∀ j, x j ∈ A j ↔ x j ∈ B j := fun j => by
    rcases eq_or_ne j i with rfl | hne
    · exact hx
    · rw [h j hne]
  simp only [mem_polyhedralProduct, this]

variable (a AI AU AV AW i) in
/-- **The data for one coordinate.** The set `AW i` is the union and `AI i` the intersection of the
open sets `AU i` and `AV i`, the four families agree for the other indices, and the pairs
`(X i, AU i)` and `(X i, AV i)` are contractible to the base point. -/
structure SplitCoordinate : Prop where
  memI : ∀ j, a j ∈ AI j
  memW : ∀ j, a j ∈ AW j
  isOpenU : ∀ j, IsOpen (AU j)
  isOpenV : ∀ j, IsOpen (AV j)
  eqU : ∀ j ≠ i, AU j = AI j
  eqV : ∀ j ≠ i, AV j = AI j
  eqW : ∀ j ≠ i, AW j = AI j
  inter : AI i = AU i ∩ AV i
  union : AW i = AU i ∪ AV i
  contrU : (ContinuousMap.id (X i)).HomotopicWith (.const _ (a i)) fun u => MapsTo u (AU i) (AU i)
  contrV : (ContinuousMap.id (X i)).HomotopicWith (.const _ (a i)) fun u => MapsTo u (AV i) (AV i)

namespace SplitCoordinate

variable (h : SplitCoordinate a AI AU AV AW i)

omit [DecidableEq ι] [Fintype ι] in
include h in
theorem memU (j : ι) : a j ∈ AU j := by
  rcases eq_or_ne j i with rfl | hne
  · exact (h.inter ▸ h.memI j : a j ∈ AU j ∩ AV j).1
  · rw [h.eqU j hne]; exact h.memI j

omit [DecidableEq ι] [Fintype ι] in
include h in
theorem memV (j : ι) : a j ∈ AV j := by
  rcases eq_or_ne j i with rfl | hne
  · exact (h.inter ▸ h.memI j : a j ∈ AU j ∩ AV j).2
  · rw [h.eqV j hne]; exact h.memI j

omit [DecidableEq ι] [∀ i, TopologicalSpace (X i)] [Fintype ι] in
theorem subset_of_eq_off {A B : ∀ i, Set (X i)} (h : ∀ j ≠ i, A j = B j) (hi : A i ⊆ B i) :
    polyhedralProduct K A ⊆ polyhedralProduct K B :=
  polyhedralProduct_mono le_rfl fun j => by
    rcases eq_or_ne j i with rfl | hne
    · exact hi
    · rw [h j hne]

omit [DecidableEq ι] [Fintype ι] in
include h in
theorem subsetUW : polyhedralProduct K AU ⊆ polyhedralProduct K AW :=
  subset_of_eq_off (fun j hj => (h.eqU j hj).trans (h.eqW j hj).symm)
    (by rw [h.union]; exact subset_union_left)

omit [DecidableEq ι] [Fintype ι] in
include h in
theorem subsetVW : polyhedralProduct K AV ⊆ polyhedralProduct K AW :=
  subset_of_eq_off (fun j hj => (h.eqV j hj).trans (h.eqW j hj).symm)
    (by rw [h.union]; exact subset_union_right)

omit [DecidableEq ι] [Fintype ι] in
include h in
theorem subsetIU : polyhedralProduct K AI ⊆ polyhedralProduct K AU :=
  subset_of_eq_off (fun j hj => (h.eqU j hj).symm) (by rw [h.inter]; exact inter_subset_left)

omit [DecidableEq ι] [Fintype ι] in
include h in
theorem subsetIV : polyhedralProduct K AI ⊆ polyhedralProduct K AV :=
  subset_of_eq_off (fun j hj => (h.eqV j hj).symm) (by rw [h.inter]; exact inter_subset_right)

omit [DecidableEq ι] [Fintype ι] in
include h in
theorem cover : polyhedralProduct K AW ⊆ polyhedralProduct K AU ∪ polyhedralProduct K AV := by
  intro x hx
  by_cases h₁ : x i ∈ AU i
  · exact .inl ((mem_polyhedralProduct_iff_of_eq_off (i := i)
      (fun j hj => (h.eqW j hj).trans (h.eqU j hj).symm)
      (iff_of_true (h.union ▸ .inl h₁) h₁)).mp hx)
  · refine .inr ((mem_polyhedralProduct_iff_of_eq_off (i := i)
      (fun j hj => (h.eqW j hj).trans (h.eqV j hj).symm) ?_).mp hx)
    rw [h.union]
    exact ⟨fun h => h.resolve_left h₁, .inr⟩

omit [DecidableEq ι] [Fintype ι] in
include h in
theorem inter_subset :
    polyhedralProduct K AU ∩ polyhedralProduct K AV ⊆ polyhedralProduct K AI := by
  rintro x ⟨h₁, h₂⟩
  by_cases hx : x i ∈ AU i
  · refine (mem_polyhedralProduct_iff_of_eq_off (i := i) h.eqV ?_).mp h₂
    rw [h.inter]
    exact ⟨fun h' => ⟨hx, h'⟩, fun h' => h'.2⟩
  · refine (mem_polyhedralProduct_iff_of_eq_off (i := i) h.eqU ?_).mp h₁
    rw [h.inter]
    exact iff_of_false hx fun h' => hx h'.1

variable (K) in
omit [DecidableEq ι] in
/-- The connecting map for the coordinate `i`. -/
def splitConnecting (n : ℕ) : CohomologyGroup R (TopCat.of (polyhedralProduct K AI)) n →ₗ[R]
    CohomologyGroup R (TopCat.of (polyhedralProduct K AW)) (n + 1) :=
  connectingMap R (isOpen_polyhedralProduct h.isOpenU) (isOpen_polyhedralProduct h.isOpenV)
    h.subsetUW h.cover h.subsetIU h.subsetIV h.inter_subset n

theorem splitConnecting_resetDeg (n : ℕ) (j : ι)
    (x : CohomologyGroup R (TopCat.of (polyhedralProduct K AI)) n) :
    h.splitConnecting K R n (resetDeg R (resetClosed_polyhedralProduct K h.memI) n j x) =
      resetDeg R (resetClosed_polyhedralProduct K h.memW) (n + 1) j
        (h.splitConnecting K R n x) :=
  connectingMap_degPull R (isOpen_polyhedralProduct h.isOpenU)
    (isOpen_polyhedralProduct h.isOpenV) h.subsetUW h.cover h.subsetIU h.subsetIV h.inter_subset
      (isOpen_polyhedralProduct h.isOpenU) (isOpen_polyhedralProduct h.isOpenV) h.subsetUW h.cover
        h.subsetIU h.subsetIV h.inter_subset
          (resetOn (resetClosed_polyhedralProduct K h.memW) {j})
            (resetOn (resetClosed_polyhedralProduct K h.memI) {j})
              (fun _ hx => (resetClosed_polyhedralProduct K h.memU).piecewise_mem {j} hx)
                (fun _ hx => (resetClosed_polyhedralProduct K h.memV).piecewise_mem {j} hx)
                  (fun _ => rfl) n x

variable (K) in
/-- The connecting map for the coordinate `i` on the top parts. -/
def splitMap (n : ℕ) : degreePart R (resetClosed_polyhedralProduct K h.memI) Finset.univ n →ₗ[R]
    degreePart R (resetClosed_polyhedralProduct K h.memW) Finset.univ (n + 1) :=
  (h.splitConnecting K R n).restrict
    fun _ hx => map_mem_setPart (h.splitConnecting K R n) (h.splitConnecting_resetDeg R n) hx

theorem restrict_eq_zero {n : ℕ} {z : CohomologyGroup R (TopCat.of (polyhedralProduct K AW)) n}
    (hz : z ∈ degreePart R (resetClosed_polyhedralProduct K h.memW) Finset.univ n) :
    degPull R (ContinuousMap.inclusion h.subsetUW) n z = 0 ∧
      degPull R (ContinuousMap.inclusion h.subsetVW) n z = 0 := by
  have h₁ := degPull_mem_degreePart (hQ := resetClosed_polyhedralProduct K h.memU)
    (ContinuousMap.inclusion h.subsetUW) (fun _ => rfl) hz
  have h₂ := degPull_mem_degreePart (hQ := resetClosed_polyhedralProduct K h.memV)
    (ContinuousMap.inclusion h.subsetVW) (fun _ => rfl) hz
  rw [degreePart_univ_eq_bot R h.memU h.contrU n, Submodule.mem_bot] at h₁
  rw [degreePart_univ_eq_bot R h.memV h.contrV n, Submodule.mem_bot] at h₂
  exact ⟨h₁, h₂⟩

theorem bijective_splitMap (n : ℕ) : Function.Bijective (h.splitMap K R n) := by
  have rI := resetClosed_polyhedralProduct K h.memI
  have rU := resetClosed_polyhedralProduct K h.memU
  have rV := resetClosed_polyhedralProduct K h.memV
  have rW := resetClosed_polyhedralProduct K h.memW
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun x hx => Subtype.ext ?_
    have hx' : h.splitConnecting K R n x.1 = 0 := congrArg Subtype.val hx
    obtain ⟨u, v, huv⟩ := (connectingMap_eq_zero_iff R _ _ _ h.subsetVW _ _ _ _ n x.1).mp hx'
    let f := (degPull R (ContinuousMap.inclusion (h.subsetIU (K := K))) n).coprod
      (-degPull R (ContinuousMap.inclusion (h.subsetIV (K := K))) n)
    have hf (p : CohomologyGroup R (TopCat.of (polyhedralProduct K AU)) n ×
        CohomologyGroup R (TopCat.of (polyhedralProduct K AV)) n) : f p =
          degPull R (ContinuousMap.inclusion h.subsetIU) n p.1 -
            degPull R (ContinuousMap.inclusion h.subsetIV) n p.2 := by
      rw [LinearMap.coprod_apply, LinearMap.neg_apply, sub_eq_add_neg]
    have hcU (j : ι) (u : CohomologyGroup R (TopCat.of (polyhedralProduct K AU)) n) :
        degPull R (ContinuousMap.inclusion h.subsetIU) n (resetDeg R rU n j u) =
          resetDeg R rI n j (degPull R (ContinuousMap.inclusion h.subsetIU) n u) :=
      (degPull_comp R (resetOn rU {j}) (ContinuousMap.inclusion h.subsetIU) n u).symm.trans
        (degPull_comp R (ContinuousMap.inclusion h.subsetIU) (resetOn rI {j}) n u)
    have hcV (j : ι) (v : CohomologyGroup R (TopCat.of (polyhedralProduct K AV)) n) :
        degPull R (ContinuousMap.inclusion h.subsetIV) n (resetDeg R rV n j v) =
          resetDeg R rI n j (degPull R (ContinuousMap.inclusion h.subsetIV) n v) :=
      (degPull_comp R (resetOn rV {j}) (ContinuousMap.inclusion h.subsetIV) n v).symm.trans
        (degPull_comp R (ContinuousMap.inclusion h.subsetIV) (resetOn rI {j}) n v)
    obtain ⟨p, hp, hpx⟩ := exists_mem_setPart_eq (J := Finset.univ)
      (e := fun j => (resetDeg R rU n j).prodMap (resetDeg R rV n j)) (e' := resetDeg R rI n)
      (fun j => by rw [LinearMap.prodMap_mul, resetDeg_idem, resetDeg_idem])
      (fun j k => by
        change _ * _ = _ * _
        rw [LinearMap.prodMap_mul, LinearMap.prodMap_mul, (resetDeg_commute R rU n j k).eq,
          (resetDeg_commute R rV n j k).eq])
      (resetDeg_idem R rI n) (resetDeg_commute R rI n) f (fun j p => by
        rw [hf, hf, map_sub, ← hcU, ← hcV]
        rfl) (u, v) (by rw [hf, ← huv]; exact x.2)
    have hp₁ : p.1 = 0 := by
      have : p.1 ∈ degreePart R rU Finset.univ n := ⟨fun j hj => congrArg Prod.fst (hp.1 j hj),
        fun j hj => absurd (Finset.mem_univ j) hj⟩
      rwa [degreePart_univ_eq_bot R h.memU h.contrU n, Submodule.mem_bot] at this
    have hp₂ : p.2 = 0 := by
      have : p.2 ∈ degreePart R rV Finset.univ n := ⟨fun j hj => congrArg Prod.snd (hp.1 j hj),
        fun j hj => absurd (Finset.mem_univ j) hj⟩
      rwa [degreePart_univ_eq_bot R h.memV h.contrV n, Submodule.mem_bot] at this
    rw [hf (u, v), ← huv, hf, hp₁, hp₂, map_zero, map_zero, sub_zero] at hpx
    exact hpx.symm
  · intro y
    obtain ⟨x, hx⟩ := (exists_connectingMap_eq_iff R (isOpen_polyhedralProduct h.isOpenU)
      (isOpen_polyhedralProduct h.isOpenV) h.subsetUW h.subsetVW h.cover h.subsetIU h.subsetIV
        h.inter_subset n y.1).mpr (h.restrict_eq_zero R y.2)
    have hx : h.splitConnecting K R n x = y.1 := hx
    obtain ⟨x', hx', h'⟩ := exists_mem_setPart_eq (resetDeg_idem R rI n) (resetDeg_commute R rI n)
      (resetDeg_idem R rW (n + 1)) (resetDeg_commute R rW (n + 1)) (h.splitConnecting K R n)
        (h.splitConnecting_resetDeg R n) x (J := Finset.univ) (by rw [hx]; exact y.2)
    exact ⟨⟨x', hx'⟩, Subtype.ext (h'.trans hx)⟩

variable (K) in
/-- **The isomorphism for one coordinate.** The top part of the cohomology of the polyhedral product
of the pairs `(X j, AW j)` in degree `n + 1` is the top part in degree `n` for the pairs
`(X j, AI j)`. -/
def splitEquiv (n : ℕ) : degreePart R (resetClosed_polyhedralProduct K h.memI) Finset.univ n ≃ₗ[R]
    degreePart R (resetClosed_polyhedralProduct K h.memW) Finset.univ (n + 1) :=
  LinearEquiv.ofBijective (h.splitMap K R n) (h.bijective_splitMap R n)

/-- In degree `0` the top part for the pairs `(X j, AW j)` vanishes. -/
theorem degreePart_zero_eq_bot :
    degreePart R (resetClosed_polyhedralProduct K h.memW) Finset.univ 0 = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun _ hy =>
    eq_zero_of_degPull_eq_zero R (isOpen_polyhedralProduct h.isOpenU)
      (isOpen_polyhedralProduct h.isOpenV) h.subsetUW h.subsetVW h.cover
        (h.restrict_eq_zero R hy).1 (h.restrict_eq_zero R hy).2

/-- The isomorphisms are natural for subcomplexes. -/
theorem splitEquiv_restrictPart {L : PreAbstractSimplicialComplex ι} (hKL : K ≤ L) (n : ℕ)
    (x : degreePart R (resetClosed_polyhedralProduct L h.memI) Finset.univ n) :
    h.splitEquiv K R n (restrictPart R (resetClosed_polyhedralProduct L h.memI)
      (resetClosed_polyhedralProduct K h.memI) (polyhedralProduct_mono hKL fun _ => subset_rfl)
        Finset.univ n x) =
      restrictPart R (resetClosed_polyhedralProduct L h.memW)
        (resetClosed_polyhedralProduct K h.memW) (polyhedralProduct_mono hKL fun _ => subset_rfl)
          Finset.univ (n + 1) (h.splitEquiv L R n x) :=
  Subtype.ext (connectingMap_degPull R (isOpen_polyhedralProduct h.isOpenU)
    (isOpen_polyhedralProduct h.isOpenV) h.subsetUW h.cover h.subsetIU h.subsetIV h.inter_subset
      (isOpen_polyhedralProduct h.isOpenU) (isOpen_polyhedralProduct h.isOpenV) h.subsetUW h.cover
        h.subsetIU h.subsetIV h.inter_subset
          (ContinuousMap.inclusion (polyhedralProduct_mono hKL fun _ => subset_rfl))
            (ContinuousMap.inclusion (polyhedralProduct_mono hKL fun _ => subset_rfl))
              (fun _ hx => polyhedralProduct_mono hKL (fun _ => subset_rfl) hx)
                (fun _ hx => polyhedralProduct_mono hKL (fun _ => subset_rfl) hx)
                  (fun _ => rfl) n x.1)

end SplitCoordinate

end Step

/-! ### Real coordinate complements -/

section Real

variable [Fintype ι] {K : PreAbstractSimplicialComplex ι} (R : Type) [CommRing R]

omit [Fintype ι] in
/-- Coordinate complements are closed under replacing coordinates by a nonzero vector. -/
theorem resetClosed_coordinateComplement {E : ι → Type} [∀ i, NormedAddCommGroup (E i)]
    {a : ∀ i, E i} (ha : ∀ i, a i ≠ 0) : ResetClosed a (coordinateComplement K E) :=
  resetClosed_polyhedralProduct K ha

variable (K) in
/-- **The top part for the complement of the real coordinate subspaces** of the nonfaces of `K` is
the reduced cohomology of the polyhedron of `K`, with the degree shifted by one. -/
def realTopEquiv (j : ℕ) : degreePart R (resetClosed_coordinateComplement (K := K)
    (E := fun _ => ℝ) (a := fun _ => 1) fun _ => one_ne_zero) Finset.univ j ≃ₗ[R]
      AugmentedCohomology K R j :=
  signTopEquiv (X := fun _ => ℝ) (l := fun _ => .id ℝ ℝ) (a := fun _ => 1) (fun _ => rfl) R K j

end Real

/-! ### Complex coordinate complements -/

section Complex

/-- The complement of the ray through `-c * I`, for `c = 1` or `c = -1`. -/
def slitSet (c : ℝ) : Set ℂ := {z | z.re ≠ 0 ∨ 0 < c * z.im}

theorem isOpen_slitSet (c : ℝ) : IsOpen (slitSet c) :=
  (isOpen_ne.preimage Complex.continuous_re).union
    (isOpen_Ioi.preimage (continuous_const.mul Complex.continuous_im))

theorem slitSet_inter : slitSet 1 ∩ slitSet (-1) = {z : ℂ | Complex.reCLM z ≠ 0} := by
  ext z
  simp only [slitSet, mem_inter_iff, mem_ofPred_eq, Complex.reCLM_apply]
  constructor
  · rintro ⟨h₁ | h₁, h₂ | h₂⟩
    · exact h₁
    · exact h₁
    · exact h₂
    · linarith
  · exact fun h => ⟨.inl h, .inl h⟩

theorem slitSet_union : slitSet 1 ∪ slitSet (-1) = ({0}ᶜ : Set ℂ) := by
  ext z
  simp only [slitSet, mem_union, mem_ofPred_eq, mem_compl_iff, mem_singleton_iff]
  constructor
  · rintro ((h | h) | (h | h)) rfl <;> simp at h
  · intro h
    by_cases hr : z.re = 0
    · rcases lt_trichotomy z.im 0 with hi | hi | hi
      · exact .inr (.inr (by linarith))
      · exact absurd (Complex.ext hr hi) h
      · exact .inl (.inr (by linarith))
    · exact .inl (.inl hr)

/-- The pair of `ℂ` and the complement of a ray is contractible to the point `1`. -/
theorem slitSet_contraction {c : ℝ} (hc : c * c = 1) : (ContinuousMap.id ℂ).HomotopicWith
    (.const _ 1) fun u => MapsTo u (slitSet c) (slitSet c) := by
  refine ContinuousMap.HomotopicWith.trans (g := .const _ ((c : ℂ) * Complex.I)) ⟨⟨⟨⟨fun p =>
    ((1 - (p.1 : ℝ) : ℝ) : ℂ) * p.2 + ((p.1 : ℝ) : ℂ) * (c * Complex.I), by fun_prop⟩,
      fun z => by simp, fun z => by simp⟩, fun t z hz => ?_⟩⟩
    ⟨⟨⟨⟨fun p => ((1 - (p.1 : ℝ) : ℝ) : ℂ) * (c * Complex.I) + ((p.1 : ℝ) : ℂ), by fun_prop⟩,
      fun z => by simp, fun z => by simp⟩, fun t z _ => ?_⟩⟩
  · change (((1 - (t : ℝ) : ℝ) : ℂ) * z + ((t : ℝ) : ℂ) * (c * Complex.I)) ∈ slitSet c
    have h₀ := t.2.1
    have h₁ := sub_nonneg.mpr t.2.2
    have hre : (((1 - (t : ℝ) : ℝ) : ℂ) * z + ((t : ℝ) : ℂ) * (c * Complex.I)).re =
        (1 - (t : ℝ)) * z.re := by simp
    have him : (((1 - (t : ℝ) : ℝ) : ℂ) * z + ((t : ℝ) : ℂ) * (c * Complex.I)).im =
        (1 - (t : ℝ)) * z.im + t * c := by simp
    rw [slitSet, mem_ofPred_eq, hre, him]
    rcases h₁.eq_or_lt with h | h
    · right
      rw [← h, show (t : ℝ) = 1 by linarith]
      nlinarith
    · rcases hz with hz | hz
      · exact .inl (mul_ne_zero h.ne' hz)
      · right
        have : c * ((1 - (t : ℝ)) * z.im + t * c) = (1 - (t : ℝ)) * (c * z.im) + t * (c * c) := by
          ring
        rw [this, hc]
        nlinarith [mul_pos h hz]
  · change (((1 - (t : ℝ) : ℝ) : ℂ) * (c * Complex.I) + ((t : ℝ) : ℂ)) ∈ slitSet c
    have hre : (((1 - (t : ℝ) : ℝ) : ℂ) * (c * Complex.I) + ((t : ℝ) : ℂ)).re = t := by simp
    have him : (((1 - (t : ℝ) : ℝ) : ℂ) * (c * Complex.I) + ((t : ℝ) : ℂ)).im =
        (1 - (t : ℝ)) * c := by simp
    rw [slitSet, mem_ofPred_eq, hre, him]
    rcases t.2.1.eq_or_lt with h | h
    · right
      rw [← h]
      linarith
    · exact .inl h.ne'

/-- The subsets `ℂ ∖ {0}` for the coordinates in `T` and `{Re ≠ 0}` for the other ones. -/
def mixedSet (T : Finset ι) (i : ι) : Set ℂ := if i ∈ T then {0}ᶜ else {z | Complex.reCLM z ≠ 0}

theorem one_mem_mixedSet (T : Finset ι) (i : ι) : (1 : ℂ) ∈ mixedSet T i := by
  unfold mixedSet
  split_ifs <;> simp

theorem isOpen_mixedSet (T : Finset ι) (i : ι) : IsOpen (mixedSet T i) := by
  unfold mixedSet
  split_ifs
  · exact isOpen_compl_singleton
  · exact isOpen_ne.preimage Complex.reCLM.continuous

variable [Fintype ι] {K : PreAbstractSimplicialComplex ι} (R : Type) [CommRing R]

omit [Fintype ι] in
/-- The data for the coordinate `i` that is added to `T`. -/
theorem splitCoordinate_mixedSet {T : Finset ι} {i : ι} (hi : i ∉ T) :
    SplitCoordinate (fun _ => (1 : ℂ)) (mixedSet T)
      (fun j => if j = i then slitSet 1 else mixedSet T j)
        (fun j => if j = i then slitSet (-1) else mixedSet T j) (mixedSet (insert i T)) i where
  memI := one_mem_mixedSet T
  memW := one_mem_mixedSet (insert i T)
  isOpenU j := by
    split_ifs
    exacts [isOpen_slitSet 1, isOpen_mixedSet T j]
  isOpenV j := by
    split_ifs
    exacts [isOpen_slitSet (-1), isOpen_mixedSet T j]
  eqU _ hj := ite_eq_right hj
  eqV _ hj := ite_eq_right hj
  eqW j hj := by simp only [mixedSet, Finset.mem_insert, hj, false_or]
  inter := by
    rw [ite_eq_left rfl, ite_eq_left rfl, slitSet_inter]
    exact ite_eq_right hi
  union := by
    rw [ite_eq_left rfl, ite_eq_left rfl, slitSet_union]
    exact ite_eq_left (Finset.mem_insert_self i T)
  contrU := by
    rw [ite_eq_left rfl]
    exact slitSet_contraction (by norm_num)
  contrV := by
    rw [ite_eq_left rfl]
    exact slitSet_contraction (by norm_num)

variable (ι) in
/-- The statement of the computation of the top parts for a family `A` of subsets of `ℂ`: they are
the reduced cohomology groups of the polyhedra with the degree shifted by `m + 1`, naturally for
subcomplexes. -/
def HasTopParts (A : ι → Set ℂ) (m : ℕ) : Prop :=
  ∃ hA : ∀ i, (1 : ℂ) ∈ A i,
    (∃ Φ : ∀ (K : PreAbstractSimplicialComplex ι) (j : ℕ), degreePart R
        (resetClosed_polyhedralProduct K hA) Finset.univ (j + m) ≃ₗ[R] AugmentedCohomology K R j,
      ∀ (K L : PreAbstractSimplicialComplex ι) (h : K ≤ L) (j : ℕ)
        (z : degreePart R (resetClosed_polyhedralProduct L hA) Finset.univ (j + m)),
          augmentedMap R h j (Φ L j z) = Φ K j (restrictPart R
            (resetClosed_polyhedralProduct L hA) (resetClosed_polyhedralProduct K hA)
              (polyhedralProduct_mono h fun _ => subset_rfl) Finset.univ (j + m) z)) ∧
      ∀ (K : PreAbstractSimplicialComplex ι), ∀ n < m,
        degreePart R (resetClosed_polyhedralProduct K hA) Finset.univ n = ⊥

theorem hasTopParts_mixedSet (T : Finset ι) : HasTopParts ι R (mixedSet T) T.card := by
  induction T using Finset.induction_on with
  | empty =>
    have hA : mixedSet (∅ : Finset ι) = fun _ => {z : ℂ | Complex.reCLM z ≠ 0} := by
      funext i
      exact ite_eq_right (Finset.notMem_empty i)
    rw [hA]
    have ha : ∀ i : ι, (fun _ : ι => Complex.reCLM) i ((fun _ : ι => (1 : ℂ)) i) = 1 :=
      fun _ => by simp
    exact ⟨fun i => by simp, ⟨fun K j => signTopEquiv (X := fun _ => ℂ) ha R K j,
      fun K L h j z => augmentedMap_signTopEquiv (X := fun _ => ℂ) ha R h j z⟩,
        fun _ n hn => absurd hn (Nat.not_lt_zero n)⟩
  | insert i T hi ih =>
    obtain ⟨hA, ⟨Φ, hΦ⟩, h₀⟩ := ih
    have hs := splitCoordinate_mixedSet hi
    rw [Finset.card_insert_of_notMem hi]
    refine ⟨one_mem_mixedSet _, ⟨fun K j => (hs.splitEquiv K R (j + T.card)).symm.trans (Φ K j),
      fun K L h j z => ?_⟩, fun K n hn => ?_⟩
    · obtain ⟨x, rfl⟩ := (hs.splitEquiv L R (j + T.card)).surjective z
      refine Eq.trans (congrArg (fun w => augmentedMap R h j (Φ L j w))
        ((hs.splitEquiv L R (j + T.card)).symm_apply_apply x)) ((hΦ K L h j x).trans ?_)
      refine congrArg (Φ K j) (Eq.symm ?_)
      exact (congrArg (hs.splitEquiv K R (j + T.card)).symm
        (hs.splitEquiv_restrictPart R h (j + T.card) x)).symm.trans
          ((hs.splitEquiv K R (j + T.card)).symm_apply_apply _)
    · cases n with
      | zero => exact hs.degreePart_zero_eq_bot R
      | succ n =>
        have : Subsingleton (degreePart R (resetClosed_polyhedralProduct K hs.memI)
            Finset.univ n) := by
          rw [h₀ K n (Nat.lt_of_succ_lt_succ hn)]
          infer_instance
        exact Submodule.subsingleton_iff_eq_bot.mp
          (hs.splitEquiv K R n).symm.toEquiv.subsingleton

/-- **The top parts for the complements of the complex coordinate subspaces**: the part in degree
`j + |ι|` is the reduced cohomology in degree `j - 1`, naturally for subcomplexes, and the part
vanishes in the degrees below `|ι|`. -/
theorem hasTopParts_complex : HasTopParts ι R (fun _ => ({0}ᶜ : Set ℂ)) (Fintype.card ι) := by
  have hA : mixedSet (Finset.univ : Finset ι) = fun _ => ({0}ᶜ : Set ℂ) := by
    funext i
    exact ite_eq_left (Finset.mem_univ i)
  rw [← hA]
  exact hasTopParts_mixedSet R Finset.univ

variable (K) in
/-- **The top part for the complement of the complex coordinate subspaces** of the nonfaces of `K`
is the reduced cohomology of the polyhedron of `K`: the part in degree `j + |ι|` is the reduced
cohomology in degree `j - 1`. The isomorphism is a composition of connecting maps. -/
def complexTopEquiv (j : ℕ) : degreePart R (resetClosed_coordinateComplement (K := K)
    (E := fun _ => ℂ) (a := fun _ => 1) fun _ => one_ne_zero) Finset.univ
      (j + Fintype.card ι) ≃ₗ[R] AugmentedCohomology K R j :=
  (hasTopParts_complex (ι := ι) R).choose_spec.1.choose K j

/-- The isomorphisms `complexTopEquiv` are natural for subcomplexes. -/
theorem augmentedMap_complexTopEquiv {L : PreAbstractSimplicialComplex ι} (h : K ≤ L) (j : ℕ)
    (z : degreePart R (resetClosed_coordinateComplement (K := L) (E := fun _ => ℂ)
      (a := fun _ => 1) fun _ => one_ne_zero) Finset.univ (j + Fintype.card ι)) :
    augmentedMap R h j (complexTopEquiv L R j z) = complexTopEquiv K R j (restrictPart R
      (resetClosed_coordinateComplement fun _ => one_ne_zero)
        (resetClosed_coordinateComplement fun _ => one_ne_zero)
          (polyhedralProduct_mono h fun _ => subset_rfl) Finset.univ _ z) :=
  (hasTopParts_complex (ι := ι) R).choose_spec.1.choose_spec K L h j z

theorem degreePart_complex_eq_bot {n : ℕ} (hn : n < Fintype.card ι) :
    degreePart R (resetClosed_coordinateComplement (K := K) (E := fun _ => ℂ)
      (a := fun _ => 1) fun _ => one_ne_zero) Finset.univ n = ⊥ :=
  (hasTopParts_complex (ι := ι) R).choose_spec.2 K n hn

end Complex

end TopComb.MomentAngleRing
