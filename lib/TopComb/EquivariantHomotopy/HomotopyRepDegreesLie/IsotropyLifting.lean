module

public import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.CellwiseLifting
public import TopComb.Dimension.ManifoldDimension
public import TopComb.TransformationGroups.FamilyExercises.FixedPointExtension
import TopComb.BurnsideRing.UniversalInvariants.ComponentComplexes
import TopComb.EulerCharacteristicFibrations.ProperFibration
import TopComb.EquivariantRetracts.StrataExtension.Unions

/-!
# Homotopy extension and lifting for subspaces defined by isotropy groups

Let `L` be a compact Lie group.

* `TopComb.hasExtensionLifting_prod_disk`: for a compact `L`-ENR `P` and a closed subspace `A` which
  is an `L`-ENR, the pair `(P × Dⁿ, A × Dⁿ ∪ P × S^{n-1})` has the homotopy extension and lifting
  property (T. tom Dieck, *Transformation Groups*, II (2.5)) for the maps with disk lifting in the
  dimensions of the strata.
* `TopComb.GCWComplex.hasExtensionLifting_of_isotropy`: let `X` be a finite dimensional
  `Γ`-complex on which `L` acts through `φ : L → Γ`, and let `D ⊆ C` be closed subspaces which are
  defined by conditions for the isotropy groups in `Γ`. The pair `(C, D)` has the homotopy
  extension and lifting property if this is so for the subspaces of the orbits `Γ/Λ` which are
  defined by the same conditions.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TopologicalSpace

local notation "I" => unitInterval

namespace TopComb

universe u v

/-! ### Change of the pair -/

section Pairs

variable {G X Y Z : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y]
  [TopologicalSpace Z] [MulAction G Y] [MulAction G Z] {f : C(Y, Z)}

/-- **Closed embeddings.** The homotopy extension and lifting property of `(P, A)` gives the one for
the image of the pair under an equivariant closed embedding. -/
theorem HasExtensionLifting.image {P : Type*} [TopologicalSpace P] [MulAction G P] {i : P → X}
    (hi : IsEmbedding i) (hiG : ∀ (g : G) p, i (g • p) = g • i p) {A : Set P}
    (h : HasExtensionLifting G univ A f) : HasExtensionLifting G (range i) (i '' A) f := by
  classical
  intro h' hh hhG κ hκ hκG hfκ
  have hmaps : MapsTo (fun q : I × P => (q.1, i q.2)) ({0} ×ˢ univ ∪ univ ×ˢ A)
      ({0} ×ˢ range i ∪ univ ×ˢ (i '' A)) := by
    rintro ⟨t, p⟩ (⟨h1, -⟩ | ⟨-, h2⟩)
    · exact .inl ⟨h1, p, rfl⟩
    · exact .inr ⟨mem_univ _, p, h2, rfl⟩
  obtain ⟨H, M, a1, a2, a3, a4, a5, a6, a7⟩ := h (fun q => h' (q.1, i q.2))
    (hh.comp (continuous_fst.prodMk (hi.continuous.comp continuous_snd)).continuousOn hmaps)
    (fun g t p hp => by
      rw [hiG]
      exact hhG g t _ (hmaps hp))
    (κ ∘ i) (hκ.comp hi.continuous.continuousOn (mapsTo_image i A))
    (fun g p hp => by
      change κ (i (g • p)) = _
      rw [hiG]
      exact hκG g _ ⟨p, hp, rfl⟩) fun p hp => hfκ _ ⟨p, hp, rfl⟩
  let e := hi.toHomeomorph
  let F : I × X → Z := fun q => if hx : q.2 ∈ range i then H (q.1, e.symm ⟨q.2, hx⟩) else h' q
  let N : X → Y := fun x => if hx : x ∈ range i then M (e.symm ⟨x, hx⟩) else κ x
  have he (p : P) (hx) : e.symm ⟨i p, hx⟩ = p := e.symm_apply_apply p
  have hF (t : I) (p : P) : F (t, i p) = H (t, p) :=
    (dite_eq_left ⟨p, rfl⟩).trans (congrArg (fun p => H (t, p)) (he p _))
  have hN (p : P) : N (i p) = M p := (dite_eq_left ⟨p, rfl⟩).trans (congrArg M (he p _))
  refine ⟨F, N, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine continuousOn_univ_prod_iff.mpr ?_
    refine (a1.comp_continuous (f := fun q : I × range i => (q.1, e.symm q.2)) (by fun_prop)
      fun q => ⟨mem_univ _, mem_univ _⟩).congr ?_
    rintro ⟨t, _, p, rfl⟩
    exact (congrArg (fun p => H (t, p)) (he p _)).trans (hF t p).symm
  · rintro g t _ ⟨p, rfl⟩
    rw [← hiG, hF, hF, a2 g t p (mem_univ _)]
  · rintro ⟨t, _⟩ (⟨rfl, p, rfl⟩ | ⟨-, p, hp, rfl⟩)
    · exact (hF 0 p).trans (a3 (0, p) (.inl ⟨rfl, mem_univ _⟩))
    · exact (hF t p).trans (a3 (t, p) (.inr ⟨mem_univ _, hp⟩))
  · rw [continuousOn_iff_continuous_domRestrict]
    refine ((continuousOn_univ.mp a4).comp e.symm.continuous).congr ?_
    rintro ⟨_, p, rfl⟩
    exact (congrArg M (he p _)).trans (hN p).symm
  · rintro g _ ⟨p, rfl⟩
    rw [← hiG, hN, hN, a5 g p (mem_univ _)]
  · rintro _ ⟨p, hp, rfl⟩
    exact (hN p).trans (a6 p hp)
  · rintro _ ⟨p, rfl⟩
    rw [hN, hF, a7 p (mem_univ _)]

/-- **Excision.** For closed invariant sets `C` and `E` the property of the pair `(C, C ∩ E)` gives
the property of `(C ∪ E, E)`. -/
theorem HasExtensionLifting.union {C E : Set X} (hC : IsClosed C) (hE : IsClosed E)
    (hCG : ∀ (g : G), ∀ x ∈ C, g • x ∈ C) (hEG : ∀ (g : G), ∀ x ∈ E, g • x ∈ E)
    (h : HasExtensionLifting G C (C ∩ E) f) : HasExtensionLifting G (C ∪ E) E f := by
  classical
  intro h' hh hhG κ hκ hκG hfκ
  have hsub : ({0} ×ˢ C ∪ univ ×ˢ (C ∩ E) : Set (I × X)) ⊆ {0} ×ˢ (C ∪ E) ∪ univ ×ˢ E :=
    union_subset_union (prod_mono_right subset_union_left) (prod_mono_right inter_subset_right)
  obtain ⟨H, M, a1, a2, a3, a4, a5, a6, a7⟩ := h h' (hh.mono hsub)
    (fun g t x hx => hhG g t x (hsub hx)) κ (hκ.mono inter_subset_right)
    (fun g x hx => hκG g x hx.2) fun x hx => hfκ x hx.2
  let F : I × X → Z := fun q => if q.2 ∈ C then H q else h' q
  let N : X → Y := fun x => if x ∈ C then M x else κ x
  have hF1 (t : I) (x : X) (hx : x ∈ C) : F (t, x) = H (t, x) := ite_eq_left hx
  have hN1 (x : X) (hx : x ∈ C) : N x = M x := ite_eq_left hx
  have hF2 (t : I) (x : X) (hx : x ∈ E) : F (t, x) = h' (t, x) := by
    by_cases hxC : x ∈ C
    · exact (hF1 t x hxC).trans (a3 (t, x) (.inr ⟨mem_univ _, hxC, hx⟩))
    · exact ite_eq_right hxC
  have hN2 (x : X) (hx : x ∈ E) : N x = κ x := by
    by_cases hxC : x ∈ C
    · exact (hN1 x hxC).trans (a6 x ⟨hxC, hx⟩)
    · exact ite_eq_right hxC
  refine ⟨F, N, ?_, ?_, ?_, ?_, ?_, hN2, ?_⟩
  · rw [prod_union]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_univ.prod hC) (isClosed_univ.prod hE)
    · exact a1.congr fun q hq => hF1 q.1 q.2 (mem_prod.mp hq).2
    · exact (hh.mono subset_union_right).congr fun q hq => hF2 q.1 q.2 (mem_prod.mp hq).2
  · rintro g t x (hx | hx)
    · rw [hF1 t x hx, hF1 t _ (hCG g x hx), a2 g t x hx]
    · rw [hF2 t x hx, hF2 t _ (hEG g x hx)]
      exact hhG g t x (.inr ⟨mem_univ _, hx⟩)
  · rintro ⟨t, x⟩ (⟨rfl, hx | hx⟩ | ⟨-, hx⟩)
    · exact (hF1 0 x hx).trans (a3 (0, x) (.inl ⟨rfl, hx⟩))
    · exact hF2 0 x hx
    · exact hF2 t x hx
  · refine ContinuousOn.union_of_isClosed ?_ ?_ hC hE
    · exact a4.congr fun x hx => hN1 x hx
    · exact hκ.congr fun x hx => hN2 x hx
  · rintro g x (hx | hx)
    · rw [hN1 x hx, hN1 _ (hCG g x hx), a5 g x hx]
    · rw [hN2 x hx, hN2 _ (hEG g x hx), hκG g x hx]
  · rintro x (hx | hx)
    · rw [hN1 x hx, hF1 1 x hx, a7 x hx]
    · rw [hN2 x hx, hF2 1 x hx]
      exact hfκ x hx

end Pairs

/-! ### Products with a disk -/

section Disk

variable {G : Type*} [Group G]

omit [Group G] in
/-- The disk is a Euclidean neighbourhood retract. -/
theorem FixedDisk.isENR (n : ℕ) : IsENR (FixedDisk G n) := isENR_cubeDisk n

variable (G) in
/-- The boundary of the disk as an invariant subspace. -/
def FixedDisk.sphere (n : ℕ) : SubMulAction G (FixedDisk G n) where
  carrier := {x | x.radius = 1}
  smul_mem' _ _ hx := hx

variable [TopologicalSpace G] [CompactSpace G]

/-- The disk with the trivial action is a `G`-ENR. -/
theorem FixedDisk.isGENR (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (n : ℕ) :
    IsGENR G (FixedDisk G n) :=
  isGENR_of_trivial hG (isENR n) fun _ _ => rfl

/-- The boundary of the disk with the trivial action is a `G`-ENR. -/
theorem FixedDisk.isGENR_sphere (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (n : ℕ) :
    IsGENR G (sphere G n) := by
  refine isGENR_of_trivial hG ((isENR_boundary_closedBall_pi n).of_homeomorph
    { toFun := fun x => ⟨x.1, mem_sphere_zero_iff_norm.mp x.2⟩
      invFun := fun x => ⟨x.1, mem_sphere_zero_iff_norm.mpr x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }) fun _ _ => rfl

/-- The product of invariant subspaces. -/
def SubMulAction.prodSub {X Y : Type*} [MulAction G X] [MulAction G Y] (A : SubMulAction G X)
    (B : SubMulAction G Y) : SubMulAction G (X × Y) where
  carrier := (A : Set X) ×ˢ (B : Set Y)
  smul_mem' g _ hp := ⟨A.smul_mem g hp.1, B.smul_mem g hp.2⟩

/-- Products of invariant subspaces which are `G`-ENRs are `G`-ENRs. -/
theorem IsGENR.prodSub {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X]
    [MulAction G Y] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {A : SubMulAction G X}
    {B : SubMulAction G Y} (hA : IsGENR G A) (hB : IsGENR G B) :
    IsGENR G (SubMulAction.prodSub A B) :=
  (hA.prod hG hB).of_homeomorph
    { toFun := fun p => ⟨(p.1, p.2), p.1.2, p.2.2⟩
      invFun := fun p => (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop } fun _ _ => rfl

omit [TopologicalSpace G] [CompactSpace G] in
/-- The isotropy groups of a product with the disk are those of the first factor. -/
theorem stabilizer_prod_fixedDisk {P : Type*} [MulAction G P] {n : ℕ} (p : P × FixedDisk G n) :
    stabilizer G p = stabilizer G p.1 := by
  ext g
  exact ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h rfl⟩

/-- The dimension of a set of orbits increases at most by `n` under the product with `Dⁿ`. -/
theorem hasCoveringDimLE_image_orbit_prod [IsTopologicalGroup G] {P : Type*} [TopologicalSpace P]
    [CompactSpace P] [MetrizableSpace P] [MulAction G P] [ContinuousSMul G P] {n : ℕ}
    {T : Set P} {S : Set (P × FixedDisk G n)} (hST : ∀ p ∈ S, p.1 ∈ T) {a : ℕ}
    (hT : HasCoveringDimLE (Quotient.mk (orbitRel G P) '' T : Set (orbitRel.Quotient G P)) a) :
    HasCoveringDimLE (Quotient.mk (orbitRel G (P × FixedDisk G n)) '' S :
      Set (orbitRel.Quotient G (P × FixedDisk G n))) (a + n) := by
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := P)
  let ψ : orbitRel.Quotient G (P × FixedDisk G n) → orbitRel.Quotient G P × CubeDisk n :=
    Quotient.lift (fun p => (Quotient.mk (orbitRel G P) p.1, p.2)) (by
      rintro _ p ⟨g, rfl⟩
      exact Prod.ext (Quotient.sound ⟨g, rfl⟩) rfl)
  have hψ : Continuous ψ := (continuous_quotient_mk'.comp continuous_fst |>.prodMk
    continuous_snd).quotient_lift _
  have hinj : Function.Injective ψ := by
    intro z z' h
    induction z using Quotient.inductionOn with | h p =>
    induction z' using Quotient.inductionOn with | h p' =>
    obtain ⟨g, hg⟩ := Quotient.exact (congrArg Prod.fst h)
    exact Quotient.sound ⟨g, Prod.ext hg (congrArg Prod.snd h).symm⟩
  have h1 := (hψ.isClosedEmbedding hinj).isEmbedding
  let j : CubeDisk n → EuclideanSpace ℝ (Fin n) := fun x => WithLp.toLp 2 (x : Fin n → ℝ)
  have hj : IsEmbedding j :=
    (PiLp.homeomorph 2 fun _ : Fin n => ℝ).symm.isEmbedding.comp IsEmbedding.subtypeVal
  have hmem (z : (Quotient.mk (orbitRel G (P × FixedDisk G n)) '' S :
      Set (orbitRel.Quotient G (P × FixedDisk G n)))) :
      (ψ z).1 ∈ (Quotient.mk (orbitRel G P) '' T : Set (orbitRel.Quotient G P)) := by
    obtain ⟨_, p, hp, rfl⟩ := z
    exact ⟨p.1, hST p hp, rfl⟩
  have h2 : IsEmbedding fun z : (Quotient.mk (orbitRel G (P × FixedDisk G n)) '' S :
      Set (orbitRel.Quotient G (P × FixedDisk G n))) =>
      ((⟨(ψ z).1, hmem z⟩ : (Quotient.mk (orbitRel G P) '' T : Set (orbitRel.Quotient G P))),
        j (ψ z).2) := by
    refine (IsEmbedding.of_comp_iff (IsEmbedding.subtypeVal.prodMap (.id))).mp ?_
    exact ((IsEmbedding.id.prodMap hj).comp h1).comp IsEmbedding.subtypeVal
  refine h2.hasCoveringDimLE (coveringDim_le_iff.mp
    ((coveringDim_prod_euclideanSpace_le n).trans ?_))
  rw [Nat.cast_add]
  exact add_le_add_left (coveringDim_le_iff.mpr hT) _

variable {Y Z : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]

/-- **Homotopy extension and lifting for a cell `P × Dⁿ`.** Let `P` be a compact `G`-ENR and `A` a
closed invariant subspace which is a `G`-ENR. For the isotropy groups `K` of the points of `P ∖ A`
let `dim (P_(K) ∖ A)/G ≤ a` such that `f^K` has the disk lifting property in dimensions at most
`a + n`. Then `(P × Dⁿ, A × Dⁿ ∪ P × S^{n-1})` has the homotopy extension and lifting property for
`f`. -/
theorem hasExtensionLifting_prod_disk (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {P : Type u} [TopologicalSpace P] [CompactSpace P] [MulAction G P] (hP : IsGENR G P)
    {A : SubMulAction G P} (hA : IsClosed (A : Set P)) (hAG : IsGENR G A) (n : ℕ) (f : C(Y, Z))
    (hfG : ∀ (g : G) y, f (g • y) = g • f y)
    (hf : ∀ x ∉ A, ∃ a : ℕ, HasCoveringDimLE (Quotient.mk (orbitRel G P) ''
      (TopComb.pointsOfType G (stabilizer G x) \ A) : Set (orbitRel.Quotient G P)) a ∧
      ∀ q ≤ a + n, HasDiskLifting (fixedSetMap f hfG (stabilizer G x)) q) :
    HasExtensionLifting G (univ : Set (P × FixedDisk G n)) {p | p.1 ∈ A ∨ p.2.radius = 1} f := by
  have := hG.isTopologicalGroup
  have := hP.continuousSMul
  have := hP.isENR.metrizableSpace
  have hD := FixedDisk.isGENR hG n
  have hS := FixedDisk.isGENR_sphere hG n
  have hM := hP.prod hG hD
  have htop : IsGENR G (⊤ : SubMulAction G P) :=
    hP.of_homeomorph (Homeomorph.Set.univ P).symm fun _ _ => rfl
  have htop' : IsGENR G (⊤ : SubMulAction G (FixedDisk G n)) :=
    hD.of_homeomorph (Homeomorph.Set.univ _).symm fun _ _ => rfl
  have hSc : IsClosed (FixedDisk.sphere G n : Set (FixedDisk G n)) :=
    isClosed_eq FixedDisk.continuous_radius continuous_const
  let B : SubMulAction G (P × FixedDisk G n) :=
    ⟨{p | p.1 ∈ A ∨ p.2.radius = 1}, fun g p hp => hp.imp (A.smul_mem g) id⟩
  have hB : IsGENR G B := hM.union hG (A := SubMulAction.prodSub A ⊤)
    (B := SubMulAction.prodSub ⊤ (FixedDisk.sphere G n))
    (C := SubMulAction.prodSub A (FixedDisk.sphere G n))
    (hA.prod isClosed_univ) (isClosed_univ.prod hSc)
    (by ext p; exact ⟨fun h => ⟨⟨h.1, trivial⟩, trivial, h.2⟩, fun h => ⟨h.1.1, h.2.2⟩⟩)
    (by ext p; exact ⟨fun h => h.imp (fun h => ⟨h, trivial⟩) fun h => ⟨trivial, h⟩,
      fun h => h.imp And.left And.right⟩)
    (.prodSub hG hAG htop') (.prodSub hG htop hS) (.prodSub hG hAG hS)
  have hBc : IsClosed (B : Set (P × FixedDisk G n)) :=
    (hA.preimage continuous_fst).union (hSc.preimage continuous_snd)
  refine hM.hasExtensionLifting hG hBc hB f hfG fun p hp => ?_
  obtain ⟨a, h1, h2⟩ := hf p.1 fun h => hp (.inl h)
  rw [stabilizer_prod_fixedDisk]
  refine ⟨a + n, hasCoveringDimLE_image_orbit_prod
    (T := TopComb.pointsOfType G (stabilizer G p.1) \ A) (fun p' hp' => ?_) h1, h2⟩
  exact ⟨(congrArg OrbitType.mk (stabilizer_prod_fixedDisk p')).symm.trans hp'.1,
    fun h => hp'.2 (.inl h)⟩

end Disk

/-! ### Subspaces defined by isotropy groups -/

section Isotropy

variable {L : Type*} [Group L] {Γ : Type v} [Group Γ] (φ : L →* Γ)

/-- The points of `Γ/Λ` with isotropy group in a set `𝒞` of subgroups, as an `L`-space. -/
def orbitSub (𝒞 : Set (Subgroup Γ))
    (h𝒞 : ∀ l : L, ∀ S ∈ 𝒞, S.map (MulAut.conj (φ l)).toMonoidHom ∈ 𝒞)
    (Λ : Subgroup Γ) : SubMulAction L (OrbitRes φ Λ) where
  carrier := {m | stabilizer Γ (show Γ ⧸ Λ from m) ∈ 𝒞}
  smul_mem' l m hm := by
    change stabilizer Γ (φ l • (show Γ ⧸ Λ from m)) ∈ 𝒞
    rw [stabilizer_smul_eq_stabilizer_map_conj]
    exact h𝒞 l _ hm

variable {φ} [TopologicalSpace Γ] {X : Type u} [TopologicalSpace X] [MulAction Γ X]

/-- A point in the interior of the cell `Γ/Λ × Dⁿ` has the isotropy group of its component in `Γ/Λ`.
-/
theorem GCellAttachment.stabilizer_orbitMap {A B : Set X} {n : ℕ} (c : GCellAttachment Γ A B n)
    (j : c.ι) (p : OrbitCell φ (c.isotropy j) n) (hp : p.2.radius ≠ 1) :
    stabilizer Γ (c.orbitMap φ j p) = stabilizer Γ (show Γ ⧸ c.isotropy j from p.1) := by
  obtain ⟨q, x⟩ := p
  induction q using Quotient.inductionOn' with | h g =>
  ext a
  have ha : c.orbitMap φ j (((a * g : Γ) : Γ ⧸ c.isotropy j), x) =
    a • c.orbitMap φ j ((g : Γ ⧸ c.isotropy j), x) := mul_smul _ _ _
  constructor
  · intro h
    have h1 := c.orbitMap_inj φ (p := (((a * g : Γ) : Γ ⧸ c.isotropy j), x))
      (p' := ((g : Γ ⧸ c.isotropy j), x)) hp (ha.trans h)
    exact congrArg Prod.fst (eq_of_heq (Sigma.mk.inj h1).2)
  · intro h
    exact ha.symm.trans (congrArg (fun q : Γ ⧸ c.isotropy j => c.orbitMap φ j (q, x)) h)

variable [TopologicalSpace L] [CompactSpace L] [IsTopologicalGroup Γ] [CompactSpace Γ]
  [ContinuousSMul Γ X] [MulAction L X]
  {Y Z : Type*} [TopologicalSpace Y] [MulAction L Y] [ContinuousSMul L Y]
  [TopologicalSpace Z] [MulAction L Z] [ContinuousSMul L Z]

/-- **Homotopy extension and lifting for subspaces defined by isotropy groups.** Let `X` be a
`Γ`-complex, on which the compact Lie group `L` acts through `φ : L → Γ`. Let `𝒟 ⊆ 𝒞` be sets of
subgroups of `Γ` such that the sets `D ⊆ C` of points of `X` with isotropy group in `𝒟` and `𝒞` are
closed, `C` contained in a skeleton. For each `n`-cell `Γ/Λ × Dⁿ` let the corresponding subspaces
`D_Λ ⊆ C_Λ` of `Γ/Λ` be `L`-ENRs, and for the isotropy groups `K` of `L` on `C_Λ ∖ D_Λ` let
`dim ((C_Λ)_(K) ∖ D_Λ)/L ≤ a` such that `f^K` has the disk lifting property in dimensions at most
`a + n`. Then `(C, D)` has the homotopy extension and lifting property for `f`. -/
theorem GCWComplex.hasExtensionLifting_of_isotropy
    (hL : TopologicalGroup.IsFiniteDimRealLieGroup L) (hφ : ∀ (l : L) (x : X), l • x = φ l • x)
    (K : GCWComplex.{u, v} Γ (univ : Set X)) {𝒞 𝒟 : Set (Subgroup Γ)} (h𝒟𝒞 : 𝒟 ⊆ 𝒞)
    (h𝒞 : ∀ l : L, ∀ S ∈ 𝒞, S.map (MulAut.conj (φ l)).toMonoidHom ∈ 𝒞)
    (h𝒟 : ∀ l : L, ∀ S ∈ 𝒟, S.map (MulAut.conj (φ l)).toMonoidHom ∈ 𝒟)
    (hC : IsClosed {x : X | stabilizer Γ x ∈ 𝒞}) (hD : IsClosed {x : X | stabilizer Γ x ∈ 𝒟})
    {N : ℕ} (hN : {x : X | stabilizer Γ x ∈ 𝒞} ⊆ K.skeletonLT N) (f : C(Y, Z))
    (hfG : ∀ (l : L) y, f (l • y) = l • f y)
    (hcell : ∀ n (j : K.cell n), IsGENR L (orbitSub φ 𝒞 h𝒞 (K.isotropy n j)) ∧
      IsGENR L (orbitSub φ 𝒟 h𝒟 (K.isotropy n j)) ∧
      ∀ y : orbitSub φ 𝒞 h𝒞 (K.isotropy n j), y.1 ∉ orbitSub φ 𝒟 h𝒟 (K.isotropy n j) →
        ∃ a : ℕ, HasCoveringDimLE (Quotient.mk (orbitRel L (orbitSub φ 𝒞 h𝒞 (K.isotropy n j))) ''
          (TopComb.pointsOfType L (stabilizer L y) \
            {y | y.1 ∈ orbitSub φ 𝒟 h𝒟 (K.isotropy n j)}) : Set (orbitRel.Quotient L _)) a ∧
          ∀ q ≤ a + n, HasDiskLifting (fixedSetMap f hfG (stabilizer L y)) q) :
    HasExtensionLifting L {x : X | stabilizer Γ x ∈ 𝒞} {x : X | stabilizer Γ x ∈ 𝒟} f := by
  have hinv {𝒮 : Set (Subgroup Γ)}
      (h : ∀ l : L, ∀ S ∈ 𝒮, S.map (MulAut.conj (φ l)).toMonoidHom ∈ 𝒮) (l : L)
      (x : X) (hx : stabilizer Γ x ∈ 𝒮) : stabilizer Γ (l • x) ∈ 𝒮 := by
    rw [hφ, stabilizer_smul_eq_stabilizer_map_conj]
    exact h l _ hx
  refine K.hasExtensionLifting_of_cells hφ hC hD (fun x hx => h𝒟𝒞 hx) (hinv h𝒟) (hinv h𝒞) hN
    fun n _ j => ?_
  obtain ⟨h1, h2, h3⟩ := hcell n j
  let c := K.cells n
  let P := orbitSub φ 𝒞 h𝒞 (K.isotropy n j)
  let Q := orbitSub φ 𝒟 h𝒟 (K.isotropy n j)
  -- the subspaces of the orbit are closed
  have hcl {𝒮 : Set (Subgroup Γ)} (hS : IsClosed {x : X | stabilizer Γ x ∈ 𝒮}) :
      IsClosed {m : OrbitRes φ (K.isotropy n j) |
        stabilizer Γ (show Γ ⧸ K.isotropy n j from m) ∈ 𝒮} := by
    have h0 : (show FixedDisk L n from CubeDisk.center n).radius ≠ 1 := by
      change ‖((CubeDisk.center n : CubeDisk n) : Fin n → ℝ)‖ ≠ 1
      rw [CubeDisk.norm_center]
      exact zero_ne_one
    convert hS.preimage ((c.continuous_orbitMap φ j).comp
      (Continuous.prodMk_left (show FixedDisk L n from CubeDisk.center n))) using 1
    ext m
    change _ ↔ stabilizer Γ (c.orbitMap φ j (m, _)) ∈ 𝒮
    rw [c.stabilizer_orbitMap j _ h0]
    rfl
  have hPc : IsClosed (P : Set (OrbitRes φ (K.isotropy n j))) := hcl hC
  have hQc : IsClosed (Q : Set (OrbitRes φ (K.isotropy n j))) := hcl hD
  have : CompactSpace P := isCompact_iff_compactSpace.mp hPc.isCompact
  let Q' : SubMulAction L P := ⟨{y | y.1 ∈ Q}, fun l y hy => Q.smul_mem l hy⟩
  have hQP (m) (hm : m ∈ Q) : m ∈ P := h𝒟𝒞 hm
  have hQ' : IsGENR L Q' := h2.of_homeomorph
    { toFun := fun x => ⟨⟨x, hQP x x.2⟩, x.2⟩
      invFun := fun x => ⟨x.1.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop } fun _ _ => rfl
  have key := hasExtensionLifting_prod_disk hL h1 (A := Q')
    (hQc.preimage continuous_subtype_val) hQ' n f hfG fun y hy => h3 y hy
  let i : P × FixedDisk L n → OrbitCell φ (K.isotropy n j) n := fun p => (p.1, p.2)
  have hi : IsEmbedding i := IsEmbedding.subtypeVal.prodMap .id
  have key' := key.image hi fun _ _ => rfl
  have hr : range i = {p | p.1 ∈ P} := by
    ext p
    exact ⟨by rintro ⟨p, rfl⟩; exact p.1.2, fun hp => ⟨(⟨p.1, hp⟩, p.2), rfl⟩⟩
  have hst (p : OrbitCell φ (K.isotropy n j) n) (hp : p.2.radius ≠ 1) :=
    c.stabilizer_orbitMap j p hp
  -- the points over `P` belong to the preimage of `C`
  have hmem {𝒮 : Set (Subgroup Γ)} (hS : IsClosed {x : X | stabilizer Γ x ∈ 𝒮})
      (p : OrbitCell φ (K.isotropy n j) n)
      (hp : stabilizer Γ (show Γ ⧸ K.isotropy n j from p.1) ∈ 𝒮) :
      stabilizer Γ (c.orbitMap φ j p) ∈ 𝒮 := by
    have hdense : Dense {x : FixedDisk L n | x.radius < 1} := dense_iff_closure_eq.mpr
      (CubeDisk.closure_norm_lt_one n)
    have hcl := hS.preimage ((c.continuous_orbitMap φ j).comp (Continuous.prodMk_right p.1))
    have hsub : {x : FixedDisk L n | x.radius < 1} ⊆
        (c.orbitMap φ j ∘ fun y => (p.1, y)) ⁻¹' {x | stabilizer Γ x ∈ 𝒮} := by
      intro x hx
      exact (hst (p.1, x) (ne_of_lt hx)).symm.subst (motive := (· ∈ 𝒮)) hp
    exact hcl.closure_subset_iff.mpr hsub (hdense p.2)
  let E : Set (OrbitCell φ (K.isotropy n j) n) := c.orbitMap φ j ⁻¹' {x | stabilizer Γ x ∈ 𝒟} ∪
    OrbitCell.boundary φ (K.isotropy n j) n ∩ c.orbitMap φ j ⁻¹' {x | stabilizer Γ x ∈ 𝒞}
  have hEq : i '' {p | p.1 ∈ Q' ∨ p.2.radius = 1} = range i ∩ E := by
    rw [hr]
    ext p
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1.2, hp.imp (hmem hD _) fun h => ⟨h, hmem hC _ p.1.2⟩⟩
    · rintro ⟨hp, hpE⟩
      refine ⟨(⟨p.1, hp⟩, p.2), ?_, rfl⟩
      by_cases h : p.2.radius = 1
      · exact .inr h
      · exact .inl ((hst p h).subst (motive := (· ∈ 𝒟)) (hpE.resolve_right fun h' => h h'.1))
  have hU : range i ∪ E = c.orbitMap φ j ⁻¹' {x | stabilizer Γ x ∈ 𝒞} := by
    rw [hr]
    ext p
    constructor
    · rintro (hp | hp | hp)
      · exact hmem hC p hp
      · exact h𝒟𝒞 hp
      · exact hp.2
    · intro hp
      by_cases h : p.2.radius = 1
      · exact .inr (.inr ⟨h, hp⟩)
      · exact .inl ((hst p h).subst (motive := (· ∈ 𝒞)) hp)
  have hχ := c.continuous_orbitMap φ j
  have hinv' {𝒮 : Set (Subgroup Γ)}
      (h : ∀ l : L, ∀ S ∈ 𝒮, S.map (MulAut.conj (φ l)).toMonoidHom ∈ 𝒮)
      (l : L) (p) (hp : stabilizer Γ (c.orbitMap φ j p) ∈ 𝒮) :
      stabilizer Γ (c.orbitMap φ j (l • p)) ∈ 𝒮 := by
    rw [c.orbitMap_smul φ j hφ]
    exact hinv h l _ hp
  rw [hEq] at key'
  have := key'.union (E := E) (hr ▸ hPc.preimage continuous_fst)
    ((hD.preimage hχ).union (OrbitCell.isClosed_boundary.inter (hC.preimage hχ)))
    (by rw [hr]; exact fun l p hp => P.smul_mem l hp)
    fun l p hp => hp.imp (hinv' h𝒟 l p) fun h => ⟨h.1, hinv' h𝒞 l p h.2⟩
  rwa [hU] at this

end Isotropy

end TopComb
