module

public import TopComb.FixedPointSpheres.FixedSpheres
public import TopComb.GCW.BorelFixedCells

/-!
# Finite dimensional complexes which are cohomology spheres

For a finite dimensional `G`-complex `X`, `G = ℤ/p`, the hypotheses of the localization theorem hold
(`TopComb.BorelEuler.taut_and_finiteType_complex`). The number of cells is arbitrary. So if `X` is a
cohomology sphere for singular cohomology with coefficients in `𝔽_p`, the fixed point set is empty
or a cohomology sphere, and the theory of Euler classes applies
(`TopComb.BorelEuler.isEmpty_or_sphereAction_complex`). If there is no fixed point, `X` itself is of
finite type (`TopComb.BorelEuler.finiteType_complex_of_isEmpty`).
-/

@[expose] public section

noncomputable section

open Set MulAction

namespace TopComb.BorelEuler

open BorelCyclicDegrees Volovikov.Periodicity
open CyclicCohomologyRing (Coh)

variable {p : ℕ} [Fact p.Prime]

/-- There is a nonzero class in `H²(BG; 𝔽_p)`. -/
theorem exists_class_two_ne_zero (p : ℕ) [Fact p.Prime] : ∃ t : Coh p 2, t ≠ 0 :=
  have : Nontrivial (Coh p 2) := Module.nontrivial_of_finrank_pos (R := ZMod p)
    (by rw [CyclicCohomologyRing.finrank_coh]; exact one_pos)
  exists_ne 0

/-- In degrees other than the dimension the reduced cohomology of a sphere vanishes. -/
theorem IsSphere.subsingleton_reduced {X : Type} [TopologicalSpace X] {n i : ℕ}
    (h : IsSphere p X n) (hi : i ≠ n) : Subsingleton (Reduced p X i) :=
  subsingleton_of_forall_eq 0 fun x ↦ by
    obtain ⟨x, rfl⟩ := (constants p X i).mkQ_surjective x
    exact h.reduce_eq_zero_of_ne hi x

/-- The dimension of a cohomology sphere is determined by a nonzero reduced class. -/
theorem IsSphere.eq_of_ne_zero {X : Type} [TopologicalSpace X] {n i : ℕ} (h : IsSphere p X n)
    {u : Reduced p X i} (hu : u ≠ 0) : i = n := by
  by_contra hi
  have := h.subsingleton_reduced hi
  exact hu (Subsingleton.elim _ _)

/-- An empty space has no nonzero reduced class. -/
theorem nonempty_of_reduced_ne_zero {X : Type} [TopologicalSpace X] {i : ℕ} {u : Reduced p X i}
    (hu : u ≠ 0) : Nonempty X := by
  by_contra hX
  have := not_nonempty_iff.1 hX
  have : Subsingleton (H p (TopCat.of X) i) := ModuleCat.subsingleton_of_isZero
    (TauCeti.isZero_singularCohomology_of_isEmpty (Fp p) (ZMod p) (Fp p) (TopCat.of X) i)
  exact hu (Subsingleton.elim _ _)

variable {X : Type} [TopologicalSpace X] [MulAction (Cg p) X] [ContinuousSMul (Cg p) X]
  (K : GCWComplex (Cg p) (univ : Set X)) {d : ℕ} (hd : K.skeletonLT d = univ)

include K in
/-- A space with the structure of a `G`-complex is a Hausdorff space. -/
theorem t2Space_of_complex : T2Space X := by
  have := K.t2Space
  exact (Homeomorph.Set.univ X).symm.isEmbedding.t2Space

include hd in
/-- **The hypotheses of the localization theorem** hold for finite dimensional complexes with an
action of the group of order `p`. -/
theorem taut_and_finiteType_complex {t : Coh p 2} (ht : t ≠ 0) :
    IsBorelTaut (Fp p) (fixedSetSubMulAction (Cg p) X) ∧
      IsFiniteSType (ZMod p) {a | BorelClass.Powers ⟨2, t⟩ a}
        (subMulActionCompl (fixedSetSubMulAction (Cg p) X)) := by
  have hs : K.IsSubcomplex (fixedSetSubMulAction (Cg p) X : Set X) ∅ := by
    have h := ElementaryLocalization.fixed_subcomplex K ⊤
    rwa [ElementaryLocalization.fixed_top] at h
  let L := hs.rel
  have hL : L.skeletonLT d = univ := by
    change _ ∪ K.skeletonLT d = univ
    rw [hd, union_univ]
  refine ⟨isBorelTaut_of_cofibration _ _ L.isGCofibration,
    OrbitCover.finiteType_cells L hL (Set.toFinite _) fun n j ↦ ?_⟩
  rw [borelFamily_powers_zmod p ht]
  have : Fact (Nat.card (Cg p)).Prime := ⟨by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    exact Fact.out⟩
  refine (L.isotropy n j).eq_bot_or_eq_top_of_prime_card.resolve_right fun h ↦ ?_
  rw [← L.stabilizer_charMap_center] at h
  exact (L.charMap_center_mem n j).2 (L.base_subset_skeletonLT n
    fun g ↦ mem_stabilizer_iff.mp (h ▸ Subgroup.mem_top g))

include K hd in
/-- **Finite type without fixed points**: a finite dimensional complex without fixed points has a
finite covering by open invariant sets which map equivariantly to `G`. -/
theorem finiteType_complex_of_isEmpty (hF : IsEmpty (Fixed p X)) {t : Coh p 2} (ht : t ≠ 0) :
    IsFiniteSType (ZMod p) {a | BorelClass.Powers ⟨2, t⟩ a} X := by
  obtain ⟨r, U, L, hU, hcov, hL, hf⟩ := (taut_and_finiteType_complex K hd ht).2
  let f : EquivariantMap (Cg p) X (subMulActionCompl (fixedSetSubMulAction (Cg p) X)) :=
    { toFun := fun x ↦ ⟨x, fun hx ↦ hF.false ⟨x, hx⟩⟩
      continuous_toFun := by fun_prop
      map_smul' := fun _ _ ↦ rfl }
  let V (j : Fin r) : SubMulAction (Cg p) X :=
    { carrier := f ⁻¹' (U j)
      smul_mem' := fun g x hx ↦ by
        rw [mem_preimage, f.map_smul]
        exact (U j).smul_mem g hx }
  refine ⟨r, V, L, fun j ↦ (hU j).preimage f.continuous, fun x ↦ hcov (f x), hL, fun j ↦ ?_⟩
  obtain ⟨φ⟩ := hf j
  exact ⟨φ.comp
    { toFun := fun x ↦ ⟨f x.1, x.2⟩
      continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk _
      map_smul' := fun g x ↦ Subtype.ext (f.map_smul g x.1) }⟩

include K hd in
/-- **The fixed points of a finite dimensional complex which is a cohomology sphere** of dimension
`n` are empty or a cohomology sphere of a dimension `r ≤ n`, and the hypotheses for the theory of
Euler classes hold. For odd `p` the number `n - r` is even. -/
theorem isEmpty_or_sphereAction_complex {n : ℕ} (hX : IsSphere p X n) :
    IsEmpty (Fixed p X) ∨ ∃ r ≤ n, SphereAction p X n r ∧ (p ≠ 2 → Even (n - r)) := by
  have := t2Space_of_complex K
  obtain ⟨t, ht⟩ := exists_class_two_ne_zero p
  obtain ⟨h₁, h₂⟩ := taut_and_finiteType_complex K hd ht
  exact (isEmpty_or_sphereAction hX ht h₁ h₂).imp_right fun ⟨r, hr, h⟩ ↦ ⟨r, hr, h, h.even_sub⟩

include K hd in
/-- A nonzero reduced class of degree `r` on the fixed point set shows that the fixed point set is a
cohomology sphere of dimension `r`. -/
theorem sphereAction_complex {n r : ℕ} (hX : IsSphere p X n) {u : Reduced p (Fixed p X) r}
    (hu : u ≠ 0) : SphereAction p X n r := by
  rcases isEmpty_or_sphereAction_complex K hd hX with hF | ⟨m, -, h, -⟩
  · exact (hF.false (nonempty_of_reduced_ne_zero hu).some).elim
  · obtain rfl := h.fixed.eq_of_ne_zero hu
    exact h

end TopComb.BorelEuler
