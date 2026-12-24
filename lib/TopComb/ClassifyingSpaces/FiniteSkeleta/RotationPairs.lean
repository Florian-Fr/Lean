module

public import TopComb.Cohomology.RotationQuotient
public import TopComb.Cohomology.PairLocalization
public import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Pair

/-!
# Cohomology above the dimension of a pair of mapping tori

Let `Y` be a mapping torus with fibre `X`, let `A ⊆ X` be invariant and let `B ⊆ Y` be the part of
`Y` over `A`. If the cohomology of `(X, A)` vanishes in the degrees `i` and `i + 1`, `i > 0`, then
the cohomology of `(Y, B)` vanishes in degree `i + 1`. The subsets need not be open or closed. For a
cyclic action of order `m` on `X` this applies to `(X × S¹)/(ℤ/m)`, and for an action of the whole
circle `(X × S¹)/S¹` is homeomorphic to `X`. These are the bounds of T. tom Dieck, *Transformation
Groups* (de Gruyter 1987), III.(4.6), p. 198, for pairs of spaces and constant coefficients.

* `TopComb.MappingTorus.isZero_pair_union`: the Mayer–Vietoris step;
* `TopComb.MappingTorus.Presentation.isZero_pair_succ`: the bound for mapping tori;
* `TopComb.RotationCircle.vanishing_orbit_pair`: the bound for `(X × S¹)/(ℤ/m)`;
* `TopComb.vanishing_circle_orbit_pair`: the bound for `(X × S¹)/S¹`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology TauCeti TopComb.PairLocalization

namespace TopComb.MappingTorus

variable {k : Type} [CommRing k] (M : ModuleCat.{0} k)
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The pair `(U, U ∩ B)` for subsets `U` and `B` of `Y`. -/
abbrev pairOn (B U : Set Y) : TopPair :=
  TopPair.ofInclusion (X := TopCat.of Y) (inter_subset_left : U ∩ B ⊆ U)

/-- The relative cohomology of a pair of empty spaces vanishes. -/
theorem isZero_of_isEmpty (P : TopPair.{0}) [IsEmpty P.fst] [IsEmpty P.snd] (n : ℕ) :
    IsZero (P.singularCohomology (ModuleCat.of k k) k M n) := by
  have h₁ : Subsingleton (H M P.fst n) :=
    ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_isEmpty _ k M P.fst n)
  have hs : Subsingleton (R M P n) := subsingleton_of_forall_eq 0 fun y ↦ by
    have hy : forget M P n y = 0 := Subsingleton.elim _ _
    cases n with
    | zero => exact forget_zero_inj hy
    | succ n =>
      obtain ⟨z, rfl⟩ := lift_delta hy
      have h₂ : Subsingleton (H M P.snd n) :=
        ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_isEmpty _ k M P.snd n)
      rw [Subsingleton.elim z 0, map_zero]
  exact ModuleCat.isZero_of_subsingleton _

/-- **The Mayer–Vietoris step**: vanishing for the parts of two open sets and of their intersection
gives vanishing for the part of the union. -/
theorem isZero_pair_union (B : Set Y) {U V : Set Y} (hu : IsOpen U) (hv : IsOpen V) (i : ℕ)
    (hU : IsZero ((pairOn B U).singularCohomology (ModuleCat.of k k) k M (i + 1)))
    (hV : IsZero ((pairOn B V).singularCohomology (ModuleCat.of k k) k M (i + 1)))
    (hI : IsZero ((pairOn B (U ∩ V)).singularCohomology (ModuleCat.of k k) k M i)) :
    IsZero ((pairOn B (U ∪ V)).singularCohomology (ModuleCat.of k k) k M (i + 1)) := by
  have hC : IsOpen ((↑) ⁻¹' (U ∩ B) : Set ↥(U ∩ B ∪ V ∩ B)) := by
    convert hu.preimage continuous_subtype_val using 1
    ext x
    exact ⟨And.left, fun h ↦ ⟨h, x.2.elim And.right And.right⟩⟩
  have hD : IsOpen ((↑) ⁻¹' (V ∩ B) : Set ↥(U ∩ B ∪ V ∩ B)) := by
    convert hv.preimage continuous_subtype_val using 1
    ext x
    exact ⟨And.left, fun h ↦ ⟨h, x.2.elim And.right And.right⟩⟩
  have hs : pairOn B (U ∪ V) = TopPair.ofInclusion (X := TopCat.of Y)
      (union_subset_union (inter_subset_left : U ∩ B ⊆ U) (inter_subset_left : V ∩ B ⊆ V)) :=
    TopPair.ofInclusion_congr _ _ (union_inter_distrib_right U V B) rfl
  have hi : pairOn B (U ∩ V) = TopPair.ofInclusion (X := TopCat.of Y)
      (inter_subset_inter (inter_subset_left : U ∩ B ⊆ U) (inter_subset_left : V ∩ B ⊆ V)) :=
    TopPair.ofInclusion_congr _ _ (inter_inter_distrib_right U V B) rfl
  rw [hs]
  rw [hi] at hI
  apply (TopCat.singularCohomologyPairMayerVietoris_exact₁ (X := TopCat.of Y) (ModuleCat.of k k) k M
    inter_subset_left inter_subset_left (hu.preimage continuous_subtype_val)
    (hv.preimage continuous_subtype_val) hC hD i (i + 1) rfl).isZero_X₂
  · exact hI.eq_of_src _ _
  · apply biprod.hom_ext
    · exact hU.eq_of_tgt _ _
    · exact hV.eq_of_tgt _ _

/-- The pair `(Y, B)` is the pair of the part over all of `Y`. -/
theorem isZero_of_pairOn_univ (B : Set Y) (n : ℕ)
    (h : IsZero ((pairOn B univ).singularCohomology (ModuleCat.of k k) k M n)) :
    IsZero ((TopPair.ofSubset (X := TopCat.of Y) B).singularCohomology
      (ModuleCat.of k k) k M n) := by
  let e : ↥(univ ∩ B) ≃ₜ B := Homeomorph.setCongr (univ_inter B)
  let f : pairOn B univ ⟶ TopPair.ofSubset (X := TopCat.of Y) B :=
    TopPair.ofHom (TopCat.ofHom (Homeomorph.Set.univ Y).toHomotopyEquiv.toFun)
      (TopCat.ofHom e.toHomotopyEquiv.toFun) rfl
  have : IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := M) f n) :=
    TopPair.isIso_singularCohomologyMap_of_forall_isIso f
      (fun m ↦ (Homeomorph.Set.univ Y).toHomotopyEquiv.isIso_singularCohomologyMap _ k M m)
      (fun m ↦ e.toHomotopyEquiv.isIso_singularCohomologyMap _ k M m) n
  exact h.of_iso
    (asIso (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := M) f n))

namespace Presentation

variable (p : Presentation X Y) {A : Set X} {B : Set Y}
  (hB : ∀ (x : X) (t : ℝ), p.proj (x, t) ∈ B ↔ x ∈ A)

/-- The coordinates of a strip. -/
def stripHomeomorph {a b : ℝ} (h : b ≤ a + 1) : p.strip a b ≃ₜ X × Ioo a b :=
  (p.isOpenEmbedding_chart h).isEmbedding.toHomeomorph.symm

/-- The point with given coordinates. -/
theorem proj_stripHomeomorph {a b : ℝ} (h : b ≤ a + 1) (y : p.strip a b) :
    p.proj ((p.stripHomeomorph h y).1, (p.stripHomeomorph h y).2) = y :=
  congrArg Subtype.val ((p.isOpenEmbedding_chart h).isEmbedding.toHomeomorph.apply_symm_apply y)

include hB in
/-- The points of a strip over `B` are the points with coordinate in `A`. -/
theorem stripHomeomorph_mem {a b : ℝ} (h : b ≤ a + 1) (y : p.strip a b) :
    (p.stripHomeomorph h y).1 ∈ A ↔ (y : Y) ∈ B := by
  rw [← hB _ (p.stripHomeomorph h y).2, p.proj_stripHomeomorph h y]

/-- The coordinates of the part of a strip over `A`. -/
def stripPartHomeomorph {a b : ℝ} (h : b ≤ a + 1) : ↥(p.strip a b ∩ B) ≃ₜ A × Ioo a b where
  toFun y := (⟨(p.stripHomeomorph h ⟨y, y.2.1⟩).1, (p.stripHomeomorph_mem hB h _).2 y.2.2⟩,
    (p.stripHomeomorph h ⟨y, y.2.1⟩).2)
  invFun z := ⟨p.chart a b (z.1, z.2), mem_range_self _, (hB _ _).2 z.1.2⟩
  left_inv y := Subtype.ext (p.proj_stripHomeomorph h ⟨y, y.2.1⟩)
  right_inv z := by
    have hz : p.stripHomeomorph h ⟨p.chart a b (z.1, z.2), mem_range_self _⟩ = (z.1.1, z.2) :=
      (p.isOpenEmbedding_chart h).isEmbedding.toHomeomorph.symm_apply_apply (z.1.1, z.2)
    refine Prod.ext (Subtype.ext ?_) ?_
    · exact congrArg Prod.fst hz
    · change (p.stripHomeomorph h ⟨p.chart a b (z.1, z.2), mem_range_self _⟩).2 = z.2
      rw [hz]
  continuous_toFun := by
    have hc : Continuous fun y : ↥(p.strip a b ∩ B) ↦ p.stripHomeomorph h ⟨y, y.2.1⟩ :=
      (p.stripHomeomorph h).continuous.comp (continuous_subtype_val.subtype_mk _)
    exact (hc.fst.subtype_mk _).prodMk hc.snd
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact (p.isOpenEmbedding_chart h).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

include hB in
/-- The cohomology of a strip relative to its part over `A` is that of `(X, A)`. -/
theorem isZero_pair_strip {a b : ℝ} (hab : a < b) (h : b ≤ a + 1) (i : ℕ)
    (hX : IsZero ((TopPair.ofSubset (X := TopCat.of X) A).singularCohomology
      (ModuleCat.of k k) k M i)) :
    IsZero ((pairOn B (p.strip a b)).singularCohomology (ModuleCat.of k k) k M i) := by
  have : ContractibleSpace (Ioo a b) :=
    (convex_Ioo a b).contractibleSpace (nonempty_Ioo.mpr hab)
  let e := (p.stripHomeomorph h).toHomotopyEquiv.trans
    (ContinuousMap.HomotopyEquiv.prodContractible X (Ioo a b))
  let e' := (p.stripPartHomeomorph hB h).toHomotopyEquiv.trans
    (ContinuousMap.HomotopyEquiv.prodContractible A (Ioo a b))
  let c : C(p.strip a b, X) := ContinuousMap.fst.comp (p.stripHomeomorph h).toHomotopyEquiv.toFun
  let c' : C(↥(p.strip a b ∩ B), A) :=
    ContinuousMap.fst.comp (p.stripPartHomeomorph hB h).toHomotopyEquiv.toFun
  have he : e.toFun = c :=
    congrArg (ContinuousMap.comp · (p.stripHomeomorph h).toHomotopyEquiv.toFun)
      (ContinuousMap.HomotopyEquiv.prodContractible_toFun (X := X) (Y := Ioo a b))
  have he' : e'.toFun = c' :=
    congrArg (ContinuousMap.comp · (p.stripPartHomeomorph hB h).toHomotopyEquiv.toFun)
      (ContinuousMap.HomotopyEquiv.prodContractible_toFun (X := A) (Y := Ioo a b))
  let f : pairOn B (p.strip a b) ⟶ TopPair.ofSubset (X := TopCat.of X) A :=
    TopPair.ofHom (TopCat.ofHom c) (TopCat.ofHom c') rfl
  have hc (m : ℕ) : IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := M)
      (TopCat.ofHom c) m) := he ▸ e.isIso_singularCohomologyMap _ k M m
  have hc' (m : ℕ) : IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := M)
      (TopCat.ofHom c') m) := he' ▸ e'.isIso_singularCohomologyMap _ k M m
  have : IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := M) f i) :=
    TopPair.isIso_singularCohomologyMap_of_forall_isIso f hc hc' i
  exact hX.of_iso
    (asIso (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := M) f i)).symm

include p hB in
/-- **The bound for mapping tori**: if the cohomology of `(X, A)` vanishes in degrees `i` and
`i + 1`, with `i > 0`, the cohomology of `(Y, B)` vanishes in degree `i + 1`. -/
theorem isZero_pair_succ {i : ℕ} (hi : 0 < i)
    (h : IsZero ((TopPair.ofSubset (X := TopCat.of X) A).singularCohomology
      (ModuleCat.of k k) k M i))
    (h' : IsZero ((TopPair.ofSubset (X := TopCat.of X) A).singularCohomology
      (ModuleCat.of k k) k M (i + 1))) :
    IsZero ((TopPair.ofSubset (X := TopCat.of Y) B).singularCohomology
      (ModuleCat.of k k) k M (i + 1)) := by
  obtain _ | i := i
  · omega
  have ho : ∀ a b, b ≤ a + 1 → IsOpen (p.strip a b) :=
    fun _ _ h ↦ (p.isOpenEmbedding_chart h).isOpen_range
  have hI : IsZero ((pairOn B (p.strip 0 (1/2) ∩ p.strip (1/2) 1)).singularCohomology
      (ModuleCat.of k k) k M i) := by
    have h₀ : IsEmpty ↥(p.strip 0 (1/2) ∩ p.strip (1/2) 1) :=
      ⟨fun x ↦ disjoint_left.mp p.disjoint x.2.1 x.2.2⟩
    have h₁ : IsEmpty ↥(p.strip 0 (1/2) ∩ p.strip (1/2) 1 ∩ B) := ⟨fun x ↦ h₀.false ⟨x, x.2.1⟩⟩
    exact @isZero_of_isEmpty _ _ M (pairOn B (p.strip 0 (1/2) ∩ p.strip (1/2) 1)) h₀ h₁ i
  have hO := isZero_pair_union M B (ho 0 (1/2) (by norm_num)) (ho (1/2) 1 (by norm_num)) i
    (p.isZero_pair_strip M hB (by norm_num) (by norm_num) _ h)
    (p.isZero_pair_strip M hB (by norm_num) (by norm_num) _ h) hI
  rw [p.overlap] at hO
  have hY := isZero_pair_union M B (ho 0 1 (by norm_num)) (ho (-(1/2)) (1/2) (by norm_num)) (i + 1)
    (p.isZero_pair_strip M hB (by norm_num) (by norm_num) _ h')
    (p.isZero_pair_strip M hB (by norm_num) (by norm_num) _ h') hO
  rw [p.cover] at hY
  exact isZero_of_pairOn_univ M B _ hY

end Presentation

end TopComb.MappingTorus

namespace TopComb

variable {k : Type} [CommRing k] (M : ModuleCat.{0} k) (X : Type) [TopologicalSpace X]

/-- The part `(A × Z)/G` of the orbit space `(X × Z)/G` over an invariant subset `A` of `X`. -/
def orbitPart {G : Type} [Group G] {X : Type} [MulAction G X] (Z : Type) [MulAction G Z]
    (A : SubMulAction G X) : Set (Quotient (MulAction.orbitRel G (X × Z))) :=
  Quotient.mk (MulAction.orbitRel G (X × Z)) '' {z | z.1 ∈ A}

/-- The class of `(x, z)` lies over `A` if and only if `x ∈ A`. -/
theorem mk_mem_orbitPart {G : Type} [Group G] {X : Type} [MulAction G X] {Z : Type}
    [MulAction G Z] {A : SubMulAction G X} {x : X} {z : Z} :
    (Quotient.mk (MulAction.orbitRel G (X × Z)) (x, z) ∈ orbitPart Z A) ↔ x ∈ A := by
  refine ⟨fun ⟨y, hy, hyz⟩ ↦ ?_, fun h ↦ ⟨_, h, rfl⟩⟩
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact hyz))
  have hg' : g • x = y.1 := congrArg Prod.fst hg
  exact (A.smul_mem_iff' g).1 (hg'.symm ▸ hy)

/-- For a finite rotation group, passage from a pair to the orbit spaces of the products with the
circle raises the upper cohomological bound by at most one. -/
theorem RotationCircle.vanishing_orbit_pair (m : ℕ) [NeZero m]
    [MulAction (Multiplicative (ZMod m)) X] [ContinuousConstSMul (Multiplicative (ZMod m)) X]
    (A : SubMulAction (Multiplicative (ZMod m)) X) (n : ℕ)
    (h : ∀ i, n < i → Subsingleton ((TopPair.ofSubset (X := TopCat.of X)
      (A : Set X)).singularCohomology (ModuleCat.of k k) k M i))
    (j : ℕ) (hj : n + 1 < j) :
    Subsingleton ((TopPair.ofSubset (X := TopCat.of (RotationCircle.Orbit m X))
      (orbitPart (RotationCircle m) A)).singularCohomology (ModuleCat.of k k) k M j) := by
  obtain _ | i := j
  · omega
  have hi := h i (by omega)
  have hi' := h (i + 1) (by omega)
  exact ModuleCat.subsingleton_of_isZero ((RotationCircle.presentation m X).isZero_pair_succ M
    (A := (A : Set X)) (B := orbitPart (RotationCircle m) A) (fun _ _ ↦ mk_mem_orbitPart) (i := i)
    (by omega) (ModuleCat.isZero_of_subsingleton _) (ModuleCat.isZero_of_subsingleton _))

/-- For the action of the whole circle, the cohomology of the pair of orbit spaces of the products
with the circle vanishes in the same degrees as that of `(X, A)`. -/
theorem vanishing_circle_orbit_pair [MulAction Circle X] [ContinuousSMul Circle X]
    (A : SubMulAction Circle X) (i : ℕ)
    (h : Subsingleton ((TopPair.ofSubset (X := TopCat.of X) (A : Set X)).singularCohomology
      (ModuleCat.of k k) k M i)) :
    Subsingleton ((TopPair.ofSubset (X := TopCat.of (Quotient (MulAction.orbitRel Circle
      (X × Circle)))) (orbitPart Circle A)).singularCohomology (ModuleCat.of k k) k M i) := by
  let e : TopPair.ofSubset (X := TopCat.of (Quotient (MulAction.orbitRel Circle (X × Circle))))
      (orbitPart Circle A) ≅ TopPair.ofSubset (X := TopCat.of X) (A : Set X) :=
    TopPair.ofSubsetIso (diagonalOrbitHomeomorph Circle X) fun q ↦ by
      obtain ⟨⟨x, g⟩, rfl⟩ := Quotient.mk_surjective q
      exact mk_mem_orbitPart.trans (A.smul_mem_iff' g⁻¹).symm
  have he : IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := M)
      e.hom i) :=
    ⟨TopPair.singularCohomologyMap e.inv i, by
      rw [← TopPair.singularCohomologyMap_comp, e.inv_hom_id, TopPair.singularCohomologyMap_id], by
      rw [← TopPair.singularCohomologyMap_comp, e.hom_inv_id, TopPair.singularCohomologyMap_id]⟩
  exact ModuleCat.subsingleton_of_isZero ((ModuleCat.isZero_of_subsingleton _).of_iso
    (asIso (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := M) e.hom i)).symm)

end TopComb
