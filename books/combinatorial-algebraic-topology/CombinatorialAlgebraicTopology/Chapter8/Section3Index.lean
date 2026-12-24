module

public import CombinatorialAlgebraicTopology.Chapter8.CharacteristicClasses
public import TopComb.Cohomology.Projective.RealGenerators
public import TopComb.Covering.FreeCellularAction
public import TopComb.GCW.FreeExtension
public import TopComb.Index.GIndexIntUnits
public import TopComb.Index.HomologyTests
public import TopComb.Index.Relations

/-!
# Chapter 8, Section 3: Stiefel–Whitney classes, index, coindex and height

D. N. Kozlov, *Combinatorial Algebraic Topology*, Subsections 8.2.4 and 8.3.1–8.3.3, pp. 121–124.

The group `ℤ₂` is the group `ℤˣ` of the units of the integers. A `ℤ₂`-space is a Hausdorff space `X`
with a free action of `ℤˣ` by continuous maps, `[IsCancelSMul ℤˣ X]`; the involution is
`x ↦ (-1 : ℤˣ) • x`. The space `X/ℤ₂` is `Z2.Orbits X`, and `Height.H B k` is the singular
cohomology group `H^k(B; ℤ₂)`. The sphere `Sⁿ_a` with the antipodal action is `Examples.Sphere n`.
The class `ϖ₁(X)` is the class `w₁` of the double cover `X → X/ℤ₂`, and its power `ϖ₁^k(X)` is
`Z2.w₁Power X k`, with `ϖ₁^0(X) = 1`. -/

@[expose] public section

open Set Topology Topology.RelCWComplex CategoryTheory TauCeti
open TopComb TopComb.Examples TopComb.Height TopComb.Height.DoubleCover TopComb.MilnorJoin

universe u v

namespace CombinatorialAlgebraicTopology

section StiefelWhitney

variable {X Y : Type} [TopologicalSpace X] [MulAction ℤˣ X] [T2Space X] [ContinuousConstSMul ℤˣ X]
  [IsCancelSMul ℤˣ X] [TopologicalSpace Y] [MulAction ℤˣ Y] [T2Space Y] [ContinuousConstSMul ℤˣ Y]
  [IsCancelSMul ℤˣ Y]

/-- **Definition 8.21** (p. 121): let `z` be the nonzero class in `H¹(𝐁ℤ₂; ℤ₂)`. The
Stiefel–Whitney class `ϖ₁(X)` of a `ℤ₂`-space `X` is the image of `z` under the map
`(w/ℤ₂)^* : H¹(𝐁ℤ₂; ℤ₂) → H¹(X/ℤ₂; ℤ₂)` for every `ℤ₂`-map `w : X → 𝐄ℤ₂`. -/
theorem definition_8_21 [ContinuousSMul ℤˣ X] (hX : IsNumerablePrincipal ℤˣ X)
    (w : EquivariantMap ℤˣ X (universalGSpace ℤˣ)) {z : H (classifyingSpace ℤˣ) 1} (hz : z ≠ 0) :
    TopCat.singularCohomologyMap (TopCat.ofHom (quotientMap hX w)) 1 z = Z2.w₁Power X 1 := by
  rw [← definition_8_19_eq hX w 1 z]
  exact section_8_2_4_w₁ Z2.isQuotientCoveringMap_orbitMap hX hz

/-- **Functoriality of the Stiefel–Whitney class** (p. 121): for a `ℤ₂`-map `φ : X → Y` the class
`ϖ₁(X)` is the image of `ϖ₁(Y)` under the map `(φ/ℤ₂)^*`. -/
theorem section_8_2_4_functoriality (φ : EquivariantMap ℤˣ X Y) :
    TopCat.singularCohomologyMap (TopCat.ofHom φ.orbitMap) 1 (Z2.w₁Power Y 1) =
      Z2.w₁Power X 1 :=
  w₁_natural _ _ φ.toContinuousMap φ.orbitMap (fun x => (φ.orbitMap_mk x).symm)
    fun x => φ.map_smul' (-1) x

/-- **The Stiefel–Whitney classes of the spheres** (p. 121): the power `ϖ₁^k(Sⁿ_a)` is different
from zero if and only if `k ≤ n`. In particular `ϖ₁(S⁰_a) = 0`. -/
theorem section_8_2_4_spheres (n k : ℕ) : Z2.w₁Power (Sphere n) k ≠ 0 ↔ k ≤ n := by
  rw [Z2.w₁Power_ne_zero_iff, ← Z2.le_ht_iff, Z2.ht_sphere]
  exact_mod_cast Iff.rfl

/-- The double cover `Sⁿ_a → ℝPⁿ` with the antipodal action. -/
noncomputable def sphereCover (n : ℕ) : C(Sphere n, RealProjectiveSpace n) :=
  ⟨RealProjectiveSpace.mk n, (RealProjectiveSpace.isQuotientCoveringMap_mk n).continuous⟩

/-- **The class `ϖ₁(Sⁿ_a)` as a generator** (p. 121): the space `Sⁿ_a/ℤ₂` is the real projective
space `ℝPⁿ`, and for `n ≥ 1` the class `ϖ₁` of the double cover `Sⁿ_a → ℝPⁿ` is the only element of
`H¹(ℝPⁿ; ℤ₂)` different from zero. -/
theorem section_8_2_4_generator_sphere {n : ℕ} (hn : 1 ≤ n) (z : H (RealProjectiveSpace n) 1) :
    z ≠ 0 ↔ z = w₁ (p := sphereCover n) (RealProjectiveSpace.isQuotientCoveringMap_mk n) := by
  have hq : IsQuotientCoveringMap (sphereCover n) ℤˣ :=
    RealProjectiveSpace.isQuotientCoveringMap_mk n
  change z ≠ 0 ↔ z = w₁ hq
  have h0 : w₁ hq ≠ 0 := ((Z2.heightGE_iff_of_cover hq).1
    (Z2.le_ht_iff.1 ((Z2.ht_sphere n).ge.trans' (by exact_mod_cast hn)))).2 0 Nat.zero_lt_one
  have hcard : Nat.card (H (RealProjectiveSpace n) 1) = 2 := by
    have h := Geometry.real_projective_cohomology_card n 1
    rw [ite_eq_left hn] at h
    exact (Nat.card_congr
      (Geometry.modTwoCohomologyEquiv (TopCat.of (RealProjectiveSpace n)) 1).toEquiv).symm.trans h
  obtain ⟨a, b, -, hab⟩ := Nat.card_eq_two_iff.1 hcard
  have key (x : H (RealProjectiveSpace n) 1) : x = a ∨ x = b := by
    simpa using hab.symm.subset (mem_univ x)
  refine ⟨fun hz => ?_, fun hz => hz ▸ h0⟩
  rcases key z with h1 | h1 <;> rcases key (w₁ hq) with h2 | h2 <;> rcases key 0 with h3 | h3
  all_goals first
    | exact h1.trans h2.symm
    | exact (hz (h1.trans h3.symm)).elim
    | exact (h0 (h2.trans h3.symm)).elim

end StiefelWhitney

/-! ### The Borsuk–Ulam theorem, index and coindex -/

/-- **Theorem 8.22** (p. 122), the Borsuk–Ulam theorem: if there is a `ℤ₂`-map from `Sⁿ_a` to
`Sᵐ_a`, then `n ≤ m`. -/
theorem theorem_8_22 {n m : ℕ} (φ : EquivariantMap ℤˣ (Sphere n) (Sphere m)) : n ≤ m :=
  Z2.le_of_indexLE_sphere (Z2.indexLE_iff_nonempty_equivariantMap_sphere.2 ⟨φ⟩)

section Index

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [MulAction ℤˣ X]
  [ContinuousConstSMul ℤˣ X] [TopologicalSpace Y] [MulAction ℤˣ Y]

omit [ContinuousConstSMul ℤˣ X] in
/-- **Definition 8.23** (p. 122), the index. For a nonempty space `X`, `Ind X` is the smallest
number `n` for which there is a `ℤ₂`-map from `X` to `Sⁿ_a`: such a map exists if and only if
`Ind X ≤ n`, and `Ind X = ∞` if and only if there is no such map for any `n`. The index of the empty
space is `⊥`, which stands for `-1`. -/
theorem definition_8_23_index :
    (∀ n : ℕ, Z2.ind X ≤ n ↔ Nonempty (EquivariantMap ℤˣ X (Sphere n))) ∧
    (Z2.ind X = ⊤ ↔ Nonempty X ∧ ∀ n : ℕ, IsEmpty (EquivariantMap ℤˣ X (Sphere n))) ∧
    (Z2.ind X = ⊥ ↔ IsEmpty X) := by
  refine ⟨fun n => Z2.ind_le_iff.trans Z2.indexLE_iff_nonempty_equivariantMap_sphere, ?_,
    Z2.ind_eq_bot_iff⟩
  rw [Z2.ind_eq_top_iff]
  simp only [Z2.indexLE_iff_nonempty_equivariantMap_sphere, not_nonempty_iff]

/-- **Definition 8.23** (p. 122), the coindex. For a nonempty space `X`, `Coind X` is the largest
number `n` for which there is a `ℤ₂`-map from `Sⁿ_a` to `X`: such a map exists if and only if
`n ≤ Coind X`, and `Coind X = ∞` if and only if there is such a map for every `n`. The coindex of
the empty space is `⊥`, which stands for `-1`. -/
theorem definition_8_23_coindex :
    (∀ n : ℕ, (n : WithBot ℕ∞) ≤ Z2.coind X ↔ Nonempty (EquivariantMap ℤˣ (Sphere n) X)) ∧
    (Z2.coind X = ⊤ ↔ ∀ n : ℕ, Nonempty (EquivariantMap ℤˣ (Sphere n) X)) ∧
    (Z2.coind X = ⊥ ↔ IsEmpty X) := by
  refine ⟨fun n => Z2.le_coind_iff.trans Z2.coindexGE_iff_nonempty_equivariantMap_sphere, ?_,
    Z2.coind_eq_bot_iff⟩
  rw [Z2.coind_eq_top_iff]
  simp only [Z2.coindexGE_iff_nonempty_equivariantMap_sphere]

/-- **The inequality `Coind X ≤ Ind Y`** (p. 122) for spaces `X` and `Y` with a `ℤ₂`-map
`γ : X → Y`. In particular `Coind X ≤ Ind X`. -/
theorem section_8_3_1_coind_le_ind (γ : EquivariantMap ℤˣ X Y) :
    Z2.coind X ≤ Z2.ind Y ∧ Z2.coind X ≤ Z2.ind X :=
  ⟨Z2.coind_le_ind.trans (Z2.ind_le_of_equivariantMap γ), Z2.coind_le_ind⟩

end Index

/-! ### The height -/

section Height

variable {X Y : Type} [TopologicalSpace X] [MulAction ℤˣ X] [T2Space X] [ContinuousConstSMul ℤˣ X]
  [IsCancelSMul ℤˣ X] [TopologicalSpace Y] [MulAction ℤˣ Y] [T2Space Y] [ContinuousConstSMul ℤˣ Y]
  [IsCancelSMul ℤˣ Y]

/-- **Definition 8.24** (p. 123): the Stiefel–Whitney height `h(X)` of a nonempty `ℤ₂`-space is the
largest number `h` with `ϖ₁^h(X) ≠ 0`: the power `ϖ₁^k(X)` is different from zero if and only if
`k ≤ h(X)`, and the height is infinite if and only if no power is zero. The height of the empty
space is `⊥`, which stands for `-1`. -/
theorem definition_8_24 :
    (∀ k : ℕ, Z2.w₁Power X k ≠ 0 ↔ (k : WithBot ℕ∞) ≤ Z2.ht X) ∧
    (Z2.ht X = ⊤ ↔ ∀ k : ℕ, Z2.w₁Power X k ≠ 0) ∧ (Z2.ht X = ⊥ ↔ IsEmpty X) := by
  refine ⟨fun k => Z2.w₁Power_ne_zero_iff.trans Z2.le_ht_iff.symm, ?_, Z2.ht_eq_bot_iff⟩
  rw [Z2.ht_eq_top_iff]
  exact forall_congr' fun k => Z2.w₁Power_ne_zero_iff.symm

/-- **The height of the sphere** (p. 123): `h(Sⁿ_a) = n`. -/
theorem section_8_3_2_sphere (n : ℕ) : Z2.ht (Sphere n) = n :=
  Z2.ht_sphere n

/-- **The inequalities for the height** (p. 123): if there is a `ℤ₂`-map from `X` to `Y`, then
`h(X) ≤ h(Y)`; and `Coind X ≤ h(X) ≤ Ind X`. -/
theorem section_8_3_2_inequalities :
    (∀ _ : EquivariantMap ℤˣ X Y, Z2.ht X ≤ Z2.ht Y) ∧
      Z2.coind X ≤ Z2.ht X ∧ Z2.ht X ≤ Z2.ind X :=
  ⟨Z2.ht_le_of_equivariantMap, Z2.coind_le_ht, Z2.ht_le_ind⟩

/-- **Spaces with `ϖ₁(X) = 0`** (p. 123): `ϖ₁(X)` is zero if and only if the involution maps no path
component of `X` onto itself, that is, no point `x` can be joined to `-x` by a path. -/
theorem section_8_3_2_components :
    Z2.w₁Power X 1 = 0 ↔ ∀ x : X, ¬ Joined x ((-1 : ℤˣ) • x) := by
  have hp : IsQuotientCoveringMap (Z2.orbitMap X) ℤˣ := Z2.isQuotientCoveringMap_orbitMap
  change w₁ hp = 0 ↔ _
  refine ⟨fun h x hx => w₁_ne_zero_of_joined hp hx h, fun h => ?_⟩
  classical
  let c (x : X) : ZerothHomotopy X := Quotient.mk (pathSetoid X) x
  have hc {x y : X} (hxy : Joined x y) : c x = c y := Quotient.sound hxy
  have hn {x y : X} (hxy : Joined x y) : Joined ((-1 : ℤˣ) • x) ((-1 : ℤˣ) • y) :=
    hxy.map (continuous_const_smul (-1 : ℤˣ))
  have hneg (x : X) : (-1 : ℤˣ) • (-1 : ℤˣ) • x = x := by rw [smul_smul]; simp
  let l : Label X := ⟨fun x => if WellOrderingRel (c x) (c ((-1 : ℤˣ) • x)) then 0 else 1, by
    intro x
    rw [hneg]
    have hne : c x ≠ c ((-1 : ℤˣ) • x) := fun hx => h x (Quotient.exact hx)
    rcases trichotomous_of WellOrderingRel (c x) (c ((-1 : ℤˣ) • x)) with h1 | h1 | h1
    · rw [ite_eq_left h1, ite_eq_right (asymm_of WellOrderingRel h1), zero_add]
    · exact (hne h1).elim
    · rw [ite_eq_left h1, ite_eq_right (asymm_of WellOrderingRel h1)]
      rfl⟩
  have hl {x y : X} (hxy : Joined x y) : l.value x = l.value y := by
    change (if _ then _ else _) = if _ then _ else _
    rw [hc hxy, hc (hn hxy)]
  rw [← class_eq_w₁ hp l]
  refine (cob _ (cocycle hp l)).2 ⟨fun _ => 0, fun s => ?_⟩
  obtain ⟨t, rfl⟩ := simplex_surj hp 1 s
  rw [edge_cocycle, parity_lift, hl ⟨TauCeti.TopCat.path₁ t⟩, sub_self, sub_self]

end Height

/-! ### Connectivity -/

/-- **Proposition 8.25** (p. 123). Let `X` be a CW complex with a free cellular action of `ℤ₂` and
with cells of dimension at most `k` only, and let `Y` be a `(k - 1)`-connected space with an action
of `ℤ₂`, where `k ≥ 0`. Let `ψ` be a `ℤ₂`-map to `Y` from the union of the cells of `X` of dimension
less than `m`; for `m = d + 1` this is the skeleton `X^{(d)}`, and for `m = 0` it is empty. Then
there is a `ℤ₂`-map `φ : X → Y` that extends `ψ`. -/
theorem proposition_8_25 {X : Type u} {Y : Type v} [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] [MulAction ℤˣ X] [ContinuousConstSMul ℤˣ X] [IsCancelSMul ℤˣ X]
    (hsk : ∀ n : ℕ, ∀ x ∈ (skeletonLT (univ : Set X) n : Set X),
      (-1 : ℤˣ) • x ∈ (skeletonLT (univ : Set X) n : Set X))
    [TopologicalSpace Y] [MulAction ℤˣ Y] [ContinuousConstSMul ℤˣ Y] {k : ℕ}
    (hdim : ∀ n, k < n → IsEmpty (cell (univ : Set X) n)) (hY : ConnGE Y ((k : ℤ) - 1)) (m : ℕ)
    (ψ : C((skeletonLT (univ : Set X) m : Set X), Y))
    (hψ : ∀ x : (skeletonLT (univ : Set X) m : Set X),
      ψ ⟨(-1 : ℤˣ) • (x : X), hsk m x x.2⟩ = (-1 : ℤˣ) • ψ x) :
    ∃ φ : EquivariantMap ℤˣ X Y, ∀ x : (skeletonLT (univ : Set X) m : Set X), φ x = ψ x := by
  have hfree : IsFreeAction ℤˣ X :=
    (isFreeAction_iff_isCancelSMul ℤˣ X).2 inferInstance
  have : ContinuousSMul ℤˣ X :=
    ⟨continuous_prod_of_discrete_left.2 fun g => continuous_const_smul g⟩
  have : ContinuousSMul ℤˣ Y :=
    ⟨continuous_prod_of_discrete_left.2 fun g => continuous_const_smul g⟩
  have hsk' : ∀ (g : ℤˣ) (n : ℕ), ∀ x ∈ (skeletonLT (univ : Set X) n : Set X),
      g • x ∈ (skeletonLT (univ : Set X) n : Set X) := by
    intro g n x hx
    rcases Int.units_eq_one_or g with rfl | rfl
    · rwa [one_smul]
    · exact hsk n x hx
  let D : Subcomplex (univ : Set X) := skeletonLT (univ : Set X) m
  let K := (hfree.isCellularAction hsk').toRelGCWComplex D fun g x hx => hsk' g m x hx
  have hne : Nonempty Y := hY.nonempty (by omega)
  have hY' : ∀ i < k, ∀ y : Y, Subsingleton (HomotopyGroup (Fin i) Y y) := by
    intro i hi y
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hN : TopologicalSpace.IsNConnected j Y := by
      rw [← connGE_natCast_iff]
      simpa using hY
    exact hN.subsingleton_homotopyGroup (Nat.lt_succ_iff.1 hi) y
  have hK : K.skeletonLT (k + 1) = univ := by
    refine eq_univ_of_forall fun x => ?_
    change x ∈ (D : Set X) ∪ (skeletonLT (univ : Set X) ((k + 1 : ℕ) : ℕ∞) : Set X)
    refine Or.inr ?_
    have hx : x ∈ ⋃ (n : ℕ) (j : cell (univ : Set X) n), openCell n j := by
      rw [CWComplex.iUnion_openCell_eq_complex]
      exact mem_univ x
    obtain ⟨n, j, hj⟩ := mem_iUnion₂.1 hx
    refine CWComplex.mem_skeletonLT_iff.2 ⟨n, ?_, j, hj⟩
    have : n ≤ k := not_lt.1 fun hn => (hdim n hn).false j
    exact_mod_cast Nat.lt_succ_of_le this
  classical
  let κ : X → Y := fun x => if hx : x ∈ (D : Set X) then ψ ⟨x, hx⟩ else hne.some
  have hκ (x : (D : Set X)) : κ x = ψ x := dite_eq_left x.2
  obtain ⟨L, h1, h2, h3⟩ := K.exists_extend_of_free
    (fun x _ _ => (Subgroup.eq_bot_iff_forall _).2 fun g hg => hfree hg) hK hY' κ
    (continuousOn_iff_continuous_domRestrict.2 (ψ.continuous.congr fun x => (hκ x).symm)) (by
      intro g a ha
      rcases Int.units_eq_one_or g with rfl | rfl
      · rw [one_smul, one_smul]
      · rw [hκ ⟨a, ha⟩]
        exact (hκ ⟨(-1 : ℤˣ) • a, hsk m a ha⟩).trans (hψ ⟨a, ha⟩))
  exact ⟨⟨⟨L, continuousOn_univ.1 h1⟩, fun g x => h2 g x (mem_univ x)⟩,
    fun x => (h3 x x.2).trans (hκ x)⟩

/-- **Corollary 8.26** (p. 124). Let `X` be a `ℤ₂`-space that is `(k - 1)`-connected, for some
`k ≥ 0`. Then there is a `ℤ₂`-map from `Sᵏ_a` to `X`, and `ϖ₁^k(X) ≠ 0`. -/
theorem corollary_8_26 {X : Type} [TopologicalSpace X] [MulAction ℤˣ X] [T2Space X]
    [ContinuousConstSMul ℤˣ X] [IsCancelSMul ℤˣ X] {k : ℕ} (h : ConnGE X ((k : ℤ) - 1)) :
    Nonempty (EquivariantMap ℤˣ (Sphere k) X) ∧ Z2.w₁Power X k ≠ 0 :=
  ⟨Z2.coindexGE_iff_nonempty_equivariantMap_sphere.1 h.coindexGE,
    Z2.w₁Power_ne_zero_iff.2 h.heightGE⟩

end CombinatorialAlgebraicTopology
