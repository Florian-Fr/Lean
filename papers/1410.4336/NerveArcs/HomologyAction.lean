module

public import NerveArcs.EvenGenerators
public import NerveArcs.PolytopeEquivalence
public import TauCeti.AlgebraicTopology.Singular.Sphere

/-!
# The dihedral action on homology

Section 7 of arXiv:1410.4336: the action of `D_{2n}` on the homology of `N(n, k)`, with
`g = r 1 : x ↦ x + 1` and `ε = sr 0 : x ↦ -x` (`NerveArcs.dihedralPerm`).

* `NerveArcs.dihedralRedHom`: the induced action on reduced simplicial homology, through the
  signed chain maps of `TopComb.SetChain.chainMap`.
* `NerveArcs.proposition_7_2`: Proposition 7.2, `g αᵢ = α_{i+1}` and
  `ε αᵢ = (-1)^{l+1} α_{-i-1}`; the key step is `εΔ = (-1)^{l+1} g⁻¹Δ` for oriented simplices
  (`chainMap_neg_delta`).
* `NerveArcs.dihedralRealization`: the action `|h|` of `h ∈ D_{2n}` on the realization
  `|N(n, k)|`.
* `NerveArcs.blockRot`, `NerveArcs.blockRefl`: the block rotation `R` and the reflection `E` of
  `ℝ^{2d}`, which move the points `γ̃_{2d}(v/n)` as `g` and `ε` move `v`.
* `NerveArcs.proposition_7_3`: Proposition 7.3, in singular homology of the realization:
  `H_{2l+1}(N(n, k)) ≅ ℤ`, `g` acts as the identity and `ε` as `(-1)^{l+1}`. The map `f` of
  Theorem 5.9 is an isomorphism on `H_{2l+1}` to `ℝ^{2l+2} ∖ {0}` and intertwines `g`, `ε` with
  `R`, `E`; `R` is homotopic to the identity through rotations, and `E` acts by the sign of its
  determinant.
-/

@[expose] public section

noncomputable section

open Finset Finsupp TopComb.SetChain TopComb.Nerve TopComb.Nerve.Circular
open Fin.NatCast Fin.CommRing AbstractSimplicialComplex

namespace NerveArcs

variable {n k l : ℕ} [NeZero n]

/-- The action of `h ∈ D_{2n}` on `H̃_d(N(n, k); ℤ)`, induced by the vertex map
`dihedralPerm n h` with the orientation signs of `TopComb.SetChain.chainMap`. -/
def dihedralRedHom (n k : ℕ) [NeZero n] (h : DihedralGroup n) (d : ℕ) :
    RedHom ℤ (nerveFaces n k) d →ₗ[ℤ] RedHom ℤ (nerveFaces n k) d :=
  RedHom.map (dihedralPerm n h).injective (fun _ hs => image_dihedralPerm_mem h hs) d

theorem dihedralPerm_r_one : ⇑(dihedralPerm n (.r 1)) = rot n 1 := by
  rw [rot, Int.cast_one]

theorem dihedralPerm_sr_zero (x : Fin n) : dihedralPerm n (.sr 0) x = -x := by
  rw [dihedralPerm_sr, map_zero, sub_zero]

theorem dihedralPerm_sr_zero_comp_rot (i : ℤ) :
    ⇑(dihedralPerm n (.sr 0)) ∘ rot n i = rot n (-i) ∘ ⇑(dihedralPerm n (.sr 0)) := by
  funext x
  simp only [Function.comp_apply, dihedralPerm_sr_zero, rot_apply, Int.cast_neg]
  ring

section Regime

variable {q : ℕ} (hn : n = k + q) (hk : k = l * q)
include hn hk

/-- **`εΔ = (-1)^{l+1} g⁻¹Δ`** as oriented simplices: `εΔ = [0, -1, -(n-k), -(n-k)-1, …]` is
`g⁻¹Δ = [-1, 0, n-k-1, n-k, …, l(n-k)-1, l(n-k)]` with the two vertices of each of the `l + 1`
pairs exchanged and the pairs reordered. -/
theorem chainMap_neg_delta :
    chainMap ℤ (dihedralPerm n (.sr 0)) (delta n k l) =
      (-1) ^ (l + 1) • chainMap ℤ (rot n (-1)) (delta n k l) := by
  set F : ℕ → Fin n × Fin n := fun j => (((j * q : ℕ) : Fin n), ((j * q : ℕ) : Fin n) - 1)
  set g : Fin n × Fin n → List (Fin n) := fun p => [p.1, p.2]
  set E : ℕ → Fin n × Fin n := fun j => (-((j * q : ℕ) : Fin n), -((j * q : ℕ) : Fin n) - 1)
  have hε : (deltaList n k l).map (dihedralPerm n (.sr 0)) =
      ((List.range (l + 1)).map E).flatMap g := by
    rw [deltaList, deltaPairs_eq hn]
    simp only [E, g, List.map_flatMap, List.flatMap_map, List.map_cons, List.map_nil,
      dihedralPerm_sr_zero]
    congr 1
    funext a
    simp only [List.cons.injEq, and_true, true_and]
    push_cast
    ring
  have hr : (deltaList n k l).map (rot n (-1)) =
      ((List.range (l + 1)).map F).flatMap fun p => [p.2, p.1] := by
    rw [deltaList, deltaPairs_eq hn]
    simp only [F, List.map_flatMap, List.flatMap_map, List.map_cons, List.map_nil, rot_apply]
    congr 1
    funext a
    simp only [List.cons.injEq, and_true]
    push_cast
    constructor <;> ring
  have hE : ∀ j < l, E (j + 1) = F (l - j) := fun j hj => by
    have h0 : (((j + 1) * q : ℕ) : Fin n) + (((l - j) * q : ℕ) : Fin n) = 0 := by
      rw [← Nat.cast_add, ← add_mul, show j + 1 + (l - j) = l + 1 by omega,
        show (l + 1) * q = n by rw [hn, hk]; ring, Fin.natCast_self]
    simp only [E, F, eq_neg_of_add_eq_zero_right h0]
  have hperm : ((List.range (l + 1)).map E).Perm ((List.range (l + 1)).map F) := by
    rw [List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map, List.map_map]
    have hE0 : E 0 = F 0 := by simp [E, F]
    rw [hE0]
    refine List.Perm.cons _ ?_
    rw [List.map_congr_left (fun j hj => by
      simp only [Function.comp_apply]
      exact hE j (List.mem_range.1 hj))]
    have : (List.range l).map (fun j => F (l - j)) =
        ((List.range l).map fun j => F (j + 1)).reverse := by
      have h1 : (List.range l).map (fun j => F (j + 1)) = (List.range' 1 l).map F := by
        rw [List.range'_eq_map_range, List.map_map]
        congr 1
        funext j
        simp [add_comm]
      rw [h1, ← List.map_reverse, List.reverse_range', List.map_map]
      congr 1
      funext j
      simp only [Function.comp_apply]
      congr 1
      omega
    rw [this]
    exact List.reverse_perm _
  rw [delta, chainMap_oriented, chainMap_oriented, hε, hr, oriented_flatten_swap, List.length_map,
    List.length_range, smul_smul, ← pow_add, ← two_mul, pow_mul]
  simp only [neg_one_sq, one_pow, one_smul]
  exact oriented_flatten_perm ℤ hperm

end Regime

/-- **Proposition 7.2** of arXiv:1410.4336. Suppose `k/n = l/(l+1)` for some `l ≥ 0`. Then the
action of `D_{2n}` on the
classes `αᵢ ∈ H̃_{2l}(N(n, k); ℤ)` is `g αᵢ = α_{i+1}` and `ε αᵢ = (-1)^{l+1} α_{-i-1}`, where
`g = r 1 : x ↦ x + 1` and `ε = sr 0 : x ↦ -x`. -/
theorem proposition_7_2 (h : k * (l + 1) = l * n) (i : ℤ) :
    dihedralRedHom n k (.r 1) (2 * l) (alphaClass h i) = alphaClass h (i + 1) ∧
      dihedralRedHom n k (.sr 0) (2 * l) (alphaClass h i) =
        (-1 : ℤ) ^ (l + 1) • alphaClass h (-i - 1) := by
  obtain ⟨-, hn, hk'⟩ := regime_eq' h
  constructor
  · rw [dihedralRedHom, alphaClass, RedHom.map_homClass, alphaClass]
    congr 1
    apply Subtype.ext
    change chainMap ℤ (dihedralPerm n (.r 1)) (alphaCycle n k l i) = alphaCycle n k l (i + 1)
    rw [dihedralPerm_r_one, alphaCycle, alphaCycle, chainMap_comp, rot_comp, add_comm]
  · rw [dihedralRedHom, alphaClass, RedHom.map_homClass, alphaClass, ← map_zsmul]
    congr 1
    apply Subtype.ext
    change chainMap ℤ (dihedralPerm n (.sr 0)) (alphaCycle n k l i) =
      (-1 : ℤ) ^ (l + 1) • alphaCycle n k l (-i - 1)
    rw [alphaCycle, alphaCycle, chainMap_comp, dihedralPerm_sr_zero_comp_rot, ← chainMap_comp,
      ← bd_chainMap ℤ (dihedralPerm n _).injective, chainMap_neg_delta hn hk', map_smul,
      map_smul, bd_chainMap ℤ (rot_injective _), chainMap_comp, rot_comp, sub_eq_add_neg,
      add_comm (-i)]

/-! ### Rotation and reflection of the trigonometric moment curve -/

section Trig

open Real

variable {d : ℕ}

/-- The other coordinate of the same block `{2j, 2j+1}` of `ℝ^{2d}`. -/
def partner (i : Fin (2 * d)) : Fin (2 * d) :=
  ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1, by split_ifs <;> omega⟩

theorem partner_partner (i : Fin (2 * d)) : partner (partner i) = i := by
  apply Fin.ext
  simp only [partner]
  split_ifs <;> omega

theorem partner_div (i : Fin (2 * d)) : (partner i).val / 2 = i.val / 2 := by
  simp only [partner]
  split_ifs <;> omega

theorem partner_mod (i : Fin (2 * d)) : (partner i).val % 2 = 0 ↔ ¬ i.val % 2 = 0 := by
  simp only [partner]
  split_ifs <;> omega

variable (d) in
/-- The rotation angle `2π (j + 1) s` of the block `j` of coordinate `i`. -/
def blockAngle (s : ℝ) (i : Fin (2 * d)) : ℝ := 2 * π * ((i.val / 2 + 1 : ℕ) : ℝ) * s

theorem blockAngle_partner (s : ℝ) (i : Fin (2 * d)) :
    blockAngle d s (partner i) = blockAngle d s i := by
  rw [blockAngle, blockAngle, partner_div]

/-- The sign `-1` on the first and `+1` on the second coordinate of a block. -/
def blockSign (i : Fin (2 * d)) : ℝ := if i.val % 2 = 0 then -1 else 1

variable (d) in
/-- The block rotation `R_s = ω_{s} ⊕ ω_{2s} ⊕ ⋯ ⊕ ω_{ds}` of `ℝ^{2d}` by the angles `2π j s`;
`R_{1/n}` is the rotation `R` of Proposition 7.3. -/
def blockRot (s : ℝ) : EuclideanSpace ℝ (Fin (2 * d)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * d)) where
  toFun x := WithLp.toLp 2 fun i =>
    cos (blockAngle d s i) * x i + blockSign i * sin (blockAngle d s i) * x (partner i)
  map_add' x y := by
    ext i
    simp only [PiLp.add_apply]
    ring
  map_smul' c x := by
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem blockRot_apply (s : ℝ) (x : EuclideanSpace ℝ (Fin (2 * d))) (i : Fin (2 * d)) :
    blockRot d s x i =
      cos (blockAngle d s i) * x i + blockSign i * sin (blockAngle d s i) * x (partner i) :=
  rfl

/-- `R_s γ̃(t) = γ̃(t + s)`. -/
theorem blockRot_trigMomentCurve (s t : ℝ) :
    blockRot d s (TopComb.Circle.trigMomentCurve d t) =
      TopComb.Circle.trigMomentCurve d (t + s) := by
  ext i
  rw [blockRot_apply]
  simp only [TopComb.Circle.trigMomentCurve, PiLp.toLp_apply, blockAngle, blockSign, partner_div]
  by_cases h : i.val % 2 = 0
  · simp only [h, ite_true, (partner_mod i).not.2 (not_not.2 h), ite_false]
    rw [show (2 : ℝ) * π * ((i.val / 2 + 1 : ℕ) : ℝ) * (t + s) =
      2 * π * ((i.val / 2 + 1 : ℕ) : ℝ) * t + 2 * π * ((i.val / 2 + 1 : ℕ) : ℝ) * s by ring,
      cos_add]
    ring
  · simp only [h, ite_false, (partner_mod i).2 h, ite_true]
    rw [show (2 : ℝ) * π * ((i.val / 2 + 1 : ℕ) : ℝ) * (t + s) =
      2 * π * ((i.val / 2 + 1 : ℕ) : ℝ) * t + 2 * π * ((i.val / 2 + 1 : ℕ) : ℝ) * s by ring,
      sin_add]
    ring

theorem blockRot_neg_blockRot (s : ℝ) (x : EuclideanSpace ℝ (Fin (2 * d))) :
    blockRot d (-s) (blockRot d s x) = x := by
  ext i
  rw [blockRot_apply, blockRot_apply, blockRot_apply, partner_partner, blockAngle_partner]
  have hθ : blockAngle d (-s) i = -blockAngle d s i := by
    simp only [blockAngle]
    ring
  rw [hθ, cos_neg, sin_neg]
  have hsgn : blockSign (partner i) = -blockSign i := by
    simp only [blockSign]
    by_cases h : i.val % 2 = 0
    · simp [h, (partner_mod i).not.2 (not_not.2 h)]
    · simp [h, (partner_mod i).2 h]
  rw [hsgn]
  have hsq : blockSign i * blockSign i = 1 := by
    simp only [blockSign]
    split_ifs <;> norm_num
  have := sin_sq_add_cos_sq (blockAngle d s i)
  linear_combination (x i) * this + (x i * sin (blockAngle d s i) ^ 2) * hsq

theorem continuous_blockRot :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin (2 * d)) => blockRot d p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  simp only [blockAngle]
  fun_prop

variable (d) in
/-- The reflection `E(x₁, x₂, …, x_{2d-1}, x_{2d}) = (x₁, -x₂, …, x_{2d-1}, -x_{2d})` of
Proposition 7.3. -/
def blockRefl : EuclideanSpace ℝ (Fin (2 * d)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * d)) where
  toFun x := WithLp.toLp 2 fun i => -blockSign i * x i
  map_add' x y := by
    ext i
    simp only [PiLp.add_apply]
    ring
  map_smul' c x := by
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem blockRefl_apply (x : EuclideanSpace ℝ (Fin (2 * d))) (i : Fin (2 * d)) :
    blockRefl d x i = -blockSign i * x i :=
  rfl

/-- `E γ̃(t) = γ̃(-t)`. -/
theorem blockRefl_trigMomentCurve (t : ℝ) :
    blockRefl d (TopComb.Circle.trigMomentCurve d t) = TopComb.Circle.trigMomentCurve d (-t) := by
  ext i
  rw [blockRefl_apply]
  simp only [TopComb.Circle.trigMomentCurve, PiLp.toLp_apply, blockSign, mul_neg, cos_neg, sin_neg]
  split_ifs <;> ring

theorem norm_blockRefl (x : EuclideanSpace ℝ (Fin (2 * d))) : ‖blockRefl d x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [blockRefl_apply, norm_mul]
  simp only [blockSign]
  split_ifs <;> simp

variable (d) in
/-- `E` as a linear isometry. -/
def blockReflIsometry : EuclideanSpace ℝ (Fin (2 * d)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * d)) :=
  ⟨blockRefl d, norm_blockRefl⟩

/-- `E` is a product of `d` hyperplane reflections: `det E = (-1)^d`. -/
theorem det_blockRefl : LinearMap.det (blockRefl d) = (-1) ^ d := by
  classical
  let b := (EuclideanSpace.basisFun (Fin (2 * d)) ℝ).toBasis
  have hM : LinearMap.toMatrix b b (blockRefl d) = Matrix.diagonal fun i => -blockSign i := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    simp only [b, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    change -blockSign i * (EuclideanSpace.single j (1 : ℝ)) i = _
    by_cases h : i = j
    · subst h
      simp
    · simp [h]
  rw [← LinearMap.det_toMatrix b, hM, Matrix.det_diagonal]
  have : ∀ m : ℕ, ∏ i : Fin (2 * m), -blockSign i = (-1 : ℝ) ^ m := by
    intro m
    have h1 : ∀ i : Fin (2 * m), -blockSign i =
        (fun j : ℕ => if j % 2 = 0 then (1 : ℝ) else -1) i := fun i => by
      simp only [blockSign]
      split_ifs <;> norm_num
    rw [Finset.prod_congr rfl fun i _ => h1 i,
      Fin.prod_univ_eq_prod_range (fun j : ℕ => if j % 2 = 0 then (1 : ℝ) else -1) (2 * m)]
    clear h1
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, prod_range_succ, prod_range_succ, ih]
      simp [Nat.add_mod, pow_succ]
  exact this d

theorem blockRot_zero (x : EuclideanSpace ℝ (Fin (2 * d))) : blockRot d 0 x = x := by
  ext i
  simp [blockRot_apply, blockAngle]

theorem blockRot_ne_zero (s : ℝ) {x : EuclideanSpace ℝ (Fin (2 * d))} (hx : x ≠ 0) :
    blockRot d s x ≠ 0 := fun h => hx (by rw [← blockRot_neg_blockRot s x, h, map_zero])

end Trig

/-! ### Proposition 7.3 -/

section Action

open CategoryTheory AlgebraicTopology

/-- `h ∈ D_{2n}` as a simplicial automorphism of `N(n, k)`. -/
def dihedralSimplicialMap (n k : ℕ) [NeZero n] (h : DihedralGroup n) :
    PreAbstractSimplicialComplex.SimplicialMap (nerveComplex n k).toPreAbstractSimplicialComplex
      (nerveComplex n k).toPreAbstractSimplicialComplex where
  toFun := dihedralPerm n h
  map_face' σ hσ := by
    have := map_dihedralPerm_mem (k := k) h hσ
    rwa [Finset.map_eq_image] at this

/-- The action `|h| : |N(n, k)| → |N(n, k)|` of `h ∈ D_{2n}` on the realization. -/
def dihedralRealization (n k : ℕ) [NeZero n] (h : DihedralGroup n) :
    C(Realization (nerveComplex n k), Realization (nerveComplex n k)) :=
  (dihedralSimplicialMap n k h).realizationMap

/-- Singular homology `H_m(-; ℤ)`. -/
abbrev singularH (m : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj (ModuleCat.of ℤ ℤ)

/-- If `G ∘ a = b ∘ G` with `G` inducing an isomorphism and `b` acting by `c`, then `a` acts
by `c`. -/
theorem map_eq_smul_of_comp_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (m : ℕ)
    (G : C(X, Y)) [IsIso ((singularH m).map (TopCat.ofHom G))] {a : C(X, X)} {b : C(Y, Y)}
    (hab : G.comp a = b.comp G) {c : ℤ} (hb : (singularH m).map (TopCat.ofHom b) = c • 𝟙 _) :
    (singularH m).map (TopCat.ofHom a) = c • 𝟙 _ := by
  rw [← cancel_mono ((singularH m).map (TopCat.ofHom G)), ← CategoryTheory.Functor.map_comp,
    ← TopCat.ofHom_comp, hab, TopCat.ofHom_comp, CategoryTheory.Functor.map_comp, hb]
  simp

/-- If `b ∘ j = j ∘ a` with `j` inducing an isomorphism and `a` acting by `c`, then `b` acts
by `c`. -/
theorem map_eq_smul_of_comp_eq' {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (m : ℕ)
    (j : C(X, Y)) [IsIso ((singularH m).map (TopCat.ofHom j))] {a : C(X, X)} {b : C(Y, Y)}
    (hab : b.comp j = j.comp a) {c : ℤ} (ha : (singularH m).map (TopCat.ofHom a) = c • 𝟙 _) :
    (singularH m).map (TopCat.ofHom b) = c • 𝟙 _ := by
  rw [← cancel_epi ((singularH m).map (TopCat.ofHom j)), ← CategoryTheory.Functor.map_comp,
    ← TopCat.ofHom_comp, hab, TopCat.ofHom_comp, CategoryTheory.Functor.map_comp, ha]
  simp

variable {d : ℕ}

/-- A linear automorphism of `ℝ^{2d}` restricted to `ℝ^{2d} ∖ {0}`. -/
def punctMap (U : EuclideanSpace ℝ (Fin (2 * d)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * d)))
    (hU : ∀ y, y ≠ 0 → U y ≠ 0) :
    C({y : EuclideanSpace ℝ (Fin (2 * d)) // y ≠ 0},
      {y : EuclideanSpace ℝ (Fin (2 * d)) // y ≠ 0}) :=
  ⟨fun y => ⟨U y, hU y y.2⟩,
    (U.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _⟩

/-- The rotation `R_s` acts trivially on the homology of `ℝ^{2d} ∖ {0}`: it is homotopic to the
identity through the rotations `R_{ts}`. -/
theorem singularH_map_blockRot (m : ℕ) (s : ℝ) :
    (singularH m).map (TopCat.ofHom (punctMap (blockRot d s) fun _ hy => blockRot_ne_zero s hy)) =
      𝟙 _ := by
  let H : ContinuousMap.Homotopy (punctMap (blockRot d s) fun _ hy => blockRot_ne_zero s hy)
      (ContinuousMap.id _) :=
    { toFun := fun p => ⟨blockRot d ((1 - (p.1 : ℝ)) * s) p.2, blockRot_ne_zero _ p.2.2⟩
      continuous_toFun := by
        have hc : Continuous fun p : unitInterval × {y : EuclideanSpace ℝ (Fin (2 * d)) // y ≠ 0} =>
            ((1 - (p.1 : ℝ)) * s, (p.2 : EuclideanSpace ℝ (Fin (2 * d)))) := by
          fun_prop
        exact (continuous_blockRot.comp hc).subtype_mk _
      map_zero_left := fun y => by
        apply Subtype.ext
        simp [punctMap]
      map_one_left := fun y => by
        apply Subtype.ext
        simp [blockRot_zero] }
  have := TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (f := TopCat.ofHom (punctMap (blockRot d s) fun _ hy => blockRot_ne_zero s hy))
    (g := TopCat.ofHom (ContinuousMap.id _)) H (ModuleCat.of ℤ ℤ) m
  change (singularH m).map _ = (singularH m).map _ at this
  rw [this, TopCat.ofHom_id, CategoryTheory.Functor.map_id]

theorem blockRefl_ne_zero {x : EuclideanSpace ℝ (Fin (2 * d))} (hx : x ≠ 0) :
    blockRefl d x ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_blockRefl]
  exact norm_ne_zero_iff.2 hx

/-- The inclusion of the unit sphere of `ℝ^{2m+2}` into `ℝ^{2m+2} ∖ {0}`, a homotopy
equivalence. -/
def sphereHomotopyEquiv (m : ℕ) :
    ContinuousMap.HomotopyEquiv (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (m + 1)))) 1)
      {y : EuclideanSpace ℝ (Fin (2 * (m + 1))) // y ≠ 0} := by
  have : Nontrivial (EuclideanSpace ℝ (Fin (2 * (m + 1)))) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  exact (Homeomorph.setCongr (frontier_closedBall' 0 1).symm).toHomotopyEquiv.trans
    (TopComb.Polytope.frontierHomotopyEquiv (convex_closedBall 0 1)
      (Metric.closedBall_mem_nhds 0 one_pos) Metric.isBounded_closedBall)

/-- The reflection `E` acts on `H_{2m+1}(ℝ^{2m+2} ∖ {0}; ℤ)` by `(-1)^{m+1}`: on the unit sphere a
linear isometry acts by the sign of its determinant (TauCeti), and the sphere includes into
`ℝ^{2m+2} ∖ {0}` by a homotopy equivalence. -/
theorem singularH_map_blockRefl (m : ℕ) :
    (singularH (2 * m + 1)).map
        (TopCat.ofHom (punctMap (blockRefl (m + 1)) fun _ hy => blockRefl_ne_zero hy)) =
      (-1 : ℤ) ^ (m + 1) • 𝟙 _ := by
  set E := EuclideanSpace ℝ (Fin (2 * (m + 1)))
  let eS := sphereHomotopyEquiv m
  have : IsIso ((singularH (2 * m + 1)).map (TopCat.ofHom eS.toFun)) := by
    have := (eS.singularHomologyIso (ModuleCat.of ℤ ℤ) (2 * m + 1)).isIso_hom
    rwa [ContinuousMap.HomotopyEquiv.singularHomologyIso_hom] at this
  refine map_eq_smul_of_comp_eq' (2 * m + 1) eS.toFun
    (a := ⟨(blockReflIsometry (m + 1)).unitSphereMap,
      (blockReflIsometry (m + 1)).continuous_unitSphereMap⟩) ?_ ?_
  · ext y
    simp [punctMap, eS, sphereHomotopyEquiv, TopComb.Polytope.frontierHomotopyEquiv,
      TopComb.Polytope.inclFrontier]
    rfl
  · have hE : Module.finrank ℝ E = 2 * m + 1 + 1 := by
      rw [finrank_euclideanSpace_fin]
      ring
    have hred := TauCeti.reducedSingularHomologyFunctor_map_unitSphereMap (ModuleCat.of ℤ ℤ) hE
      (blockReflIsometry (m + 1))
    have hsign : (SignType.sign (LinearMap.det (blockReflIsometry (m + 1)).toLinearMap) : ℤ) =
        (-1) ^ (m + 1) := by
      change (SignType.sign (LinearMap.det (blockRefl (m + 1))) : ℤ) = _
      rw [det_blockRefl]
      rcases Nat.even_or_odd (m + 1) with h | h
      · simp [h.neg_one_pow]
      · simp [h.neg_one_pow]
    rw [hsign] at hred
    have key := CategoryTheory.NatIso.naturality_1
      (TauCeti.reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) (2 * m))
      (TopCat.ofHom ⟨(blockReflIsometry (m + 1)).unitSphereMap,
        (blockReflIsometry (m + 1)).continuous_unitSphereMap⟩)
    rw [hred] at key
    refine key.symm.trans ?_
    simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp,
      Iso.inv_hom_id_app]

/-- `f(|h| x) = U f(x)` for the simplex-wise affine map `f` with `f(v) = γ̃(v/n)`, when the
linear map `U` moves the vertices `γ̃(v/n)` as `h` moves `v`. -/
theorem polytopeMap_dihedralRealization {n k : ℕ} [NeZero n] (h : DihedralGroup n)
    (U : EuclideanSpace ℝ (Fin (2 * d)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * d)))
    (hU : ∀ v : Fin n, U (TopComb.Circle.trigMomentCurve d ((v : ℕ) / n)) =
      TopComb.Circle.trigMomentCurve d ((dihedralPerm n h v : ℕ) / n))
    (x : Realization (nerveComplex n k)) :
    polytopeMap n d (realizationHomeomorph _ (dihedralRealization n k h x)).1 =
      U (polytopeMap n d (realizationHomeomorph _ x).1) := by
  rw [polytopeMap, polytopeMap, realizationHomeomorph_val, realizationHomeomorph_val,
    dihedralRealization, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, map_sum]
  simp only [map_smul, hU]
  rw [← Equiv.sum_comp (dihedralPerm n h)]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  exact Finsupp.mapDomain_apply_of_injective (dihedralPerm n h).injective _ _

/-- `R γ̃(v/n) = γ̃(g v/n)`. -/
theorem blockRot_trigMomentCurve_node {N : ℕ} (v : Fin (N + 1)) :
    blockRot d (1 / (N + 1 : ℕ)) (TopComb.Circle.trigMomentCurve d ((v : ℕ) / (N + 1 : ℕ))) =
      TopComb.Circle.trigMomentCurve d ((dihedralPerm (N + 1) (.r 1) v : ℕ) / (N + 1 : ℕ)) := by
  rw [blockRot_trigMomentCurve, dihedralPerm_r, map_one, Fin.val_add_one]
  have hN : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  split_ifs with hv
  · rw [hv, Fin.val_last, Nat.cast_zero, zero_div,
      show (N : ℝ) / (N + 1 : ℕ) + 1 / (N + 1 : ℕ) = 0 + (1 : ℕ) by field_simp; push_cast; ring,
      TopComb.Circle.trigMomentCurve_add_nat]
  · congr 1
    field_simp
    push_cast
    ring

/-- `E γ̃(v/n) = γ̃(ε v/n)`. -/
theorem blockRefl_trigMomentCurve_node {n : ℕ} [NeZero n] (v : Fin n) :
    blockRefl d (TopComb.Circle.trigMomentCurve d ((v : ℕ) / n)) =
      TopComb.Circle.trigMomentCurve d ((dihedralPerm n (.sr 0) v : ℕ) / n) := by
  rw [blockRefl_trigMomentCurve, dihedralPerm_sr_zero, Fin.val_neg]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  split_ifs with hv
  · simp [hv]
  · rw [Nat.cast_sub v.isLt.le, show ((n : ℝ) - (v : ℕ)) / n = -((v : ℕ) / n) + (1 : ℕ) by
      field_simp; push_cast; ring, TopComb.Circle.trigMomentCurve_add_nat]

/-- **Proposition 7.3** of arXiv:1410.4336. If `l/(l+1) < k/n < (l+1)/(l+2)`, then the action of
`D_{2n}` on `H_{2l+1}(N(n, k); ℤ) = ℤ` (singular homology of the realization) is given by
`g = id` and `ε = (-1)^{l+1} id`, where `g = r 1 : x ↦ x + 1` and `ε = sr 0 : x ↦ -x` act on
`|N(n, k)|` by their realizations. -/
theorem proposition_7_3 {n k l : ℕ} [NeZero n] (h₁ : l * n < k * (l + 1))
    (h₂ : k * (l + 2) < (l + 1) * n) :
    Nonempty ((singularH (2 * l + 1)).obj (TopCat.of (Realization (nerveComplex n k))) ≃ₗ[ℤ] ℤ) ∧
    (singularH (2 * l + 1)).map (TopCat.ofHom (dihedralRealization n k (.r 1))) = 𝟙 _ ∧
      (singularH (2 * l + 1)).map (TopCat.ofHom (dihedralRealization n k (.sr 0))) =
        (-1 : ℤ) ^ (l + 1) • 𝟙 _ := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne n)).symm⟩
  have hn : 2 * (l + 1) + 1 ≤ N + 1 := by nlinarith
  have hk : k * (l + 1 + 1) < (l + 1) * (N + 1) := by nlinarith
  have hle := lemma_5_8 (n := N + 1) h₁
  set g' := polytopeMapNZ (n := N + 1) (k := k) (d := l + 1) (by omega) hk
  set ρ := realizationHomeomorph (nerveComplex (N + 1) k)
  set ρc : C(Realization (nerveComplex (N + 1) k),
    TopComb.Nerve.Poly (nerveComplex (N + 1) k).toPreAbstractSimplicialComplex) :=
    ⟨ρ, ρ.continuous⟩
  set G := g'.comp ρc
  have hG : IsIso ((singularH (2 * l + 1)).map (TopCat.ofHom G)) := by
    obtain ⟨e₁, he₁⟩ := exists_homotopyEquiv_polytopeMapNZ_comp (by omega) hn hk hle
    obtain ⟨eι, heι⟩ := theorem_5_9 (n := N + 1) h₁ h₂
    have hι : eι.toFun = polyInclusion hle :=
      ContinuousMap.ext fun x => Subtype.ext (heι x)
    have i1 : IsIso ((singularH (2 * l + 1)).map (TopCat.ofHom (polyInclusion hle))) := by
      have := (eι.singularHomologyIso (ModuleCat.of ℤ ℤ) (2 * l + 1)).isIso_hom
      rwa [ContinuousMap.HomotopyEquiv.singularHomologyIso_hom, hι] at this
    have i2 : IsIso ((singularH (2 * l + 1)).map
        (TopCat.ofHom (g'.comp (polyInclusion hle)))) := by
      have := (e₁.singularHomologyIso (ModuleCat.of ℤ ℤ) (2 * l + 1)).isIso_hom
      rwa [ContinuousMap.HomotopyEquiv.singularHomologyIso_hom,
        show e₁.toFun = g'.comp (polyInclusion hle) from ContinuousMap.ext (congrFun he₁)] at this
    rw [TopCat.ofHom_comp, CategoryTheory.Functor.map_comp] at i2
    have i3 : IsIso ((singularH (2 * l + 1)).map (TopCat.ofHom g')) :=
      IsIso.of_isIso_comp_left ((singularH (2 * l + 1)).map (TopCat.ofHom (polyInclusion hle))) _
    have i4 : IsIso ((singularH (2 * l + 1)).map (TopCat.ofHom ρc)) := by
      have := (ρ.toHomotopyEquiv.singularHomologyIso (ModuleCat.of ℤ ℤ) (2 * l + 1)).isIso_hom
      rwa [ContinuousMap.HomotopyEquiv.singularHomologyIso_hom] at this
    rw [TopCat.ofHom_comp, CategoryTheory.Functor.map_comp]
    infer_instance
  have hcomm : ∀ (h : DihedralGroup (N + 1))
      (U : EuclideanSpace ℝ (Fin (2 * (l + 1))) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * (l + 1))))
      (hU0 : ∀ y, y ≠ 0 → U y ≠ 0)
      (hU : ∀ v : Fin (N + 1), U (TopComb.Circle.trigMomentCurve (l + 1) ((v : ℕ) / (N + 1 : ℕ))) =
        TopComb.Circle.trigMomentCurve (l + 1) ((dihedralPerm (N + 1) h v : ℕ) / (N + 1 : ℕ))),
      G.comp (dihedralRealization (N + 1) k h) = (punctMap U hU0).comp G := by
    intro h U hU0 hU
    ext x : 1
    apply Subtype.ext
    change (g' (ρ (dihedralRealization (N + 1) k h x)) : EuclideanSpace ℝ (Fin (2 * (l + 1)))) =
      U (g' (ρ x))
    exact polytopeMap_dihedralRealization h U hU x
  refine ⟨?_, ?_, ?_⟩
  · -- `H_{2l+1}(|N(n,k)|) ≅ H_{2l+1}(ℝ^{2l+2} ∖ {0}) ≅ H_{2l+1}(S^{2l+1}) ≅ ℤ`
    have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * (l + 1)))) = 2 * l + 1 + 1 := by
      rw [finrank_euclideanSpace_fin]
      ring
    let b : OrthonormalBasis (Fin (2 * l + 1 + 1)) ℝ (EuclideanSpace ℝ (Fin (2 * (l + 1)))) :=
      (EuclideanSpace.basisFun (Fin (2 * (l + 1))) ℝ).reindex (finCongr (by ring))
    have hS : IsIso ((singularH (2 * l + 1)).map
        (TopCat.ofHom (sphereHomotopyEquiv l).toFun)) := by
      have := ((sphereHomotopyEquiv l).singularHomologyIso (ModuleCat.of ℤ ℤ)
        (2 * l + 1)).isIso_hom
      rwa [ContinuousMap.HomotopyEquiv.singularHomologyIso_hom] at this
    let e₁ := asIso ((singularH (2 * l + 1)).map (TopCat.ofHom G))
    let e₂ := asIso ((singularH (2 * l + 1)).map (TopCat.ofHom (sphereHomotopyEquiv l).toFun))
    let e₃ := (TauCeti.reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) (2 * l)).app
      (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (l + 1)))) 1))
    exact ⟨(e₁ ≪≫ e₂.symm ≪≫ e₃.symm ≪≫
      TauCeti.reducedSingularHomologySphereIso (ModuleCat.of ℤ ℤ) b).toLinearEquiv⟩
  · rw [← one_smul ℤ (𝟙 _)]
    exact map_eq_smul_of_comp_eq (2 * l + 1) G
      (hcomm (.r 1) (blockRot (l + 1) (1 / (N + 1 : ℕ))) (fun _ hy => blockRot_ne_zero _ hy)
        blockRot_trigMomentCurve_node)
      (by rw [singularH_map_blockRot, one_smul])
  · exact map_eq_smul_of_comp_eq (2 * l + 1) G
      (hcomm (.sr 0) (blockRefl (l + 1)) (fun _ hy => blockRefl_ne_zero hy)
        blockRefl_trigMomentCurve_node)
      (singularH_map_blockRefl l)

end Action

end NerveArcs
