module

public import TopComb.LittleCubes.Evaluation
public import TopComb.LittleCubes.WreathTowers

/-!
# The little cubes epicycles

The space `Ce(ℝ^d, 2^m)` of the *little cubes epicycles* is defined by recursion on `m`:
`Ce(ℝ^d, 1) = C_d(1)` and `Ce(ℝ^d, 2^{m+1}) = (Ce(ℝ^d, 2^m) × Ce(ℝ^d, 2^m)) × C_d(2)`. The iterated
wreath product `𝒮_m` acts on it, and the structural map of the little cubes operad gives maps
`cecy : Ce(ℝ^d, 2^m) → C_d(2^m)`.

* `WreathTower.CubeEpicycles`: the space `Ce(ℝ^d, 2^m)`;
* `WreathTower.cubeEpicycleMap`: the map `cecy`; it is continuous, and
  **`WreathTower.cubeEpicycleMap_smul`: it is equivariant along the embedding `𝒮_m → 𝔖_{2^m}`**;
* `WreathTower.pairEquivSphere`: the map `(x₁, x₂) ↦ (x₁ - x₂) / |x₁ - x₂|` is a `ℤ/2`-homotopy
  equivalence `F(ℝ^d, 2) → S^{d-1}`;
* **`WreathTower.cubeEpicyclesEquiv`: the spaces `Ce(ℝ^d, 2^m)` and `Pe(ℝ^d, 2^m)` of the little
  cubes epicycles and of the Ptolemaic epicycles are `𝒮_m`-equivariantly homotopy equivalent.**

The definitions and the equivariance are Remark 2.2 of P. V. M. Blagojević, F. R. Cohen,
M. C. Crabb, W. Lück and G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2*
(2021), arXiv:2004.12350. The comparison follows from Lemma 7.9 there.
-/

@[expose] public section

noncomputable section

open Topology
open scoped ContinuousMap
open TopComb.Examples

namespace TopComb

open InverseBundle

/-! ### The action of `ℤ/2` by the permutations of two letters -/

/-- The homomorphism from `ℤ/2 = {±1}` to the permutations of two letters. -/
def signToPerm : ℤˣ →* Equiv.Perm (Fin 2) where
  toFun u := if u = 1 then 1 else Equiv.swap 0 1
  map_one' := ite_eq_left rfl
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp

theorem signToPerm_neg_one : signToPerm (-1) = Equiv.swap 0 1 := rfl

/-- The action of `ℤ/2` on pairs of little cubes with disjoint interiors: the generator exchanges
the two cubes. -/
instance {ι : Type*} : MulAction ℤˣ (CubeConfiguration ι 2) := .compHom _ signToPerm

/-- The action of `ℤ/2` on `F(X, 2)`: the generator exchanges the two points. -/
instance {X : Type*} : MulAction ℤˣ (OrderedConfiguration X 2) := .compHom _ signToPerm

theorem neg_one_smul_cubes {ι : Type*} (c : CubeConfiguration ι 2) :
    (-1 : ℤˣ) • c = Equiv.swap (0 : Fin 2) 1 • c := congrArg (· • c) signToPerm_neg_one

theorem neg_one_smul_points {X : Type*} (x : OrderedConfiguration X 2) :
    (-1 : ℤˣ) • x = Equiv.swap (0 : Fin 2) 1 • x := congrArg (· • x) signToPerm_neg_one

/-- An equivariant homotopy equivalence for a group `G` is one for a group `H` that acts through a
homomorphism `H → G`. -/
def _root_.EquivariantHomotopyEquiv.ofHom {G H X Y : Type*} [Group G] [Group H]
    [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y] [MulAction H X]
    [MulAction H Y] (φ : H →* G) (hX : ∀ (h : H) (x : X), h • x = φ h • x)
    (hY : ∀ (h : H) (y : Y), h • y = φ h • y) (e : EquivariantHomotopyEquiv G X Y) :
    EquivariantHomotopyEquiv H X Y where
  toFun := ⟨e.toFun.toContinuousMap, fun h x ↦ by
    rw [hX, hY]
    exact e.toFun.map_smul (φ h) x⟩
  invFun := ⟨e.invFun.toContinuousMap, fun h y ↦ by
    rw [hX, hY]
    exact e.invFun.map_smul (φ h) y⟩
  left_inv := e.left_inv.map fun F ↦ ⟨F.toHomotopy, fun t h x ↦ by
    rw [hX, hX]
    exact F.prop' t (φ h) x⟩
  right_inv := e.right_inv.map fun F ↦ ⟨F.toHomotopy, fun t h y ↦ by
    rw [hY, hY]
    exact F.prop' t (φ h) y⟩

/-! ### Two points of a Euclidean space -/

section Pairs

variable (k : ℕ)

theorem sub_ne_zero_of_configuration {k : ℕ}
    (x : OrderedConfiguration (EuclideanSpace ℝ (Fin (k + 1))) 2) : x.point 0 - x.point 1 ≠ 0 :=
  sub_ne_zero.2 (x.point_injective.ne (by decide))

/-- The configuration of two points `x₁ ≠ x₂`. -/
def pairConfiguration {X : Type*} (x₁ x₂ : X) (h : x₁ ≠ x₂) : OrderedConfiguration X 2 :=
  ⟨![x₁, x₂], fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij h
    · exact absurd hij h.symm
    · rfl⟩

theorem _root_.Continuous.pairConfiguration {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {f g : Z → X} (hf : Continuous f) (hg : Continuous g) (h : ∀ z, f z ≠ g z) :
    Continuous fun z ↦ pairConfiguration (f z) (g z) (h z) :=
  (continuous_pi fun i ↦ by
    fin_cases i
    · exact hf
    · exact hg).subtype_mk _

theorem pairConfiguration_smul {X : Type*} (x₁ x₂ : X) (h : x₁ ≠ x₂) :
    (-1 : ℤˣ) • pairConfiguration x₁ x₂ h = pairConfiguration x₂ x₁ h.symm := by
  rw [neg_one_smul_points]
  refine Subtype.ext (funext fun i ↦ ?_)
  fin_cases i <;> rfl

theorem pairConfiguration_point {X : Type*} (x : OrderedConfiguration X 2) :
    pairConfiguration (x.point 0) (x.point 1) (x.point_injective.ne (by decide)) = x := by
  refine Subtype.ext (funext fun i ↦ ?_)
  fin_cases i <;> rfl

/-- A continuous map is equivariant for `ℤ/2` if it is compatible with the generator. -/
theorem map_smul_of_neg_one {X Y : Type*} [MulAction ℤˣ X] [MulAction ℤˣ Y] {f : X → Y}
    (h : ∀ x, f ((-1 : ℤˣ) • x) = (-1 : ℤˣ) • f x) (u : ℤˣ) (x : X) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [one_smul, one_smul]
  · exact h x

variable {k}

/-- The point `(x₁ - x₂) / |x₁ - x₂|` of the sphere. -/
def pairDirection (x : OrderedConfiguration (EuclideanSpace ℝ (Fin (k + 1))) 2) : Sphere k :=
  ⟨‖x.point 0 - x.point 1‖⁻¹ • (x.point 0 - x.point 1), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero_of_configuration x))]⟩

theorem continuous_pairDirection : Continuous (pairDirection (k := k)) := by
  have h0 := OrderedConfiguration.continuous_point (X := EuclideanSpace ℝ (Fin (k + 1))) (k := 2) 0
  have h1 := OrderedConfiguration.continuous_point (X := EuclideanSpace ℝ (Fin (k + 1))) (k := 2) 1
  exact (((h0.sub h1).norm.inv₀ fun x ↦
    norm_ne_zero_iff.2 (sub_ne_zero_of_configuration x)).smul (h0.sub h1)).subtype_mk _

theorem pairDirection_neg_one_smul (x : OrderedConfiguration (EuclideanSpace ℝ (Fin (k + 1))) 2) :
    pairDirection ((-1 : ℤˣ) • x) = (-1 : ℤˣ) • pairDirection x := by
  rw [TauCeti.Sphere.neg_one_smul, neg_one_smul_points]
  refine Subtype.ext ?_
  change ‖x.point 1 - x.point 0‖⁻¹ • (x.point 1 - x.point 0) =
    -(‖x.point 0 - x.point 1‖⁻¹ • (x.point 0 - x.point 1))
  rw [norm_sub_rev, ← smul_neg, neg_sub]

theorem coe_ne_neg_coe (s : Sphere k) : (s : EuclideanSpace ℝ (Fin (k + 1))) ≠ -s := fun h ↦ by
  have h1 : (s : EuclideanSpace ℝ (Fin (k + 1))) = 0 := by
    have h2 : (2 : ℝ) • (s : EuclideanSpace ℝ (Fin (k + 1))) = 0 :=
      (two_smul ℝ _).trans (add_eq_zero_iff_eq_neg.2 h)
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have h2 := norm_eq_of_mem_sphere s
  rw [h1, norm_zero] at h2
  exact zero_ne_one h2

/-- The points of the homotopy from the identity of `F(ℝ^d, 2)` to the map
`(x₁, x₂) ↦ (u, -u)`, `u = (x₁ - x₂) / |x₁ - x₂|`, are different. -/
theorem pairHomotopy_ne (t : unitInterval)
    (x : OrderedConfiguration (EuclideanSpace ℝ (Fin (k + 1))) 2) :
    (1 - (t : ℝ)) • x.point 0 + (t : ℝ) • (pairDirection x : EuclideanSpace ℝ (Fin (k + 1))) ≠
      (1 - (t : ℝ)) • x.point 1 - (t : ℝ) • (pairDirection x : EuclideanSpace ℝ (Fin (k + 1))) := by
  have hv := sub_ne_zero_of_configuration x
  have hn := norm_pos_iff.2 hv
  have h : (1 - (t : ℝ)) • x.point 0 +
      (t : ℝ) • (pairDirection x : EuclideanSpace ℝ (Fin (k + 1))) -
      ((1 - (t : ℝ)) • x.point 1 - (t : ℝ) • (pairDirection x : EuclideanSpace ℝ (Fin (k + 1)))) =
        ((1 - (t : ℝ)) + 2 * t * ‖x.point 0 - x.point 1‖⁻¹) • (x.point 0 - x.point 1) := by
    simp only [pairDirection]
    module
  refine sub_ne_zero.1 (h ▸ smul_ne_zero (ne_of_gt ?_) hv)
  have ht := t.2.1
  have hi := inv_pos.2 hn
  rcases t.2.2.lt_or_eq with h1 | h1
  · have := mul_nonneg ht hi.le
    linarith
  · rw [h1]
    linarith

/-- The configuration `(u, -u)` for a point `u` of the sphere. -/
def antipodalPair (s : Sphere k) : OrderedConfiguration (EuclideanSpace ℝ (Fin (k + 1))) 2 :=
  pairConfiguration (s : EuclideanSpace ℝ (Fin (k + 1))) (-s) (coe_ne_neg_coe s)

theorem continuous_antipodalPair : Continuous (antipodalPair (k := k)) :=
  continuous_subtype_val.pairConfiguration continuous_subtype_val.neg _

theorem pairConfiguration_congr {X : Type*} {x₁ x₂ y₁ y₂ : X} {h : x₁ ≠ x₂} {h' : y₁ ≠ y₂}
    (h₁ : x₁ = y₁) (h₂ : x₂ = y₂) : pairConfiguration x₁ x₂ h = pairConfiguration y₁ y₂ h' := by
  subst h₁ h₂
  rfl

theorem antipodalPair_neg_one_smul (s : Sphere k) :
    antipodalPair ((-1 : ℤˣ) • s) = (-1 : ℤˣ) • antipodalPair s := by
  rw [antipodalPair, antipodalPair, pairConfiguration_smul, TauCeti.Sphere.neg_one_smul]
  exact pairConfiguration_congr rfl (neg_neg _)

/-- The homotopy from the identity of `F(ℝ^d, 2)` to the map `(x₁, x₂) ↦ (u, -u)`,
`u = (x₁ - x₂) / |x₁ - x₂|`. -/
def pairHomotopy (t : unitInterval) (x : OrderedConfiguration (EuclideanSpace ℝ (Fin (k + 1))) 2) :
    OrderedConfiguration (EuclideanSpace ℝ (Fin (k + 1))) 2 :=
  pairConfiguration _ _ (pairHomotopy_ne t x)

theorem continuous_pairHomotopy : Continuous
    fun p : unitInterval × OrderedConfiguration (EuclideanSpace ℝ (Fin (k + 1))) 2 ↦
      pairHomotopy p.1 p.2 := by
  have h0 := (OrderedConfiguration.continuous_point (X := EuclideanSpace ℝ (Fin (k + 1)))
    (k := 2) 0).comp (continuous_snd (X := unitInterval))
  have h1 := (OrderedConfiguration.continuous_point (X := EuclideanSpace ℝ (Fin (k + 1)))
    (k := 2) 1).comp (continuous_snd (X := unitInterval))
  have h2 := (continuous_subtype_val.comp (continuous_pairDirection (k := k))).comp
    (continuous_snd (X := unitInterval))
  have h3 : Continuous
      fun p : unitInterval × OrderedConfiguration (EuclideanSpace ℝ (Fin (k + 1))) 2 ↦
        (p.1 : ℝ) := by fun_prop
  have h4 := (continuous_const (y := (1 : ℝ))).sub h3
  exact Continuous.pairConfiguration ((h4.smul h0).add (h3.smul h2))
    ((h4.smul h1).sub (h3.smul h2)) _

theorem pairHomotopy_neg_one_smul (t : unitInterval)
    (x : OrderedConfiguration (EuclideanSpace ℝ (Fin (k + 1))) 2) :
    pairHomotopy t ((-1 : ℤˣ) • x) = (-1 : ℤˣ) • pairHomotopy t x := by
  have h : (pairDirection ((-1 : ℤˣ) • x) : EuclideanSpace ℝ (Fin (k + 1))) =
      -(pairDirection x : EuclideanSpace ℝ (Fin (k + 1))) := by
    rw [pairDirection_neg_one_smul, TauCeti.Sphere.neg_one_smul]
    rfl
  have h0 : ((-1 : ℤˣ) • x).point 0 = x.point 1 := by
    rw [neg_one_smul_points]
    rfl
  have h1 : ((-1 : ℤˣ) • x).point 1 = x.point 0 := by
    rw [neg_one_smul_points]
    rfl
  rw [pairHomotopy, pairHomotopy, pairConfiguration_smul]
  refine pairConfiguration_congr ?_ ?_
  · rw [h, h0, smul_neg, ← sub_eq_add_neg]
  · rw [h, h1, smul_neg, sub_neg_eq_add]

variable (k) in
/-- **The `ℤ/2`-homotopy equivalence `F(ℝ^d, 2) → S^{d-1}`**, `(x₁, x₂) ↦ (x₁ - x₂) / |x₁ - x₂|`,
for `d = k + 1`. The homotopy inverse is `u ↦ (u, -u)`. -/
def pairEquivSphere : EquivariantHomotopyEquiv ℤˣ
    (OrderedConfiguration (EuclideanSpace ℝ (Fin (k + 1))) 2) (Sphere k) where
  toFun := ⟨⟨pairDirection, continuous_pairDirection⟩,
    map_smul_of_neg_one pairDirection_neg_one_smul⟩
  invFun := ⟨⟨antipodalPair, continuous_antipodalPair⟩,
    map_smul_of_neg_one antipodalPair_neg_one_smul⟩
  left_inv := EquivariantHomotopic.symm ⟨{
    toFun := fun p ↦ pairHomotopy p.1 p.2
    continuous_toFun := continuous_pairHomotopy
    map_zero_left := fun x ↦ Eq.trans
      (pairConfiguration_congr (by simp) (by simp)) (pairConfiguration_point x)
    map_one_left := fun x ↦
      pairConfiguration_congr (h' := coe_ne_neg_coe (pairDirection x)) (by simp) (by simp)
    prop' := fun t ↦ map_smul_of_neg_one (pairHomotopy_neg_one_smul t) }⟩
  right_inv := by
    refine (EquivariantMap.ext fun s ↦ ?_ : _ = EquivariantMap.id ℤˣ (Sphere k)) ▸
      EquivariantHomotopic.refl _
    refine Subtype.ext ?_
    change ‖(s : EuclideanSpace ℝ (Fin (k + 1))) - -s‖⁻¹ •
      ((s : EuclideanSpace ℝ (Fin (k + 1))) - -s) = s
    rw [sub_neg_eq_add, ← two_smul ℝ, norm_smul, norm_eq_of_mem_sphere s, mul_one, Real.norm_two,
      inv_smul_smul₀ two_ne_zero]

end Pairs

/-- The space `C_d(1)` of the little cubes is contractible: the vertices of a cube move on segments
to those of `I^d`. -/
instance {ι : Type*} : ContractibleSpace (CubeConfiguration ι 1) := by
  let F (t : unitInterval) (c : LittleCube ι) : LittleCube ι :=
    { lower := fun s ↦ (1 - (t : ℝ)) * c.lower s
      upper := fun s ↦ (1 - (t : ℝ)) * c.upper s + t
      lower_nonneg := fun s ↦ mul_nonneg (sub_nonneg.2 t.2.2) (c.lower_nonneg s)
      lower_lt_upper := fun s ↦ by
        have h1 := mul_le_mul_of_nonneg_left (c.lower_lt_upper s).le (sub_nonneg.2 t.2.2)
        rcases t.2.1.lt_or_eq with h2 | h2
        · linarith
        · rw [← h2]
          linarith [c.lower_lt_upper s]
      upper_le_one := fun s ↦ by
        have h1 := mul_le_mul_of_nonneg_left (c.upper_le_one s) (sub_nonneg.2 t.2.2)
        linarith }
  have hF : Continuous fun p : unitInterval × CubeConfiguration ι 1 ↦ F p.1 (p.2.cube 0) := by
    have h3 : Continuous fun p : unitInterval × CubeConfiguration ι 1 ↦ (p.1 : ℝ) := by fun_prop
    have h4 := (continuous_const (y := (1 : ℝ))).sub h3
    have h5 := (CubeConfiguration.continuous_cube (ι := ι) (n := 1) 0).comp
      (continuous_snd (X := unitInterval))
    exact LittleCube.continuous_iff.2
      ⟨fun s ↦ h4.mul ((LittleCube.continuous_lower s).comp h5),
        fun s ↦ (h4.mul ((LittleCube.continuous_upper s).comp h5)).add h3⟩
  refine (contractible_iff_id_nullhomotopic _).2 ⟨1, ⟨{
    toFun := fun p ↦ ⟨fun _ ↦ F p.1 (p.2.cube 0),
      fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩
    continuous_toFun := CubeConfiguration.continuous_iff.2 fun _ ↦ hF
    map_zero_left := fun c ↦ CubeConfiguration.ext fun i ↦ ?_
    map_one_left := fun c ↦ CubeConfiguration.ext fun i ↦ ?_ }⟩⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    refine LittleCube.ext (funext fun s ↦ ?_) (funext fun s ↦ ?_)
    · change (1 - (0 : ℝ)) * _ = _
      rw [sub_zero, one_mul]
      rfl
    · change (1 - (0 : ℝ)) * _ + 0 = _
      rw [sub_zero, one_mul, add_zero]
      rfl
  · refine LittleCube.ext (funext fun s ↦ ?_) (funext fun s ↦ ?_)
    · change (1 - (1 : ℝ)) * _ = 0
      rw [sub_self, zero_mul]
    · change (1 - (1 : ℝ)) * _ + 1 = 1
      rw [sub_self, zero_mul, zero_add]

namespace WreathTower

/-! ### The spaces and the maps -/

/-- **The space `Ce(ℝ^d, 2^m)` of the little cubes epicycles**: Remark 2.2 of arXiv:2004.12350, for
`ι = {1, …, d}`. It is `C_d(1)` for `m = 0`, and
`Ce(ℝ^d, 2^{m+1}) = (Ce(ℝ^d, 2^m) × Ce(ℝ^d, 2^m)) × C_d(2)`. The group `𝒮_m` acts by the formulas
(16), see `pair_smul_towerJoin` and `swap_mul_pair_smul_towerJoin`. -/
abbrev CubeEpicycles (ι : Type) (m : ℕ) : Type :=
  Tower (CubeConfiguration ι 1) (CubeConfiguration ι 2) m

variable {ι : Type} {m : ℕ}

theorem two_blocks (m : ℕ) : ∑ _i : Fin 2, 2 ^ m = 2 ^ (m + 1) := by
  rw [Fin.sum_const, smul_eq_mul, pow_succ']

/-- The letters of the two blocks of `2^m` letters are numbered in the same way in the group `𝒮_m`
and in the structural map of an operad. -/
theorem blocks_inl (j : Fin (2 ^ m)) : blocks m (.inl j) =
    finCongr (two_blocks m) (finSigmaFinEquiv (n := fun _ : Fin 2 ↦ 2 ^ m) ⟨0, j⟩) := by
  refine Fin.ext ?_
  rw [val_blocks_inl, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
  simp

theorem blocks_inr (j : Fin (2 ^ m)) : blocks m (.inr j) =
    finCongr (two_blocks m) (finSigmaFinEquiv (n := fun _ : Fin 2 ↦ 2 ^ m) ⟨1, j⟩) := by
  refine Fin.ext ?_
  rw [val_blocks_inr, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
  simp [add_comm]

/-- The structural map `μ : (C_d(2^m) × C_d(2^m)) × C_d(2) → C_d(2^{m+1})`. -/
def composePair (b₁ b₂ : CubeConfiguration ι (2 ^ m)) (a : CubeConfiguration ι 2) :
    CubeConfiguration ι (2 ^ (m + 1)) :=
  (CubeConfiguration.sequence ι).relabel (finCongr (two_blocks m).symm)
    (CubeConfiguration.compose (fun _ : Fin 2 ↦ 2 ^ m) ![b₁, b₂] a)

theorem cube_composePair_inl (b₁ b₂ : CubeConfiguration ι (2 ^ m)) (a : CubeConfiguration ι 2)
    (j : Fin (2 ^ m)) :
    (composePair b₁ b₂ a).cube (blocks m (.inl j)) = (a.cube 0).comp (b₁.cube j) := by
  rw [blocks_inl, composePair, CubeConfiguration.cube_relabel]
  exact CubeConfiguration.cube_compose (fun _ : Fin 2 ↦ 2 ^ m) ![b₁, b₂] a 0 j

theorem cube_composePair_inr (b₁ b₂ : CubeConfiguration ι (2 ^ m)) (a : CubeConfiguration ι 2)
    (j : Fin (2 ^ m)) :
    (composePair b₁ b₂ a).cube (blocks m (.inr j)) = (a.cube 1).comp (b₂.cube j) := by
  rw [blocks_inr, composePair, CubeConfiguration.cube_relabel]
  exact CubeConfiguration.cube_compose (fun _ : Fin 2 ↦ 2 ^ m) ![b₁, b₂] a 1 j

theorem _root_.Continuous.composePair {Z : Type*} [TopologicalSpace Z]
    {b₁ b₂ : Z → CubeConfiguration ι (2 ^ m)} {a : Z → CubeConfiguration ι 2} (h₁ : Continuous b₁)
    (h₂ : Continuous b₂) (ha : Continuous a) :
    Continuous fun z ↦ composePair (b₁ z) (b₂ z) (a z) := by
  refine CubeConfiguration.continuous_iff.2 fun i ↦ ?_
  obtain ⟨j | j, rfl⟩ := (blocks m).surjective i
  · simp only [cube_composePair_inl]
    exact ((CubeConfiguration.continuous_cube 0).comp ha).littleCube_comp
      ((CubeConfiguration.continuous_cube j).comp h₁)
  · simp only [cube_composePair_inr]
    exact ((CubeConfiguration.continuous_cube 1).comp ha).littleCube_comp
      ((CubeConfiguration.continuous_cube j).comp h₂)

/-- **The map `cecy : Ce(ℝ^d, 2^m) → C_d(2^m)`**: Remark 2.2 of arXiv:2004.12350. It is the identity
of `C_d(1)` for `m = 0`, and then `cecy(y₁, y₂, x) = μ(cecy(y₁), cecy(y₂); x)`. -/
def cubeEpicycleMap (ι : Type) : ∀ m, CubeEpicycles ι m → CubeConfiguration ι (2 ^ m)
  | 0 => fun c ↦ c
  | m + 1 => fun y ↦
    composePair (cubeEpicycleMap ι m y.1) (cubeEpicycleMap ι m y.2.1) y.2.2

theorem cubeEpicycleMap_join (y₁ y₂ : CubeEpicycles ι m) (x : CubeConfiguration ι 2) :
    cubeEpicycleMap ι (m + 1) (towerJoin y₁ y₂ x) =
      composePair (cubeEpicycleMap ι m y₁) (cubeEpicycleMap ι m y₂) x := rfl

/-- The map `cecy` in terms of the structural map of the little cubes operad. -/
theorem cubeEpicycleMap_eq_comp (y₁ y₂ : CubeEpicycles ι m) (x : CubeConfiguration ι 2) :
    cubeEpicycleMap ι (m + 1) (towerJoin y₁ y₂ x) =
      (littleCubes.{0} ι).relabel (finCongr (two_blocks m).symm)
        ((littleCubes.{0} ι).comp (fun _ : Fin 2 ↦ 2 ^ m)
          ![cubeEpicycleMap ι m y₁, cubeEpicycleMap ι m y₂] x) := rfl

theorem continuous_cubeEpicycleMap (ι : Type) (m : ℕ) : Continuous (cubeEpicycleMap ι m) := by
  induction m with
  | zero => exact continuous_id
  | succ m ih =>
    have h : Continuous fun y : CubeEpicycles ι m × CubeEpicycles ι m × CubeConfiguration ι 2 ↦
        composePair (cubeEpicycleMap ι m y.1) (cubeEpicycleMap ι m y.2.1) y.2.2 :=
      (ih.comp continuous_fst).composePair (ih.comp (continuous_fst.comp continuous_snd))
        (continuous_snd.comp continuous_snd)
    exact h

/-- **The map `cecy` is equivariant** along the embedding `ι_m : 𝒮_m → 𝔖_{2^m}`: Remark 2.2 of
arXiv:2004.12350. The symmetric group acts from the left on `C_d(2^m)`. -/
theorem cubeEpicycleMap_smul (g : IteratedWreath m) (y : CubeEpicycles ι m) :
    cubeEpicycleMap ι m (g • y) = sylowHom m g • cubeEpicycleMap ι m y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    induction g using iteratedWreath_induction generalizing y with
    | h1 h₁ h₂ =>
      obtain ⟨y₁, y₂, x, rfl⟩ := exists_towerJoin y
      refine CubeConfiguration.ext fun i ↦ ?_
      obtain ⟨i, rfl⟩ := (sylowHom (m + 1) (pair h₁ h₂)).surjective i
      rw [CubeConfiguration.cube_smul_apply, pair_smul_towerJoin, cubeEpicycleMap_join,
        cubeEpicycleMap_join]
      obtain ⟨j | j, rfl⟩ := (blocks m).surjective i
      · rw [sylowHom_pair_inl, cube_composePair_inl, cube_composePair_inl, ih,
          CubeConfiguration.cube_smul_apply]
      · rw [sylowHom_pair_inr, cube_composePair_inr, cube_composePair_inr, ih,
          CubeConfiguration.cube_smul_apply]
    | h2 =>
      obtain ⟨y₁, y₂, x, rfl⟩ := exists_towerJoin y
      refine CubeConfiguration.ext fun i ↦ ?_
      obtain ⟨i, rfl⟩ := (sylowHom (m + 1) (swap m)).surjective i
      rw [CubeConfiguration.cube_smul_apply, swap_smul_towerJoin, cubeEpicycleMap_join,
        cubeEpicycleMap_join, neg_one_smul_cubes]
      obtain ⟨j | j, rfl⟩ := (blocks m).surjective i
      · rw [sylowHom_swap_inl, cube_composePair_inr, cube_composePair_inl]
        rfl
      · rw [sylowHom_swap_inr, cube_composePair_inl, cube_composePair_inr]
        rfl
    | h3 g h hg hh => rw [mul_smul, hg, hh, map_mul, mul_smul]

/-! ### The comparison with the Ptolemaic epicycles -/

/-- The `ℤ/2`-homotopy equivalence `C_d(2) → S^{d-1}`, `d = k + 1`: the direction from the centre of
the second cube to the centre of the first one. -/
def twoCubesEquivSphere (k : ℕ) :
    EquivariantHomotopyEquiv ℤˣ (CubeConfiguration (Fin (k + 1)) 2) (Sphere k) :=
  ((cubesEquivConfiguration (Fin (k + 1)) 2).ofHom signToPerm (fun _ _ ↦ rfl) fun _ _ ↦ rfl).trans
    (pairEquivSphere k)

/-- **The little cubes epicycles and the Ptolemaic epicycles**: the spaces `Ce(ℝ^d, 2^m)` and
`Pe(ℝ^d, 2^m)`, `d = k + 1`, of Remark 2.2 and Definition 2.1 of arXiv:2004.12350 are
`𝒮_m`-equivariantly homotopy equivalent. -/
def cubeEpicyclesEquiv (k m : ℕ) : EquivariantHomotopyEquiv (IteratedWreath m)
    (CubeEpicycles (Fin (k + 1)) m) (SphereProduct k m) :=
  (towerEquiv (ContractibleSpace.hequiv (CubeConfiguration (Fin (k + 1)) 1) PUnit).some
    (twoCubesEquivSphere k) m).trans (.symm (.ofEquivariantHomeomorph (sphereProductTower k m)))

end WreathTower

end TopComb
