module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import TopComb.ConfigurationBundle.EquivariantStiefel
public import TopComb.WreathSquare.SylowWreath

/-!
# The permutation representation of the iterated wreath product

Let `𝒮_m ⊆ 𝔖_{2^m}` be the iterated wreath product of `m` groups of order two. The vectors with
coordinate sum zero form a representation `L_m` of `𝒮_m` of dimension `2^m - 1`. The representations
`M_m[j]`, `1 ≤ j ≤ m`, of dimension `2^{m-j}` are defined by recursion: `M_m[m]` is the
one-dimensional sign representation of the last factor `ℤ/2` of `𝒮_m = (𝒮_{m-1} × 𝒮_{m-1}) ⋊ ℤ/2`,
and `M_m[j] = M_{m-1}[j] ⊕ M_{m-1}[j]` for `j < m`, where the pairs act on the two summands and the
generator of `ℤ/2` exchanges them.

* `WreathTower.pieceRep m i`: the representation `M_m[m - i]` on `ℝ^{2^i}`, for `i < m`, with
  `pieceRep_pair`, `pieceRep_swap`, `pieceRep_pair_zero`, `pieceRep_swap_zero` for the elements
  `(h₁, h₂)` and `ω`;
* `WreathTower.sumZeroRep m`: the representation `L_m`, and `WreathTower.pieceSumRep m`: the sum of
  the representations `M_m[j]`;
* `WreathTower.sumZeroEquiv m`: **the isomorphism `L_m ≅ M_m[1] ⊕ ⋯ ⊕ M_m[m]`** of representations
  (`sumZeroEquiv_smul`).

This is Section 6.1.1 with Lemma 6.1 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and
G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350.
-/

@[expose] public section

noncomputable section

open Module

namespace TopComb.WreathTower

open WreathSquare InverseBundle

/-! ### Vectors with two blocks of coordinates -/

/-- The first block of the coordinates of a vector of `ℝ^{2^(i+1)}`. -/
def blockFst (i : ℕ) :
    EuclideanSpace ℝ (Fin (2 ^ (i + 1))) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 ^ i)) where
  toFun v := WithLp.toLp 2 fun l ↦ v (blocks i (.inl l))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The second block of the coordinates of a vector of `ℝ^{2^(i+1)}`. -/
def blockSnd (i : ℕ) :
    EuclideanSpace ℝ (Fin (2 ^ (i + 1))) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 ^ i)) where
  toFun v := WithLp.toLp 2 fun l ↦ v (blocks i (.inr l))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The vector of `ℝ^{2^(i+1)}` with the given blocks. -/
def blockGlue {i : ℕ} (a b : EuclideanSpace ℝ (Fin (2 ^ i))) :
    EuclideanSpace ℝ (Fin (2 ^ (i + 1))) :=
  WithLp.toLp 2 fun l ↦ Sum.elim a b ((blocks i).symm l)

variable {i j m : ℕ}

theorem blockFst_apply (v : EuclideanSpace ℝ (Fin (2 ^ (i + 1)))) (l : Fin (2 ^ i)) :
    blockFst i v l = v (blocks i (.inl l)) := rfl

theorem blockSnd_apply (v : EuclideanSpace ℝ (Fin (2 ^ (i + 1)))) (l : Fin (2 ^ i)) :
    blockSnd i v l = v (blocks i (.inr l)) := rfl

@[simp] theorem blockFst_glue (a b : EuclideanSpace ℝ (Fin (2 ^ i))) :
    blockFst i (blockGlue a b) = a :=
  PiLp.ext fun l ↦ congrArg (Sum.elim a b) ((blocks i).symm_apply_apply (.inl l))

@[simp] theorem blockSnd_glue (a b : EuclideanSpace ℝ (Fin (2 ^ i))) :
    blockSnd i (blockGlue a b) = b :=
  PiLp.ext fun l ↦ congrArg (Sum.elim a b) ((blocks i).symm_apply_apply (.inr l))

theorem block_ext {v w : EuclideanSpace ℝ (Fin (2 ^ (i + 1)))} (h1 : blockFst i v = blockFst i w)
    (h2 : blockSnd i v = blockSnd i w) : v = w := by
  refine PiLp.ext fun l ↦ ?_
  obtain ⟨l | l, rfl⟩ := (blocks i).surjective l
  · exact congrArg (fun u : EuclideanSpace ℝ (Fin (2 ^ i)) ↦ u l) h1
  · exact congrArg (fun u : EuclideanSpace ℝ (Fin (2 ^ i)) ↦ u l) h2

theorem blockGlue_add (a b a' b' : EuclideanSpace ℝ (Fin (2 ^ i))) :
    blockGlue (a + a') (b + b') = blockGlue a b + blockGlue a' b' :=
  block_ext (by simp) (by simp)

theorem blockGlue_smul (c : ℝ) (a b : EuclideanSpace ℝ (Fin (2 ^ i))) :
    blockGlue (c • a) (c • b) = c • blockGlue a b := block_ext (by simp) (by simp)

theorem sum_eq_blocks (v : EuclideanSpace ℝ (Fin (2 ^ (i + 1)))) :
    ∑ l, v l = ∑ l, blockFst i v l + ∑ l, blockSnd i v l := by
  rw [← (blocks i).sum_comp, Fintype.sum_sum_type]
  rfl

theorem norm_sq_eq_blocks (v : EuclideanSpace ℝ (Fin (2 ^ (i + 1)))) :
    ‖v‖ ^ 2 = ‖blockFst i v‖ ^ 2 + ‖blockSnd i v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← (blocks i).sum_comp, Fintype.sum_sum_type]
  rfl

/-! ### The representations `M_m[j]` -/

/-- The representation of the wreath product `(G × G) ⋊ ℤ/2` on `V ⊕ V` for a representation of `G`
on `V = ℝ^{2^i}`: the pairs act on the two summands and the generator of `ℤ/2` exchanges them. -/
def blockRep {G : Type} [Group G] (ρ : Representation ℝ G (EuclideanSpace ℝ (Fin (2 ^ i)))) :
    Representation ℝ (Wreath G) (EuclideanSpace ℝ (Fin (2 ^ (i + 1)))) where
  toFun g :=
    { toFun := fun v ↦ if g.right = 1 then
          blockGlue (ρ g.left.1 (blockFst i v)) (ρ g.left.2 (blockSnd i v))
        else blockGlue (ρ g.left.1 (blockSnd i v)) (ρ g.left.2 (blockFst i v))
      map_add' := fun v w ↦ by
        split_ifs <;> simp only [map_add, blockGlue_add]
      map_smul' := fun c v ↦ by
        split_ifs <;> simp only [map_smul, blockGlue_smul, RingHom.id_apply] }
  map_one' := LinearMap.ext fun v ↦ by
    refine block_ext ?_ ?_ <;> simp
  map_mul' g g' := LinearMap.ext fun v ↦ by
    obtain ⟨⟨a, b⟩, u⟩ := g
    obtain ⟨⟨a', b'⟩, u'⟩ := g'
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or u' with rfl | rfl <;>
      refine block_ext ?_ ?_ <;> simp [swapAut_neg_one]

theorem blockRep_inl {G : Type} [Group G] (ρ : Representation ℝ G (EuclideanSpace ℝ (Fin (2 ^ i))))
    (h : G × G) (v : EuclideanSpace ℝ (Fin (2 ^ (i + 1)))) :
    blockRep ρ (SemidirectProduct.inl h) v =
      blockGlue (ρ h.1 (blockFst i v)) (ρ h.2 (blockSnd i v)) := by
  simp [blockRep]

theorem blockRep_inr {G : Type} [Group G] (ρ : Representation ℝ G (EuclideanSpace ℝ (Fin (2 ^ i))))
    (v : EuclideanSpace ℝ (Fin (2 ^ (i + 1)))) :
    blockRep ρ (SemidirectProduct.inr (-1)) v = blockGlue (blockSnd i v) (blockFst i v) := by
  simp [blockRep]

/-- **The representations `M_m[j]`** of the group `𝒮_m`, on `ℝ^{2^{m-j}}`: here `i = m - j`. For
`i = 0` the pairs act trivially and the generator of the last factor `ℤ/2` acts by `-1`, and
`pieceRep (m + 1) (i + 1)` is the sum of two copies of `pieceRep m i`, exchanged by this
generator. (For `m = 0` the action is trivial.) -/
def pieceRep : ∀ m i, Representation ℝ (IteratedWreath m) (EuclideanSpace ℝ (Fin (2 ^ i)))
  | 0, _ => 1
  | m + 1, 0 =>
    { toFun := fun g ↦ (((g : Wreath (IteratedWreath m)).right : ℤ) : ℝ) • LinearMap.id
      map_one' := by
        refine LinearMap.ext fun v ↦ ?_
        change (((1 : ℤˣ) : ℤ) : ℝ) • v = v
        simp
      map_mul' := fun g g' ↦ by
        refine LinearMap.ext fun v ↦ ?_
        change ((((g : Wreath (IteratedWreath m)).right *
            (g' : Wreath (IteratedWreath m)).right : ℤˣ) : ℤ) : ℝ) • v =
          (((g : Wreath (IteratedWreath m)).right : ℤ) : ℝ) •
            (((g' : Wreath (IteratedWreath m)).right : ℤ) : ℝ) • v
        rw [smul_smul, Units.val_mul, Int.cast_mul] }
  | m + 1, i + 1 => blockRep (pieceRep m i)

/-- On `M_m[m]` the pairs `(h₁, h₂)` act trivially. -/
theorem pieceRep_pair_zero (h₁ h₂ : IteratedWreath m) (v : EuclideanSpace ℝ (Fin (2 ^ 0))) :
    pieceRep (m + 1) 0 (pair h₁ h₂) v = v := by
  change (((1 : ℤˣ) : ℤ) : ℝ) • v = v
  simp

/-- On `M_m[m]` the generator `ω` acts by `-1`. -/
theorem pieceRep_swap_zero (v : EuclideanSpace ℝ (Fin (2 ^ 0))) :
    pieceRep (m + 1) 0 (swap m) v = -v := by
  change (((-1 : ℤˣ) : ℤ) : ℝ) • v = -v
  simp

/-- The first formula in the definition of `M_m[j]`: `(h₁, h₂) (v₁, v₂) = (h₁ v₁, h₂ v₂)`. -/
theorem pieceRep_pair (h₁ h₂ : IteratedWreath m) (v : EuclideanSpace ℝ (Fin (2 ^ (i + 1)))) :
    pieceRep (m + 1) (i + 1) (pair h₁ h₂) v =
      blockGlue (pieceRep m i h₁ (blockFst i v)) (pieceRep m i h₂ (blockSnd i v)) :=
  blockRep_inl (pieceRep m i) (h₁, h₂) v

/-- The generator `ω` exchanges the summands of `M_m[j]`: `ω (v₁, v₂) = (v₂, v₁)`. -/
theorem pieceRep_swap (v : EuclideanSpace ℝ (Fin (2 ^ (i + 1)))) :
    pieceRep (m + 1) (i + 1) (swap m) v = blockGlue (blockSnd i v) (blockFst i v) :=
  blockRep_inr (pieceRep m i) v

/-- The second formula in the definition of `M_m[j]`: `ω (h₁, h₂) (v₁, v₂) = (h₂ v₂, h₁ v₁)`. -/
theorem pieceRep_swap_mul_pair (h₁ h₂ : IteratedWreath m)
    (v : EuclideanSpace ℝ (Fin (2 ^ (i + 1)))) :
    pieceRep (m + 1) (i + 1) (swap m * pair h₁ h₂) v =
      blockGlue (pieceRep m i h₂ (blockSnd i v)) (pieceRep m i h₁ (blockFst i v)) := by
  rw [map_mul, mul_apply_eq_comp, pieceRep_pair, pieceRep_swap, blockFst_glue, blockSnd_glue]

/-- A property of the elements of `𝒮_{m+1}` that holds for the pairs and for the generator of the
factor `ℤ/2`, and that is closed under products, holds for all elements. -/
theorem wreath_induction {C : IteratedWreath (m + 1) → Prop} (h1 : ∀ h₁ h₂, C (pair h₁ h₂))
    (h2 : C (swap m)) (h3 : ∀ g h, C g → C h → C (g * h)) (g) : C g := by
  obtain ⟨h₁, h₂, rfl | rfl⟩ := exists_pair_or_pair_mul_swap g
  · exact h1 _ _
  · exact h3 _ _ (h1 _ _) h2

/-- The representations `M_m[j]` are orthogonal. -/
theorem norm_pieceRep (m i : ℕ) (g : IteratedWreath m) (v : EuclideanSpace ℝ (Fin (2 ^ i))) :
    ‖pieceRep m i g v‖ = ‖v‖ := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    induction g using wreath_induction generalizing v with
    | h1 h₁ h₂ =>
      cases i with
      | zero => rw [pieceRep_pair_zero]
      | succ i =>
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), pieceRep_pair, norm_sq_eq_blocks,
          blockFst_glue, blockSnd_glue, ih, ih, ← norm_sq_eq_blocks]
    | h2 =>
      cases i with
      | zero => rw [pieceRep_swap_zero, norm_neg]
      | succ i =>
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), pieceRep_swap, norm_sq_eq_blocks,
          blockFst_glue, blockSnd_glue, add_comm, ← norm_sq_eq_blocks]
    | h3 g h hg hh => rw [map_mul, mul_apply_eq_comp, hg, hh]

/-! ### The permutation representation -/

/-- The permutation action of `𝒮_m ⊆ 𝔖_{2^m}` on `ℝ^{2^m}`. -/
def towerPermRep (m : ℕ) : Representation ℝ (IteratedWreath m) (EuclideanSpace ℝ (Fin (2 ^ m))) :=
  permutedRep ℝ (sylowHom m)

theorem towerPermRep_apply (g : IteratedWreath m) (v : EuclideanSpace ℝ (Fin (2 ^ m)))
    (l : Fin (2 ^ m)) : towerPermRep m g v (sylowHom m g l) = v l :=
  permutedRep_apply (sylowHom m) g v l

theorem towerPermRep_eq_iff {g : IteratedWreath m} {v w : EuclideanSpace ℝ (Fin (2 ^ m))} :
    towerPermRep m g v = w ↔ ∀ l, w (sylowHom m g l) = v l := by
  constructor
  · rintro rfl l
    exact towerPermRep_apply g v l
  · intro h
    refine PiLp.ext fun l ↦ ?_
    obtain ⟨l, rfl⟩ := (sylowHom m g).surjective l
    rw [towerPermRep_apply, h]

theorem towerPermRep_pair (h₁ h₂ : IteratedWreath m)
    (v : EuclideanSpace ℝ (Fin (2 ^ (m + 1)))) : towerPermRep (m + 1) (pair h₁ h₂) v =
      blockGlue (towerPermRep m h₁ (blockFst m v)) (towerPermRep m h₂ (blockSnd m v)) := by
  refine towerPermRep_eq_iff.2 fun l ↦ ?_
  obtain ⟨l | l, rfl⟩ := (blocks m).surjective l
  · rw [sylowHom_pair_inl, ← blockFst_apply, blockFst_glue, towerPermRep_apply, blockFst_apply]
  · rw [sylowHom_pair_inr, ← blockSnd_apply, blockSnd_glue, towerPermRep_apply, blockSnd_apply]

theorem towerPermRep_swap (v : EuclideanSpace ℝ (Fin (2 ^ (m + 1)))) :
    towerPermRep (m + 1) (swap m) v = blockGlue (blockSnd m v) (blockFst m v) := by
  refine towerPermRep_eq_iff.2 fun l ↦ ?_
  obtain ⟨l | l, rfl⟩ := (blocks m).surjective l
  · rw [sylowHom_swap_inl, ← blockSnd_apply, blockSnd_glue, blockFst_apply]
  · rw [sylowHom_swap_inr, ← blockFst_apply, blockFst_glue, blockSnd_apply]

theorem sum_towerPermRep (g : IteratedWreath m) (v : EuclideanSpace ℝ (Fin (2 ^ m))) :
    ∑ l, towerPermRep m g v l = ∑ l, v l := by
  rw [← Equiv.sum_comp (sylowHom m g)]
  exact Finset.sum_congr rfl fun l _ ↦ towerPermRep_apply g v l

/-- The sum of the coordinates. -/
def coordinateSum (m : ℕ) : EuclideanSpace ℝ (Fin (2 ^ m)) →ₗ[ℝ] ℝ where
  toFun v := ∑ l, v l
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := (Finset.mul_sum _ _ _).symm

/-- The space `W_{2^m}` of the vectors with coordinate sum zero. -/
def sumZeroSpace (m : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin (2 ^ m))) :=
  LinearMap.ker (coordinateSum m)

theorem mem_sumZeroSpace {v : EuclideanSpace ℝ (Fin (2 ^ m))} :
    v ∈ sumZeroSpace m ↔ ∑ l, v l = 0 := Iff.rfl

/-- **The representation `L_m`**: the action of `𝒮_m ⊆ 𝔖_{2^m}` on `W_{2^m}` by permutation of the
coordinates. -/
def sumZeroRep (m : ℕ) : Representation ℝ (IteratedWreath m) (sumZeroSpace m) where
  toFun g := (towerPermRep m g).restrict fun v (hv : ∑ l, v l = 0) ↦
    show ∑ l, towerPermRep m g v l = 0 by rw [sum_towerPermRep, hv]
  map_one' := LinearMap.ext fun v ↦ Subtype.ext (by
    change towerPermRep m 1 v = v
    rw [map_one]
    rfl)
  map_mul' g g' := LinearMap.ext fun v ↦ Subtype.ext (by
    change towerPermRep m (g * g') v = towerPermRep m g (towerPermRep m g' v)
    rw [map_mul]
    rfl)

@[simp] theorem coe_sumZeroRep (g : IteratedWreath m) (v : sumZeroSpace m) :
    (sumZeroRep m g v : EuclideanSpace ℝ (Fin (2 ^ m))) = towerPermRep m g v := rfl

theorem finrank_sumZeroSpace (m : ℕ) : finrank ℝ (sumZeroSpace m) + 1 = 2 ^ m := by
  have h1 : Function.Surjective (coordinateSum m) := fun c ↦
    ⟨c • EuclideanSpace.single ⟨0, Nat.two_pow_pos m⟩ 1, by
      rw [map_smul]
      change c • ∑ l, EuclideanSpace.single (⟨0, Nat.two_pow_pos m⟩ : Fin (2 ^ m)) (1 : ℝ) l = c
      simp⟩
  have h := LinearMap.finrank_range_add_finrank_ker (coordinateSum m)
  rw [LinearMap.range_eq_top.2 h1, finrank_top, finrank_self, finrank_euclideanSpace_fin,
    add_comm] at h
  exact h

/-! ### The decomposition -/

/-- The component `ℝ^{2^m} → M_m[m - i]`: for `i = 0` it is the difference of the sums of the
coordinates in the two blocks, and for `i > 0` it is given by the components of the two blocks. -/
def pieceComponent :
    ∀ m i, EuclideanSpace ℝ (Fin (2 ^ m)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 ^ i))
  | 0, _ => 0
  | m + 1, 0 =>
    { toFun := fun v ↦ WithLp.toLp 2 fun _ ↦ ∑ l, blockFst m v l - ∑ l, blockSnd m v l
      map_add' := fun v w ↦ PiLp.ext fun _ ↦ by
        simp only [map_add, PiLp.add_apply, Finset.sum_add_distrib]
        ring
      map_smul' := fun c v ↦ PiLp.ext fun _ ↦ by
        simp only [map_smul, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]
        ring }
  | m + 1, i + 1 =>
    { toFun := fun v ↦ blockGlue (pieceComponent m i (blockFst m v))
        (pieceComponent m i (blockSnd m v))
      map_add' := fun v w ↦ by simp only [map_add, blockGlue_add]
      map_smul' := fun c v ↦ by simp only [map_smul, blockGlue_smul, RingHom.id_apply] }

theorem pieceComponent_zero_apply (v : EuclideanSpace ℝ (Fin (2 ^ (m + 1)))) (l : Fin (2 ^ 0)) :
    pieceComponent (m + 1) 0 v l = ∑ l, blockFst m v l - ∑ l, blockSnd m v l := rfl

theorem pieceComponent_succ (v : EuclideanSpace ℝ (Fin (2 ^ (m + 1)))) :
    pieceComponent (m + 1) (i + 1) v =
      blockGlue (pieceComponent m i (blockFst m v)) (pieceComponent m i (blockSnd m v)) := rfl

/-- The components are equivariant. -/
theorem pieceComponent_smul (m i : ℕ) (g : IteratedWreath m) (v : EuclideanSpace ℝ (Fin (2 ^ m))) :
    pieceComponent m i (towerPermRep m g v) = pieceRep m i g (pieceComponent m i v) := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    induction g using wreath_induction generalizing v with
    | h1 h₁ h₂ =>
      rw [towerPermRep_pair]
      cases i with
      | zero =>
        rw [pieceRep_pair_zero]
        refine PiLp.ext fun l ↦ ?_
        rw [pieceComponent_zero_apply, pieceComponent_zero_apply, blockFst_glue, blockSnd_glue,
          sum_towerPermRep, sum_towerPermRep]
      | succ i =>
        rw [pieceRep_pair, pieceComponent_succ, pieceComponent_succ, blockFst_glue, blockSnd_glue,
          blockFst_glue, blockSnd_glue, ih, ih]
    | h2 =>
      rw [towerPermRep_swap]
      cases i with
      | zero =>
        rw [pieceRep_swap_zero]
        refine PiLp.ext fun l ↦ ?_
        rw [PiLp.neg_apply, pieceComponent_zero_apply, pieceComponent_zero_apply, blockFst_glue,
          blockSnd_glue, neg_sub]
      | succ i =>
        rw [pieceRep_swap, pieceComponent_succ, pieceComponent_succ, blockFst_glue, blockSnd_glue,
          blockFst_glue, blockSnd_glue]
    | h3 g h hg hh =>
      rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hg, hh]

/-- A vector with coordinate sum zero is determined by its components. -/
theorem eq_zero_of_pieceComponent {v : EuclideanSpace ℝ (Fin (2 ^ m))} (h0 : ∑ l, v l = 0)
    (h : ∀ i < m, pieceComponent m i v = 0) : v = 0 := by
  induction m with
  | zero =>
    refine PiLp.ext fun l ↦ ?_
    obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [PiLp.zero_apply, ← h0]
    exact (Fin.sum_univ_one _).symm
  | succ m ih =>
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin (2 ^ 0)) ↦ u 0) (h 0 m.succ_pos)
    simp only [pieceComponent_zero_apply, PiLp.zero_apply] at h1
    rw [sum_eq_blocks] at h0
    have h2 (i) (hi : i < m) := h (i + 1) (by omega)
    refine block_ext ?_ ?_
    · rw [map_zero]
      refine ih (by linarith) fun i hi ↦ ?_
      simpa [pieceComponent_succ] using congrArg (blockFst i) (h2 i hi)
    · rw [map_zero]
      refine ih (by linarith) fun i hi ↦ ?_
      simpa [pieceComponent_succ] using congrArg (blockSnd i) (h2 i hi)

/-- The space of the sum `M_m[1] ⊕ ⋯ ⊕ M_m[m]`. -/
abbrev PieceSum (m : ℕ) : Type := PiLp 2 fun i : Fin m ↦ EuclideanSpace ℝ (Fin (2 ^ (i : ℕ)))

/-- **The representation `M_m[1] ⊕ ⋯ ⊕ M_m[m]`**. The summand with the index `i < m` is
`M_m[m - i]`. -/
def pieceSumRep (m : ℕ) : Representation ℝ (IteratedWreath m) (PieceSum m) where
  toFun g :=
    { toFun := fun v ↦ WithLp.toLp 2 fun i ↦ pieceRep m i g (v i)
      map_add' := fun v w ↦ PiLp.ext fun i ↦ map_add _ (v i) (w i)
      map_smul' := fun c v ↦ PiLp.ext fun i ↦ map_smul _ c (v i) }
  map_one' := LinearMap.ext fun v ↦ PiLp.ext fun i ↦ by
    change pieceRep m i 1 (v i) = v i
    rw [map_one]
    rfl
  map_mul' g g' := LinearMap.ext fun v ↦ PiLp.ext fun i ↦ by
    change pieceRep m i (g * g') (v i) = pieceRep m i g (pieceRep m i g' (v i))
    rw [map_mul]
    rfl

@[simp] theorem pieceSumRep_apply (g : IteratedWreath m) (v : PieceSum m) (i : Fin m) :
    pieceSumRep m g v i = pieceRep m i g (v i) := rfl

theorem finrank_pieceSum (m : ℕ) : finrank ℝ (PieceSum m) + 1 = 2 ^ m := by
  rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, finrank_pi_fintype]
  simp only [finrank_euclideanSpace_fin]
  rw [Fin.sum_univ_eq_sum_range fun i ↦ 2 ^ i, Nat.geomSum_eq le_rfl, Nat.div_one]
  exact Nat.sub_add_cancel Nat.one_le_two_pow

/-- The components of a vector with coordinate sum zero. -/
def sumZeroComponents (m : ℕ) : sumZeroSpace m →ₗ[ℝ] PieceSum m where
  toFun v := WithLp.toLp 2 fun i ↦ pieceComponent m i v
  map_add' v w := PiLp.ext fun _ ↦ map_add _ (v : EuclideanSpace ℝ (Fin (2 ^ m))) w
  map_smul' c v := PiLp.ext fun _ ↦ map_smul _ c (v : EuclideanSpace ℝ (Fin (2 ^ m)))

theorem sumZeroComponents_injective (m : ℕ) : Function.Injective (sumZeroComponents m) :=
  (injective_iff_map_eq_zero _).2 fun v hv ↦ Subtype.ext (eq_zero_of_pieceComponent v.2
    fun i hi ↦ congrArg (fun u : PieceSum m ↦ u ⟨i, hi⟩) hv)

/-- **The decomposition `L_m ≅ M_m[1] ⊕ ⋯ ⊕ M_m[m]`**: Lemma 6.1 of P. V. M. Blagojević,
F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler, *Equivariant cohomology of configuration spaces
mod 2* (2021), arXiv:2004.12350. The isomorphism is equivariant by `sumZeroEquiv_smul`. -/
def sumZeroEquiv (m : ℕ) : sumZeroSpace m ≃ₗ[ℝ] PieceSum m :=
  LinearEquiv.ofInjectiveOfFinrankEq (sumZeroComponents m) (sumZeroComponents_injective m)
    (Nat.add_right_cancel ((finrank_sumZeroSpace m).trans (finrank_pieceSum m).symm))

theorem sumZeroEquiv_apply (v : sumZeroSpace m) (i : Fin m) :
    sumZeroEquiv m v i = pieceComponent m i v := rfl

/-- The isomorphism `L_m ≅ M_m[1] ⊕ ⋯ ⊕ M_m[m]` is equivariant for the group `𝒮_m`. -/
theorem sumZeroEquiv_smul (g : IteratedWreath m) (v : sumZeroSpace m) :
    sumZeroEquiv m (sumZeroRep m g v) = pieceSumRep m g (sumZeroEquiv m v) :=
  PiLp.ext fun i ↦ pieceComponent_smul m i g v

end TopComb.WreathTower
