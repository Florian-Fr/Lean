module

public import TopComb.Cech.SmithGysinRank
public import TopComb.Smith.InvariantBound.RankSteps

/-!
# Ranks of the kernels and cokernels of the powers of an operator of degree two

Let `T` be an endomorphism of a vector space `V` and let `G n ⊆ V`, `n ∈ ℤ`, be subspaces with
`T (G n) ⊆ G (n + 2)`. For `d ≥ 0` put

`b d n = dim (G n / Tᵈ G (n - 2 d)) + dim (G (n + 1 - 2 d) ∩ ker Tᵈ)`.

This is the dimension of the middle term `W` of an exact sequence
`G (n - 2 d) → G n → W → G (n + 1 - 2 d) → G (n + 1)` whose outer maps are `Tᵈ`. We show
`b d n ≤ ∑_{j < d} b 1 (n - 2 j)`, with equality if `T` is injective. This replaces the spectral
sequence in T. tom Dieck, *Transformation Groups* (de Gruyter 1987), III.(6.3) and (6.4).

* `TopComb.OperatorPowers.middleRank`: the number `b d n`;
* `TopComb.OperatorPowers.middleRank_le_sum`: the inequality;
* `TopComb.OperatorPowers.middleRank_eq_sum`: the equality for injective `T`;
* `TopComb.OperatorPowers.le_middleRank`: the bound from below by `dim G (n + 1 - 2 d)`.
-/

@[expose] public section

noncomputable section

open Module

namespace TopComb

universe v w

/-- The rank of the middle term of an exact sequence `A → B → C` is the sum of the ranks of the two
maps. -/
theorem rankENat_eq_range_add_range {k : Type v} [Field k] {A B C : Type w} [AddCommGroup A]
    [Module k A] [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C] {f : A →ₗ[k] B}
    {g : B →ₗ[k] C} (h : Function.Exact f g) :
    rankENat k B = rankENat k (LinearMap.range f) + rankENat k (LinearMap.range g) := by
  rw [← rankENat_ker_add_range g, h.linearMap_ker_eq]

/-- A quotient of a module has at most its rank. -/
theorem rankENat_le_of_surjective {k : Type v} [Field k] {A B : Type w} [AddCommGroup A]
    [Module k A] [AddCommGroup B] [Module k B] (f : A →ₗ[k] B) (hf : Function.Surjective f) :
    rankENat k B ≤ rankENat k A := by
  rw [← rankENat_ker_add_range f,
    rankENat_congr (LinearEquiv.ofTop _ (LinearMap.range_eq_top.2 hf))]
  exact self_le_add_left _ _

namespace OperatorPowers

variable {k : Type v} [Field k] {V : Type w} [AddCommGroup V] [Module k V]

/-- The rank of `B / A` for subspaces `A ⊆ B`. -/
def relativeRank (A B : Submodule k V) : ℕ∞ := rankENat k (B ⧸ A.submoduleOf B)

/-- The relative rank of a subspace in itself is zero. -/
theorem relativeRank_self (A : Submodule k V) : relativeRank A A = 0 := by
  have : Subsingleton (A ⧸ A.submoduleOf A) := by
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact (Submodule.Quotient.eq _).2 (x - y).2
  exact rankENat_eq_zero

/-- Relative ranks are additive in a chain of subspaces. -/
theorem relativeRank_add {A B C : Submodule k V} (hAB : A ≤ B) (hBC : B ≤ C) :
    relativeRank A C = relativeRank A B + relativeRank B C := by
  let f : (B ⧸ A.submoduleOf B) →ₗ[k] (C ⧸ A.submoduleOf C) :=
    Submodule.mapQ _ _ (Submodule.inclusion hBC) fun _ h ↦ h
  let g : (C ⧸ A.submoduleOf C) →ₗ[k] (C ⧸ B.submoduleOf C) :=
    Submodule.mapQ _ _ LinearMap.id fun _ h ↦ hAB h
  refine rankENat_eq_add_of_shortExact (f := f) (g := g) ?_ ?_ ?_
  · refine (injective_iff_map_eq_zero f).2 fun x hx ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have h : Submodule.inclusion hBC x ∈ A.submoduleOf C := (Submodule.Quotient.mk_eq_zero _).1 hx
    exact (Submodule.Quotient.mk_eq_zero _).2 h
  · intro x
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine (Submodule.Quotient.mk_eq_zero _).trans ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · exact ⟨Submodule.Quotient.mk ⟨x.1, hx⟩, rfl⟩
    · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      have h := (Submodule.Quotient.eq _).1 hy
      have h' : y.1 - x.1 ∈ A := h
      change x.1 ∈ B
      rw [← sub_sub_cancel y.1 x.1]
      exact B.sub_mem y.2 (hAB h')
  · intro x
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨Submodule.Quotient.mk x, rfl⟩

/-- The map of quotients `B / A → φ B / φ A`. -/
def relativeMap (φ : V →ₗ[k] V) (A B : Submodule k V) :
    (B ⧸ A.submoduleOf B) →ₗ[k] (B.map φ ⧸ (A.map φ).submoduleOf (B.map φ)) :=
  Submodule.mapQ _ _ (φ.submoduleMap B) fun x hx ↦ ⟨x.1, hx, rfl⟩

/-- The map of quotients is onto. -/
theorem surjective_relativeMap (φ : V →ₗ[k] V) (A B : Submodule k V) :
    Function.Surjective (relativeMap φ A B) := by
  intro x
  obtain ⟨⟨_, y, hy, rfl⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨Submodule.Quotient.mk ⟨y, hy⟩, rfl⟩

/-- A linear map does not increase relative ranks. -/
theorem relativeRank_map_le (φ : V →ₗ[k] V) (A B : Submodule k V) :
    relativeRank (A.map φ) (B.map φ) ≤ relativeRank A B :=
  rankENat_le_of_surjective _ (surjective_relativeMap φ A B)

/-- An injective linear map preserves relative ranks. -/
theorem relativeRank_map_eq {φ : V →ₗ[k] V} (hφ : Function.Injective φ) (A B : Submodule k V) :
    relativeRank (A.map φ) (B.map φ) = relativeRank A B := by
  refine (rankENat_congr (LinearEquiv.ofBijective (relativeMap φ A B) ⟨?_, ?_⟩)).symm
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y, hy, h⟩ := (Submodule.Quotient.mk_eq_zero _).1 hx
    exact (Submodule.Quotient.mk_eq_zero _).2 (show x.1 ∈ A from (hφ h : y = x.1) ▸ hy)
  · exact surjective_relativeMap φ A B

variable (T : V →ₗ[k] V) (G : ℤ → Submodule k V)

/-- The image `Tᵈ G (n - 2 d)`. -/
def powerImage (d : ℕ) (n : ℤ) : Submodule k V := (G (n - 2 * d)).map (T ^ d)

/-- The kernel `G n ∩ ker Tᵈ`. -/
def powerKernel (d : ℕ) (n : ℤ) : Submodule k V := G n ⊓ LinearMap.ker (T ^ d)

/-- The dimension of the middle term of an exact sequence
`G (n - 2 d) → G n → W → G (n + 1 - 2 d) → G (n + 1)` with outer maps `Tᵈ`. -/
def middleRank (d : ℕ) (n : ℤ) : ℕ∞ :=
  relativeRank (powerImage T G d n) (G n) + rankENat k (powerKernel T G d (n + 1 - 2 * d))

variable {T G}

/-- For `d = 0` the middle term is zero. -/
theorem middleRank_zero (n : ℤ) : middleRank T G 0 n = 0 := by
  have h₁ : powerImage T G 0 n = G n := by
    simp [powerImage, Module.End.one_eq_id]
  have h₂ : Subsingleton (powerKernel T G 0 (n + 1 - 2 * (0 : ℕ))) := by
    refine ⟨fun x y ↦ Subtype.ext ?_⟩
    have hx : x.1 = 0 := x.2.2
    have hy : y.1 = 0 := y.2.2
    rw [hx, hy]
  rw [middleRank, h₁, relativeRank_self, rankENat_eq_zero, add_zero]

variable (hT : ∀ n, ∀ x ∈ G n, T x ∈ G (n + 2))

include hT

/-- The powers of `T` raise the degree by `2 d`. -/
theorem pow_mem (d : ℕ) (n : ℤ) {x : V} (hx : x ∈ G n) : (T ^ d) x ∈ G (n + 2 * d) := by
  induction d with
  | zero => simpa using hx
  | succ d ih =>
    rw [pow_succ', mul_apply_eq_comp]
    have h := hT _ _ ih
    rwa [show n + 2 * (d : ℤ) + 2 = n + 2 * ((d + 1 : ℕ) : ℤ) by push_cast; ring] at h

/-- The image of the power lies in the subspace. -/
theorem powerImage_le (d : ℕ) (n : ℤ) : powerImage T G d n ≤ G n := by
  rintro _ ⟨x, hx, rfl⟩
  have h := pow_mem hT d _ hx
  rwa [sub_add_cancel] at h

omit hT in
/-- The image of `Tᵈ⁺¹` is the image under `Tᵈ` of the image of `T`. -/
theorem powerImage_succ (d : ℕ) (n : ℤ) :
    powerImage T G (d + 1) n = (powerImage T G 1 (n - 2 * d)).map (T ^ d) := by
  rw [powerImage, powerImage, ← Submodule.map_comp, pow_one]
  have h : n - 2 * (d : ℤ) - 2 * ((1 : ℕ) : ℤ) = n - 2 * ((d + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [h, pow_succ]
  rfl

/-- The cokernel of `Tᵈ⁺¹` is an extension of the cokernel of `Tᵈ` by an image of that of `T`. -/
theorem relativeRank_powerImage_succ (d : ℕ) (n : ℤ) :
    relativeRank (powerImage T G (d + 1) n) (G n) =
      relativeRank ((powerImage T G 1 (n - 2 * d)).map (T ^ d)) ((G (n - 2 * d)).map (T ^ d)) +
        relativeRank (powerImage T G d n) (G n) := by
  rw [powerImage_succ]
  exact relativeRank_add (Submodule.map_mono (powerImage_le hT 1 _)) (powerImage_le hT d n)

/-- The kernel of `Tᵈ⁺¹` is an extension of a part of the kernel of `Tᵈ` by the kernel of `T`. -/
theorem rankENat_powerKernel_succ_le (d : ℕ) (n : ℤ) :
    rankENat k (powerKernel T G (d + 1) n) ≤
      rankENat k (powerKernel T G 1 n) + rankENat k (powerKernel T G d (n + 2)) := by
  let f : powerKernel T G 1 n →ₗ[k] powerKernel T G (d + 1) n :=
    Submodule.inclusion fun x hx ↦ ⟨hx.1, by
      have h : (T ^ 1) x = 0 := hx.2
      change (T ^ (d + 1)) x = 0
      rw [pow_succ, mul_apply_eq_comp, ← pow_one T, h, map_zero]⟩
  let g : powerKernel T G (d + 1) n →ₗ[k] powerKernel T G d (n + 2) :=
    (T.domRestrict _).codRestrict _ fun x ↦ ⟨hT n _ x.2.1, by
      have h : (T ^ (d + 1)) x.1 = 0 := x.2.2
      rw [pow_succ, mul_apply_eq_comp] at h
      exact h⟩
  refine rankENat_le_of_exact (f := f) (g := g) fun x ↦ ⟨fun hx ↦ ?_, ?_⟩
  · have h : T x.1 = 0 := congrArg Subtype.val hx
    exact ⟨⟨x.1, x.2.1, (pow_one T).symm ▸ h⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    have h : (T ^ 1) y.1 = 0 := y.2.2
    rw [pow_one] at h
    exact Subtype.ext h

/-- **The inductive step.** -/
theorem middleRank_succ_le (d : ℕ) (n : ℤ) :
    middleRank T G (d + 1) n ≤ middleRank T G d n + middleRank T G 1 (n - 2 * d) := by
  have h₁ := relativeRank_powerImage_succ hT d n
  have h₂ := relativeRank_map_le (T ^ d) (powerImage T G 1 (n - 2 * d)) (G (n - 2 * d))
  have h₃ := rankENat_powerKernel_succ_le hT d (n + 1 - 2 * ((d + 1 : ℕ) : ℤ))
  rw [show n + 1 - 2 * ((d + 1 : ℕ) : ℤ) + 2 = n + 1 - 2 * d by push_cast; ring] at h₃
  have h₄ : n - 2 * d + 1 - 2 * ((1 : ℕ) : ℤ) = n + 1 - 2 * ((d + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [middleRank, middleRank, middleRank, h₁, h₄]
  calc _ ≤ (relativeRank (powerImage T G 1 (n - 2 * d)) (G (n - 2 * d)) +
        relativeRank (powerImage T G d n) (G n)) + (rankENat k
          (powerKernel T G 1 (n + 1 - 2 * ((d + 1 : ℕ) : ℤ))) +
            rankENat k (powerKernel T G d (n + 1 - 2 * d))) :=
        add_le_add (add_le_add h₂ le_rfl) h₃
    _ = _ := by abel

/-- **The upper bound**: `b d n ≤ ∑_{j < d} b 1 (n - 2 j)`. -/
theorem middleRank_le_sum (d : ℕ) (n : ℤ) :
    middleRank T G d n ≤ ∑ j ∈ Finset.range d, middleRank T G 1 (n - 2 * j) := by
  induction d with
  | zero => simp [middleRank_zero]
  | succ d ih =>
    rw [Finset.sum_range_succ]
    exact (middleRank_succ_le hT d n).trans (add_le_add ih le_rfl)

/-- **The equality** `b d n = ∑_{j < d} b 1 (n - 2 j)` for an injective operator. -/
theorem middleRank_eq_sum (hi : Function.Injective T) (d : ℕ) (n : ℤ) :
    middleRank T G d n = ∑ j ∈ Finset.range d, middleRank T G 1 (n - 2 * j) := by
  have hp (d : ℕ) : Function.Injective (T ^ d) := by
    rw [FunLike.coe_pow_eq_iterate]
    exact hi.iterate d
  have hk (d : ℕ) (n : ℤ) : rankENat k (powerKernel T G d n) = 0 := by
    have : Subsingleton (powerKernel T G d n) := by
      refine ⟨fun x y ↦ Subtype.ext (hp d ?_)⟩
      have hx : (T ^ d) x.1 = 0 := x.2.2
      have hy : (T ^ d) y.1 = 0 := y.2.2
      rw [hx, hy]
    exact rankENat_eq_zero
  induction d with
  | zero => simp [middleRank_zero]
  | succ d ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [middleRank, hk, add_zero]
    rw [relativeRank_powerImage_succ hT, relativeRank_map_eq (hp d), add_comm]

/-- **The lower bound**: if `G (n + 1) = 0`, then `b d n ≥ dim G (n + 1 - 2 d)`. -/
theorem le_middleRank (d : ℕ) (n : ℤ) (h : G (n + 1) = ⊥) :
    rankENat k (G (n + 1 - 2 * d)) ≤ middleRank T G d n := by
  refine le_trans (rankENat_mono (le_inf le_rfl fun x hx ↦ ?_)) (self_le_add_left _ _)
  have hx' := pow_mem hT d _ hx
  rw [sub_add_cancel, h] at hx'
  exact hx'

end OperatorPowers

end TopComb
