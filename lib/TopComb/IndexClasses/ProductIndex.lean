module

public import TopComb.FramedManifolds.Index
public import TopComb.FramedManifolds.ProductPowers
public import TopComb.IndexClasses.ProductForms
import TopComb.Cohomology.LerayHirschProduct
import TauCeti.Topology.Category.TopCat.Monoidal

@[expose] public section

/-!
# The index of a product

Let `X` and `Y` be spaces with finite-dimensional real cohomology, for instance closed manifolds.

* **The Künneth theorem** (`TopComb.IndexClasses.bijective_sum_crossCup`): for bases `b p` of the
  groups `Hᵖ(Y; ℝ)` every class of `Hⁿ(X × Y; ℝ)` is in exactly one way a sum of products
  `a × bᵢ`.
* **The index of a product** (`TopComb.IndexClasses.cupIndex_prod`): let `μ` and `μ'` be functionals
  on `Hᵈ(X; ℝ)` and `Hᵈ'(Y; ℝ)`, `d = 2 m`, `d' = 2 m'`, and let `ν` be the functional on
  `Hᵈ⁺ᵈ'(X × Y; ℝ)` with `ν(a × b) = μ(a) μ'(b)` and with `ν(a × b) = 0` in the other bidegrees.
  Then `index ν = index μ · index μ'`. Both sides are `0` if `m` or `m'` is odd.
* **Odd dimensions** (`TopComb.IndexClasses.cupIndex_prod_of_odd`): for odd `d` and `d'` the index
  of `ν` is `0`.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Module Set TauCeti
open TopComb.FramedManifolds

namespace TopComb.IndexClasses

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {p q n : ℕ}

/-- **The product** `a × b ∈ Hⁿ(X × Y; ℝ)` of `a ∈ Hᵖ(X; ℝ)` and `b ∈ H^q(Y; ℝ)`. -/
def crossCup (h : p + q = n) : AbsH ℝ X p →ₗ[ℝ] AbsH ℝ Y q →ₗ[ℝ] AbsH ℝ (X × Y) n :=
  (cohomologyCup h).compl₁₂ (absPull (ContinuousMap.fst : C(X × Y, X)) p)
    (absPull (ContinuousMap.snd : C(X × Y, Y)) q)

theorem crossCup_apply (h : p + q = n) (a : AbsH ℝ X p) (b : AbsH ℝ Y q) :
    crossCup h a b = cohomologyCup h (absPull (ContinuousMap.fst : C(X × Y, X)) p a)
      (absPull (ContinuousMap.snd : C(X × Y, Y)) q b) := rfl

/-- **The product of two products**: `(a × b) ⌣ (a' × b') = (-1)^{|b| |a'|} (a ⌣ a') × (b ⌣ b')`. -/
theorem cohomologyCup_crossCup {p' q' n' i j m : ℕ} (h : p + q = n) (h' : p' + q' = n')
    (hi : p + p' = i) (hj : q + q' = j) (hm : i + j = m) (hm' : n + n' = m) (a : AbsH ℝ X p)
    (b : AbsH ℝ Y q) (a' : AbsH ℝ X p') (b' : AbsH ℝ Y q') :
    cohomologyCup hm' (crossCup h a b) (crossCup h' a' b') =
      (-1 : ℤ) ^ (q * p') • crossCup hm (cohomologyCup hi a a') (cohomologyCup hj b b') := by
  simp only [crossCup_apply, cohomologyCup_absPull]
  generalize absPull (ContinuousMap.fst : C(X × Y, X)) p a = x
  generalize absPull (ContinuousMap.fst : C(X × Y, X)) p' a' = x'
  generalize absPull (ContinuousMap.snd : C(X × Y, Y)) q b = y
  generalize absPull (ContinuousMap.snd : C(X × Y, Y)) q' b' = y'
  rw [cohomologyCup_assoc h hm' (r := n') (m' := q + n') rfl (by omega),
    ← cohomologyCup_assoc (p := q) (q := p') (r := q') (m := q + p') rfl (by omega) h' rfl,
    cohomologyCup_comm (p := p') (q := q) (by omega) rfl x' y, map_zsmul, LinearMap.smul_apply,
    map_zsmul, cohomologyCup_assoc (p := p') (q := q) (r := q') (m' := j) (by omega) (by omega) hj
      (by omega), ← cohomologyCup_assoc hi hm (by omega) (by omega), mul_comm]

/-- **The Künneth theorem**, for bases of the cohomology of the second factor. -/
theorem bijective_sum_crossCup {ι : ℕ → Type} [∀ p, Fintype (ι p)]
    (b : ∀ p, Basis (ι p) ℝ (AbsH ℝ Y p)) (n : ℕ) :
    Function.Bijective fun a : ∀ j : LHIndex ι n, AbsH ℝ X j.1.1.2 ↦
      ∑ j, crossCup j.add_eq (a j) (b _ j.2) := by
  let pr₂ : TopCat.of (X × Y) ⟶ TopCat.of Y := TopCat.ofHom ContinuousMap.snd
  let pr₁ : TopCat.of (X × Y) ⟶ TopCat.of X := TopCat.ofHom ContinuousMap.fst
  let c : ∀ p, ι p → AbsH ℝ (X × Y) p := fun p i ↦ cohomologyMap pr₂ p (b p i)
  have h : Function.Bijective (absLerayHirsch (ModuleCat.of ℝ ℝ) (TopCat.of (X × Y)) pr₁ c n) := by
    refine bijective_absLerayHirsch_prod (TopCat.of X) (TopCat.of Y) c
      (fun p ↦ Module.Finite.of_basis (b p)) (fun x p ↦ ?_) n
    have he : (fun i ↦ TopCat.singularCohomologyMap
        (TopCat.prodFiberInclusion (TopCat.of X) (TopCat.of Y) x) p (c p i)) = b p := by
      funext i
      refine (cohomologyMap_comp _ _ p (b p i)).symm.trans ?_
      refine Eq.trans ?_ (cohomologyMap_id p (b p i))
      exact congrArg (fun f ↦ cohomologyMap f p (b p i))
        (TopCat.prodFiberInclusion_snd (TopCat.of X) (TopCat.of Y) x)
    rw [he]
    exact ⟨(b p).linearIndependent, (b p).span_eq.ge⟩
  have h₁ : (fun a : ∀ j : LHIndex ι n, AbsH ℝ X j.1.1.2 ↦
      ∑ j, crossCup j.add_eq (a j) (b _ j.2)) =
        absLerayHirsch (ModuleCat.of ℝ ℝ) (TopCat.of (X × Y)) pr₁ c n :=
    funext fun a ↦ by
      refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
        (absLerayHirsch_apply (ModuleCat.of ℝ ℝ) (TopCat.of (X × Y)) pr₁ c n a).symm
      exact congrArg (fun φ ↦ (TopCat.of (X × Y)).singularCup ℝ (λ_ (𝟙_ (ModuleCat.{0} ℝ))).inv φ
        j.1.1.2 j.1.1.1 n j.add_eq (cohomologyMap pr₁ j.1.1.2 (a j)) (c j.1.1.1 j.2))
        unitors_equal
  rw [h₁]
  exact h

section Index

variable {ι : ℕ → Type} [∀ p, Fintype (ι p)] (b : ∀ p, Basis (ι p) ℝ (AbsH ℝ Y p)) {D d d' : ℕ}

omit [∀ p, Fintype (ι p)] in
/-- The pairing of the classes `x × bⱼ` and `y × bₖ`. -/
def crossPairing (hn : n + n = D) (ν : AbsH ℝ (X × Y) D →ₗ[ℝ] ℝ) (j k : LHIndex ι n) :
    AbsH ℝ X j.1.1.2 →ₗ[ℝ] AbsH ℝ X k.1.1.2 →ₗ[ℝ] ℝ :=
  ((cohomologyCup hn).compl₁₂ ((crossCup j.add_eq).flip (b _ j.2))
    ((crossCup k.add_eq).flip (b _ k.2))).compr₂ ν

omit [∀ p, Fintype (ι p)] in
theorem crossPairing_apply (hn : n + n = D) (ν : AbsH ℝ (X × Y) D →ₗ[ℝ] ℝ) (j k : LHIndex ι n)
    (x : AbsH ℝ X j.1.1.2) (y : AbsH ℝ X k.1.1.2) : crossPairing b hn ν j k x y =
      ν (cohomologyCup hn (crossCup j.add_eq x (b _ j.2)) (crossCup k.add_eq y (b _ k.2))) := rfl

/-- **Reduction to the middle bidegrees**: the index of a functional on `H^D(X × Y; ℝ)` that is zero
on the products of a bidegree `(i, j)` with `i ≠ d` is the index of its restriction to the products
of the classes in the degree `d / 2` of the first factor. -/
theorem cupIndex_eq_middle [∀ q, FiniteDimensional ℝ (AbsH ℝ X q)] (hn : n + n = D)
    (ν : AbsH ℝ (X × Y) D →ₗ[ℝ] ℝ) (h₀ : ∀ i j (h : i + j = D), i ≠ d → ∀ (a : AbsH ℝ X i)
      (b : AbsH ℝ Y j), ν (crossCup h a b) = 0)
    {Q₀ : QuadraticForm ℝ (∀ j : {j : LHIndex ι n // 2 * (j.1.1.2 : ℤ) - d = 0},
      AbsH ℝ X j.1.1.1.2)}
    (hQ₀ : ∀ x, Q₀ x = ∑ j : {j : LHIndex ι n // 2 * (j.1.1.2 : ℤ) - d = 0},
      ∑ k : {j : LHIndex ι n // 2 * (j.1.1.2 : ℤ) - d = 0},
        crossPairing b hn ν j k (x j) (x k)) :
    cupIndex hn ν = quadIndex Q₀ := by
  let e := LinearEquiv.ofBijective (∑ j : LHIndex ι n, ((crossCup j.add_eq).flip (b _ j.2) :
    AbsH ℝ X j.1.1.2 →ₗ[ℝ] AbsH ℝ (X × Y) n) ∘ₗ LinearMap.proj j) (by
      convert bijective_sum_crossCup (X := X) b n using 1
      funext a
      simp)
  have he (a) : e a = ∑ j, crossCup j.add_eq (a j) (b _ j.2) := by simp [e]
  refine (quadIndex_eq_of_linearEquiv (Q := (cupForm hn ν).comp e.toLinearMap) e
    fun _ ↦ rfl).symm.trans ?_
  refine quadIndex_eq_of_weights (fun j : LHIndex ι n ↦ 2 * (j.1.1.2 : ℤ) - d)
    (fun j k ↦ crossPairing b hn ν j k) (fun j k hjk ↦ ?_) (fun x ↦ ?_) hQ₀
  · refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
    have h₁ := j.add_eq
    have h₂ := k.add_eq
    rw [crossPairing_apply, cohomologyCup_crossCup j.add_eq k.add_eq rfl rfl (by omega) hn,
      map_zsmul, h₀ _ _ _ (by omega), smul_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  · change ν (cohomologyCup hn (e x) (e x)) = _
    rw [he]
    simp only [map_sum, LinearMap.sum_apply]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ rfl)

/-- **Odd dimensions**: for odd `d` a functional on `H^D(X × Y; ℝ)` that is zero on the products of
the bidegrees `(i, j)` with `i ≠ d` has index `0`. -/
theorem cupIndex_prod_of_odd [∀ q, FiniteDimensional ℝ (AbsH ℝ X q)]
    [∀ q, FiniteDimensional ℝ (AbsH ℝ Y q)] (hd : Odd d) (hn : n + n = D)
    (ν : AbsH ℝ (X × Y) D →ₗ[ℝ] ℝ) (h₀ : ∀ i j (h : i + j = D), i ≠ d → ∀ (a : AbsH ℝ X i)
      (b : AbsH ℝ Y j), ν (crossCup h a b) = 0) : cupIndex hn ν = 0 := by
  let ι : ℕ → Type := fun p ↦ Fin (finrank ℝ (AbsH ℝ Y p))
  let b : ∀ p, Basis (ι p) ℝ (AbsH ℝ Y p) := fun p ↦ finBasis ℝ _
  have hJ : IsEmpty {j : LHIndex ι n // 2 * (j.1.1.2 : ℤ) - d = 0} :=
    ⟨fun j ↦ by have := j.2; obtain ⟨k, rfl⟩ := hd; omega⟩
  rw [cupIndex_eq_middle b hn ν h₀ (Q₀ := 0) fun x ↦ by simp, quadIndex_zero]

/-- **The index of a product**: let `μ` and `μ'` be functionals on the groups `Hᵈ(X; ℝ)` and
`Hᵈ'(Y; ℝ)`, `d = 2 m`, `d' = 2 m'`. If the functional `ν` on `Hᵈ⁺ᵈ'(X × Y; ℝ)` satisfies
`ν(a × b) = μ(a) μ'(b)`, and `ν(a × b) = 0` if the degree of `a` is not `d`, then
`index ν = index μ · index μ'`. -/
theorem cupIndex_prod [∀ q, FiniteDimensional ℝ (AbsH ℝ X q)]
    [∀ q, FiniteDimensional ℝ (AbsH ℝ Y q)] {m m' : ℕ} (hm : m + m = d) (hm' : m' + m' = d')
    (hD : d + d' = D) (hn : n + n = D) (ν : AbsH ℝ (X × Y) D →ₗ[ℝ] ℝ) (μ : AbsH ℝ X d →ₗ[ℝ] ℝ)
    (μ' : AbsH ℝ Y d' →ₗ[ℝ] ℝ) (h₁ : ∀ a b, ν (crossCup hD a b) = μ a * μ' b)
    (h₀ : ∀ i j (h : i + j = D), i ≠ d → ∀ (a : AbsH ℝ X i) (b : AbsH ℝ Y j),
      ν (crossCup h a b) = 0) : cupIndex hn ν = cupIndex hm μ * cupIndex hm' μ' := by
  classical
  let ι : ℕ → Type := fun p ↦ Fin (finrank ℝ (AbsH ℝ Y p))
  let β' : AbsH ℝ Y m' →ₗ[ℝ] AbsH ℝ Y m' →ₗ[ℝ] ℝ := (cohomologyCup hm').compr₂ μ'
  let β : AbsH ℝ X m →ₗ[ℝ] AbsH ℝ X m →ₗ[ℝ] ℝ := (cohomologyCup hm).compr₂ μ
  have hnm : m' + m = n := by omega
  -- the form on the middle bidegree
  have key (b : ∀ p, Basis (ι p) ℝ (AbsH ℝ Y p)) {R : QuadraticForm ℝ (ι m' → AbsH ℝ X m)}
      (hR : ∀ x, R x = ∑ i, ∑ j, (-1 : ℝ) ^ (m' * m) * (β (x i) (x j) * β' (b m' i) (b m' j))) :
      cupIndex hn ν = quadIndex R := by
    let J := {j : LHIndex ι n // 2 * (j.1.1.2 : ℤ) - d = 0}
    let e : (∀ j : J, AbsH ℝ X j.1.1.1.2) ≃ₗ[ℝ] (ι m' → AbsH ℝ X m) :=
      { toFun := fun y i ↦ y ⟨⟨⟨(m', m), hnm⟩, i⟩, by dsimp only; omega⟩
        invFun := fun x ⟨⟨⟨(p, q), h⟩, i⟩, hq⟩ ↦ by
          have h₂ : q = m := by dsimp only at hq; omega
          have h₃ : p = m' := by omega
          subst h₂ h₃
          exact x i
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun x ↦ funext fun ⟨⟨⟨(p, q), h⟩, i⟩, hq⟩ ↦ by
          have h₂ : q = m := by dsimp only at hq; omega
          have h₃ : p = m' := by omega
          subst h₂ h₃
          rfl
        right_inv := fun x ↦ rfl }
    let f : ι m' ≃ J :=
      { toFun := fun i ↦ ⟨⟨⟨(m', m), hnm⟩, i⟩, by dsimp only; omega⟩
        invFun := fun ⟨⟨⟨(p, q), h⟩, i⟩, hq⟩ ↦ by
          have h₂ : q = m := by dsimp only at hq; omega
          have h₃ : p = m' := by omega
          subst h₂ h₃
          exact i
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨⟨(p, q), h⟩, i⟩, hq⟩ ↦ by
          have h₂ : q = m := by dsimp only at hq; omega
          have h₃ : p = m' := by omega
          subst h₂ h₃
          rfl }
    rw [cupIndex_eq_middle b hn ν h₀ (Q₀ := R.comp e.toLinearMap) fun x ↦ ?_]
    · exact quadIndex_eq_of_linearEquiv e fun _ ↦ rfl
    · refine (hR (e x)).trans ?_
      refine Fintype.sum_equiv f _ _ fun i ↦ Fintype.sum_equiv f _ _ fun j ↦ ?_
      rw [crossPairing_apply, cohomologyCup_crossCup _ _ hm hm' hD hn, map_zsmul, h₁]
      rw [zsmul_eq_mul]
      push_cast
      rfl
  rcases Nat.even_or_odd m' with he | ho
  · have hs (x y) : β' x y = β' y x := by
      refine congrArg μ' ((cohomologyCup_comm hm' hm' y x).trans ?_)
      rw [(he.mul_right m').neg_one_pow, one_zsmul]
    have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
    obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := β')
      ⟨fun x y ↦ (hs x y : _)⟩
    let b : ∀ p, Basis (ι p) ℝ (AbsH ℝ Y p) := Function.update (fun p ↦ finBasis ℝ _) m' v
    have hb : b m' = v := Function.update_self ..
    have hv' (i j) (h : i ≠ j) : β' (b m' i) (b m' j) = 0 := by
      rw [hb]
      exact hv h
    let R : QuadraticForm ℝ (ι m' → AbsH ℝ X m) :=
      QuadraticMap.pi fun i ↦ β' (b m' i) (b m' i) • cupForm hm μ
    have hR (x) : R x = ∑ i, β' (b m' i) (b m' i) * cupForm hm μ (x i) :=
      QuadraticMap.pi_apply _ _
    rw [key b (R := R) fun x ↦ ?_]
    · exact quadIndex_basis_of_orthogonal β' (fun x ↦ rfl) (b m') hv' hR
    · rw [hR]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [hv' i j hj.symm, mul_zero, mul_zero])
        (by simp), (he.mul_right m).neg_one_pow, one_mul, mul_comm]
      rfl
  · have ha (x) : β' x x = 0 := by
      have h₂ := congrArg μ' (cohomologyCup_comm hm' hm' x x)
      rw [(ho.mul ho).neg_one_pow, neg_one_zsmul, map_neg] at h₂
      change μ' _ = 0
      linarith
    have h₂ : cupIndex hm' μ' = 0 := by
      have : cupForm hm' μ' = 0 := QuadraticMap.ext ha
      rw [cupIndex, this, quadIndex_zero]
    let b : ∀ p, Basis (ι p) ℝ (AbsH ℝ Y p) := fun p ↦ finBasis ℝ _
    let B : (ι m' → AbsH ℝ X m) →ₗ[ℝ] (ι m' → AbsH ℝ X m) →ₗ[ℝ] ℝ :=
      ∑ i, ∑ j, β' (b m' i) (b m' j) •
        (((-1 : ℝ) ^ (m' * m) • β).compl₁₂ (LinearMap.proj i) (LinearMap.proj j))
    let R : QuadraticForm ℝ (ι m' → AbsH ℝ X m) := LinearMap.BilinMap.toQuadraticMap B
    have hR (x) : R x = ∑ i, ∑ j, ((-1 : ℝ) ^ (m' * m) • β) (x i) (x j) *
        β' (b m' i) (b m' j) := by
      change B x x = _
      simp only [B, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.compl₁₂_apply,
        LinearMap.proj_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [h₂, mul_zero, key b (R := R) fun x ↦ ?_]
    · exact quadIndex_basis_of_isAlt _ β' ha (b m') hR
    · rw [hR]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [LinearMap.smul_apply, smul_eq_mul, mul_assoc]

end Index

end TopComb.IndexClasses
