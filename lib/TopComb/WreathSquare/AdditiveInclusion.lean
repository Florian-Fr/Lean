module

public import TopComb.WreathSquare.AdditiveInjective

@[expose] public section

/-!
# The cohomology of `(X × X × S^k)/±` in degrees less than `k`

For a space `X` with finite dimensional cohomology groups `Hⁱ(X; 𝔽₂)` the restriction

`Hⁿ((X × X × S^{k+1})/±; 𝔽₂) → Hⁿ((X × X × S^k)/±; 𝔽₂)`

is bijective for `n < k` (`pull_inclusion_bijective`), since it sends the elements `P(v) f^j` and
`T(v × w)` of the additive basis to the elements with the same names, and the elements `T'(v × w)`
have degree at least `k`. So in the degrees `n < k` the cohomology is the one of the limit
`(X × X × S^∞)/±`; there Theorem 3.6 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück,
G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, for
`d = ∞` gives the basis `P(v_i) f^j`, `j ≥ 0`, and `T(v_i × v_j)`, `i < j`.
-/

noncomputable section

namespace TopComb.WreathSquare

open Topology Examples Module Height Height.DoubleCover IsSwapSequence
open TopComb.Postnikov (pull pull_comp)

variable {X : Type} [TopologicalSpace X] {k n : ℕ}

/-- The classes `T(b)` are compatible with odd maps of spheres. -/
theorem pullRing_mapSphere_transferProd {l : ℕ} (ι : C(Sphere k, Sphere l))
    (hι : ∀ s, ι (-s) = -ι s) (b : HRing (X × X)) :
    pullRing (mapSphere X ι hι) (transferProd X l b) = transferProd X k b := by
  change pullRing _ (transferRing _ (coverClass X l 0 b)) = transferRing _ (coverClass X k 0 b)
  rw [← transferRing_natural isQuotientCoveringMap_mk isQuotientCoveringMap_mk
    (Cover.map (.id X) ι) (mapSphere X ι hι) (fun p ↦ (mapSphere_mk ι hι p.1 p.2.1 p.2.2).symm)
    (Cover.map_neg_one_smul _ hι), coverClass_zero, coverClass_zero, ← pullRing_comp]
  rfl

/-- The restriction `Hⁿ(WreathSquare X (k + 1)) → Hⁿ(WreathSquare X k)` is injective for `n < k`.
This is the version with a given homogeneous basis of `H*(X; 𝔽₂)`. -/
theorem pull_inclusion_injective_of_basis {I : Type*} [LinearOrder I]
    (hX : ∀ p, Module.Finite F (H X p)) {d : I → ℕ} {v : ∀ i, H X (d i)} (b : Basis I F (HRing X))
    (hb : ∀ i, b i = cls (d i) (v i)) (hn : n < k) :
    Function.Injective (pull (inclusion X k) R n) := by
  have hk : 1 ≤ k := by omega
  have hk' : 1 ≤ k + 1 := by omega
  let W := powerBasis hk hX b hb
  let W' := powerBasis hk' hX b hb
  have hW (s) : ∃ a, W' s = cls (basisDegree d (k + 1) s) a :=
    exists_powerBasis_eq_cls hk' hX b hb s
  refine injective_of_linearIndependent_basis (pull (inclusion X k) R n).hom
    (degreeBasis W' hW n) ?_
  refine LinearIndependent.of_comp (cls n) ?_
  let η (s : {s // basisDegree d (k + 1) s = n}) :
      (I × Fin (k + 1)) ⊕ (Pairs I × Fin 2) :=
    Sum.map (Prod.map id fun j : Fin (k + 2) ↦ Fin.ofNat (k + 1) j) id s.1
  have hj (s : {s // basisDegree d (k + 1) s = n}) (i : I) (j : Fin (k + 2))
      (hs : s.1 = .inl (i, j)) : (j : ℕ) % (k + 1) = j := by
    have h : 2 * d i + (j : ℕ) = n := by
      have := s.2
      rwa [hs] at this
    exact Nat.mod_eq_of_lt (by omega)
  have he (s : {s // basisDegree d (k + 1) s = n}) (q : Pairs I) (e : Fin 2)
      (hs : s.1 = .inr (q, e)) : e = 0 := by
    by_contra he
    obtain rfl : e = 1 := by omega
    have h : d q.1.1 + d q.1.2 + 1 * (k + 1) = n := by
      have := s.2
      rwa [hs] at this
    omega
  have hη : Function.Injective η := by
    rintro ⟨⟨i, j⟩ | ⟨q, e⟩, hs⟩ ⟨⟨i', j'⟩ | ⟨q', e'⟩, hs'⟩ h
    · have h1 := Prod.mk_inj.mp (Sum.inl_injective h)
      have h2 : (j : ℕ) % (k + 1) = (j' : ℕ) % (k + 1) := congrArg Fin.val h1.2
      rw [hj ⟨_, hs⟩ i j rfl, hj ⟨_, hs'⟩ i' j' rfl] at h2
      exact Subtype.ext (congrArg Sum.inl (Prod.ext h1.1 (Fin.ext h2)))
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · exact Subtype.ext (congrArg Sum.inr (Sum.inr_injective h))
  have h (s) : cls n (pull (inclusion X k) R n (degreeBasis W' hW n s)) = W (η s) := by
    rw [← pullRing_cls, cls_degreeBasis]
    obtain ⟨⟨i, j⟩ | ⟨q, e⟩, hs⟩ := s
    · change pullRing (inclusion X k) (powerBasis hk' hX b hb (.inl (i, j))) =
        powerBasis hk hX b hb (.inl (i, Fin.ofNat (k + 1) j))
      rw [powerBasis_inl, powerBasis_inl, map_mul, map_pow, pullRing_cls, pullRing_cls,
        pull_inclusion_powerOp, pull_inclusion_firstClass]
      exact congrArg (_ * _ ^ ·) (hj ⟨_, hs⟩ i j rfl).symm
    · obtain rfl := he ⟨_, hs⟩ q e rfl
      change pullRing (inclusion X k) (powerBasis hk' hX b hb (.inr (q, 0))) =
        powerBasis hk hX b hb (.inr (q, 0))
      rw [powerBasis_inr, powerBasis_inr]
      exact pullRing_mapSphere_transferProd _ _ _
  rw [show cls n ∘ (pull (inclusion X k) R n).hom ∘ degreeBasis W' hW n = W ∘ η from funext h]
  exact W.linearIndependent.comp _ hη

/-- **Independence of `k`.** For a space `X` with finite dimensional cohomology groups the
restriction `Hⁿ((X × X × S^{k+1})/±; 𝔽₂) → Hⁿ((X × X × S^k)/±; 𝔽₂)` is bijective for `n < k`. -/
theorem pull_inclusion_bijective (hX : ∀ p, Module.Finite F (H X p)) (hn : n < k) :
    Function.Bijective (pull (inclusion X k) R n) := by
  have h1 : Function.Injective (pull (inclusion X k) R n).hom :=
    @pull_inclusion_injective_of_basis X _ k n _ (IsWellOrder.linearOrder WellOrderingRel) hX
      Sigma.fst _ (homogeneousBasis fun p ↦ finBasis F (H X p)) (homogeneousBasis_apply _) hn
  have := finite_cohomology (k := k) hX n
  have := finite_cohomology (k := k + 1) hX n
  refine ⟨h1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp h1⟩
  rw [finrank_cohomology hX, finrank_cohomology hX, Finset.sum_range_succ _ (k + 1),
    ite_eq_right (by omega : ¬(k + 1 ≤ n ∧ Even (n - (k + 1)))), ite_eq_right (by omega),
    ite_eq_right (by omega), add_zero, add_zero, add_zero]

end TopComb.WreathSquare
