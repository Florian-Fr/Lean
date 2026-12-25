module

public import TopComb.WreathSquare.ElementaryAbelianImage

@[expose] public section

/-!
# The complement of the polynomial part and the regular elementary abelian subgroup

Let `B` be the additive basis of the cohomology of `WreathTower k m = Pe(ℝ^{k+1}, 2^m)/𝒮_m` that
consists of the classes `P(v) f^j`, `T(u × v)` and `T'(u × v)`, and let `I = complement hk m` be the
span of the elements of `B` that are not monomials in the classes `V_{m,1}, …, V_{m,m}`.

* `WreathTower.elementaryRestriction_eq_zero_of_mem_complement`: **a class of `𝒮_m` of degree
  `n < k` whose restriction to `WreathTower k m` lies in `I` restricts to zero on the regular
  elementary abelian subgroup `E_m`.**

The degrees `n < k` are those in which the cohomology of `𝒮_m` is the cohomology of
`WreathTower k m`. The statement is therefore the inclusion (44) for `d = ∞` in Section 3.5.1 of
P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück, G. M. Ziegler, *Equivariant cohomology of
configuration spaces mod 2* (2021), arXiv:2004.12350. The proof is by induction on `m`: the classes
`T(u × v)` restrict to zero on the diagonal, and the restriction of `P(v)` to `E_{m+1}` is
determined by the restriction of `v` to `E_m`.
-/

noncomputable section

open Module TauCeti
open TopComb.Postnikov (pull pull_comp pull_id)

namespace TopComb

open Height Height.DoubleCover

namespace WreathTower

open WreathSquare

variable {k : ℕ} (hk : 1 ≤ k)

/-- The restriction from `X × ℝP^∞`, for `X = InfiniteWreathTower m`, to
`WreathTower k m × ℝP^k` is injective in degrees less than `k`. -/
theorem injective_pull_toInfinite_prodMap_ofProjective {n : ℕ} (hn : n < k) (m : ℕ) :
    Function.Injective (pull ((toInfinite k m).prodMap (InfiniteSphere.ofProjective k)) R n) := by
  have h : (toInfinite k m).prodMap (InfiniteSphere.ofProjective k) =
      ((ContinuousMap.id (InfiniteWreathTower m)).prodMap (InfiniteSphere.ofProjective k)).comp
        ((toInfinite k m).prodMap (.id (Examples.RP k))) := ContinuousMap.ext fun _ ↦ rfl
  intro x y hxy
  rw [h, pull_comp, pull_comp] at hxy
  exact InfiniteWreathSquare.injective_pull_prodMap_ofProjective (finite_cohomology_infinite m)
    hn.le (injective_pull_prodMap_id (finite_cohomology_projective k) (toInfinite k m)
      (fun p hp ↦ (bijective_pull_toInfinite k m p (hp.trans_lt hn)).injective) hxy)

/-- Two equal nonzero homogeneous classes have the same degree. -/
theorem _root_.TopComb.Height.eq_of_cls_eq_cls {X : Type} [TopologicalSpace X] {n d : ℕ} {a : H X n}
    {b : H X d} (h : (cls n a : HRing X) = cls d b) (h0 : (cls d b : HRing X) ≠ 0) : d = n := by
  by_contra hne
  refine h0 ?_
  have h1 : (cls d b : HRing X) d = 0 := by rw [← h, cls_apply_ne hne]
  rw [cls_apply_same] at h1
  rw [h1, map_zero]

/-- An element of a homogeneous basis is equal to its component of degree `n`, or this component is
zero. -/
theorem _root_.TopComb.WreathSquare.SplitBasis.basis_eq_component_or {X : Type} [TopologicalSpace X]
    (s : SplitBasis X) (i : s.Index) (n : ℕ) :
    s.basis i = cls n ((s.basis i : HRing X) n) ∨ (s.basis i : HRing X) n = 0 := by
  by_cases h : s.deg i = n
  · subst h
    exact .inl (by rw [s.basis_eq, cls_apply_same])
  · exact .inr (by rw [s.basis_eq, cls_apply_ne (Ne.symm h)])

/-- The restriction to `E_{m+1}` of a class that corresponds to an element of the basis which is not
a monomial, if the corresponding statement holds for `E_m`. -/
theorem pullRing_diagonal_eq_zero_of_basis {m n : ℕ} (hn : n < k)
    (ih : ∀ {p : ℕ}, p < k → ∀ x : H (InfiniteWreathTower m) p,
      cls p (pull (toInfinite k m) R p x) ∈ complement hk m →
        elementaryRestriction m (cls p x) = 0)
    (y : H (InfiniteWreathSquare (InfiniteWreathTower m)) n)
    (i : ((towerBasis hk m).wreath hk (finite_cohomology k m)).Index)
    (hi : i ∉ ((towerBasis hk m).wreath hk (finite_cohomology k m)).monomial)
    (hy : cls n (pull (WreathSquare.map (k := k) (toInfinite k m)) R n
      (pull (InfiniteWreathSquare.ofFinite (InfiniteWreathTower m) k) R n y)) =
        ((towerBasis hk m).wreath hk (finite_cohomology k m)).basis i) :
    pullRing ((toTower m).prodMap (.id InfiniteProjective))
      (pullRing (InfiniteWreathSquare.diagonal (InfiniteWreathTower m)) (cls n y)) = 0 := by
  have hX := finite_cohomology_infinite m
  have hne := ((towerBasis hk m).wreath hk (finite_cohomology k m)).basis.ne_zero i
  have hd : basisDegree (towerBasis hk m).deg k i = n := by
    rw [SplitBasis.basis_eq] at hy hne
    exact eq_of_cls_eq_cls hy hne
  obtain ⟨i, l⟩ | ⟨q, ε⟩ := i
  · -- the element `P(v) f^l`
    have hd : 2 * (towerBasis hk m).deg i + l = n := hd
    have hik : (towerBasis hk m).deg i < k := by omega
    obtain ⟨v, hv⟩ := (bijective_pull_toInfinite k m _ hik).surjective ((towerBasis hk m).elt i)
    have hi' : i ∉ (towerBasis hk m).monomial := fun h ↦ hi ⟨i, h, l, rfl⟩
    have hres : elementaryRestriction m (cls _ v) = 0 := ih hik v (by
      rw [hv, ← SplitBasis.basis_eq]
      exact SplitBasis.basis_mem_spanOf _ hi')
    obtain ⟨y', hy'⟩ : ∃ y' : H (InfiniteWreathSquare (InfiniteWreathTower m)) n, cls n y' =
        cls (2 * (towerBasis hk m).deg i) (InfiniteWreathSquare.powerOp v) *
          cls 1 (InfiniteWreathSquare.firstClass _) ^ (l : ℕ) := by
      rw [← cls_mono, cls_mul hd]
      exact ⟨_, rfl⟩
    have h : y = y' := by
      refine (bijective_pull_toInfinite k (m + 1) n hn).injective (cls_injective n ?_)
      refine (congrArg (cls n) (pull_comp (WreathSquare.map (toInfinite k m))
        (InfiniteWreathSquare.ofFinite _ k) R n y)).trans (Eq.trans ?_ (congrArg (cls n)
          (pull_comp (WreathSquare.map (toInfinite k m))
            (InfiniteWreathSquare.ofFinite _ k) R n y')).symm)
      rw [hy, ← pullRing_cls, ← pullRing_cls, hy', map_mul, map_mul, map_pow, map_pow,
        pullRing_cls, pullRing_cls, pullRing_cls, pullRing_cls,
        InfiniteWreathSquare.pull_ofFinite_powerOp hX,
        InfiniteWreathSquare.pull_ofFinite_firstClass, pull_map_powerOp, pull_map_firstClass, hv]
      exact SplitBasis.wreath_basis_inl _ hk _ i l
    rw [h, hy', map_mul, map_mul, InfiniteWreathSquare.pullRing_diagonal_powerOp hX,
      pullRing_prodMap_powerHom, hres, map_zero, map_zero]
    exact zero_mul _
  · -- the element `T(v × w)`; the elements `T'(v × w)` have degree at least `k`
    have hε : ε = 0 := by
      fin_cases ε
      · rfl
      · have h : (towerBasis hk m).deg q.1.1 + (towerBasis hk m).deg q.1.2 + 1 * k = n := hd
        omega
    subst hε
    have hmap : (InfiniteWreathSquare.diagonal (InfiniteWreathTower m)).comp
        ((toInfinite k m).prodMap (InfiniteSphere.ofProjective k)) =
          ((InfiniteWreathSquare.ofFinite (InfiniteWreathTower m) k).comp
            (WreathSquare.map (toInfinite k m))).comp (WreathSquare.diagonal _ k) :=
      prod_projective_hom_ext fun x s ↦ by
        change InfiniteWreathSquare.diagonal _ (toInfinite k m x, InfiniteSphere.ofProjective k
          (Examples.projection k s)) = InfiniteWreathSquare.ofFinite _ k
            (WreathSquare.map (toInfinite k m) (WreathSquare.diagonal _ k
              (x, Examples.projection k s)))
        rw [InfiniteSphere.ofProjective_projection, InfiniteWreathSquare.diagonal_projection,
          WreathSquare.diagonal_projection, WreathSquare.map_mk, InfiniteWreathSquare.ofFinite_mk]
    have h0 : pull (InfiniteWreathSquare.diagonal (InfiniteWreathTower m)) R n y = 0 := by
      refine injective_pull_toInfinite_prodMap_ofProjective hn m (cls_injective n ?_)
      rw [map_zero, map_zero, ← pull_comp, hmap, pull_comp, pull_comp, ← pullRing_cls, hy,
        SplitBasis.wreath_basis_inr]
      exact pullRing_diagonal_transferProd _
    rw [pullRing_cls, h0, map_zero, map_zero]

/-- **The inclusion (44) of arXiv:2004.12350.** Let `I` be the span of the elements of the additive
basis of the cohomology of `WreathTower k m` that are not monomials in the classes `V_{m,r}`. A
class of `𝒮_m` of degree `n < k` that corresponds to an element of `I` restricts to zero on the
regular elementary abelian subgroup `E_m`. -/
theorem elementaryRestriction_eq_zero_of_mem_complement (m : ℕ) {n : ℕ} (hn : n < k)
    (x : H (InfiniteWreathTower m) n)
    (hx : cls n (pull (toInfinite k m) R n x) ∈ complement hk m) :
    elementaryRestriction m (cls n x) = 0 := by
  induction m generalizing n with
  | zero =>
    have h : complement hk 0 = ⊥ := by
      refine (Submodule.span_eq_bot).mpr ?_
      rintro _ ⟨i, hi, rfl⟩
      exact absurd trivial hi
    rw [h, Submodule.mem_bot] at hx
    rw [(bijective_pull_toInfinite k 0 n hn).injective
      ((cls_injective n (hx.trans (map_zero _).symm)).trans (map_zero _).symm), map_zero, map_zero]
  | succ m ih =>
    let e := LinearEquiv.ofBijective (pull (toInfinite k (m + 1)) R n).hom
      (bijective_pull_toInfinite k (m + 1) n hn)
    let Φ : HRing (WreathTower k (m + 1)) →ₗ[F] MvPolynomial (Fin (m + 1)) F :=
      (elementaryRestriction (m + 1)).toLinearMap.comp ((cls n).comp (e.symm.toLinearMap.comp
        (DirectSum.component F ℕ (fun i ↦ H (WreathTower k (m + 1)) i) n)))
    have hΦ (y : H (InfiniteWreathTower (m + 1)) n) :
        Φ (cls n (pull (toInfinite k (m + 1)) R n y)) =
          elementaryRestriction (m + 1) (cls n y) := by
      change elementaryRestriction (m + 1) (cls n (e.symm ((cls n (e y) : HRing _) n))) = _
      rw [cls_apply_same, e.symm_apply_apply]
    rw [← hΦ x]
    generalize cls n (pull (toInfinite k (m + 1)) R n x) = z at hx
    induction hx using Submodule.span_induction with
    | zero => exact map_zero Φ
    | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
    | smul r y _ hy => rw [map_smul, hy, smul_zero]
    | mem z hz =>
      obtain ⟨i, hi, rfl⟩ := hz
      -- a class of `𝒮_{m+1}` with the given restriction
      obtain ⟨y, hy⟩ := (bijective_pull_toInfinite k (m + 1) n hn).surjective
        (((towerBasis hk (m + 1)).basis i : HRing _) n)
      rcases (towerBasis hk (m + 1)).basis_eq_component_or i n with h | h
      · rw [h, ← hy, hΦ, elementaryRestriction_eq_zero_iff]
        refine (pullRing_toTower_succ m _).trans
          (pullRing_diagonal_eq_zero_of_basis hk hn ih y i hi (Eq.trans ?_ (hy ▸ h.symm)))
        exact (congrArg (cls n) (pull_comp (WreathSquare.map (toInfinite k m))
          (InfiniteWreathSquare.ofFinite _ k) R n y)).symm
      · change elementaryRestriction (m + 1)
          (cls n (e.symm (((towerBasis hk (m + 1)).basis i : HRing _) n))) = 0
        rw [h, map_zero, map_zero, map_zero]

end WreathTower

end TopComb
