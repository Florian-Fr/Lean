module

public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.RingTheory.FiniteType
public import TopComb.QuasitoricManifolds.Lifting.SubdivisionStep

/-!
# Primitive vectors in the fundamental parallelepiped

If the determinant of `d` integral vectors is not `0` or `±1`, then the half-open parallelepiped of
these vectors contains a primitive integral vector `w`. Replacing one of the vectors with a nonzero
coefficient by `w` multiplies the determinant by this coefficient, hence decreases it.

Rational coefficients `c j ∈ [0, 1)` are written as `p j / q` with integers `0 ≤ p j < q`.

## Main results

* `TopComb.QuasitoricManifolds.IsPrimitiveVector`: primitive vectors.
* `TopComb.QuasitoricManifolds.exists_primitive_sum`: the vector `w`.
* `TopComb.QuasitoricManifolds.mul_facetDet_insert_erase`: the change of the determinant.
* `TopComb.QuasitoricManifolds.exists_basis_of_zero_one`: two different nonzero vectors with
  coordinates `0` and `1` are a part of a basis of the lattice.

## References

* W. Bruns, M. von Thaden, *Unimodular triangulations of simplicial cones by short vectors*,
  J. Combin. Theory Ser. A 150 (2017), 137–151.
* Dj. Baralić, R. Škrekovski, *Upper bound 2ⁿ − 1 for chromatic number of orbit polytope of a small
  cover is attained for every n ≥ 4*, arXiv:2611.31219, Section 4;
  `exists_basis_of_zero_one` is Lemma 10 there.
-/

@[expose] public section

open Matrix Finset Module

namespace TopComb.QuasitoricManifolds

variable {ι : Type*} {d : ℕ}

/-- **Primitive vectors**: an integral vector that is a multiple `k u` of an integral vector only
for `k = ±1`. In particular it is not zero. -/
def IsPrimitiveVector (v : Fin d → ℤ) : Prop := ∀ (k : ℤ) (u : Fin d → ℤ), v = k • u → IsUnit k

theorem IsPrimitiveVector.ne_zero {v : Fin d → ℤ} (h : IsPrimitiveVector v) : v ≠ 0 := by
  rintro rfl
  exact not_isUnit_zero (h 0 0 (by simp))

/-- Every nonzero integral vector is a positive multiple of a primitive vector. -/
theorem exists_isPrimitiveVector {v : Fin d → ℤ} (hv : v ≠ 0) :
    ∃ (k : ℤ) (w : Fin d → ℤ), 0 < k ∧ IsPrimitiveVector w ∧ v = k • w := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
  obtain ⟨g, hg, hg1⟩ := extract_gcd v (s := univ) ⟨j, mem_univ j⟩
  refine ⟨univ.gcd v, g, lt_of_le_of_ne ?_ fun h => ?_, fun k u hu => ?_,
    funext fun b => hg b (mem_univ b)⟩
  · exact Int.nonneg_of_normalize_eq_self normalize_gcd
  · exact hj (gcd_eq_zero_iff.1 h.symm j (mem_univ j))
  · refine isUnit_of_dvd_one (hg1 ▸ dvd_gcd fun b _ => ?_)
    exact ⟨u b, congrFun hu b⟩

/-- A multiple of a primitive vector by a proper fraction is not integral. -/
theorem IsPrimitiveVector.dvd_of_smul_eq {v w : Fin d → ℤ} (h : IsPrimitiveVector v) {p q : ℤ}
    (hq : q ≠ 0) (hw : q • w = p • v) : q ∣ p := by
  obtain ⟨g, a, b, hg, hab, hqa, hpb⟩ : ∃ g a b : ℤ, g ≠ 0 ∧ IsCoprime a b ∧ q = a * g ∧
      p = b * g := by
    obtain ⟨a, b, hab, h1, h2⟩ := Int.exists_gcd_one (m := q) (n := p)
      (Int.gcd_pos_of_ne_zero_left p hq)
    exact ⟨Int.gcd q p, a, b, by simp [Int.gcd_eq_zero_iff, hq], Int.isCoprime_iff_gcd_eq_one.2 hab,
      h1, h2⟩
  subst hqa hpb
  have h1 : a • w = b • v := by
    refine smul_right_injective _ hg ?_
    simpa only [smul_smul, mul_comm g] using hw
  have h2 : ∀ j, a ∣ v j := fun j =>
    hab.dvd_of_dvd_mul_left ⟨w j, (congrFun h1 j).symm⟩
  choose u hu using h2
  have h3 := h a u (funext hu)
  exact mul_dvd_mul_right (h3.dvd) g

/-- **Primitive vectors in the fundamental parallelepiped.** If the determinant of the `d` vectors
`V j`, `j ∈ G`, is not `0` or `±1`, then there are a primitive vector `w` and a nonempty set
`T ⊆ G` such that `w` is the sum of the vectors `(p j / q) V j` for `j ∈ T`, where
`0 < p j < q`. -/
theorem exists_primitive_sum [DecidableEq ι] {V : ι → Fin d → ℤ} {G : Finset ι} (hG : G.card = d)
    (h1 : 1 < facetDet V G) : ∃ T ⊆ G, ∃ (q : ℤ) (p : ι → ℤ) (w : Fin d → ℤ), 0 < q ∧
      IsPrimitiveVector w ∧ q • w = ∑ j ∈ T, p j • V j ∧ ∀ j ∈ T, 0 < p j ∧ p j < q := by
  obtain ⟨e, he, rfl⟩ := exists_enumeration hG
  rw [facetDet_image V he] at h1
  set M : Matrix (Fin d) (Fin d) ℤ := of fun k => V (e k) with hM
  let D : ℤ := M.det.natAbs
  have hD : 1 < D := by
    change (1 : ℤ) < (M.det.natAbs : ℤ)
    exact_mod_cast h1
  -- a vector that is not an integral combination
  obtain ⟨x, hx⟩ : ∃ x : Fin d → ℤ, ∀ a : Fin d → ℤ, a ᵥ* M ≠ x := by
    by_contra! hcon
    choose a ha using hcon
    have h2 : (of fun i => a (Pi.single i 1)) * M = 1 := by
      ext i j
      rw [mul_apply_eq_vecMul]
      change (a (Pi.single i 1) ᵥ* M) j = _
      rw [ha, one_eq_pi_single]
    have h3 := Matrix.isUnit_det_of_left_inverse h2
    rw [Int.isUnit_iff_natAbs_eq] at h3
    omega
  obtain ⟨b, hb⟩ : ∃ b : Fin d → ℤ, b ᵥ* M = D • x := by
    obtain ⟨u, hu⟩ : ∃ u : ℤ, D = u * M.det := by
      obtain h | h := Int.natAbs_eq M.det
      · exact ⟨1, by rw [one_mul]; exact h.symm⟩
      · exact ⟨-1, by rw [neg_one_mul, h, neg_neg]⟩
    refine ⟨u • (x ᵥ* M.adjugate), ?_⟩
    rw [smul_vecMul, vecMul_vecMul, adjugate_mul, vecMul_smul, vecMul_one, smul_smul, hu]
  let w₀ : Fin d → ℤ := x - (fun k => b k / D) ᵥ* M
  have hw₀ : w₀ ≠ 0 := fun h => hx _ (sub_eq_zero.1 h).symm
  have h4 : D • w₀ = ∑ k, (b k % D) • V (e k) := by
    have h5 : D • w₀ = (fun k => b k % D) ᵥ* M := by
      rw [smul_sub, ← hb, ← smul_vecMul, ← sub_vecMul]
      congr 1
      ext k
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [Int.emod_def]
    rw [h5, vecMul_eq_sum]
    rfl
  obtain ⟨g, w, hg, hw, hw₀g⟩ := exists_isPrimitiveVector hw₀
  let p : ι → ℤ := Function.extend e (fun k => b k % D) 0
  have hp (k : Fin d) : p (e k) = b k % D := he.extend_apply _ _ k
  refine ⟨{j ∈ univ.image e | p j ≠ 0}, filter_subset _ _, D * g, p, w, by positivity, hw, ?_,
    fun j hj => ?_⟩
  · have h5 : ∑ j ∈ univ.image e with p j ≠ 0, p j • V j = ∑ j ∈ univ.image e, p j • V j :=
      sum_filter_of_ne fun j _ h h0 => h (by rw [h0, zero_smul])
    rw [← smul_smul, ← hw₀g, h4, h5, sum_image he.injOn]
    exact sum_congr rfl fun k _ => by rw [hp]
  · rw [mem_filter, mem_image] at hj
    obtain ⟨⟨k, -, rfl⟩, h0⟩ := hj
    rw [hp] at h0 ⊢
    have h6 := Int.emod_nonneg (b k) (by omega : D ≠ 0)
    have h7 := Int.emod_lt_of_pos (b k) (by omega : 0 < D)
    exact ⟨by omega, h7.trans_le (le_mul_of_one_le_right (by omega) hg)⟩

/-- **The change of the determinant.** If `q V w` is the sum of the vectors `p j V j` for `j ∈ T`,
then replacing the element `i` of `T` in `G ⊇ T` by `w` multiplies the determinant by `p i / q`. -/
theorem mul_facetDet_insert_erase [DecidableEq ι] {V : ι → Fin d → ℤ} {G T : Finset ι} {w i : ι}
    {q : ℤ} {p : ι → ℤ} (hG : G.card = d) (hT : T ⊆ G) (hw : w ∉ G)
    (hV : q • V w = ∑ j ∈ T, p j • V j) (hi : i ∈ T) :
    q.natAbs * facetDet V (insert w (G.erase i)) = (p i).natAbs * facetDet V G := by
  obtain ⟨e, he, rfl⟩ := exists_enumeration hG
  obtain ⟨k, -, rfl⟩ := mem_image.mp (hT hi)
  have hew : ∀ l, e l ≠ w := fun l h => hw (h ▸ mem_image_of_mem e (mem_univ l))
  have he' : Function.Injective (Function.update e k w) := by
    intro l l' h
    by_cases hl : l = k <;> by_cases hl' : l' = k
    · exact hl.trans hl'.symm
    · rw [hl, Function.update_self, Function.update_of_ne hl'] at h
      exact (hew _ h.symm).elim
    · rw [hl', Function.update_self, Function.update_of_ne hl] at h
      exact (hew _ h).elim
    · rw [Function.update_of_ne hl, Function.update_of_ne hl'] at h
      exact he h
  have h₁ : insert w ((univ.image e).erase (e k)) = univ.image (Function.update e k w) := by
    ext x
    simp only [mem_insert, mem_erase, mem_image, mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨hx, l, rfl⟩)
      · exact ⟨k, Function.update_self ..⟩
      · exact ⟨l, Function.update_of_ne (fun h => hx (congrArg e h)) ..⟩
    · rintro ⟨l, rfl⟩
      rcases eq_or_ne l k with rfl | hl
      · exact .inl (Function.update_self ..)
      · rw [Function.update_of_ne hl]
        exact .inr ⟨fun h => hl (he h), l, rfl⟩
  let M : Matrix (Fin d) (Fin d) ℤ := of fun l => V (e l)
  have h₂ : (of fun l => V (Function.update e k w l)) = M.updateRow k (V w) := by
    ext l j
    rcases eq_or_ne l k with rfl | hl
    · simp [updateRow_self]
    · rw [updateRow_ne hl, of_apply, Function.update_of_ne hl]
      rfl
  let c : Fin d → ℤ := fun l => if e l ∈ T then p (e l) else 0
  have h₃ : q • V w = ∑ l, c l • V (e l) := by
    rw [hV]
    simp only [c, ite_smul, zero_smul]
    rw [← sum_filter]
    refine (sum_nbij e (fun l hl => (mem_filter.mp hl).2) he.injOn (fun x hx => ?_)
      fun _ _ => rfl).symm
    obtain ⟨l, -, rfl⟩ := mem_image.mp (hT hx)
    exact ⟨l, by simpa using hx, rfl⟩
  have h₄ : q * (M.updateRow k (V w)).det = p (e k) * M.det := by
    have h₅ := det_updateRow_sum M k c
    have h₆ := det_updateRow_smul M k q (V w)
    rw [show c k = p (e k) from ite_eq_left hi] at h₅
    exact (h₆.symm.trans (congrArg (fun x => (M.updateRow k x).det) h₃)).trans h₅
  rw [h₁, facetDet_image V he', facetDet_image V he, h₂, ← Int.natAbs_mul, h₄, Int.natAbs_mul]

/-- **Two vectors with coordinates `0` and `1`** that are different and not zero are a part of a
basis of the lattice `ℤ^d`. -/
theorem exists_basis_of_zero_one {a b : Fin d → ℤ} (ha : ∀ i, a i = 0 ∨ a i = 1)
    (hb : ∀ i, b i = 0 ∨ b i = 1) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b) :
    ∃ (B : Basis (Fin d) ℤ (Fin d → ℤ)) (i j : Fin d), i ≠ j ∧ B i = a ∧ B j = b := by
  -- coordinates with the minor `±1`
  obtain ⟨r, s, hrs⟩ : ∃ r s, IsUnit (a r * b s - a s * b r) := by
    obtain ⟨t, ht⟩ := Function.ne_iff.1 hab
    rcases ha t with h1 | h1 <;> rcases hb t with h2 | h2
    · exact absurd (h1.trans h2.symm) ht
    · obtain ⟨s, hs⟩ := Function.ne_iff.1 ha0
      have hs' := (ha s).resolve_left hs
      exact ⟨t, s, by simp [h1, h2, hs']⟩
    · obtain ⟨s, hs⟩ := Function.ne_iff.1 hb0
      have hs' := (hb s).resolve_left hs
      exact ⟨t, s, by simp [h1, h2, hs']⟩
    · exact absurd (h1.trans h2.symm) ht
  have hne : r ≠ s := by
    rintro rfl
    simp at hrs
  let v : Fin d → Fin d → ℤ := Function.update (Function.update (fun i => Pi.single i 1) r a) s b
  have hvs : v s = b := Function.update_self ..
  have hvr : v r = a := (Function.update_of_ne hne ..).trans (Function.update_self ..)
  have hvi {i : Fin d} (h1 : i ≠ r) (h2 : i ≠ s) : v i = Pi.single i 1 :=
    (Function.update_of_ne h2 ..).trans (Function.update_of_ne h1 ..)
  let N := Submodule.span ℤ (Set.range v)
  have hmem (i) : v i ∈ N := Submodule.subset_span ⟨i, rfl⟩
  -- the part of a vector in the coordinates `r` and `s`
  have hpart {x : Fin d → ℤ} (hx : x ∈ N) :
      x r • (Pi.single r 1 : Fin d → ℤ) + x s • Pi.single s 1 ∈ N := by
    have h1 : x r • (Pi.single r 1 : Fin d → ℤ) + x s • Pi.single s 1 =
        x - ∑ i ∈ (univ.erase r).erase s, x i • v i := by
      have h2 : x = ∑ i, x i • (Pi.single i 1 : Fin d → ℤ) := (pi_eq_sum_univ' x).trans
        (sum_congr rfl fun i _ => rfl)
      rw [sum_congr rfl fun i hi => by
        rw [hvi (mem_erase.1 (mem_erase.1 hi).2).1 (mem_erase.1 hi).1]]
      rw [eq_sub_iff_add_eq]
      conv_rhs => rw [h2, ← add_sum_erase _ _ (mem_univ r),
        ← add_sum_erase _ _ (mem_erase.2 ⟨hne.symm, mem_univ s⟩)]
      rw [add_assoc]
    rw [h1]
    exact N.sub_mem hx (N.sum_mem fun i _ => N.smul_mem _ (hmem i))
  have h1 := hpart (hvr ▸ hmem r)
  have h2 := hpart (hvs ▸ hmem s)
  have hr : (Pi.single r 1 : Fin d → ℤ) ∈ N := by
    have h3 := N.sub_mem (N.smul_mem (b s) h1) (N.smul_mem (a s) h2)
    have h4 : b s • (a r • (Pi.single r 1 : Fin d → ℤ) + a s • Pi.single s 1) -
        a s • (b r • (Pi.single r 1 : Fin d → ℤ) + b s • Pi.single s 1) =
        (a r * b s - a s * b r) • Pi.single r 1 := by module
    rw [h4] at h3
    exact (N.smul_mem_iff_of_isUnit hrs).1 h3
  have hs : (Pi.single s 1 : Fin d → ℤ) ∈ N := by
    have h3 := N.sub_mem (N.smul_mem (a r) h2) (N.smul_mem (b r) h1)
    have h4 : a r • (b r • (Pi.single r 1 : Fin d → ℤ) + b s • Pi.single s 1) -
        b r • (a r • (Pi.single r 1 : Fin d → ℤ) + a s • Pi.single s 1) =
        (a r * b s - a s * b r) • Pi.single s 1 := by module
    rw [h4] at h3
    exact (N.smul_mem_iff_of_isUnit hrs).1 h3
  have htop : ⊤ ≤ N := fun x _ => by
    rw [pi_eq_sum_univ' x]
    refine N.sum_mem fun i _ => N.smul_mem _ ?_
    change (Pi.single i 1 : Fin d → ℤ) ∈ N
    by_cases h1 : i = r
    · exact h1 ▸ hr
    by_cases h2 : i = s
    · exact h2 ▸ hs
    exact hvi h1 h2 ▸ hmem i
  have hli := linearIndependent_of_top_le_span_of_card_eq_finrank htop
    (by rw [Fintype.card_fin, finrank_fin_fun])
  exact ⟨Basis.mk hli htop, r, s, hne, by rw [Basis.mk_apply, hvr], by rw [Basis.mk_apply, hvs]⟩

/-- Coefficients of integral vectors with respect to a part of a basis are integral. -/
theorem dvd_of_basis {a b w : Fin d → ℤ} {B : Basis (Fin d) ℤ (Fin d → ℤ)} {i j : Fin d}
    (hij : i ≠ j) (hi : B i = a) (hj : B j = b) {q p₁ p₂ : ℤ}
    (h : q • w = p₁ • a + p₂ • b) : q ∣ p₁ := by
  refine ⟨B.repr w i, ?_⟩
  have h1 := congrArg (fun x => B.repr x i) h
  simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, ← hi, ← hj,
    B.repr_self, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij, mul_one, mul_zero,
    add_zero] at h1
  exact h1.symm

end TopComb.QuasitoricManifolds
