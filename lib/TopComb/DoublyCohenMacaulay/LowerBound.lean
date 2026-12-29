module

public import TopComb.DoublyCohenMacaulay.Decomposition
public import TopComb.GTheorem.Necessity

/-!
# Face numbers of doubly Cohen–Macaulay complexes

Let `K` be a finite doubly Cohen–Macaulay complex of dimension `n`.

* `TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.choose_mul_faceCount_zero_le`: **the lower
  bound inequalities** `C(n + 1, j) f_0 ≤ f_j + j C(n + 2, j + 1)` for `1 ≤ j < n`.
* `TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.mul_faceCount_zero_le_facets`: the lower bound
  `n f_0 ≤ f_n + (n + 2) (n - 1)` for the number of facets.
* `TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.exists_isMSequence`: for `n ≥ 2` the numbers
  `(g_0, g_1, g_2)` form an M-sequence.
* `TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.eventually_injOn_mul`: for `n ≥ 2` and
  generic linear forms `θ_0, …, θ_n` the multiplication by the sum of the variables is injective
  from degree one to degree two in the face ring modulo the linear forms.

The bounds are the face numbers of stacked spheres, see `TopComb.Rigidity.Stacked`.

## References

* E. Nevo, *Rigidity and the lower bound theorem for doubly Cohen–Macaulay complexes*,
  arXiv:math/0505334.
* G. Kalai, *Rigidity and the lower bound theorem 1*, Invent. Math. 88 (1987), 125–151.
* C. W. Lee, *Generalized stress and motions*, in: Polytopes: abstract, convex and computational
  (1994), 249–271.
-/

@[expose] public section

open Finset TauCeti TauCeti.PreAbstractSimplicialComplex PreAbstractSimplicialComplex
  TopComb.Rigidity TopComb.GTheorem

namespace TopComb.DoublyCohenMacaulay

variable {ι R : Type*} [LinearOrder ι] [CommRing R] [Nontrivial R]
  {K : PreAbstractSimplicialComplex ι} {n : ℕ}

/-! ### The lower bound inequalities -/

/-- **The lower bound for the number of edges** of a finite doubly Cohen–Macaulay complex of
dimension `n ≥ 2`: `(n + 1) f_0 ≤ f_1 + C(n + 2, 2)`. -/
theorem IsDoublyCohenMacaulay.mul_faceCount_zero_le (hn : 2 ≤ n) (hfin : K.faces.Finite)
    (hK : IsDoublyCohenMacaulay R K n) :
    (n + 1) * K.faceCount 0 ≤ K.faceCount 1 + (n + 2).choose 2 :=
  (hK.genericallyRigid ℚ hn hfin).mul_faceCount_zero_le hfin

/-- A finite doubly Cohen–Macaulay complex of dimension one has at least as many edges as
vertices. -/
theorem IsDoublyCohenMacaulay.faceCount_zero_le_faceCount_one (hfin : K.faces.Finite)
    (hK : IsDoublyCohenMacaulay R K 1) : K.faceCount 0 ≤ K.faceCount 1 := by
  have h := sum_faceCount_link hfin 0
  have h2 : ∀ v ∈ (Rigidity.finite_vertices hfin).toFinset,
      2 ≤ (link K {v}).faceCount 0 := fun v hv => by
    have hL := hK.link_singleton ((Rigidity.finite_vertices hfin).mem_toFinset.mp hv)
    obtain ⟨s, hs, hsc⟩ := hL.exists_facet
    obtain ⟨t, ht, htc, hst, -⟩ := hL.exists_adjacent_facet hs hsc
    rw [faceCount_def]
    refine (Set.one_lt_ncard ((finite_link hfin {v}).subset
      fun x (hx : x ∈ {s | s ∈ link K {v} ∧ s.card = 0 + 1}) => hx.1)).mpr
      ⟨s, ⟨hs, hsc⟩, t, ⟨ht, htc⟩, hst⟩
  have h3 := Finset.card_nsmul_le_sum _ _ 2 h2
  rw [h, card_toFinset_vertices hfin, smul_eq_mul, zero_add, zero_add] at h3
  omega

/-- **The lower bound theorem for doubly Cohen–Macaulay complexes** (E. Nevo, *Rigidity and the
lower bound theorem for doubly Cohen–Macaulay complexes*, Corollary 1.4, arXiv:math/0505334): a
finite doubly Cohen–Macaulay complex of dimension `n` satisfies
`C(n + 1, j) f_0 ≤ f_j + j C(n + 2, j + 1)` for `1 ≤ j < n`. For the number of facets see
`TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.mul_faceCount_zero_le_facets`. -/
theorem IsDoublyCohenMacaulay.choose_mul_faceCount_zero_le {j : ℕ} (hj : 1 ≤ j) (hjn : j < n)
    (hfin : K.faces.Finite) (hK : IsDoublyCohenMacaulay R K n) :
    (n + 1).choose j * K.faceCount 0 ≤ K.faceCount j + j * (n + 2).choose (j + 1) := by
  induction j, hj using Nat.le_induction generalizing n K with
  | base =>
    rw [Nat.choose_one_right, one_mul]
    exact hK.mul_faceCount_zero_le hjn hfin
  | succ j hj ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h1 := hK.mul_faceCount_zero_le (by omega) hfin
    have h2 := two_mul_choose_mul_le hfin n j fun v hv => ih (by omega) (finite_link hfin _)
      (hK.link_singleton hv)
    have hB : (0 : ℤ) ≤ 2 * (n + 1).choose j := by positivity
    have hpos : (0 : ℤ) < j + 2 := by positivity
    zify at h1 ⊢
    have h3 := (mul_nonneg hB (sub_nonneg.mpr h1))
    have h4 := (mul_nonneg_iff_of_pos_left hpos).mp (h3.trans (le_of_eq_of_le (by ring) h2))
    linarith

/-- **The lower bound for the number of facets** of doubly Cohen–Macaulay complexes (E. Nevo,
*Rigidity and the lower bound theorem for doubly Cohen–Macaulay complexes*, Corollary 1.4,
arXiv:math/0505334): a finite doubly Cohen–Macaulay complex of dimension `n ≥ 1` satisfies
`n f_0 ≤ f_n + (n + 2) (n - 1)`. -/
theorem IsDoublyCohenMacaulay.mul_faceCount_zero_le_facets (hn : 1 ≤ n) (hfin : K.faces.Finite)
    (hK : IsDoublyCohenMacaulay R K n) :
    n * K.faceCount 0 ≤ K.faceCount n + (n + 2) * (n - 1) := by
  induction n, hn using Nat.le_induction generalizing K with
  | base => simpa using hK.faceCount_zero_le_faceCount_one hfin
  | succ n hn ih =>
    have h1 := hK.mul_faceCount_zero_le (by omega) hfin
    have h2 := two_mul_mul_le hfin hn fun v hv => ih (finite_link hfin _) (hK.link_singleton hv)
    have hpos : (0 : ℤ) < n + 2 := by positivity
    rw [Nat.add_sub_cancel]
    zify at h1 ⊢
    have h3 := mul_nonneg (by positivity : (0 : ℤ) ≤ 2 * n) (sub_nonneg.mpr h1)
    have h4 := (mul_nonneg_iff_of_pos_left hpos).mp (h3.trans (le_of_eq_of_le (by ring) h2))
    linarith

/-! ### The beginning of the `g`-vector -/

/-- The sequences `(1, a, b)` with `b ≤ C(a + 1, 2)` are M-sequences. -/
theorem isMSequence_of_le_multichoose {a b : ℕ} (h : b ≤ a.multichoose 2) :
    IsMSequence fun i => if i = 0 then 1 else if i = 1 then a else if i = 2 then b else 0 := by
  classical
  let D : ℕ → Finset (Fin a →₀ ℕ) := fun i => Finset.finsuppAntidiag univ i
  have hD : ∀ i m, m ∈ D i ↔ m.degree = i := fun i m => by
    rw [Finset.mem_finsuppAntidiag, and_iff_left (subset_univ _), Finsupp.degree_eq_sum]
  have hDc : ∀ i, (D i).card = a.multichoose i := fun i => by
    rw [Finset.card_finsuppAntidiag_nat_eq_multichoose, card_univ, Fintype.card_fin]
  obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (h.trans (hDc 2).ge)
  refine ⟨a, {m | m.degree ≤ 1 ∨ m ∈ T}, fun m m' hle hm => ?_, ?_, fun i => ?_⟩
  · have h1 := Finsupp.degree_mono hle
    rcases hm with hm | hm
    · exact .inl (h1.trans hm)
    · have h2 := (hD 2 m).mp (hT hm)
      by_cases h3 : m'.degree ≤ 1
      · exact .inl h3
      · obtain ⟨c, rfl⟩ := exists_add_of_le hle
        rw [map_add] at h1 h2
        have h4 : c = 0 := (Finsupp.degree_eq_zero_iff c).mp (by omega)
        rw [h4, add_zero] at hm
        exact .inr hm
  · exact .inl (by rw [map_zero]; exact zero_le_one)
  · have key : ∀ S : Finset (Fin a →₀ ℕ),
        (∀ m, m ∈ S ↔ (m.degree ≤ 1 ∨ m ∈ T) ∧ m.degree = i) →
        {m ∈ {m : Fin a →₀ ℕ | m.degree ≤ 1 ∨ m ∈ T} | m.degree = i}.ncard = S.card :=
      fun S hS => by
        rw [← Set.ncard_coe_finset]
        congr 1
        ext m
        exact (hS m).symm
    have hT2 : ∀ m ∈ T, m.degree = 2 := fun m hm => (hD 2 m).mp (hT hm)
    beta_reduce
    by_cases h0 : i = 0
    · rw [ite_eq_left h0, key (D 0) fun m => ?_, hDc, Nat.multichoose_zero_right]
      rw [hD, h0]
      exact ⟨fun h => ⟨.inl (by omega), h⟩, And.right⟩
    rw [ite_eq_right h0]
    by_cases h1 : i = 1
    · rw [ite_eq_left h1, key (D 1) fun m => ?_, hDc, Nat.multichoose_one_right]
      rw [hD, h1]
      exact ⟨fun h => ⟨.inl h.le, h⟩, And.right⟩
    rw [ite_eq_right h1]
    by_cases h2 : i = 2
    · rw [ite_eq_left h2, key T fun m => ?_, hTc]
      refine ⟨fun h => ⟨.inr h, (hT2 m h).trans h2.symm⟩, fun h => h.1.resolve_left ?_⟩
      have := h.2
      omega
    · rw [ite_eq_right h2, key ∅ fun m => ?_, card_empty]
      refine iff_of_false (notMem_empty m) ?_
      rintro ⟨h3 | h3, h4⟩
      · omega
      · exact h2 (h4.symm.trans (hT2 m h3))

omit [LinearOrder ι] in
/-- A finite complex has at most `C(f_0, 2)` edges. -/
theorem faceCount_one_le_choose (hfin : K.faces.Finite) :
    K.faceCount 1 ≤ (K.faceCount 0).choose 2 := by
  rw [← card_toFinset_vertices hfin, ← card_powersetCard, faceCount_eq_card_filter hfin]
  refine card_le_card fun s hs => ?_
  obtain ⟨hs, hc⟩ := mem_filter.mp hs
  refine mem_powersetCard.mpr ⟨fun v hv => (Rigidity.finite_vertices hfin).mem_toFinset.mpr ?_, hc⟩
  exact singleton_mem_of_mem ((Set.Finite.mem_toFinset hfin).mp hs) hv

/-- **The beginning of the `g`-vector** (E. Nevo, *Rigidity and the lower bound theorem for doubly
Cohen–Macaulay complexes*, Theorem 1.2, arXiv:math/0505334). For a finite doubly Cohen–Macaulay
complex of dimension `n ≥ 2` the numbers `(g_0, g_1, g_2)` form an M-sequence. -/
theorem IsDoublyCohenMacaulay.exists_isMSequence (hn : 2 ≤ n) (hfin : K.faces.Finite)
    (hK : IsDoublyCohenMacaulay R K n) :
    ∃ g : ℕ → ℕ, IsMSequence g ∧ (∀ i ≤ 2, (g i : ℤ) = gNumber K (n + 1) i) ∧
      ∀ i, 2 < i → g i = 0 := by
  -- a facet and a further vertex
  have h0 : n + 2 ≤ K.faceCount 0 := by
    obtain ⟨A, hA, hAc⟩ := hK.exists_facet
    obtain ⟨B, hB, hBc, hAB, -⟩ := hK.exists_adjacent_facet hA hAc
    have h1 : A.card < (A ∪ B).card := by
      refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, fun h => hAB ?_⟩)
      have h2 : B ⊆ A := h ▸ subset_union_right
      exact (eq_of_subset_of_card_le h2 (by rw [hAc, hBc])).symm
    have h2 : (A ∪ B).card ≤ (Rigidity.finite_vertices hfin).toFinset.card := by
      refine card_le_card fun v hv => ?_
      refine (Rigidity.finite_vertices hfin).mem_toFinset.mpr ?_
      exact (mem_union.mp hv).elim (singleton_mem_of_mem hA) (singleton_mem_of_mem hB)
    rw [card_toFinset_vertices hfin] at h2
    omega
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le h0
  have h1 := hK.mul_faceCount_zero_le hn hfin
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le h1
  have hc := faceCount_one_le_choose hfin
  have e1 : (K.faceCount 0).choose 2 * 2 = K.faceCount 0 * (K.faceCount 0 - 1) := by
    rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd]
  have e2 : (n + 2).choose 2 * 2 = (n + 2) * (n + 1) := by
    rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd]
    rfl
  have e3 : a.multichoose 2 * 2 = (a + 1) * a := by
    rw [Nat.multichoose_eq, Nat.choose_two_right,
      Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd]
    rfl
  have e4 : (n + 2).choose 2 = (n + 1).choose 2 + (n + 1) := by
    rw [Nat.choose_succ_succ' (n + 1) 1, Nat.choose_one_right, add_comm]
  have e5 : K.faceCount 0 - 1 = n + 1 + a := by omega
  have hbm : b ≤ a.multichoose 2 := by
    rw [e5, ha] at e1
    rw [ha] at hb hc
    zify at *
    nlinarith
  refine ⟨_, isMSequence_of_le_multichoose hbm, fun i hi => ?_, fun i hi => ?_⟩
  · have hnat : (K.faceCount 1 : ℤ) + (n + 2).choose 2 = (n + 1) * K.faceCount 0 + b := by
      exact_mod_cast hb
    have hnat0 : (K.faceCount 0 : ℤ) = n + 2 + a := by exact_mod_cast ha
    have hnat4 : ((n + 2).choose 2 : ℤ) = (n + 1).choose 2 + (n + 1) := by exact_mod_cast e4
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · simp [gNumber, hNumber_zero]
    · rw [gNumber, hNumber_zero, zero_add, hNumber_one (by omega), hnat0]
      simp
      ring
    · rw [gNumber, one_add_one_eq_two, hNumber_one (by omega), hNumber_two (by omega)]
      simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ite_true, ite_false]
      push_cast
      linarith
  · have h1 : i ≠ 0 := by omega
    have h2 : i ≠ 1 := by omega
    have h3 : i ≠ 2 := by omega
    simp [h1, h2, h3]

/-! ### The multiplication by the sum of the variables -/

section FaceRing

variable {κ k : Type*} [Fintype κ] [Field k]

theorem coeff_mul_sum_C_mul_X_of_ne (q : MvPolynomial κ k) (c : κ → k) {u v : κ} (huv : u ≠ v) :
    (q * ∑ w, MvPolynomial.C (c w) * MvPolynomial.X w).coeff
      (Finsupp.single u 1 + Finsupp.single v 1) =
        c u * q.coeff (Finsupp.single v 1) + c v * q.coeff (Finsupp.single u 1) := by
  classical
  have key : ∀ w, (q * (MvPolynomial.C (c w) * MvPolynomial.X w)).coeff
      (Finsupp.single u 1 + Finsupp.single v 1) = c w *
        if w ∈ (Finsupp.single u 1 + Finsupp.single v 1 : κ →₀ ℕ).support then
          q.coeff (Finsupp.single u 1 + Finsupp.single v 1 - Finsupp.single w 1)
        else 0 := fun w => by
    rw [mul_left_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_mul_X']
  rw [mul_sum, MvPolynomial.coeff_sum, Finset.sum_congr rfl fun w _ => key w,
    Finset.sum_eq_add u v huv]
  · rw [ite_eq_left (by simp), ite_eq_left (by simp), add_tsub_cancel_left, add_tsub_cancel_right]
  · intro w _ ⟨h1, h2⟩
    rw [ite_eq_right, mul_zero]
    simp [Ne.symm h1, Ne.symm h2]
  · exact fun h => absurd (mem_univ u) h
  · exact fun h => absurd (mem_univ v) h

theorem coeff_mul_sum_C_mul_X_self (q : MvPolynomial κ k) (c : κ → k) (v : κ) :
    (q * ∑ w, MvPolynomial.C (c w) * MvPolynomial.X w).coeff
      (Finsupp.single v 1 + Finsupp.single v 1) = c v * q.coeff (Finsupp.single v 1) := by
  classical
  rw [mul_sum, MvPolynomial.coeff_sum, Finset.sum_eq_single v]
  · rw [mul_left_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_mul_X', ite_eq_left (by simp),
      add_tsub_cancel_right]
  · intro w _ hwv
    rw [mul_left_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_mul_X', ite_eq_right, mul_zero]
    simp [Ne.symm hwv]
  · exact fun h => absurd (mem_univ v) h

/-- **Rigidity and the face ring** (C. W. Lee). Let the framework `p` of the vertices of `K` in
`k^d` be infinitesimally rigid for the graph of `K`, and let `θ_j = ∑ p(v)_j x_v`. Then the
multiplication by `∑ x_v` is injective from degree one to degree two in the face ring of `K` modulo
`θ_0, …, θ_{d-1}`. -/
theorem injOn_mul_of_isRigidOn {L : PreAbstractSimplicialComplex κ} {d : ℕ} {p : κ → Fin d → k}
    (h : IsRigidOn L.oneSkeleton (Rigidity.vertices L) p) :
    Set.InjOn (fun u => reduction L (Matrix.of fun j v => p v j) (∑ v, MvPolynomial.X v) * u)
      (FaceRing.gradedPiece L (Matrix.of fun j v => p v j) 1) := by
  classical
  set Θ : Matrix (Fin d) κ k := Matrix.of fun j v => p v j with hΘ
  suffices key : ∀ l : MvPolynomial κ k, l.IsHomogeneous 1 →
      reduction L Θ ((∑ v, MvPolynomial.X v) * l) = 0 → reduction L Θ l = 0 by
    intro x hx y hy hxy
    rw [SetLike.mem_coe, gradedPiece_eq_map] at hx hy
    obtain ⟨l, hl, rfl⟩ := hx
    obtain ⟨l', hl', rfl⟩ := hy
    have h1 := key (l - l') (Submodule.sub_mem _ hl hl') (by
      rw [mul_sub, map_sub, map_mul, map_mul]
      exact sub_eq_zero.mpr hxy)
    rw [map_sub] at h1
    exact sub_eq_zero.mp h1
  intro l hl h0
  obtain ⟨r, q, hr, hrq⟩ := reduction_eq_zero_iff.mp h0
  have hθ : ∀ j, Θ.toMvPolynomial j = ∑ w, MvPolynomial.C (p w j) * MvPolynomial.X w := fun j => by
    rw [Matrix.toMvPolynomial]
    exact Finset.sum_congr rfl fun w _ => by rw [MvPolynomial.C_mul_X_eq_monomial]; rfl
  have hω : (∑ v, MvPolynomial.X v : MvPolynomial κ k) =
      ∑ w, MvPolynomial.C 1 * MvPolynomial.X w := by simp
  rw [mul_comm, hω] at hrq
  have hr0 : ∀ m : κ →₀ ℕ, m.support ∈ L → r.coeff m = 0 := fun m hm => by_contra fun h' =>
    hr m (MvPolynomial.mem_support_iff.mpr h') (.inr hm)
  let a : κ → k := fun v => l.coeff (Finsupp.single v 1)
  let m : κ → Fin d → k := fun v j => (q j).coeff (Finsupp.single v 1)
  have hself : ∀ v ∈ Rigidity.vertices L, a v = p v ⬝ᵥ m v := fun v hv => by
    have h1 := congrArg (fun f => f.coeff (Finsupp.single v 1 + Finsupp.single v 1)) hrq
    simp only [MvPolynomial.coeff_sum, hθ, coeff_mul_sum_C_mul_X_self, one_mul,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at h1
    rw [hr0 _ (by
      rw [← Finsupp.single_add, Finsupp.support_single _ (by omega)]; exact hv), zero_add] at h1
    exact h1
  have hedge : ∀ u v, L.oneSkeleton.Adj u v → a u + a v = p u ⬝ᵥ m v + p v ⬝ᵥ m u := by
    intro u v huv
    obtain ⟨hne, hL⟩ := oneSkeleton_adj.mp huv
    have h1 := congrArg (fun f => f.coeff (Finsupp.single u 1 + Finsupp.single v 1)) hrq
    simp only [MvPolynomial.coeff_sum, hθ, coeff_mul_sum_C_mul_X_of_ne _ _ hne, one_mul,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at h1
    rw [hr0 _ (by
      have : (Finsupp.single u 1 + Finsupp.single v 1 : κ →₀ ℕ).support = {u, v} := by
        ext w
        simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply, mem_insert,
          mem_singleton]
        split_ifs <;> simp_all [eq_comm]
      rwa [this]), zero_add, sum_add_distrib] at h1
    rw [add_comm (a u)]
    exact h1
  -- the linear coefficients of `q` are an infinitesimal motion
  obtain ⟨A, hA, b, hb⟩ := h m fun u hu v hv huv => by
    have h1 := hedge u v huv
    rw [hself u hu, hself v hv] at h1
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub]
    linear_combination h1
  have ha : ∀ v ∈ Rigidity.vertices L, a v = ∑ j, p v j * b j := fun v hv => by
    rw [hself v hv, hb v hv, dotProduct_add, dotProduct_mulVec_self hA, zero_add]
    rfl
  refine reduction_eq_zero_iff.mpr ⟨l - ∑ j, MvPolynomial.C (b j) * Θ.toMvPolynomial j,
    fun j => MvPolynomial.C (b j), fun s hs hsL => ?_, (sub_add_cancel _ _).symm⟩
  have hhom : (l - ∑ j, MvPolynomial.C (b j) * Θ.toMvPolynomial j).IsHomogeneous 1 := by
    refine Submodule.sub_mem (MvPolynomial.homogeneousSubmodule κ k 1) hl
      (Submodule.sum_mem _ fun j _ => ?_)
    have := (MvPolynomial.isHomogeneous_C κ (b j)).mul (Matrix.toMvPolynomial_isHomogeneous Θ j)
    rwa [zero_add] at this
  have hcoeff := MvPolynomial.mem_support_iff.mp hs
  obtain ⟨v, rfl⟩ : ∃ v, s = Finsupp.single v 1 := by
    have h1 : s.degree = 1 := by
      by_contra h'
      exact hcoeff (hhom.coeff_eq_zero h')
    have h2 : s ≠ 0 := by
      rintro rfl
      exact zero_ne_one ((map_zero _).symm.trans h1)
    obtain ⟨v, hv⟩ := Finsupp.ne_iff.mp h2
    obtain ⟨c, rfl⟩ := exists_add_of_le
      (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hv))
    rw [map_add, Finsupp.degree_single] at h1
    exact ⟨v, by rw [(Finsupp.degree_eq_zero_iff c).mp (Nat.add_left_cancel h1), add_zero]⟩
  have hv : v ∈ Rigidity.vertices L := by
    rw [Finsupp.support_single _ one_ne_zero] at hsL
    exact hsL.resolve_left (singleton_ne_empty v)
  refine hcoeff ?_
  have hθv : ∀ j, (Θ.toMvPolynomial j).coeff (Finsupp.single v 1) = p v j := fun j => by
    rw [hθ, MvPolynomial.coeff_sum, Finset.sum_eq_single v]
    · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ite_eq_left rfl, mul_one]
    · intro w _ hwv
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ite_eq_right, mul_zero]
      exact fun h => hwv (Finsupp.single_left_injective one_ne_zero h)
    · exact fun h => absurd (mem_univ v) h
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, MvPolynomial.coeff_sum,
    show l.coeff (Finsupp.single v 1) = a v from rfl, ha v hv, sub_eq_zero]
  exact Finset.sum_congr rfl fun j _ => by rw [MvPolynomial.coeff_C_mul, hθv, mul_comm]

end FaceRing

/-- **The multiplication by the sum of the variables** (E. Nevo, *Rigidity and the lower bound
theorem for doubly Cohen–Macaulay complexes*, Theorem 2.1, arXiv:math/0505334). Let `K` be a doubly
Cohen–Macaulay complex of dimension `n ≥ 2` on a finite set. For generic points `p(v)` in
`k^{n+1}` and the linear forms `θ_j = ∑ p(v)_j x_v`, the multiplication by `∑ x_v` is injective from
degree one to degree two in the face ring of `K` over `k` modulo `θ_0, …, θ_n`. Here `k` is any
infinite field. -/
theorem IsDoublyCohenMacaulay.eventually_injOn_mul [Fintype ι] (k : Type*) [Field k] [Infinite k]
    (hn : 2 ≤ n) (hK : IsDoublyCohenMacaulay R K n) :
    ∀ᶠ p in genericFrameworks ι (n + 1) k, Set.InjOn
      (fun u => reduction K (Matrix.of fun j v => p v j) (∑ v, MvPolynomial.X v) * u)
      (FaceRing.gradedPiece K (Matrix.of fun j v => p v j) 1) :=
  (hK.genericallyRigid k hn (Set.toFinite _)).eventually_isRigidOn.mono fun _ hp =>
    injOn_mul_of_isRigidOn hp

end TopComb.DoublyCohenMacaulay
