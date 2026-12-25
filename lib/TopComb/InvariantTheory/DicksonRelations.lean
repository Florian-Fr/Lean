module

public import TopComb.InvariantTheory.Unitriangular

@[expose] public section

/-!
# The Dickson invariants as polynomials in the unitriangular invariants

Let `F` be a finite field with `q` elements. The Dickson invariants of `F[x₀, …, x_m]` are
expressed through those in one variable less and the orbit product `k` of the last variable under
the upper unitriangular group:

`d_{m+1,i+1} = d_{m,i}^q - k^{q-1} d_{m,i+1}`, `d_{m+1,0} = -k^{q-1} d_{m,0}`
(`dicksonInvariant_succ_succ`, `dicksonInvariant_succ_zero`).

`dicksonInvariant_succ_succ'` and `dicksonInvariant_succ_zero'` are the same relations for the
first variable and the lower unitriangular group. Iterated, they give the closed formula

`d_{m,r} = ∑_J ∏_{j ∉ J} (-k_j^{q-1})^{q^{#{i ∈ J, i > j}}}`   (`dicksonInvariant_eq_sum`),

where `J` runs over the subsets with `r` elements and `k_j = upperOrbit F j`. The cases
`d_{m,0} = ∏_j (-k_j^{q-1})` and `d_{m,m-1} = ∑_j (-k_j^{q-1})^{q^{#{i > j}}}` are
`dicksonInvariant_zero_eq_prod` and `dicksonInvariant_pred_eq_sum`.

For `q = 2` these are Proposition 7.14 and the formulas (113)–(115) of P. V. M. Blagojević,
F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler, *Equivariant cohomology of configuration
spaces mod 2*, arXiv:2004.12350.
-/

noncomputable section

open Finset MvPolynomial

namespace TopComb.InvariantTheory

variable {ι F : Type*} [Fintype ι] [LinearOrder ι] [Field F] [Fintype F]

/-! ### Fewer variables -/

omit [Fintype ι] in
/-- The coefficients of the product over a part of the variables are the Dickson invariants of
this part. -/
theorem coeff_spanProd_map {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ ↪ ι) (i : ℕ) :
    (spanProd F X (univ.map e)).coeff (Fintype.card F ^ i) =
      rename e (dicksonInvariant κ F i) := by
  have h : spanProd F X (univ.map e) = (dicksonPoly κ F).map
      ((rename e : MvPolynomial κ F →ₐ[F] MvPolynomial ι F) :
        MvPolynomial κ F →+* MvPolynomial ι F) := by
    rw [spanProd_map, dicksonPoly, map_spanProd]
    congr 1
    funext j
    exact (rename_X e j).symm
  rw [h, Polynomial.coeff_map]
  rfl

/-- The Dickson invariants are symmetric: they do not depend on the names of the variables. -/
theorem rename_dicksonInvariant {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ ≃ ι) (i : ℕ) :
    rename e (dicksonInvariant κ F i) = dicksonInvariant ι F i := by
  have h := coeff_spanProd_map (F := F) e.toEmbedding i
  rw [map_univ_equiv] at h
  exact h.symm

/-- The finite set of the elements below `j`. -/
def below (j : ι) : Finset ι := univ.filter (· < j)

@[simp]
theorem mem_below {i j : ι} : i ∈ below j ↔ i < j := by simp [below]

theorem upperOrbit_eq_eval (j : ι) :
    upperOrbit F j = (spanProd F X (below j)).eval (X j) := by
  rw [eval_spanProd]
  let e : {i // i < j} ≃ below j := Equiv.subtypeEquivRight fun i => mem_below.symm
  refine Fintype.prod_equiv (e.arrowCongr (Equiv.refl F)) _ _ fun c => ?_
  congr 1
  exact Fintype.sum_equiv e _ _ fun i => rfl

/-! ### The recursion -/

variable {m : ℕ}

private theorem univ_eq_insert_last :
    (univ : Finset (Fin (m + 1))) = insert (Fin.last m) (below (Fin.last m)) := by
  ext i
  simp [Fin.lt_last_iff_ne_last, em]

private theorem below_last : below (Fin.last m) = univ.map Fin.castSuccEmb := by
  ext i
  rw [mem_below, Fin.lt_last_iff_ne_last, Finset.mem_map]
  simp only [mem_univ, true_and]
  exact (Fin.exists_castSucc_eq (i := i)).symm

private theorem univ_eq_insert_zero :
    (univ : Finset (Fin (m + 1))) = insert 0 (above 0) := by
  ext i
  simp [Fin.pos_iff_ne_zero, em]

private theorem above_zero : above (0 : Fin (m + 1)) = univ.map (Fin.succEmb m) := by
  ext i
  rw [mem_above, Fin.pos_iff_ne_zero, Finset.mem_map]
  simp only [mem_univ, true_and]
  exact (Fin.exists_succ_eq (x := i)).symm

/-- **The relation between the Dickson invariants in `m + 1` and in `m` variables**, with the
orbit product `k` of the last variable under the upper unitriangular group:
`d_{m+1,i+1} = d_{m,i}^q - k^{q-1} d_{m,i+1}`. For `q = 2` this is (113) in arXiv:2004.12350. -/
theorem dicksonInvariant_succ_succ (i : ℕ) :
    dicksonInvariant (Fin (m + 1)) F (i + 1) =
      rename Fin.castSucc (dicksonInvariant (Fin m) F i) ^ Fintype.card F -
        upperOrbit F (Fin.last m) ^ (Fintype.card F - 1) *
          rename Fin.castSucc (dicksonInvariant (Fin m) F (i + 1)) := by
  rw [dicksonInvariant, dicksonPoly, univ_eq_insert_last,
    coeff_spanProd_insert_succ _ (by simp), ← upperOrbit_eq_eval, below_last, coeff_spanProd_map,
    coeff_spanProd_map]
  rfl

/-- `d_{m+1,0} = -k^{q-1} d_{m,0}`, with the orbit product `k` of the last variable under the upper
unitriangular group. -/
theorem dicksonInvariant_succ_zero :
    dicksonInvariant (Fin (m + 1)) F 0 =
      -(upperOrbit F (Fin.last m) ^ (Fintype.card F - 1) *
          rename Fin.castSucc (dicksonInvariant (Fin m) F 0)) := by
  have h := coeff_spanProd_map (F := F) (Fin.castSuccEmb (n := m)) 0
  rw [dicksonInvariant, dicksonPoly, univ_eq_insert_last, pow_zero,
    coeff_spanProd_insert_zero _ (by simp), ← upperOrbit_eq_eval, below_last]
  rw [pow_zero] at h
  rw [h]
  rfl

/-- The relation between the Dickson invariants in `m + 1` and in `m` variables, with the orbit
product `h` of the first variable under the lower unitriangular group; the invariants in `m`
variables are taken in the last `m` variables. For `q = 2` this is Proposition 7.14 of
arXiv:2004.12350. -/
theorem dicksonInvariant_succ_succ' (i : ℕ) :
    dicksonInvariant (Fin (m + 1)) F (i + 1) =
      rename Fin.succ (dicksonInvariant (Fin m) F i) ^ Fintype.card F -
        lowerOrbit F (0 : Fin (m + 1)) ^ (Fintype.card F - 1) *
          rename Fin.succ (dicksonInvariant (Fin m) F (i + 1)) := by
  rw [dicksonInvariant, dicksonPoly, univ_eq_insert_zero,
    coeff_spanProd_insert_succ _ (by simp), ← lowerOrbit_eq_eval, above_zero, coeff_spanProd_map,
    coeff_spanProd_map]
  rfl

/-- `d_{m+1,0} = -h^{q-1} d_{m,0}`, with the orbit product `h` of the first variable under the lower
unitriangular group. -/
theorem dicksonInvariant_succ_zero' :
    dicksonInvariant (Fin (m + 1)) F 0 =
      -(lowerOrbit F (0 : Fin (m + 1)) ^ (Fintype.card F - 1) *
          rename Fin.succ (dicksonInvariant (Fin m) F 0)) := by
  have h := coeff_spanProd_map (F := F) (Fin.succEmb m) 0
  rw [dicksonInvariant, dicksonPoly, univ_eq_insert_zero, pow_zero,
    coeff_spanProd_insert_zero _ (by simp), ← lowerOrbit_eq_eval, above_zero]
  rw [pow_zero] at h
  rw [h]
  rfl

/-! ### The closed formula -/

variable (F) in
/-- The factor of `j ∉ J` in the monomial of `J`. -/
private def factor (J : Finset ι) (j : ι) : MvPolynomial ι F :=
  (-(upperOrbit F j ^ (Fintype.card F - 1))) ^ Fintype.card F ^ #(J.filter (j < ·))

private theorem coeff_formula_lower (s : Finset ι) (hs : IsLowerSet (s : Set ι)) :
    ∀ r, (spanProd F X s).coeff (Fintype.card F ^ r) =
      ∑ J ∈ powersetCard r s, ∏ j ∈ s \ J, factor F J j := by
  induction s using Finset.induction_on_max with
  | empty =>
    intro r
    rcases r with _ | r
    · simp
    · rw [coeff_spanProd_eq_zero _ _ fun i hi h => by
        have := Nat.pow_right_injective (Fintype.one_lt_card (α := F)) h
        simp only [card_empty] at hi
        omega]
      rw [powersetCard_eq_empty.2 (by simp), sum_empty]
  | insert a s ha ih =>
    have h : s = below a := by
      ext x
      rw [mem_below]
      refine ⟨ha x, fun hx => ?_⟩
      have := hs hx.le (mem_coe.2 (mem_insert_self a s))
      exact (mem_insert.1 (mem_coe.1 this)).resolve_left hx.ne
    have has : a ∉ s := fun h => (ha a h).false
    have ih' := ih fun x y hxy hx => by
      rw [h, mem_coe, mem_below] at hx ⊢
      exact lt_of_le_of_lt hxy hx
    have hk : (spanProd F X s).eval (X a) = upperOrbit F a := by rw [upperOrbit_eq_eval, h]
    -- The subsets without the largest element.
    have h1 (r : ℕ) : ∑ J ∈ powersetCard r s, ∏ j ∈ insert a s \ J, factor F J j =
        -(upperOrbit F a ^ (Fintype.card F - 1)) *
          ∑ J ∈ powersetCard r s, ∏ j ∈ s \ J, factor F J j := by
      rw [mul_sum]
      refine sum_congr rfl fun J hJ => ?_
      have hJs := (mem_powersetCard.1 hJ).1
      have haJ : a ∉ J := fun h => has (hJs h)
      rw [insert_sdiff_of_notMem _ haJ, prod_insert (by simp [has])]
      congr 1
      rw [factor, filter_false_of_mem fun x hx => (ha x (hJs hx)).not_gt]
      simp
    intro r
    rcases r with _ | r
    · have h0 := ih' 0
      have h2 := h1 0
      rw [pow_zero] at h0 ⊢
      rw [coeff_spanProd_insert_zero _ has, hk, h0, ← neg_mul, ← h2]
      simp
    · -- The subsets with the largest element.
      have hq (x : MvPolynomial ι F) : x ^ Fintype.card F =
        FiniteField.frobeniusAlgHom F (MvPolynomial ι F) x := rfl
      have h3 : ∑ J ∈ (powersetCard r s).image (insert a), ∏ j ∈ insert a s \ J, factor F J j =
          (∑ J ∈ powersetCard r s, ∏ j ∈ s \ J, factor F J j) ^ Fintype.card F := by
        rw [hq, map_sum, sum_image]
        · refine sum_congr rfl fun J hJ => ?_
          have hJs := (mem_powersetCard.1 hJ).1
          have haJ : a ∉ J := fun h => has (hJs h)
          rw [insert_sdiff_insert, sdiff_insert_of_notMem has, map_prod]
          refine prod_congr rfl fun j hj => ?_
          have hj' := ha j (mem_sdiff.1 hj).1
          rw [← hq, factor, factor, filter_insert, ite_eq_left hj', card_insert_of_notMem
            (fun h => haJ (mem_filter.1 h).1), pow_succ, pow_mul]
        · intro J hJ J' hJ' h
          have haJ : a ∉ J := fun h => has ((mem_powersetCard.1 hJ).1 h)
          have haJ' : a ∉ J' := fun h => has ((mem_powersetCard.1 hJ').1 h)
          simpa [erase_insert haJ, erase_insert haJ'] using congrArg (fun K => K.erase a) h
      rw [powersetCard_succ_insert has, sum_union, h1, h3, coeff_spanProd_insert_succ _ has, hk,
        ih', ih']
      · ring
      · rw [disjoint_left]
        intro J hJ hJ'
        obtain ⟨J', -, rfl⟩ := mem_image.1 hJ'
        exact has ((mem_powersetCard.1 hJ).1 (mem_insert_self a J'))

/-- **The Dickson invariants as polynomials in the upper unitriangular invariants** `k_j`:
`d_{m,r} = ∑_J ∏_{j ∉ J} (-k_j^{q-1})^{q^{#{i ∈ J, i > j}}}`, where `J` runs over the subsets with
`r` elements. For `q = 2` this is (114) in arXiv:2004.12350. -/
theorem dicksonInvariant_eq_sum (r : ℕ) :
    dicksonInvariant ι F r = ∑ J ∈ powersetCard r (univ : Finset ι), ∏ j ∈ Jᶜ,
      (-(upperOrbit F j ^ (Fintype.card F - 1))) ^ Fintype.card F ^ #(J.filter (j < ·)) :=
  coeff_formula_lower univ (by simpa using isLowerSet_univ) r

/-- `d_{m,0} = ∏_j (-k_j^{q-1})`. -/
theorem dicksonInvariant_zero_eq_prod :
    dicksonInvariant ι F 0 = ∏ j : ι, -(upperOrbit F j ^ (Fintype.card F - 1)) := by
  rw [dicksonInvariant_eq_sum]
  simp

/-- `d_{m,m-1} = ∑_j (-k_j^{q-1})^{q^{#{i > j}}}`. -/
theorem dicksonInvariant_pred_eq_sum [Nonempty ι] :
    dicksonInvariant ι F (Fintype.card ι - 1) =
      ∑ j : ι, (-(upperOrbit F j ^ (Fintype.card F - 1))) ^ Fintype.card F ^ #(above j) := by
  rw [dicksonInvariant_eq_sum]
  symm
  refine sum_bij (fun j _ => {j}ᶜ) (fun j _ => ?_) (fun i _ j _ h => ?_) (fun J hJ => ?_)
    fun j _ => ?_
  · rw [mem_powersetCard, card_compl, card_singleton]
    exact ⟨subset_univ _, rfl⟩
  · simpa using h
  · have hc : #(Jᶜ) = 1 := by
      rw [card_compl, (mem_powersetCard.1 hJ).2]
      have := Fintype.card_pos (α := ι)
      omega
    obtain ⟨j, hj⟩ := card_eq_one.1 hc
    exact ⟨j, mem_univ j, by rw [← hj, compl_compl]⟩
  · rw [compl_compl, prod_singleton]
    congr 3
    ext i
    simp only [mem_above, mem_filter, mem_compl, mem_singleton]
    exact ⟨fun h => ⟨h.ne', h⟩, fun h => h.2⟩

end TopComb.InvariantTheory
