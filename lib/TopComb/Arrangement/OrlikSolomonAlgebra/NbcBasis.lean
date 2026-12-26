module

public import TopComb.Arrangement.OrlikSolomonAlgebra.Levels
public import TopComb.Arrangement.OrlikSolomonAlgebra.Unitriangular
public import TopComb.Arrangement.OrlikSolomonAlgebra.Whitney

/-!
# The nbc basis of the Orlik–Solomon algebra

Let `M` be a finite matroid without loops on a linearly ordered set, and `R` a commutative ring.

* `TopComb.OrlikSolomon.nbcMono M R S`: the class of the product of the generators for the elements
  of a finite set `S`, in increasing order.
* `TopComb.OrlikSolomon.mono_mem_span_nbcMono`: every product of generators is a linear combination
  of the products for the nbc sets with the same closure and the same number of elements.
* `TopComb.OrlikSolomon.nbcBasis`, `TopComb.OrlikSolomon.nbcBasisPiece`: **the products for the nbc
  sets form a basis of the Orlik–Solomon algebra over every commutative ring**, and those for the
  nbc sets with `k` elements form a basis of the part of degree `k`.
* `TopComb.OrlikSolomon.finrank_elementPiece`: the rank of the part of degree `k` is the number of
  the nbc sets with `k` elements, and `TopComb.OrlikSolomon.coeff_matroidCharPoly_eq_finrank`: up to
  the sign it is a coefficient of the characteristic polynomial.
* `TopComb.OrlikSolomon.free_orlikSolomonPiece`, `TopComb.OrlikSolomon.finrank_orlikSolomonPiece`:
  the same for `TopComb.OrlikSolomonAlgebra`, the algebra with the flats of rank one as generators.

The products are linearly independent by the homomorphisms of flags in
`TopComb.Arrangement.OrlikSolomonAlgebra.Levels`.

## References

* P. Orlik, L. Solomon, *Combinatorics and topology of complements of hyperplanes*, Invent. Math.
  56 (1980), 167–189.
* A. Björner, *The homology and shellability of matroids and geometric lattices*, in: Matroid
  applications, Cambridge University Press, 1992, Section 7.10.
* A. Dimca, S. Yuzvinsky, *Lectures on Orlik–Solomon algebras*, in: Arrangements, Local Systems and
  Singularities, Progress in Mathematics 283, Birkhäuser.
-/

@[expose] public section

open Set Matroid ExteriorAlgebra Module

namespace TopComb.OrlikSolomon

variable {α : Type*} [LinearOrder α] (M : Matroid α) (R : Type*) [CommRing R]

/-! ### Coefficients -/

section Coefficient

omit [LinearOrder α] in
/-- The contraction of the exterior algebra with the coordinate of the generator `e_x`. -/
theorem contractLeft_lapply_wedgeList_of_notMem {x : α} {l : List α} (hx : x ∉ l) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (α →₀ R))) (Finsupp.lapply x)
      (wedgeList R l) = 0 := by
  classical
  induction l with
  | nil => exact CliffordAlgebra.contractLeft_one ..
  | cons y l ih =>
    rw [List.mem_cons, not_or] at hx
    rw [wedgeList_cons]
    refine (CliffordAlgebra.contractLeft_ι_mul ..).trans ?_
    rw [ih hx.2, Finsupp.lapply_apply, Finsupp.single_eq_of_ne hx.1, zero_smul, mul_zero, sub_zero]

/-- The iterated contraction with the coordinates of the generators in a list. -/
noncomputable def listContraction :
    List α → ExteriorAlgebra R (α →₀ R) →ₗ[R] ExteriorAlgebra R (α →₀ R)
  | [] => LinearMap.id
  | x :: l => listContraction l ∘ₗ
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (α →₀ R))) (Finsupp.lapply x)

omit [LinearOrder α] in
theorem listContraction_self {l : List α} (hl : l.Nodup) :
    listContraction R l (wedgeList R l) = 1 := by
  classical
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.nodup_cons] at hl
    rw [listContraction, LinearMap.comp_apply, wedgeList_cons]
    refine (congrArg _ (CliffordAlgebra.contractLeft_ι_mul ..)).trans ?_
    rw [contractLeft_lapply_wedgeList_of_notMem R hl.1, Finsupp.lapply_apply,
      Finsupp.single_eq_same, one_smul, mul_zero, sub_zero, ih hl.2]

omit [LinearOrder α] in
/-- The contraction with the coordinates of a list vanishes on the products in which a generator
of the list does not occur. -/
theorem listContraction_eq_zero {x : α} {l : List α} (hx : x ∈ l)
    {a : ExteriorAlgebra R (α →₀ R)}
    (ha : a ∈ Submodule.span R (wedgeList R '' {m | x ∉ m})) : listContraction R l a = 0 := by
  classical
  induction l generalizing a with
  | nil => exact (List.not_mem_nil hx).elim
  | cons y l ih =>
    rw [listContraction, LinearMap.comp_apply]
    by_cases hxy : x = y
    · subst hxy
      have : CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (α →₀ R)))
          (Finsupp.lapply x) a = 0 := by
        induction ha using Submodule.span_induction with
        | mem a ha =>
          obtain ⟨m, hm, rfl⟩ := ha
          exact contractLeft_lapply_wedgeList_of_notMem R hm
        | zero => exact map_zero _
        | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
        | smul r a _ ha => rw [map_smul, ha, smul_zero]
      rw [this, map_zero]
    · refine ih (List.mem_of_ne_of_mem hxy hx) ?_
      induction ha using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨m, hm, rfl⟩ := ha
        have key : ∀ m : List α, x ∉ m → CliffordAlgebra.contractLeft
            (Q := (0 : QuadraticForm R (α →₀ R))) (Finsupp.lapply y) (wedgeList R m) ∈
              Submodule.span R (wedgeList R '' {m | x ∉ m}) := by
          intro m hm
          induction m with
          | nil =>
            rw [wedgeList_nil]
            erw [CliffordAlgebra.contractLeft_one]
            exact zero_mem _
          | cons z m ihm =>
            have hz : x ≠ z ∧ x ∉ m := by simpa [not_or] using hm
            rw [wedgeList_cons]
            have h1 : CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (α →₀ R)))
                (Finsupp.lapply y) (ι R (Finsupp.single z 1) * wedgeList R m) =
                  (Finsupp.lapply y : (α →₀ R) →ₗ[R] R) (Finsupp.single z 1) • wedgeList R m -
                    ι R (Finsupp.single z 1) * CliffordAlgebra.contractLeft
                      (Q := (0 : QuadraticForm R (α →₀ R))) (Finsupp.lapply y) (wedgeList R m) :=
              CliffordAlgebra.contractLeft_ι_mul ..
            rw [h1]
            refine sub_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, hz.2, rfl⟩)) ?_
            have h2 := ihm hz.2
            generalize CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (α →₀ R)))
              (Finsupp.lapply y) (wedgeList R m) = b at h2
            induction h2 using Submodule.span_induction with
            | mem b hb =>
              obtain ⟨n, hn, rfl⟩ := hb
              rw [← wedgeList_cons]
              refine Submodule.subset_span ⟨z :: n, ?_, rfl⟩
              change x ∉ z :: n
              rw [List.mem_cons, not_or]
              exact ⟨hz.1, hn⟩
            | zero => rw [mul_zero]; exact zero_mem _
            | add b c _ _ hb hc => rw [mul_add]; exact add_mem hb hc
            | smul r b _ hb => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hb
        exact key m hm
      | zero => rw [map_zero]; exact zero_mem _
      | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

/-- The coefficient of the product of the generators in the finite set `S`. -/
noncomputable def wedgeCoeff (S : Finset α) : ExteriorAlgebra R (α →₀ R) →ₗ[R] R :=
  (ExteriorAlgebra.algebraMapInv (R := R) (M := α →₀ R)).toLinearMap ∘ₗ listContraction R S.sort

theorem wedgeCoeff_self (S : Finset α) : wedgeCoeff R S (wedgeList R S.sort) = 1 := by
  rw [wedgeCoeff, LinearMap.comp_apply, listContraction_self R (S.sort_nodup _)]
  exact map_one (ExteriorAlgebra.algebraMapInv (R := R) (M := α →₀ R))

theorem wedgeCoeff_eq_zero {S : Finset α} {x : α} {l : List α} (hx : x ∈ S) (hl : x ∉ l) :
    wedgeCoeff R S (wedgeList R l) = 0 := by
  rw [wedgeCoeff, LinearMap.comp_apply, listContraction_eq_zero R ((Finset.mem_sort _).2 hx)
    (Submodule.subset_span ⟨l, hl, rfl⟩), map_zero]

end Coefficient

/-! ### The products for nbc sets -/

/-- The class of the product of the generators for the elements of a finite set, in increasing
order. -/
noncomputable def nbcMono (S : Finset α) : ElementAlgebra M R := mono M R S.sort

theorem nbcMono_mem (S : Finset α) : nbcMono M R S ∈ elementPiece M R S.card := by
  have := mono_mem (M := M) (R := R) S.sort
  rwa [Finset.length_sort] at this

/-- The linear form on the Orlik–Solomon algebra for a finite set `S`: the coefficient of the
product for `S` in the image under the homomorphism of the flag of `S`. -/
noncomputable def flagForm [M.Loopless] (S : Finset α) : ElementAlgebra M R →ₗ[R] R :=
  wedgeCoeff R S ∘ₗ (lift (flagHom M R (S : Set α))
    (fun _ _ hC => flagHom_exteriorBoundary R S.finite_toSet hC)
    fun _ hx => flagHom_ι_of_notMem R fun h => hx (M.closure_subset_ground _ h)).toLinearMap

variable {M}

theorem flagForm_nbcMono [M.Finite] [M.Loopless] {S : Finset α} (hS : IsNBC M (S : Set α)) :
    flagForm M R S (nbcMono M R S) = 1 := by
  change wedgeCoeff R S (flagHom M R (S : Set α) (wedgeList R S.sort)) = 1
  rw [flagHom_wedgeList_sort hS.indep, wedgeCoeff_self]

/-- **The matrix of the forms `flagForm` on the products for nbc sets is unitriangular** for the sum
of the positions of the elements. -/
theorem flagForm_nbcMono_ne [M.Finite] [M.Loopless] {S T : Finset α} (hS : IsNBC M (S : Set α))
    (hST : S ≠ T) (h : ¬ ∑ x ∈ S, groundPosition M x < ∑ x ∈ T, groundPosition M x) :
    flagForm M R S (nbcMono M R T) = 0 := by
  change wedgeCoeff R S (flagHom M R (S : Set α) (wedgeList R T.sort)) = 0
  rcases flagHom_wedgeList_sort_ne (R := R) hS hST with h1 | ⟨l, -, ⟨b, hb, hbl⟩, h1⟩ | h1
  · rw [h1, map_zero]
  · rw [h1, wedgeCoeff_eq_zero R hb hbl]
  · exact (h h1).elim

/-- **The products for the nbc sets are linearly independent.** -/
theorem linearIndependent_nbcMono [M.Finite] [M.Loopless] :
    LinearIndependent R fun S : nbcSets M => nbcMono M R S.1 :=
  linearIndependent_of_unitriangular (φ := fun S : nbcSets M => flagForm M R S.1)
    (fun S => ∑ x ∈ S.1, groundPosition M x) (fun S => flagForm_nbcMono R (mem_nbcSets.1 S.2))
    fun S _ hST h => flagForm_nbcMono_ne R (mem_nbcSets.1 S.2) (fun h' => hST (Subtype.ext h')) h

omit [LinearOrder α] in
theorem closure_insert_sdiff_of_isCircuit {C X : Set α} (hC : M.IsCircuit C) {x y : α} (hx : x ∈ C)
    (hy : y ∈ C) (hX : X ⊆ M.E) :
    M.closure (C \ {y} ∪ X) = M.closure (C \ {x} ∪ X) := by
  have key : ∀ z ∈ C, M.closure (C \ {z} ∪ X) = M.closure (C ∪ X) := fun z hz => by
    refine subset_antisymm (M.closure_subset_closure (union_subset_union_left _ sdiff_subset)) ?_
    refine M.closure_subset_closure_of_subset_closure (union_subset ?_ ?_)
    · exact (hC.subset_closure_sdiff_singleton z).trans
        (M.closure_subset_closure subset_union_left)
    · exact subset_union_right.trans (M.subset_closure _
        (union_subset (sdiff_subset.trans hC.subset_ground) hX))
  rw [key y hy, key x hx]

/-- **The products for nbc sets span.** The class of a product of generators is a linear combination
of the products for the nbc sets with the same closure and the same number of elements. -/
theorem mono_mem_span_nbcMono [M.Finite] (l : List α) :
    mono M R l ∈ Submodule.span R (nbcMono M R '' {S | IsNBC M (S : Set α) ∧ S.card = l.length ∧
      M.closure S = M.closure {x | x ∈ l}}) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, (l.map (groundPosition M)).sum = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing l with
  | _ n ih =>
  by_cases hl : l.Nodup
  swap
  · rw [mono_eq_zero_of_not_nodup hl]
    exact zero_mem _
  by_cases hE : {x | x ∈ l} ⊆ M.E
  swap
  · rw [mono_eq_zero fun h => hE h.subset_ground]
    exact zero_mem _
  by_cases hnbc : IsNBC M {x | x ∈ l}
  · have hc : ((l.toFinset : Finset α) : Set α) = {x | x ∈ l} := by
      ext x
      simp
    have hp : l.Perm l.toFinset.sort :=
      ((Finset.sort_perm_toList _ _).trans (List.toFinset_toList hl)).symm
    have hmem : nbcMono M R l.toFinset ∈ Submodule.span R (nbcMono M R '' {S |
        IsNBC M (S : Set α) ∧ S.card = l.length ∧ M.closure S = M.closure {x | x ∈ l}}) :=
      Submodule.subset_span ⟨_, ⟨hc ▸ hnbc, List.toFinset_card_of_nodup hl, by rw [hc]⟩, rfl⟩
    rcases mono_perm (M := M) (R := R) hp with h | h <;> rw [h]
    · exact hmem
    · exact neg_mem hmem
  -- The set contains a broken circuit `C \ {x}`.
  have : ∃ B, IsBrokenCircuit M B ∧ B ⊆ {x | x ∈ l} := by
    by_contra! h
    exact hnbc ⟨hE, h⟩
  obtain ⟨_, ⟨C, x, hC, hx, rfl⟩, hCl⟩ := this
  obtain ⟨l₁, l₂, hp, h₁, hl₁⟩ := exists_perm_append_of_subset hl hCl
  have hx₁ : x ∉ l₁ := fun h => by
    have : x ∈ {x | x ∈ l₁} := h
    rw [hl₁] at this
    exact this.2 rfl
  have hset : {y | y ∈ x :: l₁} = C := by
    ext y
    have h2 : y ∈ l₁ ↔ y ∈ C \ {x} := by rw [← hl₁]; rfl
    rw [mem_ofPred_eq, List.mem_cons, h2]
    by_cases hyx : y = x
    · exact iff_of_true (.inl hyx) (hyx ▸ hx.1)
    · simp [hyx]
  have hrel : mono M R l₁ = ∑ i ∈ Finset.range l₁.length,
      (-1 : ℤ) ^ i • mono M R (x :: l₁.eraseIdx i) := by
    have h1 := toElementAlgebra_exteriorBoundary (R := R) (List.nodup_cons.2 ⟨hx₁, h₁⟩)
      (hset.symm ▸ hC)
    rw [exteriorBoundary_wedgeList_cons, map_sub, sub_eq_zero] at h1
    rw [mono, h1, map_mul, exteriorBoundary_wedgeList, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, mul_smul_comm, mono_cons]
    rfl
  have hmem : mono M R (l₁ ++ l₂) ∈ Submodule.span R (nbcMono M R '' {S |
      IsNBC M (S : Set α) ∧ S.card = l.length ∧ M.closure S = M.closure {x | x ∈ l}}) := by
    rw [mono_append, hrel, Finset.sum_mul]
    refine sum_mem fun i hi => ?_
    rw [smul_mul_assoc, ← mono_append]
    refine zsmul_mem ?_ _
    have hi' : i < l₁.length := Finset.mem_range.1 hi
    have hyC : l₁[i] ∈ C \ {x} := by
      rw [← hl₁]
      exact List.getElem_mem hi'
    have hlt : x < l₁[i] := lt_of_le_of_ne (hx.2 hyC.1) (Ne.symm hyC.2)
    have hpos := groundPosition_lt (hC.subset_ground hx.1) hlt
    have hpe : l₁.Perm (l₁[i] :: l₁.eraseIdx i) := (List.getElem_cons_eraseIdx_perm hi').symm
    have hsum : (l.map (groundPosition M)).sum =
        ((l₁[i] :: l₁.eraseIdx i ++ l₂).map (groundPosition M)).sum :=
      ((hp.trans (hpe.append_right l₂)).map _).sum_eq
    have hlen : (x :: l₁.eraseIdx i ++ l₂).length = l.length := by
      have h2 := (hp.trans (hpe.append_right l₂)).length_eq
      rw [h2]
      rfl
    have hcl : M.closure {y | y ∈ x :: l₁.eraseIdx i ++ l₂} = M.closure {y | y ∈ l} := by
      have h2 : {y | y ∈ x :: l₁.eraseIdx i} = C \ {l₁[i]} := by
        have h3 := (List.nodup_cons.1 (hpe.nodup_iff.1 h₁)).1
        ext y
        have h4 : y ∈ l₁ ↔ y ∈ C \ {x} := by rw [← hl₁]; rfl
        have h5 : y ∈ l₁ ↔ y = l₁[i] ∨ y ∈ l₁.eraseIdx i := by
          rw [hpe.mem_iff, List.mem_cons]
        have h6 : y = l₁[i] → y ∉ l₁.eraseIdx i := fun h => h ▸ h3
        have h7 : y = x → y ∉ l₁ := fun h => h ▸ hx₁
        have h8 : y = x → y ∈ C := fun h => h ▸ hx.1
        simp only [mem_ofPred_eq, List.mem_cons, mem_sdiff, mem_singleton_iff] at h4 ⊢
        tauto
      have h3 : {y | y ∈ l₂} ⊆ M.E := fun y hy => hE (hp.mem_iff.2 (List.mem_append_right _ hy))
      have h4 : {y | y ∈ l} = C \ {x} ∪ {y | y ∈ l₂} := by
        rw [← hl₁]
        ext y
        exact hp.mem_iff.trans List.mem_append
      have h5 : {y | y ∈ x :: l₁.eraseIdx i ++ l₂} = C \ {l₁[i]} ∪ {y | y ∈ l₂} := by
        rw [← h2]
        ext y
        exact List.mem_append
      rw [h4, h5]
      exact closure_insert_sdiff_of_isCircuit hC hx.1 hyC.1 h3
    have h := ih _ (by
      rw [← hn, hsum]
      simp only [List.cons_append, List.map_cons, List.sum_cons]
      exact Nat.add_lt_add_right hpos _) (x :: l₁.eraseIdx i ++ l₂) rfl
    rwa [hlen, hcl] at h
  rcases mono_perm (M := M) (R := R) hp with h | h <;> rw [h]
  · exact hmem
  · exact neg_mem hmem

theorem top_le_span_nbcMono [M.Finite] :
    ⊤ ≤ Submodule.span R (range fun S : nbcSets M => nbcMono M R S.1) := by
  rw [← span_range_mono, Submodule.span_le]
  rintro _ ⟨l, rfl⟩
  refine Submodule.span_mono ?_ (mono_mem_span_nbcMono R l)
  rintro _ ⟨S, hS, rfl⟩
  exact ⟨⟨S, mem_nbcSets.2 hS.1⟩, rfl⟩

variable (M) in
/-- **The nbc basis of the Orlik–Solomon algebra** of a finite matroid without loops, over every
commutative ring: the products of generators for the sets that contain no broken circuit. -/
noncomputable def nbcBasis [M.Finite] [M.Loopless] : Basis (nbcSets M) R (ElementAlgebra M R) :=
  Basis.mk (linearIndependent_nbcMono R) (top_le_span_nbcMono R)

@[simp] theorem nbcBasis_apply [M.Finite] [M.Loopless] (S : nbcSets M) :
    nbcBasis M R S = nbcMono M R S.1 := Basis.mk_apply ..

omit [LinearOrder α] in
/-- The exterior power of degree `k` is spanned by the products of `k` generators. -/
theorem exteriorPower_eq_span_wedgeList (k : ℕ) : ⋀[R]^k (α →₀ R) =
    Submodule.span R (wedgeList R '' {l : List α | l.length = k}) := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  swap
  · rintro _ ⟨l, hl, rfl⟩
    exact hl ▸ wedgeList_mem R l
  induction k with
  | zero =>
    rw [show ⋀[R]^0 (α →₀ R) = 1 from pow_zero _, Submodule.one_eq_span, Submodule.span_le]
    rintro _ rfl
    exact Submodule.subset_span ⟨[], rfl, rfl⟩
  | succ k ih =>
    rw [show ⋀[R]^(k + 1) (α →₀ R) = _ from pow_succ' _ _, Submodule.mul_le]
    rintro _ ⟨m, rfl⟩ b hb
    have h2 := ih hb
    clear hb
    induction h2 using Submodule.span_induction with
    | mem b hb' =>
      obtain ⟨l, hl, rfl⟩ := hb'
      induction m using Finsupp.induction_linear with
      | zero => rw [map_zero, zero_mul]; exact zero_mem _
      | add p q hp hq => rw [map_add, add_mul]; exact add_mem hp hq
      | single x r =>
        rw [← Finsupp.smul_single_one, map_smul, smul_mul_assoc, ← wedgeList_cons]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x :: l, by simpa using hl, rfl⟩)
    | zero => rw [mul_zero]; exact zero_mem _
    | add b c _ _ hb hc => rw [mul_add]; exact add_mem hb hc
    | smul r b _ hb => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hb

omit [LinearOrder α] in
/-- The part of degree `k` is spanned by the products of `k` generators. -/
theorem elementPiece_eq_span_mono (k : ℕ) : elementPiece M R k =
    Submodule.span R (mono M R '' {l : List α | l.length = k}) := by
  have h1 : elementPiece M R k = (⋀[R]^k (α →₀ R)).map (toElementAlgebra M R).toLinearMap := by
    ext a
    rw [mem_elementPiece]
    rfl
  rw [h1, exteriorPower_eq_span_wedgeList, Submodule.map_span, ← image_comp]
  rfl

/-- The part of degree `k` is spanned by the products for the nbc sets with `k` elements. -/
theorem elementPiece_eq_span [M.Finite] (k : ℕ) : elementPiece M R k =
    Submodule.span R (nbcMono M R '' {S | IsNBC M (S : Set α) ∧ S.card = k}) := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rw [elementPiece_eq_span_mono, Submodule.span_le]
    rintro _ ⟨l, hl, rfl⟩
    refine Submodule.span_mono (image_mono fun S hS => ?_) (mono_mem_span_nbcMono (M := M) R l)
    exact ⟨hS.1, hS.2.1.trans hl⟩
  · rintro _ ⟨S, hS, rfl⟩
    have := nbcMono_mem M R S
    rwa [hS.2] at this

theorem linearIndependent_nbcMono_filter [M.Finite] [M.Loopless] (k : ℕ) :
    LinearIndependent R fun S : {S // S ∈ (nbcSets M).filter fun S => S.card = k} =>
      nbcMono M R S.1 := by
  refine (linearIndependent_nbcMono (M := M) R).comp
    (fun S : {S // S ∈ (nbcSets M).filter fun S => S.card = k} =>
      (⟨S.1, (Finset.mem_filter.1 S.2).1⟩ : nbcSets M)) fun S T h => ?_
  exact Subtype.ext (congrArg (fun S : nbcSets M => S.1) h)

variable (M) in
/-- The product of the generators for an nbc set with `k` elements, in the part of degree `k`. -/
noncomputable def nbcMonoPiece [M.Finite] (k : ℕ)
    (S : {S // S ∈ (nbcSets M).filter fun S => S.card = k}) : elementPiece M R k :=
  ⟨nbcMono M R S.1, by
    have := nbcMono_mem M R S.1
    rwa [(Finset.mem_filter.1 S.2).2] at this⟩

variable (M) in
/-- **The nbc basis in degree `k`**: the products of generators for the nbc sets with `k` elements
form a basis of the part of degree `k` of the Orlik–Solomon algebra. -/
noncomputable def nbcBasisPiece [M.Finite] [M.Loopless] (k : ℕ) :
    Basis {S // S ∈ (nbcSets M).filter fun S => S.card = k} R (elementPiece M R k) :=
  Basis.mk (v := nbcMonoPiece M R k)
    (LinearIndependent.of_comp (elementPiece M R k).subtype (linearIndependent_nbcMono_filter R k))
    (by
      rw [← Submodule.map_le_map_iff_of_injective (elementPiece M R k).subtype_injective,
        Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
      conv_lhs => rw [elementPiece_eq_span]
      refine Submodule.span_mono ?_
      rintro _ ⟨S, hS, rfl⟩
      exact ⟨_, ⟨⟨S, Finset.mem_filter.2 ⟨mem_nbcSets.2 hS.1, hS.2⟩⟩, rfl⟩, rfl⟩)

@[simp] theorem coe_nbcBasisPiece [M.Finite] [M.Loopless] (k : ℕ)
    (S : {S // S ∈ (nbcSets M).filter fun S => S.card = k}) :
    (nbcBasisPiece M R k S : ElementAlgebra M R) = nbcMono M R S.1 := by
  rw [nbcBasisPiece, Basis.mk_apply]
  rfl

/-- **The rank of the part of degree `k`** of the Orlik–Solomon algebra is the number of the nbc
sets with `k` elements. -/
theorem finrank_elementPiece [Nontrivial R] [M.Finite] [M.Loopless] (k : ℕ) :
    finrank R (elementPiece M R k) = ((nbcSets M).filter fun S => S.card = k).card := by
  rw [finrank_eq_card_basis (nbcBasisPiece M R k), Fintype.card_coe]

/-- **The Hilbert series of the Orlik–Solomon algebra and the characteristic polynomial**: for a
matroid of rank `i + j` the coefficient of `X ^ j` in the characteristic polynomial is
`(-1) ^ i` times the rank of the part of degree `i`. -/
theorem coeff_matroidCharPoly_eq_finrank [Nontrivial R] [M.Finite] [M.Loopless] {i j : ℕ}
    (hij : i + j = M.eRank.toNat) :
    (matroidCharPoly M).coeff j = (-1) ^ i * (finrank R (elementPiece M R i) : ℤ) := by
  rw [coeff_matroidCharPoly hij, finrank_elementPiece]

/-! ### The algebra with the flats of rank one as generators -/

section Flats

omit [LinearOrder α]

variable {R}

/-- Homomorphisms of exterior algebras that are induced by linear maps preserve the degree. -/
theorem map_mem_exteriorPower {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W]
    [Module R W] (f : V →ₗ[R] W) {k : ℕ} {a : ExteriorAlgebra R V} (ha : a ∈ ⋀[R]^k V) :
    ExteriorAlgebra.map f a ∈ ⋀[R]^k W := by
  have h : (⋀[R]^k V).map (ExteriorAlgebra.map f).toLinearMap ≤ ⋀[R]^k W := by
    rw [exteriorPower, Submodule.map_pow]
    refine pow_le_pow_left' ?_ k
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨f v, (ExteriorAlgebra.map_apply_ι f v).symm⟩
  exact h ⟨a, ha, rfl⟩

variable (M R) in
/-- The isomorphism `elementAlgebraEquiv` preserves the degrees. -/
theorem map_elementPiece [M.Loopless] (k : ℕ) : (elementPiece M R k).map
    (elementAlgebraEquiv (M := M) (R := R)).toLinearMap = orlikSolomonPiece M R k := by
  refine le_antisymm ?_ fun a ha => ?_
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨a, ha', rfl⟩ := mem_elementPiece.1 ha
    exact mem_orlikSolomonPiece.2 ⟨toFlats M R a, map_mem_exteriorPower _ ha', rfl⟩
  · obtain ⟨a, ha', rfl⟩ := mem_orlikSolomonPiece.1 ha
    refine ⟨elementAlgebraEquiv.symm (Ideal.Quotient.mk _ a), ?_, AlgEquiv.apply_symm_apply ..⟩
    exact mem_elementPiece.2 ⟨_, map_mem_exteriorPower _ ha', rfl⟩

variable (M R) in
/-- The isomorphism `elementAlgebraEquiv` in degree `k`. -/
noncomputable def elementPieceEquiv [M.Loopless] (k : ℕ) :
    elementPiece M R k ≃ₗ[R] orlikSolomonPiece M R k :=
  (elementAlgebraEquiv.toLinearEquiv.submoduleMap (elementPiece M R k)).trans
    (LinearEquiv.ofEq _ _ (map_elementPiece M R k))

variable (M R) in
/-- **The Orlik–Solomon algebra of a finite matroid without loops is a free module** over every
commutative ring. -/
theorem free_orlikSolomonAlgebra [M.Finite] [M.Loopless] :
    Module.Free R (OrlikSolomonAlgebra M R) := by
  classical
  let _ : LinearOrder α := linearOrderOfSTO (WellOrderingRel (α := α))
  exact Module.Free.of_basis ((nbcBasis M R).map elementAlgebraEquiv.toLinearEquiv)

variable (M R) in
/-- **The graded parts of the Orlik–Solomon algebra are free modules.** -/
theorem free_orlikSolomonPiece [M.Finite] [M.Loopless] (k : ℕ) :
    Module.Free R (orlikSolomonPiece M R k) := by
  classical
  let _ : LinearOrder α := linearOrderOfSTO (WellOrderingRel (α := α))
  exact Module.Free.of_basis ((nbcBasisPiece M R k).map (elementPieceEquiv M R k))

variable (R) in
/-- **The Hilbert series of the Orlik–Solomon algebra** (P. Orlik and L. Solomon): for a finite
matroid of rank `i + j` without loops, the rank of the part of degree `i` is `(-1) ^ i` times the
coefficient of `X ^ j` in the characteristic polynomial. -/
theorem finrank_orlikSolomonPiece [Nontrivial R] [M.Finite] [M.Loopless] {i j : ℕ}
    (hij : i + j = M.eRank.toNat) :
    (finrank R (orlikSolomonPiece M R i) : ℤ) = (-1) ^ i * (matroidCharPoly M).coeff j := by
  classical
  let _ : LinearOrder α := linearOrderOfSTO (WellOrderingRel (α := α))
  rw [← (elementPieceEquiv M R i).finrank_eq, coeff_matroidCharPoly_eq_finrank (R := R) hij,
    ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨i, rfl⟩, one_mul]

end Flats

end TopComb.OrlikSolomon
