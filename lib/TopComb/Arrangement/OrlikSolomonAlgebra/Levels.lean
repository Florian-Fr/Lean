module

public import TopComb.Arrangement.OrlikSolomonAlgebra.BrokenCircuits
public import TopComb.Arrangement.OrlikSolomonAlgebra.ElementAlgebra

/-!
# Flags of flats and homomorphisms of exterior algebras

Let `M` be a matroid without loops on a linearly ordered set and `S` a finite set of elements. The
closures of the sets `S ∩ Ici b`, `b ∈ S`, form a flag of flats. The level of an element `x` of the
closure of `S` is the element `b ∈ S` for which `x` belongs to the closure of `S ∩ Ici b`, but not
to the closure of `S ∩ Ioi b`.

* `TopComb.IsLevel M S x b`: the level of `x` is `b`.
* `TopComb.OrlikSolomon.flagHom M R S`: the endomorphism of the exterior algebra that sends `e_x` to
  `e_b` if `b` is the level of `x`, and to `0` if `x` does not belong to the closure of `S`.
* `TopComb.OrlikSolomon.flagHom_exteriorBoundary`: **this homomorphism respects the relations of the
  Orlik–Solomon algebra**, because for every circuit in the closure of `S` the outermost level
  belongs to at least two of its elements.
* `TopComb.OrlikSolomon.flagHom_wedgeList_sort`, `TopComb.OrlikSolomon.flagHom_wedgeList_sort_ne`:
  for nbc sets `S` and `T` the product of the generators for `T` is mapped to the product for `S` if
  `T = S`. If `T ≠ S`, it is zero, or the images do not contain all elements of `S`, or `T` is
  greater than `S` with respect to the sum of the positions of the elements.

The last statement is the duality between nbc sets and flags of flats. It is used for the bases of
the Orlik–Solomon algebra, and for the cohomology of complements of hyperplane arrangements.

## References

* A. Björner, *The homology and shellability of matroids and geometric lattices*, in: Matroid
  applications, Cambridge University Press, 1992, Sections 7.6 and 7.10.
* A. Dimca, S. Yuzvinsky, *Lectures on Orlik–Solomon algebras*, in: Arrangements, Local Systems and
  Singularities, Progress in Mathematics 283, Birkhäuser.
-/

@[expose] public section

open Set Matroid ExteriorAlgebra

namespace TopComb

variable {α : Type*} [LinearOrder α] {M : Matroid α} {S : Set α} {x y b c : α}

theorem exists_isLeast_of_finite {s : Set α} (hs : s.Finite) (hne : s.Nonempty) :
    ∃ a, IsLeast s a := by
  obtain ⟨a, ha⟩ := hs.exists_minimal hne
  exact ⟨a, ha.1, fun b hb => (le_total a b).elim id fun h => ha.2 hb h⟩

/-! ### Levels -/

variable (M S) in
/-- The level of an element `x` of the closure of `S` is the element `b ∈ S` for which `x` belongs
to the closure of `S ∩ Ici b`, but not to the closure of `S ∩ Ioi b`. -/
def IsLevel (x b : α) : Prop :=
  b ∈ S ∧ x ∈ M.closure (S ∩ Ici b) ∧ x ∉ M.closure (S ∩ Ioi b)

theorem IsLevel.mem_closure (h : IsLevel M S x b) : x ∈ M.closure S :=
  M.closure_subset_closure inter_subset_left h.2.1

theorem IsLevel.unique (h : IsLevel M S x b) (h' : IsLevel M S x c) : b = c := by
  have key : ∀ {b c : α}, IsLevel M S x b → IsLevel M S x c → ¬ b < c := fun h h' hbc =>
    h.2.2 (M.closure_subset_closure (inter_subset_inter_right S fun _ hz =>
      hbc.trans_le hz) h'.2.1)
  exact le_antisymm (not_lt.1 (key h' h)) (not_lt.1 (key h h'))

/-- An element of the closure of the elements of `S` that are greater than `b` lies in the closure
of the elements that are not smaller than some greater element of `S`. -/
theorem exists_mem_closure_inter_Ici [M.Loopless] (hS : S.Finite)
    (hx : x ∈ M.closure (S ∩ Ioi b)) : ∃ c ∈ S, b < c ∧ x ∈ M.closure (S ∩ Ici c) := by
  rcases (S ∩ Ioi b).eq_empty_or_nonempty with h | h
  · rw [h, closure_empty, loops_eq_empty] at hx
    exact hx.elim
  · obtain ⟨c, hc⟩ := exists_isLeast_of_finite (hS.subset inter_subset_left) h
    have h' : S ∩ Ioi b ⊆ S ∩ Ici c := fun y hy => ⟨hy.1, hc.2 hy⟩
    exact ⟨c, hc.1.1, hc.1.2, M.closure_subset_closure h' hx⟩

/-- Every element of the closure of a finite set `S` has a level. -/
theorem exists_isLevel [M.Loopless] (hS : S.Finite) (hx : x ∈ M.closure S) :
    ∃ b, IsLevel M S x b := by
  have hne : {b | b ∈ S ∧ x ∈ M.closure (S ∩ Ici b)}.Nonempty := by
    rcases S.eq_empty_or_nonempty with h | h
    · rw [h, closure_empty, loops_eq_empty] at hx
      exact hx.elim
    · obtain ⟨c, hc⟩ := exists_isLeast_of_finite hS h
      have h' : S ⊆ S ∩ Ici c := fun y hy => ⟨hy, hc.2 hy⟩
      exact ⟨c, hc.1, M.closure_subset_closure h' hx⟩
  have hfin : {b | b ∈ S ∧ x ∈ M.closure (S ∩ Ici b)}.Finite := hS.subset fun b hb => hb.1
  obtain ⟨b, hb⟩ := hfin.exists_maximal hne
  refine ⟨b, hb.1.1, hb.1.2, fun h => ?_⟩
  obtain ⟨c, hc, hbc, hxc⟩ := exists_mem_closure_inter_Ici hS h
  exact hbc.not_ge (hb.2 ⟨hc, hxc⟩ hbc.le)

/-- The level of an element of an independent set `S` is the element itself. -/
theorem isLevel_self (hS : M.Indep S) (hb : b ∈ S) : IsLevel M S b b := by
  refine ⟨hb, M.subset_closure _ (inter_subset_left.trans hS.subset_ground) ⟨hb, le_rfl⟩,
    fun h => ?_⟩
  refine hS.notMem_closure_sdiff_of_mem hb (M.closure_subset_closure ?_ h)
  exact fun y hy => ⟨hy.1, (ne_of_lt hy.2).symm⟩

/-- **For an nbc set the level of `x` is at most `x`.** -/
theorem IsLevel.le (h : IsLevel M S x b) (hS : IsNBC M S) : b ≤ x :=
  (hS.isLeast_closure h.1).2 h.2.1

/-- The outermost level of the elements of a circuit in the closure of `S` occurs at least
twice. -/
theorem exists_isLevel_of_isCircuit [M.Loopless] (hS : S.Finite) {C : Set α} (hC : M.IsCircuit C)
    (hCS : C ⊆ M.closure S) :
    ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ ∃ b, IsLevel M S x b ∧ IsLevel M S y b := by
  have hlev : ∀ x ∈ C, ∃ b, IsLevel M S x b := fun x hx => exists_isLevel hS (hCS hx)
  have hne : {b | ∃ x ∈ C, IsLevel M S x b}.Nonempty := by
    obtain ⟨x, hx⟩ := hC.nonempty
    obtain ⟨b, hb⟩ := hlev x hx
    exact ⟨b, x, hx, hb⟩
  have hfin : {b | ∃ x ∈ C, IsLevel M S x b}.Finite := hS.subset fun b ⟨_, _, h⟩ => h.1
  obtain ⟨b, ⟨x, hx, hb⟩, hmin⟩ := exists_isLeast_of_finite hfin hne
  by_contra! hcon
  refine hb.2.2 (M.closure_subset_closure_of_subset_closure (fun y hy => ?_)
    (hC.mem_closure_sdiff_singleton_of_mem hx))
  obtain ⟨c, hc⟩ := hlev y hy.1
  have hbc : b < c := by
    exact lt_of_le_of_ne (hmin ⟨y, hy.1, hc⟩) fun h =>
      hcon x hx y hy.1 (Ne.symm hy.2) b hb (h ▸ hc)
  exact M.closure_subset_closure (inter_subset_inter_right S fun _ hz => hbc.trans_le hz) hc.2.1

omit [LinearOrder α] in
/-- A circuit that is not contained in the closure of `S` has at least two elements outside. -/
theorem exists_notMem_closure_of_isCircuit {C : Set α} (hC : M.IsCircuit C)
    (hCS : ¬ C ⊆ M.closure S) :
    ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ x ∉ M.closure S ∧ y ∉ M.closure S := by
  obtain ⟨x, hx, hxS⟩ := not_subset.1 hCS
  by_contra! hcon
  refine hxS (M.closure_subset_closure_of_subset_closure (fun y hy => ?_)
    (hC.mem_closure_sdiff_singleton_of_mem hx))
  exact hcon x hx y hy.1 (Ne.symm hy.2) hxS

/-! ### The position of an element -/

/-- The number of the elements of the ground set that are smaller than `x`. -/
noncomputable def groundPosition (M : Matroid α) (x : α) : ℕ := (M.E ∩ Iio x).ncard

theorem groundPosition_lt [M.Finite] (hx : x ∈ M.E) (h : x < y) :
    groundPosition M x < groundPosition M y := by
  refine ncard_lt_ncard ⟨inter_subset_inter_right _ (Iio_subset_Iio h.le), fun h' => ?_⟩
    (M.ground_finite.subset inter_subset_left)
  exact lt_irrefl _ (h' ⟨hx, h⟩).2

theorem groundPosition_le [M.Finite] (h : x ≤ y) : groundPosition M x ≤ groundPosition M y :=
  ncard_le_ncard (inter_subset_inter_right _ (Iio_subset_Iio h))
    (M.ground_finite.subset inter_subset_left)

/-- **Duality of nbc sets and flags.** If the levels of the elements of `T` with respect to the nbc
set `S` are the elements of `S`, each for one element of `T`, then `T` is equal to `S`, or the sum
of the positions of the elements is greater for `T` than for `S`. -/
theorem eq_or_sum_groundPosition_lt [M.Finite] {S T : Finset α} (hS : IsNBC M (S : Set α))
    {f : α → α} (hf : ∀ x ∈ T, IsLevel M S x (f x)) (hinj : InjOn f T) (hT : T.image f = S) :
    S = T ∨ ∑ x ∈ S, groundPosition M x < ∑ x ∈ T, groundPosition M x := by
  have hle : ∀ x ∈ T, f x ≤ x := fun x hx => (hf x hx).le hS
  by_cases h : ∀ x ∈ T, f x = x
  · refine .inl (hT.symm.trans ?_)
    rw [Finset.image_congr (g := id) h, Finset.image_id]
  · push Not at h
    obtain ⟨x, hx, hxf⟩ := h
    refine .inr ?_
    rw [← hT, Finset.sum_image hinj]
    refine Finset.sum_lt_sum (fun y hy => groundPosition_le (hle y hy)) ⟨x, hx, ?_⟩
    refine groundPosition_lt (hS.1 ?_) (lt_of_le_of_ne (hle x hx) hxf)
    exact (hf x hx).1

/-! ### The homomorphism of a flag -/

namespace OrlikSolomon

variable (M) (R : Type*) [CommRing R]

open Classical in
/-- The endomorphism of the exterior algebra for the flag of flats of the set `S`: it sends `e_x` to
`e_b` if `b` is the level of `x`, and to `0` if `x` does not belong to the closure of `S`. -/
noncomputable def flagHom (S : Set α) :
    ExteriorAlgebra R (α →₀ R) →ₐ[R] ExteriorAlgebra R (α →₀ R) :=
  ExteriorAlgebra.map (Finsupp.linearCombination R fun x : α =>
    if h : ∃ b, IsLevel M S x b then Finsupp.single h.choose (1 : R) else 0)

variable {M}

theorem flagHom_ι (h : IsLevel M S x b) :
    flagHom M R S (ι R (Finsupp.single x 1)) = ι R (Finsupp.single b 1) := by
  classical
  have h' : ∃ b, IsLevel M S x b := ⟨b, h⟩
  rw [flagHom, ExteriorAlgebra.map_apply_ι, Finsupp.linearCombination_single, one_smul,
    dite_eq_left h', h'.choose_spec.unique h]

theorem flagHom_ι_of_notMem (h : x ∉ M.closure S) :
    flagHom M R S (ι R (Finsupp.single x 1)) = 0 := by
  classical
  rw [flagHom, ExteriorAlgebra.map_apply_ι, Finsupp.linearCombination_single, one_smul,
    dite_eq_right fun ⟨_, h'⟩ => h h'.mem_closure, map_zero]

/-- The image of a product of generators whose elements have the levels `f x`. -/
theorem flagHom_wedgeList {l : List α} {f : α → α} (hf : ∀ x ∈ l, IsLevel M S x (f x)) :
    flagHom M R S (wedgeList R l) = wedgeList R (l.map f) := by
  rw [map_wedgeList, wedgeList, List.map_map]
  exact congrArg _ (List.map_congr_left fun x hx => flagHom_ι R (hf x hx))

theorem flagHom_wedgeList_of_notMem {l : List α} (hx : x ∈ l) (h : x ∉ M.closure S) :
    flagHom M R S (wedgeList R l) = 0 := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx
  rw [wedgeList_append, wedgeList_cons, map_mul, map_mul, flagHom_ι_of_notMem R h, zero_mul,
    mul_zero]

/-- **The homomorphism of a flag respects the relations of the Orlik–Solomon algebra.** -/
theorem flagHom_exteriorBoundary [M.Loopless] (hS : S.Finite) {l : List α}
    (hC : M.IsCircuit {x | x ∈ l}) :
    flagHom M R S (exteriorBoundary R α (wedgeList R l)) = 0 := by
  classical
  by_cases hCS : {x | x ∈ l} ⊆ M.closure S
  · have hlev : ∀ x ∈ l, ∃ b, IsLevel M S x b := fun x hx => exists_isLevel hS (hCS hx)
    have : ∃ f : α → α, ∀ x ∈ l, IsLevel M S x (f x) :=
      ⟨fun x => if h : ∃ b, IsLevel M S x b then h.choose else x, fun x hx => by
        have h := hlev x hx
        dsimp only
        rw [dite_eq_left h]
        exact h.choose_spec⟩
    obtain ⟨f, hf⟩ := this
    have h1 : flagHom M R S (exteriorBoundary R α (wedgeList R l)) =
        exteriorBoundary R α (wedgeList R (l.map f)) := by
      rw [exteriorBoundary_wedgeList, exteriorBoundary_wedgeList, map_sum, List.length_map]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, List.eraseIdx_map, flagHom_wedgeList R fun x hx =>
        hf x (List.mem_of_mem_eraseIdx hx)]
    obtain ⟨x, hx, y, hy, hxy, b, hb, hb'⟩ :=
      exists_isLevel_of_isCircuit hS hC hCS
    rw [h1, wedgeList_eq_zero R (l := l.map f), map_zero]
    intro h
    exact hxy (List.inj_on_of_nodup_map h hx hy
      (((hf x hx).unique hb).trans ((hf y hy).unique hb').symm))
  · obtain ⟨x, hx, y, hy, hxy, hxS, hyS⟩ := exists_notMem_closure_of_isCircuit hC hCS
    rw [exteriorBoundary_wedgeList, map_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [map_zsmul]
    have hi' : i < l.length := Finset.mem_range.1 hi
    have hmem : ∀ z ∈ l, z ≠ l[i] → z ∈ l.eraseIdx i := fun z hz hne => by
      rw [List.mem_eraseIdx_iff_getElem]
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
      exact ⟨j, hj, fun h => hne (by subst h; rfl), rfl⟩
    by_cases h : x = l[i]
    · rw [flagHom_wedgeList_of_notMem R (hmem y hy fun h' => hxy (h.trans h'.symm)) hyS, smul_zero]
    · rw [flagHom_wedgeList_of_notMem R (hmem x hx h) hxS, smul_zero]

variable {R}

/-- The homomorphism of the flag of an independent set `S` fixes the product of the generators of
`S`. -/
theorem flagHom_wedgeList_sort {S : Finset α} (hS : M.Indep (S : Set α)) :
    flagHom M R S (wedgeList R S.sort) = wedgeList R S.sort := by
  rw [flagHom_wedgeList R (f := id) fun x hx => isLevel_self hS ((Finset.mem_sort _).1 hx),
    List.map_id]

/-- **The homomorphism of the flag of an nbc set `S` on the product for another set `T`**: it is
zero, or the product for a list of elements of `S` that does not contain all elements of `S`, or
the sum of the positions of the elements is greater for `T` than for `S`. -/
theorem flagHom_wedgeList_sort_ne [M.Finite] {S T : Finset α} (hS : IsNBC M (S : Set α))
    (hST : S ≠ T) :
    flagHom M R S (wedgeList R T.sort) = 0 ∨
      (∃ l : List α, l.length = T.card ∧ (∃ b ∈ S, b ∉ l) ∧
        flagHom M R S (wedgeList R T.sort) = wedgeList R l) ∨
      ∑ x ∈ S, groundPosition M x < ∑ x ∈ T, groundPosition M x := by
  classical
  have := hS.loopless
  by_cases hTS : ∀ x ∈ T, x ∈ M.closure S
  swap
  · push Not at hTS
    obtain ⟨x, hx, hxS⟩ := hTS
    exact .inl (flagHom_wedgeList_of_notMem R ((Finset.mem_sort _).2 hx) hxS)
  have hlev : ∀ x ∈ T, ∃ b, IsLevel M S x b := fun x hx =>
    exists_isLevel S.finite_toSet (hTS x hx)
  have : ∃ f : α → α, ∀ x ∈ T, IsLevel M S x (f x) :=
    ⟨fun x => if h : ∃ b, IsLevel M S x b then h.choose else x, fun x hx => by
      have h := hlev x hx
      dsimp only
      rw [dite_eq_left h]
      exact h.choose_spec⟩
  obtain ⟨f, hf⟩ := this
  have h1 := flagHom_wedgeList (M := M) R (S := S) (l := T.sort) (f := f) fun x hx =>
    hf x ((Finset.mem_sort _).1 hx)
  by_cases hinj : InjOn f T
  swap
  · refine .inl (h1.trans (wedgeList_eq_zero R fun h => hinj fun x hx y hy hxy => ?_))
    exact List.inj_on_of_nodup_map h ((Finset.mem_sort _).2 hx) ((Finset.mem_sort _).2 hy) hxy
  by_cases hT : T.image f = S
  · exact .inr (.inr ((eq_or_sum_groundPosition_lt hS hf hinj hT).resolve_left hST))
  · refine .inr (.inl ⟨_, by rw [List.length_map, Finset.length_sort], ?_, h1⟩)
    have hsub : T.image f ⊆ S := by
      intro b hb
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
      exact Finset.mem_coe.1 (hf x hx).1
    obtain ⟨b, hb, hb'⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hT⟩)
    refine ⟨b, hb, fun h => hb' ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
    exact Finset.mem_image_of_mem f ((Finset.mem_sort _).1 hx)

end OrlikSolomon

end TopComb
