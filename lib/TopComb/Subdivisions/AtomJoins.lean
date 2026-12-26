module

public import TopComb.Nerve.GaloisCollapse
public import TopComb.Nerve.UpperFiber
public import TopComb.Nerve.OrderComplex
public import TopComb.Examples.OrderComplexSpheres
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Intervals of lattices and joins of atoms

Let `x < y` be elements of a locally finite lattice and let `covers x y` be the set of the elements
`a ≤ y` that cover `x`, the atoms of the interval between `x` and `y`.

* `mu_eq_sum_covers`: the value `μ(x, y)` of the Möbius function is the sum of `(-1) ^ |σ|` over all
  sets `σ` of atoms whose join is `y`. This is a case of the crosscut theorem of Rota.
* `contractibleSpace_Ioo`: if the join of all atoms is not `y`, the order complex of the open
  interval is contractible, and `mu_eq_zero`: `μ(x, y) = 0`.
* If the join of all atoms is `y` and no atom is below the join of `x` and other atoms
  (`IndependentCovers`), then the order complex of the open interval is homotopy equivalent to the
  boundary of a simplex whose vertices are the atoms: `nonempty_homotopyEquiv_sphere_Ioo`. For `k`
  atoms this is a sphere of dimension `k - 2`, and `mu_eq_neg_one_pow`: `μ(x, y) = (-1) ^ k`.

## References

* A. Björner, M. Wachs, *Shellable nonpure complexes and posets. II*.
* G.-C. Rota, *On the foundations of combinatorial theory I. Theory of Möbius functions*.
-/

@[expose] public section

open Finset IncidenceAlgebra TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb.Subdivisions

variable {L : Type*} [Lattice L] [LocallyFiniteOrder L] {x y z a : L} {σ τ : Finset L}

open scoped Classical in
/-- The elements `a ≤ y` that cover `x`. -/
noncomputable def covers (x y : L) : Finset L := (Finset.Icc x y).filter (x ⋖ ·)

theorem mem_covers : a ∈ covers x y ↔ x ⋖ a ∧ a ≤ y := by
  simp only [covers, mem_filter, Finset.mem_Icc]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.le, h.2⟩, h.1⟩⟩

theorem covers_nonempty (h : x < y) : (covers x y).Nonempty := by
  obtain ⟨a, ha, hay⟩ := exists_covBy_le_of_lt h
  exact ⟨a, mem_covers.2 ⟨ha, hay⟩⟩

/-- The join of `x` and the elements of a finite set. -/
noncomputable def joinOver (x : L) (σ : Finset L) : L :=
  open scoped Classical in (insert x σ).sup' (insert_nonempty x σ) id

omit [LocallyFiniteOrder L] in
theorem joinOver_le_iff : joinOver x σ ≤ z ↔ x ≤ z ∧ ∀ a ∈ σ, a ≤ z := by
  classical
  simp only [joinOver, sup'_le_iff, id_eq, forall_mem_insert]

omit [LocallyFiniteOrder L] in
theorem le_joinOver : x ≤ joinOver x σ := (joinOver_le_iff.1 le_rfl).1

omit [LocallyFiniteOrder L] in
theorem le_joinOver_of_mem (h : a ∈ σ) : a ≤ joinOver x σ := (joinOver_le_iff.1 le_rfl).2 a h

omit [LocallyFiniteOrder L] in
theorem joinOver_mono (h : σ ⊆ τ) : joinOver x σ ≤ joinOver x τ :=
  joinOver_le_iff.2 ⟨le_joinOver, fun _ ha => le_joinOver_of_mem (h ha)⟩

theorem joinOver_le (hxy : x ≤ y) (h : σ ⊆ covers x y) : joinOver x σ ≤ y :=
  joinOver_le_iff.2 ⟨hxy, fun _ ha => (mem_covers.1 (h ha)).2⟩

/-! ### The Möbius function -/

/-- **The Möbius function through joins of atoms**: `μ(x, y)` is the sum of the signs `(-1) ^ |σ|`
over the sets `σ` of atoms with the join `y`. -/
theorem mu_eq_sum_covers [DecidableEq L] (h : x ≤ y) :
    mu ℤ x y = ∑ σ ∈ (covers x y).powerset with joinOver x σ = y, (-1 : ℤ) ^ #σ := by
  -- the sums over the lower intervals
  have key (y : L) (h : x ≤ y) : ∑ z ∈ Icc x y, ∑ σ ∈ (covers x z).powerset with joinOver x σ = z,
      (-1 : ℤ) ^ #σ = if x = y then 1 else 0 := by
    have h1 : ∑ z ∈ Icc x y, ∑ σ ∈ (covers x z).powerset with joinOver x σ = z, (-1 : ℤ) ^ #σ =
        ∑ σ ∈ (covers x y).powerset, (-1 : ℤ) ^ #σ := by
      rw [← sum_fiberwise_of_maps_to (s := (covers x y).powerset) (t := Icc x y) (g := joinOver x)
        fun σ hσ => Finset.mem_Icc.2 ⟨le_joinOver, joinOver_le h (mem_powerset.1 hσ)⟩]
      refine sum_congr rfl fun z hz => sum_congr ?_ fun _ _ => rfl
      ext σ
      simp only [mem_filter, mem_powerset]
      refine and_congr_left fun hσ => ⟨fun h' a ha => ?_, fun h' a ha => ?_⟩
      · exact mem_covers.2 ⟨(mem_covers.1 (h' ha)).1,
          (mem_covers.1 (h' ha)).2.trans (Finset.mem_Icc.1 hz).2⟩
      · exact mem_covers.2 ⟨(mem_covers.1 (h' ha)).1, (le_joinOver_of_mem ha).trans hσ.le⟩
    rw [h1, sum_powerset_neg_one_pow_card]
    refine if_congr ⟨fun h' => ?_, ?_⟩ rfl rfl
    · by_contra hne
      exact (covers_nonempty (h.lt_of_ne hne)).ne_empty h'
    · rintro rfl
      exact eq_empty_of_forall_notMem fun a ha => (mem_covers.1 ha).1.lt.not_ge (mem_covers.1 ha).2
  induction hn : #(Icc x y) using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    have h1 := (key y h).trans (sum_Icc_mu_right (𝕜 := ℤ) x y).symm
    rw [← insert_right_Ico h, sum_insert right_notMem_Ico, sum_insert right_notMem_Ico] at h1
    have h2 : ∑ z ∈ Ico x y, ∑ σ ∈ (covers x z).powerset with joinOver x σ = z, (-1 : ℤ) ^ #σ =
        ∑ z ∈ Ico x y, mu ℤ x z := by
      refine sum_congr rfl fun z hz => (ih _ ?_ (Finset.mem_Ico.1 hz).1 rfl).symm
      rw [← hn]
      refine card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨y, Finset.mem_Icc.2 ⟨h, le_rfl⟩, ?_⟩)
      · exact Icc_subset_Icc_right (Finset.mem_Ico.1 hz).2.le
      · exact fun h' => (Finset.mem_Ico.1 hz).2.not_ge (Finset.mem_Icc.1 h').2
    rw [h2] at h1
    exact (add_right_cancel h1).symm

theorem mu_eq_zero [DecidableEq L] (h : x ≤ y) (hy : joinOver x (covers x y) ≠ y) : mu ℤ x y = 0 := by
  rw [mu_eq_sum_covers h, filter_eq_empty_iff.2 fun σ hσ hj => hy
      (le_antisymm (joinOver_le h subset_rfl)
    (hj.ge.trans (joinOver_mono (mem_powerset.1 hσ)))), sum_empty]

/-- The atoms of an interval are independent if no atom is below the join of `x` and other atoms. -/
def IndependentCovers (x y : L) : Prop :=
  ∀ σ ⊆ covers x y, ∀ a ∈ covers x y, a ≤ joinOver x σ → a ∈ σ

theorem IndependentCovers.eq_covers (h : IndependentCovers x y) (hσ : σ ⊆ covers x y)
    (hy : joinOver x σ = y) : σ = covers x y :=
  hσ.antisymm fun a ha => h σ hσ a ha ((mem_covers.1 ha).2.trans hy.ge)

theorem mu_eq_neg_one_pow [DecidableEq L] (h : x ≤ y) (hi : IndependentCovers x y)
    (hy : joinOver x (covers x y) = y) : mu ℤ x y = (-1) ^ #(covers x y) := by
  rw [mu_eq_sum_covers h]
  have h1 : ((covers x y).powerset.filter fun σ => joinOver x σ = y) = {covers x y} := by
    ext σ
    simp only [mem_filter, mem_powerset, mem_singleton]
    exact ⟨fun h => hi.eq_covers h.1 h.2, by rintro rfl; exact ⟨subset_rfl, hy⟩⟩
  rw [h1, sum_singleton]

/-! ### The order complex of the open interval -/

instance : Finite (Set.Ioo x y) := (Set.finite_Ioo x y).to_subtype

/-- **If the atoms of an interval do not have the join `y`, the open interval is contractible.** -/
theorem contractibleSpace_Ioo (h : x < y) (hy : joinOver x (covers x y) ≠ y) :
    ContractibleSpace (orderComplex (Set.Ioo x y)).Realization := by
  classical
  have hjoin (z : L) (hz : x < z) : x < joinOver x (covers x z) := by
    obtain ⟨a, ha⟩ := covers_nonempty hz
    exact (mem_covers.1 ha).1.lt.trans_le (le_joinOver_of_mem ha)
  let f : Set.Ioo x y →o Set.Ioo x y :=
    { toFun := fun z => ⟨joinOver x (covers x z.1), hjoin _ z.2.1,
        (joinOver_le z.2.1.le subset_rfl).trans_lt z.2.2⟩
      monotone' := fun z z' hz => joinOver_mono fun a ha =>
        mem_covers.2 ⟨(mem_covers.1 ha).1, (mem_covers.1 ha).2.trans hz⟩ }
  refine Nerve.contractibleSpace_realization_orderComplex_of_zigzag' OrderHom.id f
    ⟨joinOver x (covers x y), hjoin y h, (joinOver_le h.le subset_rfl).lt_of_ne hy⟩ le_rfl
    (fun z => ?_) fun z => ?_
  · exact joinOver_le (y := z.1) z.2.1.le subset_rfl
  · exact joinOver_mono fun a ha =>
      mem_covers.2 ⟨(mem_covers.1 ha).1, (mem_covers.1 ha).2.trans z.2.2.le⟩

/-- **If the atoms are independent and have the join `y`, the open interval is a sphere** of
dimension `n` up to homotopy, for `n + 2` atoms. -/
theorem nonempty_homotopyEquiv_sphere_Ioo (h : x < y) (hi : IndependentCovers x y)
    (hy : joinOver x (covers x y) = y) {n : ℕ} (hn : #(covers x y) = n + 2) :
    Nonempty ((orderComplex (Set.Ioo x y)).Realization ≃ₕ Examples.Sphere n) := by
  classical
  let e : covers x y ≃ Fin (n + 2) := Finset.equivFinOfCardEq hn
  -- the atoms that belong to a set of indices, and the atoms below an element
  let A (S : Finset (Fin (n + 2))) : Finset L := S.map (e.symm.toEmbedding.trans (.subtype _))
  have hAmem (S : Finset (Fin (n + 2))) (i : Fin (n + 2)) : (e.symm i : L) ∈ A S ↔ i ∈ S := by
    simp only [A, mem_map, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      Function.Embedding.subtype_apply]
    exact ⟨fun ⟨j, hj, hji⟩ => e.symm.injective (Subtype.ext hji) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
  have hAsub (S : Finset (Fin (n + 2))) : A S ⊆ covers x y := fun a ha => by
    obtain ⟨i, -, rfl⟩ := mem_map.1 ha
    exact (e.symm i).2
  let u (S : ProperSubset (n + 2)) : Set.Ioo x y := ⟨joinOver x (A S.1), by
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 S.2.1
    exact (mem_covers.1 (e.symm i).2).1.lt.trans_le (le_joinOver_of_mem ((hAmem S.1 i).2 hi)), by
    refine (joinOver_le h.le (hAsub _)).lt_of_ne fun h' => S.2.2
        (Finset.eq_univ_iff_forall.2 fun i => ?_)
    rw [← hAmem S.1 i, hi.eq_covers (hAsub _) h']
    exact (e.symm i).2⟩
  let l (z : Set.Ioo x y) : ProperSubset (n + 2) :=
    ⟨Finset.univ.filter fun i => (e.symm i : L) ≤ z.1, by
      obtain ⟨a, ha⟩ := covers_nonempty z.2.1
      have ha' : a ∈ covers x y := mem_covers.2 ⟨(mem_covers.1 ha).1,
        (mem_covers.1 ha).2.trans z.2.2.le⟩
      refine Finset.nonempty_iff_ne_empty.1 ⟨e ⟨a, ha'⟩, ?_⟩
      simpa using (mem_covers.1 ha).2, fun h' => by
      refine z.2.2.not_ge (hy.ge.trans (joinOver_le_iff.2 ⟨z.2.1.le, fun a ha => ?_⟩))
      have := Finset.eq_univ_iff_forall.1 h' (e ⟨a, ha⟩)
      simpa using this⟩
  have hgc (S : ProperSubset (n + 2)) (z : Set.Ioo x y) : u S ≤ z ↔ S ≤ l z := by
    change joinOver x (A S.1) ≤ z.1 ↔ S.1 ⊆ Finset.univ.filter fun i => (e.symm i : L) ≤ z.1
    rw [joinOver_le_iff, and_iff_right z.2.1.le]
    constructor
    · intro H i hi
      simpa using H _ ((hAmem _ i).2 hi)
    · intro H a ha
      obtain ⟨i, hi, rfl⟩ := mem_map.1 ha
      simpa using H hi
  have hlu (S : ProperSubset (n + 2)) : l (u S) = S := by
    refine Subtype.ext (Finset.ext fun i => ?_)
    change i ∈ Finset.univ.filter (fun i => (e.symm i : L) ≤ joinOver x (A S.1)) ↔ _
    rw [mem_filter, and_iff_right (mem_univ i), ← hAmem S.1 i]
    exact ⟨hi _ (hAsub _) _ (e.symm i).2, le_joinOver_of_mem⟩
  -- a Galois insertion of the dual posets
  let l' : (Set.Ioo x y)ᵒᵈ → (ProperSubset (n + 2))ᵒᵈ := fun z => OrderDual.toDual
      (l (OrderDual.ofDual z))
  let u' : (ProperSubset (n + 2))ᵒᵈ → (Set.Ioo x y)ᵒᵈ := fun S => OrderDual.toDual
      (u (OrderDual.ofDual S))
  have gc : GaloisConnection l' u' := fun z S => (hgc (OrderDual.ofDual S) (OrderDual.ofDual z)).symm
  have gi : GaloisInsertion l' u' := gc.toGaloisInsertion fun S =>
    (congrArg OrderDual.toDual (hlu (OrderDual.ofDual S))).ge
  obtain ⟨E, -⟩ := Nerve.exists_homotopyEquiv_orderComplexMap_of_galoisInsertion gi
  obtain ⟨s⟩ := nonempty_homeomorph_orderComplex_properSubset n
  exact ⟨(Nerve.orderComplexDualHomeomorph (Set.Ioo x y)).toHomotopyEquiv.trans (E.symm.trans
    ((Nerve.orderComplexDualHomeomorph (ProperSubset (n + 2))).symm.trans s).toHomotopyEquiv)⟩

end TopComb.Subdivisions
