module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TopComb.DoublyCohenMacaulay.Basic
public import TopComb.Rigidity.LowerBound

/-!
# Decompositions of doubly Cohen–Macaulay complexes into minimal cycles

* `TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.exists_decomposition`: a finite doubly
  Cohen–Macaulay complex is a union of minimal cycles `S_1, …, S_m` such that each `S_i` with
  `i > 1` has a facet in common with an earlier one; each of them can be taken to be the first.
* `TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.exists_minimalCycle_mvPolynomial`: such a
  complex is spanned by one minimal cycle whose coefficients are linear forms in variables
  `x_0, x_1, …`.
* `TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.exists_nowhere_zero_flow`: a finite complex
  that is doubly Cohen–Macaulay over `ℚ` has a nowhere zero flow: an integral cycle whose
  coefficients at all facets are different from zero.
* `TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.genericallyRigid`: **the graph of a doubly
  Cohen–Macaulay complex** of dimension `n ≥ 2` is generically `(n + 1)`-rigid.

## References

* E. Nevo, *Rigidity and the lower bound theorem for doubly Cohen–Macaulay complexes*,
  arXiv:math/0505334.
* A. Fogelsanger, *The generic rigidity of minimal cycles*, Ph.D. thesis, Cornell University, 1988.
-/

@[expose] public section

open Finset Finsupp TauCeti TauCeti.PreAbstractSimplicialComplex PreAbstractSimplicialComplex
  TopComb.SetChain TopComb.Rigidity

namespace TopComb.DoublyCohenMacaulay

/-! ### Enumerations -/

/-- If all elements of a finite set are joined to `i₀` by a relation, there is an enumeration of the
set that begins with `i₀` in which each further element is related to an earlier one. -/
theorem exists_enumeration {I : Type*} [Finite I] {r : I → I → Prop} (i₀ : I)
    (h : ∀ i, Relation.ReflTransGen r i₀ i) :
    ∃ e : Fin (Nat.card I) ≃ I, (∀ i, i.val = 0 → e i = i₀) ∧
      ∀ i, 0 < i.val → ∃ j < i, r (e j) (e i) := by
  classical
  have key : ∀ k : ℕ, k + 1 ≤ Nat.card I → ∃ f : Fin (k + 1) → I, Function.Injective f ∧
      (∀ i, i.val = 0 → f i = i₀) ∧ ∀ i, 0 < i.val → ∃ j < i, r (f j) (f i) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨fun _ => i₀, fun i j _ => Subsingleton.elim (α := Fin 1) i j, fun _ _ => rfl,
        fun i hi => absurd i.2 (by omega)⟩
    | succ k ih =>
      intro hk
      obtain ⟨f, hf, hf0, hfr⟩ := ih (by omega)
      obtain ⟨b, hb, a, ⟨j, rfl⟩, hab⟩ : ∃ b, b ∉ Set.range f ∧ ∃ a ∈ Set.range f, r a b := by
        by_contra hcon
        push Not at hcon
        have hall : ∀ i, i ∈ Set.range f := fun i => by
          induction h i with
          | refl => exact ⟨0, hf0 0 rfl⟩
          | tail _ hxy ih => exact by_contra fun hy => hcon _ hy _ ih hxy
        have := Nat.card_le_card_of_surjective f hall
        rw [Nat.card_fin] at this
        omega
      refine ⟨Fin.snoc f b, Fin.snoc_injective_iff.mpr ⟨hf, hb⟩, fun i hi => ?_, fun i hi => ?_⟩
      · have : i = Fin.castSucc (0 : Fin (k + 1)) := Fin.ext hi
        rw [this, Fin.snoc_castSucc]
        exact hf0 0 rfl
      · induction i using Fin.lastCases with
        | last =>
          refine ⟨Fin.castSucc j, Fin.castSucc_lt_last j, ?_⟩
          rwa [Fin.snoc_castSucc, Fin.snoc_last]
        | cast i =>
          obtain ⟨l, hl, hrl⟩ := hfr i hi
          refine ⟨Fin.castSucc l, Fin.castSucc_lt_castSucc_iff.mpr hl, ?_⟩
          rwa [Fin.snoc_castSucc, Fin.snoc_castSucc]
  have hpos : 0 < Nat.card I := Nat.card_pos_iff.mpr ⟨⟨i₀⟩, inferInstance⟩
  obtain ⟨k, hk⟩ : ∃ k, Nat.card I = k + 1 := ⟨Nat.card I - 1, by omega⟩
  rw [hk]
  obtain ⟨f, hf, hf0, hfr⟩ := key k hk.ge
  have hbij : Function.Bijective f :=
    (Nat.bijective_iff_injective_and_card f).mpr ⟨hf, by rw [hk, Nat.card_fin]⟩
  exact ⟨Equiv.ofBijective f hbij, hf0, hfr⟩

/-! ### The decomposition -/

variable {ι R : Type*} [LinearOrder ι] [CommRing R] {K : PreAbstractSimplicialComplex ι} {n : ℕ}

/-- Each facet of a doubly Cohen–Macaulay complex has a common face of codimension one with a
further facet. -/
theorem IsDoublyCohenMacaulay.exists_adjacent_facet [Nontrivial R]
    (hK : IsDoublyCohenMacaulay R K n) {A : Finset ι} (hA : A ∈ K) (hAc : A.card = n + 1) :
    ∃ B ∈ K, B.card = n + 1 ∧ A ≠ B ∧ n ≤ (A ∩ B).card := by
  obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < A.card)
  obtain ⟨B, hB, hAB, hvB, hBc⟩ := hK.exists_facet_superset (singleton_mem_of_mem hA hv)
    (augFaces_down A (.inr hA) _ (erase_subset v A)) (notMem_erase v A)
  refine ⟨B, hB, hBc, fun h => hvB (h ▸ hv), ?_⟩
  have := card_le_card (subset_inter (erase_subset v A) hAB)
  rwa [card_erase_of_mem hv, hAc, Nat.add_sub_cancel] at this

/-- **The decomposition of a doubly Cohen–Macaulay complex** (E. Nevo, *Rigidity and the lower bound
theorem for doubly Cohen–Macaulay complexes*, Theorem 3.4, arXiv:math/0505334). A finite complex `K`
that is doubly Cohen–Macaulay of dimension `n` is the union of the complexes `S_i` that are spanned
by minimal cycles `z_0, …, z_{m-1}` on faces of dimension `n`, such that each `S_i` with `i > 0` has
a face of dimension `n` in common with some `S_j`, `j < i`. Moreover, for each `i₀` the cycles can
be reordered with this property such that `z_{i₀}` is the first. -/
theorem IsDoublyCohenMacaulay.exists_decomposition [Nontrivial R] (hfin : K.faces.Finite)
    (hK : IsDoublyCohenMacaulay R K n) :
    ∃ (m : ℕ) (z : Fin m → Finset ι →₀ R), 0 < m ∧ (∀ i, IsMinimalCycleChain R (n + 1) (z i)) ∧
      (∀ s, s ∈ K ↔ s.Nonempty ∧ ∃ i, ∃ t ∈ (z i).support, s ⊆ t) ∧
      (∀ i, 0 < i.val → ∃ j < i, ∃ t ∈ (z j).support, t ∈ (z i).support) ∧
      ∀ i₀, ∃ σ : Equiv.Perm (Fin m), (∀ i, i.val = 0 → σ i = i₀) ∧
        ∀ i, 0 < i.val → ∃ j < i, ∃ t ∈ (z (σ j)).support, t ∈ (z (σ i)).support := by
  classical
  -- the pairs of facets with a common face of codimension one
  let I := {p : Finset ι × Finset ι // (p.1 ∈ K ∧ p.2 ∈ K) ∧ p.1.card = n + 1 ∧
    p.2.card = n + 1 ∧ p.1 ≠ p.2 ∧ n ≤ (p.1 ∩ p.2).card}
  have : Finite I := ((hfin.prod hfin).subset fun p hp => hp.1 :
    {p : Finset ι × Finset ι | (p.1 ∈ K ∧ p.2 ∈ K) ∧ p.1.card = n + 1 ∧
      p.2.card = n + 1 ∧ p.1 ≠ p.2 ∧ n ≤ (p.1 ∩ p.2).card}.Finite)
  choose z hz hzK hz1 hz2 using fun i : I =>
    hK.exists_cycle_of_facets i.2.1.1 i.2.1.2 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2
  let r : I → I → Prop := fun i j => ∃ t ∈ (z i).support, t ∈ (z j).support
  have hpair : ∀ A ∈ K, A.card = n + 1 → ∃ i, A ∈ (z i).support := fun A hA hAc => by
    obtain ⟨B, hB, hBc, hne, h⟩ := hK.exists_adjacent_facet hA hAc
    exact ⟨⟨(A, B), ⟨hA, hB⟩, hAc, hBc, hne, h⟩, hz1 _⟩
  have hconn : ∀ {A B : Finset ι}, Relation.ReflTransGen (FacetAdjacent K n) A B →
      ∀ i j, A ∈ (z i).support → B ∈ (z j).support → Relation.ReflTransGen r i j := by
    intro A B h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun i j h1 h2 => .single ⟨B, h1, h2⟩
    | @head A C hAC _ ih =>
      intro i j h1 h2
      by_cases hne : A = C
      · exact ih i j (hne ▸ h1) h2
      · let k : I := ⟨(A, C), ⟨hAC.1, hAC.2.1⟩, hAC.2.2.1, hAC.2.2.2.1, hne, hAC.2.2.2.2⟩
        exact .head (b := k) ⟨A, h1, hz1 k⟩ (ih k j (hz2 k) h2)
  have hall : ∀ i j, Relation.ReflTransGen r i j := fun i j => by
    refine hconn (hK.isCohenMacaulay.facet_reachable hK.isPure (hzK i _ (hz1 i)) (hzK j _ (hz1 j))
      ?_ ?_) i j (hz1 i) (hz1 j)
    · exact (hz i).card_eq _ (hz1 i)
    · exact (hz j).card_eq _ (hz1 j)
  obtain ⟨A, hA, hAc⟩ := hK.exists_facet
  obtain ⟨i₁, -⟩ := hpair A hA hAc
  obtain ⟨e, -, he⟩ := exists_enumeration i₁ (hall i₁)
  refine ⟨Nat.card I, fun i => z (e i), Nat.card_pos_iff.mpr ⟨⟨i₁⟩, inferInstance⟩,
    fun i => hz _, fun s => ⟨fun hs => ⟨(K.isRelLowerSet_faces hs).1, ?_⟩, ?_⟩, he, fun i₀ => ?_⟩
  · obtain ⟨t, ht, hst, hc⟩ := isPure_iff.mp hK.isPure s hs
    obtain ⟨i, hi⟩ := hpair t ht hc
    exact ⟨e.symm i, t, by simpa only [Equiv.apply_symm_apply] using hi, hst⟩
  · rintro ⟨hs, i, t, ht, hst⟩
    exact (K.isRelLowerSet_faces (hzK _ t ht)).2 hst hs
  · obtain ⟨e', he0, he'⟩ := exists_enumeration (e i₀) (hall (e i₀))
    refine ⟨e'.trans e.symm, fun i hi => ?_, fun i hi => ?_⟩
    · rw [Equiv.trans_apply, he0 i hi, Equiv.symm_apply_apply]
    · simpa only [Equiv.trans_apply, Equiv.apply_symm_apply] using he' i hi

/-! ### Complexes that are spanned by a minimal cycle -/

/-- The complex `K` is a **minimal cycle complex** of dimension `n` over `R` (A. Fogelsanger): its
faces are the nonempty subsets of the sets in the support of a minimal cycle `c` on sets with
`n + 1` elements. -/
def IsSpannedBy (K : PreAbstractSimplicialComplex ι) (n : ℕ) (c : Finset ι →₀ R) : Prop :=
  IsMinimalCycleChain R (n + 1) c ∧ ∀ s, s ∈ K ↔ s.Nonempty ∧ ∃ t ∈ c.support, s ⊆ t

/-- **Fogelsanger's theorem for complexes** (A. Fogelsanger, *The generic rigidity of minimal
cycles* (1988); Theorem 2.2 in E. Nevo, arXiv:math/0505334). The graph of a minimal cycle complex of
dimension `n ≥ 2` with coefficients in a commutative ring is generically `(n + 1)`-rigid over every
infinite field. -/
theorem IsSpannedBy.genericallyRigid (k : Type*) [Field k] [Infinite k] (hn : 2 ≤ n)
    {c : Finset ι →₀ R} (hc : IsSpannedBy K n c) :
    GenericallyRigid k (n + 1) (K.oneSkeleton.induce (Rigidity.vertices K)) := by
  have hV : vertexSet (c.support : Set (Finset ι)) = Rigidity.vertices K := by
    ext v
    refine ⟨fun ⟨s, hs, hv⟩ => (hc.2 _).mpr ⟨singleton_nonempty v, s, hs,
      singleton_subset_iff.mpr hv⟩, fun hv => ?_⟩
    obtain ⟨-, t, ht, hvt⟩ := (hc.2 {v}).mp hv
    exact ⟨t, ht, singleton_subset_iff.mp hvt⟩
  refine (hc.1.genericallyRigid (K := k) (by omega)).of_equiv
    (Equiv.subtypeEquivRight fun v => Set.ext_iff.mp hV v) ?_
  rintro ⟨u, hu⟩ ⟨v, hv⟩ ⟨huv, s, hs, hus, hvs⟩
  exact oneSkeleton_adj.mpr ⟨huv, (hc.2 _).mpr ⟨insert_nonempty _ _, s, hs,
    insert_subset hus (singleton_subset_iff.mpr hvs)⟩⟩

omit [LinearOrder ι] in
theorem eq_filter_of_isSubchain {c z : Finset ι →₀ R} (h : IsSubchain z c)
    [DecidablePred fun s => z s ≠ 0] : z = c.filter fun s => z s ≠ 0 := by
  ext s
  rw [Finsupp.filter_apply]
  split_ifs with hs
  · exact h s hs
  · exact not_not.mp hs

/-- The coefficient of `x_i` in a linear form is its value at the unit vector. -/
theorem eval_sum_X_mul_C {m : ℕ} (a : Fin m → R) (i : Fin m) :
    MvPolynomial.eval (fun k => if k = i.val then 1 else 0)
      (∑ j : Fin m, MvPolynomial.X (R := R) (j : ℕ) * MvPolynomial.C (a j)) = a i := by
  rw [map_sum, Finset.sum_eq_single i]
  · rw [map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, ite_eq_left rfl, one_mul]
  · intro j _ hji
    rw [map_mul, MvPolynomial.eval_X, ite_eq_right fun h => hji (Fin.ext h), zero_mul]
  · exact fun h => absurd (mem_univ i) h

/-- **Doubly Cohen–Macaulay complexes are minimal cycle complexes** (E. Nevo, *Rigidity and the
lower bound theorem for doubly Cohen–Macaulay complexes*, Corollary 3.5, arXiv:math/0505334). A
finite complex `K` that is doubly Cohen–Macaulay over `R` is spanned by a minimal cycle whose
coefficients are linear forms with coefficients in `R` in the variables `x_0, x_1, …`. -/
theorem IsDoublyCohenMacaulay.exists_minimalCycle_mvPolynomial [Nontrivial R]
    (hfin : K.faces.Finite) (hK : IsDoublyCohenMacaulay R K n) :
    ∃ c : Finset ι →₀ MvPolynomial ℕ R, (∀ s, (c s).IsHomogeneous 1) ∧ IsSpannedBy K n c := by
  classical
  obtain ⟨m, z, hm, hz, hzK, hzz, -⟩ := hK.exists_decomposition hfin
  let L : (Fin m → Finset ι →₀ R) → Finset ι →₀ MvPolynomial ℕ R := fun y =>
    ∑ i : Fin m, MvPolynomial.X (R := R) (i : ℕ) •
      mapCoeff (MvPolynomial.C : R →+* MvPolynomial ℕ R) (y i)
  have hL : ∀ (y : Fin m → Finset ι →₀ R) s,
      L y s = ∑ i : Fin m, MvPolynomial.X (i : ℕ) * MvPolynomial.C (y i s) :=
    fun y s => by
      rw [Finsupp.finsetSum_apply]
      exact sum_congr rfl fun i _ => by rw [Finsupp.smul_apply, smul_eq_mul]; rfl
  have hcoeff : ∀ (y : Fin m → Finset ι →₀ R) s i,
      MvPolynomial.eval (fun k => if k = i.val then 1 else 0) (L y s) = y i s :=
    fun y s i => by rw [hL, eval_sum_X_mul_C]
  have hbd : ∀ y : Fin m → Finset ι →₀ R,
      bd (MvPolynomial ℕ R) (L y) = L fun i => bd R (y i) := fun y => by
    rw [map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul, mapCoeff_bd]
  have hL0 : ∀ y : Fin m → Finset ι →₀ R, L y = 0 → ∀ i, y i = 0 := fun y h i => by
    ext s
    rw [← hcoeff, h, Finsupp.zero_apply, map_zero, Finsupp.zero_apply]
  have hsupp : ∀ s, s ∈ (L z).support ↔ ∃ i, s ∈ (z i).support := fun s => by
    simp only [Finsupp.mem_support_iff]
    constructor
    · intro h
      by_contra hcon
      push Not at hcon
      exact h (by rw [hL]; exact sum_eq_zero fun i _ => by rw [hcon i, map_zero, mul_zero])
    · rintro ⟨i, hi⟩ h
      exact hi (by rw [← hcoeff, h, map_zero])
  refine ⟨L z, fun s => ?_, ⟨?_, fun s hs => ?_, ?_, fun y hy hby hy0 => ?_⟩, fun s => ?_⟩
  · rw [hL]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
    exact (MvPolynomial.isHomogeneous_X R (i : ℕ)).mul (MvPolynomial.isHomogeneous_C _ _)
  · exact fun h => (hz ⟨0, hm⟩).ne_zero (hL0 z h _)
  · obtain ⟨i, hi⟩ := (hsupp s).mp hs
    exact (hz i).card_eq s hi
  · rw [hbd, show (fun i => bd R (z i)) = fun _ => 0 from funext fun i => (hz i).bd_eq_zero]
    ext1 s
    rw [hL]
    simp
  · -- a subchain that is a cycle contains all or no sets of each `z i`
    let P : Finset ι → Prop := fun s => y s ≠ 0
    have hyP : y = L fun i => (z i).filter P := by
      refine (eq_filter_of_isSubchain hy).trans ?_
      ext1 s
      rw [Finsupp.filter_apply, hL, hL]
      by_cases hs : y s ≠ 0
      · rw [ite_eq_left hs]
        exact sum_congr rfl fun i _ => by rw [Finsupp.filter_apply_pos P _ hs]
      · rw [ite_eq_right hs]
        exact (sum_eq_zero fun i _ => by
          rw [Finsupp.filter_apply_neg P _ hs, map_zero, mul_zero]).symm
    have hcyc : ∀ i, bd R ((z i).filter P) = 0 := hL0 _ (by rw [← hbd, ← hyP, hby])
    have hor : ∀ i s, s ∈ (z i).support → P s → ∀ t ∈ (z i).support, P t := by
      intro i s hs hPs t ht
      have h1 := (hz i).eq_of_subchain _ (isSubchain_filter _ P) (hcyc i) fun h0 => by
        have := DFunLike.congr_fun h0 s
        rw [Finsupp.filter_apply_pos _ _ hPs] at this
        exact Finsupp.mem_support_iff.mp hs this
      exact (Finsupp.filter_eq_self_iff _ _).mp h1 t (Finsupp.mem_support_iff.mp ht)
    -- hence it contains all sets of the first cycle and of all further ones, or none
    have hfirst : ∀ i : Fin m, ∀ s ∈ (z i).support,
        (P s ↔ ∀ t ∈ (z ⟨0, hm⟩).support, P t) := by
      intro i
      induction hi : i.val using Nat.strong_induction_on generalizing i with | _ k ih => ?_
      intro s hs
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · obtain rfl : i = ⟨0, hm⟩ := Fin.ext (hi.trans h0)
        exact ⟨fun h => hor _ s hs h, fun h => h s hs⟩
      · obtain ⟨j, hj, t, htj, hti⟩ := hzz i (hi ▸ h0)
        rw [← ih j (hi ▸ hj) j rfl t htj]
        exact ⟨fun h => hor i s hs h t hti, fun h => hor i t hti h s hs⟩
    obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.mpr hy0
    obtain ⟨i, hi⟩ := (hsupp s).mp (hy.support_subset hs)
    have hall := (hfirst i s hi).mp (Finsupp.mem_support_iff.mp hs)
    ext1 t
    by_cases ht : t ∈ (L z).support
    · obtain ⟨j, hj⟩ := (hsupp t).mp ht
      exact hy t ((hfirst j t hj).mpr hall)
    · rw [Finsupp.notMem_support_iff.mp ht,
        Finsupp.notMem_support_iff.mp fun h => ht (hy.support_subset h)]
  · rw [hzK]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨i, t, ht, hst⟩
      exact ⟨t, (hsupp t).mpr ⟨i, ht⟩, hst⟩
    · rintro ⟨t, ht, hst⟩
      obtain ⟨i, hi⟩ := (hsupp t).mp ht
      exact ⟨i, t, hi, hst⟩

/-- **The graphs of doubly Cohen–Macaulay complexes** (E. Nevo, *Rigidity and the lower bound
theorem for doubly Cohen–Macaulay complexes*, Theorem 1.3, arXiv:math/0505334). If the finite
complex `K` is doubly Cohen–Macaulay of dimension `n ≥ 2` over some nontrivial ring, for instance
over a field, then its graph is generically `(n + 1)`-rigid over every infinite field. -/
theorem IsDoublyCohenMacaulay.genericallyRigid [Nontrivial R] (k : Type*) [Field k] [Infinite k]
    (hn : 2 ≤ n) (hfin : K.faces.Finite) (hK : IsDoublyCohenMacaulay R K n) :
    GenericallyRigid k (n + 1) (K.oneSkeleton.induce (Rigidity.vertices K)) := by
  obtain ⟨c, -, hc⟩ := hK.exists_minimalCycle_mvPolynomial hfin
  exact hc.genericallyRigid k hn

/-! ### Nowhere zero flows -/

/-- Every rational chain has an integral multiple. -/
theorem exists_castQ_eq_smul {α : Type*} (c : Finset α →₀ ℚ) :
    ∃ (N : ℤ) (c' : Finset α →₀ ℤ), N ≠ 0 ∧ castQ c' = (N : ℚ) • c := by
  classical
  obtain ⟨⟨N, hN⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ)
    (c.support.image c)
  have h' : ∀ s, ∃ a : ℤ, (a : ℚ) = N * c s := fun s => by
    by_cases hs : c s = 0
    · exact ⟨0, by rw [hs, mul_zero, Int.cast_zero]⟩
    · obtain ⟨a, ha⟩ := h (c s) (mem_image_of_mem c (Finsupp.mem_support_iff.mpr hs))
      exact ⟨a, by simpa [Submonoid.smul_def] using ha⟩
  choose a ha using h'
  refine ⟨N, Finsupp.onFinset c.support a fun s hs => Finsupp.mem_support_iff.mpr fun h0 => hs ?_,
    nonZeroDivisors.ne_zero hN, ?_⟩
  · have := ha s
    rw [h0, mul_zero] at this
    exact_mod_cast this
  · ext s
    rw [castQ_apply, Finsupp.onFinset_apply, ha, Finsupp.smul_apply, smul_eq_mul]

/-- **Nowhere zero flows** (E. Nevo, *Rigidity and the lower bound theorem for doubly Cohen–Macaulay
complexes*, Corollary 3.6, arXiv:math/0505334). Let the finite complex `K` be doubly Cohen–Macaulay
over `ℚ` of dimension `n`. Then there is an integral cycle whose support is the set of all faces of
dimension `n`. -/
theorem IsDoublyCohenMacaulay.exists_nowhere_zero_flow (hfin : K.faces.Finite)
    (hK : IsDoublyCohenMacaulay ℚ K n) :
    ∃ c : Finset ι →₀ ℤ, bd ℤ c = 0 ∧ ∀ s, c s ≠ 0 ↔ s ∈ K ∧ s.card = n + 1 := by
  classical
  obtain ⟨c, -, hc, hcK⟩ := hK.exists_minimalCycle_mvPolynomial hfin
  have hsupp : ∀ s, s ∈ c.support ↔ s ∈ K ∧ s.card = n + 1 := fun s => by
    constructor
    · intro hs
      have h := hc.card_eq s hs
      exact ⟨(hcK s).mpr ⟨card_pos.mp (by omega), s, hs, Subset.rfl⟩, h⟩
    · rintro ⟨hs, h⟩
      obtain ⟨-, t, ht, hst⟩ := (hcK s).mp hs
      rwa [eq_of_subset_of_card_le hst (by rw [h, hc.card_eq t ht])]
  -- values of the variables at which no coefficient vanishes
  obtain ⟨q, hq⟩ : ∃ q : ℕ → ℚ, MvPolynomial.eval q (∏ s ∈ c.support, c s) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h0 : ∏ s ∈ c.support, c s = 0 := MvPolynomial.funext fun q => by rw [hcon q, map_zero]
    obtain ⟨s, hs, h⟩ := Finset.prod_eq_zero_iff.mp h0
    exact Finsupp.mem_support_iff.mp hs h
  rw [map_prod, Finset.prod_ne_zero_iff] at hq
  obtain ⟨N, c', hN, hc'⟩ := exists_castQ_eq_smul (mapCoeff (MvPolynomial.eval q) c)
  have hval : ∀ s, (c' s : ℚ) = N * MvPolynomial.eval q (c s) := fun s =>
    DFunLike.congr_fun hc' s
  refine ⟨c', ?_, fun s => ?_⟩
  · have h1 : castQ (bd ℤ c') = 0 := by
      rw [castQ_bd, hc', map_smul, ← mapCoeff_bd, hc.bd_eq_zero]
      ext s
      simp [mapCoeff]
    ext s
    have := DFunLike.congr_fun h1 s
    rw [castQ_apply, Finsupp.zero_apply] at this
    exact_mod_cast this
  · rw [← hsupp, ← Int.cast_ne_zero (α := ℚ), hval, Finsupp.mem_support_iff]
    refine ⟨fun h h0 => h (by rw [h0, map_zero, mul_zero]), fun h =>
      mul_ne_zero (Int.cast_ne_zero.mpr hN) (hq s (Finsupp.mem_support_iff.mpr h))⟩

end TopComb.DoublyCohenMacaulay
