module

public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import TopComb.SubgroupComplexesWebb.WebbTheorem

/-!
# The reduced Lefschetz module of a poset of subgroups is virtually projective

Let `P` be a finite poset with an action of a finite group `G` such that the fixed points of all
`p`-subgroups `H ≠ 1` are contractible. The reduced Lefschetz module of `P` is the alternating sum
of the permutation modules on the chains of `P`, including the empty chain, in the Green ring. For
`P = S_p(G)` it is also known as the generalized Steinberg module. By Webb's theorem it is a
difference of two projective modules.

* `TopComb.SubgroupComplexes.nonempty_iso_even_odd`: for a contractible complex `A` of finite length
  in a preadditive category the direct sums of the terms of even degree and of odd degree are
  isomorphic.
* `TopComb.SubgroupComplexes.exists_projective_iso_even_odd`: the direct sum of the chain modules of
  even degree and a projective module is isomorphic to the direct sum of the chain modules of odd
  degree and a projective module.
* `TopComb.SubgroupComplexes.exists_projective_iso_even_odd_pSubgroupPoset`: the case of `S_p(G)`.

## References

* P. J. Webb, *A split exact sequence of Mackey functors*, Comment. Math. Helv. 66 (1991), 34–69.
-/

@[expose] public section

universe u v w

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace TopComb.SubgroupComplexes

/-! ### Contractible complexes -/

section Contractible

variable {𝒞 : Type v} [Category.{w} 𝒞] [Preadditive 𝒞] {A : ChainComplex 𝒞 ℕ}

theorem comm_zero_of_homotopy (h : Homotopy (𝟙 A) 0) : h.hom 0 1 ≫ A.d 1 0 = 𝟙 _ := by
  have h1 := h.comm 0
  rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_add,
    HomologicalComplex.zero_f, add_zero] at h1
  exact h1.symm

theorem comm_succ_of_homotopy (h : Homotopy (𝟙 A) 0) (n : ℕ) :
    A.d (n + 1) n ≫ h.hom n (n + 1) + h.hom (n + 1) (n + 2) ≫ A.d (n + 2) (n + 1) = 𝟙 _ := by
  have h1 := h.comm (n + 1)
  rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex, HomologicalComplex.zero_f,
    add_zero] at h1
  exact h1.symm

/-- The contraction `s d s`, whose square is zero. -/
def sqZeroHom (h : Homotopy (𝟙 A) 0) (i j : ℕ) : A.X i ⟶ A.X j :=
  if i + 1 = j then h.hom i (i + 1) ≫ A.d (i + 1) i ≫ h.hom i j else 0

theorem sqZeroHom_succ (h : Homotopy (𝟙 A) 0) (i : ℕ) :
    sqZeroHom h i (i + 1) = h.hom i (i + 1) ≫ A.d (i + 1) i ≫ h.hom i (i + 1) := ite_eq_left rfl

theorem sqZeroHom_eq_zero (h : Homotopy (𝟙 A) 0) {i j : ℕ} (hij : i + 1 ≠ j) :
    sqZeroHom h i j = 0 := ite_eq_right hij

theorem d_comp_hom_comp_d (h : Homotopy (𝟙 A) 0) (n : ℕ) :
    A.d (n + 1) n ≫ h.hom n (n + 1) ≫ A.d (n + 1) n = A.d (n + 1) n := by
  have h1 := congrArg (· ≫ A.d (n + 1) n) (comm_succ_of_homotopy h n)
  simpa using h1

theorem sqZeroHom_comp (h : Homotopy (𝟙 A) 0) (i j l : ℕ) :
    sqZeroHom h i j ≫ sqZeroHom h j l = 0 := by
  by_cases hij : i + 1 = j
  · by_cases hjl : j + 1 = l
    · subst hij hjl
      rw [sqZeroHom_succ, sqZeroHom_succ]
      have h1 : h.hom i (i + 1) ≫ h.hom (i + 1) (i + 2) ≫ A.d (i + 2) (i + 1) =
          h.hom i (i + 1) - h.hom i (i + 1) ≫ A.d (i + 1) i ≫ h.hom i (i + 1) := by
        rw [eq_sub_iff_add_eq', ← Preadditive.comp_add, comm_succ_of_homotopy, Category.comp_id]
      have h2 : A.d (i + 1) i ≫ h.hom i (i + 1) ≫ h.hom (i + 1) (i + 2) ≫ A.d (i + 2) (i + 1) =
          0 := by
        have h3 := congrArg (· ≫ h.hom i (i + 1)) (d_comp_hom_comp_d h i)
        simp only [Category.assoc] at h3
        rw [h1, Preadditive.comp_sub, h3, sub_self]
      have h3 := congrArg (fun f => h.hom i (i + 1) ≫ f ≫ h.hom (i + 1) (i + 2)) h2
      simpa only [Category.assoc, zero_comp, comp_zero] using h3
    · rw [sqZeroHom_eq_zero h hjl, comp_zero]
  · rw [sqZeroHom_eq_zero h hij, zero_comp]

/-- The entries of the sum of the boundary map and the contraction. -/
def swapEntry (h : Homotopy (𝟙 A) 0) (i j : ℕ) : A.X i ⟶ A.X j := A.d i j + sqZeroHom h i j

theorem swapEntry_eq_zero (h : Homotopy (𝟙 A) 0) {i j : ℕ} (h1 : i + 1 ≠ j) (h2 : j + 1 ≠ i) :
    swapEntry h i j = 0 := by
  rw [swapEntry, sqZeroHom_eq_zero h h1, A.shape i j h2, add_zero]

theorem sum_swapEntry_comp_of_ne (h : Homotopy (𝟙 A) 0) {i l : ℕ} (hil : i ≠ l) (s : Finset ℕ) :
    ∑ j ∈ s, swapEntry h i j ≫ swapEntry h j l = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [swapEntry, swapEntry, Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add,
    A.d_comp_d, sqZeroHom_comp, zero_add, add_zero]
  have h1 : A.d i j ≫ sqZeroHom h j l = 0 := by
    by_cases hij : j + 1 = i
    · rw [sqZeroHom_eq_zero h (fun h' => hil (hij.symm.trans h')), comp_zero]
    · rw [A.shape i j hij, zero_comp]
  have h2 : sqZeroHom h i j ≫ A.d j l = 0 := by
    by_cases hij : i + 1 = j
    · rw [A.shape j l (fun h' => hil (by change l + 1 = j at h'; omega)), comp_zero]
    · rw [sqZeroHom_eq_zero h hij, zero_comp]
  rw [h1, h2, add_zero]

theorem sum_swapEntry_comp_self (h : Homotopy (𝟙 A) 0) {N : ℕ} (hN : ∀ n, N ≤ n → 𝟙 (A.X n) = 0)
    (i : ℕ) : ∑ j ∈ Finset.range N, swapEntry h i j ≫ swapEntry h j i = 𝟙 _ := by
  by_cases hi : N ≤ i
  · rw [hN i hi, Finset.sum_eq_zero fun j _ => ?_]
    rw [← Category.id_comp (swapEntry h i j), hN i hi, zero_comp, zero_comp]
  have hup : swapEntry h i (i + 1) ≫ swapEntry h (i + 1) i = h.hom i (i + 1) ≫ A.d (i + 1) i := by
    rw [swapEntry, swapEntry, A.shape i (i + 1) (by change ¬i + 1 + 1 = i; omega), zero_add,
      sqZeroHom_eq_zero h (by omega : i + 1 + 1 ≠ i), add_zero, sqZeroHom_succ, Category.assoc,
      Category.assoc, d_comp_hom_comp_d]
  have hup' : ∑ j ∈ (Finset.range N).filter (fun j => i < j), swapEntry h i j ≫ swapEntry h j i =
      h.hom i (i + 1) ≫ A.d (i + 1) i := by
    by_cases h1 : i + 1 < N
    · rw [Finset.sum_eq_single (i + 1), hup]
      · intro j hj hne
        have := (Finset.mem_filter.1 hj).2
        rw [swapEntry_eq_zero h (by omega) (by omega), zero_comp]
      · exact fun h' => (h' (Finset.mem_filter.2 ⟨Finset.mem_range.2 h1, by omega⟩)).elim
    · rw [Finset.sum_eq_zero, ← Category.id_comp (A.d (i + 1) i), hN (i + 1) (by omega), zero_comp,
        comp_zero]
      intro j hj
      have h2 := Finset.mem_filter.1 hj
      have := Finset.mem_range.1 h2.1
      omega
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun j => i < j), hup']
  cases i with
  | zero =>
    rw [comm_zero_of_homotopy, Finset.sum_eq_zero, add_zero]
    intro j hj
    have := (Finset.mem_filter.1 hj).2
    rw [swapEntry_eq_zero h (by omega) (by omega), zero_comp]
  | succ i =>
    rw [Finset.sum_eq_single i]
    · have hdown : swapEntry h (i + 1) i ≫ swapEntry h i (i + 1) =
          A.d (i + 1) i ≫ h.hom i (i + 1) := by
        rw [swapEntry, swapEntry, A.shape i (i + 1) (by change ¬i + 1 + 1 = i; omega), zero_add,
          sqZeroHom_eq_zero h (by omega : i + 1 + 1 ≠ i), add_zero, sqZeroHom_succ,
          ← Category.assoc (h.hom i (i + 1)), ← Category.assoc (A.d (i + 1) i), d_comp_hom_comp_d]
      rw [hdown, add_comm (h.hom _ _ ≫ _)]
      exact comm_succ_of_homotopy h i
    · intro j hj hne
      have := (Finset.mem_filter.1 hj).2
      rw [swapEntry_eq_zero h (by omega) (by omega), zero_comp]
    · exact fun h' => (h' (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega⟩)).elim

theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ j ∈ Finset.range (2 * N), f j =
      ∑ j ∈ Finset.range N, f (2 * j) + ∑ j ∈ Finset.range N, f (2 * j + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    abel

variable [HasFiniteBiproducts 𝒞]

/-- The direct sum of the terms of a complex in the degrees `2 i` for `i < N`. -/
abbrev evenPart (A : ChainComplex 𝒞 ℕ) (N : ℕ) : 𝒞 := ⨁ fun i : Fin N => A.X (2 * i)

/-- The direct sum of the terms of a complex in the degrees `2 i + 1` for `i < N`. -/
abbrev oddPart (A : ChainComplex 𝒞 ℕ) (N : ℕ) : 𝒞 := ⨁ fun i : Fin N => A.X (2 * i + 1)

/-- **Contractible complexes.** Let `A` be a contractible complex in a preadditive category, whose
terms in the degrees `n ≥ 2 N` are zero. Then the direct sum of the terms of even degree is
isomorphic to the direct sum of the terms of odd degree. -/
theorem nonempty_iso_even_odd (h : Homotopy (𝟙 A) 0) {N : ℕ}
    (hN : ∀ n, 2 * N ≤ n → 𝟙 (A.X n) = 0) : Nonempty (evenPart A N ≅ oddPart A N) := by
  have hsum (i l : ℕ) : ∑ j ∈ Finset.range N, swapEntry h i (2 * j) ≫ swapEntry h (2 * j) l +
      ∑ j ∈ Finset.range N, swapEntry h i (2 * j + 1) ≫ swapEntry h (2 * j + 1) l =
        ∑ j ∈ Finset.range (2 * N), swapEntry h i j ≫ swapEntry h j l :=
    (sum_range_two_mul (fun j => swapEntry h i j ≫ swapEntry h j l) N).symm
  have heven (i l : ℕ) :
      ∑ j ∈ Finset.range N, swapEntry h (2 * i) (2 * j) ≫ swapEntry h (2 * j) l = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [swapEntry_eq_zero h (by omega) (by omega), zero_comp]
  have hodd (i l : ℕ) :
      ∑ j ∈ Finset.range N, swapEntry h (2 * i + 1) (2 * j + 1) ≫ swapEntry h (2 * j + 1) l = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [swapEntry_eq_zero h (by omega) (by omega), zero_comp]
  refine ⟨⟨biproduct.matrix fun i j => swapEntry h (2 * i) (2 * j + 1),
    biproduct.matrix fun i j => swapEntry h (2 * i + 1) (2 * j), ?_, ?_⟩⟩
  · refine biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun l => ?_
    rw [Category.assoc, Category.assoc, biproduct.matrix_π, biproduct.ι_matrix_assoc,
      biproduct.lift_desc, Category.comp_id,
      Fin.sum_univ_eq_sum_range (fun j => swapEntry h (2 * i) (2 * j + 1) ≫
        swapEntry h (2 * j + 1) (2 * l)) N]
    have h1 := hsum (2 * i) (2 * l)
    rw [heven, zero_add] at h1
    rw [h1]
    by_cases hil : i = l
    · subst hil
      rw [sum_swapEntry_comp_self h hN, biproduct.ι_π_self]
    · rw [sum_swapEntry_comp_of_ne h (fun h' => hil (Fin.ext (by omega))), biproduct.ι_π_ne _ hil]
  · refine biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun l => ?_
    rw [Category.assoc, Category.assoc, biproduct.matrix_π, biproduct.ι_matrix_assoc,
      biproduct.lift_desc, Category.comp_id,
      Fin.sum_univ_eq_sum_range (fun j => swapEntry h (2 * i + 1) (2 * j) ≫
        swapEntry h (2 * j) (2 * l + 1)) N]
    have h1 := hsum (2 * i + 1) (2 * l + 1)
    rw [hodd, add_zero] at h1
    rw [h1]
    by_cases hil : i = l
    · subst hil
      rw [sum_swapEntry_comp_self h hN, biproduct.ι_π_self]
    · rw [sum_swapEntry_comp_of_ne h (fun h' => hil (Fin.ext (by omega))), biproduct.ι_π_ne _ hil]

theorem projective_finBiproduct {N : ℕ} (X : Fin N → 𝒞) (hX : ∀ i, Projective (X i)) :
    Projective (⨁ X) where
  factors f e _ := ⟨biproduct.desc fun i => Projective.factorThru (biproduct.ι X i ≫ f) e, by
    refine biproduct.hom_ext' _ _ fun i => ?_
    rw [biproduct.ι_desc_assoc, Projective.factorThru_comp]⟩

variable [HasBinaryBiproducts 𝒞]

/-- Finite direct sums of direct sums of two objects. -/
theorem nonempty_biproduct_iso_biprod {ι : Type} [Finite ι] {X Y Z : ι → 𝒞}
    (x : ∀ i, X i ≅ Y i ⊞ Z i) : Nonempty ((⨁ X) ≅ (⨁ Y) ⊞ ⨁ Z) := by
  refine ⟨⟨biprod.lift (biproduct.map fun i => (x i).hom ≫ biprod.fst)
      (biproduct.map fun i => (x i).hom ≫ biprod.snd),
    biprod.desc (biproduct.map fun i => biprod.inl ≫ (x i).inv)
      (biproduct.map fun i => biprod.inr ≫ (x i).inv), ?_, ?_⟩⟩
  · refine biproduct.hom_ext' _ _ fun i => ?_
    have h1 : ((x i).hom ≫ biprod.fst) ≫ biprod.inl ≫ (x i).inv +
        ((x i).hom ≫ biprod.snd) ≫ biprod.inr ≫ (x i).inv = 𝟙 _ := by
      have h2 := congrArg (fun f => (x i).hom ≫ f ≫ (x i).inv)
        (biprod.total (X := Y i) (Y := Z i))
      simpa only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, Category.id_comp,
        Iso.hom_inv_id] using h2
    rw [biprod.lift_desc, Preadditive.comp_add, biproduct.ι_map_assoc, biproduct.ι_map,
      biproduct.ι_map_assoc, biproduct.ι_map, Category.comp_id]
    refine Eq.trans ?_ ((congrArg (· ≫ biproduct.ι X i) h1).trans (Category.id_comp _))
    simp only [Preadditive.add_comp, Category.assoc]
  · ext <;> simp

/-- A complex that is the direct sum of a complex `Q` and a contractible complex: the terms of even
degree, together with the terms of `Q` of odd degree, are isomorphic to the terms of odd degree,
together with the terms of `Q` of even degree. -/
theorem nonempty_iso_even_odd_of_iso_biprod {C Q : ChainComplex 𝒞 ℕ} (e : C ≅ Q ⊞ A)
    (h : Homotopy (𝟙 A) 0) {N : ℕ} (hN : ∀ n, 2 * N ≤ n → 𝟙 (C.X n) = 0) :
    Nonempty (evenPart C N ⊞ oddPart Q N ≅ oddPart C N ⊞ evenPart Q N) := by
  have hA (n : ℕ) (hn : 2 * N ≤ n) : 𝟙 (A.X n) = 0 := by
    have h1 : (biprod.inr ≫ e.inv).f n ≫ 𝟙 (C.X n) ≫ (e.hom ≫ biprod.snd).f n = 𝟙 (A.X n) := by
      rw [Category.id_comp, ← HomologicalComplex.comp_f, Category.assoc, e.inv_hom_id_assoc,
        biprod.inr_snd, HomologicalComplex.id_f]
    rw [← h1, hN n hn, zero_comp, comp_zero]
  obtain ⟨a⟩ := nonempty_iso_even_odd h hA
  let x (n : ℕ) : C.X n ≅ Q.X n ⊞ A.X n :=
    (HomologicalComplex.eval 𝒞 _ n).mapIso e ≪≫ HomologicalComplex.biprodXIso Q A n
  obtain ⟨ev⟩ := nonempty_biproduct_iso_biprod fun i : Fin N => x (2 * i)
  obtain ⟨od⟩ := nonempty_biproduct_iso_biprod fun i : Fin N => x (2 * i + 1)
  exact ⟨biprod.mapIso (ev ≪≫ biprod.mapIso (Iso.refl _) a) (Iso.refl _) ≪≫
    biprod.associator _ _ _ ≪≫ biprod.braiding _ _ ≪≫
      biprod.mapIso (biprod.braiding _ _ ≪≫ od.symm) (Iso.refl _)⟩

end Contractible

/-! ### The reduced Lefschetz module -/

section Lefschetz

attribute [local instance] Abelian.hasFiniteBiproducts

variable {p : ℕ} [Fact p.Prime] {k G : Type u} [CommRing k] [Group G] [Finite G]
  {P : Type u} [PartialOrder P] [Finite P] [MulAction G P] [CovariantClass G P (· • ·) (· ≤ ·)]

/-- **The reduced Lefschetz module is virtually projective** (P. J. Webb). Let `P` be a finite poset
with an action of a finite group `G` such that the fixed points of all `p`-subgroups `H ≠ 1` are
contractible, and let `C_n` be the permutation module on the chains of `P` with `n` elements. There
are projective modules `R` and `R'` such that `(C_0 ⊕ C_2 ⊕ ⋯) ⊕ R ≅ (C_1 ⊕ C_3 ⊕ ⋯) ⊕ R'`. All
modules `C_n` with `n ≥ 2 N` are zero if `P` has fewer than `2 N` elements. By construction `R` and
`R'` are finite sums of direct summands of the finitely generated modules `C_n`; that they are
finitely generated is not a part of the statement. -/
theorem exists_projective_iso_even_odd (hk : IsPLocal p k) (hex : HasFiniteExchange k)
    (hP : HasContractibleFixedPoints p G P) {N : ℕ} (hN : Nat.card P < 2 * N) :
    ∃ R R' : Rep.{u} k G, Projective R ∧ Projective R' ∧
      Nonempty (evenPart (posetChainComplex k G P) N ⊞ R ≅
        oddPart (posetChainComplex k G P) N ⊞ R') := by
  obtain ⟨Q, A, hQ, ⟨h⟩, ⟨e⟩⟩ := exists_iso_biprod_projective_posetChainComplex hk hex hP
  refine ⟨oddPart Q N, evenPart Q N, projective_finBiproduct _ fun _ => hQ _,
    projective_finBiproduct _ fun _ => hQ _,
    nonempty_iso_even_odd_of_iso_biprod e h fun n hn => ?_⟩
  have h1 : IsEmpty (PosetChain P n) := ⟨fun s => by
    have h2 := Nat.card_le_card_of_injective (Subtype.val : s.1 → P) Subtype.val_injective
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, s.2.2] at h2
    omega⟩
  exact Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _
    (Finsupp.lhom_ext' fun s => h1.elim s))

variable (p) in
/-- **The generalized Steinberg module.** The reduced Lefschetz module of the poset `S_p(G)` of the
nontrivial `p`-subgroups of a finite group `G` over a field of characteristic `p` is a difference of
two projective modules. -/
theorem exists_projective_iso_even_odd_pSubgroupPoset (k G : Type u) [Field k] [CharP k p] [Group G]
    [Finite G] {N : ℕ} (hN : Nat.card (PSubgroupPoset p G) < 2 * N) :
    ∃ R R' : Rep.{u} k G, Projective R ∧ Projective R' ∧
      Nonempty (evenPart (posetChainComplex k G (PSubgroupPoset p G)) N ⊞ R ≅
        oddPart (posetChainComplex k G (PSubgroupPoset p G)) N ⊞ R') :=
  exists_projective_iso_even_odd (isPLocal_of_charP p k) (hasFiniteExchange_of_isArtinianRing k)
    (hasContractibleFixedPoints_pSubgroupPoset p G) hN

end Lefschetz

end TopComb.SubgroupComplexes
