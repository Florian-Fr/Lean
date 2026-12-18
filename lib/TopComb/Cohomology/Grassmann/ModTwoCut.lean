module

public import TopComb.Cohomology.Grassmann.ModTwoAlternant
public import TopComb.ProjectiveConf.Flag
public import TopComb.Index.FadellHusseini.Ideal

@[expose] public section

/-!
# Detecting orientation powers by orthogonality

The open locus of independent lines, together with the open loci where a pair is
nonorthogonal, covers the product of projective spaces. On each latter locus the sum
of the two corresponding line classes vanishes. Thus a class vanishing on independent
lines is annihilated by the product of the pairwise sums, the staircase alternant mod two.
-/

noncomputable section
namespace TopComb.Geometry.ModTwoAlternant

open TauCeti Examples ProjectiveConf Height Set Topology MvPolynomial
open TopComb.Postnikov (pull)
open scoped RealInnerProductSpace

private lemma extend_lift {Y : Type} [TopologicalSpace Y] {U V : Set Y}
    (hu : IsOpen U) (hv : IsOpen V) {d : ℕ} {c : H Y d} {a : H Y 1}
    (hc : lifts U c) (ha : pull (ContinuousMap.subtypeVal V) R 1 a = 0) :
    lifts (U ∪ V) (cup (show d+1=d+1 from rfl) c a) := by
  open CategoryTheory MonoidalCategory in
    obtain ⟨x, hx⟩ := hc
    obtain ⟨y, hy⟩ := lifts_of_pull_eq_zero V a ha
    have hU : IsOpen ((↑) ⁻¹' U : Set ↥(U ∪ V)) := hu.preimage continuous_subtype_val
    have hV : IsOpen ((↑) ⁻¹' V : Set ↥(U ∪ V)) := hv.preimage continuous_subtype_val
    have e := TopCat.singularCohomologyπ_singularRelativeCup (X := TopCat.of Y) F
      (λ_ R).inv (λ_ R).hom U V hU hV d 1 (d+1) rfl x y
    exact ⟨_, e.trans (congrArg₂ (fun a b => (TopCat.of Y).singularCup F (λ_ R).inv (λ_ R).hom
      d 1 (d+1) rfl a b) hx hy)⟩

private lemma multi_cut {Y : Type} [TopologicalSpace Y] {U : Set Y}
    (hu : IsOpen U) {d : ℕ} (c : H Y d) (hc : pull (ContinuousMap.subtypeVal U) R d c = 0)
    {ι : Type} (s : Finset ι) (V : ι → Set Y) (a : ι → H Y 1)
    (ho : ∀ i, IsOpen (V i)) (ha : ∀ i, pull (ContinuousMap.subtypeVal (V i)) R 1 (a i) = 0)
    (hcov : ∀ x, x ∈ U ∨ ∃ i ∈ s, x ∈ V i) :
    cupAction c * ((∏ i ∈ s, act (a i) : degOneRing Y) : AddMonoid.End (Total Y)) = 0 := by
  classical
  have aux (t : Finset ι) : ∃ m, ∃ b : H Y m,
      lifts (U ∪ ⋃ i ∈ t, V i) b ∧
      cupAction b = cupAction c *
        ((∏ i ∈ t, act (a i) : degOneRing Y) : AddMonoid.End (Total Y)) := by
    induction t using Finset.induction_on with
    | empty => exact ⟨d,c, by simpa using lifts_of_pull_eq_zero U c hc, by simp⟩
    | @insert i t hi ih =>
      obtain ⟨m, b, hb, he⟩ := ih
      have e : U ∪ ⋃ j ∈ insert i t, V j = (U ∪ ⋃ j ∈ t, V j) ∪ V i := by
        ext x
        simp only [mem_union, mem_iUnion, Finset.mem_insert]
        grind
      rw [e, Finset.prod_insert hi, mul_comm (act _), Subring.coe_mul, ← mul_assoc, ← he]
      exact ⟨m+1, cup rfl b (a i), extend_lift
        (hu.union (isOpen_iUnion fun j => isOpen_iUnion fun _ => ho j)) (ho i) hb (ha i),
        cupAction_product rfl b (a i)⟩
  obtain ⟨m,b,hb,he⟩ := aux s
  have hu' : U ∪ ⋃ i ∈ s, V i = univ := eq_univ_of_forall fun x => by
    simp only [mem_union, mem_iUnion, exists_prop]
    exact hcov x
  rw [hu'] at hb
  obtain ⟨x,hx⟩ := hb
  have h0 : b = 0 := hx.symm.trans
    (CategoryTheory.ConcreteCategory.congr_hom (TopPair.singularCohomologyπ_ofSubset_univ _ _) x)
  rw [← he, h0, cupAction_zero]

variable {k n : ℕ}

/-- The first Stiefel–Whitney classes of the coordinate lines. -/
abbrev axes (k n : ℕ) (i : Fin k) : H (Fin k → RP n) 1 :=
  pull (ContinuousMap.eval i) R 1 (rpClass n)

private def linePair (n : ℕ) (i j : Fin k) : C((Fin k → RP n), RP n × RP n) :=
  (ContinuousMap.eval i).prodMk (ContinuousMap.eval j)

private lemma pair_zero (n : ℕ) (i j : Fin k) :
    pull (ContinuousMap.subtypeVal (linePair n i j ⁻¹' NonOrth n)) R 1
      (axes k n i + axes k n j) = 0 := by
  let f := linePair n i j
  let g : C(↥(f ⁻¹' NonOrth n), NonOrth n) := ⟨fun z => ⟨f z.val, z.property⟩, by fun_prop⟩
  have h : axes k n i + axes k n j = pull f R 1 (xClass n) := by
    rw [xClass, map_add, ← Postnikov.pull_comp, ← Postnikov.pull_comp]
    rfl
  have e : f.comp (ContinuousMap.subtypeVal (linePair n i j ⁻¹' NonOrth n)) =
      (ContinuousMap.subtypeVal (NonOrth n)).comp g := rfl
  rw [h, ← Postnikov.pull_comp, e, Postnikov.pull_comp, pull_xClass_eq_zero, map_zero]

private def edges (k : ℕ) : Finset (Fin k × Fin k) :=
  Finset.univ.filter fun e => e.1 < e.2

private lemma staircase (k : ℕ) :
    alternant (Fin k) (ZMod 2) (fun i => k - 1 - i.val) =
    ∏ e ∈ edges k, (MvPolynomial.X e.1 + MvPolynomial.X e.2 : Roots k) := by
  have h : (fun i : Fin k => k - 1 - i.val) = Fin.val ∘ Fin.revPerm := by
    funext i
    change k-1-i.val = k-(i.val+1)
    omega
  rw [h, alternant_comp_perm, alternant_fin_val_eq_vandermonde, Units.smul_def]
  have he (z : Roots k) : (Equiv.Perm.sign (@Fin.revPerm k) : ℤ) • z = z := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (@Fin.revPerm k)) with h | h <;>
      simp [h, CharTwo.neg_eq]
  rw [he, edges, Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product]
  apply Finset.prod_congr rfl
  intro i _
  have hi : Finset.Ioi i = Finset.univ.filter (fun j => i < j) := by ext; simp
  rw [hi, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro j _
  simp [sub_eq_add_neg, CharTwo.neg_eq, add_comm]


private lemma eval_sum (k n : ℕ) :
    FadellHusseini.evalAt _ (axes k n) (∑ i, MvPolynomial.X i) = act (∑ i, axes k n i) := by
  rw [map_sum]
  simp only [FadellHusseini.evalAt, eval₂Hom_X']
  apply Subtype.ext
  change (degOneRing _).subtype (∑ i, act (axes k n i)) = (cupActionHom _ 1) (∑ i, axes k n i)
  rw [map_sum, map_sum]
  rfl

private lemma eval_pair (i j : Fin k) (n : ℕ) :
    FadellHusseini.evalAt _ (axes k n) (MvPolynomial.X i + MvPolynomial.X j) =
      act (axes k n i + axes k n j) := by
  simp only [map_add, FadellHusseini.evalAt, eval₂Hom_X']
  exact Subtype.ext (cupAction_add _ _).symm

/-- A power that vanishes on an open neighbourhood of the orthogonal tuples is
annihilated by the mod-two Vandermonde on the product of projective spaces. -/
theorem cut_vandermonde (m : ℕ) (U : Set (Fin k → RP n)) (ho : IsOpen U)
    (hU : ∀ x : Fin k → Sphere n, (∀ i j, i < j → ⟪(x i).val, (x j).val⟫ = 0) →
      (fun i => projection n (x i)) ∈ U)
    (hz : pull (ContinuousMap.subtypeVal U) R m (mono (∑ i, axes k n i) m) = 0) :
    FadellHusseini.evalAt _ (axes k n)
      ((∑ i, MvPolynomial.X i) ^ m * alternant (Fin k) (ZMod 2) (fun i => k - 1 - i)) = 0 := by
  let V (e : Fin k × Fin k) := linePair n e.1 e.2 ⁻¹' NonOrth n
  have cov (y : Fin k → RP n) : y ∈ U ∨ ∃ e ∈ edges k, y ∈ V e := by
    apply or_iff_not_imp_right.mpr
    intro h
    choose x hx using fun i => (isOpenQuotientMap_projection n).surjective (y i)
    have hy : (fun i => projection n (x i)) = y := funext hx
    rw [← hy]
    apply hU x
    intro i j hij
    by_contra he
    apply h
    refine ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, ?_⟩
    change cosSq n (y i, y j) ≠ 0
    rw [← hx i, ← hx j]
    exact (cosSq_proj₂ (x i, x j)).trans_ne (pow_ne_zero _ he)
  have hh := multi_cut ho _ hz (edges k) V (fun e => axes k n e.1 + axes k n e.2)
    (fun e => (isOpen_nonOrth n).preimage (linePair n e.1 e.2).continuous)
    (fun e => pair_zero n e.1 e.2) cov
  rw [staircase, map_mul, map_pow, eval_sum, map_prod]
  simp only [eval_pair]
  apply Subtype.ext
  rw [Subring.coe_mul, SubmonoidClass.coe_pow]
  rw [cupAction_mono] at hh
  exact hh
end TopComb.Geometry.ModTwoAlternant
