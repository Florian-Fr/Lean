module

public import Mathlib.LinearAlgebra.Basis.Basic
public import TopComb.ClassifyingSpaces.Circle.UniversalCircle
public import TopComb.ConfigurationCohomology.BlockConfiguration
public import TopComb.ConfigurationCohomology.SectionComplement

/-!
# A basis of the cohomology of configuration spaces

Let `V` be a real vector space of dimension `e + 2`, `π` a partition of `{0, …, n - 1}` and `F_π`
the space of the families `x` with `x i ≠ x j` for all `i ≠ j` in the same block of `π`. For such
`i`, `j` let `α i j ∈ H^{e+1}(F_π; R)` be the class of the direction of `x i - x j`. The products

`∏ i, α i (g i)`, where `i ≤ g i` and `g i` lies in the block of `i`, with factor `1` if `g i = i`,

form a basis of the cohomology `H^*(F_π; R)` for every commutative ring `R`. The functions `g` are
the forests on the vertices `0, …, n - 1` in which every vertex is joined to at most one greater
vertex and whose edges lie in the blocks of `π`. For the partition with one block this is the basis
of V. I. Arnold for the plane and of F. R. Cohen for all dimensions.

## Main definitions and results

* `Forest π`: the functions `g`.
* `pairClass R φ π i j`: the class `α i j`.
* `forestClass R φ π g`: the product for the forest `g`.
* `exists_basis_forestClass`: the products form a basis.
* `exists_forestClass_eq`: the product for `g` has the degree `(e + 1) k`, where `k` is the number
  of edges.

## Method

The space `F_π` for `n + 1` points is the complement of disjoint sections over the space for the
points `1, …, n`: the point `0` avoids the points of its block.

## References

* V. I. Arnold, *The cohomology ring of the colored braid group*, Mat. Zametki 5 (1969), 227–231.
* F. R. Cohen, *The homology of `C_{n+1}`-spaces, `n ≥ 0`*, in: The Homology of Iterated Loop
  Spaces, Lecture Notes in Math. 533, Springer, 1976, 207–351.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory TauCeti TopComb.PolyhedralProducts TopComb.MomentAngleRing

namespace TopComb.ConfigurationCohomology

variable (R : Type) [CommRing R] {e : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (φ : EuclideanSpace ℝ (Fin (e + 1 + 1)) ≃L[ℝ] V)

/-! ### Classes of pairs -/

section Pairs

variable {ι : Type} (π π' : Setoid ι)

/-- The difference of two points. -/
def pointDiff (i j : ι) : C(blockConfiguration V π, V) :=
  ⟨fun x => x.1 i - x.1 j, ((continuous_apply i).comp continuous_subtype_val).sub
    ((continuous_apply j).comp continuous_subtype_val)⟩

variable {π} in
omit [NormedSpace ℝ V] in
theorem pointDiff_ne_zero {i j : ι} (h : π i j) (hij : i ≠ j) (x : blockConfiguration V π) :
    pointDiff π i j x ≠ 0 := sub_ne_zero.2 (ne_of_mem_blockConfiguration x.2 h hij)

/-- The class of the direction of `x i - x j` on the space of the partition `π`. -/
def pairClass (i j : ι) : CohomologyRing R (TopCat.of (blockConfiguration V π)) :=
  directionClass R φ (pointDiff π i j)

variable {π π'} in
/-- The classes of pairs restrict to the classes of pairs. -/
theorem ringPull_inclusion_pairClass (h : π' ≤ π) {i j : ι} (hij : π' i j) (hne : i ≠ j) :
    ringPull R (ContinuousMap.inclusion (blockConfiguration_anti h)) (pairClass R φ π' i j) =
      pairClass R φ π i j :=
  ringPull_directionClass R φ _ _ (pointDiff_ne_zero hij hne)

end Pairs

/-! ### Forests -/

/-- The forests on the vertices `0, …, n - 1` whose edges lie in the blocks of `π`, in which every
vertex `i` has at most one edge to a greater vertex `g i`; if there is none, `g i = i`. -/
def Forest {n : ℕ} (π : Setoid (Fin n)) : Type :=
  {g : Fin n → Fin n // (∀ i, i ≤ g i) ∧ ∀ i, π i (g i)}

instance {n : ℕ} (π : Setoid (Fin n)) : Finite (Forest π) := inferInstanceAs (Finite (Subtype _))

/-- The number of edges of a forest. -/
def edgeCount {n : ℕ} (g : Fin n → Fin n) : ℕ := (Finset.univ.filter fun i => g i ≠ i).card

/-- The product of the classes of the edges of a forest. -/
def forestClass {n : ℕ} (π : Setoid (Fin n)) (g : Fin n → Fin n) :
    CohomologyRing R (TopCat.of (blockConfiguration V π)) :=
  (List.ofFn fun i => if g i = i then 1 else pairClass R φ π i (g i)).prod

/-- The products restrict to the products. -/
theorem ringPull_inclusion_forestClass {n : ℕ} {π π' : Setoid (Fin n)} (h : π' ≤ π)
    (g : Fin n → Fin n) (hg : ∀ i, π' i (g i)) :
    ringPull R (ContinuousMap.inclusion (blockConfiguration_anti h)) (forestClass R φ π' g) =
      forestClass R φ π g := by
  rw [forestClass, forestClass, map_list_prod, List.map_ofFn]
  congr 2
  funext i
  simp only [Function.comp_apply]
  split_ifs with hi
  · exact map_one _
  · exact ringPull_inclusion_pairClass R φ h (hg i) (Ne.symm hi)

theorem exists_prod_ofFn_eq {X : TopCat.{0}} {n : ℕ} (f : Fin n → CohomologyRing R X)
    (d : Fin n → ℕ) (h : ∀ i, ∃ c, f i = cohomologyOf (d i) c) :
    ∃ c, (List.ofFn f).prod = cohomologyOf (∑ i, d i) c := by
  induction n with
  | zero => exact ⟨cohomologyOne, rfl⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := h 0
    obtain ⟨c', hc'⟩ := ih (fun i => f i.succ) (fun i => d i.succ) fun i => h i.succ
    refine ⟨cohomologyCup (Fin.sum_univ_succ d).symm c c', ?_⟩
    rw [List.ofFn_succ, List.prod_cons, hc, hc', cohomologyOf_mul (Fin.sum_univ_succ d).symm]

/-- **The degree of the product for a forest** with `k` edges is `(e + 1) k`. -/
theorem exists_forestClass_eq {n : ℕ} (π : Setoid (Fin n)) (g : Fin n → Fin n) :
    ∃ c, forestClass R φ π g = cohomologyOf ((e + 1) * edgeCount g) c := by
  have h : (e + 1) * edgeCount g = ∑ i, if g i = i then 0 else e + 1 := by
    rw [edgeCount, Finset.card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : g i = i <;> simp [hi]
  rw [h]
  refine exists_prod_ofFn_eq R _ _ fun i => ?_
  suffices key : ∀ m, m = (if g i = i then 0 else e + 1) →
      ∃ c, (if g i = i then 1 else pairClass R φ π i (g i)) = cohomologyOf m c from key _ rfl
  intro m hm
  by_cases hi : g i = i
  · rw [ite_eq_left hi] at hm ⊢
    subst hm
    exact ⟨cohomologyOne, cohomologyOf_one.symm⟩
  · rw [ite_eq_right hi] at hm ⊢
    subst hm
    exact exists_directionClass_eq R φ _

/-! ### Forgetting the first point -/

section Tail

variable {n : ℕ} (π : Setoid (Fin (n + 1)))

/-- The partition of the points `1, …, n`. -/
abbrev tailSetoid : Setoid (Fin n) := π.comap Fin.succ

/-- The projection that forgets the point `0`. -/
def tailMap : C(blockConfiguration V π, blockConfiguration V (tailSetoid π)) :=
  ⟨fun x => ⟨fun i => x.1 i.succ, fun _ _ hij h => Fin.succ_injective _ (x.2 _ _ hij h)⟩,
    (continuous_reindex _).subtype_mk _⟩

/-- The points `1, …, n` as sections over their configuration space. -/
def pointSection (i : Fin n) : C(blockConfiguration V (tailSetoid π), V) :=
  ⟨fun x => x.1 i, (continuous_apply i).comp continuous_subtype_val⟩

open Classical in
/-- The points `1, …, n` in the block of the point `0`. -/
def headBlock : Finset (Fin n) := Finset.univ.filter fun i => π 0 i.succ

theorem mem_headBlock {i : Fin n} : i ∈ headBlock π ↔ π 0 i.succ := by simp [headBlock]

/-- The space of the partition `π` is the complement of the sections that are given by the points in
the block of the point `0`. -/
def headHomeomorph :
    blockConfiguration V π ≃ₜ sectionComplement (pointSection (V := V) π) (headBlock π) where
  toFun x := ⟨(tailMap π x, x.1 0), fun i hi =>
    ne_of_mem_blockConfiguration x.2 ((mem_headBlock π).1 hi) (Fin.succ_ne_zero i).symm⟩
  invFun p := ⟨Fin.cons p.1.2 p.1.1.1, fun i j => by
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · exact fun _ _ => rfl
    · exact fun h h' => absurd h' (p.2 j ((mem_headBlock π).2 h))
    · exact fun h h' => absurd h'.symm (p.2 i ((mem_headBlock π).2 (π.symm h)))
    · exact fun h h' => congrArg Fin.succ (p.1.1.2 i j h h')⟩
  left_inv x := Subtype.ext (Fin.cons_self_tail x.1)
  right_inv p := rfl
  continuous_toFun := (((tailMap π).continuous.prodMk
    ((continuous_apply 0).comp continuous_subtype_val))).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    refine Fin.cases ?_ (fun i => ?_) i
    · exact continuous_snd.comp continuous_subtype_val
    · exact (continuous_apply i).comp (continuous_subtype_val.comp
        (continuous_fst.comp continuous_subtype_val))

/-- The map from the space of `π` to the complement of the sections. -/
def headMap : C(blockConfiguration V π,
    sectionComplement (pointSection (V := V) π) (headBlock π)) :=
  ⟨headHomeomorph π, (headHomeomorph π).continuous⟩

/-- The coefficients of the decomposition: the unit class, and the classes of the pairs `0, i`. -/
def headClass (o : Option {i : Fin n // π 0 i.succ}) :
    CohomologyRing R (TopCat.of (blockConfiguration V π)) :=
  o.elim 1 fun i => pairClass R φ π 0 i.1.succ

open Classical in
/-- The map `(a, b) ↦ pr^* a + ∑ i, α 0 i ⌣ pr^* (b i)`, where `i` runs through the points in the
block of the point `0`. -/
def headSum : (Option {i : Fin n // π 0 i.succ} →
      CohomologyRing R (TopCat.of (blockConfiguration V (tailSetoid π)))) →ₗ[R]
    CohomologyRing R (TopCat.of (blockConfiguration V π)) :=
  ∑ o, LinearMap.mulLeft R (headClass R φ π o) ∘ₗ (ringPull R (tailMap π)).toLinearMap ∘ₗ
    LinearMap.proj o

theorem headSum_apply (a : Option {i : Fin n // π 0 i.succ} →
      CohomologyRing R (TopCat.of (blockConfiguration V (tailSetoid π)))) :
    headSum R φ π a = ringPull R (tailMap π) (a none) + ringPull R (headMap π)
      (∑ i ∈ headBlock π, sectionClass R φ (pointSection π) (sectionComplement _ _) i *
        ringPull R (baseProj _) (open Classical in
          if h : π 0 i.succ then a (some ⟨i, h⟩) else 0)) := by
  classical
  rw [headSum, LinearMap.sum_apply, Fintype.sum_option]
  congr 1
  · exact one_mul _
  · rw [map_sum, Finset.sum_subtype (headBlock π) (p := fun i => π 0 i.succ)
      fun i => mem_headBlock π]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, dite_eq_left i.2, ← ringPull_comp]
    have h : ∀ p ∈ sectionComplement (pointSection (V := V) π) (headBlock π),
        p.2 ≠ pointSection π i.1 p.1 := fun p hp => hp i.1 ((mem_headBlock π).2 i.2)
    exact congrArg₂ (· * ·) (ringPull_directionClass R φ (headMap π) _
      (sectionDiff_ne_zero h)).symm rfl

open Classical in
theorem headSum_single (o : Option {i : Fin n // π 0 i.succ})
    (z : CohomologyRing R (TopCat.of (blockConfiguration V (tailSetoid π)))) :
    headSum R φ π (Pi.single o z) = headClass R φ π o * ringPull R (tailMap π) z := by
  rw [headSum, LinearMap.sum_apply, Finset.sum_eq_single o]
  · change headClass R φ π o * ringPull R (tailMap π) ((Pi.single o z : Option _ → _) o) = _
    rw [Pi.single_eq_same]
  · intro o' _ ho
    change headClass R φ π o' * ringPull R (tailMap π) ((Pi.single o z : Option _ → _) o') = 0
    rw [Pi.single_eq_of_ne ho, map_zero, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem bijective_headSum : Function.Bijective (headSum R φ π) := by
  classical
  have hs : ∀ i ∈ headBlock π, ∀ j ∈ headBlock π, i ≠ j →
      ∀ b, pointSection (V := V) π i b ≠ pointSection π j b := fun i hi j hj hij b =>
    ne_of_mem_blockConfiguration b.2 (π.trans (π.symm ((mem_headBlock π).1 hi))
      ((mem_headBlock π).1 hj)) hij
  have hbij : Function.Bijective (ringPull R (headMap (V := V) π)) :=
    bijective_ringPull R (headHomeomorph (V := V) π).toHomotopyEquiv
  have hp (z : CohomologyRing R (TopCat.of (blockConfiguration V (tailSetoid π)))) :
      ringPull R (tailMap π) z =
        ringPull R (headMap π) (ringPull R (baseProj _) z) := by
    rw [← ringPull_comp]
    rfl
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun x => ?_⟩
  · rw [headSum_apply, hp, ← map_add] at ha
    obtain ⟨h₁, h₂⟩ := eq_zero_of_add_sum_sectionClass_mul_eq_zero R φ _ hs
      (hbij.1 (ha.trans (map_zero _).symm))
    funext o
    rcases o with _ | ⟨i, hi⟩
    · exact h₁
    · have := h₂ i ((mem_headBlock π).2 hi)
      rwa [dite_eq_left hi] at this
  · obtain ⟨y, rfl⟩ := hbij.2 x
    obtain ⟨a, b, rfl⟩ := exists_eq_add_sum_sectionClass_mul R φ _ hs y
    refine ⟨fun o => o.elim a fun i => b i.1, ?_⟩
    rw [headSum_apply, hp, ← map_add]
    refine congrArg (ringPull R _) (congrArg _ (Finset.sum_congr rfl fun i hi => ?_))
    rw [dite_eq_left ((mem_headBlock π).1 hi)]
    rfl

/-- The forest with the edges of a forest on the points `1, …, n` and at most one edge at the point
`0`. -/
def consForest (p : Σ _ : Option {i : Fin n // π 0 i.succ}, Forest (tailSetoid π)) : Forest π :=
  ⟨Fin.cons (p.1.elim 0 fun i => i.1.succ) fun i => (p.2.1 i).succ, by
    refine ⟨Fin.cases (Fin.zero_le _) fun i => ?_, Fin.cases ?_ fun i => p.2.2.2 i⟩
    · exact Fin.succ_le_succ_iff.2 (p.2.2.1 i)
    · obtain ⟨_ | i, _⟩ := p
      exacts [π.refl _, i.2]⟩

theorem bijective_consForest : Function.Bijective (consForest π) := by
  constructor
  · rintro ⟨o, g⟩ ⟨o', g'⟩ h
    have h := congrArg Subtype.val h
    have h₀ := congrFun h 0
    have h₁ : g = g' := Subtype.ext (funext fun i => Fin.succ_injective _ (congrFun h i.succ))
    subst h₁
    have h₂ : o = o' := by
      rcases o with _ | i <;> rcases o' with _ | i'
      · rfl
      · exact absurd h₀.symm (Fin.succ_ne_zero _)
      · exact absurd h₀ (Fin.succ_ne_zero _)
      · exact congrArg some (Subtype.ext (Fin.succ_injective _ h₀))
    rw [h₂]
  · rintro ⟨g, hg, hπ⟩
    have h (i : Fin n) : ∃ j : Fin n, j.succ = g i.succ :=
      Fin.exists_succ_eq.2 fun h => absurd (h ▸ hg i.succ) (by simp)
    choose g' hg' using h
    have hF : (∀ i, i ≤ g' i) ∧ ∀ i, tailSetoid π i (g' i) := by
      refine ⟨fun i => Fin.succ_le_succ_iff.1 (hg' i ▸ hg i.succ), fun i => ?_⟩
      change π i.succ (g' i).succ
      rw [hg' i]
      exact hπ _
    rcases Fin.eq_zero_or_eq_succ (g 0) with h₀ | ⟨j, hj⟩
    · exact ⟨⟨none, g', hF⟩, Subtype.ext (funext (Fin.cases h₀.symm hg'))⟩
    · exact ⟨⟨some ⟨j, hj ▸ hπ 0⟩, g', hF⟩, Subtype.ext (funext (Fin.cases hj.symm hg'))⟩

/-- The product for a forest is the product of the classes of the edges at the point `0` and of the
other edges. -/
theorem forestClass_consForest (p : Σ _ : Option {i : Fin n // π 0 i.succ}, Forest (tailSetoid π)) :
    forestClass R φ π (consForest π p).1 =
      headClass R φ π p.1 * ringPull R (tailMap π) (forestClass R φ (tailSetoid π) p.2.1) := by
  obtain ⟨o, g⟩ := p
  rw [forestClass, List.ofFn_succ, List.prod_cons, forestClass, map_list_prod, List.map_ofFn]
  congr 1
  · rcases o with _ | i
    · exact ite_eq_left rfl
    · exact ite_eq_right (Fin.succ_ne_zero _)
  · congr 2
    funext i
    simp only [Function.comp_apply]
    change (if (g.1 i).succ = i.succ then _ else pairClass R φ π i.succ (g.1 i).succ) = _
    by_cases hi : g.1 i = i
    · rw [ite_eq_left (congrArg _ hi), ite_eq_left hi, map_one]
    · rw [ite_eq_right (fun h => hi (Fin.succ_injective _ h)), ite_eq_right hi]
      exact (ringPull_directionClass R φ (tailMap π) _
        (pointDiff_ne_zero (π := tailSetoid π) (g.2.2 i) (Ne.symm hi))).symm

end Tail

/-! ### The basis -/

/-- **The products of the classes of pairs for the forests in the blocks of `π` form a basis of the
cohomology of the space of the partition `π`**, over every commutative ring. -/
theorem exists_basis_forestClass {n : ℕ} (π : Setoid (Fin n)) :
    ∃ b : Module.Basis (Forest π) R (CohomologyRing R (TopCat.of (blockConfiguration V π))),
      ∀ g, b g = forestClass R φ π g.1 := by
  classical
  induction n with
  | zero =>
    let _ : Unique (Forest π) := ⟨⟨⟨fun i => i, fun i => i.elim0, fun i => i.elim0⟩⟩,
      fun _ => Subtype.ext (funext fun i => i.elim0)⟩
    let _ : Unique (blockConfiguration V π) := ⟨⟨⟨fun i => i.elim0, fun i => i.elim0⟩⟩,
      fun _ => Subtype.ext (funext fun i => i.elim0)⟩
    let E := contractibleRingEquiv R (TopCat.of (blockConfiguration V π))
    refine ⟨(Module.Basis.singleton (Forest π) R).map E.toLinearEquiv, fun g => ?_⟩
    rw [Module.Basis.map_apply, Module.Basis.singleton_apply]
    exact map_one E
  | succ n ih =>
    obtain ⟨b, hb⟩ := ih (tailSetoid π)
    let Ψ := LinearEquiv.ofBijective (headSum R φ π) (bijective_headSum R φ π)
    refine ⟨((Pi.basis fun _ => b).map Ψ).reindex (Equiv.ofBijective _ (bijective_consForest π)),
      fun g => ?_⟩
    obtain ⟨p, rfl⟩ := (Equiv.ofBijective _ (bijective_consForest π)).surjective g
    rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply, Pi.basis_apply,
      hb, Equiv.ofBijective_apply, forestClass_consForest]
    exact headSum_single R φ π p.1 _

end TopComb.ConfigurationCohomology
