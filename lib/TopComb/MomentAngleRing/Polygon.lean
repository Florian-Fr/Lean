module

public import TopComb.MomentAngleRing.SeparatingPairs
public import TopComb.PolyhedralProducts.EulerCharacteristic

/-!
# Nonzero products for polygons

The boundary of a polygon with `m + 3` vertices, `m > 0`, has two vertices that do not span an edge.
They form a separating pair, so that the cohomology ring of the moment-angle complex contains
classes of the degrees `3` and `m + 2` with nonzero product, with coefficients in any field. The
degree `m + 5` of the product is the dimension of the moment-angle complex, which is a closed
manifold. For the triangle, `m = 0`, the moment-angle complex is the sphere of dimension `5`, and
all products of classes of positive degree vanish.

## Main statements

* `TopComb.MomentAngleRing.cohomologyPart_mul_polygon_ne_bot`: nonzero products for the pairs of
  vertices `0`, `k` with `2 ≤ k ≤ m + 1`.
* `TopComb.MomentAngleRing.exists_mul_ne_zero_polygon`: classes of the degrees `3` and `m + 2` with
  nonzero product.
* `TopComb.MomentAngleRing.isFlag_polygon`: polygons with at least four vertices are flag complexes.
* `TopComb.MomentAngleRing.mul_eq_zero_triangle`: vanishing of the products for the triangle.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory TauCeti TopologicalSpace TopComb.PolyhedralProducts Module

namespace TopComb.MomentAngleRing

/-! ### Homogeneous classes -/

section Homogeneous

variable {ι : Type} [DecidableEq ι] [Fintype ι] {K : PreAbstractSimplicialComplex ι} {R : Type}
  [CommRing R] {I J : Finset ι}

omit [Fintype ι] in
/-- If the products of the parts for `I` and `J` are not all zero, then there are homogeneous
classes of these parts with nonzero product. -/
theorem exists_homogeneous_mul_ne_zero (h : cohomologyPart R (resetClosed_momentAngleComplex K) I *
      cohomologyPart R (resetClosed_momentAngleComplex K) J ≠ ⊥) :
    ∃ p q, ∃ y ∈ degreePart R (resetClosed_momentAngleComplex K) I p,
      ∃ z ∈ degreePart R (resetClosed_momentAngleComplex K) J q,
        cohomologyOf p y * cohomologyOf q z ≠ 0 := by
  classical
  by_contra h'
  push Not at h'
  refine h (eq_bot_iff.mpr (Submodule.mul_le.mpr fun y hy z hz => (Submodule.mem_bot R).mpr ?_))
  rw [mem_cohomologyPart_iff_forall_degree] at hy hz
  rw [← DirectSum.sum_support_of y, ← DirectSum.sum_support_of z, Finset.sum_mul_sum]
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
  exact h' p q (y p) (cohomologyOf_mem_cohomologyPart.mp (hy p)) (z q)
    (cohomologyOf_mem_cohomologyPart.mp (hz q))

/-- A nonzero class of the part for `J` has the degree `j + |J|`, where `j ≤ d` if the faces of
`K_J` have at most `d` elements, and `j > 0` if `K_J` has a face. -/
theorem exists_degree_of_ne_zero [IsDomain R] [IsPrincipalIdealRing R] {n d : ℕ}
    {y : CohomologyGroup R (TopCat.of (momentAngleComplex K)) n}
    (hy : y ∈ degreePart R (resetClosed_momentAngleComplex K) J n) (h : y ≠ 0)
    (hd : ∀ σ ∈ K, σ ⊆ J → σ.card ≤ d) :
    ∃ j ≤ d, n = j + J.card ∧ ((∃ σ ∈ K, σ ⊆ J) → 0 < j) := by
  have h₀ : ¬ ∀ j, n = j + J.card →
      Subsingleton (AugmentedCohomology (fullSubcomplexOn K J) R j) := fun h' => by
    rw [degreePart_eq_bot_of_subsingleton h', Submodule.mem_bot] at hy
    exact h hy
  push Not at h₀
  obtain ⟨j, hj, hn⟩ := h₀
  refine ⟨j, ?_, hj, ?_⟩
  · by_contra hjd
    refine not_subsingleton_iff_nontrivial.mpr hn (subsingleton_augmentedCohomology_of_card_le R _
      (fun σ hσ => ?_) (not_le.mp hjd))
    have := hd _ hσ (Finset.map_subtype_subset σ)
    rwa [Finset.card_map] at this
  · rintro ⟨σ, hσ, hσJ⟩
    by_contra hj₀
    obtain rfl := Nat.eq_zero_of_not_pos hj₀
    refine not_subsingleton_iff_nontrivial.mpr hn (subsingleton_augmentedCohomology_zero R _
      (σ := σ.subtype (· ∈ J)) ?_)
    change Finset.map _ _ ∈ K
    rwa [Finset.subtype_map_of_mem fun i hi => hσJ hi]

end Homogeneous

/-! ### Polygons -/

variable {m : ℕ}

theorem singleton_mem_polygon (i : Fin (m + 3)) : {i} ∈ polygon m :=
  mem_polygon.mpr ⟨Finset.singleton_nonempty i, i, by simp [polygonEdge]⟩

theorem pair_mem_polygon (i : Fin (m + 3)) : {i, i + 1} ∈ polygon m :=
  mem_polygon.mpr ⟨Finset.insert_nonempty _ _, i, subset_rfl⟩

theorem card_le_two_of_mem_polygon {σ : Finset (Fin (m + 3))} (hσ : σ ∈ polygon m) :
    σ.card ≤ 2 := by
  obtain ⟨-, j, hj⟩ := mem_polygon.mp hσ
  exact (Finset.card_le_card hj).trans (card_polygonEdge j).le

/-- Two vertices of an edge of the polygon have consecutive numbers, or they are the first and the
last vertex. -/
theorem val_of_pair_mem_polygon {i j : Fin (m + 3)} (h : {i, j} ∈ polygon m) (hij : i < j) :
    j.1 = i.1 + 1 ∨ (i.1 = 0 ∧ j.1 = m + 2) := by
  obtain ⟨-, l, hl⟩ := mem_polygon.mp h
  have h₁ := mem_polygonEdge_iff_val.mp (hl (Finset.mem_insert_self i _))
  have h₂ := mem_polygonEdge_iff_val.mp
    (hl (Finset.mem_insert_of_mem (Finset.mem_singleton_self j)))
  have h₃ : i.1 < j.1 := hij
  have h₄ := l.2
  split_ifs at h₁ h₂ <;> omega

/-- The boundary of a polygon with at least four vertices is a flag complex. -/
theorem isFlag_polygon (hm : 0 < m) : (polygon m).IsFlag := by
  rw [PreAbstractSimplicialComplex.isFlag_iff]
  intro σ hσ h
  rcases le_or_gt σ.card 2 with hc | hc
  · exact h hσ subset_rfl hc
  exfalso
  obtain ⟨j, hj⟩ : ((σ.erase (σ.min' hσ)).erase (σ.max' hσ)).Nonempty := by
    rw [← Finset.card_pos]
    have h₁ := Finset.pred_card_le_card_erase (s := σ) (a := σ.min' hσ)
    have h₂ := Finset.pred_card_le_card_erase (s := σ.erase (σ.min' hσ)) (a := σ.max' hσ)
    omega
  obtain ⟨hj₁, hj⟩ := Finset.mem_erase.mp hj
  obtain ⟨hj₂, hj⟩ := Finset.mem_erase.mp hj
  have h₁ : σ.min' hσ < j := lt_of_le_of_ne (σ.min'_le j hj) hj₂.symm
  have h₂ : j < σ.max' hσ := lt_of_le_of_ne (σ.le_max' j hj) hj₁
  have hpair {i k : Fin (m + 3)} (hi : i ∈ σ) (hk : k ∈ σ) : {i, k} ∈ polygon m :=
    h (Finset.insert_nonempty _ _)
      (Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hk)) Finset.card_le_two
  have e₁ := val_of_pair_mem_polygon (hpair (σ.min'_mem hσ) hj) h₁
  have e₂ := val_of_pair_mem_polygon (hpair hj (σ.max'_mem hσ)) h₂
  have e₃ := val_of_pair_mem_polygon (hpair (σ.min'_mem hσ) (σ.max'_mem hσ)) (h₁.trans h₂)
  rw [Fin.lt_def] at h₁ h₂
  have := (σ.max' hσ).2
  omega

/-- The first vertex and the vertex `k` with `2 ≤ k ≤ m + 1` form a separating pair of the polygon:
the products of the parts for the pair and for its complement are not all zero, for coefficients in
any field. -/
theorem cohomologyPart_mul_polygon_ne_bot (F : Type) [Field F] {k : Fin (m + 3)} (hk : 2 ≤ k.1)
    (hk' : k.1 ≤ m + 1) :
    cohomologyPart F (resetClosed_momentAngleComplex (polygon m)) {0, k} *
      cohomologyPart F (resetClosed_momentAngleComplex (polygon m)) {0, k}ᶜ ≠ ⊥ := by
  let e (i : ℕ) (hi : i < m + 3) : Fin (m + 3) := ⟨i, hi⟩
  have hstep (i : ℕ) (hi : i + 1 < m + 3) : {e i (by omega), e (i + 1) hi} ∈ polygon m := by
    have := pair_mem_polygon (e i (by omega))
    have h : e i (by omega) + 1 = e (i + 1) hi := Fin.ext (by
      rw [Fin.val_add_one_of_lt (by rw [Fin.lt_def, Fin.val_last]; change i < m + 2; omega)])
    rwa [h] at this
  have hlast : {e 0 (by omega), e (m + 2) (by omega)} ∈ polygon m := by
    have := pair_mem_polygon (e (m + 2) (by omega))
    have h : e (m + 2) (by omega) + 1 = e 0 (by omega) := Fin.last_add_one (m + 2)
    rwa [h, Finset.pair_comm] at this
  have hmem {i : Fin (m + 3)} : i ∈ ({0, k}ᶜ : Finset (Fin (m + 3))) ↔ i.1 ≠ 0 ∧ i.1 ≠ k.1 := by
    rw [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff, Fin.ext_iff]
    rfl
  have hpath (n : ℕ) (hn : n + 1 < m + 3) : Relation.ReflTransGen (fun i j => {i, j} ∈ polygon m ∧
      j ∈ insert k ({0, k}ᶜ : Finset (Fin (m + 3)))) (e 1 (by omega)) (e (n + 1) hn) := by
    induction n with
    | zero => exact .refl
    | succ n ih =>
      refine (ih (by omega)).tail ⟨hstep (n + 1) hn, ?_⟩
      by_cases h : e (n + 1 + 1) hn = k
      · exact h ▸ Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hmem.mpr ⟨by change n + 1 + 1 ≠ 0; omega,
          fun h' => h (Fin.ext h')⟩)
  refine cohomologyPart_mul_ne_bot_of_separating F (u := 0) (v := k) (a := e 1 (by omega))
    (b := e (m + 2) (by omega)) (A := {i | 0 < i.1 ∧ i.1 < k.1}) (fun h => ?_) (fun h => ?_)
      (fun h => (hmem.mp h).1 rfl) (fun h => (hmem.mp h).2 rfl) (fun i hi => ?_)
        (fun i hi j hj hj' h => ?_) ?_ ?_ (singleton_mem_polygon _) ?_ (hpath (m + 1) (by omega))
  · have h₁ := val_of_pair_mem_polygon h (by rw [Fin.lt_def]; change 0 < k.1; omega)
    change k.1 = 0 + 1 ∨ (0 = 0 ∧ k.1 = m + 2) at h₁
    omega
  · have := congrArg Fin.val h
    change 0 = k.1 at this
    omega
  · have := (Finset.mem_filter.mp hi).2
    exact hmem.mpr ⟨by omega, by omega⟩
  · have h₁ := (Finset.mem_filter.mp hi).2
    have h₂ := hmem.mp hj
    have h₃ : ¬ (0 < j.1 ∧ j.1 < k.1) := fun h => hj' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have h₄ := val_of_pair_mem_polygon h (by rw [Fin.lt_def]; omega)
    omega
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change 0 < 1 ∧ 1 < k.1; omega⟩
  · intro h
    have := (Finset.mem_filter.mp h).2
    change 0 < m + 2 ∧ m + 2 < k.1 at this
    omega
  · refine Relation.ReflTransGen.tail (b := e 0 (by omega)) (.single ⟨?_, ?_⟩) ⟨hlast, ?_⟩
    · rw [Finset.pair_comm]
      exact hstep 0 (by omega)
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hmem.mpr ⟨by change m + 2 ≠ 0; omega,
        by change m + 2 ≠ k.1; omega⟩)

/-- **Nonzero products for polygons.** For the boundary of a polygon with `m + 3 ≥ 4` vertices and
every field there are classes of the degrees `3` and `m + 2` in the cohomology of the moment-angle
complex with nonzero product. -/
theorem exists_mul_ne_zero_polygon (F : Type) [Field F] (hm : 0 < m) :
    ∃ (y : CohomologyGroup F (TopCat.of (momentAngleComplex (polygon m))) 3)
      (z : CohomologyGroup F (TopCat.of (momentAngleComplex (polygon m))) (m + 2)),
        cohomologyOf 3 y * cohomologyOf (m + 2) z ≠ 0 := by
  let k : Fin (m + 3) := ⟨2, by omega⟩
  have h0k : (0 : Fin (m + 3)) ≠ k := fun h => by
    have := congrArg Fin.val h
    change 0 = 2 at this
    omega
  obtain ⟨p, q, y, hy, z, hz, h⟩ := exists_homogeneous_mul_ne_zero
    (cohomologyPart_mul_polygon_ne_bot F (k := k) le_rfl (by change 2 ≤ m + 1; omega))
  have hy₀ : y ≠ 0 := fun h' => h (by rw [h', map_zero, zero_mul])
  have hz₀ : z ≠ 0 := fun h' => h (by rw [h', map_zero, mul_zero])
  have hcard : ({0, k} : Finset (Fin (m + 3))).card = 2 := Finset.card_pair h0k
  have hcard' : ({0, k}ᶜ : Finset (Fin (m + 3))).card = m + 1 := by
    rw [Finset.card_compl, hcard, Fintype.card_fin]
    omega
  obtain ⟨j₁, -, hp, hj₁⟩ := exists_degree_of_ne_zero hy hy₀
    fun σ hσ _ => card_le_two_of_mem_polygon hσ
  obtain ⟨j₂, -, hq, hj₂⟩ := exists_degree_of_ne_zero hz hz₀
    fun σ hσ _ => card_le_two_of_mem_polygon hσ
  have hj₁ := hj₁ ⟨{0}, singleton_mem_polygon 0, by simp⟩
  have hj₂ := hj₂ ⟨{⟨1, by omega⟩}, singleton_mem_polygon _, by
    rw [Finset.singleton_subset_iff, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff, Fin.ext_iff]
    change ¬ (1 = 0 ∨ 1 = 2)
    omega⟩
  have hyz := mul_mem_cohomologyPart (cohomologyOf_mem_cohomologyPart.mpr hy)
    (cohomologyOf_mem_cohomologyPart.mpr hz)
  obtain ⟨w, hw⟩ : ∃ w : CohomologyGroup F (TopCat.of (momentAngleComplex (polygon m))) (p + q),
      cohomologyOf p y * cohomologyOf q z = cohomologyOf (p + q) w :=
    ⟨_, DirectSum.of_mul_of y z⟩
  rw [hw, cohomologyOf_mem_cohomologyPart] at hyz
  obtain ⟨j, hj, hpq, -⟩ := exists_degree_of_ne_zero hyz
    (fun h' => h (by rw [hw, h', map_zero])) fun σ hσ _ => card_le_two_of_mem_polygon hσ
  rw [Finset.union_compl, Finset.card_univ, Fintype.card_fin] at hpq
  rw [hcard] at hp
  rw [hcard'] at hq
  obtain rfl : p = 3 := by omega
  obtain rfl : q = m + 2 := by omega
  exact ⟨y, z, h⟩

/-- The boundary of the triangle is the skeleton of dimension `1` of a simplex with three
vertices. -/
theorem polygon_zero_eq_skeleton :
    polygon 0 =
      (⊤ : AbstractSimplicialComplex (Fin 3)).toPreAbstractSimplicialComplex.skeleton 1 := by
  ext σ
  constructor
  · exact fun hσ => PreAbstractSimplicialComplex.mem_skeleton.mpr
      ⟨(mem_polygon.mp hσ).1, card_le_two_of_mem_polygon hσ⟩
  · intro hσ
    obtain ⟨h₁, h₂⟩ := PreAbstractSimplicialComplex.mem_skeleton.mp hσ
    have h₁ : σ.Nonempty := h₁
    refine mem_polygon.mpr ⟨h₁, ?_⟩
    have key : ∀ σ : Finset (Fin 3), σ.card ≤ 2 → ∃ j, σ ⊆ ({j, j + 1} : Finset (Fin 3)) := by
      decide
    exact key σ h₂

/-- For the boundary of the triangle all products of classes of positive degree in the cohomology of
the moment-angle complex vanish. The coefficients are a principal ideal domain. -/
theorem mul_eq_zero_triangle {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (y : CohomologyGroup R (TopCat.of (momentAngleComplex (polygon 0))) p)
    (z : CohomologyGroup R (TopCat.of (momentAngleComplex (polygon 0))) q) :
    cohomologyOf p y * cohomologyOf q z = 0 := by
  have key (K : PreAbstractSimplicialComplex (Fin 3))
      (hK : K = (⊤ : AbstractSimplicialComplex (Fin 3)).toPreAbstractSimplicialComplex.skeleton 1)
      (y : CohomologyGroup R (TopCat.of (momentAngleComplex K)) p)
      (z : CohomologyGroup R (TopCat.of (momentAngleComplex K)) q) :
      cohomologyOf p y * cohomologyOf q z = 0 := by
    subst hK
    exact mul_eq_zero_skeleton_top 1 hp hq y z
  exact key _ polygon_zero_eq_skeleton y z

end TopComb.MomentAngleRing
