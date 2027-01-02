module

public import SqueezedShellings.Pushing
public import TopComb.SqueezedComplexes.RelativeSpheres

/-!
# The facets of squeezed spheres and of relative squeezed spheres

Propositions and Definitions 3.1 and 3.10 and Proposition 3.11 of arXiv:2607.20717.

* `SqueezedShellings.U₁`, `SqueezedShellings.U₂`: the sets `U_1(I)` and `U_2(I)`;
  `SqueezedShellings.proposition_3_1`: the facets `F - a_k` of `S(I)`.
* `SqueezedShellings.U₁₁`, `SqueezedShellings.U₁₂`: the sets `U_11(I, J)` and `U_12(I, J)`.
* `SqueezedShellings.W₁`, `SqueezedShellings.W₂`, `SqueezedShellings.W₃`: the sets `W_1(I, J)`,
  `W_2(I, J)` and `W_3(I, J)`; `SqueezedShellings.proposition_3_10`: the facets `F - a_k` of
  `S(I, J)`.
* `SqueezedShellings.proposition_3_11`: **the matching sets**, `W_1(I, J) = U_2(J)`,
  `W_2(I, J) = U_12(I, J)`, `W_3(I, J) = U_2(I)` and `U_11(I, J) = U_1(J)`.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TopComb TopComb.Squeezed

namespace SqueezedShellings

variable {t : ℕ} {I J : Finset (Fin t → ℕ)} {a : Fin t → ℕ} {k : Fin (2 * t)}

/-- The left set of `F`: the elements `y` of `F` such that `F` contains all numbers `1, …, y`. -/
def leftSet (F : Finset ℕ) : Finset ℕ := F.filter fun y => Icc 1 y ⊆ F

/-! ### The sets of ridges -/

/-- The set `U_1(I)` of the sets `F - a_k` such that `F` is a facet of `B(I)`, `k` is even, and
`L(F, a_k)` is not a face of `B(I)`. -/
def U₁ (I : Finset (Fin t → ℕ)) : Set (Finset ℕ) :=
  {ρ | ∃ a ∈ ideal I, ∃ k : Fin (2 * t), Even ((k : ℕ) + 1) ∧
    setL (facet a) (vtx a k) ∉ ball I ∧ del (a, k) = ρ}

/-- The set `U_2(I)` of the sets `F - a_k` such that `F` is a facet of `B(I)`, `k` is odd, and
`R(F, a_k)` is not a face of `B(I)`. -/
def U₂ (I : Finset (Fin t → ℕ)) : Set (Finset ℕ) :=
  {ρ | ∃ a ∈ ideal I, ∃ k : Fin (2 * t), Odd ((k : ℕ) + 1) ∧
    setR (facet a) (vtx a k) ∉ ball I ∧ del (a, k) = ρ}

/-- The set `U_11(I, J)` of the sets `F - a_k` of `U_1(I)` with `F ∈ B(J)`. -/
def U₁₁ (I J : Finset (Fin t → ℕ)) : Set (Finset ℕ) :=
  {ρ | ∃ a ∈ ideal I, ∃ k : Fin (2 * t), Even ((k : ℕ) + 1) ∧
    setL (facet a) (vtx a k) ∉ ball I ∧ facet a ∈ ball J ∧ del (a, k) = ρ}

/-- The set `U_12(I, J)` of the sets `F - a_k` of `U_1(I)` with `F ∉ B(J)`. -/
def U₁₂ (I J : Finset (Fin t → ℕ)) : Set (Finset ℕ) :=
  {ρ | ∃ a ∈ ideal I, ∃ k : Fin (2 * t), Even ((k : ℕ) + 1) ∧
    setL (facet a) (vtx a k) ∉ ball I ∧ facet a ∉ ball J ∧ del (a, k) = ρ}

/-- The set `W_1(I, J)` of the sets `F - a_k` such that `F` is a facet of `B(I, J)`, `k` is even,
and `L(F, a_k) ∈ B(J)`. -/
def W₁ (I J : Finset (Fin t → ℕ)) : Set (Finset ℕ) :=
  {ρ | ∃ a ∈ ideal I \ ideal J, ∃ k : Fin (2 * t), Even ((k : ℕ) + 1) ∧
    setL (facet a) (vtx a k) ∈ ball J ∧ del (a, k) = ρ}

/-- The set `W_2(I, J)` of the sets `F - a_k` such that `F` is a facet of `B(I, J)`, `k` is even,
and `L(F, a_k) ∉ B(I)`. -/
def W₂ (I J : Finset (Fin t → ℕ)) : Set (Finset ℕ) :=
  {ρ | ∃ a ∈ ideal I \ ideal J, ∃ k : Fin (2 * t), Even ((k : ℕ) + 1) ∧
    setL (facet a) (vtx a k) ∉ ball I ∧ del (a, k) = ρ}

/-- The set `W_3(I, J)` of the sets `F - a_k` such that `F` is a facet of `B(I, J)`, `k` is odd,
and `R(F, a_k)` is not a facet of `B(I, J)`. -/
def W₃ (I J : Finset (Fin t → ℕ)) : Set (Finset ℕ) :=
  {ρ | ∃ a ∈ ideal I \ ideal J, ∃ k : Fin (2 * t), Odd ((k : ℕ) + 1) ∧
    setR (facet a) (vtx a k) ∉ relBall I J ∧ del (a, k) = ρ}

/-! ### Membership in terms of tuples -/

theorem one_le_of_fin (k : Fin (2 * t)) : 1 ≤ t := by have := k.isLt; omega

theorem facet_mem_relBall_iff (ht : 1 ≤ t) (ha : IsSpaced a) :
    facet a ∈ relBall I J ↔ a ∈ ideal I \ ideal J := by
  constructor
  · intro h
    obtain ⟨-, φ, hφ, hle⟩ := mem_ofFacetFinset_iff.1 h
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hφ
    exact ha.eq_of_facet_subset
      ((isInitialSet_ideal I).isAdmissible b (mem_sdiff.1 hb).1).isSpaced hle ▸ hb
  · exact fun h => mem_ofFacetFinset_iff.2 ⟨card_pos.1 (by rw [ha.card_facet]; omega), _,
      mem_image_of_mem facet h, Subset.rfl⟩

theorem setL_vtx (ha : IsAdmissible a) (hk : Even ((k : ℕ) + 1)) :
    setL (facet a) (vtx a k) = facet (neighbor (toRidge (a, k))) := by
  rw [vtx_of_even hk, setL_facet ha, toRidge_of_even hk]
  rfl

theorem setR_vtx (ha : IsAdmissible a) (hk : Odd ((k : ℕ) + 1)) :
    setR (facet a) (vtx a k) = facet (neighbor (toRidge (a, k))) := by
  rw [vtx_of_odd hk, setR_facet ha.isSpaced, toRidge_of_odd hk]
  rfl

theorem isSpaced_neighbor (ha : IsAdmissible a) (k : Fin (2 * t)) :
    IsSpaced (neighbor (toRidge (a, k))) := by
  rcases Nat.even_or_odd ((k : ℕ) + 1) with hk | hk
  · rw [toRidge_of_even hk]
    exact ha.isSpaced.pushLeft ha.one_le _
  · rw [toRidge_of_odd hk]
    exact ha.isSpaced.pushRight _

theorem setL_mem_ball_iff (ha : IsAdmissible a) (hk : Even ((k : ℕ) + 1)) :
    setL (facet a) (vtx a k) ∈ ball I ↔ neighbor (toRidge (a, k)) ∈ ideal I := by
  rw [setL_vtx ha hk, facet_mem_ball_iff (one_le_of_fin k) (isSpaced_neighbor ha k)]

theorem setR_mem_ball_iff (ha : IsAdmissible a) (hk : Odd ((k : ℕ) + 1)) :
    setR (facet a) (vtx a k) ∈ ball I ↔ neighbor (toRidge (a, k)) ∈ ideal I := by
  rw [setR_vtx ha hk, facet_mem_ball_iff (one_le_of_fin k) (isSpaced_neighbor ha k)]

/-- The facets of the boundary of a complex of tuples. -/
theorem facetsOf_boundary {A : Finset (Fin t → ℕ)} (hA : ∀ a ∈ A, IsAdmissible a) (ht : 1 ≤ t) :
    facetsOf ((ofFacetFinset (A.image facet)).pseudomanifoldBoundary (2 * t - 1)) =
      ridge '' (boundaryRidges A : Set ((Fin t → ℕ) × Fin t × Bool)) := by
  rw [pseudomanifoldBoundary_complex hA ht, facetsOf_ofFacetFinset (c := 2 * t - 1) ?_ (by omega),
    coe_image]
  intro φ hφ
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hφ
  exact card_ridge (hA _ (mem_boundaryRidges.1 hx).1).isSpaced

/-- The set `F - a_k` is a facet of the boundary if and only if the other facet that contains it
does not belong to the complex. -/
theorem del_mem_facetsOf_boundary_iff {A : Finset (Fin t → ℕ)} (hA : ∀ a ∈ A, IsAdmissible a)
    (ha : a ∈ A) (k : Fin (2 * t)) :
    del (a, k) ∈ facetsOf ((ofFacetFinset (A.image facet)).pseudomanifoldBoundary (2 * t - 1)) ↔
      neighbor (toRidge (a, k)) ∉ A := by
  rw [facetsOf_boundary hA (one_le_of_fin k)]
  constructor
  · rintro ⟨y, hy, h⟩ hn
    obtain ⟨h1, h2⟩ := mem_boundaryRidges.1 (mem_coe.1 hy)
    rw [← ridge_toRidge] at h
    have hys := (hA _ h1).isSpaced
    have h3 : a = y.1 := (eq_or_eq_neighbor hys (hA a ha).isSpaced
      (h.subset.trans (ridge_subset (toRidge (a, k))))).resolve_right fun e => h2 (e ▸ ha)
    have h4 : neighbor (toRidge (a, k)) = y.1 := (eq_or_eq_neighbor hys (hA _ hn).isSpaced
      (h.subset.trans (ridge_subset_neighbor (x := toRidge (a, k)) (hA a ha)))).resolve_right
        fun e => h2 (e ▸ hn)
    exact neighbor_ne (x := toRidge (a, k)) (hA a ha) (h4.trans h3.symm)
  · exact fun h => ⟨toRidge (a, k), mem_boundaryRidges.2 ⟨ha, h⟩, ridge_toRidge _⟩

/-- The facets of `S(I)` are sets `F - a_k`. -/
theorem exists_del_eq {A : Finset (Fin t → ℕ)} (hA : ∀ a ∈ A, IsAdmissible a) (ht : 1 ≤ t)
    {ρ : Finset ℕ}
    (h : ρ ∈ facetsOf ((ofFacetFinset (A.image facet)).pseudomanifoldBoundary (2 * t - 1))) :
    ∃ a ∈ A, ∃ k, del (a, k) = ρ := by
  rw [facetsOf_boundary hA ht] at h
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨⟨a, k⟩, rfl⟩ := toRidge_surjective x
  exact ⟨a, (mem_boundaryRidges.1 (mem_coe.1 hx)).1, k, (ridge_toRidge _).symm⟩

/-! ### Squeezed spheres -/

/-- **Proposition and Definition 3.1.** Let `F = (a_1, …, a_{2t})` be a facet of `B(I)`. Then
`F - a_k` is a facet of `S(I)` if and only if `k` is even and `L(F, a_k) ∉ B(I)`, or `k` is odd and
`R(F, a_k) ∉ B(I)`. -/
theorem proposition_3_1 (ha : a ∈ ideal I) (k : Fin (2 * t)) :
    del (a, k) ∈ facetsOf (sphere I) ↔
      (Even ((k : ℕ) + 1) ∧ setL (facet a) (vtx a k) ∉ ball I) ∨
        (Odd ((k : ℕ) + 1) ∧ setR (facet a) (vtx a k) ∉ ball I) := by
  have hA := (isInitialSet_ideal I).isAdmissible
  rw [sphere, ball, del_mem_facetsOf_boundary_iff hA ha, ← ball]
  rcases Nat.even_or_odd ((k : ℕ) + 1) with hk | hk
  · rw [setL_mem_ball_iff (hA a ha) hk]
    simp [hk, Nat.not_odd_iff_even.2 hk]
  · rw [setR_mem_ball_iff (hA a ha) hk]
    simp [hk, Nat.not_even_iff_odd.2 hk]

/-- The second part of the first case of Proposition and Definition 3.1: if `k` is even and
`L(F, a_k) ∉ B(I)`, then `a_k` belongs to the left set of `F`. -/
theorem proposition_3_1_left (ha : a ∈ ideal I) (hk : Even ((k : ℕ) + 1))
    (h : setL (facet a) (vtx a k) ∉ ball I) : vtx a k ∈ leftSet (facet a) := by
  have hI := isInitialSet_ideal I
  have hadm := hI.isAdmissible a ha
  rw [setL_mem_ball_iff hadm hk, toRidge_of_even hk] at h
  have h1 : a (pairIndex k) = 2 * (pairIndex k : ℕ) + 1 := by
    by_contra h1
    exact h ((hI.pushLeft_mem_iff ha _).2 h1)
  refine mem_filter.2 ⟨vtx_mem_facet a k, fun z hz => ?_⟩
  obtain ⟨hz, hz'⟩ := mem_Icc.1 hz
  rw [vtx_of_even hk] at hz'
  have h2 := (pairIndex k).isLt
  have h3 := hadm.eq_of_le (p := ⟨(z - 1) / 2, by omega⟩) (i := pairIndex k)
    (Fin.le_def.2 (by simp only; omega)) h1
  simp only at h3
  exact mem_facet.2 ⟨⟨(z - 1) / 2, by omega⟩, by omega⟩

/-- The facets of `S(I)` are the members of `U_1(I)` and of `U_2(I)`. -/
theorem facetsOf_sphere (ht : 1 ≤ t) (I : Finset (Fin t → ℕ)) :
    facetsOf (sphere I) = U₁ I ∪ U₂ I := by
  ext ρ
  constructor
  · intro h
    obtain ⟨a, ha, k, rfl⟩ := exists_del_eq (isInitialSet_ideal I).isAdmissible ht h
    exact ((proposition_3_1 ha k).1 h).imp (fun h' => ⟨a, ha, k, h'.1, h'.2, rfl⟩)
      fun h' => ⟨a, ha, k, h'.1, h'.2, rfl⟩
  · rintro (⟨a, ha, k, h1, h2, rfl⟩ | ⟨a, ha, k, h1, h2, rfl⟩)
    · exact (proposition_3_1 ha k).2 (.inl ⟨h1, h2⟩)
    · exact (proposition_3_1 ha k).2 (.inr ⟨h1, h2⟩)

/-- Every facet of `S(I)` is `F - a_k` for only one facet `F` of `B(I)` and one index `k`. -/
theorem del_injOn (I : Finset (Fin t → ℕ)) :
    Set.InjOn del
      {x : (Fin t → ℕ) × Fin (2 * t) | x.1 ∈ ideal I ∧ del x ∈ facetsOf (sphere I)} := by
  have hA := (isInitialSet_ideal I).isAdmissible
  have key : ∀ x : (Fin t → ℕ) × Fin (2 * t), x.1 ∈ ideal I → del x ∈ facetsOf (sphere I) →
      toRidge x ∈ boundaryRidges (ideal I) := fun x h1 h2 =>
    mem_boundaryRidges.2 ⟨h1, (del_mem_facetsOf_boundary_iff hA h1 x.2).1 h2⟩
  intro x hx y hy h
  refine toRidge_injective (ridge_injOn hA (mem_coe.2 (key x hx.1 hx.2))
    (mem_coe.2 (key y hy.1 hy.2)) ?_)
  rw [ridge_toRidge, ridge_toRidge, h]

/-- The sets `U_1(I)` and `U_2(I)` are disjoint. -/
theorem disjoint_U₁_U₂ (I : Finset (Fin t → ℕ)) : Disjoint (U₁ I) (U₂ I) := by
  refine Set.disjoint_left.2 ?_
  rintro ρ ⟨a, ha, k, h1, h2, rfl⟩ ⟨b, hb, l, h3, h4, h⟩
  have h5 := (proposition_3_1 ha k).2 (.inl ⟨h1, h2⟩)
  have h6 : (b, l) = (a, k) := del_injOn I ⟨hb, h ▸ h5⟩ ⟨ha, h5⟩ h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h6
  exact Nat.not_even_iff_odd.2 h3 h1

/-! ### Relative squeezed spheres -/

/-- **Proposition and Definition 3.10.** Let `F = (a_1, …, a_{2t})` be a facet of `B(I, J)`.
Then `F - a_k` is a facet of `S(I, J)` if and only if one of the following holds:
`k` is even and `L(F, a_k) ∈ B(J)`; `k` is even and `L(F, a_k) ∉ B(I)`; `k` is odd and
`R(F, a_k) ∉ B(I) ∖ B(J)`. The hypothesis `J ≺_p I` is not needed. -/
theorem proposition_3_10 (ha : a ∈ ideal I \ ideal J) (k : Fin (2 * t)) :
    del (a, k) ∈ facetsOf (relSphere I J) ↔
      (Even ((k : ℕ) + 1) ∧ setL (facet a) (vtx a k) ∈ ball J) ∨
      (Even ((k : ℕ) + 1) ∧ setL (facet a) (vtx a k) ∉ ball I) ∨
        (Odd ((k : ℕ) + 1) ∧ setR (facet a) (vtx a k) ∉ relBall I J) := by
  have hI := isInitialSet_ideal I
  have hA := hI.mem_of_mem_sdiff (E := ideal J)
  rw [relSphere, relBall, del_mem_facetsOf_boundary_iff hA ha, ← relBall]
  rcases Nat.even_or_odd ((k : ℕ) + 1) with hk | hk
  · rw [setL_mem_ball_iff (hA a ha) hk, setL_mem_ball_iff (hA a ha) hk]
    simp only [hk, Nat.not_odd_iff_even.2 hk, mem_sdiff, true_and, false_and, or_false]
    constructor
    · intro h
      by_cases h1 : neighbor (toRidge (a, k)) ∈ ideal J
      · exact .inl h1
      · exact .inr fun h2 => h ⟨h2, h1⟩
    · rintro (h | h) ⟨h1, h2⟩
      · exact h2 h
      · exact h h1
  · rw [setR_vtx (hA a ha) hk, facet_mem_relBall_iff (one_le_of_fin k)
      (isSpaced_neighbor (hA a ha) k)]
    simp [hk, Nat.not_even_iff_odd.2 hk]

/-- The second case of Proposition and Definition 3.10: if `k` is odd and
`R(F, a_k) ∉ B(I) ∖ B(J)`, then `R(F, a_k) ∉ B(I)`. -/
theorem proposition_3_10_right (ha : a ∈ ideal I \ ideal J) (hk : Odd ((k : ℕ) + 1)) :
    setR (facet a) (vtx a k) ∉ relBall I J ↔ setR (facet a) (vtx a k) ∉ ball I := by
  have hadm := (isInitialSet_ideal I).mem_of_mem_sdiff a ha
  rw [setR_mem_ball_iff hadm hk, setR_vtx hadm hk, facet_mem_relBall_iff (one_le_of_fin k)
    (isSpaced_neighbor hadm k), mem_sdiff, toRidge_of_odd hk]
  refine not_congr ⟨And.left, fun h => ⟨h, fun h' => (mem_sdiff.1 ha).2 ?_⟩⟩
  exact (isInitialSet_ideal J).mem_of_le _ h' a hadm (le_pushRight a _)

/-- The second part of the case `L(F, a_k) ∉ B(I)` of Proposition and Definition 3.10: then `a_k`
belongs to the left set of `F`. -/
theorem proposition_3_10_left (ha : a ∈ ideal I \ ideal J) (hk : Even ((k : ℕ) + 1))
    (h : setL (facet a) (vtx a k) ∉ ball I) : vtx a k ∈ leftSet (facet a) :=
  proposition_3_1_left (mem_sdiff.1 ha).1 hk h

/-- The facets of `S(I, J)` are the members of `W_1(I, J)`, `W_2(I, J)` and `W_3(I, J)`. -/
theorem facetsOf_relSphere (ht : 1 ≤ t) (I J : Finset (Fin t → ℕ)) :
    facetsOf (relSphere I J) = W₁ I J ∪ W₂ I J ∪ W₃ I J := by
  ext ρ
  constructor
  · intro h
    obtain ⟨a, ha, k, rfl⟩ := exists_del_eq (isInitialSet_ideal I).mem_of_mem_sdiff ht h
    rcases (proposition_3_10 ha k).1 h with h' | h' | h'
    · exact .inl (.inl ⟨a, ha, k, h'.1, h'.2, rfl⟩)
    · exact .inl (.inr ⟨a, ha, k, h'.1, h'.2, rfl⟩)
    · exact .inr ⟨a, ha, k, h'.1, h'.2, rfl⟩
  · rintro ((⟨a, ha, k, h1, h2, rfl⟩ | ⟨a, ha, k, h1, h2, rfl⟩) | ⟨a, ha, k, h1, h2, rfl⟩)
    · exact (proposition_3_10 ha k).2 (.inl ⟨h1, h2⟩)
    · exact (proposition_3_10 ha k).2 (.inr (.inl ⟨h1, h2⟩))
    · exact (proposition_3_10 ha k).2 (.inr (.inr ⟨h1, h2⟩))

/-! ### The matching sets -/

/-- **Proposition 3.11 (1).** -/
theorem W₁_eq (hJI : Prec J I) : W₁ I J = U₂ J := by
  have hI := isInitialSet_ideal I
  have hJ := isInitialSet_ideal J
  have h := exists_ridge_iff hI hJ hJI.subset_lowered
  ext ρ
  constructor
  · rintro ⟨a, ha, k, h1, h2, rfl⟩
    have hadm := hI.mem_of_mem_sdiff a ha
    rw [setL_mem_ball_iff hadm h1] at h2
    obtain ⟨y, hy, hys, h3⟩ := (h (del (a, k))).2 ⟨toRidge (a, k), mem_boundaryRidges.2
      ⟨ha, fun h3 => (mem_sdiff.1 h3).2 h2⟩, by rw [toRidge_of_even h1], h2, ridge_toRidge _⟩
    obtain ⟨⟨b, l⟩, rfl⟩ := toRidge_surjective y
    obtain ⟨hb, hn⟩ := mem_boundaryRidges.1 hy
    have hl : Odd ((l : ℕ) + 1) := by
      rcases Nat.even_or_odd ((l : ℕ) + 1) with hl | hl
      · rw [toRidge_of_even hl] at hys
        exact absurd hys (by simp)
      · exact hl
    exact ⟨b, hb, l, hl, fun h4 => hn ((setR_mem_ball_iff (hJ.isAdmissible b hb) hl).1 h4),
      (ridge_toRidge _).symm.trans h3⟩
  · rintro ⟨b, hb, l, h1, h2, rfl⟩
    rw [setR_mem_ball_iff (hJ.isAdmissible b hb) h1] at h2
    obtain ⟨y, hy, hys, hyn, h3⟩ := (h (del (b, l))).1 ⟨toRidge (b, l), mem_boundaryRidges.2
      ⟨hb, h2⟩, by rw [toRidge_of_odd h1], ridge_toRidge _⟩
    obtain ⟨⟨a, k⟩, rfl⟩ := toRidge_surjective y
    have ha := (mem_boundaryRidges.1 hy).1
    have hk : Even ((k : ℕ) + 1) := by
      rcases Nat.even_or_odd ((k : ℕ) + 1) with hk | hk
      · exact hk
      · rw [toRidge_of_odd hk] at hys
        exact absurd hys (by simp)
    exact ⟨a, ha, k, hk, (setL_mem_ball_iff (hI.mem_of_mem_sdiff a ha) hk).2 hyn,
      (ridge_toRidge _).symm.trans h3⟩

/-- **Proposition 3.11 (2).** The hypothesis `J ≺_p I` is not needed. -/
theorem W₂_eq (ht : 1 ≤ t) (I J : Finset (Fin t → ℕ)) : W₂ I J = U₁₂ I J := by
  ext ρ
  have h : ∀ a ∈ ideal I, (facet a ∈ ball J ↔ a ∈ ideal J) := fun a ha =>
    facet_mem_ball_iff ht ((isInitialSet_ideal I).isAdmissible a ha).isSpaced
  constructor
  · rintro ⟨a, ha, k, h1, h2, h3⟩
    obtain ⟨ha, haJ⟩ := mem_sdiff.1 ha
    exact ⟨a, ha, k, h1, h2, fun h4 => haJ ((h a ha).1 h4), h3⟩
  · rintro ⟨a, ha, k, h1, h2, haJ, h3⟩
    exact ⟨a, mem_sdiff.2 ⟨ha, fun h4 => haJ ((h a ha).2 h4)⟩, k, h1, h2, h3⟩

/-- **Proposition 3.11 (3).** -/
theorem W₃_eq (hJI : Prec J I) : W₃ I J = U₂ I := by
  have hI := isInitialSet_ideal I
  ext ρ
  constructor
  · rintro ⟨a, ha, k, h1, h2, h3⟩
    exact ⟨a, (mem_sdiff.1 ha).1, k, h1, (proposition_3_10_right ha h1).1 h2, h3⟩
  · rintro ⟨a, ha, k, h1, h2, h3⟩
    have hadm := hI.isAdmissible a ha
    have ha' : a ∈ ideal I \ ideal J := mem_sdiff.2 ⟨ha, fun haJ => h2 ?_⟩
    · exact ⟨a, ha', k, h1, (proposition_3_10_right ha' h1).2 h2, h3⟩
    · rw [setR_mem_ball_iff hadm h1, toRidge_of_odd h1]
      have h4 := (hI.mem_lowered_iff hadm).1 (hJI.subset_lowered haJ)
      rw [raiseFrom_zero] at h4
      exact hI.mem_of_le _ h4 _ (hadm.pushRight _) (pushRight_le a _)

/-- **Proposition 3.11 (4).** -/
theorem U₁₁_eq (ht : 1 ≤ t) (hJI : Prec J I) : U₁₁ I J = U₁ J := by
  have hI := isInitialSet_ideal I
  have hJ := isInitialSet_ideal J
  have key : ∀ a ∈ ideal J, ∀ k : Fin (2 * t), Even ((k : ℕ) + 1) →
      (setL (facet a) (vtx a k) ∉ ball I ↔ setL (facet a) (vtx a k) ∉ ball J) := by
    intro a ha k hk
    have hadm := hJ.isAdmissible a ha
    rw [setL_mem_ball_iff hadm hk, setL_mem_ball_iff hadm hk, toRidge_of_even hk]
    exact not_congr ((hI.pushLeft_mem_iff (hJI.subset ha) _).trans
      (hJ.pushLeft_mem_iff ha _).symm)
  ext ρ
  constructor
  · rintro ⟨a, ha, k, h1, h2, haJ, h3⟩
    have haJ := (facet_mem_ball_iff ht (hI.isAdmissible a ha).isSpaced).1 haJ
    exact ⟨a, haJ, k, h1, (key a haJ k h1).1 h2, h3⟩
  · rintro ⟨a, ha, k, h1, h2, h3⟩
    exact ⟨a, hJI.subset ha, k, h1, (key a ha k h1).2 h2,
      (facet_mem_ball_iff ht (hJ.isAdmissible a ha).isSpaced).2 ha, h3⟩

/-- **Proposition 3.11. The matching sets.** For `J ≺_p I`, the four equalities
`W_1(I, J) = U_2(J)`, `W_2(I, J) = U_12(I, J)`, `W_3(I, J) = U_2(I)` and `U_11(I, J) = U_1(J)`
hold. -/
theorem proposition_3_11 (ht : 1 ≤ t) (hJI : Prec J I) :
    W₁ I J = U₂ J ∧ W₂ I J = U₁₂ I J ∧ W₃ I J = U₂ I ∧ U₁₁ I J = U₁ J :=
  ⟨W₁_eq hJI, W₂_eq ht I J, W₃_eq hJI, U₁₁_eq ht hJI⟩

end SqueezedShellings
