module

public import SqueezedShellings.Ridges

/-!
# The generalized shelling order of a squeezed sphere

Definition 3.2, Remark 3.3 and Theorems 3.4 and 3.5 of arXiv:2607.20717.

* `SqueezedShellings.sphereLT`: the order `<_{tot,RL}` of the sets `F - a_k`.
* `SqueezedShellings.isStrictTotalOrder_sphereLT`: it is a strict total order on the facets of
  `S(I)`.
* `SqueezedShellings.theorem_3_5`: **it is a shelling order of the facets of `S(I)`** for every
  total order `<_{tot}` that extends `<_p`. The restriction faces are determined.
* `SqueezedShellings.theorem_3_4`: the case `<_{RL,RL}`.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TopComb TopComb.Squeezed

namespace SqueezedShellings

variable {t : ℕ} {I J : Finset (Fin t → ℕ)} {a b : Fin t → ℕ}
  {tot : (Fin t → ℕ) → (Fin t → ℕ) → Prop} {x y : (Fin t → ℕ) × Fin (2 * t)}

/-- The number `r = min {j : a_i = b_i for all i ≥ j}` of two facets `F = (a_1, …, a_{2t})` and
`G = (b_1, …, b_{2t})`. -/
noncomputable def agreeIndex (a b : Fin t → ℕ) : ℕ :=
  sInf {j | ∀ i : Fin (2 * t), j ≤ i + 1 → vtx a i = vtx b i}

/-- **Definition 3.2. The order `<_{tot,RL}`.** Let `x` and `y` describe the sets `F - a_k` and
`G - b_ℓ`. Then `sphereLT tot y x` means that `(G - b_ℓ) <_{tot,RL} (F - a_k)`. The indices `k` and
`ℓ` of the paper are `x.2 + 1` and `y.2 + 1`. -/
def sphereLT (tot : (Fin t → ℕ) → (Fin t → ℕ) → Prop) (y x : (Fin t → ℕ) × Fin (2 * t)) : Prop :=
  let k : ℕ := x.2 + 1
  let l : ℕ := y.2 + 1
  let r := agreeIndex x.1 y.1
  (Odd k ∧ Even l) ∨
  (Even k ∧ Even l ∧ tot y.1 x.1) ∨
  (Even k ∧ Even l ∧ y.1 = x.1 ∧ k < l) ∨
  (Odd k ∧ Odd l ∧ k = l ∧ r ≤ k ∧ RevLex y.1 x.1) ∨
  (Odd k ∧ Odd l ∧ k < l ∧ r ≤ k) ∨
  (Odd k ∧ Odd l ∧ r ≤ l ∧ k < r) ∨
  (Odd k ∧ Odd l ∧ k < r ∧ l < r ∧ RevLex x.1 y.1)

/-- The index `k`, if it is odd, is at least `r` if and only if the tuples agree from the pair of
`a_k` on. -/
theorem agreeIndex_le_iff {k : Fin (2 * t)} (hk : Odd ((k : ℕ) + 1)) :
    agreeIndex a b ≤ k + 1 ↔ AgreeFrom (pairIndex k) b a := by
  have hk := Nat.odd_iff.1 hk
  have h1 : agreeIndex a b ≤ k + 1 ↔
      ∀ i : Fin (2 * t), (k : ℕ) + 1 ≤ i + 1 → vtx a i = vtx b i := by
    refine ⟨fun h i hi => ?_, fun h => Nat.sInf_le h⟩
    exact Nat.sInf_mem (s := {j | ∀ i : Fin (2 * t), j ≤ i + 1 → vtx a i = vtx b i})
      ⟨2 * t + 1, fun i hi => by have := i.isLt; omega⟩ i (h.trans hi)
  rw [h1]
  constructor
  · intro h p hp
    have hp := Fin.le_def.1 hp
    simp only [pairIndex] at hp
    have h2 := h ⟨2 * p, by omega⟩ (by simp only; omega)
    rw [vtx_of_odd ⟨p, rfl⟩, vtx_of_odd ⟨p, rfl⟩, show pairIndex (⟨2 * p, by omega⟩ : Fin (2 * t)) =
      p from Fin.ext (by simp only [pairIndex]; omega)] at h2
    exact h2.symm
  · intro h i hi
    rw [vtx, vtx, h ⟨i / 2, by omega⟩ (Fin.le_def.2 (by simp only [pairIndex]; omega))]

/-- The order of Definition 3.2 is the order `TopComb.Squeezed.ridgeLT`. -/
theorem sphereLT_iff : sphereLT tot y x ↔ ridgeLT tot (toRidge y) (toRidge x) := by
  obtain ⟨a, k⟩ := x
  obtain ⟨b, l⟩ := y
  rcases Nat.even_or_odd ((k : ℕ) + 1) with hk | hk <;>
    rcases Nat.even_or_odd ((l : ℕ) + 1) with hl | hl
  · have hk' := Nat.even_iff.1 hk
    have hl' := Nat.even_iff.1 hl
    rw [toRidge_of_even hk, toRidge_of_even hl, ridgeLT_true_true rfl rfl]
    simp only [sphereLT, hk, hl, Nat.not_odd_iff_even.2 hk, false_and, true_and, or_false,
      false_or]
    refine or_congr Iff.rfl (and_congr Iff.rfl ?_)
    rw [Fin.lt_def]
    simp only [pairIndex]
    omega
  · rw [toRidge_of_even hk, toRidge_of_odd hl]
    refine iff_of_false ?_ (not_ridgeLT_false_true rfl rfl)
    simp [sphereLT, Nat.not_odd_iff_even.2 hk, Nat.not_even_iff_odd.2 hl]
  · rw [toRidge_of_odd hk, toRidge_of_even hl]
    exact iff_of_true (.inl ⟨hk, hl⟩) (ridgeLT_true_false rfl rfl)
  · have hk' := Nat.odd_iff.1 hk
    have hl' := Nat.odd_iff.1 hl
    rw [toRidge_of_odd hk, toRidge_of_odd hl, ridgeLT_false_false rfl rfl]
    simp only [sphereLT, hk, hl, Nat.not_even_iff_odd.2 hk, Nat.not_even_iff_odd.2 hl, false_and,
      true_and, and_false, false_or, ← agreeIndex_le_iff hk, ← agreeIndex_le_iff hl, not_le]
    have h1 : (k : ℕ) + 1 < l + 1 ↔ pairIndex k < pairIndex l := by
      rw [Fin.lt_def]
      simp only [pairIndex]
      omega
    have h2 : (k : ℕ) + 1 = l + 1 ↔ pairIndex k = pairIndex l := by
      rw [Fin.ext_iff]
      simp only [pairIndex]
      omega
    rw [← h1, ← h2]
    refine or_congr (and_congr_right fun h => ?_) Iff.rfl
    rw [h]

/-- The pairs `(F, k)` such that `F` is a facet of `B(I)` and `F - a_k` is a facet of `S(I)`. -/
def sphereIndex (I : Finset (Fin t → ℕ)) : Set ((Fin t → ℕ) × Fin (2 * t)) :=
  {x | x.1 ∈ ideal I ∧ del x ∈ facetsOf (sphere I)}

theorem mem_sphereIndex : x ∈ sphereIndex I ↔ toRidge x ∈ boundaryRidges (ideal I) := by
  rw [mem_boundaryRidges]
  exact and_congr_right fun h =>
    del_mem_facetsOf_boundary_iff (isInitialSet_ideal I).isAdmissible h x.2

/-- A total order of `𝓕^{[1,n]}_{2t}` that extends `<_p` restricts to such an order of `𝓕(I)`. -/
theorem isLinearExtension_ideal {n : ℕ} (hI : I ⊆ family n t)
    (h : IsLinearExtension (family n t) tot) : IsLinearExtension (ideal I) tot :=
  h.mono (ideal_subset_family hI)

/-- **The order `<_{tot,RL}` is a strict total order** of the facets of `S(I)`. -/
theorem isStrictTotalOrder_sphereLT (h : IsLinearExtension (ideal I) tot) :
    IsStrictTotalOrder (sphereIndex I) fun y x => sphereLT tot y.1 x.1 :=
  have h1 := isStrictTotalOrder_ridgeLT h
  { irrefl := fun x h2 => h1.irrefl ⟨_, mem_sphereIndex.1 x.2⟩ (sphereLT_iff.1 h2)
    trans := fun x y z h2 h3 => sphereLT_iff.2 (h1.trans ⟨_, mem_sphereIndex.1 x.2⟩
      ⟨_, mem_sphereIndex.1 y.2⟩ ⟨_, mem_sphereIndex.1 z.2⟩ (sphereLT_iff.1 h2) (sphereLT_iff.1 h3))
    trichotomous := fun x y h2 h3 => Subtype.ext (toRidge_injective (Subtype.mk.inj
      (h1.trichotomous ⟨_, mem_sphereIndex.1 x.2⟩ ⟨_, mem_sphereIndex.1 y.2⟩
        (fun h4 => h2 (sphereLT_iff.2 h4)) fun h4 => h3 (sphereLT_iff.2 h4)))) }

/-- **Remark 3.3.** In the order `<_{tot,RL}`, the facets that belong to `U_1(I)` come before the
facets that belong to `U_2(I)`. -/
theorem remark_3_3 (hx : x ∈ sphereIndex I) (hy : y ∈ sphereIndex I) (hx' : del x ∈ U₂ I)
    (hy' : del y ∈ U₁ I) : sphereLT tot y x := by
  obtain ⟨b, hb, l, hl, h1, h2⟩ := hy'
  obtain ⟨a, ha, k, hk, h3, h4⟩ := hx'
  obtain rfl := del_injOn I ⟨hb, h2 ▸ hy.2⟩ hy h2
  obtain rfl := del_injOn I ⟨ha, h4 ▸ hx.2⟩ hx h4
  exact .inl ⟨hk, hl⟩

/-- The restriction face of the facet `F - a_k` of `S(I)` in the order `<_{tot,RL}`. If `k` is even,
it consists of the vertices `a_i` with `i > k` and `i` even. If `k` is odd, it consists of the
vertices `a_i` with `i ≤ k + 1` and `i` even, of the vertices `a_i` with `i > k` and `i` odd, and of
the vertices `a_i = a_k + (i - k)` with `i > k + 1` and `i` even. -/
def sphereRestriction (x : (Fin t → ℕ) × Fin (2 * t)) : Finset ℕ :=
  (univ.filter fun i : Fin (2 * t) =>
    (Even ((x.2 : ℕ) + 1) ∧ Even ((i : ℕ) + 1) ∧ x.2 < i) ∨
    (Odd ((x.2 : ℕ) + 1) ∧ Even ((i : ℕ) + 1) ∧ (i : ℕ) ≤ x.2 + 1) ∨
    (Odd ((x.2 : ℕ) + 1) ∧ Odd ((i : ℕ) + 1) ∧ x.2 < i) ∨
    (Odd ((x.2 : ℕ) + 1) ∧ Even ((i : ℕ) + 1) ∧ x.2 < i ∧
      vtx x.1 i = vtx x.1 x.2 + (i - x.2 : ℕ))).image (vtx x.1)

theorem sphereRestriction_eq (x : (Fin t → ℕ) × Fin (2 * t)) :
    sphereRestriction x = sphereFace (toRidge x) := by
  obtain ⟨a, k⟩ := x
  have key : ∀ (P : Fin (2 * t) → Prop) (v : ℕ), (∃ i, P i ∧ vtx a i = v) ↔
      (∃ p : Fin t, P ⟨2 * p, by omega⟩ ∧ a p = v) ∨
        ∃ p : Fin t, P ⟨2 * p + 1, by omega⟩ ∧ a p + 1 = v := by
    intro P v
    constructor
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.even_or_odd ((i : ℕ) + 1) with h | h
      · have h' := Nat.even_iff.1 h
        refine .inr ⟨pairIndex i, ?_, (vtx_of_even h).symm⟩
        rwa [show (⟨2 * (pairIndex i : ℕ) + 1, by omega⟩ : Fin (2 * t)) = i from Fin.ext (by
          simp only [pairIndex]; omega)]
      · have h' := Nat.odd_iff.1 h
        refine .inl ⟨pairIndex i, ?_, (vtx_of_odd h).symm⟩
        rwa [show (⟨2 * (pairIndex i : ℕ), by omega⟩ : Fin (2 * t)) = i from Fin.ext (by
          simp only [pairIndex]; omega)]
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · refine ⟨_, hp, (vtx_of_odd ⟨p, rfl⟩).trans (congrArg a (Fin.ext ?_))⟩
        simp only [pairIndex]
        omega
      · refine ⟨_, hp, (vtx_of_even ⟨p + 1, by simp only; omega⟩).trans
          (congrArg (a · + 1) (Fin.ext ?_))⟩
        simp only [pairIndex]
        omega
  have hv : ∀ p : Fin t, vtx a ⟨2 * p + 1, by omega⟩ = a p + 1 := fun p =>
    (vtx_of_even ⟨p + 1, by simp only; omega⟩).trans (congrArg (a · + 1) (Fin.ext (by
      simp only [pairIndex]; omega)))
  ext v
  rw [sphereRestriction, mem_image]
  simp only [mem_filter, mem_univ, true_and]
  rw [key]
  have h1 : ∀ p : Fin t, Odd (2 * (p : ℕ) + 1) := fun p => ⟨p, rfl⟩
  have h2 : ∀ p : Fin t, Even (2 * (p : ℕ) + 1 + 1) := fun p => ⟨p + 1, by omega⟩
  rcases Nat.even_or_odd ((k : ℕ) + 1) with hk | hk
  · have hk' := Nat.even_iff.1 hk
    rw [toRidge_of_even hk, mem_sphereFace_true]
    simp only [hk, Nat.not_odd_iff_even.2 hk, h1, h2, Nat.not_even_iff_odd.2 (h1 _), false_and,
      and_false, or_false, true_and, exists_false, false_or]
    refine exists_congr fun p => and_congr_left fun _ => ?_
    rw [Fin.lt_def, Fin.lt_def]
    simp only [pairIndex]
    omega
  · have hk' := Nat.odd_iff.1 hk
    rw [toRidge_of_odd hk, mem_sphereFace_false]
    simp only [hk, Nat.not_even_iff_odd.2 hk, h1, h2, Nat.not_even_iff_odd.2 (h1 _),
      Nat.not_odd_iff_even.2 (h2 _), false_and, and_false, or_false, true_and, false_or, hv,
      vtx_of_odd hk]
    rw [or_comm]
    refine or_congr (exists_congr fun p => and_congr_left fun _ => ?_)
      (exists_congr fun p => and_congr_left fun _ => ?_)
    · rw [InRun, Fin.le_def, Fin.le_def, Fin.lt_def]
      simp only
      have h3 : ((pairIndex k : Fin t) : ℕ) = k / 2 := rfl
      omega
    · rw [Fin.lt_def, Fin.lt_def]
      simp only [pairIndex]
      omega

/-- The facets of `S(I)` have a list in the order `<_{tot,RL}`. -/
theorem exists_sphere_list (h : IsLinearExtension (ideal I) tot) :
    ∃ m, ∃ e : Fin m → (Fin t → ℕ) × Fin (2 * t),
      IsIncreasingList (sphereIndex I) (sphereLT tot) e :=
  exists_isIncreasingList (((ideal I).finite_toSet.prod (Set.finite_univ
    (α := Fin (2 * t)))).subset fun x (hx : x ∈ sphereIndex I) => ⟨hx.1, Set.mem_univ _⟩)
    (isStrictTotalOrder_sphereLT h)

private theorem toRidge_list {m : ℕ} {e : Fin m → (Fin t → ℕ) × Fin (2 * t)}
    (he : IsIncreasingList (sphereIndex I) (sphereLT tot) e) :
    Set.range (fun j => toRidge (e j)) = (boundaryRidges (ideal I) : Set _) ∧
      ∀ i j, i < j → ridgeLT tot (toRidge (e i)) (toRidge (e j)) := by
  refine ⟨?_, fun i j hij => sphereLT_iff.1 (he.2 i j hij)⟩
  ext z
  constructor
  · rintro ⟨j, rfl⟩
    exact mem_sphereIndex.1 (he.1 ▸ Set.mem_range_self j)
  · intro hz
    obtain ⟨x, rfl⟩ := toRidge_surjective z
    obtain ⟨j, rfl⟩ := he.1.superset (mem_sphereIndex.2 hz)
    exact ⟨j, rfl⟩

/-- **Theorem 3.5.** Let `<_{tot}` be a total order of the facets of `B(I)` that extends the partial
order `<_p`. Then `<_{tot,RL}` is a shelling order of the facets of the squeezed sphere `S(I)`. -/
theorem theorem_3_5 (ht : 1 ≤ t) (htot : IsLinearExtension (ideal I) tot) {m : ℕ}
    {e : Fin m → (Fin t → ℕ) × Fin (2 * t)}
    (he : IsIncreasingList (sphereIndex I) (sphereLT tot) e) :
    IsShellingOf (sphere I) (2 * t - 2) fun j => del (e j) := by
  obtain ⟨h1, h2⟩ := toRidge_list he
  have h3 := ((isInitialSet_ideal I).isShellingOrder_ridge htot h1 h2).1
  have h4 := (isInitialSet_ideal I).boundary_eq_ofFacets ht h1
  simp only [ridge_toRidge] at h3 h4
  exact ⟨h3, h4⟩

/-- The restriction faces of the shelling order in Theorem 3.5. -/
theorem isRestrictionFace_sphereRestriction (htot : IsLinearExtension (ideal I) tot) {m : ℕ}
    {e : Fin m → (Fin t → ℕ) × Fin (2 * t)}
    (he : IsIncreasingList (sphereIndex I) (sphereLT tot) e) (j : Fin m) :
    Shelling.IsRestrictionFace (fun j => del (e j)) j (sphereRestriction (e j)) := by
  obtain ⟨h1, h2⟩ := toRidge_list he
  obtain ⟨h3, h4⟩ := (isInitialSet_ideal I).isShellingOrder_ridge htot h1 h2
  simp only [ridge_toRidge] at h3 h4
  obtain ⟨X, hX⟩ := (Shelling.isShellingOrder_iff_forall_exists_isRestrictionFace
    (isShellingOrder_iff.1 h3).1).1 h3 j
  rwa [sphereRestriction_eq, ← h4 j, ← hX.eq_restrictionSet]

/-- **Theorem 3.4** (C. W. Lee). The order `<_{RL,RL}` is a shelling order of the facets of the
squeezed sphere `S(I)`. -/
theorem theorem_3_4 (ht : 1 ≤ t) {m : ℕ} {e : Fin m → (Fin t → ℕ) × Fin (2 * t)}
    (he : IsIncreasingList (sphereIndex I) (sphereLT RevLex) e) :
    IsShellingOf (sphere I) (2 * t - 2) fun j => del (e j) :=
  theorem_3_5 ht (isLinearExtension_revLex _) he

/-- **Theorem 2.5** (C. W. Lee). Every squeezed sphere is shellable. -/
theorem theorem_2_5 (ht : 1 ≤ t) (I : Finset (Fin t → ℕ)) :
    (sphere I).IsShellable (2 * t - 2) :=
  let ⟨_, _, he⟩ := exists_sphere_list (I := I) (isLinearExtension_revLex _)
  (theorem_3_4 ht he).isShellable

end SqueezedShellings
