module

public import TopComb.Polytopes.SimplicialFacetLists

/-!
# Facet lists of simplicial polytopes with integral vertices

For points `p i` with integral coordinates, `i < n`, in a space of dimension `d ≥ 1`, a list of
integral affine functions certifies that the convex hull is a simplicial polytope, and it gives all
facets. A member of the list consists of a natural number, whose binary digits are the indices of
the points on the facet, the constant term, and the list of the coefficients of the function. The
test `checkFacetList` uses only the signs of the values at the points and operations with the binary
digits, so that it is quickly evaluated by the kernel.

* `TopComb.Polytopes.checkFacetList p L`: the test.
* `TopComb.Polytopes.isSimplicialFacetSystem_of_check`: **a list that passes the test is the list of
  the facets of a simplicial polytope**, in the sense of
  `TopComb.Polytopes.IsSimplicialFacetSystem`.
* `TopComb.Polytopes.card_maskFamily`: the number of facets is the length of the list.
* `TopComb.Polytopes.augFaceCount_eq_card`: the number of faces with a given number of vertices.
* `TopComb.Polytopes.nonempty_orderIso_of_check`: two lists that differ by a permutation of the
  indices give combinatorially equivalent polytopes.
-/

@[expose] public section

open Set Convex TopComb.Polytope

namespace TopComb.Polytopes

variable {n d : ℕ}

/-- The points with integral coordinates as points of the real space. -/
def integralPoint (p : Fin n → Fin d → ℤ) (i : Fin n) : Fin d → ℝ := fun j => p i j

/-- The value at the point `p i` of the affine function with the constant term `r.1` and the
coefficients `r.2`. -/
def integralValue (p : Fin n → Fin d → ℤ) (r : ℤ × List ℤ) (i : Fin n) : ℤ :=
  r.1 + ((List.finRange d).map fun j : Fin d => r.2.getD j 0 * p i j).sum

/-- The indices given by the binary digits of a number. -/
def maskSet (n m : ℕ) : Finset (Fin n) := {i | m.testBit i = true}

@[simp] theorem mem_maskSet {m : ℕ} {i : Fin n} : i ∈ maskSet n m ↔ m.testBit i = true := by
  simp [maskSet]

theorem maskSet_injOn : InjOn (maskSet n) {m | m < 2 ^ n} := by
  intro a ha b hb h
  refine Nat.eq_of_testBit_eq fun i => ?_
  rcases lt_or_ge i n with hi | hi
  · have h1 := Finset.ext_iff.1 h ⟨i, hi⟩
    rw [mem_maskSet, mem_maskSet] at h1
    exact Bool.eq_iff_iff.2 h1
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right two_pos hi)),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right two_pos hi))]

/-- The family of the sets of indices in a list of affine functions with masks. -/
def maskFamily (n : ℕ) (L : List (ℕ × ℤ × List ℤ)) : Finset (Finset (Fin n)) :=
  (L.map fun r => maskSet n r.1).toFinset

theorem mem_maskFamily {L : List (ℕ × ℤ × List ℤ)} {W : Finset (Fin n)} :
    W ∈ maskFamily n L ↔ ∃ r ∈ L, maskSet n r.1 = W := by
  simp [maskFamily]

/-- The test for one member of a list: it has `d` indices, and the affine function is zero at the
points with these indices and positive at the other points. -/
def checkSupport (p : Fin n → Fin d → ℤ) (r : ℕ × ℤ × List ℤ) : Bool :=
  ((List.finRange n).countP (fun i : Fin n => r.1.testBit i) == d) &&
    (List.finRange n).all fun i : Fin n =>
      if r.1.testBit i then integralValue p r.2 i == 0 else decide (0 < integralValue p r.2 i)

/-- The test that for each index `i` of a member of the list another member contains the other
indices but not `i`. -/
def checkNeighbors (n : ℕ) (L : List (ℕ × ℤ × List ℤ)) (r : ℕ × ℤ × List ℤ) : Bool :=
  (List.finRange n).all fun i : Fin n => !r.1.testBit i ||
    L.any fun s => !s.1.testBit i && (s.1 ||| 2 ^ (i : ℕ)) &&& r.1 == r.1

/-- **The test for a list of facets.** -/
def checkFacetList (p : Fin n → Fin d → ℤ) (L : List (ℕ × ℤ × List ℤ)) : Bool :=
  !L.isEmpty && (L.all fun r => checkSupport p r && checkNeighbors n L r) &&
    (List.finRange n).all fun i : Fin n => L.any fun r => r.1.testBit i

/-- The real affine function with integral coefficients. -/
private noncomputable def integralAffineMap (d : ℕ) (r : ℤ × List ℤ) : (Fin d → ℝ) →ᵃ[ℝ] ℝ :=
  (∑ j : Fin d, (r.2.getD j 0 : ℝ) • LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) j).toAffineMap +
    AffineMap.const ℝ _ (r.1 : ℝ)

private theorem integralAffineMap_apply (p : Fin n → Fin d → ℤ) (r : ℤ × List ℤ) (i : Fin n) :
    integralAffineMap d r (integralPoint p i) = (integralValue p r i : ℝ) := by
  rw [integralValue, ← Fin.sum_univ_def]
  simp [integralAffineMap, integralPoint, add_comm]

/-- **A list that passes the test is the list of the facets** of a simplicial polytope. -/
theorem isSimplicialFacetSystem_of_check {p : Fin n → Fin d → ℤ} {L : List (ℕ × ℤ × List ℤ)}
    (h : checkFacetList p L = true) :
    IsSimplicialFacetSystem (integralPoint p) (maskFamily n L) := by
  simp only [checkFacetList, checkSupport, checkNeighbors, Bool.and_eq_true, List.all_eq_true,
    List.any_eq_true, List.mem_finRange, true_implies, beq_iff_eq, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, fun W hW => ?_, fun W hW => ?_, fun W hW i hi => ?_, fun i => ?_⟩
  · obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil L (by simpa using h1)
    exact ⟨_, mem_maskFamily.2 ⟨r, hr, rfl⟩⟩
  · obtain ⟨r, hr, rfl⟩ := mem_maskFamily.1 hW
    rw [Module.finrank_fin_fun, ← (h2 r hr).1.1, maskSet, Fin.univ_def, Finset.card_def,
      Finset.filter_val]
    simp [List.countP_eq_length_filter]
  · obtain ⟨r, hr, rfl⟩ := mem_maskFamily.1 hW
    refine ⟨integralAffineMap d r.2, fun i hi => ?_, fun i hi => ?_⟩
    · have h4 := (h2 r hr).1.2 i
      rw [ite_eq_left (mem_maskSet.1 hi), beq_iff_eq] at h4
      rw [integralAffineMap_apply, h4, Int.cast_zero]
    · have h4 := (h2 r hr).1.2 i
      rw [ite_eq_right (fun h => hi (mem_maskSet.2 h)), decide_eq_true_eq] at h4
      rw [integralAffineMap_apply]
      exact_mod_cast h4
  · obtain ⟨r, hr, rfl⟩ := mem_maskFamily.1 hW
    rcases (h2 r hr).2 i with h4 | ⟨s, hs, h4, h5⟩
    · rw [mem_maskSet, h4] at hi
      exact absurd hi (by decide)
    · refine ⟨_, mem_maskFamily.2 ⟨s, hs, rfl⟩, fun j hj hji => ?_, fun h6 => ?_⟩
      · have h6 := congrArg (fun m => m.testBit j) h5
        have h7 : (i : ℕ) ≠ j := fun h => hji (Fin.ext h.symm)
        rw [mem_maskSet] at hj
        simpa [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow, h7, hj] using h6
      · rw [mem_maskSet, h4] at h6
        exact absurd h6 (by decide)
  · obtain ⟨r, hr, h4⟩ := h3 i
    exact ⟨_, mem_maskFamily.2 ⟨r, hr, rfl⟩, mem_maskSet.2 h4⟩

/-- **The number of facets** is the length of the list, if the masks are different numbers less than
`2 ^ n`. It suffices that they are increasing. -/
theorem card_maskFamily {L : List (ℕ × ℤ × List ℤ)}
    (h : (L.map Prod.fst).Pairwise (· < ·)) (hn : ∀ r ∈ L, r.1 < 2 ^ n) :
    (maskFamily n L).card = L.length := by
  have h1 : (L.map fun r => maskSet n r.1).Nodup := by
    have h2 : (L.map fun r => maskSet n r.1) = (L.map Prod.fst).map (maskSet n) := by
      rw [List.map_map]
      rfl
    rw [h2]
    refine List.Nodup.map_on (fun a ha b hb hab => ?_) (h.imp fun h => h.ne)
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hb
    exact maskSet_injOn (hn r hr) (hn s hs) hab
  rw [maskFamily, List.toFinset_card_of_nodup h1, List.length_map]

/-- The number of the faces with `k + 1` vertices, as a finite count. -/
theorem augFaceCount_eq_card {p : Fin n → Fin d → ℤ} {L : List (ℕ × ℤ × List ℤ)} (hd : 1 ≤ d)
    (h : checkFacetList p L = true) (k : ℕ) :
    (boundaryComplex (convexHull ℝ (range (integralPoint p)))).augFaceCount (k + 1) =
      ((Finset.univ.powersetCard (k + 1)).filter fun σ : Finset (Fin n) =>
        ∃ r ∈ L, ∀ i ∈ σ, r.1.testBit i = true).card := by
  rw [(isSimplicialFacetSystem_of_check h).augFaceCount_succ_eq
    (by rw [Module.finrank_fin_fun]; exact hd), ← ncard_coe_finset]
  congr 1
  ext σ
  simp only [mem_ofPred_eq, Finset.coe_filter, Finset.mem_powersetCard, Finset.subset_univ,
    true_and, mem_maskFamily]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨r, hr, rfl⟩, hσ⟩
    exact ⟨r, hr, fun i hi => mem_maskSet.1 (hσ hi)⟩
  · rintro ⟨r, hr, hσ⟩
    exact ⟨_, ⟨r, hr, rfl⟩, fun i hi => mem_maskSet.2 (hσ i hi)⟩

/-- The test that a permutation of the indices maps the masks of one list to those of another. -/
def checkMaskEquiv (σ : Equiv.Perm (Fin n)) (L L' : List (ℕ × ℤ × List ℤ)) : Bool :=
  (L.all fun r => L'.any fun s => (List.finRange n).all fun i : Fin n =>
    s.1.testBit (σ i) == r.1.testBit i) &&
  L'.all fun s => L.any fun r => (List.finRange n).all fun i : Fin n =>
    s.1.testBit (σ i) == r.1.testBit i

/-- **Lists that differ by a permutation of the indices** belong to combinatorially equivalent
polytopes. -/
theorem nonempty_orderIso_of_check {p p' : Fin n → Fin d → ℤ} {L L' : List (ℕ × ℤ × List ℤ)}
    (hd : 1 ≤ d) (h : checkFacetList p L = true) (h' : checkFacetList p' L' = true)
    (σ : Equiv.Perm (Fin n)) (hσ : checkMaskEquiv σ L L' = true) :
    Nonempty (FaceLattice (convexHull ℝ (range (integralPoint p))) ≃o
      FaceLattice (convexHull ℝ (range (integralPoint p')))) := by
  have hd' : 1 ≤ Module.finrank ℝ (Fin d → ℝ) := by rwa [Module.finrank_fin_fun]
  simp only [checkMaskEquiv, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    List.mem_finRange, true_implies, beq_iff_eq] at hσ
  have key {r s : ℕ × ℤ × List ℤ} (h1 : ∀ i, s.1.testBit (σ i) = r.1.testBit i) :
      (maskSet n r.1).map σ.toEmbedding = maskSet n s.1 := by
    ext j
    rw [Finset.mem_map_equiv, mem_maskSet, mem_maskSet, ← h1, Equiv.apply_symm_apply]
  refine (isSimplicialFacetSystem_of_check h).nonempty_orderIso
    (isSimplicialFacetSystem_of_check h') hd' hd' σ fun W => ?_
  rw [mem_maskFamily, mem_maskFamily]
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨s, hs, h1⟩ := hσ.1 r hr
    exact ⟨s, hs, (key h1).symm⟩
  · rintro ⟨s, hs, h2⟩
    obtain ⟨r, hr, h1⟩ := hσ.2 s hs
    exact ⟨r, hr, Finset.map_injective σ.toEmbedding ((key h1).trans h2)⟩

end TopComb.Polytopes
