module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.Basic
public import TopComb.AlgebraicShifting.KruskalKatona

/-!
# The characterization of f-vectors by Kruskal and Katona

For a simplicial complex `K` let `f̃_k` be the number of its faces with `k` vertices, with `f̃_0 =
1` (`PreAbstractSimplicialComplex.augFaceCount`).

* `TopComb.AlgebraicShifting.lowerShadowBound_augFaceCount_le`: `∂_{k+1}(f̃_{k+1}) ≤ f̃_k` for every
  finite complex.
* `TopComb.AlgebraicShifting.colexSegments d f`: the union of the segments of the first `f k` sets
  with `k` elements in the colexicographic order, for `k ≤ d`.
* `TopComb.AlgebraicShifting.compressedComplex`: the complex of these sets, if they contain with a
  set all its subsets.
* `TopComb.AlgebraicShifting.kruskalKatona_tfae`: **the theorem of Kruskal and Katona**: the numbers
  `f 0, …, f d` count the faces of a complex if and only if the family `colexSegments d f` is a
  complex, if and only if `f 0 = 1` and `∂_{k+1}(f (k + 1)) ≤ f k` for `k < d`.

## References

* J. B. Kruskal, *The number of simplices in a complex*, in: Mathematical Optimization Techniques,
  Univ. of California Press (1963), 251–278.
* G. Katona, *A theorem of finite sets*, in: Theory of Graphs, Akadémiai Kiadó (1968), 187–207.
* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Theorem 8.32.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex
open scoped FinsetFamily

namespace TopComb.AlgebraicShifting

/-! ### The inequalities -/

/-- The numerical form of the Kruskal–Katona theorem for finite families in an arbitrary type. -/
theorem lowerShadowBound_card_le_card_shadow {α : Type*} [DecidableEq α] {r : ℕ}
    {𝒜 : Finset (Finset α)} (h𝒜 : ∀ S ∈ 𝒜, S.card = r) :
    lowerShadowBound r 𝒜.card ≤ (∂ 𝒜).card := by
  let V := 𝒜.sup id
  have hV : ∀ S ∈ 𝒜, S ⊆ V := fun S hS => le_sup (f := id) hS
  let ℬ : Finset (Finset V) := 𝒜.image fun S => S.subtype (· ∈ V)
  have hval : ∀ S ∈ 𝒜, (S.subtype (· ∈ V)).image Subtype.val = S := fun S hS => by
    ext x
    rw [mem_image]
    exact ⟨fun ⟨y, hy, h⟩ => h ▸ mem_subtype.1 hy, fun hx =>
      ⟨⟨x, hV S hS hx⟩, mem_subtype.2 hx, rfl⟩⟩
  have h1 : ℬ.image (Finset.image Subtype.val) = 𝒜 := by
    rw [image_image]
    refine (image_congr fun S hS => ?_).trans image_id
    exact hval S hS
  have hinj : Function.Injective (Finset.image (Subtype.val : V → α)) :=
    image_injective Subtype.val_injective
  have h2 : ℬ.card = 𝒜.card := by rw [← card_image_of_injective ℬ hinj, h1]
  have h3 : (∂ ℬ).card = (∂ 𝒜).card := by
    rw [← card_image_of_injective (∂ ℬ) hinj, ← shadow_image Subtype.val_injective, h1]
  rw [← h3, ← h2]
  refine lowerShadowBound_le_card_shadow (fun S hS => ?_) le_rfl
  obtain ⟨T, hT, rfl⟩ := mem_image.1 hS
  rw [← h𝒜 T hT, ← card_image_of_injective _ Subtype.val_injective, hval T hT]

theorem lowerShadowBound_one_le (m : ℕ) : lowerShadowBound 1 m ≤ 1 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [lowerShadowBound_succ hm, Nat.choose_zero_right, lowerShadowBound]

/-- **The Kruskal–Katona inequalities** `∂_{k+1}(f̃_{k+1}) ≤ f̃_k` for the numbers `f̃_k` of the
faces with `k` vertices of a finite complex. -/
theorem lowerShadowBound_augFaceCount_le {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    (hK : K.faces.Finite) (k : ℕ) :
    lowerShadowBound (k + 1) (K.augFaceCount (k + 1)) ≤ K.augFaceCount k := by
  classical
  cases k with
  | zero =>
    rw [augFaceCount_zero]
    exact lowerShadowBound_one_le _
  | succ k =>
    rw [augFaceCount_succ, augFaceCount_succ, faceCount_eq_card_filter hK,
      faceCount_eq_card_filter hK]
    refine (lowerShadowBound_card_le_card_shadow fun S hS => (mem_filter.1 hS).2).trans
      (card_le_card fun T hT => ?_)
    obtain ⟨S, hS, x, hx, rfl⟩ := mem_shadow_iff.1 hT
    obtain ⟨h1, h2⟩ := mem_filter.1 hS
    have h3 : (S.erase x).card = k + 1 := by rw [card_erase_of_mem hx, h2]; rfl
    refine mem_filter.2 ⟨hK.mem_toFinset.2 ?_, h3⟩
    exact (K.isRelLowerSet_faces (hK.mem_toFinset.1 h1)).2 (erase_subset _ _)
      (card_pos.1 (by omega))

/-! ### Compressed complexes -/

/-- The union of the segments of the first `f k` sets with `k` elements in the colexicographic
order, for `k ≤ d`. -/
def colexSegments (d : ℕ) (f : ℕ → ℕ) : Finset (Finset ℕ) :=
  (range (d + 1)).biUnion fun k => colexSegment k (f k)

variable {d : ℕ} {f : ℕ → ℕ}

theorem mem_colexSegments {S : Finset ℕ} :
    S ∈ colexSegments d f ↔ S.card ≤ d ∧ S ∈ colexSegment S.card (f S.card) := by
  rw [colexSegments, mem_biUnion]
  constructor
  · rintro ⟨k, hk, hS⟩
    obtain rfl := card_eq_of_mem_colexSegment hS
    exact ⟨Nat.lt_succ_iff.1 (mem_range.1 hk), hS⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, mem_range.2 (Nat.lt_succ_iff.2 h1), h2⟩

/-- The numerical condition implies that the union of the segments contains with a set all its
subsets. -/
theorem mem_colexSegments_of_subset (hf : ∀ k < d, lowerShadowBound (k + 1) (f (k + 1)) ≤ f k)
    {S T : Finset ℕ} (hS : S ∈ colexSegments d f) (hT : T ⊆ S) : T ∈ colexSegments d f := by
  induction hn : (S \ T).card generalizing S with
  | zero =>
    rw [card_eq_zero, sdiff_eq_empty_iff_subset] at hn
    rwa [hT.antisymm hn]
  | succ n ih =>
    obtain ⟨x, hx⟩ := card_pos.1 (by rw [hn]; exact Nat.succ_pos n)
    obtain ⟨hxS, hxT⟩ := mem_sdiff.1 hx
    refine ih (S := S.erase x) ?_ (subset_erase.2 ⟨hT, hxT⟩) ?_
    · obtain ⟨h1, h2⟩ := mem_colexSegments.1 hS
      obtain ⟨k, hk⟩ : ∃ k, S.card = k + 1 :=
        Nat.exists_eq_succ_of_ne_zero (card_ne_zero_of_mem hxS)
      rw [hk] at h1 h2
      have h3 : (S.erase x).card = k := by rw [card_erase_of_mem hxS, hk]; rfl
      rw [mem_colexSegments, h3]
      exact ⟨by omega, shadow_colexSegment_subset (hf k h1) (erase_mem_shadow h2 hxS)⟩
    · rw [erase_sdiff_comm, card_erase_of_mem hx, hn]
      rfl

/-- The complex of the nonempty sets of `colexSegments d f`, if this family contains with a set all
its subsets. -/
def compressedComplex (d : ℕ) (f : ℕ → ℕ)
    (h : ∀ S ∈ colexSegments d f, ∀ T ⊆ S, T ∈ colexSegments d f) :
    PreAbstractSimplicialComplex ℕ where
  faces := {S | S.Nonempty ∧ S ∈ colexSegments d f}
  isRelLowerSet_faces := fun _ hS => ⟨hS.1, fun _ hle hne => ⟨hne, h _ hS.2 _ hle⟩⟩

theorem mem_compressedComplex (h : ∀ S ∈ colexSegments d f, ∀ T ⊆ S, T ∈ colexSegments d f)
    {S : Finset ℕ} : S ∈ compressedComplex d f h ↔ S.Nonempty ∧ S ∈ colexSegments d f := Iff.rfl

theorem finite_compressedComplex
    (h : ∀ S ∈ colexSegments d f, ∀ T ⊆ S, T ∈ colexSegments d f) :
    (compressedComplex d f h).faces.Finite :=
  (colexSegments d f).finite_toSet.subset fun _ hS => hS.2

/-- The number of the faces with `k` vertices of the compressed complex is `f k`. -/
theorem augFaceCount_compressedComplex
    (h : ∀ S ∈ colexSegments d f, ∀ T ⊆ S, T ∈ colexSegments d f) (h0 : f 0 = 1) {k : ℕ}
    (hk : k ≤ d) : (compressedComplex d f h).augFaceCount k = f k := by
  cases k with
  | zero => rw [augFaceCount_zero, h0]
  | succ k =>
    have h1 : {S | S ∈ compressedComplex d f h ∧ S.card = k + 1} =
        (colexSegment (k + 1) (f (k + 1)) : Set (Finset ℕ)) := by
      ext S
      rw [mem_coe]
      constructor
      · rintro ⟨h1, h2⟩
        have := (mem_colexSegments.1 h1.2).2
        rwa [h2] at this
      · intro hS
        have h2 := card_eq_of_mem_colexSegment hS
        exact ⟨⟨card_pos.1 (by omega), mem_colexSegments.2 (h2.symm ▸ ⟨hk, hS⟩)⟩, h2⟩
    rw [augFaceCount_succ, faceCount_def, h1, Set.ncard_coe_finset,
      card_colexSegment fun h => absurd h (Nat.succ_ne_zero k)]

/-- **The theorem of Kruskal and Katona** (J. B. Kruskal, 1963; G. Katona, 1968; G. M. Ziegler,
*Lectures on Polytopes*, Theorem 8.32). For natural numbers `f 0, …, f d` the following conditions
are equivalent: there is a finite complex whose faces have at most `d` vertices and which has `f k`
faces with `k` vertices for `k ≤ d` (the empty set is the only one for `k = 0`); one has `f 0 = 1`,
and the sets that are among the first `f k` sets with `k` elements in the colexicographic order for
some `k ≤ d` form a complex; one has `f 0 = 1` and `∂_{k+1}(f (k + 1)) ≤ f k` for `k < d`. -/
theorem kruskalKatona_tfae (d : ℕ) (f : ℕ → ℕ) : List.TFAE [
    ∃ (ι : Type) (K : PreAbstractSimplicialComplex ι), K.faces.Finite ∧ (∀ σ ∈ K, σ.card ≤ d) ∧
      ∀ k ≤ d, K.augFaceCount k = f k,
    f 0 = 1 ∧ ∀ S ∈ colexSegments d f, ∀ T ⊆ S, T ∈ colexSegments d f,
    f 0 = 1 ∧ ∀ k < d, lowerShadowBound (k + 1) (f (k + 1)) ≤ f k] := by
  tfae_have 1 → 3 := by
    rintro ⟨ι, K, hK, -, h⟩
    refine ⟨by rw [← h 0 (Nat.zero_le d), augFaceCount_zero], fun k hk => ?_⟩
    rw [← h k hk.le, ← h (k + 1) hk]
    exact lowerShadowBound_augFaceCount_le hK k
  tfae_have 3 → 2 := fun ⟨h0, h⟩ => ⟨h0, fun _ hS _ hT => mem_colexSegments_of_subset h hS hT⟩
  tfae_have 2 → 1 := fun ⟨h0, h⟩ => ⟨ℕ, compressedComplex d f h, finite_compressedComplex h,
    fun _ hσ => (mem_colexSegments.1 hσ.2).1, fun _ hk => augFaceCount_compressedComplex h h0 hk⟩
  tfae_finish

end TopComb.AlgebraicShifting
