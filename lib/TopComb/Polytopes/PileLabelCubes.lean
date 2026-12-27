module

public import TopComb.Polytopes.CubeFamilies
public import TopComb.Polytopes.LiftedPileFacets

/-!
# The cubes of a lifted pile in terms of labels

The faces of a lifted pile correspond to sets of integer points
(`TopComb.Polytopes.liftedPileOrderIso`). This file describes the lower facets, which are cubes, and
the other facets by these sets.

* `TopComb.Polytopes.faceLabel F`: the set of the integer points of a face `F`;
  `TopComb.Polytopes.faceLabel_subset_iff`: the inclusion of faces is the inclusion of these sets.
* `TopComb.Polytopes.labelCubeEmbedding`: the cube at the position `p` as an embedding of the face
  poset of a cube into the face lattice of the lifted pile.
* `TopComb.Polytopes.isCubeFamily_labelCubeEmbedding`: these embeddings form a family of cubes in
  the sense of `TopComb.Polytopes.IsCubeFamily`, with positions shifted by one.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Section 5.2 and Theorem 8.15.
-/

@[expose] public section

open Set Convex TopComb.Polytope

namespace TopComb.Polytopes

variable {ι : Type*} [Fintype ι] {z : ι → ℕ} {f : ι → ℝ → ℝ}

/-- **The integer points of a face of a lifted pile.** -/
def faceLabel (F : FaceLattice (liftedPile z f)) : Set (ι → ℕ) :=
  {m | (∀ i, m i ≤ z i) ∧ pilePoint f m ∈ F.1}

section Labels

variable (hz : ∀ i, 1 ≤ z i) (hf : ∀ i, ∀ k : ℕ, 2 * f i (k + 1) < f i k + f i (k + 2))
include hz hf

theorem faceLabel_liftedPileOrderIso (S : PileLabels z) :
    faceLabel (liftedPileOrderIso hz hf S) = S.1 := by
  obtain ⟨S, rfl | ⟨A, hA, rfl⟩⟩ := S
  · refine eq_empty_iff_forall_notMem.2 fun m hm => ?_
    have h := hm.2
    rw [coe_liftedPileOrderIso, image_empty, convexHull_empty] at h
    exact h
  · ext m
    constructor
    · rintro ⟨h1, h2⟩
      exact (pilePoint_mem_iff hz hf hA h1).1 h2
    · intro h
      exact ⟨hA.le h, (pilePoint_mem_iff hz hf hA (hA.le h)).2 h⟩

/-- **The inclusion of faces** is the inclusion of the sets of integer points. -/
theorem faceLabel_subset_iff {F G : FaceLattice (liftedPile z f)} :
    faceLabel F ⊆ faceLabel G ↔ F ≤ G := by
  obtain ⟨S, rfl⟩ := (liftedPileOrderIso hz hf).surjective F
  obtain ⟨T, rfl⟩ := (liftedPileOrderIso hz hf).surjective G
  rw [faceLabel_liftedPileOrderIso, faceLabel_liftedPileOrderIso,
    (liftedPileOrderIso hz hf).le_iff_le]
  rfl

theorem faceLabel_injective : Function.Injective (faceLabel (z := z) (f := f)) := fun _ _ h =>
  ((faceLabel_subset_iff hz hf).1 h.subset).antisymm ((faceLabel_subset_iff hz hf).1 h.symm.subset)

/-- The integer points of a face with a given label. -/
theorem faceLabel_eq {A : ι → Finset ℕ} (hA : IsPileLabel z A) {F : FaceLattice (liftedPile z f)}
    (hF : F.1 = convexHull ℝ (pilePoint f '' labelBox A)) : faceLabel F = labelBox A := by
  have h : F = liftedPileOrderIso hz hf ⟨labelBox A, .inr ⟨A, hA, rfl⟩⟩ := Subtype.ext hF
  rw [h, faceLabel_liftedPileOrderIso]

end Labels

omit [Fintype ι] in
theorem faceLabel_inf [Fintype ι] [Fact (IsPolytope (liftedPile z f))]
    (F G : FaceLattice (liftedPile z f)) : faceLabel (F ⊓ G) = faceLabel F ∩ faceLabel G := by
  ext m
  change (∀ i, m i ≤ z i) ∧ pilePoint f m ∈ (F ⊓ G).1 ↔ _
  rw [FaceLattice.coe_inf]
  exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩

/-! ### Cubes -/

section Cubes

variable {d : ℕ} {z p : Fin d → ℕ} {f : Fin d → ℝ → ℝ} {Y Y' : CubeFace d}

/-- The label of the face `Y` of the cube at the position `p`. -/
def cubeLabel (p : Fin d → ℕ) (Y : CubeFace d) (i : Fin d) : Finset ℕ :=
  if Y i = 0 then {p i, p i + 1} else if Y i = 1 then {p i + 1} else {p i}

theorem mem_cubeLabel {i : Fin d} {n : ℕ} : n ∈ cubeLabel p Y i ↔
    (n = p i ∧ Y i ≠ 1) ∨ (n = p i + 1 ∧ Y i ≠ -1) := by
  rw [cubeLabel]
  rcases SignType.trichotomy (Y i) with h | h | h <;> simp [h]

theorem cubeLabel_nonempty (i : Fin d) : (cubeLabel p Y i).Nonempty := by
  by_cases h : Y i = 1
  · exact ⟨p i + 1, mem_cubeLabel.2 (.inr ⟨rfl, by rw [h]; decide⟩)⟩
  · exact ⟨p i, mem_cubeLabel.2 (.inl ⟨rfl, h⟩)⟩

theorem isPileLabel_cubeLabel (hp : ∀ i, p i < z i) : IsPileLabel z (cubeLabel p Y) := by
  refine .inl fun i => ?_
  have := hp i
  rw [cubeLabel]
  split_ifs
  exacts [.inr ⟨p i, this, rfl⟩, .inl ⟨p i + 1, this, rfl⟩, .inl ⟨p i, this.le, rfl⟩]

theorem cubeLabel_subset_iff {i : Fin d} :
    cubeLabel p Y i ⊆ cubeLabel p Y' i ↔ (Y' i ≠ 0 → Y i = Y' i) := by
  simp only [Finset.subset_iff, mem_cubeLabel]
  rcases SignType.trichotomy (Y i) with h | h | h <;>
    rcases SignType.trichotomy (Y' i) with h' | h' | h' <;> simp [h, h']

/-- **The cube at the position `p`** of a lifted pile: the face `Y` of the cube corresponds to the
integer points with the label `cubeLabel p Y`. -/
noncomputable def labelCubeEmbedding (hz : ∀ i, 1 ≤ z i)
    (hf : ∀ i, ∀ k : ℕ, 2 * f i (k + 1) < f i k + f i (k + 2)) (hp : ∀ i, p i < z i) :
    WithBot (CubeFace d) ↪o FaceLattice (liftedPile z f) :=
  (OrderEmbedding.ofMapLEIff (β := PileLabels z)
    (fun X => X.recBotCoe ⟨∅, .inl rfl⟩ fun Y =>
      ⟨labelBox (cubeLabel p Y), .inr ⟨_, isPileLabel_cubeLabel hp, rfl⟩⟩) fun X X' => by
    induction X with
    | bot => exact iff_of_true (empty_subset _) bot_le
    | coe Y =>
      induction X' with
      | bot =>
        refine iff_of_false (fun h => ?_) (fun h => WithBot.not_coe_le_bot _ h)
        obtain ⟨m, hm⟩ := labelBox_nonempty (cubeLabel_nonempty (p := p) (Y := Y))
        exact h hm
      | coe Y' =>
        rw [WithBot.coe_le_coe]
        refine (labelBox_subset_iff cubeLabel_nonempty).trans ?_
        exact forall_congr' fun i => cubeLabel_subset_iff).trans
    (liftedPileOrderIso hz hf).toOrderEmbedding

variable (hz : ∀ i, 1 ≤ z i) (hf : ∀ i, ∀ k : ℕ, 2 * f i (k + 1) < f i k + f i (k + 2))

theorem faceLabel_labelCubeEmbedding (hp : ∀ i, p i < z i) (Y : CubeFace d) :
    faceLabel (labelCubeEmbedding hz hf hp Y) = labelBox (cubeLabel p Y) :=
  faceLabel_liftedPileOrderIso hz hf _

theorem isLowerSet_range_labelCubeEmbedding (hp : ∀ i, p i < z i) :
    IsLowerSet (range (labelCubeEmbedding hz hf hp)) := by
  rintro _ G hG ⟨X, rfl⟩
  induction X with
  | bot =>
    refine ⟨⊥, ((faceLabel_subset_iff hz hf).1 ?_).antisymm hG⟩
    exact (faceLabel_liftedPileOrderIso hz hf _).trans_subset (empty_subset _)
  | coe Y =>
    obtain ⟨⟨S, hS⟩, rfl⟩ := (liftedPileOrderIso hz hf).surjective G
    have h1 := (faceLabel_subset_iff hz hf).2 hG
    rw [faceLabel_labelCubeEmbedding, faceLabel_liftedPileOrderIso] at h1
    change S ⊆ _ at h1
    rcases hS with rfl | ⟨A, hA, rfl⟩
    · exact ⟨⊥, rfl⟩
    · have h2 := (labelBox_subset_iff hA.nonempty).1 h1
      have h3 : ∀ i, ∀ n ∈ A i, n = p i ∨ n = p i + 1 := fun i n hn =>
        (mem_cubeLabel.1 (h2 i hn)).imp And.left And.left
      let Z : CubeFace d := fun i => if p i ∈ A i then (if p i + 1 ∈ A i then 0 else -1) else 1
      have h4 : cubeLabel p Z = A := by
        funext i
        ext n
        have hne := hA.nonempty i
        rw [mem_cubeLabel]
        change (n = p i ∧ (if p i ∈ A i then (if p i + 1 ∈ A i then 0 else -1) else 1) ≠ _) ∨
          (n = p i + 1 ∧ (if p i ∈ A i then (if p i + 1 ∈ A i then 0 else -1) else 1) ≠ _) ↔ _
        by_cases ha : p i ∈ A i <;> by_cases hb : p i + 1 ∈ A i
        · simp only [ha, hb, ite_true]
          constructor
          · rintro (⟨rfl, -⟩ | ⟨rfl, -⟩)
            exacts [ha, hb]
          · exact fun hn => (h3 i n hn).imp (fun h => ⟨h, by decide⟩) fun h => ⟨h, by decide⟩
        · simp only [ha, hb, ite_true, ite_false]
          constructor
          · rintro (⟨rfl, -⟩ | ⟨rfl, h⟩)
            exacts [ha, (h rfl).elim]
          · intro hn
            rcases h3 i n hn with rfl | rfl
            exacts [.inl ⟨rfl, by decide⟩, (hb hn).elim]
        · simp only [ha, ite_false]
          constructor
          · rintro (⟨rfl, h⟩ | ⟨rfl, -⟩)
            exacts [(h rfl).elim, hb]
          · intro hn
            rcases h3 i n hn with rfl | rfl
            exacts [(ha hn).elim, .inr ⟨rfl, by decide⟩]
        · obtain ⟨n, hn⟩ := hne
          rcases h3 i n hn with rfl | rfl
          exacts [(ha hn).elim, (hb hn).elim]
      refine ⟨(Z : WithBot (CubeFace d)), faceLabel_injective hz hf ?_⟩
      rw [faceLabel_labelCubeEmbedding, h4, faceLabel_liftedPileOrderIso]

/-- The inclusion of a face of a cube in another cube of the pile. -/
theorem labelCubeEmbedding_le_top_iff {p' : Fin d → ℕ} (hp : ∀ i, p i < z i)
    (hp' : ∀ i, p' i < z i) : labelCubeEmbedding hz hf hp Y ≤
      labelCubeEmbedding hz hf hp' ((⊤ : CubeFace d) : WithBot (CubeFace d)) ↔
        ∀ i, p' i = p i ∨ (Y i = 1 ∧ p' i = p i + 1) ∨ (Y i = -1 ∧ p' i + 1 = p i) := by
  rw [← faceLabel_subset_iff hz hf, faceLabel_labelCubeEmbedding, faceLabel_labelCubeEmbedding,
    labelBox_subset_iff cubeLabel_nonempty]
  refine forall_congr' fun i => ?_
  have h0 : (⊤ : CubeFace d) i = 0 := rfl
  simp only [Finset.subset_iff, mem_cubeLabel, h0]
  rcases SignType.trichotomy (Y i) with h | h | h <;> simp [h] <;> omega

end Cubes

/-- **The cubes of a lifted pile of dimension four as a family.** The position `k` belongs to the
cube at `k - 1`. Other positions are replaced by positions in the pile. -/
noncomputable def shiftedCube {z : Fin 3 → ℕ} {f : Fin 3 → ℝ → ℝ} (hz : ∀ i, 1 ≤ z i)
    (hf : ∀ i, ∀ k : ℕ, 2 * f i (k + 1) < f i k + f i (k + 2)) (k : Fin 3 → ℕ) :
    WithBot (CubeFace 3) ↪o FaceLattice (liftedPile z f) :=
  labelCubeEmbedding (p := fun i => min (k i - 1) (z i - 1)) hz hf fun i => by
    have := hz i
    omega

theorem isCubeFamily_shiftedCube {z : Fin 3 → ℕ} {f : Fin 3 → ℝ → ℝ} (hz : ∀ i, 1 ≤ z i)
    (hf : ∀ i, ∀ k : ℕ, 2 * f i (k + 1) < f i k + f i (k + 2)) :
    IsCubeFamily (shiftedCube hz hf) {k | ∀ i, 1 ≤ k i ∧ k i ≤ z i} := by
  refine ⟨fun k _ => isLowerSet_range_labelCubeEmbedding hz hf _, fun k hk k' hk' Y => ?_⟩
  refine (labelCubeEmbedding_le_top_iff hz hf _ _).trans (forall_congr' fun i => ?_)
  have h1 := hk i
  have h2 := hk' i
  have h3 : min (k i - 1) (z i - 1) + 1 = k i := by omega
  have h4 : min (k' i - 1) (z i - 1) + 1 = k' i := by omega
  refine or_congr (by omega) (or_congr (and_congr_right fun _ => by omega)
    (and_congr_right fun _ => by omega))

/-- The integer points of a face of a cube in the family. -/
theorem mem_faceLabel_shiftedCube {z : Fin 3 → ℕ} {f : Fin 3 → ℝ → ℝ} (hz : ∀ i, 1 ≤ z i)
    (hf : ∀ i, ∀ k : ℕ, 2 * f i (k + 1) < f i k + f i (k + 2)) {k : Fin 3 → ℕ}
    (hk : ∀ i, 1 ≤ k i ∧ k i ≤ z i) {Y : CubeFace 3} {m : Fin 3 → ℕ} :
    m ∈ faceLabel (shiftedCube hz hf k Y) ↔
      ∀ i, (m i + 1 = k i ∧ Y i ≠ 1) ∨ (m i = k i ∧ Y i ≠ -1) := by
  rw [shiftedCube, faceLabel_labelCubeEmbedding]
  refine forall_congr' fun i => ?_
  have h1 := hk i
  rw [mem_cubeLabel]
  refine or_congr (and_congr_left fun _ => by omega) (and_congr_left fun _ => by omega)

end TopComb.Polytopes
