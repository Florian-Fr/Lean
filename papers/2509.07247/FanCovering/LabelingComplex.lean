module

public import FanCovering.Labeling
public import Mathlib.Data.Finset.Sum

/-!
# Labeling complexes, Example 4.5, Corollary 4.6(i) and Corollary 4.12

The labeling complexes `Λ(K, f)` and `Λ₀(K, f)` of arXiv:2509.07247 have signed vertices
`V ⊕ V`. A mixed face has two faces of `K` with disjoint sets of labels. In `Λ₀`, every nonempty
set of vertices on one side is a face. Corollary 4.6(i) applies Lemma 2.4 to `Λ₀`: an intersection
of the two convex hulls forces both sides to be nonempty and hence to be faces of `K`.
Corollary 4.12 is Corollary 4.6(i) for the matching complex `M(F)`, and Example 4.5 compares the
box complex `B(G)` with `Λ(N(G), f)` for a proper coloring `f`.
-/

@[expose] public section

noncomputable section

open Set TopComb TopComb.Examples
open scoped ContinuousMap

namespace FanCovering

@[simp] private theorem toLeft_singleton_inl {V : Type*} (v : V) :
    ({Sum.inl v} : Finset (V ⊕ V)).toLeft = {v} := by
  ext w
  simp

@[simp] private theorem toRight_singleton_inl {V : Type*} (v : V) :
    ({Sum.inl v} : Finset (V ⊕ V)).toRight = ∅ := by
  ext w
  simp

@[simp] private theorem toLeft_singleton_inr {V : Type*} (v : V) :
    ({Sum.inr v} : Finset (V ⊕ V)).toLeft = ∅ := by
  ext w
  simp

@[simp] private theorem toRight_singleton_inr {V : Type*} (v : V) :
    ({Sum.inr v} : Finset (V ⊕ V)).toRight = {v} := by
  ext w
  simp

private theorem empty_or_face_of_subset {V : Type*} (K : AbstractSimplicialComplex V)
    {σ τ : Finset V} (hστ : σ ⊆ τ) (hτ : τ = ∅ ∨ τ ∈ K) : σ = ∅ ∨ σ ∈ K := by
  rcases σ.eq_empty_or_nonempty with hσ | hσ
  · exact Or.inl hσ
  · refine Or.inr ((K.isRelLowerSet_faces ?_).2 hστ hσ)
    rcases hτ with rfl | hτ
    · exact (hσ.ne_empty (Finset.subset_empty.mp hστ)).elim
    · exact hτ

/-- The labeling complex `Λ(K, f)` of Section 4.1 of arXiv:2509.07247. Its two signed halves
are faces of `K` or empty, and their sets of labels are disjoint. -/
def labelingComplex {V : Type*} {m : ℕ} (K : AbstractSimplicialComplex V)
    (f : V → Fin m) : AbstractSimplicialComplex (V ⊕ V) where
  faces := {s | s.Nonempty ∧ (s.toLeft = ∅ ∨ s.toLeft ∈ K) ∧
    (s.toRight = ∅ ∨ s.toRight ∈ K) ∧ Disjoint (s.toLeft.image f) (s.toRight.image f)}
  isRelLowerSet_faces := by
    rintro s ⟨hs, hl, hr, hd⟩
    refine ⟨hs, fun t hts ht => ⟨ht, ?_, ?_, ?_⟩⟩
    · exact empty_or_face_of_subset K (Finset.toLeft_subset_toLeft hts) hl
    · exact empty_or_face_of_subset K (Finset.toRight_subset_toRight hts) hr
    · exact hd.mono (Finset.image_subset_image (Finset.toLeft_subset_toLeft hts))
        (Finset.image_subset_image (Finset.toRight_subset_toRight hts))
  singleton_mem v := by
    cases v <;> simp <;> exact K.singleton_mem _

/-- The labeling complex `Λ₀(K, f)` of Section 4.1 of arXiv:2509.07247. All nonempty pure
signed subsets are faces; a mixed face has two faces of `K` with disjoint sets of labels. -/
def labelingComplexZero {V : Type*} {m : ℕ} (K : AbstractSimplicialComplex V)
    (f : V → Fin m) : AbstractSimplicialComplex (V ⊕ V) where
  faces := {s | s.Nonempty ∧ (s.toLeft.Nonempty → s.toRight.Nonempty →
    s.toLeft ∈ K ∧ s.toRight ∈ K ∧ Disjoint (s.toLeft.image f) (s.toRight.image f))}
  isRelLowerSet_faces := by
    rintro s ⟨hs, hface⟩
    refine ⟨hs, fun t hts ht => ⟨ht, fun hl hr => ?_⟩⟩
    obtain ⟨hsl, hsr, hd⟩ := hface (hl.mono (Finset.toLeft_subset_toLeft hts))
      (hr.mono (Finset.toRight_subset_toRight hts))
    exact ⟨(K.isRelLowerSet_faces hsl).2 (Finset.toLeft_subset_toLeft hts) hl,
      (K.isRelLowerSet_faces hsr).2 (Finset.toRight_subset_toRight hts) hr,
      hd.mono (Finset.image_subset_image (Finset.toLeft_subset_toLeft hts))
        (Finset.image_subset_image (Finset.toRight_subset_toRight hts))⟩
  singleton_mem v := by
    cases v <;> simp

@[simp] theorem mem_labelingComplex {V : Type*} {m : ℕ} {K : AbstractSimplicialComplex V}
    {f : V → Fin m} {s : Finset (V ⊕ V)} :
    s ∈ labelingComplex K f ↔ s.Nonempty ∧ (s.toLeft = ∅ ∨ s.toLeft ∈ K) ∧
      (s.toRight = ∅ ∨ s.toRight ∈ K) ∧ Disjoint (s.toLeft.image f) (s.toRight.image f) :=
  Iff.rfl

@[simp] theorem mem_labelingComplexZero {V : Type*} {m : ℕ}
    {K : AbstractSimplicialComplex V} {f : V → Fin m} {s : Finset (V ⊕ V)} :
    s ∈ labelingComplexZero K f ↔ s.Nonempty ∧ (s.toLeft.Nonempty → s.toRight.Nonempty →
      s.toLeft ∈ K ∧ s.toRight ∈ K ∧ Disjoint (s.toLeft.image f) (s.toRight.image f)) :=
  Iff.rfl

theorem labelingComplex_le_labelingComplexZero {V : Type*} {m : ℕ}
    (K : AbstractSimplicialComplex V) (f : V → Fin m) :
    labelingComplex K f ≤ labelingComplexZero K f := by
  intro s hs
  exact ⟨hs.1, fun hl hr => ⟨hs.2.1.resolve_left hl.ne_empty,
    hs.2.2.1.resolve_left hr.ne_empty, hs.2.2.2⟩⟩

/-- Exchanging the two signs preserves the faces of `Λ(K, f)`. -/
theorem image_swap_mem_labelingComplex_iff {V : Type*} [DecidableEq V] {m : ℕ}
    {K : AbstractSimplicialComplex V} {f : V → Fin m} {s : Finset (V ⊕ V)} :
    s.image Sum.swap ∈ labelingComplex K f ↔ s ∈ labelingComplex K f := by
  classical
  simp only [mem_labelingComplex, Finset.image_nonempty, Finset.toLeft_image_swap,
    Finset.toRight_image_swap]
  exact ⟨fun h => ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.symm⟩,
    fun h => ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.symm⟩⟩

/-- Exchanging the two signs preserves the faces of `Λ₀(K, f)`. -/
theorem image_swap_mem_labelingComplexZero_iff {V : Type*} [DecidableEq V] {m : ℕ}
    {K : AbstractSimplicialComplex V} {f : V → Fin m} {s : Finset (V ⊕ V)} :
    s.image Sum.swap ∈ labelingComplexZero K f ↔ s ∈ labelingComplexZero K f := by
  classical
  simp only [mem_labelingComplexZero, Finset.image_nonempty, Finset.toLeft_image_swap,
    Finset.toRight_image_swap]
  constructor <;> rintro ⟨hne, h⟩ <;> refine ⟨hne, fun hl hr => ?_⟩
  · obtain ⟨hsl, hsr, hd⟩ := h hr hl
    exact ⟨hsr, hsl, hd.symm⟩
  · obtain ⟨hsl, hsr, hd⟩ := h hr hl
    exact ⟨hsr, hsl, hd.symm⟩

/-- Corollary 4.6(i) of arXiv:2509.07247. An equivariant map `S^{e+1} → |Λ₀(K, f)|` gives
disjoint faces of `K` with disjoint label sets whose prescribed points in `ℝᵉ` have intersecting
convex hulls. Equivariance is expressed in barycentric coordinates, as in Lemma 2.4. -/
theorem corollary_4_6_i {V : Type*} [Fintype V] {e M : ℕ}
    (K : AbstractSimplicialComplex V) (f : V → Fin (M + 1))
    (g : C(Sphere (e + 1), (labelingComplexZero K f).Realization))
    (hg : ∀ y l, (g (-y)).1 l = (g y).1 l.swap) (x : Fin (M + 1) → Fin e → ℝ) :
    ∃ S T : Finset (Fin (M + 1)), Disjoint S T ∧
      ∃ σ τ : Finset V, σ ∈ K ∧ τ ∈ K ∧ Disjoint σ τ ∧
        (convexHull ℝ (x '' S) ∩ convexHull ℝ (x '' T)).Nonempty ∧
        σ.image f = S ∧ τ.image f = T := by
  classical
  let signed : V ⊕ V → Fin e → ℝ := Sum.elim (fun v => x (f v)) (fun v => x (f v))
  obtain ⟨s, hs, hmeet⟩ := lemma_2_4 (labelingComplexZero K f) g hg signed (fun _ => rfl)
  have hl : signed '' {l | l ∈ s ∧ l.isLeft} = (fun v => x (f v)) '' (s.toLeft : Set V) := by
    ext z
    simp [signed, Set.mem_image, Sum.exists, Finset.mem_toLeft]
  have hr : signed '' {l | l ∈ s ∧ l.isRight} = (fun v => x (f v)) '' (s.toRight : Set V) := by
    ext z
    simp [signed, Set.mem_image, Sum.exists, Finset.mem_toRight]
  rw [hl, hr] at hmeet
  have hsl : s.toLeft.Nonempty := by
    simpa only [convexHull_nonempty_iff, Set.image_nonempty, Finset.coe_nonempty] using
      hmeet.mono Set.inter_subset_left
  have hsr : s.toRight.Nonempty := by
    simpa only [convexHull_nonempty_iff, Set.image_nonempty, Finset.coe_nonempty] using
      hmeet.mono Set.inter_subset_right
  obtain ⟨hσ, hτ, hlabels⟩ := (mem_labelingComplexZero.mp hs).2 hsl hsr
  refine ⟨s.toLeft.image f, s.toRight.image f, hlabels, s.toLeft, s.toRight,
    hσ, hτ, ?_, ?_, rfl, rfl⟩
  · exact Finset.disjoint_left.mpr fun v hv hv' => Finset.disjoint_left.mp hlabels
      (Finset.mem_image_of_mem f hv) (Finset.mem_image_of_mem f hv')
  · simpa only [Finset.coe_image, Set.image_image] using hmeet

/-- The matching complex `M(F)` of Section 4.3 of arXiv:2509.07247, for a family of sets
`A v` indexed by `V`: a nonempty set of indices is a face if its sets are pairwise disjoint. -/
def matchingComplex {V α : Type*} (A : V → Set α) : AbstractSimplicialComplex V where
  faces := {s | s.Nonempty ∧ (s : Set V).Pairwise fun v w => Disjoint (A v) (A w)}
  isRelLowerSet_faces := by
    rintro s ⟨hs, hp⟩
    exact ⟨hs, fun t hts ht => ⟨ht, hp.mono (Finset.coe_subset.mpr hts)⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, by simp⟩

@[simp] theorem mem_matchingComplex {V α : Type*} {A : V → Set α} {s : Finset V} :
    s ∈ matchingComplex A ↔ s.Nonempty ∧ (s : Set V).Pairwise fun v w => Disjoint (A v) (A w) :=
  Iff.rfl

/-- Corollary 4.12 of arXiv:2509.07247. For a family of sets `A v` labeled by `f` and an
equivariant map `S^{e+1} → |Λ₀(M(F), f)|`, there are disjoint label sets `S` and `T` whose points
in `ℝᵉ` have intersecting convex hulls, and members `A (a i)` with label `i` for `i ∈ S ∪ T`
that are pairwise disjoint over `S` and pairwise disjoint over `T`. -/
theorem corollary_4_12 {V α : Type*} [Fintype V] {e M : ℕ} (A : V → Set α)
    (f : V → Fin (M + 1))
    (g : C(Sphere (e + 1), (labelingComplexZero (matchingComplex A) f).Realization))
    (hg : ∀ y l, (g (-y)).1 l = (g y).1 l.swap) (x : Fin (M + 1) → Fin e → ℝ) :
    ∃ S T : Finset (Fin (M + 1)), Disjoint S T ∧ ∃ a : Fin (M + 1) → V,
      (∀ i ∈ S ∪ T, f (a i) = i) ∧
      (S : Set (Fin (M + 1))).Pairwise (fun i j => Disjoint (A (a i)) (A (a j))) ∧
      (T : Set (Fin (M + 1))).Pairwise (fun i j => Disjoint (A (a i)) (A (a j))) ∧
      (convexHull ℝ (x '' S) ∩ convexHull ℝ (x '' T)).Nonempty := by
  classical
  obtain ⟨S, T, hST, σ, τ, hσ, hτ, -, hmeet, rfl, rfl⟩ :=
    corollary_4_6_i (matchingComplex A) f g hg x
  obtain ⟨v₀, -⟩ := (mem_matchingComplex.mp hσ).1
  have key : ∀ ρ ∈ matchingComplex A, ∀ b : Fin (M + 1) → V,
      (∀ i ∈ ρ.image f, b i ∈ ρ ∧ f (b i) = i) →
      ((ρ.image f : Finset (Fin (M + 1))) : Set (Fin (M + 1))).Pairwise
        (fun i j => Disjoint (A (b i)) (A (b j))) := by
    intro ρ hρ b hb i hi j hj hij
    obtain ⟨hbi, hfi⟩ := hb i (Finset.mem_coe.mp hi)
    obtain ⟨hbj, hfj⟩ := hb j (Finset.mem_coe.mp hj)
    exact (mem_matchingComplex.mp hρ).2 hbi hbj fun h => hij (hfi ▸ hfj ▸ congrArg f h)
  let a : Fin (M + 1) → V := fun i =>
    if h : i ∈ σ.image f then (Finset.mem_image.mp h).choose
    else if h' : i ∈ τ.image f then (Finset.mem_image.mp h').choose else v₀
  have haσ : ∀ i ∈ σ.image f, a i ∈ σ ∧ f (a i) = i := by
    intro i hi
    have : a i = (Finset.mem_image.mp hi).choose := dite_eq_left hi
    rw [this]
    exact (Finset.mem_image.mp hi).choose_spec
  have haτ : ∀ i ∈ τ.image f, a i ∈ τ ∧ f (a i) = i := by
    intro i hi
    have : a i = (Finset.mem_image.mp hi).choose :=
      (dite_eq_right (Finset.disjoint_right.mp hST hi)).trans (dite_eq_left hi)
    rw [this]
    exact (Finset.mem_image.mp hi).choose_spec
  refine ⟨σ.image f, τ.image f, hST, a, fun i hi => ?_, key σ hσ a haσ, key τ hτ a haτ, hmeet⟩
  rcases Finset.mem_union.mp hi with hi | hi
  · exact (haσ i hi).2
  · exact (haτ i hi).2

/-- The neighborhood complex `N(G)` of Section 4.1 of arXiv:2509.07247: the nonempty sets of
vertices with a common neighbor. Simplicial complexes contain every vertex, so `G` is assumed
to have no isolated vertex. -/
def neighborhoodComplex {V : Type*} (G : SimpleGraph V) (hG : ∀ v, ∃ w, G.Adj v w) :
    AbstractSimplicialComplex V where
  faces := {s | s.Nonempty ∧ ∃ u, ∀ w ∈ s, G.Adj u w}
  isRelLowerSet_faces := by
    rintro s ⟨hs, u, hu⟩
    exact ⟨hs, fun t hts ht => ⟨ht, u, fun w hw => hu w (hts hw)⟩⟩
  singleton_mem v := by
    obtain ⟨w, hw⟩ := hG v
    exact ⟨Finset.singleton_nonempty v, w, by simpa using hw.symm⟩

@[simp] theorem mem_neighborhoodComplex {V : Type*} {G : SimpleGraph V}
    {hG : ∀ v, ∃ w, G.Adj v w} {s : Finset V} :
    s ∈ neighborhoodComplex G hG ↔ s.Nonempty ∧ ∃ u, ∀ w ∈ s, G.Adj u w :=
  Iff.rfl

/-- The box complex `B(G)` of Section 4.1 of arXiv:2509.07247 on `V ⊕ V`: its two signed halves
are empty or faces of `N(G)`, and every vertex of one half is adjacent to every vertex of the
other. -/
def boxComplex {V : Type*} (G : SimpleGraph V) (hG : ∀ v, ∃ w, G.Adj v w) :
    AbstractSimplicialComplex (V ⊕ V) where
  faces := {s | s.Nonempty ∧ (s.toLeft = ∅ ∨ s.toLeft ∈ neighborhoodComplex G hG) ∧
    (s.toRight = ∅ ∨ s.toRight ∈ neighborhoodComplex G hG) ∧
    ∀ v ∈ s.toLeft, ∀ w ∈ s.toRight, G.Adj v w}
  isRelLowerSet_faces := by
    rintro s ⟨hs, hl, hr, hadj⟩
    refine ⟨hs, fun t hts ht => ⟨ht, ?_, ?_, fun v hv w hw => ?_⟩⟩
    · exact empty_or_face_of_subset _ (Finset.toLeft_subset_toLeft hts) hl
    · exact empty_or_face_of_subset _ (Finset.toRight_subset_toRight hts) hr
    · exact hadj v (Finset.toLeft_subset_toLeft hts hv) w (Finset.toRight_subset_toRight hts hw)
  singleton_mem v := by
    cases v with
    | inl v => obtain ⟨w, hw⟩ := hG v; simpa using ⟨w, hw.symm⟩
    | inr v => obtain ⟨w, hw⟩ := hG v; simpa using ⟨w, hw.symm⟩

/-- Example 4.5 of arXiv:2509.07247. For a proper coloring `c` of a graph `G` without isolated
vertices, no face of `N(G)` uses all colors, and `B(G) ⊆ Λ(N(G), c)`. -/
theorem example_4_5 {V : Type*} {m : ℕ} (G : SimpleGraph V) (hG : ∀ v, ∃ w, G.Adj v w)
    (c : G.Coloring (Fin m)) :
    (∀ σ ∈ neighborhoodComplex G hG, σ.image c ≠ Finset.univ) ∧
      boxComplex G hG ≤ labelingComplex (neighborhoodComplex G hG) c := by
  classical
  refine ⟨fun σ hσ h => ?_, fun s hs => ?_⟩
  · obtain ⟨-, u, hu⟩ := mem_neighborhoodComplex.mp hσ
    obtain ⟨w, hw, hcw⟩ := Finset.mem_image.mp (h ▸ Finset.mem_univ (c u))
    exact c.valid (hu w hw) hcw.symm
  · obtain ⟨hne, hl, hr, hadj⟩ := hs
    refine ⟨hne, hl, hr, Finset.disjoint_left.mpr fun i hi hi' => ?_⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨w, hw, hcw⟩ := Finset.mem_image.mp hi'
    exact c.valid (hadj v hv w hw) hcw.symm

end FanCovering
