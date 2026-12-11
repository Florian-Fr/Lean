module

public import TopComb.PLMfd.Polyhedron
public import TopComb.RegNbhd.DerivedMap
public import TauCeti.Analysis.Convex.OpenSimplex

@[expose] public section

/-!
# The derived subdivision as a simplicial complex

Let `K` be a finite geometric simplicial complex, with its faces listed by a finset `Fs`, and let
`b s` be a point of the open simplex of each face `s`. The **derived subdivision**
`TopComb.derived K Fs b` is the complex whose simplices are the `conv {b s₀, …, b s_k}` for the
chains `s₀ ⊂ ⋯ ⊂ s_k` of faces of `K`. Its faces are exactly the images of chains
(`TopComb.mem_derived_faces`), it is a finite subdivision of `K` (`TopComb.isSubdivision_derived`),
and its space is `|K|`.

The proofs rest on 2612.02152's derived representations (`RegNbhd/Derived.lean`): every point of
`|K|` is a unique convex combination of the `b s` over a chain (`exists_isRep`, `isRep_unique`),
and the points of a chain are affinely independent (`affineIndependent_chain`). Uniqueness gives
the intersection property: two chain simplices meet in the simplex of the common subchain.

## References

* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer (1972),
  Chapter 2 (derived subdivisions).
-/

noncomputable section

open Set Geometry TauCeti TopComb.RegNbhd

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- `c` is a chain of faces listed in `Fs`: nonempty, contained in `Fs`, totally ordered by
inclusion. -/
def IsChainIn (Fs : Finset (Finset E)) (c : Finset (Finset E)) : Prop :=
  c.Nonempty ∧ c ⊆ Fs ∧ ∀ s ∈ c, ∀ t ∈ c, s ⊆ t ∨ t ⊆ s

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] in
/-- A chain has a largest face. -/
theorem IsChainIn.exists_top {Fs c : Finset (Finset E)} (hc : IsChainIn Fs c) :
    ∃ s ∈ c, ∀ u ∈ c, u ⊆ s := by
  obtain ⟨s, hs, hmax⟩ := c.exists_max_image Finset.card hc.1
  refine ⟨s, hs, fun u hu => ?_⟩
  rcases hc.2.2 u hu s hs with h | h
  · exact h
  · exact (Finset.eq_of_subset_of_card_le h (hmax u hu)).symm ▸ subset_rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] in
theorem IsChainIn.mono {Fs c c' : Finset (Finset E)} (hc : IsChainIn Fs c) (h : c' ⊆ c)
    (hne : c'.Nonempty) : IsChainIn Fs c' :=
  ⟨hne, h.trans hc.2.1, fun s hs t ht => hc.2.2 s (h hs) t (h ht)⟩

variable {K : SimplicialComplex ℝ E} {Fs : Finset (Finset E)} {b : Finset E → E}

section Chains

variable (hFs : ∀ s, s ∈ Fs ↔ s ∈ K.faces)
  (hb : ∀ s ∈ K.faces, b s ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
include hFs hb

/-- The derived points of a chain are distinct. -/
theorem IsChainIn.injOn {c : Finset (Finset E)} (hc : IsChainIn Fs c) :
    InjOn b (c : Set (Finset E)) := by
  have h := affineIndependent_chain (fun s hs => (hFs s).1 hs) hb hc.2.1 hc.2.2
  intro u hu v hv huv
  exact congrArg Subtype.val (h.injective (a₁ := ⟨u, hu⟩) (a₂ := ⟨v, hv⟩) huv)

/-- The derived points of a chain are affinely independent. -/
theorem IsChainIn.affineIndependent {c : Finset (Finset E)} (hc : IsChainIn Fs c) :
    AffineIndependent ℝ ((↑) : ↥((c.image b : Finset E) : Set E) → E) := by
  have h := affineIndependent_chain (fun s hs => (hFs s).1 hs) hb hc.2.1 hc.2.2
  refine h.range.mono fun y hy => ?_
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
  exact ⟨⟨u, hu⟩, rfl⟩

/-- Points of a chain simplex are exactly those with a derived representation supported on the
chain. -/
theorem mem_convexHull_image_chain_iff {c : Finset (Finset E)} (hc : IsChainIn Fs c) {x : E} :
    x ∈ convexHull ℝ ((c.image b : Finset E) : Set E) ↔
      ∃ W, IsRep Fs b x W ∧ ∀ s, W s ≠ 0 → s ∈ c := by
  have hinj := hc.injOn hFs hb
  constructor
  · intro hx
    obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.1 hx
    refine ⟨fun s => if s ∈ c then w (b s) else 0, ⟨fun s hs => ?_, fun s => ?_, ?_, ?_, ?_⟩,
      fun s hs => ?_⟩
    · by_contra h
      exact hs (ite_eq_right fun h' => h (hc.2.1 h'))
    · split_ifs with h
      · exact hw0 _ (Finset.mem_image_of_mem b h)
      · exact le_rfl
    · intro s t hs ht
      have hs' : s ∈ c := by by_contra h; exact hs (ite_eq_right h)
      have ht' : t ∈ c := by by_contra h; exact ht (ite_eq_right h)
      exact hc.2.2 s hs' t ht'
    · rw [← Finset.sum_subset hc.2.1 fun s _ hs => ite_eq_right hs, ← hw1,
        Finset.sum_image fun u hu v hv h => hinj hu hv h]
      exact Finset.sum_congr rfl fun s hs => ite_eq_left hs
    · rw [← Finset.sum_subset hc.2.1 fun s _ hs => by rw [ite_eq_right hs, zero_smul], ← hwx,
        Finset.sum_image fun u hu v hv h => hinj hu hv h]
      exact Finset.sum_congr rfl fun s hs => by rw [ite_eq_left hs]
    · by_contra h
      exact hs (ite_eq_right h)
  · rintro ⟨W, hW, hWc⟩
    have hzero : ∀ s ∈ Fs, s ∉ c → W s = 0 := fun s _ hs => by
      by_contra h
      exact hs (hWc s h)
    have h1 : ∑ s ∈ c, W s = 1 := by
      rw [Finset.sum_subset hc.2.1 hzero]
      exact hW.sum_one
    have hx : ∑ s ∈ c, W s • b s = x := by
      rw [Finset.sum_subset hc.2.1 fun s hs hsc => by rw [hzero s hs hsc, zero_smul]]
      exact hW.sum_eq
    rw [← hx]
    exact (convex_convexHull ℝ _).sum_mem (fun s _ => hW.nonneg s) h1 fun s hs =>
      subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem b hs))

/-- A chain simplex lies in the simplex of the top face of the chain. -/
theorem convexHull_image_subset_top {c : Finset (Finset E)} (hc : IsChainIn Fs c) {s : Finset E}
    (htop : ∀ u ∈ c, u ⊆ s) :
    convexHull ℝ ((c.image b : Finset E) : Set E) ⊆ convexHull ℝ (s : Set E) := by
  refine convexHull_min (fun y hy => ?_) (convex_convexHull ℝ _)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
  exact convexHull_mono (Finset.coe_subset.2 (htop u hu))
    (intrinsicInterior_subset (hb u ((hFs u).1 (hc.2.1 hu))))

end Chains

/-! ### The derived complex -/

variable (hFs : ∀ s, s ∈ Fs ↔ s ∈ K.faces)
  (hb : ∀ s ∈ K.faces, b s ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))

/-- **The derived subdivision** of `K` with derived points `b`: the simplices are the images of
the chains of faces. -/
def derived : SimplicialComplex ℝ E where
  faces := {t | ∃ c, IsChainIn Fs c ∧ t = c.image b}
  isRelLowerSet_faces := by
    rintro t ⟨c, hc, rfl⟩
    refine ⟨(Finset.image_nonempty).2 hc.1, fun t' ht' hne => ?_⟩
    refine ⟨c.filter fun s => b s ∈ t', hc.mono (Finset.filter_subset _ _) ?_, ?_⟩
    · obtain ⟨y, hy⟩ := hne
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (ht' hy)
      exact ⟨s, Finset.mem_filter.2 ⟨hs, hy⟩⟩
    · ext y
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · intro hy
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (ht' hy)
        exact ⟨s, ⟨hs, hy⟩, rfl⟩
      · rintro ⟨s, ⟨-, hs⟩, rfl⟩
        exact hs
  indep := by
    rintro t ⟨c, hc, rfl⟩
    exact hc.affineIndependent hFs hb
  inter_subset_convexHull := by
    rintro t t' ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩ x ⟨hx, hx'⟩
    obtain ⟨W, hW, hWc⟩ := (mem_convexHull_image_chain_iff hFs hb hc).1 hx
    obtain ⟨W', hW', hWc'⟩ := (mem_convexHull_image_chain_iff hFs hb hc').1 hx'
    have hcard : ∀ u, W u ≠ 0 → u.card ≤ Fs.sup Finset.card := fun u hu =>
      Finset.le_sup (f := Finset.card) (hW.supp u hu)
    have hWW := isRep_unique (fun s hs => (hFs s).1 hs) hb _ x W W' hW hW' hcard
    subst hWW
    have hsub : (c ∩ c').Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h1 := hW.sum_one
      rw [Finset.sum_eq_zero fun s _ => ?_] at h1
      · exact zero_ne_one h1
      · by_contra hs
        have := Finset.mem_inter.2 ⟨hWc s hs, hWc' s hs⟩
        rw [hemp] at this
        exact Finset.notMem_empty s this
    have hci : IsChainIn Fs (c ∩ c') := hc.mono Finset.inter_subset_left hsub
    have hx'' := (mem_convexHull_image_chain_iff hFs hb hci).2
      ⟨W, hW, fun s hs => Finset.mem_inter.2 ⟨hWc s hs, hWc' s hs⟩⟩
    refine convexHull_mono ?_ hx''
    intro y hy
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    obtain ⟨hs1, hs2⟩ := Finset.mem_inter.1 hs
    exact ⟨Finset.mem_image_of_mem b hs1, Finset.mem_image_of_mem b hs2⟩

theorem mem_derived_faces {t : Finset E} :
    t ∈ (derived hFs hb).faces ↔ ∃ c, IsChainIn Fs c ∧ t = c.image b :=
  Iff.rfl

theorem image_mem_derived_faces {c : Finset (Finset E)} (hc : IsChainIn Fs c) :
    c.image b ∈ (derived hFs hb).faces :=
  ⟨c, hc, rfl⟩

/-- The derived complex has finitely many faces. -/
theorem finite_faces_derived : (derived hFs hb).faces.Finite :=
  (Fs.powerset.finite_toSet.image fun c => c.image b).subset fun _ ⟨c, hc, ht⟩ =>
    ⟨c, Finset.mem_coe.2 (Finset.mem_powerset.2 hc.2.1), ht.symm⟩

/-- **The derived complex subdivides `K`.** -/
theorem isSubdivision_derived : (derived hFs hb).IsSubdivision K := by
  refine ⟨Subset.antisymm ?_ fun x hx => ?_, ?_⟩
  · intro x hx
    obtain ⟨t, ⟨c, hc, rfl⟩, hxt⟩ := SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨s, hs, htop⟩ := hc.exists_top
    exact SimplicialComplex.convexHull_subset_space ((hFs s).1 (hc.2.1 hs))
      (convexHull_image_subset_top hFs hb hc htop hxt)
  · obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨W, hW, -⟩ := exists_isRep hb (fun s hs => (hFs s).2 hs) s.card s hs le_rfl x hxs
    set c := Fs.filter fun u => W u ≠ 0
    have hc : IsChainIn Fs c := by
      refine ⟨?_, Finset.filter_subset _ _, fun u hu v hv => hW.chain u v
        (Finset.mem_filter.1 hu).2 (Finset.mem_filter.1 hv).2⟩
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
      have h1 := hW.sum_one
      rw [Finset.sum_eq_zero fun u hu => not_not.1 (hemp hu)] at h1
      exact zero_ne_one h1
    refine SimplicialComplex.mem_space_iff.2 ⟨c.image b, ⟨c, hc, rfl⟩, ?_⟩
    exact (mem_convexHull_image_chain_iff hFs hb hc).2 ⟨W, hW, fun u hu =>
      Finset.mem_filter.2 ⟨hW.supp u hu, hu⟩⟩
  · rintro t ⟨c, hc, rfl⟩
    obtain ⟨s, hs, htop⟩ := hc.exists_top
    exact ⟨s, (hFs s).1 (hc.2.1 hs), convexHull_image_subset_top hFs hb hc htop⟩

/-! ### The barycentric derived subdivision -/

omit [DecidableEq E] in
/-- The centroid of a face lies in its open simplex. -/
theorem centroid_mem_intrinsicInterior {K : SimplicialComplex ℝ E} {s : Finset E}
    (hs : s ∈ K.faces) :
    s.centroid ℝ id ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) := by
  have : Nonempty s := (K.nonempty_of_mem_faces hs).coe_sort
  rw [← Finset.centroid_univ, ← Finset.setOfPred_mem, ← Subtype.range_coe_subtype]
  exact (K.indep hs).centroid_mem_intrinsicInterior_convexHull

/-- **Derived subdivisions exist**: a finite complex has a finite subdivision whose simplices are
exactly the images of the chains of faces under the centroid map. -/
theorem exists_derived {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) :
    ∃ K' : SimplicialComplex ℝ E, K'.IsSubdivision K ∧ K'.faces.Finite ∧
      ∀ t, t ∈ K'.faces ↔ ∃ c : Finset (Finset E), c.Nonempty ∧ (∀ s ∈ c, s ∈ K.faces) ∧
        (∀ s ∈ c, ∀ u ∈ c, s ⊆ u ∨ u ⊆ s) ∧ t = c.image fun s => s.centroid ℝ id := by
  have hFs : ∀ s, s ∈ hK.toFinset ↔ s ∈ K.faces := fun s => hK.mem_toFinset
  have hb : ∀ s ∈ K.faces, s.centroid ℝ id ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) :=
    fun s hs => centroid_mem_intrinsicInterior hs
  refine ⟨derived hFs hb, isSubdivision_derived hFs hb, finite_faces_derived hFs hb, fun t => ?_⟩
  rw [mem_derived_faces]
  constructor
  · rintro ⟨c, ⟨hne, hsub, hch⟩, rfl⟩
    exact ⟨c, hne, fun s hs => (hFs s).1 (hsub hs), hch, rfl⟩
  · rintro ⟨c, hne, hsub, hch, rfl⟩
    exact ⟨c, ⟨hne, fun s hs => (hFs s).2 (hsub s hs), hch⟩, rfl⟩

end TopComb
