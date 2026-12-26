module

public import TopComb.FaceNumbers.SimplicialSphere
public import TopComb.LocalHomology.TopDegree

/-!
# Gorenstein* complexes

Let `k` be a field. A finite simplicial complex `K` of dimension `d` is *Gorenstein\** over `k` if
for every face `σ`, including the empty face, the link of `σ` has the homology of a sphere of
dimension `d - |σ|` with coefficients in `k`. R. P. Stanley proved that this holds if and only if
the face ring `k[K]` is Gorenstein and `K` is not a cone; this ring-theoretic characterization is
not part of this file. The condition on the links is the definition here.

* `TopComb.IsGorensteinStar k K d`: the definition.
* `TopComb.isGorensteinStar_iff`: `K` is Gorenstein* if and only if it is Cohen–Macaulay over `k`
  and Eulerian, that is, the links of its faces have the Euler characteristics of spheres.
* `TopComb.IsGorensteinStar.hNumber_sub_eq`: the Dehn–Sommerville equations `h_i = h_{d + 1 - i}`.
* `TopComb.LocalHomology.IsHomologySphere k X d`: a space `X` is a homology manifold of dimension
  `d` over `k` that has the homology of the sphere of dimension `d`.
* `TopComb.LocalHomology.isGorensteinStar_iff_of_homeomorph`: **a triangulation of a space `X` is
  Gorenstein\* if and only if `X` is a homology sphere in this sense.** So the property is a
  topological invariant, `TopComb.LocalHomology.isGorensteinStar_congr`.
* `TopComb.LocalHomology.isGorensteinStar_of_chartedSpace`: triangulations of closed manifolds with
  the homology of a sphere.
* `TopComb.LocalHomology.isGorensteinStar_of_homeomorph_sphere`: all triangulations of spheres.

## References

* R. P. Stanley, *Combinatorics and commutative algebra*, second edition, Birkhäuser, 1996.
* J. Munkres, *Topological results in combinatorics*, Michigan Math. J. 31 (1984), 113–128.
-/

@[expose] public section

open CategoryTheory Limits TauCeti PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
  TopComb.SetChain

namespace TopComb

section Definition

variable {k : Type*} [Field k] {ι : Type*} {K : PreAbstractSimplicialComplex ι} {d : ℕ}

variable (k K d) in
/-- A complex `K` of dimension `d` is **Gorenstein\*** over the field `k` if the link of every face
`σ`, including the empty face, has the reduced homology of a sphere of dimension `d - |σ|`: it
vanishes below this degree, and it is one-dimensional in this degree. As the link has no faces with
more than `d + 1 - |σ|` vertices, the homology in the top degree is the space of the cycles on the
faces with `d + 1 - |σ|` vertices. For a face with `d + 1` vertices the link is empty, a sphere of
dimension `-1`. -/
def IsGorensteinStar [DecidableEq ι] : Prop :=
  (∀ σ ∈ K, σ.card ≤ d + 1) ∧ ∀ σ ∈ augFaces K,
    IsAcyclicBelow k (link K σ) (d + 1 - σ.card) ∧
    ∀ _ : LinearOrder ι,
      Module.finrank k (cyclesOfCard k (augFaces (link K σ)) (d + 1 - σ.card)) = 1

/-- The top homology and the Euler characteristic. -/
theorem finrank_cyclesOfCard_eq_eulerChar [LinearOrder ι] {L : PreAbstractSimplicialComplex ι}
    (hL : L.faces.Finite) {n : ℕ} (hn : ∀ τ ∈ L, τ.card ≤ n) (h : IsAcyclicBelow k L n) :
    (Module.finrank k (cyclesOfCard k (augFaces L) n) : ℤ) = (-1) ^ n * (1 - L.eulerChar) := by
  have hfin : (augFaces L).Finite := ((Set.finite_singleton ∅).union hL).subset fun _ h => h
  have h1 := finrank_cyclesOfCard (k := k) augFaces_down hfin (isAcyclicBelow_iff.mp h)
  have h2 : ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (faces (augFaces L) i).ncard =
      1 - L.eulerChar := by
    cases n with
    | succ n =>
      rw [← neg_reducedEulerChar_eq_sum_ncard hL hn, reducedEulerChar_def]
      ring
    | zero =>
      have hbot : L = ⊥ := by
        by_contra hne
        obtain ⟨τ, hτ⟩ := exists_mem_of_ne_bot hne
        have := (L.isRelLowerSet_faces hτ).1.card_pos
        have := hn τ hτ
        omega
      subst hbot
      have h4 : faces (augFaces (⊥ : PreAbstractSimplicialComplex ι)) 0 = {∅} := by
        refine Set.ext fun s => ⟨fun h => Finset.card_eq_zero.mp h.2, ?_⟩
        rintro rfl
        exact ⟨.inl rfl, rfl⟩
      simp [h4]
  rw [h2] at h1
  rw [← h1, ← mul_assoc, ← mul_pow]
  simp

variable [DecidableEq ι]

theorem card_add_card_le_of_mem_link (hd : ∀ σ ∈ K, σ.card ≤ d + 1) {σ τ : Finset ι}
    (hτ : τ ∈ link K σ) : τ.card ≤ d + 1 - σ.card := by
  obtain ⟨-, hdis, hτ⟩ := mem_link.mp hτ
  have := hd _ hτ
  rw [Finset.card_union_of_disjoint hdis] at this
  omega

theorem link_faces_finite [Finite ι] (σ : Finset ι) : (link K σ).faces.Finite := Set.toFinite _

/-- The condition on the top homology of the links in terms of Euler characteristics. -/
theorem isGorensteinStar_iff_eulerChar [Finite ι] : IsGorensteinStar k K d ↔
    (∀ σ ∈ K, σ.card ≤ d + 1) ∧ ∀ σ ∈ augFaces K, IsAcyclicBelow k (link K σ) (d + 1 - σ.card) ∧
      1 - (link K σ).eulerChar = (-1) ^ (d + 1 - σ.card) := by
  refine and_congr_right fun hd => forall₂_congr fun σ _ => and_congr_right fun h => ?_
  have key (o : LinearOrder ι) := finrank_cyclesOfCard_eq_eulerChar (link_faces_finite σ)
    (fun τ hτ => card_add_card_le_of_mem_link hd hτ) h
  have hs : ((-1 : ℤ) ^ (d + 1 - σ.card)) * (-1) ^ (d + 1 - σ.card) = 1 := by
    rw [← mul_pow]
    simp
  constructor
  · intro h1
    obtain ⟨o⟩ := exists_linearOrder ι
    have h2 := key o
    rw [h1 o] at h2
    push_cast at h2
    linear_combination (-(-1 : ℤ) ^ (d + 1 - σ.card)) * h2 - (1 - (link K σ).eulerChar) * hs
  · intro h1 o
    have h2 := key o
    rw [h1, hs] at h2
    exact_mod_cast h2

theorem IsGorensteinStar.ne_bot (h : IsGorensteinStar k K d) : K ≠ ⊥ := by
  rintro rfl
  have h1 := (h.2 ∅ empty_mem_augFaces).1
  rw [link_empty] at h1
  exact (h1.mono (by simp)).exists_mem.elim fun _ h => notMem_bot h

theorem IsGorensteinStar.isCohenMacaulay (h : IsGorensteinStar k K d) : IsCohenMacaulay k K :=
  FaceRing.isCohenMacaulay_of_isAcyclicBelow_link h.1 fun σ hσ => (h.2 σ hσ).1

theorem IsGorensteinStar.isPure [Finite ι] (h : IsGorensteinStar k K d) : IsPure K d :=
  FaceRing.isPure_of_isAcyclicBelow_link (Set.toFinite _) h.1 fun σ hσ => (h.2 σ hσ).1

theorem IsGorensteinStar.exists_card_eq [Finite ι] (h : IsGorensteinStar k K d) :
    ∃ σ ∈ K, σ.card = d + 1 := by
  obtain ⟨σ, hσ⟩ := exists_mem_of_ne_bot h.ne_bot
  obtain ⟨τ, hτ, -, hc⟩ := isPure_iff.mp h.isPure σ hσ
  exact ⟨τ, hτ, hc⟩

/-- **Gorenstein\* complexes are the Eulerian Cohen–Macaulay complexes** (compare R. P. Stanley,
*Combinatorics and commutative algebra*). A complex on a finite set of vertices is Gorenstein* of
dimension `d` over `k` if and only if it has the dimension `d`, is Cohen–Macaulay over `k`, and the
links of its faces have the Euler characteristics of spheres of dimension `d - |σ|`. -/
theorem isGorensteinStar_iff [Finite ι] : IsGorensteinStar k K d ↔
    (∃ σ ∈ K, σ.card = d + 1) ∧ IsCohenMacaulay k K ∧ K.IsEulerianSphere (d + 1) := by
  constructor
  · intro h
    refine ⟨h.exists_card_eq, h.isCohenMacaulay, isEulerianSphere_iff.mpr ⟨Set.toFinite _, h.1, ?_⟩⟩
    have h' := (isGorensteinStar_iff_eulerChar.mp h).2
    refine ⟨?_, fun σ hσ => (h' σ (.inr hσ)).2⟩
    have := (h' ∅ empty_mem_augFaces).2
    rwa [link_empty, Finset.card_empty, Nat.sub_zero] at this
  · rintro ⟨⟨ρ, hρ, hc⟩, hCM, hE⟩
    obtain ⟨-, hd, h0, h1⟩ := isEulerianSphere_iff.mp hE
    have hpure : IsPure K d := by
      have := hCM.isPure (σ := ρ) ⟨hρ, fun τ hτ hs =>
        (Finset.eq_of_subset_of_card_le hs (by rw [hc]; exact hd τ hτ)).ge⟩
      rwa [hc, Nat.add_sub_cancel] at this
    have hne : K ≠ ⊥ := fun h => notMem_bot (h ▸ hρ)
    have hac := (isCohenMacaulay_iff_of_isPure hpure hne).mp hCM
    refine isGorensteinStar_iff_eulerChar.mpr ⟨hd, fun σ hσ => ⟨hac σ hσ, ?_⟩⟩
    rcases hσ with rfl | hσ
    · rwa [link_empty, Finset.card_empty, Nat.sub_zero]
    · exact h1 σ hσ

/-- **The Dehn–Sommerville equations** for Gorenstein* complexes. -/
theorem IsGorensteinStar.hNumber_sub_eq [Finite ι] (h : IsGorensteinStar k K d) {i : ℕ}
    (hi : i ≤ d + 1) : K.hNumber (d + 1) (d + 1 - i) = K.hNumber (d + 1) i :=
  (isGorensteinStar_iff.mp h).2.2.hNumber_sub_eq hi

/-- The property does not change under injective maps of the vertices. -/
theorem isGorensteinStar_map_iff [Finite ι] {κ : Type*} [Finite κ] [DecidableEq κ] {f : ι → κ}
    (hf : Function.Injective f) : IsGorensteinStar k (K.map f) d ↔ IsGorensteinStar k K d := by
  rw [isGorensteinStar_iff_eulerChar, isGorensteinStar_iff_eulerChar]
  have hchi (σ : Finset ι) :
      (link (K.map f) (σ.image f)).eulerChar = (link K σ).eulerChar := by
    have := reducedEulerChar_map_of_injective (K := link K σ) hf
    rw [reducedEulerChar_def, reducedEulerChar_def, map_link f hf] at this
    linarith
  refine and_congr ⟨fun h σ hσ => ?_, fun h τ hτ => ?_⟩ ⟨fun h σ hσ => ?_, fun h τ hτ => ?_⟩
  · rw [← Finset.card_image_of_injective σ hf]
    exact h _ (mem_map_iff.mpr ⟨σ, hσ, rfl⟩)
  · obtain ⟨σ, hσ, rfl⟩ := mem_map_iff.mp hτ
    rw [Finset.card_image_of_injective σ hf]
    exact h σ hσ
  · have := h _ (mem_augFaces_map_iff.mpr ⟨σ, hσ, rfl⟩)
    rwa [hchi, ← map_link f hf, isAcyclicBelow_map_iff hf,
      Finset.card_image_of_injective _ hf] at this
  · obtain ⟨σ, hσ, rfl⟩ := mem_augFaces_map_iff.mp hτ
    rw [hchi, ← map_link f hf, isAcyclicBelow_map_iff hf, Finset.card_image_of_injective _ hf]
    exact h σ hσ

end Definition

namespace LocalHomology

variable {k : Type} [Field k] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {d : ℕ}

variable (k X d) in
/-- A space `X` is a **homology sphere** of dimension `d` over the field `k`, in the strong sense:
the reduced homology of `X` is one-dimensional in degree `d` and zero in the other degrees, and the
same holds for the local homology groups `H_i(X, X ∖ {x}; k)` at all points `x`. The second
condition says that `X` is a homology manifold without boundary. -/
structure IsHomologySphere : Prop where
  isZero_reduced : ∀ i, i ≠ d →
    IsZero ((reducedSingularHomologyFunctor (ModuleCat.of k k) i).obj (TopCat.of X))
  finrank_reduced : Module.finrank k
    ((reducedSingularHomologyFunctor (ModuleCat.of k k) d).obj (TopCat.of X)) = 1
  isZero_local : ∀ x : X, ∀ i, i ≠ d → IsZero (localHomology (ModuleCat.of k k) {x} i)
  finrank_local : ∀ x : X,
    Module.finrank k (localHomology (ModuleCat.of k k) {x} d : ModuleCat.{0} k) = 1

theorem IsHomologySphere.of_homeomorph (h : IsHomologySphere k X d) (e : X ≃ₜ Y) :
    IsHomologySphere k Y d where
  isZero_reduced i hi := (h.isZero_reduced i hi).of_iso
    (e.symm.toHomotopyEquiv.reducedSingularHomologyIso _ i)
  finrank_reduced := (e.symm.toHomotopyEquiv.reducedSingularHomologyIso
    (ModuleCat.of k k) d).toLinearEquiv.finrank_eq.trans h.finrank_reduced
  isZero_local y i hi := (h.isZero_local (e.symm y) i hi).of_iso (isoOfHomeomorph _ e.symm y i)
  finrank_local y := (isoOfHomeomorph (ModuleCat.of k k) e.symm y d).toLinearEquiv.finrank_eq.trans
    (h.finrank_local (e.symm y))

theorem isGorensteinStar_iff_poly {ι : Type} [Finite ι] [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} :
    IsGorensteinStar k K d ↔ IsHomologySphere k (Nerve.Poly K) d := by
  have := Fintype.ofFinite ι
  have hs (n : ℕ) : ((-1 : ℤ) ^ n) * (-1) ^ n = 1 := by
    rw [← mul_pow]
    simp
  constructor
  · intro h
    have hdim := localHomology_dimension (R := k) h.1 h.exists_card_eq (Homeomorph.refl _)
    have hCM := (isCohenMacaulay_iff_of_homeomorph h.1 h.exists_card_eq
      (Homeomorph.refl _)).mp h.isCohenMacaulay
    obtain ⟨hd, h'⟩ := isGorensteinStar_iff_eulerChar.mp h
    have h0 := h' ∅ empty_mem_augFaces
    rw [link_empty, Finset.card_empty, Nat.sub_zero] at h0
    refine ⟨fun i hi => ?_, ?_, fun x i hi => ?_, fun x => ?_⟩
    · rcases hi.lt_or_gt with hi | hi
      · exact hCM.1 i hi
      · obtain ⟨o⟩ := exists_linearOrder ι
        exact (isZero_reducedHomology_iff k K i).mpr
          (acyc_of_card_lt k (Nat.succ_pos i) fun τ hτ => (hd τ hτ).trans_lt (by omega))
    · have h1 := finrank_reducedHomology_eq k hd h0.1
      rw [reducedEulerChar_def] at h1
      have h2 := hs d
      have h3 := h0.2
      rw [pow_succ] at h3
      have : (Module.finrank k ((reducedSingularHomologyFunctor (ModuleCat.of k k) d).obj
          (TopCat.of (Nerve.Poly K))) : ℤ) = 1 := by
        linear_combination h1 - (-1) ^ d * h3 + h2
      exact_mod_cast this
    · rcases hi.lt_or_gt with hi | hi
      · exact hCM.2 x i hi
      · exact hdim.1 x i hi
    · have hx := h' _ (.inr x.2)
      have h1 := finrank_localHomology_eq k hd x hx.1
      rw [hx.2, hs] at h1
      exact_mod_cast h1
  · intro h
    have hK : K ≠ ⊥ := by
      rintro rfl
      have hE : IsEmpty (TopCat.of (Nerve.Poly (⊥ : PreAbstractSimplicialComplex ι))) :=
        ⟨fun x => notMem_bot (τ := x.1.1.support) x.2⟩
      have h1 := h.finrank_reduced
      have := ModuleCat.subsingleton_of_isZero
        (isZero_reducedSingularHomologyFunctor_of_isEmpty (ModuleCat.of k k)
          (TopCat.of (Nerve.Poly (⊥ : PreAbstractSimplicialComplex ι))) d)
      rw [Module.finrank_zero_of_subsingleton] at h1
      exact zero_ne_one h1
    obtain ⟨d', hd, hσ⟩ := (FaceRing.eq_bot_or_exists_card_eq K).resolve_left hK
    obtain ⟨x, hx⟩ := (localHomology_dimension (R := k) hd hσ (Homeomorph.refl _)).2
    obtain rfl : d' = d := by
      by_contra hne
      exact hx (h.isZero_local x d' hne)
    have hglob := (isHomologyAcyclicBelow_iff (R := k) hK (Homeomorph.refl _)).mp
      fun i (hi : i < d') => h.isZero_reduced i hi.ne
    have hloc := (isLocallyAcyclicBelow_iff (R := k) (K := K) (Homeomorph.refl _)).mp
      fun x i (hi : i < d') => h.isZero_local x i hi.ne
    refine isGorensteinStar_iff_eulerChar.mpr ⟨hd, fun σ hσ => ?_⟩
    rcases hσ with rfl | hσ
    · rw [link_empty, Finset.card_empty, Nat.sub_zero]
      refine ⟨hglob, ?_⟩
      have h1 := finrank_reducedHomology_eq k hd hglob
      rw [h.finrank_reduced, reducedEulerChar_def] at h1
      push_cast at h1
      rw [pow_succ]
      linear_combination (-1 : ℤ) ^ d' * h1 + (K.eulerChar - 1) * hs d'
    · refine ⟨hloc σ hσ, ?_⟩
      obtain ⟨x, rfl⟩ := exists_support_eq hσ
      have h1 := finrank_localHomology_eq k hd x (hloc _ hσ)
      rw [h.finrank_local x] at h1
      push_cast at h1
      linear_combination (-(-1 : ℤ) ^ (d' + 1 - x.1.1.support.card)) * h1 -
        (1 - (link K x.1.1.support).eulerChar) * hs (d' + 1 - x.1.1.support.card)

variable {ι κ : Type*} [Finite ι] [Finite κ] [DecidableEq ι] [DecidableEq κ]
  {K : PreAbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex κ}

/-- **Gorenstein\* complexes are the triangulated homology spheres.** A triangulation `K` of a space
`X` on a finite set of vertices is Gorenstein* of dimension `d` over the field `k` if and only if
`X` is a homology manifold with the homology of a sphere of dimension `d`. -/
theorem isGorensteinStar_iff_of_homeomorph (e : Nerve.Poly K ≃ₜ X) :
    IsGorensteinStar k K d ↔ IsHomologySphere k X d := by
  obtain ⟨n, f, hf, ⟨e'⟩⟩ := exists_relabel K
  rw [← isGorensteinStar_map_iff hf, isGorensteinStar_iff_poly]
  exact ⟨fun h => h.of_homeomorph (e'.symm.trans e), fun h => h.of_homeomorph (e.symm.trans e')⟩

/-- **The Gorenstein\* property is a topological invariant.** -/
theorem isGorensteinStar_congr (e : Nerve.Poly K ≃ₜ Nerve.Poly L) :
    IsGorensteinStar k K d ↔ IsGorensteinStar k L d := by
  obtain ⟨n, f, hf, ⟨e'⟩⟩ := exists_relabel L
  rw [isGorensteinStar_iff_of_homeomorph (e.trans e'), isGorensteinStar_iff_of_homeomorph e']

/-- **Triangulated manifolds with the homology of a sphere are Gorenstein\*.** -/
theorem isGorensteinStar_of_chartedSpace [T1Space X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
    (h₁ : ∀ i, i ≠ d →
      IsZero ((reducedSingularHomologyFunctor (ModuleCat.of k k) i).obj (TopCat.of X)))
    (h₂ : Module.finrank k
      ((reducedSingularHomologyFunctor (ModuleCat.of k k) d).obj (TopCat.of X)) = 1)
    (e : Nerve.Poly K ≃ₜ X) : IsGorensteinStar k K d :=
  (isGorensteinStar_iff_of_homeomorph e).mpr
    { isZero_reduced := h₁
      finrank_reduced := h₂
      isZero_local := fun x _ => isZero_of_chartedSpace x
      finrank_local := fun x => (localHomologySingletonLinearEquiv
        (ModuleCat.of k k) (E := EuclideanSpace ℝ (Fin d)) finrank_euclideanSpace_fin
          (LinearEquiv.refl k k) x).finrank_eq.trans (Module.finrank_self k) }

/-- **Triangulated spheres are Gorenstein\*** over every field. -/
theorem isGorensteinStar_of_homeomorph_sphere {k : Type*} [Field k]
    (e : Nerve.Poly K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    IsGorensteinStar k K d := by
  have hne := FaceNumbers.ne_bot_of_homeomorph_sphere e
  obtain ⟨σ, hσ⟩ := exists_mem_of_ne_bot hne
  obtain ⟨τ, hτ, -, hc⟩ :=
    isPure_iff.mp (FaceNumbers.isPure_of_homeomorph_sphere (Set.toFinite _) e) σ hσ
  exact isGorensteinStar_iff.mpr ⟨⟨τ, hτ, hc⟩,
    FaceNumbers.isCohenMacaulay_of_homeomorph_sphere (Set.toFinite _) e,
    FaceNumbers.isEulerianSphere_of_homeomorph_sphere (Set.toFinite _) e⟩

end LocalHomology

end TopComb
