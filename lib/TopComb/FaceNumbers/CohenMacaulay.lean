module

public import TopComb.FaceNumbers.SimplicialSphere
public import TopComb.FaceNumbers.UpperBound
public import TopComb.FaceRing.Reisner
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# The upper bound theorem for Cohen–Macaulay complexes and simplicial spheres

Let `K` be a finite complex of dimension `d` with `n` vertices that is Cohen–Macaulay over a
nontrivial commutative ring.

* `TopComb.FaceNumbers.hNumber_nonneg_of_isCohenMacaulay`,
  `TopComb.FaceNumbers.hNumber_le_of_isCohenMacaulay`: **the h-vector of a Cohen–Macaulay complex**
  satisfies `0 ≤ h_i ≤ binom (n - d - 1 + i - 1) i`.
* `TopComb.FaceNumbers.faceCount_le_of_isCohenMacaulay`: if in addition `h_{d+1-i} = h_i`, the complex
  has at most as many `j`-dimensional faces as the cyclic polytope of dimension `d + 1` with `n`
  vertices.
* `TopComb.FaceNumbers.faceCount_le_of_homeomorph_sphere`: **the upper bound theorem for simplicial
  spheres**: a triangulation of the sphere `S^d` with `n` vertices has at most as many
  `j`-dimensional faces as the cyclic polytope of dimension `d + 1` with `n` vertices.
* `TopComb.FaceNumbers.faceCount_le_of_isCohenMacaulay_zmod_two`: the same for homology spheres
  modulo two.

The source is R. Stanley, *The upper bound conjecture and Cohen–Macaulay rings*, Stud. Appl. Math. 54
(1975), 135–142. The number `h_i` is the dimension of the part of degree `i` of the face ring modulo a
linear system of parameters (`TopComb.FaceRing.finrank_gradedPiece_of_isCohenMacaulay`), and this
part is spanned by the monomials of degree `i` in `n - d - 1` variables.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti TauCeti.PreAbstractSimplicialComplex
  TopComb.FaceRing Metric

namespace TopComb.FaceNumbers

universe u

variable {ι : Type*} {K : PreAbstractSimplicialComplex ι} {d : ℕ}

/-! ### Injective maps of the vertices -/

section Relabel

variable [DecidableEq ι] {κ : Type*} (L : PreAbstractSimplicialComplex κ) (f : κ ↪ ι)

theorem faceCount_map (j : ℕ) : (L.map f).faceCount j = L.faceCount j := by
  rw [faceCount_def, faceCount_def]
  symm
  refine Set.ncard_congr (fun s _ => s.image f) ?_ ?_ ?_
  · rintro s ⟨hs, hc⟩
    exact ⟨mem_map_iff.mpr ⟨s, hs, rfl⟩, by rw [Finset.card_image_of_injective _ f.injective, hc]⟩
  · exact fun s t _ _ h => Finset.image_injective f.injective h
  · rintro t ⟨ht, hc⟩
    obtain ⟨s, hs, rfl⟩ := mem_map_iff.mp ht
    exact ⟨s, ⟨hs, by rwa [Finset.card_image_of_injective _ f.injective] at hc⟩, rfl⟩

theorem augFaceCount_map (j : ℕ) : (L.map f).augFaceCount j = L.augFaceCount j := by
  rcases j with _ | j
  · rw [augFaceCount_zero, augFaceCount_zero]
  · rw [augFaceCount_succ, augFaceCount_succ, faceCount_map]

theorem hNumber_map (n i : ℕ) : (L.map f).hNumber n i = L.hNumber n i := by
  rcases le_or_gt i n with hi | hi
  · rw [hNumber_eq_sum hi, hNumber_eq_sum hi]
    simp only [augFaceCount_map]
  · rw [hNumber_eq_zero_of_lt hi, hNumber_eq_zero_of_lt hi]

theorem isPure_map_iff : IsPure (L.map f) d ↔ IsPure L d := by
  rw [isPure_iff, isPure_iff]
  constructor
  · intro h s hs
    obtain ⟨t, ht, hst, hc⟩ := h (s.image f) (mem_map_iff.mpr ⟨s, hs, rfl⟩)
    obtain ⟨u, hu, rfl⟩ := mem_map_iff.mp ht
    exact ⟨u, hu, (Finset.image_subset_image_iff f.injective).mp hst,
      by rwa [Finset.card_image_of_injective _ f.injective] at hc⟩
  · intro h t ht
    obtain ⟨s, hs, rfl⟩ := mem_map_iff.mp ht
    obtain ⟨u, hu, hsu, hc⟩ := h s hs
    exact ⟨u.image f, mem_map_iff.mpr ⟨u, hu, rfl⟩, Finset.image_subset_image hsu,
      by rwa [Finset.card_image_of_injective _ f.injective]⟩

end Relabel

theorem card_vertices_eq_faceCount_zero : Nat.card {a : ι // ({a} : Finset ι) ∈ K} =
    K.faceCount 0 := by
  rw [faceCount_def, ← Nat.card_coe_set_eq]
  refine Nat.card_congr (Equiv.ofBijective (fun a => ⟨{a.1}, a.2, Finset.card_singleton _⟩) ⟨?_, ?_⟩)
  · exact fun a b h => Subtype.ext (Finset.singleton_injective (congrArg Subtype.val h))
  · rintro ⟨s, hs, hc⟩
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
    exact ⟨⟨v, hs⟩, rfl⟩

/-! ### The h-vector of a Cohen–Macaulay complex -/

/-- A complex that is Cohen–Macaulay over a nontrivial commutative ring is Cohen–Macaulay over an
infinite field. -/
theorem exists_infinite_field_isCohenMacaulay [DecidableEq ι] {R : Type u} [CommRing R] [Nontrivial R]
    (h : IsCohenMacaulay R K) :
    ∃ (k : Type u) (_ : Field k), Infinite k ∧ IsCohenMacaulay k K := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let := Ideal.Quotient.field m
  exact ⟨AlgebraicClosure (R ⧸ m), inferInstance, inferInstance,
    h.ringHom ((algebraMap (R ⧸ m) (AlgebraicClosure (R ⧸ m))).comp (Ideal.Quotient.mk m))⟩

variable {R : Type u} [CommRing R] [Nontrivial R]

/-- The `h`-numbers of a Cohen–Macaulay complex are dimensions of vector spaces, and they are bounded
by the numbers of monomials in `n - d - 1` variables. -/
theorem exists_hNumber_eq_of_isCohenMacaulay [DecidableEq ι] (h : IsCohenMacaulay R K)
    (hK : K.faces.Finite) (hpure : K.IsPure d) (hne : K ≠ ⊥) (i : ℕ) :
    ∃ m : ℕ, K.hNumber (d + 1) i = m ∧ m ≤ (K.faceCount 0 - (d + 1) + i - 1).choose i := by
  classical
  obtain ⟨k, _, _, hk⟩ := exists_infinite_field_isCohenMacaulay h
  have : Finite {a : ι // ({a} : Finset ι) ∈ K} :=
    (hK.preimage Finset.singleton_injective.injOn).to_subtype
  have := Fintype.ofFinite {a : ι // ({a} : Finset ι) ∈ K}
  set f : {a : ι // ({a} : Finset ι) ∈ K} ↪ ι := Function.Embedding.subtype _
  set L := (PreCx.toCx K).toPreAbstractSimplicialComplex
  have hL : L.map f = K := PreCx.toCx_map K
  have hLk : IsCohenMacaulay k L := by rwa [← isCohenMacaulay_map_iff f.injective, hL]
  have hLp : IsPure L d := by rwa [← isPure_map_iff L f, hL]
  have hLne : L ≠ ⊥ := by
    intro h0
    obtain ⟨s, hs⟩ := exists_mem_of_ne_bot hne
    rw [← hL] at hs
    obtain ⟨t, ht, -⟩ := mem_map_iff.mp hs
    exact notMem_bot (h0 ▸ ht)
  obtain ⟨Θ, hΘ⟩ := exists_spansInitial_of_infinite k (d + 1) L
  obtain ⟨s, hs⟩ := exists_mem_of_ne_bot hLne
  obtain ⟨σ, hσ, -, hc⟩ := isPure_iff.mp hLp s hs
  refine ⟨Module.finrank k (gradedPiece L Θ i), ?_, ?_⟩
  · rw [finrank_gradedPiece_of_isCohenMacaulay hLk hLp hLne hΘ, ← hNumber_map L f, hL]
  · have := finrank_gradedPiece_le L (hΘ.spansFace (.inr hσ) hc.le) hc i
    rwa [← Nat.card_eq_fintype_card, card_vertices_eq_faceCount_zero] at this

/-- **The h-vector of a Cohen–Macaulay complex is nonnegative** (R. Stanley, 1975). -/
theorem hNumber_nonneg_of_isCohenMacaulay [DecidableEq ι] (h : IsCohenMacaulay R K)
    (hK : K.faces.Finite) (hpure : K.IsPure d) (hne : K ≠ ⊥) (i : ℕ) : 0 ≤ K.hNumber (d + 1) i := by
  obtain ⟨m, hm, -⟩ := exists_hNumber_eq_of_isCohenMacaulay h hK hpure hne i
  rw [hm]
  exact Int.natCast_nonneg m

/-- **The upper bound for the h-vector of a Cohen–Macaulay complex** (R. Stanley, 1975). If `K` is a
finite Cohen–Macaulay complex of dimension `d` with `n` vertices, then
`h_i ≤ binom (n - d - 1 + i - 1) i` for all `i`. -/
theorem hNumber_le_of_isCohenMacaulay [DecidableEq ι] (h : IsCohenMacaulay R K)
    (hK : K.faces.Finite) (hpure : K.IsPure d) (hne : K ≠ ⊥) (i : ℕ) :
    K.hNumber (d + 1) i ≤ (K.faceCount 0 - (d + 1) + i - 1).choose i := by
  obtain ⟨m, hm, hle⟩ := exists_hNumber_eq_of_isCohenMacaulay h hK hpure hne i
  rw [hm]
  exact_mod_cast hle

/-! ### The upper bound theorem -/

/-- **The upper bound theorem for Cohen–Macaulay complexes that satisfy the Dehn–Sommerville
equations** (R. Stanley, 1975). -/
theorem faceCount_le_of_isCohenMacaulay [DecidableEq ι] (h : IsCohenMacaulay R K)
    (hK : K.faces.Finite) (hpure : K.IsPure d) (hne : K ≠ ⊥)
    (hsymm : ∀ i ≤ d + 1, K.hNumber (d + 1) (d + 1 - i) = K.hNumber (d + 1) i) (j : ℕ) :
    K.faceCount j ≤ cyclicFaceNumber (K.faceCount 0) (d + 1) (j + 1) := by
  rcases le_or_gt j d with hj | hj
  · rw [← augFaceCount_succ]
    exact augFaceCount_le_cyclicFaceNumber hsymm
      (fun i _ => hNumber_le_of_isCohenMacaulay h hK hpure hne i) (Nat.succ_le_succ hj)
  · have h0 : K.faceCount j = 0 := by
      rw [faceCount_def]
      refine (congrArg Set.ncard (Set.eq_empty_of_forall_notMem fun s hs => ?_)).trans
        (Set.ncard_empty _)
      have h1 := hpure.card_le hs.1
      have h2 := hs.2
      omega
    rw [h0]
    exact Nat.zero_le _

/-- **The upper bound theorem for simplicial spheres** (R. Stanley, 1975). A finite simplicial complex
with `n` vertices whose polyhedron is homeomorphic to the sphere `S^d` has at most as many
`j`-dimensional faces as the cyclic polytope of dimension `d + 1` with `n` vertices. -/
theorem faceCount_le_of_homeomorph_sphere (hK : K.faces.Finite)
    (e : Nerve.Poly K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) (j : ℕ) :
    K.faceCount j ≤ cyclicFaceNumber (K.faceCount 0) (d + 1) (j + 1) := by
  classical
  exact faceCount_le_of_isCohenMacaulay (isCohenMacaulay_of_homeomorph_sphere (R := ℚ) hK e) hK
    (isPure_of_homeomorph_sphere hK e) (ne_bot_of_homeomorph_sphere e)
    (fun _ hi => (isEulerianSphere_of_homeomorph_sphere hK e).hNumber_sub_eq hi) j

/-- **The upper bound theorem for homology spheres modulo two.** Let `K` be a finite pure complex of
dimension `d` with `n` vertices that is Cohen–Macaulay over `𝔽₂`, and let each face with `d` vertices
(the empty face, if `d = 0`) lie in exactly two facets. Then `K` has at most as many `j`-dimensional
faces as the cyclic polytope of dimension `d + 1` with `n` vertices. -/
theorem faceCount_le_of_isCohenMacaulay_zmod_two [DecidableEq ι] (h : IsCohenMacaulay (ZMod 2) K)
    (hK : K.faces.Finite) (hpure : K.IsPure d) (hne : K ≠ ⊥)
    (h2 : ∀ ρ ∈ augFaces K, ρ.card = d →
      {τ | τ ∈ augFaces K ∧ ρ ⊆ τ ∧ τ.card = d + 1}.ncard = 2) (j : ℕ) :
    K.faceCount j ≤ cyclicFaceNumber (K.faceCount 0) (d + 1) (j + 1) :=
  faceCount_le_of_isCohenMacaulay h hK hpure hne (fun _ hi =>
    (isEulerianSphere_of_isCohenMacaulay_zmod_two h hK hpure hne h2).hNumber_sub_eq hi) j

end TopComb.FaceNumbers
