module

public import TopComb.EquivariantHomotopy.LefschetzIndex.RetractionClass
public import TopComb.EquivariantHomotopy.LefschetzIndex.SphereClass
public import TopComb.GCW.LefschetzCompact.SingularLefschetz
public import TopComb.EquivariantRetracts.Products

/-!
# The degree of the index map of a neighbourhood retraction

Let `X` be a compact subset of a real vector space `E` of dimension `n ≥ 2`, `U` an open
neighbourhood of `X`, `r : U → X` a retraction and `φ` a self-map of `X`. Let `f` be a self-map of
the one-point compactification `S^E` with `f⁻¹(0) ⊆ U`, which is given near its zeros by a map `F`
that is homotopic to `u ↦ u - φ (r u)`, as maps of pairs `(U, U ∖ X) → (E, E ∖ 0)`.

* `TopComb.selfMapDegree_eq_lefschetzNumber`: the degree of `f` is the Lefschetz number of `φ`;
* `TopComb.selfMapDegree_eq_eulerChar`: for `φ = id` it is the Euler characteristic of `X`.

This is T. tom Dieck, *Transformation Groups*, pp. 156-157, for the trivial group. The proof
uses the slant products of `TopComb.PairHomology.map_subRetraction_eq` instead of a triangulation.
-/

@[expose] public section

noncomputable section

open Set Metric Module OnePoint unitInterval

namespace TopComb

open PairHomology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
  {X U : Set E}

/-- A subset with a neighbourhood retraction, in a finite-dimensional space, is an ENR. -/
theorem isENR_of_neighborhoodRetraction (hU : IsOpen U) (hXU : X ⊆ U)
    (r : C(U, X)) (hr : ∀ u : U, ∀ h : (u : E) ∈ X, r u = ⟨u, h⟩) : IsENR X := by
  classical
  rcases isEmpty_or_nonempty X with h | ⟨⟨x₀⟩⟩
  · exact Or.inl h
  · let r' : E → X := fun u ↦ if h : u ∈ U then r ⟨u, h⟩ else x₀
    have h1 (u : U) : r' u = r u := dite_eq_left u.2
    refine isENR_of_retraction (g := ((↑) : X → E)) (r := r') continuous_subtype_val hU
      (fun x ↦ hXU x.2) ?_ fun x ↦ ?_
    · refine continuousOn_iff_continuous_domRestrict.2 (r.continuous.congr fun u ↦ (h1 u).symm)
    · exact (h1 ⟨x, hXU x.2⟩).trans (hr _ x.2)

/-- **The Lefschetz–Hopf theorem** for a compact set `X ⊆ E` with a neighbourhood retraction
`r : U → X`: if a self-map `f` of `S^E` has the zeros `X`, and is on `U` homotopic to
`u ↦ u - φ (r u)` by a homotopy without zeros on `U ∖ X`, then its degree is the Lefschetz number of
`φ`. -/
theorem selfMapDegree_eq_lefschetzNumber (hE : finrank ℝ E = n) (hn : 2 ≤ n) (hX : IsCompact X)
    (hU : IsOpen U) (hXU : X ⊆ U) (r : C(U, X)) (hr : ∀ u : U, ∀ h : (u : E) ∈ X, r u = ⟨u, h⟩)
    (φ : C(X, X)) (f : C(OnePoint E, OnePoint E)) (F : C(U, E))
    (hfF : ∀ u : U, f (u : E) = (F u : OnePoint E))
    (hf : ∀ z, f z = ((0 : E) : OnePoint E) → z ∈ ((↑) : E → OnePoint E) '' X)
    (H : F.Homotopy (subRetraction r φ)) (hH : ∀ t, ∀ u : U, (u : E) ∉ X → H (t, u) ≠ 0) :
    (selfMapDegree n f : ℚ) = φ.lefschetzNumber ℚ := by
  subst hE
  set n := finrank ℝ E
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega : 0 < n)
  have hENR : IsENR X := isENR_of_neighborhoodRetraction hU hXU r hr
  have : CompactSpace X := isCompact_iff_compactSpace.1 hX
  have := hENR.finite_singularHomology_rat
  -- a ball which contains `X`
  obtain ⟨R, hR₀, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ X ⊆ closedBall 0 R := by
    obtain ⟨R, hR⟩ := hX.isBounded.subset_closedBall (0 : E)
    exact ⟨max R 0, le_max_right _ _, hR.trans (closedBall_subset_closedBall (le_max_left _ _))⟩
  have hX' : Xᶜ.Nonempty := by
    rw [nonempty_compl]
    rintro rfl
    exact noncompact_univ E hX
  -- the generators
  obtain ⟨o, ho, hspan⟩ : ∃ o : Rel ℚ E ({0}ᶜ : Set E) n, o ≠ 0 ∧ ∀ z, ∃ t : ℚ, z = t • o := by
    rw [hm]
    exact exists_generator ℚ hm
  obtain ⟨a, rfl⟩ := (bijective_map_id_closedBall ℚ hR₀ (id_mem_compl_zero hR₀) n).2 o
  obtain ⟨w, hw⟩ := exists_isLocalization ℚ hX hU hXU hR a
  have hz := subsingleton_rel_compl_zero ℚ (E := E) (n := n) rfl
  have key := map_subRetraction_eq ℚ hX hU hXU r hr hR₀ hR hX' a w hw ho hspan hz φ
  have hL : φ.lefschetzNumber ℚ = ∑ s ∈ Finset.range (n + 1), (-1 : ℚ) ^ s *
      LinearMap.trace ℚ _ (ContinuousMap.singularHomologyMap ℚ s φ) := by
    have h (s : ℕ) (hs : s ∉ Finset.range (n + 1)) : Subsingleton (Abs ℚ X s) := by
      exact subsingleton_abs_of_retraction ℚ hX hU hXU r hr hR₀ hR hX' a ho hz
        (by rw [Finset.mem_range] at hs; omega)
    exact ContinuousMap.lefschetzNumber_eq_sum h φ
  rw [← hL] at key
  -- the corresponding classes of `S^E`
  set o := map ℚ (ContinuousMap.id E) (id_mem_compl_zero hR₀) n a
  let c : E → OnePoint E := (↑)
  have hsub {K L : Set E} (h : L ⊆ K) :
      ∀ z ∈ (c '' K)ᶜ, ContinuousMap.id (OnePoint E) z ∈ (c '' L)ᶜ :=
    fun z hz h' ↦ hz (image_mono h h')
  have h0B : ({0} : Set E) ⊆ closedBall 0 R := singleton_subset_iff.2 (mem_closedBall_self hR₀)
  have hj₀ := bijective_map_coe ℚ (isCompact_singleton (x := (0 : E))) n
  have hid (K : Set E) (x : Abs ℚ (OnePoint E) n) {L : Set E} (h : L ⊆ K) :
      map ℚ (ContinuousMap.id _) (hsub h) n (ofAbs ℚ (c '' K)ᶜ n x) = ofAbs ℚ (c '' L)ᶜ n x := by
    rw [map_ofAbs, ContinuousMap.singularHomologyMap_id]
  obtain ⟨s, hs⟩ : ∃ s, ofAbs ℚ (c '' {0})ᶜ n s = map ℚ (coeMap E) (coeMap_mem {0}) n o := by
    have h := bijective_ofAbs_onePoint ℚ (E := E) hn ((0 : E) : OnePoint E) m
    rw [← hm, ← image_singleton (f := c)] at h
    exact h.2 _
  have hsB : ofAbs ℚ (c '' closedBall 0 R)ᶜ n s =
      map ℚ (coeMap E) (coeMap_mem (closedBall 0 R)) n a := by
    obtain ⟨b, hb⟩ := (bijective_map_coe ℚ (isCompact_closedBall (0 : E) R) n).2
      (ofAbs ℚ (c '' closedBall 0 R)ᶜ n s)
    have h1 := hid _ s h0B
    rw [← hb, hs, map_map] at h1
    have h2 : map ℚ (ContinuousMap.id E) (id_mem_compl_zero hR₀) n b = o :=
      hj₀.1 ((map_map ℚ _ _ b).trans h1)
    rw [← hb, (bijective_map_id_closedBall ℚ hR₀ (id_mem_compl_zero hR₀) n).1 h2]
  have hsX : ofAbs ℚ (c '' X)ᶜ n s = map ℚ (coeMap E) (coeMap_mem X) n
      (map ℚ (ContinuousMap.subtypeVal U) subtypeVal_mem n w) := by
    rw [show map ℚ (ContinuousMap.subtypeVal U) subtypeVal_mem n w = _ from hw, ← hid _ s hR, hsB,
      map_map, map_map]
    rfl
  have hfm : ∀ z ∈ (c '' X)ᶜ, f z ∈ (c '' {0})ᶜ := fun z hz h ↦ by
    rw [image_singleton] at h
    exact hz (hf z h)
  have hFm : ∀ u ∈ (Subtype.val ⁻¹' Xᶜ : Set U), F u ∈ ({0}ᶜ : Set E) := fun u hu h ↦
    hH 0 u hu ((H.apply_zero u).trans h)
  have h1 := map_ofAbs ℚ f hfm n s
  rw [singularHomologyMap_onePoint rfl hn, map_smul, hs, hsX, map_map, map_map] at h1
  have h2 : map ℚ F hFm n w = φ.lefschetzNumber ℚ • o := by
    rw [← key]
    exact LinearMap.congr_fun (map_eq_of_homotopy ℚ hFm (subRetraction_mem r φ) H hH n) w
  have h3 := map_map ℚ hFm (coeMap_mem {0}) w
  rw [h2, map_smul] at h3
  have h4 := map_congr ℚ (show ((f.comp ((coeMap E).comp (ContinuousMap.subtypeVal U))) =
    (coeMap E).comp F) from ContinuousMap.ext hfF)
      (fun u hu ↦ hfm _ (coeMap_mem X _ (subtypeVal_mem u hu))) w
  have h5 := h1.symm.trans (h4.trans h3.symm)
  have h6 : map ℚ (coeMap E) (coeMap_mem {0}) n o ≠ 0 :=
    fun h ↦ ho (hj₀.1 (h.trans (map_zero _).symm))
  exact smul_left_injective ℚ h6 h5

/-- The Lefschetz number of the identity of a compact Euclidean neighbourhood retract is its Euler
characteristic in Čech cohomology. -/
theorem IsENR.lefschetzNumber_id_eq_eulerChar {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    (h : IsENR Y) :
    (ContinuousMap.id Y).lefschetzNumber ℚ = (Cech.eulerChar Y ∅ : ℚ) := by
  have := h.metrizableSpace
  let _ : MulAction PUnit.{1} Y :=
    { smul := fun _ y ↦ y, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  have : ContinuousConstSMul PUnit.{1} Y := ⟨fun _ ↦ continuous_id⟩
  rw [h.lefschetzNumber_rat_eq_cech]
  exact Cech.lefschetzNumber_smul_one (G := PUnit.{1}) (A := (∅ : Set Y))
    (fun _ ↦ by simp) h.cohomologyFG

/-- **The fixed point index of the identity of a compact Euclidean neighbourhood retract** is its
Euler characteristic (tom Dieck, p. 157): if a self-map `f` of `S^E` has the zeros `X`, and is on
`U` homotopic to `u ↦ u - r u` by a homotopy without zeros on `U ∖ X`, then `deg f = χ(X)`. -/
theorem selfMapDegree_eq_eulerChar (hE : finrank ℝ E = n) (hn : 2 ≤ n) (hX : IsCompact X)
    (hU : IsOpen U) (hXU : X ⊆ U) (r : C(U, X)) (hr : ∀ u : U, ∀ h : (u : E) ∈ X, r u = ⟨u, h⟩)
    (f : C(OnePoint E, OnePoint E)) (F : C(U, E))
    (hfF : ∀ u : U, f (u : E) = (F u : OnePoint E))
    (hf : ∀ z, f z = ((0 : E) : OnePoint E) → z ∈ ((↑) : E → OnePoint E) '' X)
    (H : F.Homotopy (subRetraction r (ContinuousMap.id X)))
    (hH : ∀ t, ∀ u : U, (u : E) ∉ X → H (t, u) ≠ 0) :
    selfMapDegree n f = Cech.eulerChar X ∅ := by
  have : CompactSpace X := isCompact_iff_compactSpace.1 hX
  have h := selfMapDegree_eq_lefschetzNumber hE hn hX hU hXU r hr _ f F hfF hf H hH
  rw [(isENR_of_neighborhoodRetraction hU hXU r hr).lefschetzNumber_id_eq_eulerChar] at h
  exact_mod_cast h

end TopComb
