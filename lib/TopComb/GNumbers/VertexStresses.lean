module

public import TopComb.GNumbers.FlagSpheres
public import TopComb.GNumbers.StarDimension
public import TopComb.TriangulatedSurfaces.Basic

/-!
# Two affine stresses for each vertex of an independent set

* `TopComb.GNumbers.IsSphereInClass.two_le_gNumber_one`: a homology sphere of dimension `d` whose
  missing faces have at most `(d + 1) / 2` vertices has at least `d + 4` vertices, that is,
  `g_1 ≥ 2`.
* `TopComb.GNumbers.evalComponent_eq_zero`: the evaluation of the part of degree `i` of
  a polynomial at a vector `ν` that is a zero of the generic linear forms is an affine `i`-stress if
  all sets of at most `i` elements of the support of `ν` are faces.
* `TopComb.GNumbers.IsSphereInClass.two_mul_card_le_gNumber`: **`g_i ≥ 2 α`** for the homology
  spheres of dimension `d` whose missing faces have dimension at most `j`, for
  `2 ≤ i ≤ (d + 1) / 3`, `j ≤ d / 2 - 1` and `j ≤ d + 1 - 2 i`. Here `α` is the independence number
  of the graph.

## References

* I. Novik, H. Zheng, *Lower bounds on the g-numbers of spheres without large missing faces*,
  arXiv:2604.16905.
-/

@[expose] public section

open MvPolynomial PreAbstractSimplicialComplex TopComb.FaceRing TopComb.GTheorem Module

namespace TopComb.GNumbers

universe u v

@[inherit_doc] local notation "𝕏" => MvPolynomial.X

/-! ### The number of vertices -/

section Vertices

variable {k : Type u} [Field k] {ι : Type v} [DecidableEq ι] {L : PreAbstractSimplicialComplex ι}
  {d : ℕ}

/-- A homology sphere of positive dimension has a missing face. -/
theorem exists_isMissingFace [Finite ι] (hL : IsGorensteinStar k L d) (hd : 1 ≤ d) :
    ∃ t, Leray.IsMissingFace (augFaces L) t ∧ 2 ≤ t.card ∧ ∀ v ∈ t, {v} ∈ L := by
  obtain ⟨F, hF⟩ := exists_mem_of_ne_bot hL.ne_bot
  obtain ⟨v, hv⟩ := (L.isRelLowerSet_faces hF).1
  have hvL : {v} ∈ L := (L.isRelLowerSet_faces hF).2 (Finset.singleton_subset_iff.mpr hv)
    (Finset.singleton_nonempty v)
  have key : ∃ t, Leray.IsMissingFace (augFaces L) t ∧ 2 ≤ t.card := by
    by_contra! hno
    obtain ⟨u, w, -, -, hu, hw, huw⟩ := exists_notMem_pair hL.isHomologyManifold.isPure
      (fun ρ hρ hc => hL.encard_incidentFacets (.inr hρ) hc) (fun t ht => (hno t ht).le) hvL
      (by simpa using hd)
    have hs {x : ι} (hx : insert x {v} ∈ L) : {x} ∈ L := (L.isRelLowerSet_faces hx).2
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)) (Finset.singleton_nonempty x)
    obtain ⟨t, hts, ht⟩ := Leray.exists_isMissingFace_subset
      (S := augFaces L) (s := {w, u}) (not_or.mpr ⟨Finset.insert_ne_empty _ _, huw⟩)
    have h1 := hno t ht
    rcases Nat.lt_or_ge t.card 1 with h0 | h1'
    · exact ht.1 (.inl (Finset.card_eq_zero.mp (by omega)))
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (show t.card = 1 by omega)
      rcases Finset.mem_insert.mp (Finset.singleton_subset_iff.mp hts) with rfl | hx
      · exact ht.1 (.inr (hs hw))
      · rw [Finset.mem_singleton] at hx
        exact ht.1 (.inr (hx ▸ hs hu))
  obtain ⟨t, ht, hc⟩ := key
  refine ⟨t, ht, hc, fun x hx => (mem_augFaces_of_nonempty (Finset.singleton_nonempty x)).mp
    (ht.2 _ ?_)⟩
  refine (Finset.singleton_subset_iff.mpr hx).ssubset_of_ne ?_
  rintro rfl
  simp at hc

/-- The variables of the vertices are not in the ideal of the affine stresses. -/
theorem IsSphereInClass.X_notMem_stressIdeal [CharP k 2] [Fintype ι] {j : ℕ}
    (h : IsSphereInClass k j d L) (hd : 2 ≤ d) (hj : j + 1 ≤ d) {v : ι} (hv : {v} ∈ L) :
    (𝕏 v : MvPolynomial ι (GenericField k ι (d + 1))) ∉ stressIdeal k L d := by
  obtain ⟨φ, -, h1, -, h2, -⟩ := exists_functional_closedStar (d := d) (i := 1) hv
    (by rw [Finset.card_singleton]; omega)
    (h.stressPiece_link hv (by rw [Finset.card_singleton]; omega)
      (by rw [Finset.card_singleton]; omega))
  intro hX
  have h3 := h2 {v} subset_rfl (Finset.card_singleton v)
  rw [Finset.prod_singleton] at h3
  exact h3 (h1 _ hX)

/-- **Spheres without large missing faces have at least `d + 4` vertices**: let `L` be a homology
sphere of dimension `d` over a field of characteristic two whose missing faces have dimension at
most `j`, `2 (j + 1) ≤ d + 1`. Then `g_1(L) ≥ 2`. -/
theorem IsSphereInClass.two_le_finrank_stressPiece_one [CharP k 2] [Fintype ι] {j : ℕ}
    (h : IsSphereInClass k j d L) (hd : 1 ≤ d) (hj : 2 * (j + 1) ≤ d + 1) :
    2 ≤ finrank (GenericField k ι (d + 1)) (stressPiece k L d 1) := by
  obtain ⟨t, ht, htc, htv⟩ := exists_isMissingFace h.isGorensteinStar hd
  have htj := h.card_le_of_isMissingFace t ht
  by_contra! hlt
  obtain ⟨v, hv⟩ : t.Nonempty := Finset.card_pos.mp (by omega)
  have hX {w : ι} (hw : w ∈ t) := h.X_notMem_stressIdeal (by omega) (by omega) (htv w hw)
  let I := (stressIdeal k L d).restrictScalars (GenericField k ι (d + 1))
  let y : stressPiece k L d 1 := ⟨I.mkQ (𝕏 v), _, isHomogeneous_X _ v, rfl⟩
  have hy : y ≠ 0 := fun h0 => hX hv (mkQ_eq_zero_iff.mp (congrArg Subtype.val h0))
  have hspan := (finrank_le_one_iff.mp (Nat.lt_succ_iff.mp hlt))
  have hall (w : ι) : ∃ c : GenericField k ι (d + 1),
      (𝕏 w - C c * 𝕏 v : MvPolynomial ι (GenericField k ι (d + 1))) ∈ stressIdeal k L d := by
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' y hy).mp
      (le_antisymm (Nat.lt_succ_iff.mp hlt) (finrank_pos_iff_exists_ne_zero.mpr ⟨y, hy⟩))
      ⟨I.mkQ (𝕏 w), _, isHomogeneous_X _ w, rfl⟩
    refine ⟨c, mkQ_eq_zero_iff.mp ?_⟩
    have h1 : c • I.mkQ (𝕏 v) = I.mkQ (𝕏 w) := congrArg Subtype.val hc
    rw [map_sub, ← smul_eq_C_mul, map_smul, h1, sub_self]
  choose c hc using hall
  have hc0 {w : ι} (hw : w ∈ t) : c w ≠ 0 := fun h0 => hX hw (by simpa [h0] using hc w)
  -- The products of the variables are multiples of powers of one variable.
  have hprod (s : Finset ι) :
      (∏ w ∈ s, 𝕏 w - C (∏ w ∈ s, c w) * 𝕏 v ^ s.card :
        MvPolynomial ι (GenericField k ι (d + 1))) ∈ stressIdeal k L d := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha, C_mul]
      have := Ideal.add_mem _ (Ideal.mul_mem_right (∏ w ∈ s, 𝕏 w) _ (hc a))
        (Ideal.mul_mem_left _ (C (c a) * 𝕏 v) ih)
      convert this using 1
      ring
  have ht0 : (∏ w ∈ t, 𝕏 w : MvPolynomial ι (GenericField k ι (d + 1))) ∈ stressIdeal k L d := by
    have h1 : (∏ w ∈ t, 𝕏 w : MvPolynomial ι (GenericField k ι (d + 1))) =
        monomial (∑ w ∈ t, Finsupp.single w 1) 1 := (monomial_sum_one _ _).symm
    rw [h1]
    refine monomial_mem_stressIdeal (fun hs => ht.1 (augFaces_down _ hs t fun w hw => ?_)) 1
    rw [Finsupp.mem_support_iff, Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq', hw, ite_true]
    exact one_ne_zero
  have hpow : (𝕏 v ^ t.card : MvPolynomial ι (GenericField k ι (d + 1))) ∈ stressIdeal k L d := by
    have h1 := Ideal.sub_mem _ ht0 (hprod t)
    rw [sub_sub_cancel] at h1
    have h2 := Ideal.mul_mem_left _ (C (∏ w ∈ t, c w)⁻¹) h1
    rwa [← mul_assoc, ← C_mul, inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr fun w hw => hc0 hw),
      C_1, one_mul] at h2
  -- All monomials are multiples of powers of the variable as well.
  have hmon (m : ι →₀ ℕ) : ∃ a, (monomial m 1 - C a * 𝕏 v ^ m.degree :
      MvPolynomial ι (GenericField k ι (d + 1))) ∈ stressIdeal k L d := by
    induction m using Finsupp.induction_linear with
    | zero => exact ⟨1, by simp⟩
    | add m m' h1 h2 =>
      obtain ⟨a, ha⟩ := h1
      obtain ⟨b, hb⟩ := h2
      refine ⟨a * b, ?_⟩
      rw [← one_mul (1 : GenericField k ι (d + 1)), ← monomial_mul_monomial, map_add, C_mul,
        pow_add]
      have := Ideal.add_mem _ (Ideal.mul_mem_right (monomial m' 1) _ ha)
        (Ideal.mul_mem_left _ (C a * 𝕏 v ^ m.degree) hb)
      convert this using 1
      ring
    | single w n =>
      refine ⟨c w ^ n, ?_⟩
      rw [← X_pow_eq_monomial, Finsupp.degree_single, C_pow, ← mul_pow]
      exact Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow _ _ n) (hc w)
  have h1 : stressPiece k L d t.card ≠ ⊥ :=
    (one_le_gNumber_iff h.isGorensteinStar (by omega)).mp (h.one_le_gNumber (by omega) (by omega))
  obtain ⟨m, hm, hmI⟩ := exists_monomial_notMem h1
  obtain ⟨a, ha⟩ := hmon m
  refine hmI ?_
  have h2 := Ideal.add_mem _ ha (Ideal.mul_mem_left _ (C a) (hm ▸ hpow))
  rwa [sub_add_cancel] at h2

/-- **Spheres without large missing faces have at least `d + 4` vertices**, in terms of
`g_1 = f_0 - (d + 2)`. -/
theorem IsSphereInClass.two_le_gNumber_one [CharP k 2] [Finite ι] {j : ℕ}
    (h : IsSphereInClass k j d L) (hd : 1 ≤ d) (hj : 2 * (j + 1) ≤ d + 1) :
    2 ≤ gNumber L (d + 1) 1 := by
  have := Fintype.ofFinite ι
  rw [← finrank_stressPiece h.isGorensteinStar (by omega)]
  exact_mod_cast h.two_le_finrank_stressPiece_one hd hj

end Vertices

/-! ### Evaluations -/

section Evaluations

variable {ι K : Type*} [Field K]

/-- The value at the point `ν` of the part of degree `i` of a polynomial. -/
noncomputable def evalComponent (ν : ι → K) (i : ℕ) : MvPolynomial ι K →ₗ[K] K :=
  (aeval ν).toLinearMap ∘ₗ homogeneousComponent i

theorem evalComponent_of_isHomogeneous (ν : ι → K) {i n : ℕ} {p : MvPolynomial ι K}
    (hp : p.IsHomogeneous n) : evalComponent ν i p = if i = n then aeval ν p else 0 := by
  rw [evalComponent, LinearMap.comp_apply, homogeneousComponent_of_mem hp]
  split_ifs
  · rfl
  · exact map_zero _

theorem evalComponent_monomial (ν : ι → K) {i : ℕ} {m : ι →₀ ℕ} (hm : m.degree = i) (a : K) :
    evalComponent ν i (monomial m a) = a * m.prod fun v n => ν v ^ n := by
  rw [evalComponent_of_isHomogeneous ν (isHomogeneous_monomial a hm), ite_eq_left rfl,
    aeval_monomial]
  rfl

theorem evalComponent_monomial_eq_zero (ν : ι → K) (i : ℕ) {m : ι →₀ ℕ} {v : ι}
    (hv : v ∈ m.support) (hν : ν v = 0) (a : K) : evalComponent ν i (monomial m a) = 0 := by
  rw [evalComponent_of_isHomogeneous ν (isHomogeneous_monomial a rfl)]
  split_ifs
  · rw [aeval_monomial, Finsupp.prod, Finset.prod_eq_zero hv, mul_zero]
    rw [hν, zero_pow (Finsupp.mem_support_iff.mp hv)]
  · rfl

/-- **Evaluations are affine stresses.** Let `ν` be a zero of the linear forms whose coefficients
are the rows of `A`, such that all sets of at most `i` elements on which `ν` has no zero are faces
of `L`. Then the value at `ν` of the part of degree `i` vanishes on the ideal that is generated by
the monomials of the nonfaces and the linear forms. -/
theorem evalComponent_eq_zero [Fintype ι] {κ : Type*} {L : PreAbstractSimplicialComplex ι}
    {A : κ → ι → K} {ν : ι → K} {i : ℕ} (hA : ∀ r, ∑ v, A r v * ν v = 0)
    (hν : ∀ s : Finset ι, s.card ≤ i → (∀ v ∈ s, ν v ≠ 0) → s ∈ augFaces L)
    {p : MvPolynomial ι K} (hp : p ∈ faceFormIdeal L A) : evalComponent ν i p = 0 := by
  have key : ∀ q, evalComponent ν i (q * p) = 0 := by
    refine Submodule.span_induction (p := fun p _ => ∀ q, evalComponent ν i (q * p) = 0)
      ?_ ?_ ?_ ?_ hp
    · rintro _ (⟨m, hm, rfl⟩ | ⟨r, rfl⟩) q
      · induction q using MvPolynomial.induction_on' with
        | add q q' h h' => rw [add_mul, map_add, h, h', add_zero]
        | monomial m' a =>
          rw [monomial_mul_monomial]
          by_cases h : ∀ v ∈ (m' + m).support, ν v ≠ 0
          · rw [evalComponent_of_isHomogeneous ν (isHomogeneous_monomial _ rfl)]
            refine ite_eq_right fun hi => absurd ?_ hm
            refine augFaces_down _ (hν _ ?_ h) _ (Finsupp.support_mono le_add_self)
            rw [hi, Finsupp.degree_apply, Finset.card_eq_sum_ones]
            exact Finset.sum_le_sum fun v hv =>
              Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
          · push Not at h
            obtain ⟨v, hv, h0⟩ := h
            exact evalComponent_monomial_eq_zero ν i hv h0 _
      · induction q using MvPolynomial.induction_on' with
        | add q q' h h' => rw [add_mul, map_add, h, h', add_zero]
        | monomial m' a =>
          have h1 : (∑ v, C (A r v) * 𝕏 v : MvPolynomial ι K).IsHomogeneous 1 :=
            IsHomogeneous.sum _ _ _ fun v _ => isHomogeneous_C_mul_X _ v
          rw [evalComponent_of_isHomogeneous ν ((isHomogeneous_monomial a rfl).mul h1)]
          refine (ite_eq_right_iff).mpr fun _ => ?_
          rw [map_mul, map_sum]
          simp only [map_mul, aeval_C, aeval_X, Algebra.algebraMap_self_apply]
          rw [hA r, mul_zero]
    · exact fun q => by rw [mul_zero, map_zero]
    · exact fun x y _ _ hx hy q => by rw [mul_add, map_add, hx, hy, add_zero]
    · exact fun a x _ hx q => by rw [smul_eq_mul, ← mul_assoc, hx]
  simpa using key 1

end Evaluations

/-! ### Two stresses for each vertex -/

section Two

variable {k : Type u} [Field k] {ι : Type v} [DecidableEq ι] {L : PreAbstractSimplicialComplex ι}
  {d : ℕ}

/-- Two functionals on the affine `i`-stresses of `L` and two monomials of degree `i` that are
divisible by `x_v`, with a triangular matrix, such that the functionals vanish on all multiples of
the variables of the vertices that are not adjacent to `v`. -/
def HasTwoStresses [Fintype ι] (k : Type u) [Field k] (L : PreAbstractSimplicialComplex ι)
    (d i : ℕ) (v : ι) : Prop :=
  ∃ (φ : Fin 2 → MvPolynomial ι (GenericField k ι (d + 1)) →ₗ[GenericField k ι (d + 1)]
      GenericField k ι (d + 1)) (m : Fin 2 → ι →₀ ℕ),
    (∀ a, ∀ p ∈ stressIdeal k L d, φ a p = 0) ∧ (∀ a, (m a).degree = i) ∧
    (∀ a, v ∈ (m a).support) ∧ (∀ a, φ a (monomial (m a) 1) ≠ 0) ∧ φ 1 (monomial (m 0) 1) = 0 ∧
    ∀ a w, w ≠ v → {v, w} ∉ L → ∀ m' : ι →₀ ℕ, w ∈ m'.support → φ a (monomial m' 1) = 0

/-- The case that the link of `v` has a missing face with at most `i` vertices. -/
theorem hasTwoStresses_of_isMissingFace [Fintype ι] {i : ℕ} {v : ι} (hv : {v} ∈ L)
    {t : Finset ι} (ht : Leray.IsMissingFace (augFaces (link L {v})) t) (h2 : 2 ≤ t.card)
    (hti : t.card ≤ i) (hid : 2 * i ≤ d + 1)
    (h : ∀ G ∈ L, G.card = t.card → stressPiece k (link L G) (d - G.card) i ≠ ⊥) :
    HasTwoStresses k L d i v := by
  obtain ⟨u₀, u₁, hu₀, hu₁, hu⟩ := Finset.one_lt_card_iff.mp (show 1 < t.card by omega)
  have hmem {u : ι} (hut : u ∈ t) : v ∉ t.erase u ∧ insert v (t.erase u) ∈ L := by
    have h1 := ht.2 _ (Finset.erase_ssubset hut)
    have h3 : (t.erase u).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hut]; omega)
    exact (TriangulatedSurfaces.mem_link_singleton h3).mp ((mem_augFaces_of_nonempty h3).mp h1)
  have hvt : v ∉ t := fun hvt => by
    rcases eq_or_ne v u₀ with rfl | hne
    · exact (hmem hu₁).1 (Finset.mem_erase.mpr ⟨hu, hvt⟩)
    · exact (hmem hu₀).1 (Finset.mem_erase.mpr ⟨hne, hvt⟩)
  have hcard {u : ι} (hut : u ∈ t) : (insert v (t.erase u)).card = t.card := by
    rw [Finset.card_insert_of_notMem (hmem hut).1, Finset.card_erase_of_mem hut]
    omega
  have key {u : ι} (hut : u ∈ t) := exists_functional_closedStar_monomial (d := d) (k := k)
    (hmem hut).2 (i := i) (by rw [hcard hut]; omega) (h _ (hmem hut).2 (hcard hut))
  obtain ⟨φ₀, -, h1, h2, h3⟩ := key hu₀
  obtain ⟨φ₁, -, h1', h2', h3'⟩ := key hu₁
  obtain ⟨m₀, hm₀, hs₀, hφ₀⟩ := h3 _ subset_rfl (by rw [hcard hu₀]; exact hti)
  obtain ⟨m₁, hm₁, hs₁, hφ₁⟩ := h3' _ subset_rfl (by rw [hcard hu₁]; exact hti)
  have hstar {u : ι} (hut : u ∈ t) {w : ι} (hw : {v, w} ∉ L) {m' : ι →₀ ℕ}
      (hwm : w ∈ m'.support) : m'.support ∉ augFaces (closedStar L (insert v (t.erase u))) :=
    fun hs => hw ((L.isRelLowerSet_faces (union_mem_of_mem_closedStar (hmem hut).2
      (Finset.singleton_subset_iff.mpr hwm) hs)).2 (Finset.insert_subset
        (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
        (Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ (Finset.mem_singleton_self w))))
      (Finset.insert_nonempty _ _))
  refine ⟨![φ₀, φ₁], ![m₀, m₁], Fin.forall_fin_two.mpr ⟨h1, h1'⟩, Fin.forall_fin_two.mpr ⟨hm₀, hm₁⟩,
    Fin.forall_fin_two.mpr ⟨hs₀ (Finset.mem_insert_self _ _), hs₁ (Finset.mem_insert_self _ _)⟩,
    Fin.forall_fin_two.mpr ⟨hφ₀, hφ₁⟩, h2' _ (fun hs => ?_) _, Fin.forall_fin_two.mpr
      ⟨fun w _ hw m' hwm => h2 _ (hstar hu₀ hw hwm) _,
        fun w _ hw m' hwm => h2' _ (hstar hu₁ hw hwm) _⟩⟩
  have h4 := union_mem_of_mem_closedStar (hmem hu₁).2 hs₀ hs
  refine ht.1 (.inr ((TriangulatedSurfaces.mem_link_singleton ⟨u₀, hu₀⟩).mpr ⟨hvt, ?_⟩))
  refine (L.isRelLowerSet_faces h4).2 (fun x hx => ?_) (Finset.insert_nonempty _ _)
  rcases Finset.mem_insert.mp hx with rfl | hxt
  · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  · rcases eq_or_ne x u₀ with rfl | hne
    · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hu, hxt⟩))
    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hxt⟩))

/-- The case that all sets of at most `i` vertices of the link of `v` are faces of the link. -/
theorem hasTwoStresses_of_forall_mem [Fintype ι] {i : ℕ} (hi : 2 ≤ i) (hd : 1 ≤ d) {v : ι}
    (hv : {v} ∈ L) (h1 : 2 ≤ finrank (GenericField k ι (d - 1 + 1))
      (stressPiece k (link L {v}) (d - 1) 1))
    (hs : ∀ s : Finset ι, s.card ≤ i → (∀ u ∈ s, {u} ∈ link L {v}) → s ∈ augFaces (link L {v})) :
    HasTwoStresses k L d i v := by
  set J := stressIdeal k (closedStar L {v}) d with hJ
  let I := J.restrictScalars (GenericField k ι (d + 1))
  let q : ι → MvPolynomial ι (GenericField k ι (d + 1)) ⧸ I := fun u => I.mkQ (𝕏 u)
  have hX : q v ≠ 0 := fun h0 => by
    have hne : stressPiece k (link L {v}) (d - 1) 1 ≠ ⊥ := fun h => by
      rw [h, finrank_bot] at h1
      omega
    obtain ⟨φ, h2, -, -, h3, -⟩ := exists_functional_closedStar (d := d) (i := 1) hv
      (by rw [Finset.card_singleton]; omega) (by rw [Finset.card_singleton]; exact hne)
    have h4 := h3 {v} subset_rfl (Finset.card_singleton v)
    rw [Finset.prod_singleton] at h4
    exact h4 (h2 _ (mkQ_eq_zero_iff.mp h0))
  have h2 : 2 ≤ finrank (GenericField k ι (d + 1)) (stressPiece k (closedStar L {v}) d 1) := by
    rw [finrank_stressPiece_closedStar hv (by rw [Finset.card_singleton]; exact hd),
      Finset.card_singleton]
    exact h1
  obtain ⟨a, ha⟩ : ∃ a, q a ∉ Submodule.span (GenericField k ι (d + 1)) {q v} := by
    by_contra! hall
    have hle : stressPiece k (closedStar L {v}) d 1 ≤
        Submodule.span (GenericField k ι (d + 1)) {q v} := by
      rintro _ ⟨p, hp, rfl⟩
      rw [p.as_sum, map_sum]
      refine Submodule.sum_mem _ fun m hm => ?_
      have hm1 : m.degree = 1 := not_imp_comm.mp hp.coeff_eq_zero (mem_support_iff.mp hm)
      obtain ⟨u, hu⟩ : m.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h0 => by
        rw [h0, map_zero] at hm1
        omega
      have hle : Finsupp.single u 1 ≤ m := Finsupp.single_le_iff.mpr
        (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hu))
      have h4 := congrArg Finsupp.degree (add_tsub_cancel_of_le hle)
      rw [map_add, Finsupp.degree_single] at h4
      have h5 := add_tsub_cancel_of_le hle
      rw [(Finsupp.degree_eq_zero_iff (m - Finsupp.single u 1)).mp (by omega), add_zero] at h5
      rw [← h5, ← mul_one (p.coeff _), ← smul_eq_mul, ← smul_monomial, map_smul]
      exact Submodule.smul_mem _ _ (hall u)
    have h3 := Submodule.finrank_mono hle
    rw [finrank_span_singleton hX] at h3
    omega
  -- Functionals with prescribed values on the classes of the two variables.
  obtain ⟨g, hga, hg⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ha inferInstance
  have hgv : g (q v) = 0 := (Submodule.mem_bot _).mp
    (hg ▸ Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self _))
  obtain ⟨f, hf⟩ : ∃ f : Dual (GenericField k ι (d + 1)) (MvPolynomial ι _ ⧸ I), f (q v) ≠ 0 := by
    by_contra! h0
    exact hX ((forall_dual_apply_eq_zero_iff _ _).mp h0)
  have hav : a ≠ v := by
    rintro rfl
    exact ha (Submodule.mem_span_singleton_self _)
  let f₁ := f - (f (q a) / g (q a)) • g
  have h1v : f₁ (q v) ≠ 0 := by simpa [f₁, hgv] using hf
  have h1a : f₁ (q a) = 0 := by simp [f₁, hga]
  let f₀ := f₁ + g
  have h0v : f₀ (q v) ≠ 0 := by simpa [f₀, hgv] using h1v
  have h0a : f₀ (q a) ≠ 0 := by simpa [f₀, h1a] using hga
  -- The values of a functional on the classes of the variables define an affine stress.
  have hstar {u : ι} (hu : {u} ∉ closedStar L {v}) : q u = 0 := by
    refine mkQ_eq_zero_iff.mpr ?_
    rw [hJ, stressIdeal_eq_genericIdeal]
    exact X_mem_faceFormIdeal hu
  have hstress (e : Dual (GenericField k ι (d + 1)) (MvPolynomial ι _ ⧸ I)) :
      ∀ p ∈ stressIdeal k L d, evalComponent (fun u => e (q u)) i p = 0 := by
    intro p hp
    rw [stressIdeal_eq_genericIdeal] at hp
    refine evalComponent_eq_zero (fun r => ?_) (fun s hsi hs0 => ?_) hp
    · have h3 : (∑ u, C (algebraMap (MvPolynomial (Fin (d + 1 + 1) × ι) k)
          (GenericField k ι (d + 1)) (𝕏 (r, u))) * 𝕏 u :
          MvPolynomial ι (GenericField k ι (d + 1))) ∈ J := by
        rw [hJ, stressIdeal_eq_genericIdeal]
        exact row_mem_faceFormIdeal r
      have h4 := congrArg e (mkQ_eq_zero_iff.mpr h3)
      rw [map_zero, map_sum, map_sum] at h4
      rw [← h4]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← smul_eq_C_mul, map_smul, map_smul, smul_eq_mul]
    · have hsL : ∀ u ∈ s, {u} ∈ closedStar L {v} := fun u hu => by
        by_contra hno
        exact hs0 u hu (by rw [hstar hno, map_zero])
      have h5 : s.erase v ∈ augFaces (link L {v}) := by
        refine hs _ ((Finset.card_le_card (Finset.erase_subset _ _)).trans hsi) fun u hu => ?_
        obtain ⟨huv, hus⟩ := Finset.mem_erase.mp hu
        refine (TriangulatedSurfaces.mem_link_singleton (Finset.singleton_nonempty u)).mpr
          ⟨fun h => huv (Finset.mem_singleton.mp h).symm, ?_⟩
        rw [Finset.insert_eq, Finset.union_comm]
        exact (mem_closedStar.mp (hsL u hus)).2
      have h6 : insert v (s.erase v) ∈ L := by
        rcases (s.erase v).eq_empty_or_nonempty with h0 | hne
        · rw [h0]
          exact hv
        · exact ((TriangulatedSurfaces.mem_link_singleton hne).mp
            ((mem_augFaces_of_nonempty hne).mp h5)).2
      refine augFaces_down _ (.inr h6) s fun u hu => ?_
      by_cases huv : u = v
      · exact huv ▸ Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huv, hu⟩)
  have hfar (e : Dual (GenericField k ι (d + 1)) (MvPolynomial ι _ ⧸ I)) (w : ι)
      (hw : {v, w} ∉ L) (m' : ι →₀ ℕ) (hwm : w ∈ m'.support) :
      evalComponent (fun u => e (q u)) i (monomial m' 1) = 0 := by
    refine evalComponent_monomial_eq_zero _ i hwm ?_ 1
    rw [hstar (fun h => hw ?_), map_zero]
    rw [Finset.insert_eq, Finset.union_comm]
    exact (mem_closedStar.mp h).2
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  let m₀ : ι →₀ ℕ := Finsupp.single v n + Finsupp.single a 1
  let m₁ : ι →₀ ℕ := Finsupp.single v (n + 1)
  have hm₀ : m₀.degree = n + 1 := by simp [m₀]
  have hm₁ : m₁.degree = n + 1 := by simp [m₁]
  have hval (ν : ι → GenericField k ι (d + 1)) :
      evalComponent ν (n + 1) (monomial m₀ 1) = ν v ^ n * ν a := by
    rw [evalComponent_monomial ν hm₀, one_mul,
      Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)]
    simp
  have hval' (ν : ι → GenericField k ι (d + 1)) :
      evalComponent ν (n + 1) (monomial m₁ 1) = ν v ^ (n + 1) := by
    rw [evalComponent_monomial ν hm₁, one_mul]
    exact Finsupp.prod_single_index (pow_zero _)
  refine ⟨![evalComponent (fun u => f₀ (q u)) (n + 1), evalComponent (fun u => f₁ (q u)) (n + 1)],
    ![m₀, m₁], Fin.forall_fin_two.mpr ⟨hstress f₀, hstress f₁⟩, Fin.forall_fin_two.mpr ⟨hm₀, hm₁⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩, ?_,
    Fin.forall_fin_two.mpr ⟨fun w _ hw m' hwm => hfar f₀ w hw m' hwm,
      fun w _ hw m' hwm => hfar f₁ w hw m' hwm⟩⟩
  · have hn : n ≠ 0 := by omega
    rw [Finsupp.mem_support_iff]
    simp [m₀, hn]
  · rw [Finsupp.mem_support_iff]
    simp [m₁]
  · exact (hval _).trans_ne (mul_ne_zero (pow_ne_zero _ h0v) h0a)
  · exact (hval' _).trans_ne (pow_ne_zero _ h1v)
  · exact (hval _).trans (by rw [h1a, mul_zero])

/-- **Two affine stresses for each vertex of an independent set.** If all elements of a set `I` of
vertices, no two of them joined by an edge, have two affine `i`-stresses as in
`TopComb.GNumbers.HasTwoStresses`, then the dimension of the space of affine `i`-stresses is at
least twice the number of elements of `I`. -/
theorem two_mul_card_le_finrank_stressPiece [Fintype ι] {i : ℕ} {I : Finset ι}
    (h : ∀ v ∈ I, HasTwoStresses k L d i v) (hind : ∀ v ∈ I, ∀ w ∈ I, v ≠ w → {v, w} ∉ L) :
    2 * I.card ≤ finrank (GenericField k ι (d + 1)) (stressPiece k L d i) := by
  choose φ m h1 h2 h3 h4 h5 h6 using fun v : I => h v v.2
  have h7 := card_le_finrank_of_functionals (k := k) (L := L) (d := d) (i := i)
    (fun a : I × Fin 2 => φ a.1 a.2) (fun a => m a.1 a.2) (fun a => a.2)
    (fun a => h1 a.1 a.2) (fun a => h2 a.1 a.2) (fun a => h4 a.1 a.2) ?_
  · rwa [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, mul_comm] at h7
  · rintro ⟨v, a⟩ ⟨w, b⟩ hab hr
    by_cases hvw : v = w
    · subst hvw
      have hlt : b < a := lt_of_le_of_ne hr fun h => hab (by rw [h])
      obtain rfl : b = 0 := by omega
      obtain rfl : a = 1 := by omega
      exact h5 v
    · have hne : (v : ι) ≠ w := fun h => hvw (Subtype.ext h)
      exact h6 v a w hne.symm (hind v v.2 w w.2 hne) _ (h3 w b)

end Two

/-! ### Spheres -/

section Spheres

variable {k : Type u} [Field k] [CharP k 2] {ι : Type v} [DecidableEq ι] [Finite ι]
  {L : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- **The g-numbers and independent sets of vertices** (Theorem 5.3 of arXiv:2604.16905). Let `L` be
a homology sphere of dimension `d` over a field of characteristic two, for example the field with
two elements, whose missing faces have dimension at most `j`. If `2 ≤ i`, `3 i ≤ d + 1`,
`j + 2 i ≤ d + 1` and `j + 1 ≤ d / 2`, then `g_i(L) ≥ 2 α` for the number `α` of elements of any set
of vertices of `L` such that no two of them are joined by an edge. -/
theorem IsSphereInClass.two_mul_card_le_gNumber {i j : ℕ} (h : IsSphereInClass k j d L)
    (hi : 2 ≤ i) (hid : 3 * i ≤ d + 1) (hij : j + 2 * i ≤ d + 1) (hj : 2 * (j + 1) ≤ d)
    {I : Finset ι} (hI : ∀ v ∈ I, {v} ∈ L) (hind : ∀ v ∈ I, ∀ w ∈ I, v ≠ w → {v, w} ∉ L) :
    2 * (I.card : ℤ) ≤ gNumber L (d + 1) i := by
  have := Fintype.ofFinite ι
  rw [← finrank_stressPiece h.isGorensteinStar (by omega)]
  refine mod_cast two_mul_card_le_finrank_stressPiece (fun v hv => ?_) hind
  by_cases hs : ∀ s : Finset ι, s.card ≤ i → (∀ u ∈ s, {u} ∈ L.link {v}) →
      s ∈ augFaces (L.link {v})
  · refine hasTwoStresses_of_forall_mem hi (by omega) (hI v hv) ?_ hs
    have hlink := h.link (hI v hv) (by rw [Finset.card_singleton]; omega)
    rw [Finset.card_singleton] at hlink
    exact hlink.two_le_finrank_stressPiece_one (by omega) (by omega)
  · push Not at hs
    obtain ⟨s, hsi, hsv, hsL⟩ := hs
    obtain ⟨t, hts, ht⟩ := Leray.exists_isMissingFace_subset hsL
    have hti := (Finset.card_le_card hts).trans hsi
    refine hasTwoStresses_of_isMissingFace (hI v hv) ht ?_ hti (by omega)
      fun G hG hc => h.stressPiece_link hG (by omega) (by omega)
    by_contra! hlt
    rcases Nat.lt_or_ge t.card 1 with h0 | h1
    · exact ht.1 (.inl (Finset.card_eq_zero.mp (by omega)))
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (show t.card = 1 by omega)
      exact ht.1 (.inr (hsv x (Finset.singleton_subset_iff.mp hts)))

/-- **The g-numbers and the independence number** (Theorem 5.3 of arXiv:2604.16905):
`g_i(L) ≥ 2 α(L)` for the homology spheres `L` of dimension `d` over a field of characteristic two
whose missing faces have dimension at most `j`, if `2 ≤ i ≤ (d + 1) / 3`, `j ≤ d + 1 - 2 i` and
`j ≤ d / 2 - 1`. Here `α(L)` is the independence number of the graph of `L`. -/
theorem IsSphereInClass.two_mul_indepNum_le_gNumber {i j : ℕ} (h : IsSphereInClass k j d L)
    (hi : 2 ≤ i) (hid : 3 * i ≤ d + 1) (hij : j + 2 * i ≤ d + 1) (hj : 2 * (j + 1) ≤ d) :
    2 * (((Expansion.skeletonGraph L.faces).induce {v | {v} ∈ L}).indepNum : ℤ) ≤
      gNumber L (d + 1) i := by
  obtain ⟨I, hI, hind, hc⟩ := exists_card_eq_indepNum L
  rw [← hc]
  exact h.two_mul_card_le_gNumber hi hid hij hj hI hind

end Spheres

end TopComb.GNumbers
