module

public import TopComb.FaceRing.GradedCohenMacaulay
public import TopComb.FaceRing.ReisnerCriterion
public import TopComb.FaceRing.UniversalParameters
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Cohen–Macaulay face rings

Let `K` be a complex on a finite vertex set and `k` a field.

* `TopComb.FaceRing.ringIsCohenMacaulay_stanleyReisnerRing_iff`: **Reisner's theorem**
  (G. A. Reisner, *Cohen–Macaulay quotients of polynomial rings*, Adv. Math. 21 (1976), 30–49): the
  face ring `k[K]` is a Cohen–Macaulay ring if and only if the reduced homology with coefficients in
  `k` of the link of every face, including the empty face, vanishes below the dimension of the link.
* `TopComb.FaceRing.isWeaklyRegular_universalParam_iff`: both conditions hold if and only if the
  universal parameters are a weakly regular sequence.
* `TopComb.FaceRing.isWeaklyRegular_paramMap_of_spansFace`: every linear system of parameters of the
  face ring of a Cohen–Macaulay complex is a regular sequence.
* `TopComb.FaceRing.free_paramModule_of_isCohenMacaulay`: the face ring of a Cohen–Macaulay complex is
  a free module over the polynomial ring of every linear system of parameters.
* `TopComb.FaceRing.finrank_gradedPiece_of_spansFace`: modulo a linear system of parameters it has
  `h_i(K)` as the dimension of its part of degree `i` (R. P. Stanley).

The field may be finite. The step from an infinite field to `k` uses the universal parameters, whose
coefficients are integers, and the `k`-linear retractions of the inclusion of `k` into an extension
(`TopComb.FaceRing.isWeaklyRegular_of_baseChange`).
-/

public section

open MvPolynomial PreAbstractSimplicialComplex RingTheory.Sequence DirectSum

namespace TopComb.FaceRing

/-! ### Change of the field of coefficients -/

section BaseChange

variable {ι k k' : Type*} [Field k] [Field k'] [Algebra k k'] {K : PreAbstractSimplicialComplex ι}

variable (k k' K) in
/-- The homomorphism of face rings that belongs to an extension `k'` of the field `k`. -/
noncomputable def baseChange : K.StanleyReisnerRing k →+* K.StanleyReisnerRing k' :=
  Ideal.Quotient.lift _ ((stanleyReisnerMk k' K.faceIdeal).toRingHom.comp (map (algebraMap k k')))
    fun p hp => by
      refine mk_eq_zero_iff.mpr ?_
      rw [MvPolynomial.mem_stanleyReisnerIdeal_iff] at hp
      rw [PreAbstractSimplicialComplex.stanleyReisnerIdeal_def,
        MvPolynomial.mem_stanleyReisnerIdeal_iff]
      exact fun m hm => hp m (support_map_subset _ _ hm)

theorem baseChange_mk (p : MvPolynomial ι k) :
    baseChange k k' K (stanleyReisnerMk k K.faceIdeal p) =
      stanleyReisnerMk k' K.faceIdeal (map (algebraMap k k') p) := by
  rw [stanleyReisnerMk_def]
  rfl

/-- The coefficientwise application of a linear functional to a polynomial. -/
noncomputable def coeffMap (ρ : k' →ₗ[k] k) (p : MvPolynomial ι k') : MvPolynomial ι k :=
  ∑ m ∈ p.support, monomial m (ρ (p.coeff m))

theorem coeff_coeffMap (ρ : k' →ₗ[k] k) (p : MvPolynomial ι k') (m : ι →₀ ℕ) :
    (coeffMap ρ p).coeff m = ρ (p.coeff m) := by
  classical
  rw [coeffMap, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

theorem coeffMap_add (ρ : k' →ₗ[k] k) (p q : MvPolynomial ι k') :
    coeffMap ρ (p + q) = coeffMap ρ p + coeffMap ρ q := by
  ext m
  simp only [coeff_coeffMap, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]

theorem coeffMap_map_mul (ρ : k' →ₗ[k] k) (p : MvPolynomial ι k) (q : MvPolynomial ι k') :
    coeffMap ρ (map (algebraMap k k') p * q) = p * coeffMap ρ q := by
  classical
  ext m
  simp only [coeff_coeffMap, coeff_mul, map_sum, coeff_map, ← Algebra.smul_def, map_smul,
    smul_eq_mul]

theorem coeffMap_mem (ρ : k' →ₗ[k] k) {p : MvPolynomial ι k'}
    (hp : p ∈ K.stanleyReisnerIdeal k') : coeffMap ρ p ∈ K.stanleyReisnerIdeal k := by
  rw [PreAbstractSimplicialComplex.stanleyReisnerIdeal_def, MvPolynomial.mem_stanleyReisnerIdeal_iff]
    at hp ⊢
  refine fun m hm => hp m (mem_support_iff.mpr fun h0 => mem_support_iff.mp hm ?_)
  rw [coeff_coeffMap, h0, map_zero]

variable (k') in
/-- **Descent of regular sequences** along an extension `k'` of the field `k`. -/
theorem isWeaklyRegular_of_baseChange {rs : List (K.StanleyReisnerRing k)}
    (h : IsWeaklyRegular (K.StanleyReisnerRing k') (rs.map (baseChange k k' K))) :
    IsWeaklyRegular (K.StanleyReisnerRing k) rs := by
  obtain ⟨ρ, hρ⟩ := (Algebra.linearMap k k').exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap k k').injective)
  have hρ1 : ρ 1 = 1 := by
    have := LinearMap.congr_fun hρ 1
    rwa [LinearMap.comp_apply, Algebra.linearMap_apply, map_one] at this
  let _ : Algebra (K.StanleyReisnerRing k) (K.StanleyReisnerRing k') := (baseChange k k' K).toAlgebra
  -- The functional does not depend on the representative.
  let s : K.StanleyReisnerRing k' → MvPolynomial ι k' :=
    Function.surjInv (stanleyReisnerMk_surjective k' K.faceIdeal)
  have hs : ∀ x, stanleyReisnerMk k' K.faceIdeal (s x) = x := Function.surjInv_eq _
  have hwell : ∀ p q : MvPolynomial ι k', stanleyReisnerMk k' K.faceIdeal p =
      stanleyReisnerMk k' K.faceIdeal q → stanleyReisnerMk k K.faceIdeal (coeffMap ρ p) =
        stanleyReisnerMk k K.faceIdeal (coeffMap ρ q) := fun p q hpq => by
    have h1 : p - q ∈ K.stanleyReisnerIdeal k' := by rw [← mk_eq_zero_iff, map_sub, hpq, sub_self]
    have h2 := mk_eq_zero_iff.mpr (coeffMap_mem ρ h1)
    have h3 := coeffMap_add ρ (p - q) q
    rw [sub_add_cancel] at h3
    rw [h3, map_add, h2, zero_add]
  let r : K.StanleyReisnerRing k' →ₗ[K.StanleyReisnerRing k] K.StanleyReisnerRing k :=
    { toFun := fun x => stanleyReisnerMk k K.faceIdeal (coeffMap ρ (s x))
      map_add' := fun x y => by
        rw [← map_add, ← coeffMap_add]
        exact hwell _ _ (by rw [map_add, hs, hs, hs])
      map_smul' := fun a x => by
        obtain ⟨p, rfl⟩ := stanleyReisnerMk_surjective k K.faceIdeal a
        rw [RingHom.id_apply, smul_eq_mul, ← map_mul, ← coeffMap_map_mul]
        refine hwell _ _ ?_
        rw [map_mul, hs, hs, ← baseChange_mk]
        rfl }
  refine isWeaklyRegular_of_retraction r ?_ h
  change stanleyReisnerMk k K.faceIdeal (coeffMap ρ (s 1)) = 1
  rw [hwell (s 1) 1 (by rw [hs, map_one]), ← map_one (stanleyReisnerMk k K.faceIdeal)]
  congr 1
  have := coeffMap_map_mul ρ (1 : MvPolynomial ι k) 1
  rw [map_one, mul_one, one_mul] at this
  rw [this]
  classical
  ext m
  rw [coeff_coeffMap, coeff_one, coeff_one]
  split_ifs
  · exact hρ1
  · exact map_zero ρ

theorem baseChange_universalParam [Fintype ι] {d : ℕ} (i : Fin d) :
    baseChange k k' K (universalParam k K d i) = universalParam k' K d i := by
  rw [universalParam, baseChange_mk, universalParam, facePolynomial, facePolynomial, map_sum]
  simp only [map_squarefreeMonomial]

end BaseChange

/-! ### Regular sequences of homogeneous elements -/

section Regular

variable {ι k : Type*} [Fintype ι] [Field k] {K : PreAbstractSimplicialComplex ι} {d : ℕ}

theorem ofList_map_finRange {B : Type*} [CommRing B] (θ : Fin d → B) :
    Ideal.ofList ((List.finRange d).map θ) = Ideal.span (Set.range θ) := by
  rw [Ideal.ofList]
  congr 1
  ext x
  simp

/-- If the face ring is Cohen–Macaulay, `d = dim k[K]` homogeneous elements that generate the
irrelevant ideal up to radical are a weakly regular sequence. -/
theorem isWeaklyRegular_of_le_radical [DecidableEq ι]
    [TauCeti.Ring.IsCohenMacaulay (K.StanleyReisnerRing k)] (hd : ∀ σ ∈ K, σ.card ≤ d)
    (hd' : ∃ σ ∈ augFaces K, σ.card = d) {θ : Fin d → K.StanleyReisnerRing k}
    (hθ : ∀ i, ∃ e, θ i ∈ facePiece k K e) (hmem : ∀ i, θ i ∈ irrelevantIdeal k K)
    (hrad : irrelevantIdeal k K ≤ (Ideal.span (Set.range θ)).radical) :
    IsWeaklyRegular (K.StanleyReisnerRing k) ((List.finRange d).map θ) := by
  let _ := facePieceGradedAlgebra k K
  refine isWeaklyRegular_of_ringIsCohenMacaulay (facePiece k K) (𝔪 := irrelevantIdeal k K)
    (fun s hs => isUnit_decompose_zero hs) (fun r hr => ?_) (fun r hr => ?_) ?_ ?_
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hr
    exact hθ i
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hr
    exact hmem i
  · rwa [ofList_map_finRange]
  · rw [List.length_map, List.length_finRange, height_irrelevantIdeal (Set.toFinite _) hd hd']

/-- The universal parameters of a Cohen–Macaulay face ring are a weakly regular sequence. -/
theorem isWeaklyRegular_universalParam [TauCeti.Ring.IsCohenMacaulay (K.StanleyReisnerRing k)]
    (hd : ∀ σ ∈ K, σ.card ≤ d) (hd' : ∃ σ ∈ augFaces K, σ.card = d) :
    IsWeaklyRegular (K.StanleyReisnerRing k) ((List.finRange d).map (universalParam k K d)) := by
  classical
  exact isWeaklyRegular_of_le_radical hd hd' (fun i => ⟨_, universalParam_mem_facePiece i⟩)
    universalParam_mem_irrelevantIdeal (irrelevantIdeal_le_radical_universalParam hd)

theorem paramMap_X_mem_facePiece (Θ : Matrix (Fin d) ι k) (i : Fin d) :
    paramMap K Θ (X i) ∈ facePiece k K 1 := by
  refine ⟨Θ.toMvPolynomial i, Matrix.toMvPolynomial_isHomogeneous Θ i, ?_⟩
  rw [paramMap_apply, aeval_X]
  rfl

theorem aeval_paramMap_X (Θ : Matrix (Fin d) ι k) :
    aeval (fun i => paramMap K Θ (X i)) = paramMap K Θ :=
  (aeval_unique (paramMap K Θ)).symm

end Regular

/-! ### Reisner's theorem -/

universe u v

variable {ι : Type u} [Fintype ι] {k : Type v} [Field k] {K : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- If the universal parameters are a weakly regular sequence, the face ring is Cohen–Macaulay. -/
theorem ringIsCohenMacaulay_of_universalParam (hd : ∀ σ ∈ K, σ.card ≤ d)
    (h : IsWeaklyRegular (K.StanleyReisnerRing k)
      ((List.finRange d).map (universalParam k K d))) :
    TauCeti.Ring.IsCohenMacaulay (K.StanleyReisnerRing k) := by
  let _ := facePieceGradedAlgebra k K
  exact ringIsCohenMacaulay_of_isWeaklyRegular.{u, v} (facePiece k K)
    (δ := fun i : Fin d => (i + 1 : ℕ)) (fun _ => Nat.succ_pos _) universalParam_mem_facePiece
    (finite_universalParam hd) h

variable [DecidableEq ι]

/-- The face ring of a Cohen–Macaulay complex over an infinite field is Cohen–Macaulay. -/
theorem ringIsCohenMacaulay_of_infinite [Infinite k] (hK : IsCohenMacaulay k K)
    (hpure : K.IsPure d) (hne : K ≠ ⊥) :
    TauCeti.Ring.IsCohenMacaulay (K.StanleyReisnerRing k) := by
  let _ := facePieceGradedAlgebra k K
  obtain ⟨Θ, hΘ⟩ := exists_spansInitial_of_infinite k (d + 1) K
  refine ringIsCohenMacaulay_of_isWeaklyRegular.{u, v} (facePiece k K) (δ := fun _ => 1)
    (fun _ => Nat.one_pos) (paramMap_X_mem_facePiece Θ) ?_
    (isRegular_paramMap_of_isCohenMacaulay hK hpure hne hΘ).toIsWeaklyRegular
  rw [aeval_paramMap_X]
  exact finite_paramMap fun σ hσ =>
    hΘ.spansFace (mem_augFaces.mpr (Or.inr hσ)) (hpure.card_le hσ)

omit [Fintype ι] [DecidableEq ι] in
/-- A pure complex of dimension `d` that is not empty has a face with `d + 1` vertices. -/
theorem exists_mem_augFaces_card_eq (hpure : K.IsPure d) (hne : K ≠ ⊥) :
    ∃ σ ∈ augFaces K, σ.card = d + 1 := by
  obtain ⟨s, hs⟩ := exists_mem_of_ne_bot hne
  obtain ⟨τ, hτ, -, hc⟩ := isPure_iff.mp hpure s hs
  exact ⟨τ, mem_augFaces.mpr (Or.inr hτ), hc⟩

/-- The universal parameters are a weakly regular sequence on the face ring of a Cohen–Macaulay
complex, over every field. -/
theorem isWeaklyRegular_universalParam_of_isCohenMacaulay (hK : IsCohenMacaulay k K)
    (hpure : K.IsPure d) (hne : K ≠ ⊥) :
    IsWeaklyRegular (K.StanleyReisnerRing k)
      ((List.finRange (d + 1)).map (universalParam k K (d + 1))) := by
  have := ringIsCohenMacaulay_of_infinite
    (hK.ringHom (algebraMap k (AlgebraicClosure k))) hpure hne
  refine isWeaklyRegular_of_baseChange (AlgebraicClosure k) ?_
  rw [List.map_map, show baseChange k (AlgebraicClosure k) K ∘ universalParam k K (d + 1) =
    universalParam (AlgebraicClosure k) K (d + 1) from funext baseChange_universalParam]
  exact isWeaklyRegular_universalParam (fun _ hσ => hpure.card_le hσ)
    (exists_mem_augFaces_card_eq hpure hne)

/-- If the universal parameters are a weakly regular sequence on the face ring, the complex is pure
and Cohen–Macaulay over `k`. -/
theorem isCohenMacaulay_of_universalParam (hd : ∀ σ ∈ K, σ.card ≤ d + 1)
    (h : IsWeaklyRegular (K.StanleyReisnerRing k)
      ((List.finRange (d + 1)).map (universalParam k K (d + 1)))) :
    K.IsPure d ∧ K ≠ ⊥ ∧ IsCohenMacaulay k K := by
  refine isCohenMacaulay_of_isWeaklyRegular (Set.toFinite _) hd
    (rs := (List.finRange (d + 1)).map fun i : Fin (d + 1) => facePolynomial k K (i + 1))
    (fun r hr => ?_)
    (by simp) ?_
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hr
    rw [← Set.image_univ]
    refine mem_ideal_span_X_image.mpr fun m hm => ?_
    by_contra! hcon
    have h0 : m = 0 := Finsupp.ext fun j => hcon j (Set.mem_univ j)
    rw [h0] at hm
    exact mem_support_iff.mp hm ((isHomogeneous_facePolynomial _).coeff_eq_zero (by simp))
  · rw [← isWeaklyRegular_map_algebraMap_iff (K.StanleyReisnerRing k), List.map_map]
    rwa [show (algebraMap (MvPolynomial ι k) (K.StanleyReisnerRing k) ∘
      fun i : Fin (d + 1) => facePolynomial k K (i + 1)) = universalParam k K (d + 1) from
        funext fun i => by rw [universalParam, stanleyReisnerMk_def]; rfl]

omit [DecidableEq ι] in
/-- A complex on a finite vertex set is empty, or it has a dimension. -/
theorem eq_bot_or_exists_card_eq (K : PreAbstractSimplicialComplex ι) :
    K = ⊥ ∨ ∃ d, (∀ σ ∈ K, σ.card ≤ d + 1) ∧ ∃ σ ∈ K, σ.card = d + 1 := by
  rcases eq_or_ne K ⊥ with h | h
  · exact Or.inl h
  · obtain ⟨σ, hσ, hmax⟩ := (Set.toFinite K.faces).exists_maximalFor Finset.card _
      (exists_mem_of_ne_bot h)
    have hpos := Finset.card_pos.mpr (K.isRelLowerSet_faces hσ).1
    refine Or.inr ⟨σ.card - 1, fun τ hτ => ?_, σ, hσ, by omega⟩
    have := fun hle => hmax hτ hle
    by_contra! hlt
    have := this (by omega)
    omega

variable (k K) in
/-- **Reisner's theorem** (G. A. Reisner, 1976). Let `K` be a complex on a finite vertex set and `k` a
field. The face ring `k[K]` is a Cohen–Macaulay ring if and only if `K` is Cohen–Macaulay over `k`:
the reduced homology with coefficients in `k` of the link of every face, including the empty face,
vanishes in the degrees below the dimension of the link. -/
theorem ringIsCohenMacaulay_stanleyReisnerRing_iff :
    TauCeti.Ring.IsCohenMacaulay (K.StanleyReisnerRing k) ↔ IsCohenMacaulay k K := by
  rcases eq_bot_or_exists_card_eq K with rfl | ⟨d, hd, σ, hσ, hc⟩
  · refine iff_of_true ?_ isCohenMacaulay_bot
    have h0 : ∀ σ ∈ (⊥ : PreAbstractSimplicialComplex ι), σ.card ≤ 0 :=
      fun _ h => (notMem_bot h).elim
    exact ringIsCohenMacaulay_of_universalParam h0 (by simp)
  · constructor
    · intro h
      exact (isCohenMacaulay_of_universalParam hd (isWeaklyRegular_universalParam hd
        ⟨σ, mem_augFaces.mpr (Or.inr hσ), hc⟩)).2.2
    · intro h
      have hmax : Maximal (· ∈ K) σ := ⟨hσ, fun τ hτ hs =>
        (Finset.eq_of_subset_of_card_le hs (by rw [hc]; exact hd τ hτ)).ge⟩
      have hpure := h.isPure hmax
      rw [hc, Nat.add_sub_cancel] at hpure
      exact ringIsCohenMacaulay_of_universalParam hd
        (isWeaklyRegular_universalParam_of_isCohenMacaulay h hpure fun h0 => notMem_bot (h0 ▸ hσ))

/-- Reisner's theorem in terms of the universal parameters: a complex whose faces have at most
`d + 1` vertices is pure of dimension `d`, not empty and Cohen–Macaulay over the field `k` if and only
if the `d + 1` universal parameters are a weakly regular sequence on the face ring. -/
theorem isWeaklyRegular_universalParam_iff (hd : ∀ σ ∈ K, σ.card ≤ d + 1) :
    IsWeaklyRegular (K.StanleyReisnerRing k)
        ((List.finRange (d + 1)).map (universalParam k K (d + 1))) ↔
      K.IsPure d ∧ K ≠ ⊥ ∧ IsCohenMacaulay k K :=
  ⟨isCohenMacaulay_of_universalParam hd, fun h =>
    isWeaklyRegular_universalParam_of_isCohenMacaulay h.2.2 h.1 h.2.1⟩

/-! ### Linear systems of parameters -/

/-- **Linear systems of parameters of Cohen–Macaulay complexes are regular sequences.** Let `K` be a
pure complex of dimension `d` that is Cohen–Macaulay over the field `k`. If for each face the
restrictions of `d + 1` linear forms span the linear forms on the face, the forms are a weakly
regular sequence on the face ring. -/
theorem isWeaklyRegular_paramMap_of_spansFace (hK : IsCohenMacaulay k K) (hpure : K.IsPure d)
    (hne : K ≠ ⊥) {Θ : Matrix (Fin (d + 1)) ι k} (hΘ : ∀ σ ∈ K, SpansFace Θ σ) :
    IsWeaklyRegular (K.StanleyReisnerRing k)
      ((List.finRange (d + 1)).map fun i => paramMap K Θ (X i)) := by
  have := (ringIsCohenMacaulay_stanleyReisnerRing_iff k K).mpr hK
  refine isWeaklyRegular_of_le_radical (fun _ hσ => hpure.card_le hσ)
    (exists_mem_augFaces_card_eq hpure hne) (fun i => ⟨1, paramMap_X_mem_facePiece Θ i⟩)
    (fun i => ?_) (irrelevantIdeal_le_radical_paramIdeal hΘ)
  rw [paramMap_apply, aeval_X, mk_mem_irrelevantIdeal, constantCoeff_eq]
  exact (Matrix.toMvPolynomial_isHomogeneous Θ i).coeff_eq_zero (by simp)

/-- **The h-vector of a Cohen–Macaulay complex** (R. P. Stanley): modulo a linear system of parameters
the part of degree `i` of the face ring has dimension `h_i(K)`. -/
theorem finrank_gradedPiece_of_spansFace (hK : IsCohenMacaulay k K) (hpure : K.IsPure d)
    (hne : K ≠ ⊥) {Θ : Matrix (Fin (d + 1)) ι k} (hΘ : ∀ σ ∈ K, SpansFace Θ σ) (i : ℕ) :
    (Module.finrank k (gradedPiece K Θ i) : ℤ) = K.hNumber (d + 1) i :=
  finrank_gradedPiece_of_isWeaklyRegular (fun _ hσ => hpure.card_le hσ)
    (isWeaklyRegular_paramMap_of_spansFace hK hpure hne hΘ) i

/-- **The face ring of a Cohen–Macaulay complex is a free module** over the polynomial ring of every
linear system of parameters. -/
theorem free_paramModule_of_isCohenMacaulay (hK : IsCohenMacaulay k K) (hpure : K.IsPure d)
    (hne : K ≠ ⊥) {Θ : Matrix (Fin (d + 1)) ι k} (hΘ : ∀ σ ∈ K, SpansFace Θ σ) :
    letI := paramModule K Θ
    Module.Free (MvPolynomial (Fin (d + 1)) k) (K.StanleyReisnerRing k) := by
  let _ := facePieceGradedAlgebra k K
  let _ : Algebra (MvPolynomial (Fin (d + 1)) k) (K.StanleyReisnerRing k) :=
    (paramMap K Θ).toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin (d + 1)) k) (K.StanleyReisnerRing k) :=
    .of_algebraMap_eq fun a => ((paramMap K Θ).commutes a).symm
  refine free_of_isWeaklyRegular (facePiece k K) (δ := fun _ => 1) (fun _ => Nat.one_pos)
    (paramMap_X_mem_facePiece Θ) ?_
  rw [← isWeaklyRegular_map_algebraMap_iff (K.StanleyReisnerRing k), List.map_map]
  exact isWeaklyRegular_paramMap_of_spansFace hK hpure hne hΘ

end TopComb.FaceRing
