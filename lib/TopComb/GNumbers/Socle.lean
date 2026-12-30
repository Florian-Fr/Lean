module

public import TopComb.GNumbers.LowerBound
public import TopComb.GNumbers.MissingFaceRelations
public import TopComb.NearlyNeighborly.Goodman

/-!
# The socle of the algebra of affine stresses and the missing faces

Let `L` be a homology sphere of dimension `d` over a field of characteristic two, and `A` the
quotient of its face ring by `d + 2` generic linear forms. Let `m_j` be the number of missing faces
of dimension `j` of `L`.

* `TopComb.GNumbers.finrank_soclePiece_eq`: **`dim Soc A_i = m_{d+1-i}` for `2 i + 2 ≤ d`**.
* `TopComb.GNumbers.missingFaceCount_le_finrank_soclePiece`: **`m_{d+1-i} ≤ dim Soc A_i` for
  `2 i ≤ d`**.
* `TopComb.GNumbers.IsSphereInClass.soclePiece_eq_bot`: `Soc A_i = 0` for `2 i + 2 ≤ d` if all
  missing faces of `L` have dimension at most `d - i`.

With `d - 1` in place of `d` this is Proposition 6.1 of arXiv:2604.16905. There the proposition is
quoted from a paper of S. Murai, I. Novik and H. Zheng. The proof here uses Poincaré duality, the
weak Lefschetz property and the regularity of the linear forms: the elements `y` of `Soc A_i`
correspond to the functionals on the polynomials of degree `d + 2 - i` that vanish on the products
`x_v g`, where `g` is in the ideal of the relations of the reduction by the first `d + 1` forms.

## References

* I. Novik, H. Zheng, *Lower bounds on the g-numbers of spheres without large missing faces*,
  arXiv:2604.16905.
-/

@[expose] public section

open MvPolynomial PreAbstractSimplicialComplex TopComb.FaceRing TopComb.GTheorem Module
  TopComb.SubcomplexBounds RingTheory.Sequence TopComb.NearlyNeighborly

namespace TopComb.GNumbers

universe u v

/-! ### Pairs of an element and its quotients -/

/-- Two linear maps on a subspace with nested kernels. -/
theorem finrank_map_le_of_forall {K V W W' : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']
    (T : Submodule K V) (a : V →ₗ[K] W) (b : V →ₗ[K] W') (h : ∀ x ∈ T, a x = 0 → b x = 0) :
    finrank K (T.map b) ≤ finrank K (T.map a) := by
  have h1 := (finrank_range_le_of_ker_le (a.domRestrict T) (b.domRestrict T)
    fun x hx => h x x.2 hx).1
  rwa [LinearMap.range_domRestrict, LinearMap.range_domRestrict] at h1

section Abstract

variable {ι K : Type*} [Field K] [Fintype ι] {n : ℕ}
  {L : PreAbstractSimplicialComplex ι} {Θ : Matrix (Fin n) ι K} {l : MvPolynomial ι K}

theorem mem_lefschetzIdeal_iff_exists_sub {p : MvPolynomial ι K} :
    p ∈ lefschetzIdeal L Θ l ↔ ∃ q, p - l * q ∈ RingHom.ker (reduction L Θ) := by
  refine mem_lefschetzIdeal_iff.trans (exists_congr fun q => ?_)
  rw [RingHom.mem_ker, map_sub, sub_eq_zero, mul_comm q]

variable (L Θ l) in
/-- The pairs of a polynomial `y` of degree `i` and polynomials `z_v` of degree `i` such that
`x_v y = l z_v` in the reduction, for all variables `x_v`. -/
noncomputable def soclePairs (i : ℕ) :
    Submodule K (homogeneousSubmodule ι K i × (ι → homogeneousSubmodule ι K i)) :=
  ⨅ v, LinearMap.ker ((reduction L Θ).toLinearMap ∘ₗ
    (LinearMap.mulLeft K (X v) ∘ₗ (homogeneousSubmodule ι K i).subtype ∘ₗ LinearMap.fst K _ _ -
      LinearMap.mulLeft K l ∘ₗ (homogeneousSubmodule ι K i).subtype ∘ₗ LinearMap.proj v ∘ₗ
        LinearMap.snd K _ _))

theorem mem_soclePairs_iff {i : ℕ}
    {x : homogeneousSubmodule ι K i × (ι → homogeneousSubmodule ι K i)} :
    x ∈ soclePairs L Θ l i ↔ ∀ v, X v * (x.1 : MvPolynomial ι K) - l * (x.2 v : MvPolynomial ι K) ∈
      RingHom.ker (reduction L Θ) := by
  rw [soclePairs, Submodule.mem_iInf]
  exact Iff.rfl

instance (i : ℕ) : FiniteDimensional K (homogeneousSubmodule ι K i) :=
  Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)

variable (L Θ l) in
/-- The class of the first component of a pair. -/
noncomputable def soclePairsClass (i : ℕ) :
    homogeneousSubmodule ι K i × (ι → homogeneousSubmodule ι K i) →ₗ[K]
      MvPolynomial ι K ⧸ (lefschetzIdeal L Θ l).restrictScalars K :=
  ((lefschetzIdeal L Θ l).restrictScalars K).mkQ ∘ₗ (homogeneousSubmodule ι K i).subtype ∘ₗ
    LinearMap.fst K _ _

variable (L) in
/-- The missing faces with `c` vertices. -/
abbrev MissingFaces (c : ℕ) : Type _ := {F // Leray.IsMissingFace (augFaces L) F ∧ F.card = c + 1}

noncomputable instance (c : ℕ) : Fintype (MissingFaces L c) := Fintype.ofFinite _

omit [Fintype ι] in
theorem MissingFaces.nonempty {c : ℕ} (F : MissingFaces L c) : F.1.Nonempty :=
  Finset.card_pos.mp (F.2.2.symm ▸ Nat.succ_pos c)

/-- A vertex of a missing face. -/
noncomputable def missingVertex {c : ℕ} (F : MissingFaces L c) : ι := F.nonempty.choose

omit [Fintype ι] in
theorem missingVertex_mem {c : ℕ} (F : MissingFaces L c) : missingVertex F ∈ F.1 :=
  F.nonempty.choose_spec

variable [DecidableEq ι]

variable (L) in
/-- The values of the functional of a pair on the monomials of the missing faces. -/
noncomputable def soclePairsValues (δ : MvPolynomial ι K →ₗ[K] K) (i c : ℕ) :
    homogeneousSubmodule ι K i × (ι → homogeneousSubmodule ι K i) →ₗ[K] MissingFaces L c → K :=
  LinearMap.pi fun F => δ ∘ₗ
    LinearMap.mulLeft K (monomial (faceExponent (F.1.erase (missingVertex F))) 1) ∘ₗ
      (homogeneousSubmodule ι K i).subtype ∘ₗ LinearMap.proj (missingVertex F) ∘ₗ
        LinearMap.snd K _ _

omit [Fintype ι] in
theorem soclePairsValues_apply (δ : MvPolynomial ι K →ₗ[K] K) {i c : ℕ}
    (x : homogeneousSubmodule ι K i × (ι → homogeneousSubmodule ι K i)) (F : MissingFaces L c) :
    soclePairsValues L δ i c x F =
      δ (monomial (faceExponent (F.1.erase (missingVertex F))) 1 *
        (x.2 (missingVertex F) : MvPolynomial ι K)) := rfl

omit [DecidableEq ι] in
theorem soclePairsClass_eq_zero_iff {i : ℕ}
    (x : homogeneousSubmodule ι K i × (ι → homogeneousSubmodule ι K i)) :
    soclePairsClass L Θ l i x = 0 ↔ (x.1 : MvPolynomial ι K) ∈ lefschetzIdeal L Θ l :=
  mkQ_eq_zero_iff

variable {δ : MvPolynomial ι K →ₗ[K] K}
  (hδ : IsDegreeFunctional (RingHom.ker (reduction L Θ)) n δ) (hl : l.IsHomogeneous 1)
include hδ hl

omit [DecidableEq ι] in
/-- The elements of the socle are the classes of the pairs. -/
theorem map_soclePairsClass (i : ℕ) :
    (soclePairs L Θ l i).map (soclePairsClass L Θ l i) = soclePiece (lefschetzIdeal L Θ l) i := by
  ext x
  constructor
  · rintro ⟨⟨y, z⟩, hx, rfl⟩
    refine ⟨y, ⟨y.2, fun v => mem_lefschetzIdeal_iff_exists_sub.mpr ⟨z v, ?_⟩⟩, rfl⟩
    exact mem_soclePairs_iff.mp hx v
  · rintro ⟨y, hy, rfl⟩
    have h (v : ι) : ∃ z : homogeneousSubmodule ι K i,
        X v * y - l * (z : MvPolynomial ι K) ∈ RingHom.ker (reduction L Θ) := by
      obtain ⟨q, hq⟩ := mem_lefschetzIdeal_iff_exists_sub.mp (hy.2 v)
      obtain ⟨z, hz, h⟩ := hδ.exists_isHomogeneous_sub_mul_mem hl
        (Nat.add_comm 1 i ▸ (isHomogeneous_X _ v).mul hy.1) hq
      exact ⟨⟨z, hz⟩, h⟩
    choose z hz using h
    exact ⟨⟨⟨y, hy.1⟩, z⟩, mem_soclePairs_iff.mpr hz, rfl⟩

variable {i e : ℕ} (hie : i + (e + 1) = n)
include hie

/-- If the values on the missing faces are zero, the class is zero. -/
theorem soclePairsClass_eq_zero_of_values_eq_zero
    (hinj : ∀ q : MvPolynomial ι K, q.IsHomogeneous (i + 1) →
      l * q ∈ RingHom.ker (reduction L Θ) → q ∈ RingHom.ker (reduction L Θ))
    {x : homogeneousSubmodule ι K i × (ι → homogeneousSubmodule ι K i)}
    (hxT : x ∈ soclePairs L Θ l i) (hx : soclePairsValues L δ i (e + 1) x = 0) :
    soclePairsClass L Θ l i x = 0 := by
  rw [soclePairsClass_eq_zero_iff, mem_lefschetzIdeal_iff_exists_sub]
  refine exists_sub_mul_mem_of_missingFaces hδ hie hl x.1.2 (z := fun v => x.2 v)
    (fun v => (x.2 v).2) (mem_soclePairs_iff.mp hxT) hinj fun F hF hc => ?_
  let F' : MissingFaces L (e + 1) := ⟨F, hF, hc⟩
  exact ⟨missingVertex F', missingVertex_mem F', congrFun hx F'⟩

/-- If the class is zero, the values on the missing faces are zero. -/
theorem soclePairsValues_eq_zero_of_class_eq_zero
    (hinj : ∀ q : MvPolynomial ι K, q.IsHomogeneous i →
      l * q ∈ RingHom.ker (reduction L Θ) → q ∈ RingHom.ker (reduction L Θ))
    {x : homogeneousSubmodule ι K i × (ι → homogeneousSubmodule ι K i)}
    (hxT : x ∈ soclePairs L Θ l i) (hx : soclePairsClass L Θ l i x = 0) :
    soclePairsValues L δ i (e + 1) x = 0 := by
  set J := RingHom.ker (reduction L Θ) with hJ
  rw [soclePairsClass_eq_zero_iff, mem_lefschetzIdeal_iff_exists_sub] at hx
  obtain ⟨t, ht⟩ := hx
  obtain ⟨t, h1, h2, ht⟩ : ∃ t : MvPolynomial ι K,
      (∀ a : MvPolynomial ι K, a.IsHomogeneous 1 → (a * t).IsHomogeneous i) ∧
      (∀ a : MvPolynomial ι K, a.IsHomogeneous (e + 2) → (a * t).IsHomogeneous n) ∧
      x.1 - l * t ∈ J := by
    cases i with
    | zero =>
      refine ⟨0, fun a _ => by rw [mul_zero]; exact isHomogeneous_zero _ _ _,
        fun a _ => by rw [mul_zero]; exact isHomogeneous_zero _ _ _, ?_⟩
      rw [mul_zero, sub_zero]
      exact hδ.mem_of_sub_mul_mem_zero hl x.1.2 ht
    | succ i =>
      obtain ⟨t, h, h'⟩ := hδ.exists_isHomogeneous_sub_mul_mem hl x.1.2 ht
      refine ⟨t, fun a ha => Nat.add_comm 1 i ▸ ha.mul h, fun a ha => ?_, h'⟩
      have h3 := ha.mul h
      rwa [show e + 2 + i = n by omega] at h3
  refine funext fun F => ?_
  rw [soclePairsValues_apply, Pi.zero_apply]
  set v := missingVertex F with hv
  have hvF : v ∈ F.1 := missingVertex_mem F
  have h3 : (x.2 v : MvPolynomial ι K) - X v * t ∈ J := by
    refine hinj _ ((x.2 v).2.sub (h1 _ (isHomogeneous_X K v))) ?_
    have := J.sub_mem (J.mul_mem_left (X v) ht) (mem_soclePairs_iff.mp hxT v)
    convert this using 1
    ring
  have h4 : (monomial (faceExponent (F.1.erase v)) (1 : K)).IsHomogeneous (e + 1) :=
    isHomogeneous_monomial _ (by
      rw [degree_faceExponent, Finset.card_erase_of_mem hvF, F.2.2, Nat.add_sub_cancel])
  have h5 := hδ.map_eq_zero _ (J.mul_mem_left (monomial (faceExponent (F.1.erase v)) 1) h3) (by
    have := h4.mul ((x.2 v).2.sub (h1 _ (isHomogeneous_X K v)))
    rwa [show e + 1 + i = n by omega] at this)
  rw [mul_sub, map_sub, sub_eq_zero] at h5
  rw [h5, ← mul_assoc, mul_comm _ (X v), X_mul_monomial_faceExponent_erase hvF]
  refine hδ.map_eq_zero _ (J.mul_mem_right _ (monomial_mem_ker_reduction ?_ 1))
    (h2 _ (isHomogeneous_monomial _ (by rw [degree_faceExponent, F.2.2])))
  rw [support_faceExponent]
  exact F.2.1.1

/-- **All values on the missing faces occur** if the linear forms are a regular sequence. -/
theorem map_soclePairsValues
    (hreg : IsWeaklyRegular (L.StanleyReisnerRing K) (formList Θ)) :
    (soclePairs L Θ l i).map (soclePairsValues L δ i (e + 1)) = ⊤ := by
  classical
  refine Submodule.eq_top_iff'.mpr fun a => ?_
  set J := RingHom.ker (reduction L Θ) with hJ
  obtain ⟨φ, hφ, hφa⟩ := exists_functional_of_missingFaces hreg
    fun F => if h : Leray.IsMissingFace (augFaces L) F ∧ F.card = e + 1 + 1 then a ⟨F, h⟩ else 0
  have hφl : ∀ g ∈ J, φ (l * g) = 0 := fun g hg => by
    refine LinearMap.mem_ker.mp (mem_of_forall_X_mul_mem (i := 0)
      (W := LinearMap.ker (φ ∘ₗ LinearMap.mulRight K g)) (fun v q _ => ?_) hl)
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulRight_apply, mul_assoc]
    exact hφ v _ (J.mul_mem_left q hg)
  have hz (v : ι) := hδ.exists_eq_mul hie (φ ∘ₗ LinearMap.mulLeft K (X v)) fun g hg _ => hφ v g hg
  choose z hz hzφ using hz
  obtain ⟨y, hy, hyφ⟩ := hδ.exists_eq_mul hie (φ ∘ₗ LinearMap.mulLeft K l) fun g hg _ => hφl g hg
  have hpair : (⟨⟨y, hy⟩, fun v => ⟨z v, hz v⟩⟩ :
      homogeneousSubmodule ι K i × (ι → homogeneousSubmodule ι K i)) ∈ soclePairs L Θ l i := by
    refine mem_soclePairs_iff.mpr fun v => ?_
    refine hδ.mem_of_forall (i + 1) e _ (by omega) (Nat.add_comm 1 i ▸
      ((isHomogeneous_X K v).mul hy).sub (hl.mul (hz v))) fun q hq => ?_
    have h1 := hyφ (X v * q) (Nat.add_comm 1 e ▸ (isHomogeneous_X K v).mul hq)
    have h2 := hzφ v (l * q) (Nat.add_comm 1 e ▸ hl.mul hq)
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply] at h1 h2
    rw [mul_left_comm l] at h1
    rw [← h1] at h2
    rw [← sub_eq_zero, ← map_sub] at h2
    rw [← neg_eq_zero, ← map_neg]
    convert h2 using 2
    ring
  refine ⟨_, hpair, funext fun F => ?_⟩
  rw [soclePairsValues_apply]
  set v := missingVertex F with hv
  have hvF : v ∈ F.1 := missingVertex_mem F
  have h1 := hzφ v (monomial (faceExponent (F.1.erase v)) 1) (isHomogeneous_monomial _ (by
    rw [degree_faceExponent, Finset.card_erase_of_mem hvF, F.2.2, Nat.add_sub_cancel]))
  rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, X_mul_monomial_faceExponent_erase hvF,
    hφa _ F.2.1, dite_eq_left F.2, mul_comm] at h1
  exact h1

/-- The dimension of the socle is at least the number of missing faces with `n - i + 1` vertices. -/
theorem card_missingFaces_le_finrank_soclePiece
    (hreg : IsWeaklyRegular (L.StanleyReisnerRing K) (formList Θ))
    (hinj : ∀ q : MvPolynomial ι K, q.IsHomogeneous i →
      l * q ∈ RingHom.ker (reduction L Θ) → q ∈ RingHom.ker (reduction L Θ)) :
    Fintype.card (MissingFaces L (e + 1)) ≤ finrank K (soclePiece (lefschetzIdeal L Θ l) i) := by
  have h := finrank_map_le_of_forall (soclePairs L Θ l i) (soclePairsClass L Θ l i)
    (soclePairsValues L δ i (e + 1)) fun _ hxT hx =>
      soclePairsValues_eq_zero_of_class_eq_zero hδ hl hie hinj hxT hx
  rwa [map_soclePairsValues hδ hl hie hreg, finrank_top, finrank_fintype_fun_eq_card,
    map_soclePairsClass hδ hl] at h

/-- The dimension of the socle is at most the number of missing faces with `n - i + 1` vertices. -/
theorem finrank_soclePiece_le_card_missingFaces
    (hinj : ∀ q : MvPolynomial ι K, q.IsHomogeneous (i + 1) →
      l * q ∈ RingHom.ker (reduction L Θ) → q ∈ RingHom.ker (reduction L Θ)) :
    finrank K (soclePiece (lefschetzIdeal L Θ l) i) ≤ Fintype.card (MissingFaces L (e + 1)) := by
  have h := finrank_map_le_of_forall (soclePairs L Θ l i) (soclePairsValues L δ i (e + 1))
    (soclePairsClass L Θ l i) fun _ hxT hx =>
      soclePairsClass_eq_zero_of_values_eq_zero hδ hl hie hinj hxT hx
  rw [map_soclePairsClass hδ hl] at h
  exact h.trans ((Submodule.finrank_le _).trans_eq (finrank_fintype_fun_eq_card K))

end Abstract

/-! ### Homology spheres -/

section Spheres

variable {k : Type u} [Field k] {ι : Type v} [DecidableEq ι] {L : PreAbstractSimplicialComplex ι}
  {d : ℕ}

omit [DecidableEq ι] in
/-- The missing faces of a complex in terms of its nonempty faces. -/
theorem isMinimalNonFace_iff_isMissingFace {F : Finset ι} :
    L.IsMinimalNonFace F ↔ Leray.IsMissingFace (augFaces L) F := by
  rw [isMinimalNonFace_iff, Leray.IsMissingFace, mem_augFaces, not_or, ← Ne,
    ← Finset.nonempty_iff_ne_empty, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h s hs => ?_, fun h s hs hsF => ?_⟩
  · exact s.eq_empty_or_nonempty.imp id fun hne => h hne hs
  · exact (mem_augFaces_of_nonempty hs).mp (h s hsF)

omit [DecidableEq ι] in
theorem card_missingFaces [Fintype ι] (c : ℕ) :
    Fintype.card (MissingFaces L c) = missingFaceCount L c := by
  rw [missingFaceCount, ← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  simp only [isMinimalNonFace_iff_isMissingFace]
  rfl

/-- The generic linear forms are a regular sequence on the face ring of a homology sphere. -/
theorem isWeaklyRegular_formList_genericMatrix [Fintype ι] (hL : IsGorensteinStar k L d) :
    IsWeaklyRegular (L.StanleyReisnerRing (GenericField k ι (d + 1)))
      (formList (genericMatrix k ι (d + 1))) := by
  rw [← isWeaklyRegular_map_algebraMap_iff (L.StanleyReisnerRing (GenericField k ι (d + 1)))]
  convert isWeaklyRegular_paramMap_of_spansFace (isCohenMacaulay_genericField hL (d + 1)) hL.isPure
    hL.ne_bot (spansFace_of_isPure hL.isPure fun _ hg => det_genericMatrix_ne_zero hg) using 1
  rw [formList, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  rw [paramMap_apply, aeval_X, stanleyReisnerMk_def]
  rfl

variable [Fintype ι] [CharP k 2] (hL : IsGorensteinStar k L d) {i : ℕ}
include hL

/-- **The socle in the lower degrees and missing faces, the inequality** (the second part of
Proposition 6.1 of arXiv:2604.16905). Let `L` be a homology sphere of dimension `d` over a field of
characteristic two. For `i ≤ d / 2` the part of degree `i` of the socle of the quotient of the face
ring by `d + 2` generic linear forms has at least the dimension `m_{d+1-i}`, the number of missing
faces of dimension `d + 1 - i` of `L`. -/
theorem missingFaceCount_le_finrank_soclePiece (hi : 2 * i ≤ d) :
    missingFaceCount L (d + 1 - i) ≤
      finrank (GenericField k ι (d + 1)) (soclePiece (stressIdeal k L d) i) := by
  have h := card_missingFaces_le_finrank_soclePiece (isDegreeFunctional_degreeMap hL)
    isHomogeneous_genericForm (i := i) (e := d - i) (by omega)
    (isWeaklyRegular_formList_genericMatrix hL)
    fun q hq h => mem_paramKernel_of_genericForm_mul_mem hL (by omega) hq h
  rwa [card_missingFaces, show d - i + 1 = d + 1 - i by omega] at h

/-- **The socle in the lower degrees and missing faces** (the first part of Proposition 6.1 of
arXiv:2604.16905). Let `L` be a homology sphere of dimension `d` over a field of characteristic two.
For `i + 1 ≤ d / 2` the part of degree `i` of the socle of the quotient of the face ring by `d + 2`
generic linear forms has the dimension `m_{d+1-i}`, the number of missing faces of dimension
`d + 1 - i` of `L`. -/
theorem finrank_soclePiece_eq (hi : 2 * i + 2 ≤ d) :
    finrank (GenericField k ι (d + 1)) (soclePiece (stressIdeal k L d) i) =
      missingFaceCount L (d + 1 - i) := by
  refine le_antisymm ?_ (missingFaceCount_le_finrank_soclePiece hL (by omega))
  have h := finrank_soclePiece_le_card_missingFaces (isDegreeFunctional_degreeMap hL)
    isHomogeneous_genericForm (i := i) (e := d - i) (by omega)
    fun q hq h => mem_paramKernel_of_genericForm_mul_mem hL (by omega) hq h
  rwa [card_missingFaces, show d - i + 1 = d + 1 - i by omega] at h

omit hL in
/-- **Vanishing of the socle**: for a sphere of dimension `d` whose missing faces have dimension at
most `j` the socle is zero in the degrees `i` with `2 i + 2 ≤ d` and `i + j ≤ d`. -/
theorem IsSphereInClass.soclePiece_eq_bot {j : ℕ} (h : IsSphereInClass k j d L) (hij : i + j ≤ d)
    (hi : 2 * i + 2 ≤ d) : soclePiece (stressIdeal k L d) i = ⊥ := by
  rw [← Submodule.finrank_eq_zero, finrank_soclePiece_eq h.isGorensteinStar hi, missingFaceCount,
    Set.ncard_eq_zero]
  refine Set.eq_empty_iff_forall_notMem.mpr fun F hF => ?_
  have h1 := h.card_le_of_isMissingFace F (isMinimalNonFace_iff_isMissingFace.mp hF.1)
  have h2 := hF.2
  omega

end Spheres

end TopComb.GNumbers
