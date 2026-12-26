module

public import TopComb.ManifoldFaceNumbers.LowerBound

/-!
# The quotient of the face ring of a manifold by the generic linear form

Let `L` be a closed homology manifold of dimension `d ≥ 1` over a field of characteristic two,
`D = d + 1`, `β_i` its reduced Betti numbers, and let `A` be the reduction of its face ring by the
generic linear system of parameters. The multiplication by the generic linear form `ℓ` is zero on
the part of the socle of `A` that consists of the elements that vanish on the stars of all vertices,
and injective on the quotient by this part in the degrees `i < D / 2`. So `dim (ℓ A)_{i+1} = h''_i`,
while `dim A_{i+1} = h''_{i+1} + (D choose i+1) β_i`.

* `TopComb.KuehnelBounds.finrank_sup_span_genericForm`: the dimensions
  `dim (A / ℓ A)_{i+1} = h''_{i+1} - h''_i + (D choose i+1) β_i` for `2 i < D`, and the
  corresponding numbers for the quotients of `A` by the part of the socle in a given set of degrees.
* `TopComb.KuehnelBounds.exists_isMSequence_lefschetz`: for every set `T` of degrees the numbers
  `h''_{i+1} - h''_i` for `i + 1 ∈ T` and `h''_{i+1} - h''_i + (D choose i+1) β_i` for `i + 1 ∉ T`,
  where `2 i < D`, are the beginning of an M-sequence.

For the set `T` of all degrees this is the g-theorem for manifolds,
`TopComb.ManifoldFaceNumbers.exists_isMSequence_of_isHomologyManifold`. The dimension of the part of
the socle is a theorem of I. Novik and E. Swartz, arXiv:0711.0783. The Lefschetz property for
manifolds is due to K. Adiprasito, arXiv:1812.10454; the proof in characteristic two uses the method
of S. Papadakis and V. Petrotou, arXiv:2012.09815.
-/

@[expose] public section

open MvPolynomial PreAbstractSimplicialComplex TopComb.FaceRing TopComb.FaceRingLocalCohomology
  TopComb.GTheorem TopComb.ManifoldFaceNumbers Module

namespace TopComb.KuehnelBounds

/-! ### The quotient by a linear form -/

section Quotient

variable {ι F : Type*} [Finite ι] [Field F]

/-- **The quotient by a linear form.** Let `I` be an ideal that contains the homogeneous components
of its elements, `l` a linear form and `J` an ideal such that `l p ∈ I` if and only if `p ∈ J` for
the polynomials `p` of degree `i`. Then the part of degree `i + 1` of the quotient by `I ⊔ (l)` has
the dimension of the part of degree `i + 1` of the quotient by `I` minus the dimension of the part
of degree `i` of the quotient by `J`. -/
theorem finrank_sup_span_succ_add {I J : Ideal (MvPolynomial ι F)}
    (hI : ∀ p ∈ I, ∀ j, homogeneousComponent j p ∈ I) {l : MvPolynomial ι F}
    (hl : l.IsHomogeneous 1) {i : ℕ} (h : ∀ p : MvPolynomial ι F, p.IsHomogeneous i →
      (l * p ∈ I ↔ p ∈ J)) :
    finrank F ((homogeneousSubmodule ι F (i + 1)).map
        ((I ⊔ Ideal.span {l}).restrictScalars F).mkQ) +
      finrank F ((homogeneousSubmodule ι F i).map (J.restrictScalars F).mkQ) =
        finrank F ((homogeneousSubmodule ι F (i + 1)).map (I.restrictScalars F).mkQ) := by
  have hfin : ∀ s, FiniteDimensional F (homogeneousSubmodule ι F s) := fun s =>
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ s)
  set P := homogeneousSubmodule ι F (i + 1) with hP
  set a := (I.restrictScalars F).mkQ.domRestrict P with ha
  set b := ((I ⊔ Ideal.span {l}).restrictScalars F).mkQ.domRestrict P with hb
  let c : homogeneousSubmodule ι F i →ₗ[F] _ :=
    ((I.restrictScalars F).mkQ.comp (LinearMap.mulLeft F l)).domRestrict _
  have hamem : ∀ p : P, p ∈ LinearMap.ker a ↔ (p : MvPolynomial ι F) ∈ I :=
    fun p => LinearMap.mem_ker.trans (Submodule.Quotient.mk_eq_zero _)
  have hbmem : ∀ p : P, p ∈ LinearMap.ker b ↔ (p : MvPolynomial ι F) ∈ I ⊔ Ideal.span {l} :=
    fun p => LinearMap.mem_ker.trans (Submodule.Quotient.mk_eq_zero _)
  have h1 := finrank_range_add_finrank_map_ker a b fun p hp =>
    (hbmem p).mpr (Ideal.mem_sup_left ((hamem p).mp hp))
  have h2 : (LinearMap.ker b).map a = LinearMap.range c := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp ((hbmem p).mp hp)
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hy
      refine ⟨⟨homogeneousComponent i q, homogeneousComponent_isHomogeneous i q⟩, ?_⟩
      refine (Submodule.Quotient.eq _).mpr ?_
      have h3 := congrArg (homogeneousComponent (i + 1)) hxy
      rw [map_add, mul_comm q, homogeneousComponent_succ_mul hl, homogeneousComponent_of_mem p.2,
        ite_eq_left rfl] at h3
      change l * homogeneousComponent i q - (p : MvPolynomial ι F) ∈ I
      rw [← h3, sub_add_cancel_right]
      exact neg_mem (hI x hx _)
    · rintro ⟨q, rfl⟩
      have h3 : l * (q : MvPolynomial ι F) ∈ P := by
        have := hl.mul q.2
        rwa [add_comm] at this
      exact ⟨⟨_, h3⟩, (hbmem _).mpr (Ideal.mem_sup_right (Ideal.mul_mem_right _ _
        (Ideal.mem_span_singleton_self l))), rfl⟩
  have h3 : LinearMap.ker c = LinearMap.ker ((J.restrictScalars F).mkQ.domRestrict
      (homogeneousSubmodule ι F i)) := by
    ext q
    exact (LinearMap.mem_ker.trans (Submodule.Quotient.mk_eq_zero _)).trans
      ((h q q.2).trans (LinearMap.mem_ker.trans (Submodule.Quotient.mk_eq_zero _)).symm)
  have h4 := le_antisymm (finrank_range_le_of_ker_le _ _ h3.ge).1
    (finrank_range_le_of_ker_le _ _ h3.le).1
  rw [h2, h4, hb, LinearMap.range_domRestrict, ha, LinearMap.range_domRestrict,
    LinearMap.range_domRestrict] at h1
  exact h1

end Quotient

/-! ### The quotient of the face ring -/

section Generic

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {k : Type*} [Field k]
  {L : PreAbstractSimplicialComplex ι} {e : ℕ}

theorem homogeneousComponent_mem_truncatedKernel {F : Type*} [Field F] {n : ℕ}
    (Θ : Matrix (Fin n) ι F) (T : Set ℕ) {p : MvPolynomial ι F} (hp : p ∈ truncatedKernel L Θ T)
    (j : ℕ) : homogeneousComponent j p ∈ truncatedKernel L Θ T :=
  (mem_truncatedKernel_iff Θ _ (homogeneousComponent_isHomogeneous j p)).mpr (hp j)

/-- The product of the generic linear form with a polynomial that vanishes on the stars of all
vertices is zero in the reduction of the face ring. -/
theorem reduction_genericForm_mul_eq_zero {F : Type*} [Field F] {n : ℕ} {Θ : Matrix (Fin n) ι F}
    {c : ι → F} {p : MvPolynomial ι F} (hp : p ∈ starKernelLift L Θ) :
    reduction L Θ (genericForm c * p) = 0 := by
  rw [genericForm, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [mul_assoc, map_mul, reduction_X_mul_eq_zero Θ hp, mul_zero]

variable [CharP k 2]

/-- **The product with the generic linear form.** In the degrees `i` with `2 i < e + 2`, a product
`ℓ p` vanishes on the stars of all vertices if and only if `p` does, and in this case `ℓ p` is zero
in the reduction of the face ring. -/
theorem genericForm_mul_mem_truncatedKernel_iff (hL : IsHomologyManifold k L (e + 1)) (hne : L ≠ ⊥)
    (T : Set ℕ) {i : ℕ} (hi : 2 * i < e + 1 + 1)
    {p : MvPolynomial ι (GenericField k ι (e + 1 + 1))} (hp : p.IsHomogeneous i) :
    genericForm (genericRow k ι (e + 1 + 1)) * p ∈
        truncatedKernel L (genericMatrix k ι (e + 1 + 1)) T ↔
      p ∈ truncatedKernel L (genericMatrix k ι (e + 1 + 1)) {s | s < e + 1 + 1} := by
  have hlp : (genericForm (genericRow k ι (e + 1 + 1)) * p).IsHomogeneous (1 + i) :=
    isHomogeneous_genericForm.mul hp
  rw [mem_truncatedKernel_iff _ _ hlp, mem_truncatedKernel_iff _ _ hp]
  refine ⟨fun h => ⟨?_, fun h' => absurd (show i < e + 1 + 1 by omega) h'⟩, fun h => ?_⟩
  · by_contra hker
    exact genericForm_mul_notMem (hL.ringHom (algebraMap k (GenericField k ι (e + 1 + 1)))) hne
      (fun _ hg => det_genericMatrix_ne_zero hg)
      (fun _ hg => facetPoint_genericMatrix_ne_zero hg)
      genericMatrix_zero_ne_zero (D := fun j w => genericDeriv k ι (e + 1 + 1) (j.castSucc, w))
      genericDeriv_genericMatrix (fun _ _ i => genericDeriv_firstUnitVector _ i)
      (E := fun u => genericDeriv k ι (e + 1 + 1) (Fin.last _, u))
      genericDeriv_genericRow genericDeriv_last_genericMatrix
      (fun _ i => genericDeriv_firstUnitVector _ i) hi (by omega) hp hker h.1
  · have h1 := reduction_genericForm_mul_eq_zero (c := genericRow k ι (e + 1 + 1)) h.1
    exact ⟨ker_reduction_le _ h1, fun _ => h1⟩

open scoped Classical in
/-- **The dimensions of the quotient by the generic linear form.** Let `L` be a closed homology
manifold of dimension `e + 1` over a field of characteristic two and `D = e + 2`. Divide the generic
reduction of the face ring by the elements of degrees in `T` that vanish on the stars of all
vertices, and by the generic linear form. For `2 i < D` the part of degree `i + 1` has the dimension
`h''_{i+1} - h''_i` if `i + 1 ∈ T`, and `h''_{i+1} - h''_i + (D choose i+1) dim H̃_i(L; k)` if
`i + 1 ∉ T`. -/
theorem finrank_sup_span_genericForm (hL : IsHomologyManifold k L (e + 1)) (hne : L ≠ ⊥)
    (T : Set ℕ) {i : ℕ} (hi : 2 * i < e + 1 + 1) :
    (finrank (GenericField k ι (e + 1 + 1))
      ((homogeneousSubmodule ι (GenericField k ι (e + 1 + 1)) (i + 1)).map
        ((truncatedKernel L (genericMatrix k ι (e + 1 + 1)) T ⊔
          Ideal.span {genericForm (genericRow k ι (e + 1 + 1))}).restrictScalars
            (GenericField k ι (e + 1 + 1))).mkQ) : ℤ) =
      novikSwartzNumber k L (e + 1 + 1) (i + 1) - novikSwartzNumber k L (e + 1 + 1) i +
        if i + 1 ∈ T then 0 else
          (e + 1 + 1).choose (i + 1) * (finrank k (homologyOfCard k (augFaces L) (i + 1)) : ℤ) := by
  have φ := algebraMap k (GenericField k ι (e + 1 + 1))
  have hL' := hL.ringHom φ
  set F := GenericField k ι (e + 1 + 1)
  set Θ := genericMatrix k ι (e + 1 + 1) with hΘdef
  have hΘ : ∀ g : Fin (e + 1 + 1) → ι, Function.Injective g → (facetMatrix Θ g).det ≠ 0 :=
    fun _ hg => det_genericMatrix_ne_zero hg
  have hspan := spansFace_of_isPure hL'.isPure hΘ
  have h1 := finrank_sup_span_succ_add
    (fun _ hp => homogeneousComponent_mem_truncatedKernel Θ T hp) isHomogeneous_genericForm
    fun p hp => genericForm_mul_mem_truncatedKernel_iff hL hne T hi hp
  have h2 := finrank_map_truncatedKernel_eq hL' hne hΘ i
  have h3 := finrank_map_truncatedKernel T hL'.isBuchsbaum hL'.isPure hne hspan (i + 1)
  have h4 := finrank_gradedPiece_of_isBuchsbaum hL'.isBuchsbaum hL'.isPure hne hspan (i + 1)
  rw [novikSwartzNumber_ringHom φ] at h2
  rw [FaceRingLocalCohomology.schenzelNumber_ringHom φ] at h4
  rw [finrank_homologyOfCard_ringHom φ (isLowerSet_augFaces L)] at h3
  have h5 : novikSwartzNumber k L (e + 1 + 1) (i + 1) = schenzelNumber k L (e + 1 + 1) (i + 1) -
      (e + 1 + 1).choose (i + 1) * finrank k (homologyOfCard k (augFaces L) (i + 1)) := by
    rw [novikSwartzNumber, ite_eq_left (by omega)]
  rw [h5, ← h2, ← h4, ← h3, ← h1]
  split_ifs <;> push_cast <;> ring

end Generic

/-! ### M-sequences -/

section MSequence

variable {ι : Type*} [LinearOrder ι] [Finite ι] {k : Type*} [Field k] [CharP k 2]
  {L : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- **The g-theorem for manifolds with the Betti numbers.** Let `L` be a closed homology manifold of
dimension `d ≥ 1` over a field of characteristic two and `T` a set of degrees. There is an
M-sequence `g` such that for all `i` with `2 i < d + 1` the number `g_{i+1}` is
`h''_{i+1} - h''_i` if `i + 1 ∈ T`, and
`h''_{i+1} - h''_i + (d+1 choose i+1) dim H̃_i(L; k)` if `i + 1 ∉ T`. -/
theorem exists_isMSequence_lefschetz (hL : IsHomologyManifold k L d) (hne : L ≠ ⊥) (hd : d ≠ 0)
    (T : Set ℕ) [DecidablePred (· ∈ T)] : ∃ g : ℕ → ℕ, IsMSequence g ∧
      ∀ i, 2 * i < d + 1 → (g (i + 1) : ℤ) =
        novikSwartzNumber k L (d + 1) (i + 1) - novikSwartzNumber k L (d + 1) i +
          if i + 1 ∈ T then 0 else
            (d + 1).choose (i + 1) * (finrank k (homologyOfCard k (augFaces L) (i + 1)) : ℤ) := by
  have := Fintype.ofFinite ι
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  refine ⟨_, isMSequence_finrank (I := truncatedKernel L (genericMatrix k ι (e + 1 + 1)) T ⊔
    Ideal.span {genericForm (genericRow k ι (e + 1 + 1))}) (sup_span_ne_top (fun _ hp =>
      homogeneousComponent_mem_truncatedKernel _ T hp) (fun htop => ?_) isHomogeneous_genericForm),
    fun i hi => (finrank_sup_span_genericForm hL hne T hi).trans (by congr)⟩
  -- the constant polynomial `1` does not vanish on the star of a vertex
  have φ := algebraMap k (GenericField k ι (e + 1 + 1))
  have h0 := ((mem_truncatedKernel_iff _ T (isHomogeneous_one ι _)).mp
    ((Ideal.eq_top_iff_one _).mp htop)).1
  have h1 := finrank_map_truncatedKernel_eq (hL.ringHom φ) hne
    (fun _ hg => det_genericMatrix_ne_zero hg) 0
  rw [novikSwartzNumber_zero hne, (Ideal.eq_top_iff_one _).mpr
    ((mem_truncatedKernel_iff _ _ (isHomogeneous_one ι _)).mpr
      ⟨h0, fun h => absurd (Nat.succ_pos (e + 1)) h⟩)] at h1
  have h3 : (homogeneousSubmodule ι (GenericField k ι (e + 1 + 1)) 0).map
      ((⊤ : Ideal (MvPolynomial ι (GenericField k ι (e + 1 + 1)))).restrictScalars
        (GenericField k ι (e + 1 + 1))).mkQ = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr ?_
    rintro _ ⟨p, -, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr Submodule.mem_top
  rw [h3, finrank_bot] at h1
  exact zero_ne_one h1

end MSequence

end TopComb.KuehnelBounds
