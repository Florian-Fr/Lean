module

public import TopComb.DavisComplex.OrbitComplex
public import TopComb.DavisComplex.GrowthSeries
public import TopComb.GraphConfiguration.CoWeight

/-!
# The Euler characteristic of a Coxeter group

Let `cs : CoxeterSystem M W` be a Coxeter system with finitely many simple reflections, and let
`χ(W) = ∑ (-1) ^ |T| / |W_T|`, where the sum runs over the spherical sets `T`
(`TopComb.DavisComplex.eulerCharacteristic`).

* `TopComb.DavisComplex.sum_subset_eq_one_div`: for a spherical set `T` the sum of
  `(-1) ^ |S| / |W_S|` over all subsets `S` of `T` is `1 / |W_T|`.
* `TopComb.DavisComplex.eulerChar_orbitPoset`: **the quotient of the Davis complex by a torsion-free
  subgroup `Γ` of finite index has the Euler characteristic `[W : Γ] χ(W)`.** So `χ(W)` is the
  Euler characteristic of `W` in the sense of C. T. C. Wall and J.-P. Serre.
* `TopComb.DavisComplex.exists_int_eq_index_mul`: the product of `χ(W)` with the index of a
  torsion-free subgroup is an integer.

## References

* J.-P. Serre, *Cohomologie des groupes discrets*, 1971.
* M. W. Davis, *The geometry and topology of Coxeter groups*, Princeton University Press, 2008.
-/

@[expose] public section

open Set MulAction TauCeti TauCeti.AbstractSimplicialComplex AbstractSimplicialComplex
open TopComb.Coxeter

namespace TopComb.DavisComplex

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

open SphericalCoset

/-- The parabolic subgroups of the Coxeter system of `W_T` are the subgroups `W_S`, `S ⊆ T`. -/
theorem map_parabolic_parabolicSystem (T : Set B) (S : Set T) :
    ((parabolicSystem cs T).parabolic S).map (cs.parabolic T).subtype =
      cs.parabolic (Subtype.val '' S) := by
  refine le_antisymm (Subgroup.map_le_iff_le_comap.mpr
    ((parabolicSystem cs T).parabolic_le_iff.mpr fun i hi => ?_)) (cs.parabolic_le_iff.mpr ?_)
  · rw [Subgroup.mem_comap, Subgroup.coe_subtype, coe_parabolicSystem_simple]
    exact cs.simple_mem_parabolic ⟨i, hi, rfl⟩
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨_, (parabolicSystem cs T).simple_mem_parabolic hi, coe_parabolicSystem_simple cs T i⟩

theorem natCard_parabolic_parabolicSystem (T : Set B) (S : Set T) :
    Nat.card ((parabolicSystem cs T).parabolic S) = Nat.card (cs.parabolic (Subtype.val '' S)) := by
  rw [← map_parabolic_parabolicSystem]
  exact Nat.card_congr (Subgroup.equivMapOfInjective _ _ Subtype.val_injective).toEquiv

/-- For a finite standard parabolic subgroup `W_T` the alternating sum of the numbers `1 / |W_S|`
over all subsets `S` of `T` is `1 / |W_T|`. -/
theorem sum_subset_eq_one_div {T : Finset B} (hT : IsSpherical cs (T : Set B)) :
    ∑ S ∈ T.powerset, (-1 : ℚ) ^ S.card / Nat.card (cs.parabolic (S : Set B)) =
      1 / Nat.card (cs.parabolic (T : Set B)) := by
  classical
  have : Finite (cs.parabolic (T : Set B)) := hT
  have h := eulerCharacteristic_of_finite (parabolicSystem cs (T : Set B))
  rw [← h, eulerCharacteristic]
  symm
  refine Finset.sum_bij (fun S _ => S.map (Function.Embedding.subtype _)) (fun S _ => ?_)
    (fun S _ S' _ h => Finset.map_injective _ h) (fun S hS => ?_) fun S _ => ?_
  · rw [Finset.mem_powerset]
    intro i hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hi
    exact j.2
  · refine ⟨S.subtype (· ∈ (T : Set B)), (mem_sphericalSets _).mpr
      (inferInstanceAs (Finite ((parabolicSystem cs (T : Set B)).parabolic _))), ?_⟩
    rw [Finset.subtype_map]
    exact Finset.filter_true_of_mem fun i hi => Finset.mem_powerset.mp hS hi
  · rw [Finset.card_map, natCard_parabolic_parabolicSystem, Finset.coe_map]
    rfl

/-- If all fibers of a map have the same number of elements as `G`, then the domain has
`|Q| |G|` elements. -/
theorem natCard_eq_mul_of_fibers {X Q G : Type*} (f : X → Q)
    (h : ∀ q, Nonempty ({x // f x = q} ≃ G)) : Nat.card X = Nat.card Q * Nat.card G := by
  rw [← Nat.card_prod]
  exact Nat.card_congr ((Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight fun q => (h q).some).trans (Equiv.sigmaEquivProd _ _)))

variable {cs} in
/-- The sum of the signs of the types over a finite set with a map to the spherical sets, if the
number of the elements of type `S` is `n / |W_S|` for the sets `S` in a family `A`, and `0` for the
other spherical sets. -/
theorem sum_sign_type_eq [Finite B] {Q : Type*} [Fintype Q] {t : Q → Set B}
    {A : Finset (Finset B)} (hA : A ⊆ sphericalSets cs) {n : ℕ}
    (hn : ∀ S ∈ A, Nat.card {q // t q = (S : Set B)} * Nat.card (cs.parabolic (S : Set B)) = n)
    (hn' : ∀ q, ∃ S ∈ A, t q = (S : Set B)) :
    ∑ q, (-1 : ℚ) ^ (t q).ncard =
      n * ∑ S ∈ A, (-1 : ℚ) ^ S.card / Nat.card (cs.parabolic (S : Set B)) := by
  classical
  choose S hS hS' using hn'
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := A) (g := S) fun q _ => hS q,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hT' : Finite (cs.parabolic (T : Set B)) := (mem_sphericalSets cs).mp (hA hT)
  have h₀ : (Nat.card (cs.parabolic (T : Set B)) : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have h₁ : Nat.card {q // t q = (T : Set B)} = (Finset.univ.filter fun q => S q = T).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext q
    simp [hS' q]
  rw [Finset.sum_congr rfl fun q hq => by
    rw [hS' q, (Finset.mem_filter.mp hq).2, Set.ncard_coe_finset], Finset.sum_const, ← h₁,
    ← hn T hT, nsmul_eq_mul]
  push_cast
  field_simp

/-- The cosets contained in the coset `C` of type `T` have the alternating sum
`∑ (-1) ^ |type D| = 1`. -/
theorem sum_sign_Iic [Finite B] (C : SphericalCoset cs) [Fintype {D // D ≤ C}] :
    ∑ D : {D // D ≤ C}, (-1 : ℚ) ^ D.1.type.ncard = 1 := by
  classical
  obtain ⟨w, hw⟩ := C.nonempty
  have hfin := C.isSpherical_type.finite
  have hTC : (hfin.toFinset : Set B) = C.type := hfin.coe_toFinset
  have hC : IsSpherical cs (hfin.toFinset : Set B) := by
    rw [hTC]
    exact C.isSpherical_type
  have : Finite (cs.parabolic C.type) := C.isSpherical_type
  rw [sum_sign_type_eq (cs := cs) (A := hfin.toFinset.powerset)
    (n := Nat.card (cs.parabolic C.type))
    (fun S hS => (mem_sphericalSets cs).mpr
      (hC.mono (Finset.coe_subset.mpr (Finset.mem_powerset.mp hS)))) (fun S hS => ?_) fun D => ?_,
    sum_subset_eq_one_div cs hC, hTC]
  · have : (Nat.card (cs.parabolic C.type) : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    field_simp
  · have hST : (S : Set B) ⊆ C.type := hTC ▸ Finset.coe_subset.mpr (Finset.mem_powerset.mp hS)
    have hS' : IsSpherical cs (S : Set B) := C.isSpherical_type.mono hST
    symm
    refine natCard_eq_mul_of_fibers (fun u : cs.parabolic C.type =>
      (⟨⟨mk (w * u) S hS', (type_mk_mono (hT := hS') ((mem_iff_of_mem hw).mpr (by simp))).mpr hST⟩,
        type_mk _ _ hS'⟩ : {D : {D // D ≤ C} // D.1.type = (S : Set B)})) ?_
    rintro ⟨⟨D, hD⟩, hD'⟩
    obtain ⟨x, hx⟩ := D.nonempty
    have hx' := (mem_iff_of_mem hw).mp (hD hx)
    have hDS : D = mk x S hS' := (eq_mk_of_mem hx).trans (mk_eq_mk_iff.mpr ⟨hD', by simp⟩)
    refine ⟨⟨fun u => ⟨(w⁻¹ * x)⁻¹ * u.1.1, ?_⟩, fun v => ⟨⟨w⁻¹ * x * v.1, mul_mem hx'
      (cs.parabolic_mono hST v.2)⟩, ?_⟩, fun u => ?_, fun v => ?_⟩⟩
    · have h : mk (w * u.1.1) S hS' = D := congrArg (fun D => D.1.1) u.2
      have h₁ := (mk_eq_mk_iff.mp (h.trans hDS)).2
      simpa [mul_assoc] using h₁
    · refine Subtype.ext (Subtype.ext ?_)
      change mk (w * (w⁻¹ * x * v.1)) S hS' = D
      rw [hDS, mk_eq_mk_iff]
      exact ⟨rfl, by simp [mul_assoc]⟩
    · exact Subtype.ext (Subtype.ext (by simp [mul_assoc]))
    · exact Subtype.ext (by simp [mul_assoc])
  · refine ⟨D.1.isSpherical_type.finite.toFinset, ?_, by simp⟩
    rw [Finset.mem_powerset, ← Finset.coe_subset]
    simpa using type_mono D.2

variable {cs} in
/-- The number of orbits of type `S` of a torsion-free subgroup is its index divided by `|W_S|`. -/
theorem natCard_orbitType_mul {Γ : Subgroup W} (hΓ : ∀ x ∈ Γ, IsOfFinOrder x → x = 1) {S : Set B}
    (hS : IsSpherical cs S) :
    Nat.card {a : OrbitPoset cs Γ // orbitType a = S} * Nat.card (cs.parabolic S) = Γ.index := by
  have hfin : Finite (cs.parabolic S) := hS
  rw [Subgroup.index, ← Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel Γ)]
  have hf (w w' : W) (h : QuotientGroup.rightRel Γ w w') :
      orbitMap cs Γ (mk w S hS) = orbitMap cs Γ (mk w' S hS) := by
    rw [QuotientGroup.rightRel_apply] at h
    exact orbitMap_eq_iff.mpr ⟨⟨_, inv_mem h⟩, by simp [Subgroup.smul_def]⟩
  symm
  refine natCard_eq_mul_of_fibers (fun q : Quotient (QuotientGroup.rightRel Γ) =>
    (⟨q.lift (fun w => orbitMap cs Γ (mk w S hS)) hf, by
      induction q using Quotient.inductionOn with
      | h w => simp⟩ : {a : OrbitPoset cs Γ // orbitType a = S})) ?_
  rintro ⟨a, ha⟩
  obtain ⟨C, rfl⟩ := orbitMap_surjective a
  obtain ⟨x, hx⟩ := C.nonempty
  have hC : C = mk x S hS := (eq_mk_of_mem hx).trans (mk_eq_mk_iff.mpr ⟨ha, by simp⟩)
  subst hC
  refine ⟨(Equiv.ofBijective (fun v : cs.parabolic S =>
    ⟨Quotient.mk (QuotientGroup.rightRel Γ) (x * v.1), Subtype.ext (congrArg (orbitMap cs Γ)
      (mk_eq_mk_iff.mpr ⟨rfl, by simp⟩))⟩) ⟨fun v v' h => ?_, ?_⟩).symm⟩
  · have h₁ : QuotientGroup.rightRel Γ (x * v.1) (x * v'.1) :=
      Quotient.exact (congrArg Subtype.val h)
    rw [QuotientGroup.rightRel_apply] at h₁
    have h₂ : x * v'.1 * (x * v.1)⁻¹ = x * (v' * v⁻¹ : cs.parabolic S).1 * x⁻¹ := by
      simp [mul_assoc]
    rw [h₂] at h₁
    have h₃ : IsOfFinOrder (x * (v' * v⁻¹ : cs.parabolic S).1 * x⁻¹) :=
      MonoidHom.isOfFinOrder ((MulAut.conj x).toMonoidHom.comp (cs.parabolic S).subtype)
        (isOfFinOrder_of_finite (v' * v⁻¹))
    have h₄ := hΓ _ h₁ h₃
    rw [mul_inv_eq_one, mul_eq_left] at h₄
    exact (mul_inv_eq_one.mp (Subtype.ext h₄)).symm
  · rintro ⟨q, hq⟩
    induction q using Quotient.inductionOn with
    | h w =>
      have h₁ : orbitMap cs Γ (mk w S hS) = orbitMap cs Γ (mk x S hS) := congrArg Subtype.val hq
      obtain ⟨g, hg⟩ := orbitMap_eq_iff.mp h₁
      have hg' : mk (g.1 * x) S hS = mk w S hS := by
        rw [← smul_mk]
        exact hg
      have h₂ := (mk_eq_mk_iff.mp hg'.symm).2
      refine ⟨⟨_, h₂⟩, Subtype.ext (Quotient.sound ?_)⟩
      change QuotientGroup.rightRel Γ _ _
      rw [QuotientGroup.rightRel_apply]
      convert g.2 using 1
      simp [mul_assoc]

variable {cs} in
/-- The orbits below the orbit of `C` correspond to the cosets contained in `C`. -/
noncomputable def orbitIicEquiv {Γ : Subgroup W}
    (hΓ : ∀ x ∈ Γ, IsOfFinOrder x → x = 1) (C : SphericalCoset cs) :
    {D // D ≤ C} ≃ {a // a ≤ orbitMap cs Γ C} :=
  Equiv.ofBijective (fun D => ⟨orbitMap cs Γ D.1, (orbitMap cs Γ).monotone D.2⟩) <| by
    constructor
    · rintro ⟨D, hD⟩ ⟨E, hE⟩ h
      obtain ⟨g, rfl⟩ := orbitMap_eq_iff.mp (congrArg Subtype.val h)
      obtain ⟨w, hw⟩ := E.nonempty
      have h₀ : w ∈ C := hE hw
      have h₁ : g.1 * w ∈ C := hD (mem_smul_iff.mpr (by simpa using hw))
      have h₂ : g.1 • C = C :=
        le_antisymm ((le_iff_type_subset (mem_smul_iff.mpr (by simpa using h₀)) h₁).mpr
          (type_smul _ _).le) ((le_iff_type_subset h₁ (mem_smul_iff.mpr
            (by simpa using h₀))).mpr (type_smul _ _).ge)
      have h₃ : g = 1 := Subtype.ext (eq_one_of_smul_eq (hΓ g g.2) h₂)
      subst h₃
      exact Subtype.ext (one_smul _ _)
    · rintro ⟨a, ha⟩
      obtain ⟨D, rfl⟩ := orbitMap_surjective a
      obtain ⟨x, hx, h⟩ := orbitMap_le_iff.mp ha
      refine ⟨⟨x⁻¹ • D, ?_⟩, Subtype.ext (orbitMap_eq_iff.mpr ⟨⟨_, inv_mem hx⟩, rfl⟩)⟩
      have h₁ := smul_le_smul_iff (x := x⁻¹).mpr h
      rwa [inv_smul_smul] at h₁

/-- **The Euler characteristic of the quotients of the Davis complex.** For a torsion-free subgroup
`Γ` of finite index in a Coxeter group the Euler characteristic of the quotient of the Davis complex
by `Γ`, a finite classifying space of `Γ`, is `[W : Γ] ∑ (-1) ^ |T| / |W_T|`, where the sum runs
over the spherical sets `T`. -/
theorem eulerChar_orbitPoset [Finite B] {Γ : Subgroup W} [Γ.FiniteIndex]
    (hΓ : ∀ x ∈ Γ, IsOfFinOrder x → x = 1) :
    ((orderComplex (OrbitPoset cs Γ)).eulerChar : ℚ) = Γ.index * eulerCharacteristic cs := by
  classical
  have := Fintype.ofFinite (OrbitPoset cs Γ)
  have hsph (a : OrbitPoset cs Γ) : IsSpherical cs (orbitType a) := by
    obtain ⟨C, rfl⟩ := orbitMap_surjective a
    exact C.isSpherical_type
  rw [eulerChar_orderComplex_eq_sum (g := fun a => (-1) ^ (orbitType a).ncard),
    finsum_eq_sum_of_fintype]
  · push_cast
    rw [sum_sign_type_eq (cs := cs) (A := sphericalSets cs) (n := Γ.index) subset_rfl
      (fun S hS => ?_) fun a => ⟨(hsph a).finite.toFinset, by simpa using hsph a, by simp⟩]
    · rfl
    · exact natCard_orbitType_mul hΓ ((mem_sphericalSets cs).mp hS)
  · intro a
    obtain ⟨C, rfl⟩ := orbitMap_surjective a
    have : Finite {D // D ≤ C} := finite_Iic C
    let := Fintype.ofFinite {D // D ≤ C}
    have h := sum_sign_Iic cs C
    rw [← finsum_comp_equiv (orbitIicEquiv hΓ C), finsum_eq_sum_of_fintype]
    exact_mod_cast h

variable {cs} in
/-- The product of the Euler characteristic of a Coxeter group with the index of a torsion-free
subgroup is an integer. -/
theorem exists_int_eq_index_mul [Finite B] {Γ : Subgroup W} [Γ.FiniteIndex]
    (hΓ : ∀ x ∈ Γ, IsOfFinOrder x → x = 1) :
    ∃ n : ℤ, (n : ℚ) = Γ.index * eulerCharacteristic cs :=
  ⟨_, eulerChar_orbitPoset cs hΓ⟩

end TopComb.DavisComplex
