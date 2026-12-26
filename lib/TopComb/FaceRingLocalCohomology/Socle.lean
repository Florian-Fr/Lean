module

public import TopComb.FaceRingLocalCohomology.Gorenstein
public import TopComb.MonomialIdeals.Quotient

/-!
# The type of a face ring and the socle of an artinian reduction

Let `x_v` be `n` elements of a commutative ring `A` and `M` an `A`-module. If the Koszul homology of
`M` vanishes in the degrees above `i` and `θ_1, …, θ_r` is a weakly regular sequence on `M` in the
ideal of the `x_v`, the Koszul homology of `M / (θ) M` in degree `i + r` is isomorphic to that of
`M` in degree `i`. For `i + r = n` it is the socle of `M / (θ) M`, the submodule of the elements
that all `x_v` annihilate.

* `TopComb.FaceRingLocalCohomology.smul_mem_koszulBoundaries`: the ideal of the `x_v` acts as zero
  on the Koszul homology.
* `TopComb.FaceRingLocalCohomology.nonempty_koszulHomology_quotient_equiv`: the isomorphism for a
  regular sequence.
* `TopComb.FaceRingLocalCohomology.koszulHomologyTopEquiv`: the Koszul homology in degree `n` and
  the socle.
* `TopComb.FaceRingLocalCohomology.finrank_socle_paramQuotient`: **the type and the socle**: for a
  Cohen–Macaulay complex of dimension `d` and a linear system of parameters `Θ`, the dimension of
  the socle of `k[K]/(Θ)` is the last Betti number of `k[K]`.
* `TopComb.FaceRingLocalCohomology.faceRingIsGorenstein_iff_finrank_socle`: `k[K]` is Gorenstein if
  and only if this socle has dimension one.

## References

* R. P. Stanley, *Combinatorics and commutative algebra*, second edition, 1996, Chapter I.
* W. Bruns, J. Herzog, *Cohen–Macaulay rings*, 1993.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
  TopComb.SetChain TopComb.FaceRing TopComb.MonomialIdeals RingTheory.Sequence
open scoped Pointwise

universe u w

namespace TopComb.FaceRingLocalCohomology

/-! ### Koszul homology and regular sequences -/

section Koszul

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {A : Type*} [CommRing A] (x : ι → A)
  {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- The ideal of the `x_v` acts as zero on the Koszul homology. -/
theorem smul_mem_koszulBoundaries {a : A} (ha : a ∈ Ideal.span (Set.range x)) {i : ℕ}
    {f : Finset ι → M} (hf : f ∈ koszulCycles x M i) : a • f ∈ koszulBoundaries x M i := by
  obtain ⟨hf, hf0⟩ := hf
  rcases le_or_gt i (Fintype.card ι) with hin | hin
  swap
  · have : f = 0 := funext fun τ => hf τ (by have := card_le_univ τ; omega)
    rw [this, smul_zero]
    exact zero_mem _
  obtain ⟨j, hij⟩ : ∃ j, i + j = Fintype.card ι := ⟨_, Nat.add_sub_cancel' hin⟩
  obtain ⟨g, hg, hgf⟩ := exists_koszulDiff_eq_smul x ha (f := koszulStar A f) (i := j)
    (fun τ hτ => by
      rw [koszulStar, hf _ (by rw [card_compl]; have := card_le_univ τ; omega), smul_zero])
    fun τ => by
      rw [koszulDiff_koszulStar, koszulStar, show koszulBoundary x M f = 0 from hf0, Pi.zero_apply,
        smul_zero]
  let g' : Finset ι → M := fun τ => dualSign A τᶜ • g τᶜ
  have hg' : koszulStar A g' = g := funext fun τ => by
    rw [koszulStar]
    simp only [g']
    rw [compl_compl, smul_smul, dualSign_mul_self, one_smul]
  refine ⟨g', fun τ hτ => ?_, funext fun τ => ?_⟩
  · simp only [g']
    rw [hg _ (by rw [card_compl]; have := card_le_univ τ; omega), smul_zero]
  · have h1 := hgf τᶜ
    rw [← hg', koszulDiff_koszulStar, koszulStar, koszulStar, compl_compl, smul_comm] at h1
    have h2 := congrArg (dualSign A τᶜ • ·) h1
    simpa only [smul_smul, ← mul_assoc, dualSign_mul_self, one_mul, one_smul, Pi.smul_apply]
      using h2

theorem subsingleton_koszulHomology_iff_le {i : ℕ} :
    Subsingleton (koszulHomology x M i) ↔ koszulCycles x M i ≤ koszulBoundaries x M i :=
  Submodule.Quotient.subsingleton_iff.trans Submodule.submoduleOf_eq_top

/-- The map on cycles of a linear map of modules. -/
def koszulCyclesMap (φ : M →ₗ[A] N) (i : ℕ) : koszulCycles x M i →ₗ[A] koszulCycles x N i where
  toFun f := ⟨fun τ => φ (f.1 τ), fun τ hτ => by dsimp only; rw [f.2.1 τ hτ, map_zero],
    (koszulBoundary_map x φ f.1).trans (funext fun τ => by
      rw [show koszulBoundary x M f.1 = 0 from f.2.2, Pi.zero_apply, map_zero, Pi.zero_apply])⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add φ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => map_smul φ _ _)

theorem map_mem_koszulBoundaries (φ : M →ₗ[A] N) {i : ℕ} {f : Finset ι → M}
    (hf : f ∈ koszulBoundaries x M i) : (fun τ => φ (f τ)) ∈ koszulBoundaries x N i := by
  obtain ⟨g, hg, rfl⟩ := hf
  exact ⟨fun τ => φ (g τ), fun τ hτ => by dsimp only; rw [hg τ hτ, map_zero],
    koszulBoundary_map x φ g⟩

/-- Isomorphic modules have isomorphic Koszul homology. -/
def koszulHomologyCongr (e : M ≃ₗ[A] N) (i : ℕ) : koszulHomology x M i ≃ₗ[A] koszulHomology x N i :=
  Submodule.Quotient.equiv _ _
    (LinearEquiv.ofLinearMap (koszulCyclesMap x e.toLinearMap i)
      (koszulCyclesMap x e.symm.toLinearMap i)
      (LinearMap.ext fun _ => Subtype.ext (funext fun _ => e.apply_symm_apply _))
      (LinearMap.ext fun _ => Subtype.ext (funext fun _ => e.symm_apply_apply _))) (by
    apply le_antisymm
    · rintro _ ⟨f, hf, rfl⟩
      exact map_mem_koszulBoundaries x e.toLinearMap hf
    · intro f hf
      refine ⟨koszulCyclesMap x e.symm.toLinearMap i f,
        map_mem_koszulBoundaries x e.symm.toLinearMap hf,
        Subtype.ext (funext fun _ => e.apply_symm_apply _)⟩)

/-- **The Koszul homology of `M / θ M`**: if `θ` is in the ideal of the `x_v` and regular on `M`,
and the Koszul homology of `M` vanishes in degree `i + 1`, the Koszul homology of `M / θ M` in
degree `i + 1` is isomorphic to that of `M` in degree `i`. -/
theorem nonempty_koszulHomology_quotSMulTop_equiv {a : A} (ha : a ∈ Ideal.span (Set.range x))
    (hreg : IsSMulRegular M a) {i : ℕ} (h : Subsingleton (koszulHomology x M (i + 1))) :
    Nonempty (koszulHomology x (QuotSMulTop a M) (i + 1) ≃ₗ[A] koszulHomology x M i) := by
  have hmem : ∀ m : M, m ∈ (a • ⊤ : Submodule A M) ↔ ∃ y, a • y = m := fun m => by
    rw [Submodule.mem_smul_pointwise_iff_exists]
    simp
  let e : M ≃ₗ[A] (a • ⊤ : Submodule A M) := LinearEquiv.ofBijective
    ((LinearMap.lsmul A M a).codRestrict _ fun m => (hmem _).mpr ⟨m, rfl⟩)
    ⟨fun m m' hmm => hreg (congrArg Subtype.val hmm), fun ⟨m, hm⟩ => by
      obtain ⟨y, rfl⟩ := (hmem m).mp hm
      exact ⟨y, rfl⟩⟩
  refine ⟨(koszulConnecting x (N := (a • ⊤ : Submodule A M)) (fun f hf hfN => ?_)
    ((subsingleton_koszulHomology_iff_le x).mp h)).trans (koszulHomologyCongr x e i).symm⟩
  choose g hg using fun τ => (hmem _).mp (hfN τ)
  obtain rfl : a • g = f := funext hg
  refine smul_mem_koszulBoundaries x ha ⟨fun τ hτ => hreg ?_, funext fun τ => hreg ?_⟩
  · dsimp only
    rw [smul_zero]
    exact hf.1 τ hτ
  · dsimp only
    rw [Pi.zero_apply, smul_zero, ← Pi.smul_apply, ← map_smul]
    exact congrFun hf.2 τ

/-- **The Koszul homology of `M / (θ_1, …, θ_r) M`** for a weakly regular sequence `θ_1, …, θ_r` on
`M` in the ideal of the `x_v`, if the Koszul homology of `M` vanishes in the degrees above `i`. -/
theorem nonempty_koszulHomology_quotient_equiv {rs : List A}
    (hrs : ∀ r ∈ rs, r ∈ Ideal.span (Set.range x)) (h : IsWeaklyRegular M rs) {i : ℕ}
    (hi : ∀ j, i < j → Subsingleton (koszulHomology x M j)) :
    Nonempty (koszulHomology x (M ⧸ (Ideal.ofList rs • ⊤ : Submodule A M)) (i + rs.length) ≃ₗ[A]
      koszulHomology x M i) := by
  induction rs generalizing M i with
  | nil =>
    refine ⟨koszulHomologyCongr x (Submodule.quotEquivOfEqBot _ ?_) i⟩
    rw [Ideal.ofList_nil, Submodule.bot_smul]
  | cons r rs ih =>
    obtain ⟨hr, hreg⟩ := (isWeaklyRegular_cons_iff M r rs).mp h
    have hr' := hrs r List.mem_cons_self
    obtain ⟨e₁⟩ := nonempty_koszulHomology_quotSMulTop_equiv x hr' hr (hi (i + 1) (by omega))
    obtain ⟨e₂⟩ := ih (fun a ha => hrs a (List.mem_cons_of_mem r ha)) hreg (i := i + 1)
      fun j hj => by
        obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        obtain ⟨e⟩ := nonempty_koszulHomology_quotSMulTop_equiv x hr' hr (hi (j + 1) (by omega))
        have := hi j (by omega)
        exact e.toEquiv.subsingleton
    rw [List.length_cons, show i + (rs.length + 1) = i + 1 + rs.length by omega]
    exact ⟨((koszulHomologyCongr x
      (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M r rs) _).trans e₂).trans e₁⟩

variable (M) in
/-- **The Koszul homology in the top degree** is the submodule of the elements that all `x_v`
annihilate. -/
def koszulHomologyTopEquiv : koszulHomology x M (Fintype.card ι) ≃ₗ[A]
    Submodule.torsionBySet A M (Set.range x) :=
  (Submodule.quotEquivOfEqBot _ (by
    refine eq_bot_iff.mpr ?_
    rintro ⟨f, hf⟩ ⟨g, hg, hgf⟩
    have : g = 0 := funext fun τ => hg τ (by have := card_le_univ τ; omega)
    refine Subtype.ext (hgf.symm.trans ?_)
    rw [this, map_zero]
    rfl)).trans
  { toFun := fun f => ⟨f.1 univ, by
      rw [Submodule.mem_torsionBySet_iff]
      rintro ⟨_, v, rfl⟩
      have h1 := congrFun (show koszulBoundary x M f.1 = 0 from f.2.2) (univ.erase v)
      have h2 : (univ.erase v)ᶜ = {v} := by
        ext w
        simp
      rw [koszulBoundary_apply, h2, sum_singleton, insert_erase (mem_univ v), Pi.zero_apply,
        mul_smul] at h1
      have h3 := congrArg (sgn A univ v • ·) h1
      simpa only [smul_smul, ← mul_assoc, sgn_sq, one_mul, smul_zero] using h3⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    invFun := fun m => ⟨fun τ => if τ = univ then m.1 else 0,
      fun τ hτ => ite_eq_right fun h : τ = univ => hτ (h ▸ card_univ), by
      refine LinearMap.mem_ker.mpr (funext fun τ => ?_)
      rw [koszulBoundary_apply]
      refine sum_eq_zero fun v _ => ?_
      split_ifs
      · rw [mul_smul, (Submodule.mem_torsionBySet_iff _ _).mp m.2 ⟨x v, v, rfl⟩, smul_zero]
      · rw [smul_zero]⟩
    left_inv := fun f => Subtype.ext (funext fun τ => by
      dsimp only
      split_ifs with h
      · rw [h]
      · exact (f.2.1 τ fun hc => h (card_eq_iff_eq_univ τ |>.mp hc)).symm)
    right_inv := fun m => Subtype.ext (ite_eq_left rfl) }

end Koszul

/-! ### The socle of an artinian reduction of a face ring -/

section Socle

variable {ι : Type w} [Fintype ι] {k : Type u} [Field k] {K : PreAbstractSimplicialComplex ι}
  {d r : ℕ}

variable (K) in
/-- The socle of the face ring modulo linear forms: the elements that all vertices annihilate. -/
def paramSocle (Θ : Matrix (Fin r) ι k) : Submodule k (ParamQuotient K Θ) where
  carrier := {y | ∀ v, paramQuotientMk K Θ (stanleyReisnerVar k K.faceIdeal v) * y = 0}
  zero_mem' := fun _ => mul_zero _
  add_mem' := fun ha hb v => by rw [mul_add, ha v, hb v, add_zero]
  smul_mem' := fun a y hy v => by rw [mul_smul_comm, hy v, smul_zero]

theorem algebraMap_toMvPolynomial (Θ : Matrix (Fin r) ι k) (i : Fin r) :
    algebraMap (MvPolynomial ι k) (K.StanleyReisnerRing k) (Θ.toMvPolynomial i) =
      paramMap K Θ (X i) := by
  rw [paramMap_apply, aeval_X, stanleyReisnerMk_def]
  rfl

omit [Fintype ι] in
theorem stanleyReisnerVar_mul (v : ι) (y : K.StanleyReisnerRing k) :
    stanleyReisnerVar k K.faceIdeal v * y = (X v : MvPolynomial ι k) • y := by
  rw [← stanleyReisnerMk_X, stanleyReisnerMk_def]
  exact (Algebra.smul_def (X v : MvPolynomial ι k) y).symm

/-- The ideal of the face ring generated by linear forms, as a module over the polynomial ring. -/
theorem mem_ofList_formList_smul_top {Θ : Matrix (Fin r) ι k} {y : K.StanleyReisnerRing k} :
    y ∈ (Ideal.ofList (formList Θ) • ⊤ : Submodule (MvPolynomial ι k) (K.StanleyReisnerRing k)) ↔
      y ∈ paramIdeal K Θ := by
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.map_ofList]
  have : Ideal.ofList ((formList Θ).map (algebraMap (MvPolynomial ι k) (K.StanleyReisnerRing k))) =
      paramIdeal K Θ := by
    rw [Ideal.ofList, paramIdeal]
    congr 1
    ext z
    simp only [formList, List.map_map, List.mem_map, List.mem_finRange, true_and, Set.mem_ofPred_eq,
      Set.mem_range, Function.comp_apply, algebraMap_toMvPolynomial]
  rw [this]

/-- The quotient of the face ring by linear forms, as a module over the polynomial ring and as a
ring. -/
def paramQuotientEquiv (K : PreAbstractSimplicialComplex ι) (Θ : Matrix (Fin r) ι k) :
    (K.StanleyReisnerRing k ⧸ (Ideal.ofList (formList Θ) • ⊤ :
      Submodule (MvPolynomial ι k) (K.StanleyReisnerRing k))) ≃ₗ[k] ParamQuotient K Θ :=
  (Submodule.Quotient.restrictScalarsEquiv k _).symm.trans
    ((Submodule.quotEquivOfEq _ ((paramIdeal K Θ).restrictScalars k)
      (Submodule.ext fun _ => mem_ofList_formList_smul_top)).trans
        (Submodule.Quotient.restrictScalarsEquiv k (paramIdeal K Θ)))

theorem paramQuotientEquiv_mk (Θ : Matrix (Fin r) ι k) (y : K.StanleyReisnerRing k) :
    paramQuotientEquiv K Θ (Submodule.Quotient.mk y) = paramQuotientMk K Θ y := rfl

theorem finrank_paramSocle (Θ : Matrix (Fin r) ι k) :
    Module.finrank k (paramSocle K Θ) =
      Module.finrank k (Submodule.torsionBySet (MvPolynomial ι k) (K.StanleyReisnerRing k ⧸
        (Ideal.ofList (formList Θ) • ⊤ : Submodule (MvPolynomial ι k) (K.StanleyReisnerRing k)))
          (Set.range X)) := by
  have h : paramSocle K Θ = ((Submodule.torsionBySet (MvPolynomial ι k) (K.StanleyReisnerRing k ⧸
      (Ideal.ofList (formList Θ) • ⊤ : Submodule (MvPolynomial ι k) (K.StanleyReisnerRing k)))
        (Set.range X)).restrictScalars k).map (paramQuotientEquiv K Θ).toLinearMap := by
    ext y
    obtain ⟨y, rfl⟩ := (paramQuotientEquiv K Θ).surjective y
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have h1 : ∀ v, paramQuotientMk K Θ (stanleyReisnerVar k K.faceIdeal v) *
        paramQuotientEquiv K Θ (Submodule.Quotient.mk y) =
          paramQuotientEquiv K Θ ((X v : MvPolynomial ι k) • Submodule.Quotient.mk y) := fun v => by
      rw [paramQuotientEquiv_mk, ← map_mul, ← Submodule.Quotient.mk_smul, paramQuotientEquiv_mk,
        stanleyReisnerVar_mul]
    constructor
    · intro hy
      refine ⟨_, (Submodule.mem_torsionBySet_iff _ _).mpr ?_, rfl⟩
      rintro ⟨_, v, rfl⟩
      exact (paramQuotientEquiv K Θ).map_eq_zero_iff.mp ((h1 v).symm.trans (hy v))
    · rintro ⟨z, hz, hzy⟩ v
      obtain rfl := (paramQuotientEquiv K Θ).injective hzy
      refine (h1 v).trans ((paramQuotientEquiv K Θ).map_eq_zero_iff.mpr ?_)
      exact (Submodule.mem_torsionBySet_iff _ _).mp hz ⟨_, v, rfl⟩
  rw [h]
  exact LinearEquiv.finrank_map_eq _ _

variable [LinearOrder ι]

/-- **The type and the socle.** Let `K` be a pure complex of dimension `d` that is Cohen–Macaulay
over the field `k`, and `Θ` a linear system of parameters of the face ring: the restrictions of the
`d + 1` linear forms to each face span the linear forms on the face. The dimension of the socle of
`k[K]/(Θ)` is the last Betti number `dim Tor_{n-d-1}(k[K], k)`. -/
theorem finrank_socle_paramQuotient (h : IsCohenMacaulay k K) (hpure : K.IsPure d) (hne : K ≠ ⊥)
    {Θ : Matrix (Fin (d + 1)) ι k} (hΘ : ∀ σ ∈ K, SpansFace Θ σ) :
    Module.finrank k (paramSocle K Θ) =
      Module.finrank k (koszulHomology (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k)
        (Fintype.card ι - (d + 1))) := by
  have hreg : IsWeaklyRegular (K.StanleyReisnerRing k) (formList Θ) := by
    rw [← isWeaklyRegular_map_algebraMap_iff (K.StanleyReisnerRing k)]
    convert isWeaklyRegular_paramMap_of_spansFace h hpure hne hΘ using 1
    rw [formList, List.map_map]
    exact List.map_congr_left fun i _ => algebraMap_toMvPolynomial Θ i
  have hac : ∀ σ ∈ augFaces K, ∀ j, j + σ.card < d + 1 →
      Acyc k (Leray.link (augFaces K) σ) j := fun σ hσ j hj => by
    rw [← augFaces_link hσ]
    exact isAcyclicBelow_iff.mp ((isCohenMacaulay_iff_of_isPure hpure hne).mp h σ hσ) j (by omega)
  obtain ⟨σ, -, hσ⟩ := exists_mem_augFaces_card_eq hpure hne
  have hn : d + 1 ≤ Fintype.card ι := hσ ▸ card_le_univ σ
  have hmem : ∀ p ∈ formList Θ, p ∈ Ideal.span (Set.range (X : ι → MvPolynomial ι k)) := by
    intro p hp
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
    refine Submodule.sum_mem _ fun v _ => ?_
    rw [← C_mul_X_eq_monomial]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩)
  obtain ⟨e⟩ := nonempty_koszulHomology_quotient_equiv (X : ι → MvPolynomial ι k) hmem hreg
    fun j hj => subsingleton_koszulHomology_of_lt hac hj
  rw [length_formList, Nat.sub_add_cancel hn] at e
  rw [finrank_paramSocle]
  exact (((koszulHomologyTopEquiv X _).symm.trans e).restrictScalars k).finrank_eq

/-- **Gorenstein face rings and the socle.** Let `K` be a pure complex of dimension `d` that is
Cohen–Macaulay over `k`, and `Θ` a linear system of parameters. The face ring is Gorenstein if and
only if the socle of the finite-dimensional algebra `k[K]/(Θ)` has dimension one. -/
theorem faceRingIsGorenstein_iff_finrank_socle (h : IsCohenMacaulay k K) (hpure : K.IsPure d)
    (hne : K ≠ ⊥) {Θ : Matrix (Fin (d + 1)) ι k} (hΘ : ∀ σ ∈ K, SpansFace Θ σ) :
    FaceRingIsGorenstein k K ↔ Module.finrank k (paramSocle K Θ) = 1 := by
  obtain ⟨σ, -, hσ⟩ := exists_mem_augFaces_card_eq hpure hne
  have hn : d + 1 ≤ Fintype.card ι := hσ ▸ card_le_univ σ
  rw [finrank_socle_paramQuotient h hpure hne hΘ, finrank_koszulHomology_eq_sum_avoidRank k K hn]
  refine faceRingIsGorenstein_iff_sum hn (fun τ hτ => ?_) fun τ hτ j hj => ?_
  · rcases hτ with rfl | hτ
    · exact Nat.zero_le _
    · exact hpure.card_le hτ
  · rw [← augFaces_link hτ]
    exact isAcyclicBelow_iff.mp ((isCohenMacaulay_iff_of_isPure hpure hne).mp h τ hτ) j (by omega)

end Socle

end TopComb.FaceRingLocalCohomology
