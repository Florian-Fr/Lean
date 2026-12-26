module

public import TopComb.Cech.ManifoldSingularIso
public import TopComb.FramedManifolds.Index
public import TopComb.InvolutionInfiniteOrder.CechSingularProducts
public import TopComb.InvolutionInfiniteOrder.CoefficientMaps
public import TopComb.TransformationGroups.InvolutionOrder.OddPairing

@[expose] public section

/-!
# The connecting homomorphisms of closed and of open coverings

Let `K ⊆ L` be fields. The comparison map from Čech to singular cohomology and the extension of the
coefficients give homomorphisms `Ȟⁿ(X; K) → Hⁿ(X; L)` that are natural and respect cup products
(`TopComb.InvolutionInfiniteOrder.compare`).

Let `S` be a compact manifold that is the union of two closed sets `A` and `B` and of two open sets
`U ⊇ A` and `V ⊇ B`, and let `ev` and `ev'` be injective linear functionals on `Ȟ^{q+1}(S; K)` and
`H^{q+1}(S; L)`. Then there is a constant `c ≠ 0` with `ev'(δ(z)) = c ev(δ(z|_{A ∩ B}))` for all
`z ∈ Ȟ^q(U ∩ V; K)`, where `δ` are the connecting homomorphisms of the two coverings
(`TopComb.InvolutionInfiniteOrder.exists_openConnecting_compare`). The proof compares the kernels of
the two functionals, which are the sums of the images of the classes of the two sets.
-/

noncomputable section

open CategoryTheory Limits Module Set Topology TauCeti
open TopComb.TopObstruction TopComb.FramedManifolds TopComb.Cech

namespace TopComb.InvolutionInfiniteOrder

section Compare

variable (K L : Type) [Field K] [Field L] [Algebra K L] {X Y : Type} [TopologicalSpace X]
  [TopologicalSpace Y] {n : ℕ}

/-- The comparison map `Ȟⁿ(X; K) → Hⁿ(X; K)`. -/
def toSingular (X : Type) [TopologicalSpace X] (n : ℕ) :
    FieldCohomology K n X →ₗ[K] AbsH K X n :=
  (cechToSingular (TopCat.of X) K (ModuleCat.of K K) n).hom

/-- **The homomorphism `Ȟⁿ(X; K) → Hⁿ(X; L)`** of an extension `L` of the field `K`. -/
def compare (X : Type) [TopologicalSpace X] (n : ℕ) : FieldCohomology K n X →+ AbsH L X n :=
  (coeffMap (algebraMap K L : K →+ L) X n).comp (toSingular K X n).toAddMonoidHom

variable {K}

theorem toSingular_pullClass (f : C(X, Y)) (x : FieldCohomology K n Y) :
    toSingular K X n (pullClass K n f x) = absPull f n (toSingular K Y n x) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (cechMap_comp_cechToSingular K
    (ModuleCat.of K K) n (X := TopCat.of X) (Y := TopCat.of Y) (TopCat.ofHom f))) x

theorem compare_pullClass (f : C(X, Y)) (x : FieldCohomology K n Y) :
    compare K L X n (pullClass K n f x) = absPull f n (compare K L Y n x) :=
  (congrArg _ (toSingular_pullClass f x)).trans (coeffMap_absPull _ f _)

theorem compare_smul (r : K) (x : FieldCohomology K n X) :
    compare K L X n (r • x) = algebraMap K L r • compare K L X n x :=
  (congrArg _ (map_smul (toSingular K X n) r x)).trans (coeffMap_smul (algebraMap K L) r _)

/-- Products of classes of positive degrees. -/
theorem compare_cup {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0) (h : p + q = n)
    (x : FieldCohomology K p X) (y : FieldCohomology K q X) :
    compare K L X n (cup (G := PUnit.{1}) (M₁ := ModuleCat.of K K) (M₂ := ModuleCat.of K K)
      (M₃ := ModuleCat.of K K) (LinearMap.mul K K) (empty_subset (∅ ∪ ∅)) h x y) =
      cohomologyCup h (compare K L X p x) (compare K L X q y) :=
  (congrArg _ (cechToSingular_cup (X := TopCat.of X) hp hq h (empty_subset _) x y)).trans
    (coeffMap_cup (algebraMap K L) h _ _)

/-- A linear retraction of `L` onto `K`. -/
theorem exists_retraction (K L : Type) [Field K] [Field L] [Algebra K L] :
    ∃ π : L →ₗ[K] K, ∀ r, π (algebraMap K L r) = r := by
  obtain ⟨π, hπ⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap K L).injective)
  exact ⟨π, LinearMap.congr_fun hπ⟩

end Compare

section Connecting

variable (K : Type) [Field K] {S : Type} [TopologicalSpace S]

/-- The connecting homomorphism `H^q(U ∩ V; K) → H^{q+1}(S; K)` of a covering of `S` by two open
sets, in singular cohomology. -/
def openConnecting {U V : Set S} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (q : ℕ) :
    AbsH K ↥(U ∩ V) q →ₗ[K] AbsH K S (q + 1) :=
  (TopCat.singularCohomologyMayerVietorisδ (X := TopCat.of S) (ModuleCat.of K K) K
    (ModuleCat.of K K) hU hV hUV q (q + 1) rfl).hom

/-- The connecting homomorphism `Ȟ^q(A ∩ B; K) → Ȟ^{q+1}(S; K)` of a covering of `S` by two closed
sets, in Čech cohomology. -/
def closedConnecting [T2Space S] [ParacompactSpace S] {A B : Set S} (hA : IsClosed A)
    (hB : IsClosed B) (hAB : A ∪ B = univ) (q : ℕ) :
    FieldCohomology K q ↥(A ∩ B) →ₗ[K] FieldCohomology K (q + 1) S :=
  (mvConnecting isClosed_empty hA hB hAB (ModuleCat.of K K) q).hom

/-- The restriction of singular classes to a subset. -/
abbrev absRestrict (n : ℕ) {A B : Set S} (h : A ⊆ B) : AbsH K B n →ₗ[K] AbsH K A n :=
  absPull (ContinuousMap.inclusion h) n

variable {K} {q : ℕ}

/-- The components of an element of a biproduct. -/
theorem biprod_apply {M N : ModuleCat.{0} K} (u : M) (v : N) :
    (biprod.fst : M ⊞ N ⟶ M).hom ((biprod.inl : M ⟶ M ⊞ N).hom u +
      (biprod.inr : N ⟶ M ⊞ N).hom v) = u ∧
    (biprod.snd : M ⊞ N ⟶ N).hom ((biprod.inl : M ⟶ M ⊞ N).hom u +
      (biprod.inr : N ⟶ M ⊞ N).hom v) = v := by
  have h₁ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (biprod.inl_fst (X := M) (Y := N))) u
  have h₂ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (biprod.inr_fst (X := M) (Y := N))) v
  have h₃ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (biprod.inl_snd (X := M) (Y := N))) u
  have h₄ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (biprod.inr_snd (X := M) (Y := N))) v
  constructor
  · rw [map_add]
    exact (congrArg₂ (· + ·) h₁ h₂).trans (add_zero u)
  · rw [map_add]
    exact (congrArg₂ (· + ·) h₃ h₄).trans (zero_add v)

/-- **Exactness** for two open sets. -/
theorem openConnecting_eq_zero_iff {U V : Set S} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ) (z : AbsH K ↥(U ∩ V) q) :
    openConnecting K hU hV hUV q z = 0 ↔ ∃ (u : AbsH K U q) (v : AbsH K V q),
      z = absRestrict K q inter_subset_left u - absRestrict K q inter_subset_right v := by
  let X := TopCat.of S
  let R := ModuleCat.of K K
  have hf (w) : (TopCat.singularCohomologyMayerVietorisFromBiprod (X := X) R K R U V q).hom w =
      absRestrict K q inter_subset_left ((biprod.fst : _ ⟶
        (TopCat.of U).singularCohomology R K R q).hom w) -
      absRestrict K q inter_subset_right ((biprod.snd : _ ⟶
        (TopCat.of V).singularCohomology R K R q).hom w) := by
    have e : TopCat.singularCohomologyMayerVietorisFromBiprod (X := X) R K R U V q =
        biprod.fst ≫ TopCat.singularCohomologyMap
          (TopCat.ofHom (ContinuousMap.inclusion inter_subset_left)) q -
        biprod.snd ≫ TopCat.singularCohomologyMap
          (TopCat.ofHom (ContinuousMap.inclusion inter_subset_right)) q := by
      refine biprod.hom_ext' _ _ ?_ ?_
      · simp
      · simp
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) w
  constructor
  · intro hz
    obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).1
      (TopCat.singularCohomologyMayerVietoris_exact₃ (X := X) R K R hU hV hUV q (q + 1) rfl) z hz
    exact ⟨_, _, hw.symm.trans (hf w)⟩
  · rintro ⟨u, v, rfl⟩
    let w := (biprod.inl : (TopCat.of U).singularCohomology R K R q ⟶ _ ⊞
      (TopCat.of V).singularCohomology R K R q).hom u + (biprod.inr : _ ⟶
        (TopCat.of U).singularCohomology R K R q ⊞ _).hom v
    have h1 := hf w
    have e1 : (biprod.fst : _ ⟶ (TopCat.of U).singularCohomology R K R q).hom w = u := by
      exact (biprod_apply u v).1
    have e2 : (biprod.snd : _ ⟶ (TopCat.of V).singularCohomology R K R q).hom w = v := by
      exact (biprod_apply u v).2
    rw [e1, e2] at h1
    rw [← h1]
    exact ConcreteCategory.congr_hom
      (TopCat.singularCohomologyMayerVietorisFromBiprod_δ (X := X) R K R hU hV hUV q (q + 1) rfl) w

/-- **Exactness** for two closed sets. -/
theorem closedConnecting_eq_zero_iff [T2Space S] [ParacompactSpace S] {A B : Set S}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = univ) (z : FieldCohomology K q ↥(A ∩ B)) :
    closedConnecting K hA hB hAB q z = 0 ↔
      ∃ (u : FieldCohomology K q A) (v : FieldCohomology K q B),
        z = fieldRestrict K q inter_subset_left u - fieldRestrict K q inter_subset_right v := by
  refine (exact_mvFromProd_mvConnecting isClosed_empty hA hB hAB (ModuleCat.of K K) q z).trans ?_
  constructor
  · rintro ⟨⟨u, v⟩, rfl⟩
    exact ⟨u, v, (sub_eq_add_neg _ _).symm⟩
  · rintro ⟨u, v, rfl⟩
    exact ⟨⟨u, v⟩, (sub_eq_add_neg _ _).symm⟩

/-- Naturality for smaller open sets. -/
theorem openConnecting_restrict {U V U' V' : Set S} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ) (hU' : IsOpen U') (hV' : IsOpen V') (hUV' : U' ∪ V' = univ)
    (h₁ : U' ⊆ U) (h₂ : V' ⊆ V) (z : AbsH K ↥(U ∩ V) q) :
    openConnecting K hU' hV' hUV' q (absRestrict K q (inter_subset_inter h₁ h₂) z) =
      openConnecting K hU hV hUV q z := by
  have h := TopCat.singularCohomologyMayerVietorisδ_naturality (X := TopCat.of S)
    (Y := TopCat.of S) (ModuleCat.of K K) K (ModuleCat.of K K) hU' hV' hUV' hU hV hUV
    (𝟙 (TopCat.of S)) h₁ h₂ q (q + 1) rfl
  have h1 := ConcreteCategory.congr_hom h z
  refine Eq.trans ?_ (h1.symm.trans (absPull_id (q + 1) (openConnecting K hU hV hUV q z)))
  rfl

/-- Naturality for smaller closed sets. -/
theorem closedConnecting_restrict [T2Space S] [ParacompactSpace S] {A B A' B' : Set S}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = univ) (hA' : IsClosed A')
    (hB' : IsClosed B') (hAB' : A' ∪ B' = univ) (h₁ : A' ⊆ A) (h₂ : B' ⊆ B)
    (z : FieldCohomology K q ↥(A ∩ B)) :
    closedConnecting K hA' hB' hAB' q (fieldRestrict K q (inter_subset_inter h₁ h₂) z) =
      closedConnecting K hA hB hAB q z := by
  have h := mvConnecting_naturality (A := (∅ : Set S)) (A' := (∅ : Set S)) isClosed_empty
    hA hB isClosed_empty hA' hB' (ModuleCat.of K K) q (f := id) continuous_id
    (empty_subset _) hAB hAB' h₁ h₂
  have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) z
  exact h1.symm.trans (pullClass_eq_self (f := .id S) (fun _ => rfl) _)

end Connecting

section Functionals

variable {K L : Type} [Field K] [Field L] [Algebra K L] {S : Type} [TopologicalSpace S] {q : ℕ}

theorem compare_fieldRestrict {A B : Set S} (h : A ⊆ B) (x : FieldCohomology K q B) :
    compare K L A q (fieldRestrict K q h x) = absRestrict L q h (compare K L B q x) :=
  compare_pullClass L (ContinuousMap.inclusion h) x

variable [T2Space S] [CompactSpace S] {A B U V : Set S} (hA : IsClosed A) (hB : IsClosed B)
  (hAB : A ∪ B = univ) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (hAU : A ⊆ U)
  (hBV : B ⊆ V)

include hAU hBV in
/-- A class that is mapped to zero by the connecting homomorphism of `(A, B)` is mapped to zero by
the connecting homomorphism of `(U, V)`. -/
theorem openConnecting_compare_eq_zero {z : FieldCohomology K q ↥(U ∩ V)}
    (hz : closedConnecting K hA hB hAB q (fieldRestrict K q (inter_subset_inter hAU hBV) z) = 0) :
    openConnecting L hU hV hUV q (compare K L ↥(U ∩ V) q z) = 0 := by
  obtain ⟨U', hU', hAU', hU'U⟩ := normal_exists_closure_subset hA hU hAU
  obtain ⟨V', hV', hBV', hV'V⟩ := normal_exists_closure_subset hB hV hBV
  have h1 : U' ∪ V' = univ := univ_subset_iff.1 (hAB ▸ union_subset_union hAU' hBV')
  have h2 : closure U' ∪ closure V' = univ :=
    univ_subset_iff.1 (h1 ▸ union_subset_union subset_closure subset_closure)
  have h3 : fieldRestrict K q (inter_subset_inter hAU hBV) z =
      fieldRestrict K q (inter_subset_inter (hAU'.trans subset_closure)
        (hBV'.trans subset_closure)) (fieldRestrict K q (inter_subset_inter hU'U hV'V) z) :=
    (pullClass_pullClass (fun _ => rfl) z).symm
  rw [h3, closedConnecting_restrict isClosed_closure isClosed_closure h2 hA hB hAB
    (hAU'.trans subset_closure) (hBV'.trans subset_closure),
    closedConnecting_eq_zero_iff] at hz
  obtain ⟨u, v, huv⟩ := hz
  have hU'' := subset_closure.trans hU'U
  have hV'' := subset_closure.trans hV'V
  rw [← openConnecting_restrict hU hV hUV hU' hV' h1 hU'' hV'', ← compare_fieldRestrict,
    openConnecting_eq_zero_iff]
  refine ⟨compare K L U' q (fieldRestrict K q subset_closure u),
    compare K L V' q (fieldRestrict K q subset_closure v), ?_⟩
  rw [← compare_fieldRestrict, ← compare_fieldRestrict, ← map_sub]
  refine congrArg _ ?_
  have h4 := congrArg (fieldRestrict K q (inter_subset_inter (subset_closure (s := U'))
    (subset_closure (s := V')))) huv
  refine Eq.trans (pullClass_pullClass (fun _ => rfl) z).symm (h4.trans ?_)
  rw [map_sub]
  exact congrArg₂ (· - ·)
    ((pullClass_pullClass (h := ⟨fun x => ⟨x.1, subset_closure x.2.1⟩, by fun_prop⟩)
      (fun _ => rfl) u).trans (pullClass_pullClass (fun _ => rfl) u).symm)
    ((pullClass_pullClass (h := ⟨fun x => ⟨x.1, subset_closure x.2.2⟩, by fun_prop⟩)
      (fun _ => rfl) v).trans (pullClass_pullClass (fun _ => rfl) v).symm)

include hAU hBV in
/-- A class that is mapped to zero by the connecting homomorphism of `(U, V)` is mapped to zero by
the connecting homomorphism of `(A, B)`, if Čech and singular cohomology agree on `U`, `V` and
`U ∩ V`. -/
theorem closedConnecting_eq_zero_of_compare (h₁ : Function.Surjective (toSingular K U q))
    (h₂ : Function.Surjective (toSingular K V q))
    (h₁₂ : Function.Injective (toSingular K ↥(U ∩ V) q)) {z : FieldCohomology K q ↥(U ∩ V)}
    (hz : openConnecting L hU hV hUV q (compare K L ↥(U ∩ V) q z) = 0) :
    closedConnecting K hA hB hAB q (fieldRestrict K q (inter_subset_inter hAU hBV) z) = 0 := by
  obtain ⟨π, hπ⟩ := exists_retraction K L
  obtain ⟨u, v, huv⟩ := (openConnecting_eq_zero_iff hU hV hUV _).1 hz
  obtain ⟨u', hu'⟩ := h₁ (coeffMap (π : L →+ K) U q u)
  obtain ⟨v', hv'⟩ := h₂ (coeffMap (π : L →+ K) V q v)
  have h3 : z = fieldRestrict K q inter_subset_left u' -
      fieldRestrict K q inter_subset_right v' := by
    refine h₁₂ ?_
    refine (coeffMap_coeffMap (algebraMap K L : K →+ L) (π : L →+ K) hπ _).symm.trans
      ((congrArg (coeffMap (π : L →+ K) ↥(U ∩ V) q) huv).trans ?_)
    rw [map_sub, map_sub, coeffMap_absPull, coeffMap_absPull, ← hu', ← hv']
    exact congrArg₂ (· - ·) (toSingular_pullClass (ContinuousMap.inclusion inter_subset_left)
      u').symm (toSingular_pullClass (ContinuousMap.inclusion inter_subset_right) v').symm
  rw [closedConnecting_eq_zero_iff, h3, map_sub]
  exact ⟨fieldRestrict K q hAU u', fieldRestrict K q hBV v', congrArg₂ (· - ·)
    ((pullClass_pullClass (h := ⟨fun x => ⟨x.1, hAU x.2.1⟩, by fun_prop⟩)
      (fun _ => rfl) u').trans (pullClass_pullClass (fun _ => rfl) u').symm)
    ((pullClass_pullClass (h := ⟨fun x => ⟨x.1, hBV x.2.2⟩, by fun_prop⟩)
      (fun _ => rfl) v').trans (pullClass_pullClass (fun _ => rfl) v').symm)⟩

include hAU hBV in
/-- **The connecting homomorphisms of closed and of open coverings**: for injective linear
functionals `ev` on `Ȟ^{q+1}(S; K)` and `ev'` on `H^{q+1}(S; L)` there is a constant `c ≠ 0` such
that `ev'(δ(z)) = c ev(δ(z|_{A ∩ B}))` for all `z ∈ Ȟ^q(U ∩ V; K)`. -/
theorem exists_openConnecting_compare (h₁ : Function.Surjective (toSingular K U q))
    (h₂ : Function.Surjective (toSingular K V q))
    (h₁₂ : Function.Injective (toSingular K ↥(U ∩ V) q))
    {ev : FieldCohomology K (q + 1) S →ₗ[K] K} (hev : Function.Injective ev)
    {ev' : AbsH L S (q + 1) →ₗ[L] L} (hev' : Function.Injective ev') :
    ∃ c : L, c ≠ 0 ∧ ∀ z : FieldCohomology K q ↥(U ∩ V),
      ev' (openConnecting L hU hV hUV q (compare K L ↥(U ∩ V) q z)) =
        c * algebraMap K L (ev (closedConnecting K hA hB hAB q
          (fieldRestrict K q (inter_subset_inter hAU hBV) z))) := by
  let α : FieldCohomology K q ↥(U ∩ V) →ₗ[K] K :=
    ev ∘ₗ closedConnecting K hA hB hAB q ∘ₗ fieldRestrict K q (inter_subset_inter hAU hBV)
  let β : FieldCohomology K q ↥(U ∩ V) →+ L :=
    (ev' ∘ₗ openConnecting L hU hV hUV q).toAddMonoidHom.comp (compare K L ↥(U ∩ V) q)
  have hβ (r : K) (z) : β (r • z) = algebraMap K L r * β z := by
    refine (congrArg (ev' ∘ₗ openConnecting L hU hV hUV q) (compare_smul L r z)).trans ?_
    exact map_smul (ev' ∘ₗ openConnecting L hU hV hUV q) _ _
  have hαβ (z) (hz : α z = 0) : β z = 0 := by
    refine (congrArg ev' (openConnecting_compare_eq_zero hA hB hAB hU hV hUV hAU hBV
      (hev (hz.trans (map_zero ev).symm)))).trans (map_zero ev')
  have hβα (z) (hz : β z = 0) : α z = 0 := by
    refine (congrArg ev (closedConnecting_eq_zero_of_compare hA hB hAB hU hV hUV hAU hBV
      h₁ h₂ h₁₂ (hev' (hz.trans (map_zero ev').symm)))).trans (map_zero ev)
  change ∃ c : L, c ≠ 0 ∧ ∀ z, β z = c * algebraMap K L (α z)
  by_cases h0 : ∀ z, α z = 0
  · exact ⟨1, one_ne_zero, fun z => by rw [hαβ z (h0 z), h0 z, map_zero, mul_zero]⟩
  · push Not at h0
    obtain ⟨z₀, hz₀⟩ := h0
    refine ⟨β ((α z₀)⁻¹ • z₀), fun h => hz₀ (hβα z₀ ?_), fun z => ?_⟩
    · rw [hβ] at h
      exact (mul_eq_zero.1 h).resolve_left
        ((map_ne_zero (algebraMap K L)).2 (inv_ne_zero hz₀))
    · have h1 : α (z - α z • (α z₀)⁻¹ • z₀) = 0 := by
        rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ hz₀, mul_one,
          sub_self]
      have h2 := hαβ _ h1
      rw [map_sub, sub_eq_zero, hβ] at h2
      rw [h2, mul_comm]

end Functionals

end TopComb.InvolutionInfiniteOrder
