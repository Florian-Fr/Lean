module

public import TopComb.Cech.NerveMaps.SingularFunctions
public import TopComb.FramedManifolds.Transfer

@[expose] public section

/-!
# Maps of coefficients in singular cohomology

An additive map `φ : R → S` of commutative rings induces a homomorphism
`φ_* : Hⁿ(X; R) → Hⁿ(X; S)` of the singular cohomology groups, by composition of cochains with `φ`
(`TopComb.InvolutionInfiniteOrder.coeffMap`). It is natural in `X` and functorial in `φ`, and it
respects cup products if `φ` is a ring homomorphism.

If `L` is an extension of the field `K` and `Hⁿ(X; K)` has finite dimension, then the image of
`Hⁿ(X; K)` spans the vector space `Hⁿ(X; L)`
(`TopComb.InvolutionInfiniteOrder.span_range_coeffMap`).
-/

noncomputable section

open CategoryTheory Module Set
open TopComb.NerveMaps TopComb.TopObstruction TopComb.FramedManifolds TopComb.AlexanderSpanier

namespace TopComb.InvolutionInfiniteOrder

variable {R S Q : Type} [CommRing R] [CommRing S] [CommRing Q] {X Y : Type} [TopologicalSpace X]
  [TopologicalSpace Y] {n : ℕ}

section Classes

variable {c d : C(ObSimplex (n + 1), X) → R} {x y : AbsH R X n}

theorem _root_.TopComb.NerveMaps.SRepresents.add (h : SRepresents c x) (h' : SRepresents d y) :
    SRepresents (c + d) (x + y) := by
  obtain ⟨hc, rfl⟩ := h
  obtain ⟨hd, rfl⟩ := h'
  exact ⟨by rw [map_add, map_add, hc, hd, add_zero],
    (ResidueTwo.cls_congr (map_add _ _ _) _ _).trans (ResidueTwo.cls_add _ _).symm⟩

theorem scochain_smul (r : R) (c : C(ObSimplex (n + 1), X) → R) :
    scochain (r • c) = r • scochain c :=
  ResidueTwo.ext_values fun σ => by
    rw [values_scochain, ResidueTwo.values_smul, values_scochain]
    rfl

theorem _root_.TopComb.NerveMaps.SRepresents.smul (r : R) (h : SRepresents c x) :
    SRepresents (r • c) (r • x) := by
  obtain ⟨hc, rfl⟩ := h
  exact ⟨by rw [scochain_smul, map_smul, hc, smul_zero],
    (ResidueTwo.cls_congr (scochain_smul r c) _ _).trans (ResidueTwo.cls_smul _ _).symm⟩

theorem _root_.TopComb.NerveMaps.SRepresents.unique (h : SRepresents c x) (h' : SRepresents c y) :
    x = y := by
  obtain ⟨hc, rfl⟩ := h
  obtain ⟨hd, rfl⟩ := h'
  rfl

/-- The coboundary commutes with additive maps of the coefficients. -/
theorem scob_comp (φ : R →+ S) {k : ℕ} (c : C(ObSimplex k, X) → R) :
    scob (φ ∘ c) = φ ∘ scob c := by
  funext σ
  simp only [scob, Function.comp_apply, map_sum, map_zsmul]

theorem scob_zero {k : ℕ} : scob (0 : C(ObSimplex k, X) → R) = 0 := by
  funext σ
  simp [scob]

/-- Cocycles that represent zero represent zero after a map of coefficients. -/
theorem _root_.TopComb.NerveMaps.SRepresents.comp_zero (φ : R →+ S)
    (h : SRepresents c (0 : AbsH R X n)) : SRepresents (φ ∘ c) (0 : AbsH S X n) := by
  rcases n with _ | n
  · obtain ⟨hc, h0⟩ := h
    have h1 := (ResidueTwo.cls_eq_iff hc (by rw [map_zero])).1
      (h0.trans (ResidueTwo.cls_eq_zero (c := (0 : (ResidueTwo.Cochains R (TopCat.of X)).X 0))
        (map_zero _) rfl).symm)
    obtain ⟨y, hy⟩ := h1
    have h2 : c = 0 := by
      refine scochain.injective ?_
      rw [HomologicalComplex.shape _ _ _ (by simp)] at hy
      rw [map_zero, ← sub_zero (scochain c), ← hy]
      rfl
    have h3 : φ ∘ c = 0 := by
      rw [h2]
      exact funext fun _ => map_zero φ
    rw [h3]
    exact .zero
  · obtain ⟨b, hb⟩ := h.eq_zero_iff.1 rfl
    have h1 : scob (φ ∘ c) = 0 := by
      rw [scob_comp, h.scob_eq_zero]
      exact funext fun _ => map_zero φ
    obtain ⟨z, hz⟩ := exists_class_of_scob h1
    rwa [hz.eq_zero_iff.2 ⟨φ ∘ b, by rw [scob_comp, hb]⟩] at hz

end Classes

/-- The class of `φ ∘ c`, for a cocycle `c` that represents the class. -/
theorem exists_comp (φ : R →+ S) (x : AbsH R X n) :
    ∃ y : AbsH S X n, ∀ c, SRepresents c x → SRepresents (φ ∘ c) y := by
  obtain ⟨c, hc⟩ := exists_sRepresents x
  have h1 : scob (φ ∘ c) = 0 := by
    rw [scob_comp, hc.scob_eq_zero]
    exact funext fun _ => map_zero φ
  obtain ⟨y, hy⟩ := exists_class_of_scob h1
  refine ⟨y, fun d hd => ?_⟩
  have h2 : SRepresents (d + (-1 : R) • c) (0 : AbsH R X n) := by
    have h0 : x + (-1 : R) • x = 0 := by rw [neg_one_smul, add_neg_cancel]
    exact h0 ▸ hd.add (hc.smul (-1))
  have h3 := (h2.comp_zero φ).add hy
  rw [zero_add] at h3
  convert h3 using 1
  funext σ
  simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul, map_add,
    map_neg, neg_add_cancel_right]

/-- **The homomorphism `φ_* : Hⁿ(X; R) → Hⁿ(X; S)`** of an additive map `φ : R → S`. -/
def coeffMap (φ : R →+ S) (X : Type) [TopologicalSpace X] (n : ℕ) : AbsH R X n →+ AbsH S X n where
  toFun x := (exists_comp φ x).choose
  map_zero' := ((exists_comp φ (0 : AbsH R X n)).choose_spec 0 .zero).unique
    (SRepresents.comp_zero φ .zero)
  map_add' x y := by
    obtain ⟨c, hc⟩ := exists_sRepresents x
    obtain ⟨d, hd⟩ := exists_sRepresents y
    refine ((exists_comp φ (x + y)).choose_spec _ (hc.add hd)).unique ?_
    convert ((exists_comp φ x).choose_spec _ hc).add ((exists_comp φ y).choose_spec _ hd) using 1
    exact funext fun _ => map_add φ _ _

/-- The homomorphism on cocycles. -/
theorem coeffMap_spec (φ : R →+ S) {c : C(ObSimplex (n + 1), X) → R} {x : AbsH R X n}
    (h : SRepresents c x) : SRepresents (φ ∘ c) (coeffMap φ X n x) :=
  (exists_comp φ x).choose_spec c h

/-- Naturality in the space. -/
theorem coeffMap_absPull (φ : R →+ S) (f : C(X, Y)) (x : AbsH R Y n) :
    coeffMap φ X n (absPull f n x) = absPull f n (coeffMap φ Y n x) := by
  obtain ⟨c, hc⟩ := exists_sRepresents x
  exact (coeffMap_spec φ (hc.map f)).unique ((coeffMap_spec φ hc).map f)

/-- Functoriality in the coefficients: a left inverse. -/
theorem coeffMap_coeffMap (φ : R →+ S) (ψ : S →+ R) (h : ∀ r, ψ (φ r) = r) (x : AbsH R X n) :
    coeffMap ψ X n (coeffMap φ X n x) = x := by
  obtain ⟨c, hc⟩ := exists_sRepresents x
  refine (coeffMap_spec ψ (coeffMap_spec φ hc)).unique ?_
  convert hc using 1
  exact funext fun _ => h _

/-- Multiples of classes. -/
theorem coeffMap_smul (φ : R →+* S) (r : R) (x : AbsH R X n) :
    coeffMap (φ : R →+ S) X n (r • x) = φ r • coeffMap (φ : R →+ S) X n x := by
  obtain ⟨c, hc⟩ := exists_sRepresents x
  refine (coeffMap_spec _ (hc.smul r)).unique ?_
  convert (coeffMap_spec (φ : R →+ S) hc).smul (φ r) using 1
  exact funext fun _ => map_mul φ _ _

/-- Products of classes. -/
theorem coeffMap_cup (φ : R →+* S) {p q : ℕ} (h : p + q = n) (x : AbsH R X p) (y : AbsH R X q) :
    coeffMap (φ : R →+ S) X n (cohomologyCup h x y) =
      cohomologyCup h (coeffMap (φ : R →+ S) X p x) (coeffMap (φ : R →+ S) X q y) := by
  obtain ⟨c, hc⟩ := exists_sRepresents x
  obtain ⟨d, hd⟩ := exists_sRepresents y
  refine (coeffMap_spec _ (hc.cup h hd)).unique ?_
  convert (coeffMap_spec (φ : R →+ S) hc).cup h (coeffMap_spec (φ : R →+ S) hd) using 1
  exact funext fun _ => map_mul φ _ _

/-! ### Extensions of fields -/

section Fields

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- The boundary of singular chains with coefficients in `K`. -/
def chainBoundary (K : Type) [Field K] (X : Type) [TopologicalSpace X] (k : ℕ) :
    (C(ObSimplex (k + 1), X) →₀ K) →ₗ[K] C(ObSimplex k, X) →₀ K :=
  Finsupp.linearCombination K fun σ =>
    ∑ j : Fin (k + 1), (-1 : ℤ) ^ (j : ℕ) • Finsupp.single (σ.comp (simplexMap j.succAbove)) 1

/-- The value of a cochain on a chain. -/
theorem linearCombination_scob {k : ℕ} (b : C(ObSimplex k, X) → L)
    (a : C(ObSimplex (k + 1), X) →₀ K) :
    Finsupp.linearCombination K (scob b) a =
      Finsupp.linearCombination K b (chainBoundary K X k a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a a' h h' => rw [map_add, map_add, map_add, h, h']
  | single σ r =>
    rw [chainBoundary, Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_smul,
      map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    rw [map_zsmul, Finsupp.linearCombination_single, one_smul]

/-- **Cochains that vanish on the cycles are coboundaries.** -/
theorem exists_scob_eq {k : ℕ} {c : C(ObSimplex (k + 1), X) → L}
    (h : ∀ a ∈ LinearMap.ker (chainBoundary K X k), Finsupp.linearCombination K c a = 0) :
    ∃ b : C(ObSimplex k, X) → L, scob b = c := by
  obtain ⟨g, hg⟩ := LinearMap.exists_extend
    ((LinearMap.ker (chainBoundary K X k)).liftQ (Finsupp.linearCombination K c) h ∘ₗ
      (chainBoundary K X k).quotKerEquivRange.symm.toLinearMap)
  have hg' (a) : g (chainBoundary K X k a) = Finsupp.linearCombination K c a := by
    refine (LinearMap.congr_fun hg ⟨_, LinearMap.mem_range_self _ a⟩).trans ?_
    have : (chainBoundary K X k).quotKerEquivRange.symm ⟨_, LinearMap.mem_range_self _ a⟩ =
        Submodule.Quotient.mk a := (LinearEquiv.symm_apply_eq _).2 rfl
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, this]
    exact Submodule.liftQ_apply _ _ _
  have hb : Finsupp.linearCombination K (fun σ => g (Finsupp.single σ 1)) = g :=
    Finsupp.lhom_ext' fun σ => LinearMap.ext_ring (by simp)
  refine ⟨fun σ => g (Finsupp.single σ 1), funext fun σ => ?_⟩
  have h1 := linearCombination_scob (fun σ => g (Finsupp.single σ (1 : K)))
    (Finsupp.single σ (1 : K))
  rw [hb, hg'] at h1
  simpa using h1

/-- **Classes of a cochain that vanishes on the cycles are zero.** -/
theorem _root_.TopComb.NerveMaps.SRepresents.eq_zero_iff_cycles
    {c : C(ObSimplex (n + 2), X) → L} {x : AbsH L X (n + 1)} (h : SRepresents c x) :
    x = 0 ↔ ∀ a ∈ LinearMap.ker (chainBoundary K X (n + 1)),
      Finsupp.linearCombination K c a = 0 := by
  refine h.eq_zero_iff.trans ⟨?_, exists_scob_eq⟩
  rintro ⟨b, rfl⟩ a ha
  rw [linearCombination_scob, LinearMap.mem_ker.1 ha, map_zero]

section Values

variable {ι : Type*} (a : ι →₀ K)

theorem linearCombination_add_left (c d : ι → L) : Finsupp.linearCombination K (c + d) a =
    Finsupp.linearCombination K c a + Finsupp.linearCombination K d a := by
  simp only [Finsupp.linearCombination_apply, Pi.add_apply, smul_add, Finsupp.sum_add]

theorem linearCombination_smul_left (r : L) (c : ι → L) : Finsupp.linearCombination K (r • c) a =
    r * Finsupp.linearCombination K c a := by
  simp only [Finsupp.linearCombination_apply, Pi.smul_apply, smul_eq_mul, Finsupp.sum,
    Finset.mul_sum, mul_smul_comm]

theorem linearCombination_sum_left {κ : Type*} (s : Finset κ) (c : κ → ι → L) :
    Finsupp.linearCombination K (∑ j ∈ s, c j) a =
      ∑ j ∈ s, Finsupp.linearCombination K (c j) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj h =>
    rw [Finset.sum_insert hj, linearCombination_add_left, h, Finset.sum_insert hj]

theorem linearCombination_comp_left {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] (φ : V →ₗ[K] W) (c : ι → V) :
    Finsupp.linearCombination K (φ ∘ c) a = φ (Finsupp.linearCombination K c a) := by
  rw [Finsupp.linearCombination_linear_comp, LinearMap.comp_apply]

end Values

/-- Cocycles with the same class have the same values on the cycles. -/
theorem _root_.TopComb.NerveMaps.SRepresents.value_eq
    {c d : C(ObSimplex (n + 2), X) → L} {x : AbsH L X (n + 1)} (h : SRepresents c x)
    (h' : SRepresents d x) {a : C(ObSimplex (n + 2), X) →₀ K}
    (ha : a ∈ LinearMap.ker (chainBoundary K X (n + 1))) :
    Finsupp.linearCombination K c a = Finsupp.linearCombination K d a := by
  have h1 := ((h.add (h'.smul (-1))).eq_zero_iff_cycles (K := K)).1
    (by rw [neg_one_smul, add_neg_cancel]) a ha
  rw [linearCombination_add_left, linearCombination_smul_left] at h1
  linear_combination h1

/-- The values of the classes of `Hⁿ(X; K)` on the cycles, for `n ≥ 1`. -/
def cycleValue (K : Type) [Field K] (X : Type) [TopologicalSpace X] (n : ℕ) :
    LinearMap.ker (chainBoundary K X (n + 1)) →ₗ[K] AbsH K X (n + 1) →ₗ[K] K :=
  LinearMap.mk₂ K (fun a x => Finsupp.linearCombination K (exists_sRepresents x).choose a.1)
    (fun a a' x => map_add _ _ _) (fun r a x => map_smul _ _ _)
    (fun a x y => by
      rw [(exists_sRepresents (x + y)).choose_spec.value_eq
        ((exists_sRepresents x).choose_spec.add (exists_sRepresents y).choose_spec) a.2,
        linearCombination_add_left])
    (fun r a x => by
      rw [(exists_sRepresents (r • x)).choose_spec.value_eq
        ((exists_sRepresents x).choose_spec.smul r) a.2, linearCombination_smul_left, smul_eq_mul])

theorem cycleValue_apply {c : C(ObSimplex (n + 2), X) → K} {x : AbsH K X (n + 1)}
    (h : SRepresents c x) (a : LinearMap.ker (chainBoundary K X (n + 1))) :
    cycleValue K X n a x = Finsupp.linearCombination K c a.1 :=
  (exists_sRepresents x).choose_spec.value_eq h a.2

theorem _root_.TopComb.NerveMaps.SRepresents.sum {ι : Type*} (s : Finset ι)
    {c : ι → C(ObSimplex (n + 1), X) → R} {x : ι → AbsH R X n}
    (h : ∀ i ∈ s, SRepresents (c i) (x i)) : SRepresents (∑ i ∈ s, c i) (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A family of linear functionals that separates the points of a space of finite dimension and is
a linear image of a vector space consists of all functionals. -/
theorem surjective_of_separating {Z V : Type*} [AddCommGroup Z] [Module K Z] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (B : Z →ₗ[K] V →ₗ[K] K)
    (h : ∀ x, (∀ a, B a x = 0) → x = 0) : Function.Surjective B :=
  LinearMap.flip_injective_iff₂.1
    ((injective_iff_map_eq_zero B.flip).2 fun x hx => h x fun a => LinearMap.congr_fun hx a)

/-- **Extension of the coefficients**: if `Hⁿ(X; K)` has finite dimension, `n ≥ 1`, the image of
`Hⁿ(X; K)` in `Hⁿ(X; L)` spans this vector space over `L`. -/
theorem span_range_coeffMap [FiniteDimensional K (AbsH K X (n + 1))] :
    Submodule.span L (range (coeffMap (algebraMap K L : K →+ L) X (n + 1))) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun g => ?_
  have hsurj : Function.Surjective (cycleValue K X n) := by
    refine surjective_of_separating (Z := LinearMap.ker (chainBoundary K X (n + 1)))
      (V := AbsH K X (n + 1)) (cycleValue K X n) fun x hx => ?_
    obtain ⟨c, hc⟩ := exists_sRepresents x
    refine (hc.eq_zero_iff_cycles (K := K)).2 fun a ha => ?_
    exact (cycleValue_apply hc ⟨a, ha⟩).symm.trans (hx ⟨a, ha⟩)
  let z := finBasis K (AbsH K X (n + 1))
  choose a ha using fun j => hsurj (z.coord j)
  choose d hd using fun j => exists_sRepresents (z j)
  obtain ⟨c, hc⟩ := exists_sRepresents g
  let t (j) : L := Finsupp.linearCombination K c (a j).1
  have hS := SRepresents.sum Finset.univ fun j _ =>
    (coeffMap_spec (algebraMap K L : K →+ L) (hd j)).smul (t j)
  have h0 := (hc.add (hS.smul (-1))).eq_zero_iff_cycles (K := K)
  suffices hg : g + (-1 : L) • ∑ j, t j • coeffMap (algebraMap K L : K →+ L) X (n + 1) (z j) = 0 by
    rw [neg_one_smul, add_neg_eq_zero] at hg
    rw [hg]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span (mem_range_self _))
  refine h0.2 fun b hb => ?_
  refine (Module.forall_dual_apply_eq_zero_iff K _).1 fun π => ?_
  have hx := coeffMap_spec (π : L →+ K) hc
  set x := coeffMap (π : L →+ K) X (n + 1) g
  have hv (a : LinearMap.ker (chainBoundary K X (n + 1))) :
      cycleValue K X n a x = π (Finsupp.linearCombination K c a.1) :=
    (cycleValue_apply hx a).trans (linearCombination_comp_left a.1 π c)
  have ht (j) : π (t j) = z.repr x j := by rw [← hv, ha, Module.Basis.coord_apply]
  have hd' (j) : Finsupp.linearCombination K ((algebraMap K L : K →+ L) ∘ d j) b =
      algebraMap K L (cycleValue K X n ⟨b, hb⟩ (z j)) :=
    (linearCombination_comp_left b (Algebra.linearMap K L) (d j)).trans
      (congrArg _ (cycleValue_apply (hd j) ⟨b, hb⟩).symm)
  have h1 : π (Finsupp.linearCombination K c b) =
      ∑ j, z.repr x j * cycleValue K X n ⟨b, hb⟩ (z j) := by
    rw [← hv ⟨b, hb⟩]
    conv_lhs => rw [← z.sum_repr x, map_sum]
    simp only [map_smul, smul_eq_mul]
  rw [linearCombination_add_left, linearCombination_smul_left, linearCombination_sum_left]
  simp only [linearCombination_smul_left, hd']
  rw [neg_one_mul, map_add, map_neg, map_sum, h1, add_neg_eq_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (t j), ← Algebra.smul_def, map_smul, ht, smul_eq_mul, mul_comm]

end Fields

end TopComb.InvolutionInfiniteOrder
