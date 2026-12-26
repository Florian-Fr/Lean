module

public import TopComb.FramedManifolds.EndDuality
public import TopComb.FramedManifolds.Index

@[expose] public section

/-!
# The Gysin homomorphism of a closed set with a normal class

Let `A` be a closed subset of a normed space `W` that is a retract of an open neighbourhood `E`, and
let `U ∈ H^q(W, W ∖ A)`. For a closed submanifold `A` with an oriented normal bundle and its Thom
class `U` the **Gysin homomorphism** `Hᵖ(A) → Hᵖ⁺^q(W, W ∖ A)` maps `x` to the class that restricts
to `r^*x ⌣ U` on `E`, where `r : E → A` is the retraction (`TopComb.BaseBordism.gysin`).

The class `y` of `(W, W ∖ A)` is the image of `x` as soon as `y` restricts to `c ⌣ U` on some
neighbourhood of `A`, for some class `c` of the neighbourhood that restricts to `x` on `A`
(`TopComb.BaseBordism.IsGysin`, `TopComb.BaseBordism.IsGysin.eq_gysin`). So the homomorphism does
not depend on the retraction, and it is natural for maps `f` with `f⁻¹(A) = A'`
(`TopComb.BaseBordism.IsGysin.comp`).
-/

noncomputable section

open Set Topology
open TopComb.FramedManifolds

namespace TopComb.BaseBordism

variable {k : Type} [CommRing k] {W W' : Type} [TopologicalSpace W] [TopologicalSpace W']
  {A E E' : Set W} {p q n : ℕ}

theorem mapsTo_res (A E : Set W) : MapsTo (inclMap E) {z : E | z.1 ∉ A} Aᶜ := fun _ h => h

/-- The restriction of the classes of `(W, W ∖ A)` to a subset `E` of `W`. -/
def res (E : Set W) (n : ℕ) : PairH k W Aᶜ n →ₗ[k] PairH k E {z : E | z.1 ∉ A} n :=
  pairPull (inclMap E) (mapsTo_res A E) n

/-- **Excision**: a class of `(W, W ∖ A)`, `A` closed, is the same as a class of `(E, E ∖ A)` for an
open neighbourhood `E` of `A`. -/
theorem bijective_res (hA : IsClosed A) (hE : IsOpen E) (hAE : A ⊆ E) (n : ℕ) :
    Function.Bijective (res (k := k) (A := A) E n) :=
  bijective_pairPull_of_isOpenEmbedding hE.isOpenEmbedding_subtypeVal hA
    (fun z hz => ⟨⟨z, hAE hz⟩, rfl⟩) (mapsTo_res A E) (fun _ h => h) n

/-- The inclusion of a subset into a larger subset. -/
def inclusionMap (h : E' ⊆ E) : C(E', E) := ⟨inclusion h, continuous_inclusion h⟩

theorem mapsTo_inclusionMap (A : Set W) (h : E' ⊆ E) :
    MapsTo (inclusionMap h) {z : E' | z.1 ∉ A} {z : E | z.1 ∉ A} := fun _ h => h

theorem pairPull_inclusionMap_res (h : E' ⊆ E) (y : PairH k W Aᶜ n) :
    pairPull (inclusionMap h) (mapsTo_inclusionMap A h) n (res E n y) = res E' n y :=
  pairPull_pairPull _ _ _ _ n y

/-- The product `c ⌣ u` of a class of a space with a class of a pair. -/
def cupRel (A : Set W) (h : p + q = n) : PairH k W A q →ₗ[k] AbsH k W p →ₗ[k] PairH k W A n :=
  cupPull A (ContinuousMap.id W) h

theorem pairPull_cupRel {B : Set W'} {A : Set W} (f : C(W', W)) (hf : MapsTo f B A)
    (h : p + q = n) (u : PairH k W A q) (c : AbsH k W p) :
    pairPull f hf n (cupRel A h u c) = cupRel B h (pairPull f hf q u) (absPull f p c) :=
  (pairPull_cupPull f hf _ h u c).trans
    (cupPull_comp (A := B) (ContinuousMap.id W') f h (pairPull f hf q u) c)

/-- **The relation of the Gysin homomorphism**: near `A` the class `y` is the product of `U` and a
class whose restriction to `A` is `x`. -/
def IsGysin (h : p + q = n) (U : PairH k W Aᶜ q) (x : AbsH k A p) (y : PairH k W Aᶜ n) : Prop :=
  ∃ (E : Set W) (_ : IsOpen E) (hAE : A ⊆ E) (c : AbsH k E p),
    absPull (inclusionMap hAE) p c = x ∧ res E n y = cupRel _ h (res E q U) c

/-- **Naturality**: maps `f : W' → W` with `f⁻¹(A) = A'` preserve the relation of the Gysin
homomorphism. -/
theorem IsGysin.comp {h : p + q = n} {U : PairH k W Aᶜ q} {x : AbsH k A p} {y : PairH k W Aᶜ n}
    (H : IsGysin h U x y) (f : C(W', W)) {A' : Set W'} (hf : MapsTo f A'ᶜ Aᶜ) (f₀ : C(A', A))
    (hf₀ : ∀ z, (f₀ z : W) = f z) :
    IsGysin h (pairPull f hf q U) (absPull f₀ p x) (pairPull f hf n y) := by
  obtain ⟨E, hE, hAE, c, hc, hy⟩ := H
  let fE : C(f ⁻¹' E, E) := ⟨fun z => ⟨f z, z.2⟩, by fun_prop⟩
  have hfE : MapsTo fE {z : f ⁻¹' E | z.1 ∉ A'} {z : E | z.1 ∉ A} := fun z hz => hf hz
  have hres (m : ℕ) (a : PairH k W Aᶜ m) :
      res (f ⁻¹' E) m (pairPull f hf m a) = pairPull fE hfE m (res E m a) :=
    (pairPull_pairPull _ _ _ _ m a).trans (pairPull_pairPull _ hfE _ (mapsTo_res A E) m a).symm
  refine ⟨f ⁻¹' E, hE.preimage f.continuous, fun z hz => ?_, absPull fE p c, ?_, ?_⟩
  · have := hAE (f₀ ⟨z, hz⟩).2
    rwa [hf₀] at this
  · rw [← hc, absPull_absPull, absPull_absPull]
    exact congrArg (fun g => absPull (k := k) g p c)
      (ContinuousMap.ext fun z => Subtype.ext (hf₀ z).symm)
  · rw [hres, hy, pairPull_cupRel, hres]

section Gysin

variable (hA : IsClosed A) (hE : IsOpen E) (hAE : A ⊆ E) (r : C(E, A))

/-- **The Gysin homomorphism** `Hᵖ(A) → Hⁿ(W, W ∖ A)`, `n = p + q`, of a closed set `A` with a
retraction `r` of an open neighbourhood `E` and a class `U ∈ H^q(W, W ∖ A)`: the class `gysin x`
restricts to `r^*x ⌣ U` on `E`. -/
def gysin (h : p + q = n) (U : PairH k W Aᶜ q) : AbsH k A p →ₗ[k] PairH k W Aᶜ n :=
  (LinearEquiv.ofBijective _ (bijective_res (k := k) hA hE hAE n)).symm.toLinearMap ∘ₗ
    cupRel _ h (res E q U) ∘ₗ absPull r p

theorem res_gysin (h : p + q = n) (U : PairH k W Aᶜ q) (x : AbsH k A p) :
    res E n (gysin hA hE hAE r h U x) = cupRel _ h (res E q U) (absPull r p x) :=
  (LinearEquiv.ofBijective _ (bijective_res (k := k) hA hE hAE n)).apply_symm_apply _

theorem isGysin_gysin (hr : ∀ z, r (inclusionMap hAE z) = z) (h : p + q = n) (U : PairH k W Aᶜ q)
    (x : AbsH k A p) : IsGysin h U x (gysin hA hE hAE r h U x) := by
  refine ⟨E, hE, hAE, absPull r p x, ?_, res_gysin hA hE hAE r h U x⟩
  rw [absPull_absPull, show r.comp (inclusionMap hAE) = ContinuousMap.id A from
    ContinuousMap.ext hr, absPull_id]

end Gysin

/-- For a compact set of parameters, the set of the points with `f(t, x) ∈ O` for all `t` is open.
-/
theorem isOpen_forall_unitInterval {V : Type*} [TopologicalSpace V] {f : unitInterval × V → W}
    (hf : Continuous f) (hE : IsOpen E) : IsOpen {x | ∀ t, f (t, x) ∈ E} := by
  have h := isClosedMap_snd_of_compactSpace _ (hE.isClosed_compl.preimage hf)
  convert h.isOpen_compl using 1
  ext x
  simp

/-- **Uniqueness**: in a normed space the relation determines the class: it is the image of `x`
under the Gysin homomorphism, for every retraction. -/
theorem IsGysin.eq_gysin {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {A E : Set W}
    (hA : IsClosed A) (hE : IsOpen E) (hAE : A ⊆ E) (r : C(E, A))
    (hr : ∀ z, r (inclusionMap hAE z) = z) {h : p + q = n} {U : PairH k W Aᶜ q} {x : AbsH k A p}
    {y : PairH k W Aᶜ n} (H : IsGysin h U x y) : y = gysin hA hE hAE r h U x := by
  obtain ⟨E₁, hE₁, hAE₁, c, hc, hy⟩ := H
  -- a neighbourhood on which the retraction is homotopic in `E₁` to the inclusion
  let f : unitInterval × E → W := fun z => (1 - (z.1 : ℝ)) • z.2.1 + (z.1 : ℝ) • (r z.2 : W)
  have hf : Continuous f := by fun_prop
  let T : Set E := {z | ∀ t, f (t, z) ∈ E₁}
  have hT : IsOpen T := isOpen_forall_unitInterval hf hE₁
  let D : Set W := Subtype.val '' T
  have hD : IsOpen D := hE.isOpenMap_subtype_val _ hT
  have hDE : D ⊆ E := by
    rintro _ ⟨z, -, rfl⟩
    exact z.2
  have hDT (z : D) : inclusionMap hDE z ∈ T := by
    obtain ⟨_, z, hz, rfl⟩ := z
    exact hz
  have hDE₁ : D ⊆ E₁ := fun z hz => by
    have h₁ : f (0, ⟨z, hDE hz⟩) ∈ E₁ := hDT ⟨z, hz⟩ 0
    have h₂ : f (0, ⟨z, hDE hz⟩) = z := by simp [f]
    rwa [h₂] at h₁
  have hAD : A ⊆ D := fun a ha => by
    refine ⟨⟨a, hAE ha⟩, fun t => ?_, rfl⟩
    have h₁ : (r ⟨a, hAE ha⟩ : W) = a := congrArg Subtype.val (hr ⟨a, ha⟩)
    change (1 - (t : ℝ)) • a + (t : ℝ) • (r ⟨a, hAE ha⟩ : W) ∈ E₁
    rw [h₁, ← add_smul, sub_add_cancel, one_smul]
    exact hAE₁ ha
  let F : (inclusionMap hDE₁).Homotopy
      ((inclusionMap hAE₁).comp (r.comp (inclusionMap hDE))) :=
    { toFun := fun z => ⟨f (z.1, inclusionMap hDE z.2), hDT z.2 z.1⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun z => Subtype.ext (by
        change (1 - (0 : ℝ)) • z.1 + (0 : ℝ) • _ = z.1
        simp)
      map_one_left := fun z => Subtype.ext (by
        change (1 - (1 : ℝ)) • z.1 + (1 : ℝ) • (r (inclusionMap hDE z) : W) = _
        rw [sub_self, zero_smul, zero_add, one_smul]
        rfl) }
  have h₁ : absPull (inclusionMap hDE₁) p c = absPull (inclusionMap hDE) p (absPull r p x) := by
    rw [absPull_eq_of_homotopy F, ← absPull_absPull, hc, absPull_absPull]
  refine (bijective_res (k := k) hA hD hAD n).1 ?_
  rw [← pairPull_inclusionMap_res hDE₁ y, hy, pairPull_cupRel, pairPull_inclusionMap_res, h₁,
    ← pairPull_inclusionMap_res hDE (gysin hA hE hAE r h U x), res_gysin, pairPull_cupRel,
    pairPull_inclusionMap_res]

end TopComb.BaseBordism
