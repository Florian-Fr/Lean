module

public import TopComb.InvolutionInvariant.NormalCoordinates

@[expose] public section

/-!
# Germs of local homeomorphisms

Let `f` be a map of a neighbourhood `O` of a point `z` of `Z` to a normed space `E` with `z` as the
only zero. For a class `Λ` of `(E, E ∖ 0)` there is the class `f^*Λ` of `(O, O ∖ z)`.

* `TopComb.InvolutionInvariant.localValue_pointGerm_of_mvfderiv`: the value of a functional on this
  class depends only on the sign of the determinant of the derivative of `f` at `z`.
* `TopComb.InvolutionInvariant.eventually_localValue_translate`: for the maps `f - f(x)` at the
  points `x` near `z` the value is the same.
-/

noncomputable section

open Set Topology Filter Function Module Manifold ContDiff
open TopComb.FramedManifolds TopComb.BaseBordism TopComb.InvolutionSignature

namespace TopComb.InvolutionInvariant

section Germs

variable {Z F : Type} [TopologicalSpace Z] [T1Space Z] [NormedAddCommGroup F] {O O' B : Set Z}
  {z : Z} {n : ℕ}

omit [T1Space Z] in
theorem mapsTo_of_forall {f : C(O, F)} (hf : ∀ x, f x = 0 → x.1 = z) :
    MapsTo f (trace O {z}ᶜ) {0}ᶜ := fun x hx h ↦ hx (hf x h)

/-- **The class** `f^*Λ` of `(O, O ∖ z)` for a map `f` with the only zero `z`. -/
def pointGerm {f : C(O, F)} (hf : ∀ x, f x = 0 → x.1 = z) (Λ : PairH ℝ F {0}ᶜ n) :
    PairH ℝ O (trace O {z}ᶜ) n :=
  pairPull f (mapsTo_of_forall hf) n Λ

variable [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The class depends only on the derivative**: if no map of the segment from `A ∘ f` to `f'` has
further zeros near `z`, for a linear map `A` with a positive determinant, then a functional has the
same value on `f^*Λ` and `f'^*Λ`. -/
theorem localValue_pointGerm_eq (hO : IsOpen O) (hO' : IsOpen O') (hz : z ∈ O) (hz' : z ∈ O')
    {f : C(O, F)} {f' : C(O', F)} (hf : ∀ x, f x = 0 → x.1 = z) (hf' : ∀ x, f' x = 0 → x.1 = z)
    {A : F →L[ℝ] F} (hA : 0 < A.det) {W : Set Z} (hW : IsOpen W) (hzW : z ∈ W)
    (hs : ∀ x (hx : x ∈ O) (hx' : x ∈ O'), x ∈ W → ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • A (f ⟨x, hx⟩) + s • f' ⟨x, hx'⟩ = 0 → x = z)
    (μ : PairH ℝ Z B n →ₗ[ℝ] ℝ) (hB : B ⊆ {z}ᶜ) (h₁ : ({z}ᶜ : Set Z)ᶜ ⊆ O)
    (h₂ : ({z}ᶜ : Set Z)ᶜ ⊆ O') (Λ : PairH ℝ F {0}ᶜ n) :
    localValue μ hB isOpen_compl_singleton hO h₁ (pointGerm hf Λ) =
      localValue μ hB isOpen_compl_singleton hO' h₂ (pointGerm hf' Λ) := by
  let V : Set Z := O ∩ O' ∩ W
  have hV : V ⊆ O := fun x hx ↦ hx.1.1
  have hV' : V ⊆ O' := fun x hx ↦ hx.1.2
  have hVo : IsOpen V := (hO.inter hO').inter hW
  have h₃ : ({z}ᶜ : Set Z)ᶜ ⊆ V := by
    rw [compl_compl, singleton_subset_iff]
    exact ⟨⟨hz, hz'⟩, hzW⟩
  obtain ⟨γ, hγ, hγ₀, hγ₁, hγ₂⟩ := A.exists_contDiff_det_pos hA
  have hγc : Continuous γ := hγ.continuous
  have hγi (s : ℝ) (v : F) (hv : γ s v = 0) : v = 0 :=
    ((γ s).toContinuousLinearEquivOfDetNeZero (hγ₂ s).ne').map_eq_zero_iff.1 hv
  let f₁ : C(V, F) := ⟨fun x ↦ A (f (inclusion hV x)), by fun_prop⟩
  let H₂ : (f.comp (inclOf hV)).Homotopy f₁ :=
    { toFun := fun p ↦ γ p.1 (f (inclusion hV p.2))
      continuous_toFun := (hγc.comp (by fun_prop)).clm_apply (by fun_prop)
      map_zero_left := fun x ↦ by simp [hγ₀]
      map_one_left := fun x ↦ by simp [hγ₁, f₁] }
  let H₃ : f₁.Homotopy (f'.comp (inclOf hV')) :=
    { toFun := fun p ↦ (1 - (p.1 : ℝ)) • f₁ p.2 + (p.1 : ℝ) • f' (inclusion hV' p.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun x ↦ by simp
      map_one_left := fun x ↦ by simp }
  have hz₂ (s) (x : V) (hx : x ∈ trace V {z}ᶜ) : H₂ (s, x) ∈ ({0}ᶜ : Set F) :=
    fun h ↦ hx (hf (inclusion hV x) (hγi _ _ h))
  have hz₃ (s) (x : V) (hx : x ∈ trace V {z}ᶜ) : H₃ (s, x) ∈ ({0}ᶜ : Set F) :=
    fun h ↦ hx (hs x (hV x.2) (hV' x.2) x.2.2 s s.2 h)
  have hz₄ : MapsTo f₁ (trace V {z}ᶜ) {0}ᶜ := fun x hx ↦ by
    have h₁ := hz₂ 1 x hx
    rwa [H₂.apply_one] at h₁
  rw [← localValue_shrink μ hB isOpen_compl_singleton hVo h₃ hO hV,
    ← localValue_shrink μ hB isOpen_compl_singleton hVo h₃ hO' hV']
  refine congrArg _ ((pairPull_pairPull _ _ _ _ n Λ).trans (Eq.trans ?_
    (pairPull_pairPull _ _ _ _ n Λ).symm))
  exact (LinearMap.congr_fun (pairPull_eq_of_homotopy _ hz₄ H₂ hz₂ n) Λ).trans
    (LinearMap.congr_fun (pairPull_eq_of_homotopy hz₄ _ H₃ hz₃ n) Λ)

omit [T1Space Z] [FiniteDimensional ℝ F] in
theorem mapsTo_equiv {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] (L : F ≃L[ℝ] F') :
    MapsTo (L : C(F, F')) {0}ᶜ {0}ᶜ := fun _ hv h ↦ hv (L.map_eq_zero_iff.1 h)

omit [FiniteDimensional ℝ F] in
/-- Linear isomorphisms of the target. -/
theorem localValue_pointGerm_linear {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (hO : IsOpen O) {f : C(O, F)} (hf : ∀ x, f x = 0 → x.1 = z) (L : F ≃L[ℝ] F') {f' : C(O, F')}
    (hf' : ∀ x, f' x = 0 → x.1 = z) (hL : ∀ x, f' x = L (f x)) (μ : PairH ℝ Z B n →ₗ[ℝ] ℝ)
    (hB : B ⊆ {z}ᶜ) (h₁ : ({z}ᶜ : Set Z)ᶜ ⊆ O) (Λ : PairH ℝ F' {0}ᶜ n) :
    localValue μ hB isOpen_compl_singleton hO h₁ (pointGerm hf' Λ) =
      localValue μ hB isOpen_compl_singleton hO h₁ (pointGerm hf
        (pairPull (L : C(F, F')) (mapsTo_equiv L) n Λ)) := by
  refine congrArg _ (Eq.trans ?_ (pairPull_pairPull _ _ _ _ n Λ).symm)
  exact LinearMap.congr_fun (pairPull_congr (ContinuousMap.ext hL) _ _ n) Λ

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H Z]

/-- **The value depends only on the derivative.** Let `κ : Z → F` and `κ' : Z → F'` be `C¹` near the
interior point `z`, with the derivatives `D` and `A ∘ D` at `z` for a linear isomorphism `A`. Then a
functional has the same value on the germs `κ'^*Λ` and `κ^*(A^*Λ)` at `z`. -/
theorem localValue_pointGerm_of_mvfderiv {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (hO : IsOpen O) (hO' : IsOpen O') (hz : z ∈ O) (hz' : z ∈ O') {κ : Z → F} {κ' : Z → F'}
    {f : C(O, F)} {f' : C(O', F')} (hfκ : ∀ x : O, f x = κ x) (hfκ' : ∀ x : O', f' x = κ' x)
    (hf : ∀ x, f x = 0 → x.1 = z) (hf' : ∀ x, f' x = 0 → x.1 = z) (h₀ : κ z = 0) (h₀' : κ' z = 0)
    (hi : I.IsInteriorPoint z) (hκ : ContMDiffAt I 𝓘(ℝ, F) 1 κ z)
    (hκ' : ContMDiffAt I 𝓘(ℝ, F') 1 κ' z) (hs : Surjective (mvfderiv I κ z)) (A : F ≃L[ℝ] F')
    (hd : ∀ v, mvfderiv I κ' z v = A (mvfderiv I κ z v))
    (μ : PairH ℝ Z B n →ₗ[ℝ] ℝ) (hB : B ⊆ {z}ᶜ) (h₁ : ({z}ᶜ : Set Z)ᶜ ⊆ O)
    (h₂ : ({z}ᶜ : Set Z)ᶜ ⊆ O') (Λ : PairH ℝ F' {0}ᶜ n) :
    localValue μ hB isOpen_compl_singleton hO' h₂ (pointGerm hf' Λ) =
      localValue μ hB isOpen_compl_singleton hO h₁
        (pointGerm hf (pairPull (A : C(F, F')) (mapsTo_equiv A) n Λ)) := by
  let κ₁ : Z → F := fun x ↦ A.symm (κ' x)
  let f₁ : C(O', F) := (A.symm : C(F', F)).comp f'
  have hf₁ (x : O') (hx : f₁ x = 0) : x.1 = z := hf' x (A.symm.map_eq_zero_iff.1 hx)
  have hκ₁ : ContMDiffAt I 𝓘(ℝ, F) 1 κ₁ z :=
    A.symm.contDiff.contDiffAt.comp_contMDiffAt hκ'
  have hd₁ (v) : mvfderiv I κ₁ z v = mvfderiv I κ z v := by
    have h₃ : mvfderiv I κ₁ z v = A.symm (mvfderiv I κ' z v) := by
      have h₄ := mfderiv_comp z (A.symm.contDiff.contMDiff.mdifferentiableAt one_ne_zero)
        (hκ'.mdifferentiableAt one_ne_zero)
      rw [mfderiv_eq_fderiv, A.symm.fderiv] at h₄
      exact congrArg (fun L : E →L[ℝ] F ↦ L v) h₄
    rw [h₃, hd, A.symm_apply_apply]
  have hdet : (0 : ℝ) < (ContinuousLinearMap.id ℝ F).det := by
    change 0 < LinearMap.det LinearMap.id
    rw [LinearMap.det_id]
    exact one_pos
  have hev := eventually_segment_of_mvfderiv hi hκ hκ₁ hdet (ContinuousLinearMap.ext hd₁) hs h₀
    (by
      filter_upwards [hO.mem_nhds hz] with x hx h
      have h₃ : x = z := hf ⟨x, hx⟩ ((hfκ _).trans h)
      rw [h₃]
      exact (congrArg A.symm h₀').trans (map_zero _))
  obtain ⟨W, hW, hWo, hzW⟩ := eventually_nhds_iff.1 hev
  rw [localValue_pointGerm_linear hO' hf₁ A hf' fun x ↦ (A.apply_symm_apply _).symm]
  refine (localValue_pointGerm_eq hO hO' hz hz' hf hf₁ hdet hWo hzW (fun x hx hx' hxW s hs₁ h ↦ ?_)
    μ hB h₁ h₂ _).symm
  refine hf ⟨x, hx⟩ ((hfκ _).trans (hW x hxW s hs₁ (Eq.trans ?_ h)))
  exact congrArg₂ (fun a b ↦ (1 - s) • a + s • A.symm b) (hfκ ⟨x, hx⟩).symm (hfκ' ⟨x, hx'⟩).symm

end Germs

section Translation

variable {Z F : Type} [TopologicalSpace Z] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {O : Set Z} {n : ℕ}

/-- **Translations**: let `f : O → F` be injective, and let `K` be a closed subset of `Z` in `O`
with a convex image `f(K)`. If a functional on the classes with support in `K` gives the
functionals `μ` at the points of `K`, then its values on the germs of `f - f(x)` are the same for
all `x ∈ K`. -/
theorem localValue_translate [T1Space Z] (hO : IsOpen O) {f : C(O, F)} (hf : Injective f)
    {K : Set Z} (hK : IsClosed K) (hKO : K ⊆ O) (hKc : Convex ℝ (f '' (Subtype.val ⁻¹' K)))
    {B : Z → Set Z} {μ : ∀ x, PairH ℝ Z (B x) n →ₗ[ℝ] ℝ} (hB : ∀ x ∈ K, B x ⊆ {x}ᶜ)
    (ν : PairH ℝ Z Kᶜ n →ₗ[ℝ] ℝ)
    (hν : ∀ x (hx : x ∈ K) (a : PairH ℝ Z {x}ᶜ n),
      ν (res (compl_subset_compl.2 (singleton_subset_iff.2 hx)) n a) = μ x (res (hB x hx) n a))
    (Λ : PairH ℝ F {0}ᶜ n) {g : Z → C(O, F)} (hg : ∀ (x : O) (y : O), g x y = f y - f x)
    (hg₀ : ∀ (x : Z) (_ : x ∈ O) (y : O), g x y = 0 → y.1 = x) {x x' : Z} (hx : x ∈ K)
    (hx' : x' ∈ K) (h : ({x}ᶜ : Set Z)ᶜ ⊆ O) (h' : ({x'}ᶜ : Set Z)ᶜ ⊆ O) :
    localValue (μ x) (hB x hx) isOpen_compl_singleton hO h (pointGerm (hg₀ x (hKO hx)) Λ) =
      localValue (μ x') (hB x' hx') isOpen_compl_singleton hO h'
        (pointGerm (hg₀ x' (hKO hx')) Λ) := by
  have hK' : (Kᶜ)ᶜ ⊆ O := (compl_compl K).subset.trans hKO
  have key {x : Z} (hx : x ∈ K) (h : ({x}ᶜ : Set Z)ᶜ ⊆ O) (a : PairH ℝ O (trace O {x}ᶜ) n) :
      localValue (μ x) (hB x hx) isOpen_compl_singleton hO h a =
        localValue ν subset_rfl hK.isOpen_compl hO hK'
          (res (trace_mono O (compl_subset_compl.2 (singleton_subset_iff.2 hx))) n a) := by
    obtain ⟨a, rfl⟩ := (bijective_toOpen hO isOpen_compl_singleton h n).2 a
    rw [localValue_toOpen, ← hν x hx a, ← toOpen_res O, localValue_toOpen, res_self]
  rw [key hx h, key hx' h']
  refine congrArg _ ((pairPull_pairPull _ _ _ _ n Λ).trans (Eq.trans ?_
    (pairPull_pairPull _ _ _ _ n Λ).symm))
  let a : O := ⟨x, hKO hx⟩
  let a' : O := ⟨x', hKO hx'⟩
  let H : ((g x).comp (.id O)).Homotopy ((g x').comp (.id O)) :=
    { toFun := fun p ↦ f p.2 - ((1 - (p.1 : ℝ)) • f a + (p.1 : ℝ) • f a')
      continuous_toFun := by fun_prop
      map_zero_left := fun y ↦ by simpa using (hg a y).symm
      map_one_left := fun y ↦ by simpa using (hg a' y).symm }
  refine LinearMap.congr_fun (pairPull_eq_of_homotopy _ _ H (fun t y hy h₀ ↦ ?_) n) Λ
  obtain ⟨y', hy', h₁⟩ := hKc (mem_image_of_mem f (show a ∈ _ from hx))
    (mem_image_of_mem f (show a' ∈ _ from hx')) (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel 1 _)
  have h₂ : f y = f y' := (sub_eq_zero.1 h₀).trans h₁.symm
  exact hy (hf h₂ ▸ hy')

end Translation

end TopComb.InvolutionInvariant
