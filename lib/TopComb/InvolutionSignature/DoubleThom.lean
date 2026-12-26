module

public import TopComb.InvolutionSignature.RelativeThom
public import TopComb.InvolutionSignature.TubeSpaces

@[expose] public section

/-!
# The Thom isomorphism of the double of a bundle

Let `ν` be the image bundle of a continuous family `Q` of idempotents of rank `r ≥ 2` over a space
`Y`, and let `Θ ∈ Hʳ(ν, ν ∖ 0; ℝ)` be a class that is not zero on the fibres. The product with
`Θ_u ⌣ Θ_w` is an isomorphism from the cohomology of `Y` to that of the tube of `ν ⊕ ν` relative to
its part outside a smaller radius (`TopComb.InvolutionSignature.bijective_cupPull_far`). For an open
subset `S` of `Y` the same is true for the pair `(Y, S)`
(`TopComb.InvolutionSignature.bijective_unionCup_far`).
-/

noncomputable section

open Set Topology TauCeti Module Function
open TopComb.FramedManifolds
open scoped unitInterval

namespace TopComb.InvolutionSignature

variable {Y Y' V : Type} [TopologicalSpace Y] [TopologicalSpace Y'] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {Q : C(Y, V →L[ℝ] V)} {ρ R : ℝ} {p r n i : ℕ}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The product with a class of the base in a product of two relative classes. -/
theorem unionCup_pairPull_cupPull {k : Type} [CommRing k] {T E : Type} [TopologicalSpace T]
    [TopologicalSpace E] {A : Set E} {B : Set T} {s t : ℕ} (hA : IsOpen A) (hB : IsOpen B)
    (f : C(T, E)) (g : C(E, Y)) (hi : p + r = i) (h : i + s = n) (hrs : r + s = t) (h' : p + t = n)
    (a : PairH k E A r) (b : PairH k T B s) (x : AbsH k Y p) :
    unionCup (hA.preimage f.continuous) hB h (pairPull f (mapsTo_preimage' f A) i
      (cupPull A g hi a x)) b = cupPull (f ⁻¹' A ∪ B) (g.comp f) h'
        (unionCup (hA.preimage f.continuous) hB hrs
          (pairPull f (mapsTo_preimage' f A) r a) b) x := by
  rw [pairPull_cupPull, ← (ContinuousMap.comp_id (g.comp f)), cupPull_comp, cupPull_comp]
  exact unionCup_cupPull_left _ hB hi h hrs h' _ b _

/-! ### Pull-backs of bundles -/

/-- The map `(y', v) ↦ (g(y'), v)` of a pulled-back bundle. -/
def bundleMap (Q : C(Y, V →L[ℝ] V)) (g : C(Y', Y)) : C(imageBundle (Q.comp g), imageBundle Q) :=
  ⟨fun z ↦ ⟨(g z.1.1, z.1.2), z.2⟩, by fun_prop⟩

theorem mapsTo_bundleMap (g : C(Y', Y)) :
    MapsTo (bundleMap Q g) (imageBundleCompl (Q.comp g)) (imageBundleCompl Q) := fun _ h ↦ h

/-- The pull-back of a class that is nonzero on the fibres. -/
theorem IsNonzeroOnFibres.bundleMap {Θ : PairH ℝ (imageBundle Q) (imageBundleCompl Q) r}
    (hΘ : IsNonzeroOnFibres F Θ) (g : C(Y', Y)) :
    IsNonzeroOnFibres F (pairPull (bundleMap Q g) (mapsTo_bundleMap g) r Θ) := by
  intro y ι h hι
  rw [pairPull_pairPull]
  exact hΘ (g y) ι h hι

/-- The map `(y', u, w) ↦ (g(y'), u, w)` of tubes. -/
def tubeMap (Q : C(Y, V →L[ℝ] V)) (ρ : ℝ) (g : C(Y', Y)) :
    C(doubleTube (Q.comp g) ρ, doubleTube Q ρ) :=
  ⟨fun z ↦ ⟨(g z.1.1, z.1.2), z.2⟩, by fun_prop⟩

theorem mapsTo_tubeMap (g : C(Y', Y)) :
    MapsTo (tubeMap Q ρ g) (tubeCompl (Q.comp g) ρ) (tubeCompl Q ρ) := fun _ h ↦ h

theorem tubeFst_comp_tubeMap (g : C(Y', Y)) :
    (tubeFst Q ρ).comp (tubeMap Q ρ g) = (bundleMap Q g).comp (tubeFst (Q.comp g) ρ) := rfl

theorem tubeSnd_comp_tubeMap (g : C(Y', Y)) :
    (tubeSnd Q ρ).comp (tubeMap Q ρ g) = (bundleMap Q g).comp (tubeSnd (Q.comp g) ρ) := rfl

/-- Pull-backs along the two sides of a commutative square. -/
theorem pairPull_square {k : Type} [CommRing k] {X₁ X₂ X₃ X₄ : Type} [TopologicalSpace X₁]
    [TopologicalSpace X₂] [TopologicalSpace X₃] [TopologicalSpace X₄] {A₁ : Set X₁} {A₂ : Set X₂}
    {A₃ : Set X₃} {A₄ : Set X₄} {f : C(X₁, X₂)} {g : C(X₂, X₄)} {f' : C(X₁, X₃)} {g' : C(X₃, X₄)}
    (h : g.comp f = g'.comp f') (hf : MapsTo f A₁ A₂) (hg : MapsTo g A₂ A₄) (hf' : MapsTo f' A₁ A₃)
    (hg' : MapsTo g' A₃ A₄) (n : ℕ) (a : PairH k X₄ A₄ n) :
    pairPull f hf n (pairPull g hg n a) = pairPull f' hf' n (pairPull g' hg' n a) := by
  rw [pairPull_pairPull, pairPull_pairPull]
  exact LinearMap.congr_fun (pairPull_congr h _ _ n) a

theorem mapsTo_tubeMap_fst (g : C(Y', Y)) : MapsTo (tubeMap Q ρ g)
    (tubeFst (Q.comp g) ρ ⁻¹' imageBundleCompl (Q.comp g)) (tubeFst Q ρ ⁻¹' imageBundleCompl Q) :=
  fun _ h ↦ h

theorem mapsTo_tubeMap_snd (g : C(Y', Y)) : MapsTo (tubeMap Q ρ g)
    (tubeSnd (Q.comp g) ρ ⁻¹' imageBundleCompl (Q.comp g)) (tubeSnd Q ρ ⁻¹' imageBundleCompl Q) :=
  fun _ h ↦ h

/-- The class `Θ_u ⌣ Θ_w` is natural. -/
theorem pairPull_tubeClass (g : C(Y', Y)) (Θ : PairH ℝ (imageBundle Q) (imageBundleCompl Q) r) :
    pairPull (tubeMap Q ρ g) (mapsTo_tubeMap g) (r + r) (tubeClass ρ Θ) =
      tubeClass ρ (pairPull (bundleMap Q g) (mapsTo_bundleMap g) r Θ) := by
  have h₁ : pairPull (tubeMap Q ρ g) (mapsTo_tubeMap_fst g) r
      (pairPull (tubeFst Q ρ) (mapsTo_preimage' _ _) r Θ) =
        pairPull (tubeFst (Q.comp g) ρ) (mapsTo_preimage' _ _) r
          (pairPull (bundleMap Q g) (mapsTo_bundleMap g) r Θ) :=
    pairPull_square (tubeFst_comp_tubeMap g) _ _ _ _ r Θ
  have h₂ : pairPull (tubeMap Q ρ g) (mapsTo_tubeMap_snd g) r
      (pairPull (tubeSnd Q ρ) (mapsTo_preimage' _ _) r Θ) =
        pairPull (tubeSnd (Q.comp g) ρ) (mapsTo_preimage' _ _) r
          (pairPull (bundleMap Q g) (mapsTo_bundleMap g) r Θ) :=
    pairPull_square (tubeSnd_comp_tubeMap g) _ _ _ _ r Θ
  unfold tubeClass
  rw [← h₁, ← h₂]
  exact pairPull_unionCup (isOpen_imageBundleCompl.preimage (tubeFst (Q.comp g) ρ).continuous)
    (isOpen_imageBundleCompl.preimage (tubeSnd (Q.comp g) ρ).continuous)
    (isOpen_imageBundleCompl.preimage (tubeFst Q ρ).continuous)
    (isOpen_imageBundleCompl.preimage (tubeSnd Q ρ).continuous) rfl (tubeMap Q ρ g)
    (mapsTo_tubeMap_fst g) (mapsTo_tubeMap_snd g) _ _

/-! ### The part of the tube outside a radius -/

/-- The part `‖u‖² + ‖w‖² > R²` of the tube. -/
def tubeFar (Q : C(Y, V →L[ℝ] V)) (ρ R : ℝ) : Set (doubleTube Q ρ) :=
  {z | R ^ 2 < ‖z.1.2.1‖ ^ 2 + ‖z.1.2.2‖ ^ 2}

theorem isOpen_tubeFar : IsOpen (tubeFar Q ρ R) := isOpen_lt continuous_const (by fun_prop)

theorem tubeFar_subset : tubeFar Q ρ R ⊆ tubeCompl Q ρ := fun z hz ↦ by
  by_contra h
  have h₁ : z.1.2.1 = 0 := by_contra fun h' ↦ h (.inl h')
  have h₂ : z.1.2.2 = 0 := by_contra fun h' ↦ h (.inr h')
  have h₃ : R ^ 2 < ‖z.1.2.1‖ ^ 2 + ‖z.1.2.2‖ ^ 2 := hz
  rw [h₁, h₂, norm_zero, zero_pow two_ne_zero, add_zero] at h₃
  exact absurd h₃ (not_lt.2 (sq_nonneg R))

/-- The family on `ν` that pulls `ν` back to its total space. -/
abbrev overBundle (Q : C(Y, V →L[ℝ] V)) : C(imageBundle Q, V →L[ℝ] V) :=
  Q.comp (imageBundleProj Q)

/-- The nonzero vectors of `ν ⊕ ν`. -/
def doubleCompl (Q : C(Y, V →L[ℝ] V)) : Set (imageBundle (overBundle Q)) :=
  imageBundleProj (overBundle Q) ⁻¹' imageBundleCompl Q ∪ imageBundleCompl (overBundle Q)

/-- The inclusion of the tube in `ν ⊕ ν`. -/
def tubeIncl (Q : C(Y, V →L[ℝ] V)) (ρ : ℝ) : C(doubleTube Q ρ, imageBundle (overBundle Q)) :=
  ⟨fun z ↦ ⟨(⟨(z.1.1, z.1.2.1), z.2.1⟩, z.1.2.2), z.2.2.1⟩, by fun_prop⟩

theorem mapsTo_tubeIncl : MapsTo (tubeIncl Q ρ) (tubeFar Q ρ R) (doubleCompl Q) :=
  fun _ h ↦ tubeFar_subset h

/-- The norm `(‖u‖² + ‖w‖²)^{1/2}`. -/
def norm₂ (v : V × V) : ℝ := √(‖v.1‖ ^ 2 + ‖v.2‖ ^ 2)

omit [NormedSpace ℝ V] in
theorem continuous_norm₂ : Continuous (norm₂ : V × V → ℝ) := by unfold norm₂; fun_prop

omit [NormedSpace ℝ V] in
theorem norm₂_sq (v : V × V) : norm₂ v ^ 2 = ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 := Real.sq_sqrt (by positivity)

omit [NormedSpace ℝ V] in
theorem norm₂_nonneg (v : V × V) : 0 ≤ norm₂ v := Real.sqrt_nonneg _

theorem norm₂_smul {s : ℝ} (hs : 0 ≤ s) (v : V × V) : norm₂ (s • v) = s * norm₂ v := by
  refine (sq_eq_sq₀ (norm₂_nonneg _) (mul_nonneg hs (norm₂_nonneg _))).1 ?_
  rw [mul_pow, norm₂_sq, norm₂_sq, Prod.smul_fst, Prod.smul_snd, norm_smul, norm_smul,
    Real.norm_of_nonneg hs]
  ring

omit [NormedSpace ℝ V] in
theorem norm₂_pos {v : V × V} (h : v.1 ≠ 0 ∨ v.2 ≠ 0) : 0 < norm₂ v := by
  refine Real.sqrt_pos.2 ?_
  rcases h with h | h
  · have := norm_pos_iff.2 h
    positivity
  · have := norm_pos_iff.2 h
    positivity

/-- The pair of the tube and its part outside a radius has the cohomology of the pair of `ν ⊕ ν` and
its nonzero vectors. -/
theorem bijective_pairPull_tubeIncl {k : Type} [Field k] (hR : 0 ≤ R) (hRρ : R < ρ) (n : ℕ) :
    Bijective (pairPull (k := k) (tubeIncl Q ρ) (mapsTo_tubeIncl (R := R)) n) := by
  have hρ : 0 < ρ := hR.trans_lt hRρ
  refine bijective_pairPull_of_bijective _ _ (fun n ↦ ?_) (fun n ↦ ?_) n
  · have h₁ := bijective_absPull_tubeFst (Q := Q) (k := k) hρ n
    have h₂ := bijective_absPull_of_homotopyEquiv (k := k) (imageBundleEquiv (overBundle Q)) n
    have h : ⇑(absPull (k := k) (tubeFst Q ρ) n) =
        absPull (tubeIncl Q ρ) n ∘ absPull (imageBundleEquiv (overBundle Q)).toFun n :=
      funext fun a ↦ (absPull_absPull (tubeIncl Q ρ) (imageBundleProj (overBundle Q)) n a).symm
    rw [h] at h₁
    exact (Bijective.of_comp_iff _ h₂).1 h₁
  · let c := (R + ρ) / 2
    have hc : 0 < c := by unfold c; linarith
    have hcR : R < c := by unfold c; linarith
    have hcρ : c < ρ := by unfold c; linarith
    -- the vectors in both spaces
    let v (z : imageBundle (overBundle Q)) : V × V := (z.1.1.1.2, z.1.2)
    have hv : Continuous v := by unfold v; fun_prop
    have hpos (z : doubleCompl Q) : 0 < norm₂ (v z.1) := norm₂_pos z.2
    let f (t : ℝ) (z : doubleCompl Q) : ℝ := radialFactor c t (norm₂ (v z.1))
    have hf (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (z) : 0 < f t z :=
      radialFactor_pos hc (hpos z) h₀ h₁
    have hfn (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (z) :
        norm₂ (f t z • v z.1) = (1 - t) * norm₂ (v z.1) + t * c := by
      rw [norm₂_smul (hf t h₀ h₁ z).le, radialFactor_mul (hpos z)]
    have hfc {X : Type} [TopologicalSpace X] {t : X → ℝ} {z : X → doubleCompl Q}
        (ht : Continuous t) (hz : Continuous z) : Continuous fun x ↦ f (t x) (z x) := by
      unfold f radialFactor
      have h₁ : Continuous fun x ↦ norm₂ (v (z x).1) :=
        continuous_norm₂.comp (hv.comp (continuous_subtype_val.comp hz))
      exact (continuous_const.sub ht).add (ht.mul (continuous_const.div h₁ fun x ↦ (hpos _).ne'))
    -- the deformation of the nonzero vectors
    let G : C(I × doubleCompl Q, doubleCompl Q) :=
      ⟨fun x ↦ ⟨⟨(⟨(x.2.1.1.1.1.1, f x.1 x.2 • x.2.1.1.1.1.2), map_smul_eq x.2.1.1.1.2 _⟩,
          f x.1 x.2 • x.2.1.1.2), map_smul_eq x.2.1.2 _⟩, by
        have h := (hf x.1 x.1.2.1 x.1.2.2 x.2).ne'
        exact x.2.2.imp (fun h' ↦ smul_ne_zero h h') fun h' ↦ smul_ne_zero h h'⟩, by
        have h := hfc (X := I × doubleCompl Q) (t := fun x ↦ (x.1 : ℝ)) (z := Prod.snd)
          (by fun_prop) continuous_snd
        fun_prop⟩
    have hfar (x : I × doubleCompl Q) (hx : x.1 = 1 ∨ R < norm₂ (v x.2.1) ∧ norm₂ (v x.2.1) < ρ) :
        R < norm₂ (f x.1 x.2 • v x.2.1) ∧ norm₂ (f x.1 x.2 • v x.2.1) < ρ := by
      rw [hfn _ x.1.2.1 x.1.2.2]
      rcases hx with hx | ⟨h₁, h₂⟩
      · rw [hx]
        simp [hcR, hcρ]
      · have h₃ := x.1.2.1
        have h₄ := x.1.2.2
        constructor
        · nlinarith [mul_nonneg h₃ (sub_pos.2 hcR).le, mul_nonneg (sub_nonneg.2 h₄)
            (sub_pos.2 h₁).le]
        · nlinarith [mul_nonneg h₃ (sub_pos.2 hcρ).le, mul_nonneg (sub_nonneg.2 h₄)
            (sub_pos.2 h₂).le]
    have hmem {y : Y} {u w : V} (hu : Q y u = u) (hw : Q y w = w)
        (h : R < norm₂ (u, w) ∧ norm₂ (u, w) < ρ) : ∃ h' : (y, u, w) ∈ doubleTube Q ρ,
          (⟨_, h'⟩ : doubleTube Q ρ) ∈ tubeFar Q ρ R := by
      have h₁ := pow_lt_pow_left₀ h.1 hR two_ne_zero
      have h₂ := pow_lt_pow_left₀ h.2 (norm₂_nonneg _) two_ne_zero
      rw [norm₂_sq] at h₁ h₂
      exact ⟨⟨hu, hw, h₂⟩, h₁⟩
    let e := restrictSub (tubeIncl Q ρ) (mapsTo_tubeIncl (Q := Q) (ρ := ρ) (R := R))
    have hK (x : I × doubleCompl Q) (hx : x.1 = 1 ∨ R < norm₂ (v x.2.1) ∧ norm₂ (v x.2.1) < ρ) :=
      hmem (map_smul_eq x.2.1.1.1.2 (f x.1 x.2)) (map_smul_eq x.2.1.2 (f x.1 x.2)) (hfar x hx)
    let g : C(doubleCompl Q, tubeFar Q ρ R) :=
      ⟨fun z ↦ ⟨⟨_, (hK (1, z) (.inl rfl)).choose⟩, (hK (1, z) (.inl rfl)).choose_spec⟩, by
        have h := hfc (X := doubleCompl Q) (t := fun _ ↦ 1) (z := id) continuous_const continuous_id
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        change Continuous fun z : doubleCompl Q ↦
          (z.1.1.1.1.1, f 1 z • z.1.1.1.1.2, f 1 z • z.1.1.2)
        fun_prop⟩
    have hin (z : tubeFar Q ρ R) : R < norm₂ (v (e z).1) ∧ norm₂ (v (e z).1) < ρ := by
      have h₁ : R ^ 2 < norm₂ (v (e z).1) ^ 2 := by rw [norm₂_sq]; exact z.2
      have h₂ : norm₂ (v (e z).1) ^ 2 < ρ ^ 2 := by rw [norm₂_sq]; exact z.1.2.2.2
      exact ⟨lt_of_pow_lt_pow_left₀ 2 (norm₂_nonneg _) h₁, lt_of_pow_lt_pow_left₀ 2 hρ.le h₂⟩
    let H₁ : (ContinuousMap.id (tubeFar Q ρ R)).Homotopy (g.comp e) :=
      { toFun := fun x ↦ ⟨⟨_, (hK (x.1, e x.2) (.inr (hin x.2))).choose⟩,
          (hK (x.1, e x.2) (.inr (hin x.2))).choose_spec⟩
        continuous_toFun := by
          have h := hfc (X := I × tubeFar Q ρ R) (t := fun x ↦ (x.1 : ℝ)) (z := fun x ↦ e x.2)
            (by fun_prop) (by fun_prop)
          refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
          change Continuous fun x : I × tubeFar Q ρ R ↦
            (x.2.1.1.1, f x.1 (e x.2) • x.2.1.1.2.1, f x.1 (e x.2) • x.2.1.1.2.2)
          fun_prop
        map_zero_left := fun z ↦ Subtype.ext (Subtype.ext (by simp [f, radialFactor]; rfl))
        map_one_left := fun z ↦ rfl }
    let H₂ : (ContinuousMap.id (doubleCompl Q)).Homotopy (e.comp g) :=
      { toFun := G
        continuous_toFun := G.continuous
        map_zero_left := fun z ↦ by
          refine Subtype.ext (Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl ?_)) ?_))
          · change f 0 z • _ = _
            simp [f, radialFactor]
          · change f 0 z • _ = _
            simp [f, radialFactor]
        map_one_left := fun z ↦ rfl }
    exact bijective_absPull_of_homotopyEquiv ⟨e, g, ⟨H₁.symm⟩, ⟨H₂.symm⟩⟩ n

section Thom

theorem bijective_of_eq {α β : Type*} {f g : α → β} (hf : Bijective f) (h : ∀ x, g x = f x) :
    Bijective g := (funext h : g = f) ▸ hf

variable [FiniteDimensional ℝ V] (hQ : ∀ y, IsIdempotentElem (Q y)) (hF : 2 ≤ finrank ℝ F)
  (hr : ∀ y, finrank ℝ (Q y : V →ₗ[ℝ] V).range = finrank ℝ F)
  {Θ : PairH ℝ (imageBundle Q) (imageBundleCompl Q) (finrank ℝ F)} (hΘ : IsNonzeroOnFibres F Θ)

/-- The class `Θ_u ⌣ Θ_w` of the pair of `ν ⊕ ν` and its nonzero vectors. -/
def doubleClass (Θ : PairH ℝ (imageBundle Q) (imageBundleCompl Q) r) :
    PairH ℝ (imageBundle (overBundle Q)) (doubleCompl Q) (r + r) :=
  unionCup (isOpen_imageBundleCompl.preimage (imageBundleProj (overBundle Q)).continuous)
    isOpen_imageBundleCompl rfl
    (pairPull (imageBundleProj (overBundle Q)) (mapsTo_preimage' _ _) r Θ)
    (pairPull (bundleMap Q (imageBundleProj Q)) (mapsTo_bundleMap _) r Θ)

include hQ hF hr hΘ in
/-- **The Thom isomorphism of `ν ⊕ ν`.** -/
theorem bijective_cupPull_doubleClass (h : p + (finrank ℝ F + finrank ℝ F) = n) :
    Bijective (cupPull (doubleCompl Q)
      ((imageBundleProj Q).comp (imageBundleProj (overBundle Q))) h (doubleClass Θ)) := by
  obtain ⟨i, hi⟩ : ∃ i, p + finrank ℝ F = i + 1 := ⟨p + finrank ℝ F - 1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hu := hΘ.bundleMap (imageBundleProj Q)
  let ι : C(imageBundleCompl Q, imageBundle Q) := ⟨Subtype.val, continuous_subtype_val⟩
  let j := bundleMap (overBundle Q) ι
  have hj : IsEmbedding j := by
    refine IsEmbedding.of_comp j.continuous continuous_subtype_val ?_
    exact (IsEmbedding.subtypeVal.prodMap (IsEmbedding.id (X := V))).comp .subtypeVal
  have hj' : range j = imageBundleProj (overBundle Q) ⁻¹' imageBundleCompl Q := by
    ext z
    exact ⟨by rintro ⟨z, rfl⟩; exact z.1.1.2, fun hz ↦ ⟨⟨(⟨z.1.1, hz⟩, z.1.2), z.2⟩, rfl⟩⟩
  have h₀ (p n : ℕ) (h : p + finrank ℝ F = n) := bijective_cupPull_imageBundle
    (Q := overBundle Q) (fun y ↦ hQ _) hF (fun y ↦ hr _) hu h
  have h₀' (p n : ℕ) (h : p + finrank ℝ F = n) := bijective_cupPull_imageBundle
    (Q := (overBundle Q).comp ι) (fun y ↦ hQ _) hF (fun y ↦ hr _) (hu.bundleMap ι) h
  have hq : ι.comp (imageBundleProj ((overBundle Q).comp ι)) =
    (imageBundleProj (overBundle Q)).comp j := rfl
  have h₁ := bijective_unionCup_of_bijective (imageBundleProj (overBundle Q))
    (isOpen_imageBundleCompl (Q := Q)) (isOpen_imageBundleCompl (Q := overBundle Q)) (ι := ι)
    (j := j) (q' := imageBundleProj ((overBundle Q).comp ι)) .subtypeVal Subtype.range_val hj
    hj' hq _ (by omega) h₀ h₀' (i := i) (n := n) (by omega)
  refine bijective_of_eq (h₁.comp (bijective_cupPull_imageBundle hQ hF hr hΘ hi)) fun x ↦ ?_
  exact (unionCup_pairPull_cupPull isOpen_imageBundleCompl isOpen_imageBundleCompl
    (imageBundleProj (overBundle Q)) (imageBundleProj Q) hi _ rfl h Θ _ x).symm

omit [FiniteDimensional ℝ V] in
theorem pairPull_doubleClass (Θ : PairH ℝ (imageBundle Q) (imageBundleCompl Q) r) :
    pairPull (tubeIncl Q ρ) (mapsTo_tubeIncl (R := R)) (r + r) (doubleClass Θ) =
      res tubeFar_subset (r + r) (tubeClass ρ Θ) := by
  have h₁ := pairPull_unionCup (isOpen_imageBundleCompl.preimage (tubeFst Q ρ).continuous)
    (isOpen_imageBundleCompl.preimage (tubeSnd Q ρ).continuous)
    (isOpen_imageBundleCompl.preimage (imageBundleProj (overBundle Q)).continuous)
    isOpen_imageBundleCompl rfl (tubeIncl Q ρ) (fun _ h ↦ h) (fun _ h ↦ h)
    (pairPull (imageBundleProj (overBundle Q)) (mapsTo_preimage' _ _) r Θ)
    (pairPull (bundleMap Q (imageBundleProj Q)) (mapsTo_bundleMap _) r Θ)
  have h₂ : pairPull (tubeIncl Q ρ) (fun _ h ↦ h) (r + r) (doubleClass Θ) = tubeClass ρ Θ := by
    refine h₁.trans ?_
    unfold tubeClass
    exact congrArg₂ (fun a b ↦ unionCup _ _ rfl a b) (pairPull_pairPull _ _ _ _ r Θ)
      (pairPull_pairPull _ _ _ _ r Θ)
  rw [← h₂]
  exact (res_pairPull (tubeIncl Q ρ) (fun _ h ↦ h) tubeFar_subset (r + r) (doubleClass Θ)).symm

include hQ hF hr hΘ in
/-- **The Thom isomorphism of the tube of `ν ⊕ ν`** relative to its part outside a radius. -/
theorem bijective_cupPull_far (hR : 0 ≤ R) (hRρ : R < ρ)
    (h : p + (finrank ℝ F + finrank ℝ F) = n) :
    Bijective (cupPull (tubeFar Q ρ R) (tubeProj Q ρ) h
      (res tubeFar_subset _ (tubeClass ρ Θ))) := by
  refine bijective_of_eq ((bijective_pairPull_tubeIncl hR hRρ n).comp
    (bijective_cupPull_doubleClass hQ hF hr hΘ h)) fun x ↦ Eq.symm ?_
  refine (pairPull_cupPull (tubeIncl Q ρ) (mapsTo_tubeIncl (R := R)) _ h (doubleClass Θ) x).trans ?_
  rw [pairPull_doubleClass]
  rfl

include hQ hF hr hΘ in
/-- **The Thom isomorphism of the tube over a pair `(Y, S)`.** -/
theorem bijective_unionCup_far (hR : 0 ≤ R) (hRρ : R < ρ) {S : Set Y} (hS : IsOpen S)
    (h : i + 1 + (finrank ℝ F + finrank ℝ F) = n + 1) :
    Bijective fun a : PairH ℝ Y S (i + 1) ↦ unionCup (hS.preimage (tubeProj Q ρ).continuous)
      (isOpen_tubeFar (R := R)) h (pairPull (tubeProj Q ρ) (mapsTo_preimage' _ S) (i + 1) a)
        (res tubeFar_subset _ (tubeClass ρ Θ)) := by
  let ι : C(S, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  let j := tubeMap Q ρ ι
  have hj : IsEmbedding j := by
    refine IsEmbedding.of_comp j.continuous continuous_subtype_val ?_
    exact (IsEmbedding.subtypeVal.prodMap (IsEmbedding.id (X := V × V))).comp .subtypeVal
  refine bijective_unionCup_of_bijective (tubeProj Q ρ) hS isOpen_tubeFar (ι := ι)
    (j := j) (q' := tubeProj (Q.comp ι) ρ) .subtypeVal Subtype.range_val hj
    (by
      ext z
      exact ⟨by rintro ⟨z, rfl⟩; exact z.1.1.2, fun hz ↦ ⟨⟨(⟨z.1.1, hz⟩, z.1.2), z.2⟩, rfl⟩⟩)
    rfl _ (by omega) (fun p n h ↦ bijective_cupPull_far hQ hF hr hΘ hR hRρ h) (fun p n h ↦ ?_) h
  have h₁ := bijective_cupPull_far (Q := Q.comp ι) (fun y ↦ hQ _) hF (fun y ↦ hr _)
    (hΘ.bundleMap ι) hR hRρ h
  have h₂ : pairPull j (mapsTo_preimage' j (tubeFar Q ρ R)) _ (res tubeFar_subset _
      (tubeClass ρ Θ)) = res tubeFar_subset _
        (tubeClass ρ (pairPull (bundleMap Q ι) (mapsTo_bundleMap ι) _ Θ)) := by
    rw [← pairPull_tubeClass]
    exact (pairPull_res _ _ _ _ _).trans (res_pairPull _ (mapsTo_tubeMap ι) _ _ _).symm
  rw [h₂]
  exact h₁

end Thom

end TopComb.InvolutionSignature
