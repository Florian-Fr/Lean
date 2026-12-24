module

public import TopComb.KTheory.EquivariantDegrees.DegreeGroups
public import TopComb.KTheory.EquivariantPairs.TwistedBundles

/-!
# Restriction of equivariant K-theory to the zero set of a map to a representation

Let `G` be a finite group, `χ : G → ℂˣ` a homomorphism with one-dimensional representation `L_χ` and
`f : X → L_χ` a `G`-map on a normal `G`-space `X`, with zero set `A`. The Euler class of `L_χ` is
`1 - [L_χ]`.

* `TopComb.BurnsideRing.lineClass_smul_of_pull_eq_zero`: if `x ∈ K_G(X)` restricts to zero on `A`,
  then `(1 - [L_χ]) x = 0`.
* `TopComb.BurnsideRing.exists_pull_eq_sub_lineClass_smul`: if `y ∈ K_G(A)`, then `(1 - [L_χ]) y` is
  the restriction of an element of `K_G(X)`.

Both follow from explicit matrices. Let `φ : E → F` and `ψ : F → E` be morphisms which are inverse
to each other on `A`. After a change of `f` the quotients `(1 - ψφ)/f` and `(1 - φψ)/f` are
continuous, and the matrix with the rows `(φ, (1 - φψ)/f)`, `(f, -ψ)` is an isomorphism
`E ⊕ (F ⊗ L_χ) ≅ F ⊕ (E ⊗ L_χ)`. For the second statement let `p` be a morphism of a product bundle
`V` which is an idempotent on `A`. The matrix with the rows `(p, (p - p²)/f)`, `(f, 1 - p)` is an
idempotent of `V ⊕ (V ⊗ L_χ)`.

These statements imply the localization theorem in degree zero, without exact sequences. Compare
T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, III.(3.8), and G. Segal, *Equivariant
K-theory*, Publ. Math. IHÉS 34 (1968), §4.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology TopComb.ExteriorCharacters
open scoped Classical

namespace TopComb.BurnsideRing

universe u v w

theorem MatrixContinuous.smul_fun {X : Type*} [TopologicalSpace X] {H : Type*} [AddCommGroup H]
    [Module ℂ H] {c : X → ℂ} {m : X → H} (hc : Continuous c) (hm : MatrixContinuous m) :
    MatrixContinuous fun x ↦ c x • m x := fun l ↦ by
  simp only [map_smul, smul_eq_mul]
  exact hc.mul (hm l)

theorem MatrixContinuous.prodMk {X : Type*} [TopologicalSpace X] {H K : Type*} [AddCommGroup H]
    [Module ℂ H] [AddCommGroup K] [Module ℂ K] {m : X → H} {n : X → K} (hm : MatrixContinuous m)
    (hn : MatrixContinuous n) : MatrixContinuous fun x ↦ (m x, n x) := fun l ↦ by
  refine ((hm (l.comp (LinearMap.inl ℂ H K))).add (hn (l.comp (LinearMap.inr ℂ H K)))).congr
    fun x ↦ ?_
  change l (m x, 0) + l (0, n x) = l (m x, n x)
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]

/-! ### Splittings of idempotents -/

section Splitting

variable {C : Type*} [Category* C] [Preadditive C] {E F W T D : C}

/-- If `E` and `F` are the images of the idempotents `q` and `1 - q` of `W`, then `W ≅ E ⊕ F`. -/
def isoOfComplement [HasBinaryBiproducts C] {q : W ⟶ W} {a : E ⟶ W} {b : W ⟶ E} (hab : a ≫ b = 𝟙 E)
    (hba : b ≫ a = q) {j : F ⟶ W} {k : W ⟶ F} (hj : j ≫ k = 𝟙 F) (hk : k ≫ j = 𝟙 W - q) :
    W ≅ E ⊞ F where
  hom := biprod.lift b k
  inv := biprod.desc a j
  hom_inv_id := by rw [biprod.lift_desc, hba, hk, add_sub_cancel]
  inv_hom_id := by
    have h1 : a ≫ k = 0 := by
      have : a ≫ (k ≫ j) ≫ k = 0 := by
        rw [hk, ← hba, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.assoc,
          reassoc_of% hab, sub_self]
      rwa [Category.assoc, hj, Category.comp_id] at this
    have h2 : j ≫ b = 0 := by
      have : j ≫ (k ≫ j) ≫ b = 0 := by
        rw [hk, ← hba, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.assoc,
          hab, Category.comp_id, sub_self]
      rwa [Category.assoc, reassoc_of% hj] at this
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [h1, h2, hj, hab]

/-- If `D` is the direct sum of `W` and `T`, then the splittings of idempotents `q` of `W` and `r`
of `T` define a splitting of the idempotent `q ⊕ r` of `D`. -/
theorem exists_splitting_sum [HasBinaryBiproducts C] {il : W ⟶ D} {pl : D ⟶ W} {ir : T ⟶ D}
    {pr : D ⟶ T} (h1 : il ≫ pl = 𝟙 W) (h2 : il ≫ pr = 0) (h3 : ir ≫ pl = 0) (h4 : ir ≫ pr = 𝟙 T)
    {q : W ⟶ W} {a : E ⟶ W} {b : W ⟶ E} (hab : a ≫ b = 𝟙 E) (hba : b ≫ a = q) {r : T ⟶ T}
    {j : F ⟶ T} {k : T ⟶ F} (hj : j ≫ k = 𝟙 F) (hk : k ≫ j = r) :
    ∃ (a' : E ⊞ F ⟶ D) (b' : D ⟶ E ⊞ F), a' ≫ b' = 𝟙 _ ∧
      b' ≫ a' = pl ≫ q ≫ il + pr ≫ r ≫ ir := by
  refine ⟨biprod.desc (a ≫ il) (j ≫ ir), biprod.lift (pl ≫ b) (pr ≫ k), ?_, ?_⟩
  · apply biprod.hom_ext' <;> apply biprod.hom_ext
    · simp [reassoc_of% h1, hab]
    · simp [reassoc_of% h2]
    · simp [reassoc_of% h3]
    · simp [reassoc_of% h4, hj]
  · rw [biprod.lift_desc, ← hba, ← hk]
    simp only [Category.assoc]

end Splitting

variable {G : Type u} [Group G] {X : Type v} [TopologicalSpace X] [MulAction G X]

open ContinuousBundle

section Matrices

variable {χ : G →* ℂˣ} {f : X → ℂ} (hf : Continuous f) (hχ : ∀ g x, f (g • x) = χ g * f x)

include hχ in
omit [TopologicalSpace X] in
theorem mul_inv_smul (g : G) (x : X) : (χ g : ℂ) * (f (g • x))⁻¹ = (f x)⁻¹ := by
  rw [hχ, mul_inv, mul_inv_cancel_left₀ (Units.ne_zero _)]

/-- The multiplication by a `G`-map `f : X → L_χ`, as a morphism `E → E ⊗ L_χ`. -/
def mulMap (E : ContinuousBundle G X) : E ⟶ twist χ E :=
  scaleTo χ (𝟙 E) f hχ (MatrixContinuous.smul_fun hf (matrixContinuous_ambientFun _))

/-- The quotient `u / f` of a morphism `u : E → F` by a `G`-map `f : X → L_χ`, as a morphism
`E ⊗ L_χ → F`. -/
def divMap {E F : ContinuousBundle G X} (u : E ⟶ F)
    (hu : MatrixContinuous fun x ↦ (f x)⁻¹ • ambientFun u x) : twist χ E ⟶ F :=
  scaleFrom χ u (fun x ↦ (f x)⁻¹) (mul_inv_smul hχ) hu

variable {E F H : ContinuousBundle G X}

theorem mulMap_divMap (u : E ⟶ F) (hu : MatrixContinuous fun x ↦ (f x)⁻¹ • ambientFun u x)
    (h0 : ∀ x, f x = 0 → onFibre u x = 0) : mulMap hf hχ E ≫ divMap hχ u hu = u := by
  refine hom_ext_onFibre fun x ↦ ?_
  change (f x • 𝟙 _) ≫ ((f x)⁻¹ • onFibre u x) = _
  by_cases hx : f x = 0
  · rw [h0 x hx, smul_zero, comp_zero]
  · rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, mul_inv_cancel₀ hx,
      one_smul]

theorem divMap_mulMap (u : E ⟶ F) (hu : MatrixContinuous fun x ↦ (f x)⁻¹ • ambientFun u x)
    (h0 : ∀ x, f x = 0 → onFibre u x = 0) : divMap hχ u hu ≫ mulMap hf hχ F = twistMap χ u := by
  refine hom_ext_onFibre fun x ↦ ?_
  change ((f x)⁻¹ • onFibre u x) ≫ (f x • 𝟙 _) = onFibre u x
  by_cases hx : f x = 0
  · rw [h0 x hx, smul_zero, zero_comp]
  · rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, inv_mul_cancel₀ hx,
      one_smul]

theorem mulMap_naturality (u : E ⟶ F) :
    u ≫ mulMap hf hχ F = mulMap hf hχ E ≫ twistMap χ u := by
  refine hom_ext_onFibre fun x ↦ ?_
  change onFibre u x ≫ (f x • 𝟙 _) = (f x • 𝟙 _) ≫ onFibre u x
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

theorem divMap_comp_eq (u : E ⟶ E) (hu : MatrixContinuous fun x ↦ (f x)⁻¹ • ambientFun u x)
    (v : F ⟶ F) (hv : MatrixContinuous fun x ↦ (f x)⁻¹ • ambientFun v x) (w : E ⟶ F)
    (h : u ≫ w = w ≫ v) : divMap hχ u hu ≫ w = twistMap χ w ≫ divMap hχ v hv := by
  refine hom_ext_onFibre fun x ↦ ?_
  have h1 := congrArg (fun m ↦ onFibre m x) h
  change onFibre u x ≫ onFibre w x = onFibre w x ≫ onFibre v x at h1
  change ((f x)⁻¹ • onFibre u x) ≫ onFibre w x = onFibre w x ≫ ((f x)⁻¹ • onFibre v x)
  rw [Linear.smul_comp, Linear.comp_smul, h1]

theorem twistMap_comp (u : E ⟶ F) (v : F ⟶ H) :
    twistMap χ (u ≫ v) = twistMap χ u ≫ twistMap χ v := rfl

theorem twistMap_id : twistMap χ (𝟙 E) = 𝟙 (twist χ E) := rfl

theorem twistMap_add (u v : E ⟶ F) : twistMap χ (u + v) = twistMap χ u + twistMap χ v := rfl

theorem twistMap_sub (u v : E ⟶ F) : twistMap χ (u - v) = twistMap χ u - twistMap χ v := by
  rw [sub_eq_add_neg, twistMap_add, sub_eq_add_neg]
  rfl

/-- The matrix with the rows `(φ, (1 - φψ)/f)` and `(f, -ψ)`. -/
def clutchHom (φ : E ⟶ F) (ψ : F ⟶ E)
    (h : MatrixContinuous fun x ↦ (f x)⁻¹ • ambientFun (𝟙 F - ψ ≫ φ) x) :
    E ⊞ twist χ F ⟶ F ⊞ twist χ E :=
  biprod.desc (biprod.lift φ (mulMap hf hχ E))
    (biprod.lift (divMap hχ (𝟙 F - ψ ≫ φ) h) (-twistMap χ ψ))

theorem clutchHom_comp (φ : E ⟶ F) (ψ : F ⟶ E)
    (h : MatrixContinuous fun x ↦ (f x)⁻¹ • ambientFun (𝟙 F - ψ ≫ φ) x)
    (h' : MatrixContinuous fun x ↦ (f x)⁻¹ • ambientFun (𝟙 E - φ ≫ ψ) x)
    (h0 : ∀ x, f x = 0 → onFibre (𝟙 F - ψ ≫ φ) x = 0)
    (h0' : ∀ x, f x = 0 → onFibre (𝟙 E - φ ≫ ψ) x = 0) :
    clutchHom hf hχ φ ψ h ≫ clutchHom hf hχ ψ φ h' = 𝟙 _ := by
  have h1 := mulMap_divMap hf hχ _ h' h0'
  have h2 := divMap_mulMap hf hχ _ h h0
  have h3 := mulMap_naturality hf hχ φ
  have h4 : divMap hχ (𝟙 F - ψ ≫ φ) h ≫ ψ = twistMap χ ψ ≫ divMap hχ (𝟙 E - φ ≫ ψ) h' :=
    divMap_comp_eq hχ _ _ _ _ _ (by
      rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
        Category.assoc])
  rw [twistMap_sub, twistMap_id, twistMap_comp] at h2
  unfold clutchHom
  apply biprod.hom_ext' <;> apply biprod.hom_ext
  · simp [h1]
  · simp [h3]
  · simp [h4]
  · simp [h2]

end Matrices

section Zeros

variable [Finite G] [ContinuousConstSMul G X] [NormalSpace X] {A : Type w} [TopologicalSpace A]
  [MulAction G A] {i : A →[G] X} (hi : IsClosedEmbedding i) {χ : G →* ℂˣ} {f : X → ℂ}
  (hf : Continuous f) (hχ : ∀ g x, f (g • x) = χ g * f x) (h0 : ∀ x, f x = 0 → x ∈ Set.range i)

include hf hχ h0 in
/-- Two bundles which are isomorphic over the zero set `A` of a `G`-map to `L_χ` satisfy
`E ⊕ (F ⊗ L_χ) ≅ F ⊕ (E ⊗ L_χ)`. -/
theorem nonempty_iso_twist (E F : ContinuousBundle G X)
    (e : (pull i hi.continuous).obj E ≅ (pull i hi.continuous).obj F) :
    Nonempty (E ⊞ twist χ F ≅ F ⊞ twist χ E) := by
  obtain ⟨φ, hφ⟩ := exists_pull_map_eq hi e.hom
  obtain ⟨ψ, hψ⟩ := exists_pull_map_eq hi e.inv
  have key {E F : ContinuousBundle G X} (φ : E ⟶ F) (ψ : F ⟶ E) (h : (pull i hi.continuous).map φ ≫
      (pull i hi.continuous).map ψ = 𝟙 _) (x : X) (hx : f x = 0) :
      onFibre (𝟙 E - φ ≫ ψ) x = 0 := by
    obtain ⟨a, rfl⟩ := h0 x hx
    have h1 := congrArg (fun m ↦ onFibre m a) h
    change onFibre φ (i a) ≫ onFibre ψ (i a) = 𝟙 _ at h1
    rw [onFibre_sub, onFibre_comp, onFibre_id, h1, sub_self]
  have hE := key φ ψ (by rw [hφ, hψ, e.hom_inv_id])
  have hF := key ψ φ (by rw [hφ, hψ, e.inv_hom_id])
  obtain ⟨f', hf', hχ', hz, hm⟩ := exists_rescaling hf hχ
    ((matrixContinuous_ambientFun (𝟙 E - φ ≫ ψ)).prodMk
      (matrixContinuous_ambientFun (𝟙 F - ψ ≫ φ))) fun x hx ↦ Prod.ext
        ((ambientFun_eq_zero_iff _ x).2 (hE x hx)) ((ambientFun_eq_zero_iff _ x).2 (hF x hx))
  have h1 : MatrixContinuous fun x ↦ (f' x)⁻¹ • ambientFun (𝟙 E - φ ≫ ψ) x :=
    hm.linear (LinearMap.fst ℂ _ _)
  have h2 : MatrixContinuous fun x ↦ (f' x)⁻¹ • ambientFun (𝟙 F - ψ ≫ φ) x :=
    hm.linear (LinearMap.snd ℂ _ _)
  exact ⟨⟨clutchHom hf' hχ' φ ψ h2, clutchHom hf' hχ' ψ φ h1,
    clutchHom_comp hf' hχ' φ ψ h2 h1 (fun x hx ↦ hF x ((hz x).1 hx)) fun x hx ↦ hE x ((hz x).1 hx),
    clutchHom_comp hf' hχ' ψ φ h1 h2 (fun x hx ↦ hE x ((hz x).1 hx))
      fun x hx ↦ hF x ((hz x).1 hx)⟩⟩

include hf hχ h0 in
/-- **If `x ∈ K_G(X)` restricts to zero on the zero set of a `G`-map `X → L_χ`, then
`[L_χ] x = x`.** -/
theorem lineClass_smul_of_pull_eq_zero {x : ContinuousK G X}
    (hx : pullContinuousK i hi.continuous x = 0) : lineClass χ • x = x := by
  obtain ⟨E, F, rfl⟩ := SplitK0.exists_eq_sub x
  rw [map_sub, sub_eq_zero] at hx
  obtain ⟨U, ⟨u⟩⟩ := exists_iso_pull_add i hi.continuous E F hx
  have := preservesBinaryBiproducts_of_preservesBiproducts (pull i hi.continuous)
  let T := (trivial G X).obj U
  let b (E : ContinuousBundle G X) : (pull i hi.continuous).obj (E ⊞ T) ≅
      (pull i hi.continuous).obj E ⊞ (trivial G A).obj U := (pull i hi.continuous).mapBiprod E T
  obtain ⟨e⟩ := nonempty_iso_twist hi hf hχ h0 (E ⊞ T) (F ⊞ T) (b E ≪≫ u ≪≫ (b F).symm)
  have h : (SplitK0.of ((E ⊞ T) ⊞ twist χ (F ⊞ T)) : ContinuousK G X) =
    SplitK0.of ((F ⊞ T) ⊞ twist χ (E ⊞ T)) := SplitK0.of_congr e
  simp only [SplitK0.of_biprod, of_twist, smul_add] at h
  rw [smul_sub]
  linear_combination -h

/-- The matrix with the rows `(p, (p - p²)/f)` and `(f, 1 - p)`. -/
def clutchIdem {W : ContinuousBundle G X} (p : W ⟶ W)
    (h : MatrixContinuous fun x ↦ (f x)⁻¹ • ambientFun (p - p ≫ p) x) :
    W ⊞ twist χ W ⟶ W ⊞ twist χ W :=
  biprod.desc (biprod.lift p (mulMap hf hχ W))
    (biprod.lift (divMap hχ (p - p ≫ p) h) (𝟙 _ - twistMap χ p))

omit [Finite G] [ContinuousConstSMul G X] [NormalSpace X] in
theorem clutchIdem_comp {W : ContinuousBundle G X} (p : W ⟶ W)
    (h : MatrixContinuous fun x ↦ (f x)⁻¹ • ambientFun (p - p ≫ p) x)
    (hz : ∀ x, f x = 0 → onFibre (p - p ≫ p) x = 0) :
    clutchIdem hf hχ p h ≫ clutchIdem hf hχ p h = clutchIdem hf hχ p h := by
  have h1 := mulMap_divMap hf hχ _ h hz
  have h2 := divMap_mulMap hf hχ _ h hz
  have h3 := mulMap_naturality hf hχ p
  have h4 : divMap hχ (p - p ≫ p) h ≫ p = twistMap χ p ≫ divMap hχ (p - p ≫ p) h :=
    divMap_comp_eq hχ _ _ _ _ _ (by
      rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc])
  rw [twistMap_sub, twistMap_comp] at h2
  unfold clutchIdem
  apply biprod.hom_ext' <;> apply biprod.hom_ext
  · simp [h1]
  · simp [h3]
  · simp [h4]
  · simp [h2]

include hf hχ h0 in
/-- **If `y ∈ K_G(A)` for the zero set `A` of a `G`-map `X → L_χ`, then `(1 - [L_χ]) y` is the
restriction of an element of `K_G(X)`.** -/
theorem exists_pull_eq_sub_lineClass_smul (hA : ∀ a, f (i a) = 0) (y : ContinuousK G A) :
    ∃ x : ContinuousK G X, pullContinuousK i hi.continuous x = y - lineClass χ • y := by
  have key (E : ContinuousBundle G A) : ∃ x : ContinuousK G X, pullContinuousK i hi.continuous x =
      SplitK0.of E - lineClass χ • SplitK0.of E := by
    let P := pull i hi.continuous
    have : P.Additive := inferInstanceAs (pull i hi.continuous).Additive
    let W := (trivial G X).obj E.ambient
    let c : E ⟶ P.obj W := E.inclusion
    let d : P.obj W ⟶ E := E.projection
    have hcd : c ≫ d = 𝟙 E := E.inclusion_projection
    let q : P.obj W ⟶ P.obj W := d ≫ c
    have hq : q ≫ q = q := by rw [Category.assoc, reassoc_of% hcd]
    obtain ⟨p, hp⟩ := exists_pull_map_eq hi q
    have hz (x : X) (hx : f x = 0) : onFibre (p - p ≫ p) x = 0 := by
      obtain ⟨a, rfl⟩ := h0 x hx
      have h1 : P.map (p - p ≫ p) = 0 := by
        rw [P.map_sub, P.map_comp, hp, hq, sub_self]
      exact congrArg (fun m ↦ onFibre m a) h1
    obtain ⟨f', hf', hχ', hz', hm⟩ := exists_rescaling hf hχ
      (matrixContinuous_ambientFun (p - p ≫ p)) fun x hx ↦
        (ambientFun_eq_zero_iff _ x).2 (hz x hx)
    let N := clutchIdem hf' hχ' p hm
    obtain ⟨B, a, b, hab, hba⟩ := IsIdempotentComplete.idempotents_split _ N
      (clutchIdem_comp hf' hχ' p hm fun x hx ↦ hz x ((hz' x).1 hx))
    obtain ⟨h1, h2⟩ := map_splitting P hab hba
    -- the restriction of the idempotent to `A`
    have hs : P.map (mulMap hf' hχ' W) = 0 := by
      refine hom_ext_onFibre fun z ↦ ?_
      change f' (i z) • 𝟙 _ = 0
      rw [(hz' _).2 (hA z), zero_smul]
      rfl
    have hr : P.map (divMap hχ' (p - p ≫ p) hm) = 0 := by
      refine hom_ext_onFibre fun z ↦ ?_
      change (f' (i z))⁻¹ • onFibre (p - p ≫ p) (i z) = 0
      rw [hz _ (hA z), smul_zero]
    obtain ⟨F, j, k, hj, hk⟩ := IsIdempotentComplete.idempotents_split _ _
      (Idempotents.idem_of_id_sub_idem q hq)
    let il : P.obj W ⟶ P.obj (W ⊞ twist χ W) := P.map biprod.inl
    let pl : P.obj (W ⊞ twist χ W) ⟶ P.obj W := P.map biprod.fst
    let ir : twist χ (P.obj W) ⟶ P.obj (W ⊞ twist χ W) :=
      P.map (biprod.inr : twist χ W ⟶ W ⊞ twist χ W)
    let pr : P.obj (W ⊞ twist χ W) ⟶ twist χ (P.obj W) :=
      P.map (biprod.snd : W ⊞ twist χ W ⟶ twist χ W)
    have e1 : il ≫ pl = 𝟙 _ :=
      (P.map_comp _ _).symm.trans ((congrArg P.map biprod.inl_fst).trans (P.map_id _))
    have e2 : il ≫ pr = 0 :=
      (P.map_comp _ _).symm.trans ((congrArg P.map biprod.inl_snd).trans (P.map_zero _ _))
    have e3 : ir ≫ pl = 0 :=
      (P.map_comp (biprod.inr : twist χ W ⟶ W ⊞ twist χ W) biprod.fst).symm.trans
        ((congrArg P.map biprod.inr_fst).trans (P.map_zero _ _))
    have e4 : ir ≫ pr = 𝟙 _ :=
      (P.map_comp (biprod.inr : twist χ W ⟶ W ⊞ twist χ W) biprod.snd).symm.trans
        ((congrArg P.map biprod.inr_snd).trans (P.map_id _))
    obtain ⟨a', b', h3, h4⟩ := exists_splitting_sum e1 e2 e3 e4 hcd (rfl : d ≫ c = q)
      (r := 𝟙 _ - twistMap χ q) (j := twistMap χ j) (k := twistMap χ k)
      (by rw [← twistMap_comp, hj, twistMap_id])
      (by rw [← twistMap_comp, hk, twistMap_sub, twistMap_id])
    have h5 : P.map N = pl ≫ q ≫ il + pr ≫ (𝟙 _ - twistMap χ q) ≫ ir := by
      have h : N = biprod.fst ≫ p ≫ biprod.inl + biprod.fst ≫ mulMap hf' hχ' W ≫ biprod.inr +
          (biprod.snd ≫ divMap hχ' (p - p ≫ p) hm ≫ biprod.inl +
            biprod.snd ≫ (𝟙 _ - twistMap χ p) ≫ biprod.inr) := by
        apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [N, clutchIdem]
      rw [h, P.map_add, P.map_add, P.map_add, P.map_comp, P.map_comp, P.map_comp, P.map_comp, hs,
        P.map_comp, P.map_comp, hr, P.map_comp, P.map_comp, zero_comp, comp_zero, zero_comp,
        comp_zero, add_zero, zero_add, P.map_sub, P.map_id, hp, ← hp]
      rfl
    refine ⟨SplitK0.of B - lineClass χ • SplitK0.of W, ?_⟩
    have h6 : (SplitK0.of (P.obj B) : ContinuousK G A) = SplitK0.of E +
        lineClass χ • SplitK0.of F := by
      rw [SplitK0.of_congr (splittingIso h1 h2 h3 (h4.trans h5.symm)), SplitK0.of_biprod, of_twist]
    have h7 : (SplitK0.of (P.obj W) : ContinuousK G A) = SplitK0.of E + SplitK0.of F := by
      rw [← SplitK0.of_biprod]
      exact SplitK0.of_congr (isoOfComplement hcd rfl hj hk)
    have h10 : pullContinuousK i hi.continuous (lineClass χ • SplitK0.of W) =
        lineClass χ • SplitK0.of (P.obj W) :=
      (map_smul (pullContinuousKAlg i hi.continuous) _ _).trans
        (congrArg _ (pullContinuousK_of i hi.continuous W))
    rw [map_sub, h10, pullContinuousK_of]
    change (SplitK0.of (P.obj B) : ContinuousK G A) - _ = _
    rw [h6, h7, smul_add]
    abel
  obtain ⟨E, F, rfl⟩ := SplitK0.exists_eq_sub y
  obtain ⟨x, hx⟩ := key E
  obtain ⟨x', hx'⟩ := key F
  exact ⟨x - x', by rw [map_sub, hx, hx', smul_sub]; abel⟩

end Zeros

end TopComb.BurnsideRing
