import SphericalRips.RipsGrpHomCert
import SphericalRips.RipsGrpHomSplice
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.RepresentationTheory.Coinvariants

namespace SphericalRips.GrpHom

open CategoryTheory Finsupp

variable {G : Type} [Group G] {m r r' r'' : ℕ} (e : Fin m ≃ G)

/-- The element of `ℤ[G]^r` described by a sparse vector. -/
noncomputable def vec (v : SVec r m) : Fin r →₀ MonoidAlgebra ℤ G :=
  (v.map fun t => single t.1 (MonoidAlgebra.single (e t.2.1) t.2.2)).sum

@[simp] lemma vec_nil : vec (r := r) e [] = 0 := rfl

lemma vec_cons (t : Fin r × Fin m × ℤ) (v : SVec r m) :
    vec e (t :: v) = single t.1 (MonoidAlgebra.single (e t.2.1) t.2.2) + vec e v := by
  simp [vec]

lemma vec_append (v w : SVec r m) : vec e (v ++ w) = vec e v + vec e w := by
  simp [vec]

lemma vec_flatMap {α : Type*} (l : List α) (f : α → SVec r m) :
    vec e (l.flatMap f) = (l.map fun x => vec e (f x)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.flatMap_cons, vec_append, ih]

lemma coeff_vec (v : SVec r m) (k : Fin r) (b : Fin m) :
    ((vec e v) k).coeff (e b) = coef v k b := by
  induction v with
  | nil => simp [coef]
  | cons t v ih =>
    rw [vec_cons, Finsupp.add_apply, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
    obtain ⟨j, a, c⟩ := t
    by_cases hj : j = k <;> by_cases ha : a = b <;>
      simp [coef, hj, ha, e.injective.eq_iff]

lemma vec_eq_single {v : SVec r m} {j : Fin r} {a : Fin m} (h : checkVec v j a = true) :
    vec e v = single j (MonoidAlgebra.single (e a) 1) := by
  ext k g
  obtain ⟨b, rfl⟩ := e.surjective g
  rw [coeff_vec, checkVec_spec h]
  by_cases hk : k = j <;> by_cases hb : b = a <;>
    simp [hk, hb, e.injective.eq_iff]

lemma vec_eq_zero {v : SVec r m} (h : checkNull v = true) : vec e v = 0 := by
  ext k g
  obtain ⟨b, rfl⟩ := e.surjective g
  rw [coeff_vec, checkNull_spec h]
  simp


variable {e} (mul : Fin m → Fin m → Fin m)

/-- The map of free representations given by right multiplication by a group-ring matrix. -/
noncomputable def matHom (D : SMat r r' m) : Rep.free ℤ G (Fin r) ⟶ Rep.free ℤ G (Fin r') :=
  Rep.freeLift ℤ G (Rep.free ℤ G (Fin r')) fun j => vec e (rowVec D j)

lemma smul_vec (c : ℤ) (v : SVec r m) : c • vec e v = vec e (scale c v) := by
  induction v with
  | nil => simp [scale]
  | cons t v ih =>
    simp only [vec_cons, smul_add, ih, scale, List.map_cons]
    rw [Finsupp.smul_single, MonoidAlgebra.smul_single']

lemma free_vec (he : ∀ a b, e (mul a b) = e a * e b) (a : Fin m) (v : SVec r m) :
    Representation.free ℤ G (Fin r) (e a) (vec e v) = vec e (shift mul a 1 v) := by
  induction v with
  | nil => simp [shift]
  | cons t v ih =>
    simp only [vec_cons, map_add, ih, shift, List.map_cons, one_mul]
    rw [Representation.free_single_single, he]

lemma matHom_single (D : SMat r r' m) (he : ∀ a b, e (mul a b) = e a * e b) (j : Fin r)
    (a : Fin m) (c : ℤ) :
    (matHom (e := e) D).hom (single j (MonoidAlgebra.single (e a) c)) =
      vec e (shift mul a c (rowVec D j)) := by
  simp only [matHom, Rep.freeLift]
  rw [Rep.ofHom_apply, Representation.freeLift_single_single, free_vec mul he, smul_vec]
  simp [shift, scale, Function.comp_def]

lemma matHom_vec (D : SMat r r' m) (he : ∀ a b, e (mul a b) = e a * e b) (v : SVec r m) :
    (matHom (e := e) D).hom (vec e v) = vec e (applyMat mul D v) := by
  induction v with
  | nil => simp [applyMat]
  | cons t v ih =>
    rw [vec_cons, map_add, ih, matHom_single mul D he]
    simp only [applyMat, List.flatMap_cons, vec_append]


variable (e) in
/-- The `ℤ`-linear map of free modules over `ℤ[G]` described by a sparse matrix on `ℤ`-bases. -/
noncomputable def linMap (S : SLin r r' m) :
    (Fin r →₀ MonoidAlgebra ℤ G) →ₗ[ℤ] (Fin r' →₀ MonoidAlgebra ℤ G) :=
  Finsupp.lsum ℤ fun j => (Finsupp.linearCombination ℤ fun g => vec e (rowLin S j (e.symm g))) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

lemma linMap_single (S : SLin r r' m) (j : Fin r) (a : Fin m) (c : ℤ) :
    linMap e S (single j (MonoidAlgebra.single (e a) c)) = vec e (scale c (rowLin S j a)) := by
  simp [linMap, smul_vec]

lemma linMap_vec (S : SLin r r' m) (v : SVec r m) :
    linMap e S (vec e v) = vec e (applyLin S v) := by
  induction v with
  | nil => simp [applyLin]
  | cons t v ih =>
    rw [vec_cons, map_add, ih, linMap_single]
    simp only [applyLin, List.flatMap_cons, vec_append]

lemma single_eq_vec (j : Fin r) (a : Fin m) :
    single j (MonoidAlgebra.single (e a) (1 : ℤ)) = vec e [(j, a, 1)] := by
  simp [vec_cons]

/-- The identity `d' ∘ s + s' ∘ d = 1` certified by `checkContr`. -/
theorem contr_apply (he : ∀ a b, e (mul a b) = e a * e b) {D' : SMat r' r m} {S : SLin r r' m}
    {S' : SLin r'' r m} {D : SMat r r'' m} (hc : checkContr mul D' S S' D = true)
    (x : Fin r →₀ MonoidAlgebra ℤ G) :
    (matHom (e := e) D').hom (linMap e S x) + linMap e S' ((matHom (e := e) D).hom x) = x := by
  have key : (matHom (e := e) D').hom.toLinearMap ∘ₗ linMap e S +
      linMap e S' ∘ₗ (matHom (e := e) D).hom.toLinearMap = LinearMap.id := by
    refine Finsupp.lhom_ext' fun j => MonoidAlgebra.lhom_ext' fun g => LinearMap.ext_ring ?_
    obtain ⟨a, rfl⟩ := e.surjective g
    simp only [LinearMap.add_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
      MonoidAlgebra.lsingle_apply, LinearMap.id_apply]
    rw [single_eq_vec, linMap_vec, Representation.IntertwiningMap.toLinearMap_apply,
      matHom_vec mul D' he, Representation.IntertwiningMap.toLinearMap_apply, matHom_vec mul D he,
      linMap_vec, ← vec_append,
      vec_eq_single e (checkContr_spec hc j a)]
    exact single_eq_vec j a
  exact LinearMap.congr_fun key x


variable (G) in
/-- The augmentation `ℤ[G] ⟶ ℤ`, summing the coefficients. -/
noncomputable def augHom : Rep.free ℤ G (Fin 1) ⟶ Rep.trivial ℤ G ℤ :=
  Rep.freeLift ℤ G (Rep.trivial ℤ G ℤ) fun _ => (1 : ℤ)

lemma augHom_single (j : Fin 1) (g : G) (c : ℤ) :
    (augHom G).hom (single j (MonoidAlgebra.single g c)) = c := by
  simp only [augHom, Rep.freeLift]
  rw [Rep.ofHom_apply, Representation.freeLift_single_single]
  simp

lemma augHom_vec (v : SVec 1 m) : (augHom G).hom (vec e v) = augSum v := by
  induction v with
  | nil => simp [augSum]
  | cons t v ih =>
    rw [vec_cons, map_add, ih, augHom_single]
    simp [augSum]

lemma augSum_shift (a : Fin m) (v : SVec r m) : augSum (shift mul a 1 v) = augSum v := by
  simp [augSum, shift, Function.comp_def]

/-- The identity `d₁ ∘ s₀ + s₋₁ ∘ ε = 1` in degree zero, certified by `checkContr₀`. -/
theorem contr₀_apply (he : ∀ a b, e (mul a b) = e a * e b) {one : Fin m} {D₁ : SMat r' 1 m}
    {S₀ : SLin 1 r' m} (hc : checkContr₀ mul one D₁ S₀ = true)
    (x : Fin 1 →₀ MonoidAlgebra ℤ G) :
    (matHom (e := e) D₁).hom (linMap e S₀ x) +
      single 0 (MonoidAlgebra.single (e one) ((augHom G).hom x)) = x := by
  have key : (matHom (e := e) D₁).hom.toLinearMap ∘ₗ linMap e S₀ +
      (Finsupp.lsingle 0 ∘ₗ MonoidAlgebra.lsingle (e one)) ∘ₗ (augHom G).hom.toLinearMap =
        LinearMap.id := by
    refine Finsupp.lhom_ext' fun j => MonoidAlgebra.lhom_ext' fun g => LinearMap.ext_ring ?_
    obtain ⟨a, rfl⟩ := e.surjective g
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    simp only [LinearMap.add_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
      MonoidAlgebra.lsingle_apply, LinearMap.id_apply,
      Representation.IntertwiningMap.toLinearMap_apply]
    rw [augHom_single, single_eq_vec, linMap_vec, matHom_vec mul D₁ he,
      single_eq_vec, ← vec_append, vec_eq_single e (checkContr₀_spec hc a)]
    exact single_eq_vec 0 a
  exact LinearMap.congr_fun key x

lemma matHom_comp_eq_zero (he : ∀ a b, e (mul a b) = e a * e b) {one : Fin m} (he1 : e one = 1)
    {D' : SMat r' r m} {D : SMat r r'' m} (hc : checkZero mul D' D = true) :
    matHom (e := e) D' ≫ matHom (e := e) D = 0 := by
  refine Rep.free_ext ℤ G _ _ _ fun j => ?_
  rw [← he1, single_eq_vec, Rep.comp_apply, matHom_vec mul D' he, matHom_vec mul D he,
    vec_eq_zero e (checkZero_spec hc j one)]
  rfl

lemma matHom_comp_augHom (he : ∀ a b, e (mul a b) = e a * e b) {one : Fin m} (he1 : e one = 1)
    {D : SMat r 1 m} (hc : checkAug D = true) :
    matHom (e := e) D ≫ augHom G = 0 := by
  refine Rep.free_ext ℤ G _ _ _ fun j => ?_
  rw [← he1, single_eq_vec, Rep.comp_apply, matHom_vec mul D he, augHom_vec]
  simp only [applyMat, List.flatMap_cons, List.flatMap_nil, List.append_nil, augSum_shift,
    checkAug_spec hc j]
  rfl

/-- A short complex of representations is exact if every element of the kernel of the second map
lies in the image of the first. -/
lemma rep_exact {X₁ X₂ X₃ : Rep ℤ G} (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃) (w : f ≫ g = 0)
    (h : ∀ x, g.hom x = 0 → ∃ y, f.hom y = x) : (ShortComplex.mk f g w).Exact := by
  apply (forget₂ (Rep ℤ G) (ModuleCat ℤ)).reflects_exact_of_faithful
  rw [ShortComplex.moduleCat_exact_iff]
  exact h


variable (G) in
/-- Certified data of a free resolution `ℤ[G]^{r₅} → ⋯ → ℤ[G]^{r₁} → ℤ[G] → ℤ` of the trivial
module, exact through `ℤ[G]^{r₄}`. The group elements are indexed by `Fin m` through `e`, with
multiplication table `mul`; `Dᵢ` are the group-ring matrices of the differentials, `Sᵢ` a
`ℤ`-linear contracting homotopy, and the Boolean fields are kernel-checked certificates. -/
structure FreeResData (m : ℕ) where
  /-- The indexing of the group elements. -/
  e : Fin m ≃ G
  /-- The multiplication table. -/
  mul : Fin m → Fin m → Fin m
  he : ∀ a b, e (mul a b) = e a * e b
  /-- The index of the identity. -/
  one : Fin m
  he1 : e one = 1
  /-- The ranks. -/
  r₁ : ℕ
  /-- The ranks. -/
  r₂ : ℕ
  /-- The ranks. -/
  r₃ : ℕ
  /-- The ranks. -/
  r₄ : ℕ
  /-- The ranks. -/
  r₅ : ℕ
  /-- The differentials. -/
  D₁ : SMat r₁ 1 m
  /-- The differentials. -/
  D₂ : SMat r₂ r₁ m
  /-- The differentials. -/
  D₃ : SMat r₃ r₂ m
  /-- The differentials. -/
  D₄ : SMat r₄ r₃ m
  /-- The differentials. -/
  D₅ : SMat r₅ r₄ m
  /-- The contracting homotopy. -/
  S₀ : SLin 1 r₁ m
  /-- The contracting homotopy. -/
  S₁ : SLin r₁ r₂ m
  /-- The contracting homotopy. -/
  S₂ : SLin r₂ r₃ m
  /-- The contracting homotopy. -/
  S₃ : SLin r₃ r₄ m
  /-- The contracting homotopy. -/
  S₄ : SLin r₄ r₅ m
  hz₁ : checkAug D₁ = true
  hz₂ : checkZero mul D₂ D₁ = true
  hz₃ : checkZero mul D₃ D₂ = true
  hz₄ : checkZero mul D₄ D₃ = true
  hz₅ : checkZero mul D₅ D₄ = true
  hc₀ : checkContr₀ mul one D₁ S₀ = true
  hc₁ : checkContr mul D₂ S₁ S₀ D₁ = true
  hc₂ : checkContr mul D₃ S₂ S₁ D₂ = true
  hc₃ : checkContr mul D₄ S₃ S₂ D₃ = true
  hc₄ : checkContr mul D₅ S₄ S₃ D₄ = true

namespace FreeResData

variable (R : FreeResData G m)

lemma exact_succ {D' : SMat r' r m} {S : SLin r r' m} {S' : SLin r'' r m} {D : SMat r r'' m}
    (hc : checkContr R.mul D' S S' D = true) (w : matHom (e := R.e) D' ≫ matHom (e := R.e) D = 0) :
    (ShortComplex.mk _ _ w).Exact :=
  rep_exact _ _ w fun x hx => ⟨linMap R.e S x, by
    have := contr_apply R.mul R.he hc x
    rwa [hx, map_zero, add_zero] at this⟩

/-- The truncated free resolution defined by certified data. -/
noncomputable def truncRes : TruncRes (Rep.trivial ℤ G ℤ) where
  P₀ := Rep.free ℤ G (Fin 1)
  P₁ := Rep.free ℤ G (Fin R.r₁)
  P₂ := Rep.free ℤ G (Fin R.r₂)
  P₃ := Rep.free ℤ G (Fin R.r₃)
  P₄ := Rep.free ℤ G (Fin R.r₄)
  P₅ := Rep.free ℤ G (Fin R.r₅)
  proj₀ := inferInstance
  proj₁ := inferInstance
  proj₂ := inferInstance
  proj₃ := inferInstance
  proj₄ := inferInstance
  proj₅ := inferInstance
  ε := augHom G
  d₁ := matHom (e := R.e) R.D₁
  d₂ := matHom (e := R.e) R.D₂
  d₃ := matHom (e := R.e) R.D₃
  d₄ := matHom (e := R.e) R.D₄
  d₅ := matHom (e := R.e) R.D₅
  w₁ := matHom_comp_augHom R.mul R.he R.he1 R.hz₁
  w₂ := matHom_comp_eq_zero R.mul R.he R.he1 R.hz₂
  w₃ := matHom_comp_eq_zero R.mul R.he R.he1 R.hz₃
  w₄ := matHom_comp_eq_zero R.mul R.he R.he1 R.hz₄
  w₅ := matHom_comp_eq_zero R.mul R.he R.he1 R.hz₅
  epi := by
    rw [Rep.epi_iff_surjective]
    intro n
    exact ⟨single 0 (MonoidAlgebra.single 1 n), augHom_single 0 1 n⟩
  ex₀ := rep_exact _ _ _ fun x hx => ⟨linMap R.e R.S₀ x, by
    have := contr₀_apply R.mul R.he R.hc₀ x
    rwa [hx, MonoidAlgebra.single_zero, Finsupp.single_zero, add_zero] at this⟩
  ex₁ := R.exact_succ R.hc₁ _
  ex₂ := R.exact_succ R.hc₂ _
  ex₃ := R.exact_succ R.hc₃ _
  ex₄ := R.exact_succ R.hc₄ _

end FreeResData


/-! ### Coinvariants -/

/-- The augmentation of a group-ring matrix, acting on `ℤ^r`. -/
noncomputable def cmat (D : SMat r r' m) : (Fin r →₀ ℤ) →ₗ[ℤ] (Fin r' →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun j => ((rowVec D j).map fun t => single t.1 t.2.2).sum

variable (G) in
/-- The functor `B ↦ (ℤ ⊗ B)_G` computing group homology with trivial coefficients. -/
noncomputable abbrev coinvF : Rep ℤ G ⥤ ModuleCat ℤ :=
  (Rep.coinvariantsTensor ℤ G).obj (Rep.trivial ℤ G ℤ)

variable (G) in
/-- `(ℤ ⊗ ℤ[G]^r)_G ≅ ℤ^r`. -/
noncomputable def coinvIso (r : ℕ) :
    (coinvF G).obj (Rep.free ℤ G (Fin r)) ≅ ModuleCat.of ℤ (Fin r →₀ ℤ) :=
  (Rep.coinvariantsTensorFreeLEquiv (Rep.trivial ℤ G ℤ) (Fin r)).toModuleIso

lemma coinvIso_vec (a : ℤ) (v : SVec r m) :
    (coinvIso G r).hom (Representation.Coinvariants.mk _ (a ⊗ₜ[ℤ] vec e v)) =
      (v.map fun t => single t.1 (t.2.2 * a)).sum := by
  induction v with
  | nil => rw [vec_nil, TensorProduct.tmul_zero, map_zero, map_zero]; rfl
  | cons t v ih =>
    rw [vec_cons, TensorProduct.tmul_add, map_add, map_add, ih]
    simp only [coinvIso, LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom]
    erw [Rep.coinvariantsTensorFreeToFinsupp_mk_tmul_single]
    simp [mul_comm]

lemma coinvF_map_mk {B C : Rep ℤ G} (φ : B ⟶ C) (a : ℤ) (x : B) :
    ((coinvF G).map φ).hom (Representation.Coinvariants.mk _ (a ⊗ₜ[ℤ] x)) =
      Representation.Coinvariants.mk _ (a ⊗ₜ[ℤ] φ.hom x) :=
  rfl

lemma coinvIso_comm (he : ∀ a b, e (mul a b) = e a * e b) (D : SMat r r' m) :
    (coinvF G).map (matHom (e := e) D) ≫ (coinvIso G r').hom =
      (coinvIso G r).hom ≫ ModuleCat.ofHom (cmat D) := by
  apply Rep.coinvariantsTensor_hom_ext
  refine LinearMap.ext fun a => Finsupp.lhom_ext' fun j =>
    MonoidAlgebra.lhom_ext' fun g => LinearMap.ext_ring ?_
  obtain ⟨b, rfl⟩ := e.surjective g
  simp only [LinearMap.compr₂_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
    MonoidAlgebra.lsingle_apply, ModuleCat.hom_comp]
  rw [single_eq_vec, TensorProduct.mk_apply]
  erw [coinvF_map_mk]
  rw [matHom_vec mul D he]
  erw [coinvIso_vec, coinvIso_vec]
  simp [cmat, applyMat, shift, Function.comp_def, List.smul_sum, Finsupp.smul_single, mul_comm]


/-- The augmented entry `ε(D_{jk})` of a group-ring matrix. -/
def emat (D : SMat r r' m) (j : Fin r) (k : Fin r') : ℤ :=
  (((rowVec D j).filter fun t => t.1 = k).map fun t => t.2.2).sum

/-- The augmented matrix acting on `ℤ^r`: `x ↦ (∑ⱼ ε(D_{jk}) xⱼ)ₖ`. -/
noncomputable def cmatF (D : SMat r r' m) : (Fin r → ℤ) →ₗ[ℤ] (Fin r' → ℤ) where
  toFun x k := ∑ j, emat D j k * x j
  map_add' x y := by ext k; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by ext k; simp [Finset.mul_sum, mul_left_comm]

lemma sum_map_single_apply (l : SVec r' m) (c : ℤ) (k : Fin r') :
    (l.map fun t => single t.1 (t.2.2 * c)).sum k =
      ((l.filter fun t => t.1 = k).map fun t => t.2.2).sum * c := by
  induction l with
  | nil => simp
  | cons t l ih =>
    by_cases h : t.1 = k <;> simp [h, ih, add_mul]

lemma cmat_eq (D : SMat r r' m) (x : Fin r →₀ ℤ) :
    Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r') (cmat D x) =
      cmatF D (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single j c =>
    ext k
    have := sum_map_single_apply (rowVec D j) 1 k
    simp only [mul_one] at this
    simp only [cmat, Finsupp.linearCombination_single, Finsupp.linearEquivFunOnFinite_apply,
      Finsupp.smul_apply, cmatF, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.single_apply]
    rw [this]
    simp [emat, mul_comm]


variable (G) in
/-- `(ℤ ⊗ ℤ[G]^r)_G ≅ ℤ^r`, with `ℤ^r` as functions. -/
noncomputable def coinvIsoF (r : ℕ) :
    (coinvF G).obj (Rep.free ℤ G (Fin r)) ≅ ModuleCat.of ℤ (Fin r → ℤ) :=
  coinvIso G r ≪≫ (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r)).toModuleIso

lemma coinvIsoF_comm (he : ∀ a b, e (mul a b) = e a * e b) (D : SMat r r' m) :
    (coinvF G).map (matHom (e := e) D) ≫ (coinvIsoF G r').hom =
      (coinvIsoF G r).hom ≫ ModuleCat.ofHom (cmatF D) := by
  have h2 : ModuleCat.ofHom (cmat D) ≫
      (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r')).toModuleIso.hom =
        (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r)).toModuleIso.hom ≫
          ModuleCat.ofHom (cmatF D) :=
    ModuleCat.hom_ext (LinearMap.ext (cmat_eq D))
  rw [coinvIsoF, coinvIsoF, Iso.trans_hom, Iso.trans_hom, ← Category.assoc,
    coinvIso_comm mul he, Category.assoc, h2, Category.assoc]

lemma cmatF_comp_eq_zero (he : ∀ a b, e (mul a b) = e a * e b) {D' : SMat r' r m}
    {D : SMat r r'' m} (h : matHom (e := e) D' ≫ matHom (e := e) D = 0) :
    ModuleCat.ofHom (cmatF D') ≫ ModuleCat.ofHom (cmatF D) = 0 := by
  rw [← cancel_epi (coinvIsoF G r').hom, ← Category.assoc, ← coinvIsoF_comm mul he,
    Category.assoc, ← coinvIsoF_comm mul he, ← Category.assoc, ← Functor.map_comp, h,
    Functor.map_zero, Limits.zero_comp, Limits.comp_zero]

/-- Homology of a chain complex of modules in degree `n + 1`, through isomorphisms of its terms
with those of a given short complex. -/
noncomputable def homologyIsoOfIsos (K : ChainComplex (ModuleCat ℤ) ℕ) (n : ℕ)
    {A B C : ModuleCat ℤ} (f : A ⟶ B) (g : B ⟶ C) (w : f ≫ g = 0) (e₁ : K.X (n + 2) ≅ A)
    (e₂ : K.X (n + 1) ≅ B) (e₃ : K.X n ≅ C) (c₁ : K.d (n + 2) (n + 1) ≫ e₂.hom = e₁.hom ≫ f)
    (c₂ : K.d (n + 1) n ≫ e₃.hom = e₂.hom ≫ g) :
    K.homology (n + 1) ≅ (ShortComplex.mk f g w).homology :=
  K.homologyIsoSc' (n + 2) (n + 1) n (by simp) (by simp) ≪≫
    ShortComplex.homologyMapIso (ShortComplex.isoMk e₁ e₂ e₃ c₁.symm c₂.symm)

/-- The homology of `A --f--> B --g--> C` is `M` if a linear map `φ : B → M`, restricted to the
kernel of `g`, is onto and vanishes exactly on the image of `f`. -/
noncomputable def homologyLinearEquivOf {A B C M : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup M] (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C)
    (w : ModuleCat.ofHom f ≫ ModuleCat.ofHom g = 0) (φ : B →ₗ[ℤ] M)
    (hs : ∀ y, ∃ x, g x = 0 ∧ φ x = y) (hk : ∀ x, g x = 0 → φ x = 0 → ∃ z, f z = x)
    (hf : ∀ z, φ (f z) = 0) :
    (ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g) w).homology ≃ₗ[ℤ] M := by
  let S := ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g) w
  let ψ : LinearMap.ker g →ₗ[ℤ] M := φ ∘ₗ (LinearMap.ker g).subtype
  have hψ : Function.Surjective ψ := fun y => by
    obtain ⟨x, hx, rfl⟩ := hs y
    exact ⟨⟨x, hx⟩, rfl⟩
  have hker : LinearMap.ker ψ = LinearMap.range S.moduleCatToCycles := by
    ext ⟨x, hx⟩
    constructor
    · intro h
      obtain ⟨z, rfl⟩ := hk x hx h
      exact ⟨z, rfl⟩
    · rintro ⟨z, hz⟩
      rw [LinearMap.mem_ker]
      have : f z = x := congrArg Subtype.val hz
      simp only [ψ, LinearMap.comp_apply, Submodule.coe_subtype]
      rw [← this]
      exact hf z
  exact S.moduleCatHomologyIso.toLinearEquiv ≪≫ₗ
    (Submodule.quotEquivOfEq _ _ hker.symm ≪≫ₗ ψ.quotKerEquivOfSurjective hψ)

namespace FreeResData

variable (R : FreeResData G m)

/-- The complex `(ℤ ⊗ P)_G` of the completed resolution. -/
noncomputable abbrev coinvComplex : ChainComplex (ModuleCat ℤ) ℕ :=
  R.truncRes.resolution.complex.coinvariantsTensorObj (Rep.trivial ℤ G ℤ)

/-- `H₁(G, ℤ)` from the augmented matrices. -/
noncomputable def homologyIso₁ : groupHomology (Rep.trivial ℤ G ℤ) 1 ≅
    (ShortComplex.mk _ _ (cmatF_comp_eq_zero R.mul R.he
      (matHom_comp_eq_zero R.mul R.he R.he1 R.hz₂))).homology :=
  groupHomologyIso _ 1 R.truncRes.resolution ≪≫
    homologyIsoOfIsos R.coinvComplex 0 _ _ _ (coinvIsoF G R.r₂) (coinvIsoF G R.r₁)
      (coinvIsoF G 1) (coinvIsoF_comm R.mul R.he R.D₂) (coinvIsoF_comm R.mul R.he R.D₁)

/-- `H₂(G, ℤ)` from the augmented matrices. -/
noncomputable def homologyIso₂ : groupHomology (Rep.trivial ℤ G ℤ) 2 ≅
    (ShortComplex.mk _ _ (cmatF_comp_eq_zero R.mul R.he
      (matHom_comp_eq_zero R.mul R.he R.he1 R.hz₃))).homology :=
  groupHomologyIso _ 2 R.truncRes.resolution ≪≫
    homologyIsoOfIsos R.coinvComplex 1 _ _ _ (coinvIsoF G R.r₃) (coinvIsoF G R.r₂)
      (coinvIsoF G R.r₁) (coinvIsoF_comm R.mul R.he R.D₃) (coinvIsoF_comm R.mul R.he R.D₂)

/-- `H₃(G, ℤ)` from the augmented matrices. -/
noncomputable def homologyIso₃ : groupHomology (Rep.trivial ℤ G ℤ) 3 ≅
    (ShortComplex.mk _ _ (cmatF_comp_eq_zero R.mul R.he
      (matHom_comp_eq_zero R.mul R.he R.he1 R.hz₄))).homology :=
  groupHomologyIso _ 3 R.truncRes.resolution ≪≫
    homologyIsoOfIsos R.coinvComplex 2 _ _ _ (coinvIsoF G R.r₄) (coinvIsoF G R.r₃)
      (coinvIsoF G R.r₂) (coinvIsoF_comm R.mul R.he R.D₄) (coinvIsoF_comm R.mul R.he R.D₃)

/-- `H₄(G, ℤ)` from the augmented matrices. -/
noncomputable def homologyIso₄ : groupHomology (Rep.trivial ℤ G ℤ) 4 ≅
    (ShortComplex.mk _ _ (cmatF_comp_eq_zero R.mul R.he
      (matHom_comp_eq_zero R.mul R.he R.he1 R.hz₅))).homology :=
  groupHomologyIso _ 4 R.truncRes.resolution ≪≫
    homologyIsoOfIsos R.coinvComplex 3 _ _ _ (coinvIsoF G R.r₅) (coinvIsoF G R.r₄)
      (coinvIsoF G R.r₃) (coinvIsoF_comm R.mul R.he R.D₅) (coinvIsoF_comm R.mul R.he R.D₄)

end FreeResData

end SphericalRips.GrpHom
