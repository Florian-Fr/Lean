module

public import Mathlib.LinearAlgebra.DirectSum.Finite
public import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Projective
public import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Sequence
public import TauCeti.Algebra.Homology.PrincipalIdealRing
public import TopComb.PosetProducts.JoinComplex

/-!
# The Künneth theorem for joins

Let `S` and `T` be sets of faces, closed under taking subsets, on two sets of vertices that are
placed one after the other in an ordered set, and let `U` be the set of the faces of the join. If
`S` and `T` contain a vertex, and the reduced homology of `S` with coefficients in the commutative
ring `R` is projective, then

`⨁_{p + q = d} H̃_p(S; R) ⊗ H̃_q(T; R) ≅ H̃_{d + 1}(U; R)`, `[x] ⊗ [y] ↦ [x * y]`.

The hypothesis on the homology holds in particular if `R` is a field.

* `TopComb.PosetProducts.redHomJoin`: the join product `H̃_p(S) ⊗ H̃_q(T) → H̃_{p + q + 1}(U)`.
* `TopComb.PosetProducts.exists_redHomJoinEquiv`: the Künneth isomorphism.
* `TopComb.PosetProducts.joinKunnethShortComplex_shortExact`: the Künneth sequence with the torsion
  products over a principal ideal domain.

The algebraic Künneth theorem is in TauCeti.

## References

* J. Milnor, *Construction of universal bundles, II*, Ann. of Math. 63 (1956), 430–436.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory HomologicalComplex Finsupp Limits
open scoped TensorProduct DirectSum

universe u

namespace TopComb.PosetProducts

open SetChain

/-! ### Direct sums -/

/-- A direct sum in which the summands outside of the image of `e` vanish. -/
theorem exists_directSum_equiv_of_subsingleton {R : Type*} [CommRing R] {ι κ : Type*}
    [DecidableEq ι] [DecidableEq κ] (e : ι → κ) (he : Function.Injective e) (M : κ → Type*)
    [∀ k, AddCommMonoid (M k)] [∀ k, Module R (M k)]
    (hM : ∀ k, (∀ i, e i ≠ k) → Subsingleton (M k)) :
    ∃ F : (⨁ i, M (e i)) ≃ₗ[R] ⨁ k, M k,
      ∀ i m, F (DirectSum.lof R ι (fun i => M (e i)) i m) = DirectSum.lof R κ M (e i) m := by
  classical
  let F : (⨁ i, M (e i)) →ₗ[R] ⨁ k, M k :=
    DirectSum.toModule R ι _ fun i => DirectSum.lof R κ M (e i)
  have hF (i m) : F (DirectSum.lof R ι (fun i => M (e i)) i m) = DirectSum.lof R κ M (e i) m :=
    DirectSum.toModule_lof R (M := fun i => M (e i))
      (φ := fun i => DirectSum.lof R κ M (e i)) i m
  let G : (⨁ k, M k) → ⨁ i, M (e i) := DFinsupp.comapDomain e he
  have hG (i m) : G (DirectSum.lof R κ M (e i) m) = DirectSum.lof R ι (fun i => M (e i)) i m :=
    DFinsupp.comapDomain_single e he i m
  have hGa (x y) : G (x + y) = G x + G y := DFinsupp.comapDomain_add e he x y
  have h₁ : Function.LeftInverse G F := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => rw [map_zero]; exact DFinsupp.comapDomain_zero e he
    | of i m => exact (congrArg G (hF i m)).trans (hG i m)
    | add x y hx hy => rw [map_add, hGa, hx, hy]
  have h₂ : Function.RightInverse G F := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => rw [show G 0 = 0 from DFinsupp.comapDomain_zero e he, map_zero]
    | of k m =>
      by_cases hk : ∃ i, e i = k
      · obtain ⟨i, rfl⟩ := hk
        exact (congrArg F (hG i m)).trans (hF i m)
      · have := hM k fun i hi => hk ⟨i, hi⟩
        rw [Subsingleton.elim m 0, map_zero, show G 0 = 0 from DFinsupp.comapDomain_zero e he,
          map_zero]
    | add x y hx hy => rw [hGa, map_add, hx, hy]
  exact ⟨LinearEquiv.ofBijective F ⟨h₁.injective, h₂.surjective⟩, hF⟩

/-! ### The Künneth isomorphism of chain complexes -/

section Complexes

variable {R : Type u} [CommRing R] (K L : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℕ)

/-- The Künneth isomorphism as an isomorphism from a direct sum. -/
def kunnethEquiv (h : IsIso (homologyKunneth K L n)) :
    (⨁ x : (fun x : ℕ × ℕ => x.1 + x.2) ⁻¹' {n}, K.homology x.1.1 ⊗[R] L.homology x.1.2) ≃ₗ[R]
      (HomologicalComplex.tensorObj K L).homology n :=
  ((ModuleCat.coprodIsoDirectSum fun x : ((fun x : ℕ × ℕ => x.1 + x.2) ⁻¹' {n}) =>
    K.homology x.1.1 ⊗ L.homology x.1.2).symm ≪≫
      @asIso _ _ _ _ (homologyKunneth K L n) h).toLinearEquiv

theorem kunnethEquiv_lof (hiso : IsIso (homologyKunneth K L n))
    (x : (fun x : ℕ × ℕ => x.1 + x.2) ⁻¹' {n}) (z : K.homology x.1.1 ⊗[R] L.homology x.1.2) :
    kunnethEquiv K L n hiso (DirectSum.lof R _ (fun x : (fun x : ℕ × ℕ => x.1 + x.2) ⁻¹' {n} =>
      K.homology x.1.1 ⊗[R] L.homology x.1.2) x z) =
        homologyCross K L x.1.1 x.1.2 n x.2 z := by
  have h := ModuleCat.lof_coprodIsoDirectSum_inv
    (fun x : ((fun x : ℕ × ℕ => x.1 + x.2) ⁻¹' {n}) => K.homology x.1.1 ⊗ L.homology x.1.2) x
  have h' := ι_homologyKunneth K L n x.1.1 x.1.2 x.2
  refine Eq.trans ?_ (congrArg (fun f => f z) h')
  exact congrArg (fun f => homologyKunneth K L n (f z)) h

variable {n} in
theorem moduleCatKerHomologyClass_apply {n' : ℕ} (hn : (ComplexShape.down ℕ).next n = n')
    (z : LinearMap.ker (K.d n n').hom) : K.moduleCatKerHomologyClass hn z =
      K.homologyπ n (K.moduleCatCyclesMk z.1 n' hn z.2) := by
  rw [← K.moduleCatKerHomologyClass_moduleCatCyclesToKer hn]
  refine congrArg _ (Subtype.ext ?_)
  rw [coe_moduleCatCyclesToKer]
  exact (iCycles_moduleCatCyclesMk _ _ _ _ _ _).symm

variable {K L n} in
/-- The cross product of the classes of `z` and `w`, followed by a chain map `φ` from the tensor
product, is the class of `φ (z ⊗ w)`. -/
theorem homologyMap_homologyCross_kerClass {M : ChainComplex (ModuleCat.{u} R) ℕ}
    (φ : HomologicalComplex.tensorObj K L ⟶ M) {p q p' q' n' : ℕ} (h : p + q = n)
    (hp : (ComplexShape.down ℕ).next p = p') (hq : (ComplexShape.down ℕ).next q = q')
    (hn : (ComplexShape.down ℕ).next n = n') (z : LinearMap.ker (K.d p p').hom)
    (w : LinearMap.ker (L.d q q').hom) (v : LinearMap.ker (M.d n n').hom)
    (hv : φ.f n (ιTensorObj K L p q n h (z.1 ⊗ₜ[R] w.1)) = v.1) :
    (homologyMap φ n).hom ((homologyCross K L p q n h).hom
      (K.moduleCatKerHomologyClass hp z ⊗ₜ[R] L.moduleCatKerHomologyClass hq w)) =
      M.moduleCatKerHomologyClass hn v := by
  rw [moduleCatKerHomologyClass_apply, moduleCatKerHomologyClass_apply,
    moduleCatKerHomologyClass_apply]
  refine (moduleCat_homologyMap_homologyCross_tmul K L p q n h φ _ _).trans ?_
  congr 1
  apply M.moduleCat_iCycles_injective n
  refine (moduleCat_iCycles_cyclesMap_apply _ _ _ _).trans ?_
  refine Eq.trans (Eq.trans (congrArg (φ.f n) ?_) hv) (iCycles_moduleCatCyclesMk _ _ _ _ _ _).symm
  refine (congrArg (fun f => f.hom (K.moduleCatCyclesMk z.1 p' hp z.2 ⊗ₜ[R]
    L.moduleCatCyclesMk w.1 q' hq w.2)) (cyclesCross_iCycles K L p q n h)).trans ?_
  refine congrArg (ιTensorObj K L p q n h) ?_
  exact congrArg₂ (fun a b => a ⊗ₜ[R] b) (iCycles_moduleCatCyclesMk _ _ _ _ _ _)
    (iCycles_moduleCatCyclesMk _ _ _ _ _ _)

end Complexes

/-! ### The join product in homology -/

section Faces

variable {α β γ : Type u} [LinearOrder α] [LinearOrder β] [LinearOrder γ] {i : α ↪o γ} {j : β ↪o γ}
  (R : Type u) [CommRing R] {S : Set (Finset α)} {T : Set (Finset β)} {U : Set (Finset γ)}
  (hij : ∀ a b, i a < j b) (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (hT : ∀ s ∈ T, ∀ t ⊆ s, t ∈ T)
  (hU : ∀ u, u ∈ U ↔ ∃ s ∈ S, ∃ t ∈ T, s.map i.toEmbedding ∪ t.map j.toEmbedding = u)

include hS hT hU in
theorem joinFaces_down : ∀ s ∈ U, ∀ t ⊆ s, t ∈ U := by
  classical
  intro u hu v hv
  obtain ⟨s, hs, t, ht, rfl⟩ := (hU u).1 hu
  refine (hU v).2 ⟨s.filter fun a => i a ∈ v, hS s hs _ (Finset.filter_subset _ _),
    t.filter fun b => j b ∈ v, hT t ht _ (Finset.filter_subset _ _), ?_⟩
  ext x
  simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter]
  constructor
  · rintro (⟨a, ⟨-, ha⟩, rfl⟩ | ⟨b, ⟨-, hb⟩, rfl⟩)
    exacts [ha, hb]
  · intro hx
    rcases Finset.mem_union.1 (hv hx) with h | h
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 h
      exact Or.inl ⟨a, ⟨ha, hx⟩, rfl⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 h
      exact Or.inr ⟨b, ⟨hb, hx⟩, rfl⟩

/-- The chain complex of a join as a tensor product, for a set `U` that consists of the unions of
the faces. -/
def joinComplexIso : HomologicalComplex.tensorObj (faceComplex R hS) (faceComplex R hT) ≅
    faceComplex R (joinFaces_down hS hT hU) :=
  joinIso R hij (fun s hs t ht => (hU _).2 ⟨s, hs, t, ht, rfl⟩) hS hT (joinFaces_down hS hT hU)
    fun u hu => (hU u).1 hu

include hij hU in
/-- The join of two cycles is a cycle. -/
theorem chainJoin_mem_cycles {p q d : ℕ} (h : p + q + 1 = d) {x : Finset α →₀ R}
    {y : Finset β →₀ R} (hx : x ∈ cycles R S p) (hy : y ∈ cycles R T q) :
    chainJoin R i j x y ∈ cycles R U d := by
  refine mem_cycles.2 ⟨supp_chainJoin hij (fun s hs t ht => (hU _).2 ⟨s, hs, t, ht, rfl⟩)
    (by omega) (mem_cycles.1 hx).1 (mem_cycles.1 hy).1, ?_⟩
  rw [bd_chainJoin hij (fun s hs => ((supp_iff R).1 (mem_cycles.1 hx).1 s hs).2),
    (mem_cycles.1 hx).2, (mem_cycles.1 hy).2, map_zero, map_zero, LinearMap.zero_apply, smul_zero,
    add_zero]

/-- The cross product of the classes of two cycles, in the chain complex of the join. -/
theorem joinComplexIso_homologyCross {p q d : ℕ} (h : p + q + 1 = d) (x : cycles R S p)
    (y : cycles R T q) :
    (homologyMap (joinComplexIso R hij hS hT hU).hom (d + 1)).hom
      ((homologyCross (faceComplex R hS) (faceComplex R hT) (p + 1) (q + 1) (d + 1)
        (by omega)).hom (faceComplexClass R hS p x ⊗ₜ faceComplexClass R hT q y)) =
      faceComplexClass R (joinFaces_down hS hT hU) d
        ⟨chainJoin R i j x y, chainJoin_mem_cycles R hij hU h x.2 y.2⟩ := by
  refine homologyMap_homologyCross_kerClass _ _ (by simp) (by simp) (by simp)
    (faceCyclesEquiv R hS p x) (faceCyclesEquiv R hT q y) (faceCyclesEquiv R _ d
      ⟨chainJoin R i j x y, chainJoin_mem_cycles R hij hU h x.2 y.2⟩) ?_
  exact congrArg (fun f => f.hom ((faceCyclesEquiv R hS p x).1 ⊗ₜ[R] (faceCyclesEquiv R hT q y).1))
    (ι_joinHomX R hij (fun s hs t ht => (hU _).2 ⟨s, hs, t, ht, rfl⟩) hS hT
      (joinFaces_down hS hT hU) (p + 1) (q + 1) (d + 1) (by omega))

/-- **The join product** `H̃_p(S; R) ⊗ H̃_q(T; R) → H̃_{p + q + 1}(U; R)`, where `U` is the set of
the faces of the join of `S` and `T`. -/
def redHomJoin {p q d : ℕ} (h : p + q + 1 = d) :
    RedHom R S p ⊗[R] RedHom R T q →ₗ[R] RedHom R U d :=
  (faceComplexHomologyEquiv R (joinFaces_down hS hT hU) d).symm.toLinearMap ∘ₗ
    (homologyMap (joinComplexIso R hij hS hT hU).hom (d + 1)).hom ∘ₗ
      (homologyCross (faceComplex R hS) (faceComplex R hT) (p + 1) (q + 1) (d + 1)
        (by omega)).hom ∘ₗ
        TensorProduct.map (faceComplexHomologyEquiv R hS p).toLinearMap
          (faceComplexHomologyEquiv R hT q).toLinearMap

/-- The join product of the classes of the cycles `x` and `y` is the class of the join `x * y`. -/
theorem redHomJoin_homClass {p q d : ℕ} (h : p + q + 1 = d) (x : cycles R S p)
    (y : cycles R T q) :
    redHomJoin R hij hS hT hU h (homClass R S p x ⊗ₜ homClass R T q y) =
      homClass R U d ⟨chainJoin R i j x y, chainJoin_mem_cycles R hij hU h x.2 y.2⟩ := by
  refine (LinearEquiv.symm_apply_eq _).2 ?_
  rw [faceComplexHomologyEquiv_homClass, ← joinComplexIso_homologyCross R hij hS hT hU h]
  refine congrArg (fun z => (homologyMap (joinComplexIso R hij hS hT hU).hom (d + 1)).hom
      ((homologyCross (faceComplex R hS) (faceComplex R hT) (p + 1) (q + 1) (d + 1)
        (by omega)).hom z)) ?_
  exact congrArg₂ (fun a b => a ⊗ₜ[R] b) (faceComplexHomologyEquiv_homClass R hS p x)
    (faceComplexHomologyEquiv_homClass R hT q y)

theorem projective_faceComplex_homology {v : α} (hv : {v} ∈ S)
    (hproj : ∀ p, Module.Projective R (RedHom R S p)) (p : ℕ) :
    Module.Projective R ((faceComplex R hS).homology p) := by
  rcases p with _ | p
  · have := subsingleton_homology_zero R hS hv
    infer_instance
  · have := hproj p
    exact Module.Projective.of_equiv (faceComplexHomologyEquiv R hS p)

/-- **The Künneth theorem for joins.** Let `S` and `T` be sets of faces that contain a vertex, and
`U` the set of the faces of the join. If the reduced homology of `S` with coefficients in `R` is
projective, for instance if `R` is a field, then the join products give an isomorphism
`⨁_{p + q = d} H̃_p(S; R) ⊗ H̃_q(T; R) ≅ H̃_{d + 1}(U; R)`. -/
theorem exists_redHomJoinEquiv {v : α} (hv : {v} ∈ S) {w : β} (hw : {w} ∈ T)
    (hproj : ∀ p, Module.Projective R (RedHom R S p)) (d : ℕ) :
    ∃ e : (⨁ x : Finset.antidiagonal d, RedHom R S x.1.1 ⊗[R] RedHom R T x.1.2) ≃ₗ[R]
      RedHom R U (d + 1), ∀ x z, e (DirectSum.lof R (Finset.antidiagonal d)
        (fun x => RedHom R S x.1.1 ⊗[R] RedHom R T x.1.2) x z) =
          redHomJoin R hij hS hT hU (congrArg (· + 1) (Finset.mem_antidiagonal.1 x.2)) z := by
  have hpr := projective_faceComplex_homology R hS hv hproj
  have hfr (p : ℕ) : Module.Projective R ((faceComplex R hS).X p) := inferInstance
  have hiso := isIso_homologyKunneth_of_projective (faceComplex R hS) (faceComplex R hT) (d + 2)
  let e : Finset.antidiagonal d → (fun x : ℕ × ℕ => x.1 + x.2) ⁻¹' {d + 2} := fun x =>
    ⟨(x.1.1 + 1, x.1.2 + 1), by
      have := Finset.mem_antidiagonal.1 x.2
      change x.1.1 + 1 + (x.1.2 + 1) = d + 2
      omega⟩
  have he : Function.Injective e := by
    rintro ⟨⟨p, q⟩, h⟩ ⟨⟨p', q'⟩, h'⟩ hh
    have := Prod.ext_iff.1 (congrArg Subtype.val hh)
    simp only [e, add_left_inj] at this
    exact Subtype.ext (Prod.ext this.1 this.2)
  obtain ⟨F, hF⟩ := exists_directSum_equiv_of_subsingleton (R := R) e he
    (fun x => (faceComplex R hS).homology x.1.1 ⊗[R] (faceComplex R hT).homology x.1.2) (by
      rintro ⟨⟨p, q⟩, h⟩ hx
      have h : p + q = d + 2 := h
      rcases p with _ | p
      · have := subsingleton_homology_zero R hS hv
        infer_instance
      · rcases q with _ | q
        · have := subsingleton_homology_zero R hT hw
          infer_instance
        · exact absurd rfl (hx ⟨(p, q), Finset.mem_antidiagonal.2 (by omega)⟩))
  let E₁ : (⨁ x : Finset.antidiagonal d, RedHom R S x.1.1 ⊗[R] RedHom R T x.1.2) ≃ₗ[R]
      ⨁ x : Finset.antidiagonal d, (faceComplex R hS).homology (e x).1.1 ⊗[R]
        (faceComplex R hT).homology (e x).1.2 :=
    DFinsupp.mapRange.linearEquiv fun x => TensorProduct.congr
      (faceComplexHomologyEquiv R hS x.1.1) (faceComplexHomologyEquiv R hT x.1.2)
  refine ⟨E₁.trans (F.trans ((kunnethEquiv _ _ _ hiso).trans
    ((homologyMapIso (joinComplexIso R hij hS hT hU) (d + 2)).toLinearEquiv.trans
      (faceComplexHomologyEquiv R (joinFaces_down hS hT hU) (d + 1)).symm))), fun x z => ?_⟩
  have h₁ : E₁ (DirectSum.lof R (Finset.antidiagonal d)
        (fun x => RedHom R S x.1.1 ⊗[R] RedHom R T x.1.2) x z) =
      DirectSum.lof R (Finset.antidiagonal d) (fun x => (faceComplex R hS).homology (e x).1.1 ⊗[R]
        (faceComplex R hT).homology (e x).1.2) x (TensorProduct.congr
      (faceComplexHomologyEquiv R hS x.1.1) (faceComplexHomologyEquiv R hT x.1.2) z) :=
    DFinsupp.mapRange_single (hf := fun _ => map_zero _)
  refine congrArg (faceComplexHomologyEquiv R (joinFaces_down hS hT hU) (d + 1)).symm ?_
  refine congrArg (homologyMap (joinComplexIso R hij hS hT hU).hom (d + 2)).hom ?_
  refine (congrArg (fun z => kunnethEquiv _ _ _ hiso (F z)) h₁).trans ?_
  exact (congrArg (kunnethEquiv _ _ _ hiso) (hF x _)).trans (kunnethEquiv_lof _ _ _ hiso (e x) _)

section PrincipalIdealDomain

variable [IsDomain R] [IsPrincipalIdealRing R]

instance projective_faceComplex_cycles (q : ℕ) : Projective ((faceComplex R hT).cycles q) :=
  have : Module.Projective R ((faceComplex R hT).cycles q) := Module.Projective.of_free
  ModuleCat.projective_of_categoryTheory_projective _

instance projective_faceComplex_cokernel (q : ℕ) :
    Projective (cokernel ((faceComplex R hT).iCycles q)) :=
  have : Module.Projective R (cokernel ((faceComplex R hT).iCycles q) : ModuleCat.{u} R) :=
    Module.Projective.of_free
  ModuleCat.projective_of_categoryTheory_projective _

/-- **The Künneth sequence of a join** over a principal ideal domain,
`⨁_{p + q = m + 1} H_p(S) ⊗ H_q(T) → H_{m + 1}(U) → ⨁_{p + q = m} Tor₁(H_p(S), H_q(T))`,
where `H_p(S)` is the homology of `TopComb.PosetProducts.faceComplex` and thus the reduced homology
of `S` in degree `p - 1` (`TopComb.PosetProducts.faceComplexHomologyEquiv`). -/
def joinKunnethShortComplex (m : ℕ) : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk (X₂ := (faceComplex R (joinFaces_down hS hT hU)).homology (m + 1))
    (homologyKunneth (faceComplex R hS) (faceComplex R hT) (m + 1) ≫
      homologyMap (joinComplexIso R hij hS hT hU).hom (m + 1))
    (homologyMap (joinComplexIso R hij hS hT hU).inv (m + 1) ≫
      homologyToTor (faceComplex R hS) (faceComplex R hT) m) (by
        rw [Category.assoc, ← homologyMap_comp_assoc, Iso.hom_inv_id, homologyMap_id,
          Category.id_comp, homologyKunneth_comp_homologyToTor])

/-- The Künneth sequence of a join is isomorphic to that of the tensor product of the chain
complexes. -/
def joinKunnethShortComplexIso (m : ℕ) :
    homologyKunnethShortComplex (faceComplex R hS) (faceComplex R hT) m ≅
      joinKunnethShortComplex R hij hS hT hU m :=
  ShortComplex.isoMk (Iso.refl _) (homologyMapIso (joinComplexIso R hij hS hT hU) (m + 1))
    (Iso.refl _) (by simp [joinKunnethShortComplex, homologyKunnethShortComplex])
    (by
      simp only [joinKunnethShortComplex, homologyKunnethShortComplex, homologyMapIso_hom,
        Iso.refl_hom, Category.comp_id]
      rw [← homologyMap_comp_assoc, Iso.hom_inv_id, homologyMap_id, Category.id_comp])

/-- **The Künneth theorem for joins over a principal ideal domain**: the Künneth sequence is a short
exact sequence. -/
theorem joinKunnethShortComplex_shortExact (m : ℕ) :
    (joinKunnethShortComplex R hij hS hT hU m).ShortExact :=
  ShortComplex.shortExact_of_iso (joinKunnethShortComplexIso R hij hS hT hU m)
    (homologyKunnethShortComplex_shortExact _ _ m)

/-- The Künneth sequence of a join splits. -/
theorem nonempty_joinKunnethShortComplex_splitting (m : ℕ) :
    Nonempty (joinKunnethShortComplex R hij hS hT hU m).Splitting :=
  ⟨(homologyKunnethShortComplexSplitting (faceComplex R hS) (faceComplex R hT) m).ofIso
    (joinKunnethShortComplexIso R hij hS hT hU m)⟩

end PrincipalIdealDomain

end Faces

end TopComb.PosetProducts
