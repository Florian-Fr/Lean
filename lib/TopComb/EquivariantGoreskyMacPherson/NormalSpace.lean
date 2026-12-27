module

public import TopComb.EquivariantGoreskyMacPherson.HomologyDecomposition

/-!
# The parts of the homology of the complement and the intervals of the lattice

Let `W` be a system of subspaces of `V` that is indexed by a finite lattice `L`, with `W ⊤ = V`, and
let `x < ⊤`. The quotients `W a ⧸ W x`, `a ≥ x`, form a system of subspaces of `V ⧸ W x`, and the
projection from the complement of the `W a`, `x ≤ a < ⊤`, to its complement is a homotopy
equivalence. Together with the case `W x = 0` this gives the part `A.localPart F q x` of the
homology at every `x < ⊤`:

* `TopComb.FlatSystem.exists_localPart_equiv`: there is an isomorphism of `A.localPart F q x` with
  the reduced cohomology `H̃ᵈ(Δ(x, ⊤); F)` of the order complex of the open interval, where
  `d = codim (W x) - q - 2`. If `g` is a linear automorphism with `g (W a) = W (γ a)` and `γ x = x`,
  then the action of `g` corresponds to the action of `γ` on the order complex, multiplied by the
  sign of the determinant of `g` on the normal space `V ⧸ W x`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology TopologicalSpace SSet Module
open scoped unitInterval

namespace TopComb.EquivariantGM

section Reduced

variable (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M]

theorem reducedMap_comp {X Y Z : SSet.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (d : ℤ)
    (z : augCellCohomology R M Z d) :
    reducedMap R M f d (reducedMap R M g d z) = reducedMap R M (f ≫ g) d z := by
  have h : augCellCochainsMap R M (f ≫ g) =
      augCellCochainsMap R M g ≫ augCellCochainsMap R M f := by
    ext n : 1
    cases n <;> rfl
  unfold reducedMap
  rw [h, HomologicalComplex.extendMap_comp, HomologicalComplex.homologyMap_comp]
  rfl

theorem reducedMap_id {X : SSet.{0}} (d : ℤ) (z : augCellCohomology R M X d) :
    reducedMap R M (𝟙 X) d z = z := by
  have h : augCellCochainsMap R M (𝟙 X) = 𝟙 _ := by
    ext n : 1
    cases n <;> rfl
  unfold reducedMap
  rw [h, HomologicalComplex.extendMap_id, HomologicalComplex.homologyMap_id]
  rfl

/-- An order isomorphism induces an isomorphism of the reduced cohomology of the order complexes. -/
def orderReducedEquiv {P Q : Type} [PartialOrder P] [PartialOrder Q] (φ : P ≃o Q) (d : ℤ) :
    augCellCohomology R M (nerve Q) d ≃ₗ[R] augCellCohomology R M (nerve P) d :=
  LinearEquiv.ofLinearMap (reducedMap R M (nerveMap φ.monotone.functor) d)
    (reducedMap R M (nerveMap φ.symm.monotone.functor) d)
    (LinearMap.ext fun z => (reducedMap_comp R M _ _ d z).trans (by
      have h : nerveMap φ.monotone.functor ≫ nerveMap φ.symm.monotone.functor = 𝟙 (nerve P) := by
        ext n t i
        exact φ.symm_apply_apply _
      rw [h, reducedMap_id]
      rfl))
    (LinearMap.ext fun z => (reducedMap_comp R M _ _ d z).trans (by
      have h : nerveMap φ.symm.monotone.functor ≫ nerveMap φ.monotone.functor = 𝟙 (nerve Q) := by
        ext n t i
        exact φ.apply_symm_apply _
      rw [h, reducedMap_id]
      rfl))

/-- The isomorphism of an order isomorphism is compatible with the order automorphisms. -/
theorem orderReducedEquiv_comm {P Q : Type} [PartialOrder P] [PartialOrder Q] (φ : P ≃o Q)
    (γ : P ≃o P) (δ : Q ≃o Q) (h : ∀ a, φ (γ a) = δ (φ a)) (d : ℤ)
    (z : augCellCohomology R M (nerve Q) d) :
    orderReducedEquiv R M φ d (orderReducedMap R M δ d z) =
      orderReducedMap R M γ d (orderReducedEquiv R M φ d z) := by
  refine (reducedMap_comp R M _ _ d z).trans (Eq.trans ?_ (reducedMap_comp R M _ _ d z).symm)
  have h' : nerveMap φ.monotone.functor ≫ nerveMap δ.monotone.functor =
      nerveMap γ.monotone.functor ≫ nerveMap φ.monotone.functor := by
    ext n t i
    exact (h _).symm
  rw [h']

end Reduced

section Interval

variable {L : Type} [Lattice L] [BoundedOrder L]

/-- The order automorphism of the open interval `(x, ⊤)` that is induced by an automorphism of the
lattice that fixes `x`. -/
def intervalMap (γ : L ≃o L) {x : L} (hγ : γ x = x) : Ioo x ⊤ ≃o Ioo x ⊤ where
  toFun a := ⟨γ a, hγ.symm.trans_lt (γ.lt_iff_lt.2 a.2.1), (γ.lt_iff_lt.2 a.2.2).trans_eq γ.map_top⟩
  invFun a := ⟨γ.symm a, ((γ.symm_apply_eq.2 hγ.symm).symm).trans_lt (γ.symm.lt_iff_lt.2 a.2.1),
    (γ.symm.lt_iff_lt.2 a.2.2).trans_eq γ.symm.map_top⟩
  left_inv a := Subtype.ext (γ.symm_apply_apply a)
  right_inv a := Subtype.ext (γ.apply_symm_apply a)
  map_rel_iff' := γ.le_iff_le

/-- The automorphism of the filter of the elements above a fixed element. -/
def upperMap (γ : L ≃o L) {x : L} (hγ : γ x = x) : Ici x ≃o Ici x where
  toFun a := ⟨γ a, hγ.symm.trans_le (γ.le_iff_le.2 a.2)⟩
  invFun a := ⟨γ.symm a, ((γ.symm_apply_eq.2 hγ.symm).symm).trans_le (γ.symm.le_iff_le.2 a.2)⟩
  left_inv a := Subtype.ext (γ.symm_apply_apply a)
  right_inv a := Subtype.ext (γ.apply_symm_apply a)
  map_rel_iff' := γ.le_iff_le

/-- The proper part of the lattice of the elements above `x` is the open interval `(x, ⊤)`. -/
def properUpperEquiv (x : L) : Ioo x ⊤ ≃o Ioo (⊥ : Ici x) ⊤ where
  toFun a := ⟨⟨a, a.2.1.le⟩, a.2.1, a.2.2⟩
  invFun a := ⟨a.1.1, a.2.1, a.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end Interval

end TopComb.EquivariantGM

namespace TopComb.FlatSystem

open EquivariantGM AlexanderDuality

variable {L V V' : Type} [Lattice L] [BoundedOrder L] [Fintype L] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] (A : FlatSystem L V) {x : L}
  (π : V →L[ℝ] V') (hk : LinearMap.ker (π : V →ₗ[ℝ] V') = A.space x)

section Quotient

include hk in
omit [BoundedOrder L] [Fintype L] in
theorem mem_map_iff {a : L} (h : x ≤ a) (v : V) :
    π v ∈ (A.space a).map (π : V →ₗ[ℝ] V') ↔ v ∈ A.space a := by
  refine ⟨?_, fun hv => ⟨v, hv, rfl⟩⟩
  rintro ⟨u, hu, huv⟩
  have h₁ : v - u ∈ A.space x := by
    rw [← hk, LinearMap.mem_ker, map_sub]
    exact sub_eq_zero.2 huv.symm
  have h₂ := (A.space a).add_mem hu (A.mono h h₁)
  rwa [add_sub_cancel] at h₂

/-- **The system in the normal space**: the images of the subspaces `W a`, `a ≥ x`, under a linear
map with the kernel `W x`. -/
def quotientSystem : FlatSystem (Ici x) V' where
  space a := (A.space a).map (π : V →ₗ[ℝ] V')
  mono _ _ h := Submodule.map_mono (A.mono h)
  exists_mem_inf {a b v} ha hb := by
    obtain ⟨u, hu, rfl⟩ := ha
    obtain ⟨c, hca, hcb, hc⟩ := A.exists_mem_inf hu ((A.mem_map_iff π hk b.2 u).1 hb)
    exact ⟨⟨c ⊔ x, mem_Ici.2 le_sup_right⟩, sup_le hca a.2, sup_le hcb b.2,
      u, A.mono le_sup_left hc, rfl⟩
  vector a := π (A.vector a)
  vector_mem a := ⟨_, A.vector_mem a, rfl⟩
  vector_notMem {a b} h h' := A.vector_notMem h ((A.mem_map_iff π hk b.2 _).1 h')

omit [BoundedOrder L] [Fintype L] in
theorem quotientSystem_space_bot : (A.quotientSystem π hk).space ⊥ = ⊥ := by
  change (A.space x).map (π : V →ₗ[ℝ] V') = ⊥
  rw [← hk]
  exact (Submodule.eq_bot_iff _).2 (by rintro _ ⟨v, hv, rfl⟩; exact hv)

omit [Fintype L] in
theorem quotientSystem_space_top (hπ : Function.Surjective π) (htop : A.space ⊤ = ⊤) :
    (A.quotientSystem π hk).space ⊤ = ⊤ := by
  change (A.space ⊤).map (π : V →ₗ[ℝ] V') = ⊤
  rw [htop, Submodule.map_top]
  exact LinearMap.range_eq_top.2 hπ

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ V']

theorem mem_upperOpen_quotientSystem {y : L} (hy : x ≤ y) (v : V) :
    v ∈ A.upperOpen y ↔ π v ∈ (A.quotientSystem π hk).upperOpen ⟨y, hy⟩ := by
  rw [mem_upperOpen, mem_upperOpen]
  constructor
  · intro h a ha hat hv
    exact h a ha hat ((A.mem_map_iff π hk a.2 v).1 hv)
  · intro h a ha hat hv
    exact h ⟨a, hy.trans ha⟩ ha hat ((A.mem_map_iff π hk (hy.trans ha) v).2 hv)

/-- The projection of the complement in `V` to the complement in the normal space. -/
def quotientProjection {y : L} (hy : x ≤ y) :
    C(A.upperOpen y, (A.quotientSystem π hk).upperOpen ⟨y, hy⟩) :=
  ⟨fun v => ⟨π v, (A.mem_upperOpen_quotientSystem π hk hy v).1 v.2⟩, by fun_prop⟩

/-- The projection of the complement in `V` to the complement in the normal space induces
isomorphisms in homology. -/
theorem bijective_quotientProjection (hπ : Function.Surjective π) (F : ModuleCat.{0} ℤ) (q : ℕ)
    {y : L} (hy : x ≤ y) : Function.Bijective
      (singularHomologyMap F q (TopCat.ofHom (A.quotientProjection π hk hy))) := by
  obtain ⟨r, hr⟩ := (π : V →ₗ[ℝ] V').exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hπ)
  have hr' : ∀ v, π (r v) = v := fun v => LinearMap.congr_fun hr v
  have hrc : Continuous r := r.continuous_of_finiteDimensional
  let s : C((A.quotientSystem π hk).upperOpen ⟨y, hy⟩, A.upperOpen y) :=
    ⟨fun v => ⟨r v, (A.mem_upperOpen_quotientSystem π hk hy _).2 (by rw [hr']; exact v.2)⟩,
      (hrc.comp continuous_subtype_val).subtype_mk _⟩
  let e : ContinuousMap.HomotopyEquiv (A.upperOpen y)
      ((A.quotientSystem π hk).upperOpen ⟨y, hy⟩) :=
    { toFun := A.quotientProjection π hk hy
      invFun := s
      left_inv := ⟨
        { toFun := fun p => ⟨(1 - (p.1 : ℝ)) • r (π p.2) + (p.1 : ℝ) • (p.2 : V),
            (A.mem_upperOpen_quotientSystem π hk hy _).2 (by
              rw [map_add, map_smul, map_smul, hr', ← add_smul, sub_add_cancel, one_smul]
              exact (A.mem_upperOpen_quotientSystem π hk hy _).1 p.2.2)⟩
          continuous_toFun := by
            refine Continuous.subtype_mk ?_ _
            have h₁ : Continuous fun p : I × A.upperOpen y => r (π p.2) :=
              hrc.comp (π.continuous.comp (continuous_subtype_val.comp continuous_snd))
            fun_prop
          map_zero_left := fun v => Subtype.ext (by simp [s, quotientProjection])
          map_one_left := fun v => Subtype.ext (by simp) }⟩
      right_inv := by
        have h : (A.quotientProjection π hk hy).comp s = ContinuousMap.id _ :=
          ContinuousMap.ext fun v => Subtype.ext (hr' v)
        rw [h] }
  have h := e.singularHomologyIso_hom F q
  have h₁ : singularHomologyMap F q (TopCat.ofHom (A.quotientProjection π hk hy)) =
      (e.singularHomologyIso F q).hom := h.symm
  rw [h₁]
  exact ConcreteCategory.bijective_of_isIso (e.singularHomologyIso F q).hom

end Quotient

section Main

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ V']

/-- The projection to the normal space maps the part of the homology at `x` onto the part at the
smallest element. -/
theorem exists_localPart_quotient_equiv (hπ : Function.Surjective π) (F : ModuleCat.{0} ℤ) (q : ℕ) :
    ∃ e : A.localPart F q x ≃+ (A.quotientSystem π hk).localPart F q ⊥,
      ∀ c, (e c : singularHomology F q (TopCat.of ((A.quotientSystem π hk).upperOpen ⊥))) =
        singularHomologyMap F q (TopCat.ofHom (A.quotientProjection π hk le_rfl)) c := by
  let p := fun {y : L} (hy : x ≤ y) =>
    (singularHomologyMap F q (TopCat.ofHom (A.quotientProjection π hk hy))).hom
  have hp : ∀ {y : L} (hy : x ≤ y), Function.Bijective (p hy) := fun hy =>
    A.bijective_quotientProjection π hk hπ F q hy
  have h₁ : ∀ {y : L} (hy : x ≤ y) c, (A.quotientSystem π hk).restrictHomology F q
      (show (⊥ : Ici x) ≤ ⟨y, hy⟩ from hy) (p le_rfl c) = p hy (A.restrictHomology F q hy c) :=
    fun hy c => (singularHomologyMap_comp_apply _ _ c).trans (singularHomologyMap_comp_apply
      (TopCat.ofHom (openIncl (A.upperOpen_mono hy)))
      (TopCat.ofHom (A.quotientProjection π hk hy)) c).symm
  have h₂ : ∀ c, p le_rfl c ∈ (A.quotientSystem π hk).localPart F q ⊥ ↔ c ∈ A.localPart F q x := by
    intro c
    rw [mem_localPart, mem_localPart]
    constructor
    · intro h y hy
      refine (injective_iff_map_eq_zero _).1 (hp hy.le).1 _ ?_
      rw [← h₁]
      exact h ⟨y, hy.le⟩ hy
    · intro h y hy
      refine (h₁ y.2 c).trans ?_
      rw [h y hy, map_zero]
  let f : A.localPart F q x →+ (A.quotientSystem π hk).localPart F q ⊥ :=
    { toFun := fun c => ⟨p le_rfl c, (h₂ c).2 c.2⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun c c' => Subtype.ext (map_add _ c.1 c'.1) }
  have hf : Function.Bijective f := by
    refine ⟨fun c c' h => Subtype.ext ((hp le_rfl).1 ?_), fun c => ?_⟩
    · exact (Subtype.ext_iff.1 h :)
    · obtain ⟨b, hb⟩ := (hp le_rfl).2 c.1
      exact ⟨⟨b, (h₂ b).1 (hb ▸ c.2)⟩, Subtype.ext hb⟩
  exact ⟨AddEquiv.ofBijective f hf, fun c => rfl⟩

variable (q : ℕ) (F : Type) [AddCommGroup F]

omit [BoundedOrder L] [Fintype L] [FiniteDimensional ℝ V] in
/-- A linear automorphism with `g (W a) = W (γ a)` preserves `W x` if `γ x = x`. -/
theorem le_comap_of_fixed {γ : L ≃o L} {g : V ≃L[ℝ] V}
    (hg : ∀ a v, v ∈ A.space a ↔ g v ∈ A.space (γ a)) (hγ : γ x = x) :
    A.space x ≤ (A.space x).comap (g : V →ₗ[ℝ] V) := fun v hv => by
  have := (hg x v).1 hv
  rwa [hγ] at this

/-- **The determinant on the normal space**: the determinant of the endomorphism of `V ⧸ W x` that
is induced by a linear automorphism `g` that preserves `W x`. -/
def normalDet (x : L) (g : V ≃L[ℝ] V) (h : A.space x ≤ (A.space x).comap (g : V →ₗ[ℝ] V)) : ℝ :=
  LinearMap.det ((A.space x).mapQ (A.space x) (g : V →ₗ[ℝ] V) h)

/-- **The part of the homology at a flat**: let `W ⊤ = V`, `x < ⊤` and
`d = dim V - dim (W x) - q - 2`. There is an isomorphism of the part of the homology at `x` with the
reduced cohomology `H̃ᵈ(Δ(x, ⊤); F)` of the order complex of the open interval `(x, ⊤)`. For every
linear automorphism `g` of `V` and every automorphism `γ` of `L` with `g (W a) = W (γ a)` and
`γ x = x`, the action of `g` on the part at `x` corresponds to the action of `γ` on the order
complex, multiplied by the sign of the determinant of `g` on the normal space `V ⧸ W x`. -/
theorem exists_localPart_equiv (htop : A.space ⊤ = ⊤) (hx : x < ⊤) (d : ℤ)
    (hd : d + 2 + q = finrank ℝ (V ⧸ A.space x)) :
    ∃ e : A.localPart (ModuleCat.of ℤ F) q x ≃+ augCellCohomology ℤ F (nerve (Ioo x ⊤)) d,
      ∀ (γ : L ≃o L) (g : V ≃L[ℝ] V) (hg : ∀ a v, v ∈ A.space a ↔ g v ∈ A.space (γ a))
        (hγ : γ x = x) (c c' : A.localPart (ModuleCat.of ℤ F) q x),
        A.linearHomology (ModuleCat.of ℤ F) q hg hγ c.1 = c'.1 →
          orderReducedMap ℤ F (intervalMap γ hγ) d (e c') =
            (SignType.sign (A.normalDet x g (A.le_comap_of_fixed hg hγ)) : ℤ) • e c := by
  let _ : Fintype (Ici x) := Fintype.ofFinite _
  let V' := EuclideanSpace ℝ (Fin (finrank ℝ (V ⧸ A.space x)))
  let φ : (V ⧸ A.space x) ≃ₗ[ℝ] V' := LinearEquiv.ofFinrankEq _ _ (by simp [V'])
  let π : V →L[ℝ] V' := LinearMap.toContinuousLinearMap (φ.toLinearMap ∘ₗ (A.space x).mkQ)
  have hπ : Function.Surjective π := φ.surjective.comp (A.space x).mkQ_surjective
  have hk : LinearMap.ker (π : V →ₗ[ℝ] V') = A.space x := by
    change LinearMap.ker (φ.toLinearMap ∘ₗ (A.space x).mkQ) = _
    rw [LinearEquiv.ker_comp, Submodule.ker_mkQ]
  obtain ⟨e₁, h₁⟩ := A.exists_localPart_quotient_equiv π hk hπ (ModuleCat.of ℤ F) q
  obtain ⟨e₂, h₂⟩ := (A.quotientSystem π hk).exists_localPart_bot_equiv q F
    (A.quotientSystem_space_top π hk hπ htop) (A.quotientSystem_space_bot π hk) hx d
      (by rw [hd]; simp [V'])
  let ψ := orderReducedEquiv ℤ F (properUpperEquiv x) d
  refine ⟨e₁.trans (e₂.trans ψ.toAddEquiv), fun γ g hg hγ c c' hc => ?_⟩
  have hx' := A.le_comap_of_fixed hg hγ
  have hx'' : (A.space x).map (g.toLinearEquiv : V →ₗ[ℝ] V) = A.space x := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 hx') fun v hv => ⟨g.symm v, ?_, by simp⟩
    refine (hg x _).2 ?_
    rwa [g.apply_symm_apply, hγ]
  let g₀ : (V ⧸ A.space x) ≃ₗ[ℝ] (V ⧸ A.space x) :=
    Submodule.Quotient.equiv _ _ g.toLinearEquiv hx''
  let g' : V' ≃L[ℝ] V' := (φ.symm.trans (g₀.trans φ)).toContinuousLinearEquiv
  have hg' : ∀ v, g' (π v) = π (g v) := fun v => by
    change φ (g₀ (φ.symm (φ (Submodule.Quotient.mk v)))) = φ (Submodule.Quotient.mk (g v))
    rw [φ.symm_apply_apply]
    rfl
  have hdet : (g' : V' →L[ℝ] V').det = A.normalDet x g hx' := by
    have h := LinearMap.det_conj ((A.space x).mapQ (A.space x) (g : V →ₗ[ℝ] V) hx') φ
    exact h
  have hgg : ∀ (a : Ici x) v, v ∈ (A.quotientSystem π hk).space a ↔
      g' v ∈ (A.quotientSystem π hk).space (upperMap γ hγ a) := fun a v => by
    obtain ⟨u, rfl⟩ := hπ v
    rw [hg']
    exact (A.mem_map_iff π hk a.2 u).trans ((hg _ _).trans
      (A.mem_map_iff π hk (upperMap γ hγ a).2 (g u)).symm)
  have h₃ := h₂ (upperMap γ hγ) g' hgg (e₁ c) (e₁ c') (by
    rw [h₁, h₁, ← hc]
    refine (singularHomologyMap_comp_apply _ _ _).trans
      (Eq.trans ?_ (singularHomologyMap_comp_apply _ _ _).symm)
    refine congrArg (fun f => singularHomologyMap (ModuleCat.of ℤ F) q f c.1) ?_
    exact ConcreteCategory.hom_ext _ _ fun v => Subtype.ext (hg' v))
  rw [hdet] at h₃
  change orderReducedMap ℤ F (intervalMap γ hγ) d (ψ (e₂ (e₁ c'))) = _ • ψ (e₂ (e₁ c))
  rw [← orderReducedEquiv_comm ℤ F (properUpperEquiv x) (intervalMap γ hγ)
    (properMap (upperMap γ hγ)) (fun _ => rfl) d, h₃, map_zsmul]

end Main

end TopComb.FlatSystem
