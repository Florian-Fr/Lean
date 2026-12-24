module

public import TopComb.CechBorel.Coinduced
public import Mathlib.Algebra.FiveLemma

@[expose] public section

/-!
# Equivariant tuple cohomology of a pair with free relative tuples

Let `K` be a complex on a `G`-set `W` and `L` a subcomplex, both invariant, such that `G` acts
freely on the tuples of `K` that are not tuples of `L`. The *cylinder* of `K` is the complex on
`W × G` whose faces are the finite sets with first entries in a face of `K`; for the nerve of a
`G`-covering it is the Borel nerve.

* `CechBorel.bijective_cylinderMap`: the projection `W × G → W` induces an isomorphism
  `Hⁿ_G(K, L; ρ) ≅ Hⁿ_G(cyl K, cyl L; ρ)` for every representation `ρ`. For coinduced coefficients
  it is an isomorphism since evaluation at `1` removes the action. In general `ρ` embeds in the
  coinduced module by `m ↦ (g ↦ ρ(g) m)`, and the exact sequences of the coefficients give the
  isomorphism by induction on the degree.
* `CechBorel.trivialMap`: the maps of equivariant maps of vertices for untwisted coefficients.
* `CechBorel.bijective_orbitMap`: for untwisted coefficients `Hⁿ_G(K, L; M)` is the cohomology of
  the orbit complexes `(K/G, L/G)` if the tuples of `K` over a tuple of `K/G` form one orbit.
-/

noncomputable section

open CategoryTheory Finset AbstractSimplicialComplex TopComb.Smith

namespace TopComb.CechBorel

universe u v

section Cylinder

variable {G : Type} [Group G] {W : Type u} [MulAction G W] {R : Type v} [CommRing R]
  {M : ModuleCat.{max u v} R}

/-- **The cylinder** of a complex `K` on `W`: the complex on `W × G` whose faces are the nonempty
finite sets with first entries in a face of `K`. -/
def cylinder (G : Type) (K : PreAbstractSimplicialComplex W) :
    PreAbstractSimplicialComplex (W × G) where
  faces := {s | s.Nonempty ∧ ∃ t ∈ K, ∀ w ∈ s, w.1 ∈ t}
  isRelLowerSet_faces := fun _ ⟨hs, t, ht, h⟩ =>
    ⟨hs, fun _ hts hne => ⟨hne, t, ht, fun w hw => h w (hts hw)⟩⟩

omit [Group G] [MulAction G W] in
theorem spans_cylinder {K : PreAbstractSimplicialComplex W} {n : ℕ} {w : Fin (n + 1) → W × G} :
    Spans (cylinder G K) w ↔ Spans K (Prod.fst ∘ w) := by
  classical
  refine ⟨fun ⟨s, ⟨_, t, ht, h⟩, hw⟩ => ⟨t, ht, fun i => h _ (hw i)⟩, fun ⟨t, ht, h⟩ =>
    ⟨univ.image w, ⟨univ_nonempty.image _, t, ht, fun v hv => ?_⟩, fun i =>
      mem_image_of_mem _ (mem_univ i)⟩⟩
  obtain ⟨i, -, rfl⟩ := mem_image.1 hv
  exact h i

omit [Group G] [MulAction G W] in
theorem carries_fst (K : PreAbstractSimplicialComplex W) :
    Carries (Prod.fst : W × G → W) (cylinder G K) K := fun _ ⟨_, t, ht, h⟩ => ⟨t, ht, h⟩

omit [Group G] [MulAction G W] in
theorem cylinder_mono {K L : PreAbstractSimplicialComplex W} (h : L ≤ K) :
    cylinder G L ≤ cylinder G K := fun _ ⟨hs, t, ht, hst⟩ => ⟨hs, t, h ht, hst⟩

omit [MulAction G W] in
theorem carries_cylinder {W' : Type u} {K : PreAbstractSimplicialComplex W}
    {K' : PreAbstractSimplicialComplex W'} {f : W → W'} (hf : Carries f K K') :
    Carries (Prod.map f (MonoidHom.id G)) (cylinder G K) (cylinder G K') := by
  classical
  rintro s ⟨hs, t, ht, hst⟩
  obtain ⟨t', ht', htt'⟩ := hf ht
  refine ⟨s.image _, ⟨hs.image _, t', ht', fun w hw => ?_⟩, fun w hw => mem_image_of_mem _ hw⟩
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hw
  exact htt' _ (hst v hv)

variable (K L : PreAbstractSimplicialComplex W)

/-- The map `Hⁿ_G(K, L; ρ) → Hⁿ_G(cyl K, cyl L; ρ)` of the projection `W × G → W`. -/
abbrev cylinderMap (ρ : Representation R G M) (n : ℕ) :
    tupleCohomology K L ρ n ⟶ tupleCohomology (cylinder G K) (cylinder G L) ρ n :=
  tupleCohomologyMap (ρ₁ := ρ) (ρ₂ := ρ) (MonoidHom.id G) Prod.fst (fun _ _ => rfl)
    (carries_fst K) (carries_fst L) LinearMap.id (fun _ _ => rfl) n

omit [MulAction G W] in
/-- Without an action the projection of the cylinder induces an isomorphism: `w ↦ (w, 1)` is an
inverse up to contiguity. -/
theorem isIso_cylinder_of_subsingleton {H : Type} [Group H] [Subsingleton H] [MulAction H W]
    [MulAction H (W × G)] (n : ℕ) :
    IsIso (tupleCohomologyMap (K₂ := K) (L₂ := L) (ρ₁ := trivialCoeff H M)
      (ρ₂ := trivialCoeff H M) (MonoidHom.id H) (Prod.fst : W × G → W)
      (fun h w => (congrArg Prod.fst (smul_eq_of_subsingleton h w)).trans
        (smul_eq_of_subsingleton _ _).symm) (carries_fst K) (carries_fst L) LinearMap.id
      (fun _ _ => rfl) n) := by
  classical
  have hs : ∀ K : PreAbstractSimplicialComplex W,
      Carries (fun w : W => (w, (1 : G))) K (cylinder G K) := fun K s hs =>
    ⟨s.image fun w => (w, 1), ⟨(K.isRelLowerSet_faces hs).1.image _, s, hs, fun v hv => by
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
      exact hw⟩, fun w hw => mem_image_of_mem _ hw⟩
  have hc : ∀ K : PreAbstractSimplicialComplex W, Contiguous ((fun w : W => (w, (1 : G))) ∘
      Prod.fst) id (cylinder G K) (cylinder G K) := fun K s ⟨hne, t, ht, h⟩ => by
    refine ⟨s.image (fun w => (w.1, 1)) ∪ s, ⟨hne.mono subset_union_right, t, ht, fun v hv => ?_⟩,
      fun w hw => ⟨mem_union_left _ (mem_image_of_mem _ hw), mem_union_right _ hw⟩⟩
    rcases mem_union.1 hv with hv | hv
    · obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
      exact h w hw
    · exact h v hv
  have hsm : ∀ (h : H) (w : W), ((h • w, 1) : W × G) = MonoidHom.id H h • (w, 1) := fun h w =>
    (congrArg (fun w => (w, (1 : G))) (smul_eq_of_subsingleton h w)).trans
      (smul_eq_of_subsingleton _ _).symm
  have hf : ∀ (h : H) (w : W × G), (h • w).1 = MonoidHom.id H h • w.1 := fun h w =>
    (congrArg Prod.fst (smul_eq_of_subsingleton h w)).trans (smul_eq_of_subsingleton _ _).symm
  refine ⟨tupleCohomologyMap (MonoidHom.id H) (fun w => (w, 1)) hsm (hs K) (hs L) LinearMap.id
    (fun _ _ => rfl) n, ?_, ?_⟩
  · exact (tupleCohomologyMap_comp_eq (h := id) hsm hf (fun _ _ => rfl) (hs K) (hs L)
      (carries_fst K) (carries_fst L) (Carries.id_of_le le_rfl) (Carries.id_of_le le_rfl)
      (fun s hs => ⟨s, hs, fun _ hw => ⟨hw, hw⟩⟩) (fun s hs => ⟨s, hs, fun _ hw => ⟨hw, hw⟩⟩)
      n).trans (tupleCohomologyMap_id _ _ _ _ n)
  · exact (tupleCohomologyMap_comp_eq (h := id) hf hsm (fun _ _ => rfl) (carries_fst K)
      (carries_fst L) (hs K) (hs L) (Carries.id_of_le le_rfl) (Carries.id_of_le le_rfl)
      (hc K) (hc L) n).trans (tupleCohomologyMap_id _ _ _ _ n)

variable {K L}

/-- For coinduced coefficients the projection of the cylinder induces an isomorphism. -/
theorem bijective_cylinderMap_coinduced (M : ModuleCat.{max u v} R)
    (hK : ∀ (g : G) {n : ℕ} {w : Fin (n + 1) → W}, Spans K w → Spans K (g • w))
    (hL : ∀ (g : G) {n : ℕ} {w : Fin (n + 1) → W}, Spans L w → Spans L (g • w)) (n : ℕ) :
    Function.Bijective (cylinderMap K L (coinduced G M) n).hom := by
  let _ : MulAction PUnit.{1} W := MulAction.compHom W (1 : PUnit.{1} →* G)
  let _ : MulAction PUnit.{1} (W × G) := MulAction.compHom (W × G) (1 : PUnit.{1} →* G)
  have h₁ := isIso_tupleCohomologyMap_evalOne (H := PUnit.{1}) (M := M) hK hL n
  have h₂ := isIso_tupleCohomologyMap_evalOne (H := PUnit.{1}) (M := M) (K := cylinder G K)
    (L := cylinder G L) (fun g _ _ h => spans_cylinder.2 (hK g (spans_cylinder.1 h)))
    (fun g _ _ h => spans_cylinder.2 (hL g (spans_cylinder.1 h))) n
  have h₃ := isIso_cylinder_of_subsingleton (G := G) (H := PUnit.{1}) (M := M) K L n
  have e₁ := tupleCohomologyMap_comp (ρ₁ := trivialCoeff PUnit.{1} M) (ρ₂ := coinduced G M)
    (ρ₃ := coinduced G M) (K₂ := cylinder G K) (L₂ := cylinder G L) (1 : PUnit.{1} →* G) id
    (fun h w => (smul_eq_of_subsingleton h w).trans (one_smul G w).symm)
    (Carries.id_of_le le_rfl) (Carries.id_of_le le_rfl)
    (evalOne G M PUnit.{1}).toLinearMap (evalOne G M PUnit.{1}).map_smul' (MonoidHom.id G)
    Prod.fst (fun _ _ => rfl) (carries_fst K) (carries_fst L) LinearMap.id (fun _ _ => rfl) n
  have e₂ := tupleCohomologyMap_comp (ρ₁ := trivialCoeff PUnit.{1} M)
    (ρ₂ := trivialCoeff PUnit.{1} M) (ρ₃ := coinduced G M) (K₁ := cylinder G K)
    (L₁ := cylinder G L) (MonoidHom.id PUnit.{1}) (Prod.fst : W × G → W)
    (fun h w => (congrArg Prod.fst (smul_eq_of_subsingleton h w)).trans
      (smul_eq_of_subsingleton _ _).symm) (carries_fst K) (carries_fst L) LinearMap.id
    (fun _ _ => rfl) (1 : PUnit.{1} →* G) id
    (fun h w => (smul_eq_of_subsingleton h w).trans (one_smul G w).symm)
    (Carries.id_of_le le_rfl) (Carries.id_of_le le_rfl)
    (evalOne G M PUnit.{1}).toLinearMap (evalOne G M PUnit.{1}).map_smul' n
  have h₄ := IsIso.comp_isIso' h₁ h₃
  rw [← e₁.trans e₂.symm] at h₄
  exact (ConcreteCategory.isIso_iff_bijective _).1 (@IsIso.of_isIso_comp_right _ _ _ _ _ _ _ h₂ h₄)

/-- **The embedding of a representation in the coinduced module**, `m ↦ (g ↦ ρ(g) m)`. -/
def orbitCoeff (ρ : Representation R G M) : CoeffHom (MonoidHom.id G) ρ (coinduced.{u} G M) where
  toLinearMap := LinearMap.pi fun g => ρ g
  map_smul' g m := funext fun h => (LinearMap.congr_fun (map_mul ρ h g) m).symm

/-- The cokernel of the embedding in the coinduced module. -/
def orbitCokernel (ρ : Representation R G M) : Representation R G
    (ModuleCat.of.{max u v} R ((G → M) ⧸ LinearMap.range (orbitCoeff ρ).toLinearMap)) :=
  Representation.quotient (coinduced G M) _ fun g => by
    rintro _ ⟨m, rfl⟩
    exact ⟨ρ g m, (orbitCoeff ρ).map_smul' g m⟩

/-- The projection of the coinduced module to the cokernel. -/
def orbitCokernelMap (ρ : Representation R G M) :
    CoeffHom (MonoidHom.id G) (coinduced G M) (orbitCokernel ρ) :=
  ⟨Submodule.mkQ _, fun _ _ => rfl⟩

theorem coeffExact_orbitCoeff (ρ : Representation R G M) :
    CoeffExact (orbitCoeff ρ) (orbitCokernelMap ρ) where
  injective a b h := by
    have h' : ρ 1 a = ρ 1 b := congrFun h 1
    rwa [map_one] at h'
  exact := LinearMap.exact_map_mkQ_range _
  surjective := Submodule.mkQ_surjective _

/-- In degree zero an injective map of coefficients is injective on the cohomology of tuples. -/
theorem injective_coeffTupleMap_zero {W : Type u} [MulAction G W]
    {K L : PreAbstractSimplicialComplex W} {M' : ModuleCat.{max u v} R}
    {ρ : Representation R G M} {ρ' : Representation R G M'} (φ : CoeffHom (MonoidHom.id G) ρ ρ')
    (hφ : Function.Injective φ.toLinearMap) :
    Function.Injective (coeffTupleMap K L φ.toLinearMap φ.map_smul' 0).hom := by
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  obtain ⟨c, rfl⟩ := exists_cocycleClass y
  have e := (tupleCohomologyMap_cocycleClass _ _ _ _ _ _ _ _ c).symm.trans hy
  have e' := cocycleClass_zero_injective (e.trans (map_zero (cocycleClass _ _ ρ' 0)).symm)
  have hc : c = 0 := Subtype.ext (Subtype.ext (funext fun w => hφ
    ((congrFun (congrArg (fun c => c.1.1) e') w).trans (map_zero φ.toLinearMap).symm)))
  rw [hc, map_zero]

/-- **The projection of the cylinder is an isomorphism for free relative tuples**: if `K` and `L`
are invariant and `G` acts freely on the tuples of `K` that are not tuples of `L`, then
`Hⁿ_G(K, L; ρ) ≅ Hⁿ_G(cyl K, cyl L; ρ)`. -/
theorem bijective_cylinderMap
    (hK : ∀ (g : G) {n : ℕ} {w : Fin (n + 1) → W}, Spans K w → Spans K (g • w))
    (hL : ∀ (g : G) {n : ℕ} {w : Fin (n + 1) → W}, Spans L w → Spans L (g • w))
    (hfree : ∀ (g : G) {n : ℕ} {w : Fin (n + 1) → W}, Spans K w → ¬ Spans L w → g • w = w →
      g = 1) (n : ℕ) :
    ∀ {M : ModuleCat.{max u v} R} (ρ : Representation R G M),
      Function.Bijective (cylinderMap K L ρ n).hom := by
  have hK' : ∀ (g : G) {n : ℕ} {w : Fin (n + 1) → W × G}, Spans (cylinder G K) w →
      Spans (cylinder G K) (g • w) := fun g _ _ h =>
    spans_cylinder.2 (hK g (spans_cylinder.1 h))
  have hL' : ∀ (g : G) {n : ℕ} {w : Fin (n + 1) → W × G}, Spans (cylinder G L) w →
      Spans (cylinder G L) (g • w) := fun g _ _ h =>
    spans_cylinder.2 (hL g (spans_cylinder.1 h))
  have hfree' : ∀ (g : G) {n : ℕ} {w : Fin (n + 1) → W × G}, Spans (cylinder G K) w →
      ¬ Spans (cylinder G L) w → g • w = w → g = 1 := fun g _ w _ _ h =>
    mul_eq_right.1 (congrArg Prod.snd (congrFun h 0))
  have hc : ∀ {M : ModuleCat.{max u v} R} (ρ : Representation R G M) (n : ℕ),
      (coeffTupleMap (cylinder G K) (cylinder G L) (orbitCoeff ρ).toLinearMap
          (orbitCoeff ρ).map_smul' n).hom ∘ₗ (cylinderMap K L ρ n).hom =
        (cylinderMap K L (coinduced G M) n).hom ∘ₗ
          (coeffTupleMap K L (orbitCoeff ρ).toLinearMap (orbitCoeff ρ).map_smul' n).hom ∧
      (coeffTupleMap (cylinder G K) (cylinder G L) (orbitCokernelMap ρ).toLinearMap
          (orbitCokernelMap ρ).map_smul' n).hom ∘ₗ (cylinderMap K L (coinduced G M) n).hom =
        (cylinderMap K L (orbitCokernel ρ) n).hom ∘ₗ
          (coeffTupleMap K L (orbitCokernelMap ρ).toLinearMap
            (orbitCokernelMap ρ).map_smul' n).hom := fun {M} ρ n =>
    ⟨congrArg ModuleCat.Hom.hom (coeffTupleMap_naturality (MonoidHom.id G) Prod.fst (fun _ _ => rfl)
      (carries_fst K) (carries_fst L) LinearMap.id (fun _ _ => rfl) LinearMap.id (fun _ _ => rfl)
      (orbitCoeff ρ).toLinearMap (orbitCoeff ρ).map_smul' (orbitCoeff ρ).toLinearMap
      (orbitCoeff ρ).map_smul' (fun _ => rfl) n).symm,
    congrArg ModuleCat.Hom.hom (coeffTupleMap_naturality (MonoidHom.id G) Prod.fst (fun _ _ => rfl)
      (carries_fst K) (carries_fst L) LinearMap.id (fun _ _ => rfl) LinearMap.id (fun _ _ => rfl)
      (orbitCokernelMap ρ).toLinearMap (orbitCokernelMap ρ).map_smul'
      (orbitCokernelMap ρ).toLinearMap (orbitCokernelMap ρ).map_smul' (fun _ => rfl) n).symm⟩
  induction n with
  | zero =>
    have hinj : ∀ {M : ModuleCat.{max u v} R} (ρ : Representation R G M),
        Function.Injective (cylinderMap K L ρ 0).hom := fun {M} ρ =>
      (injective_iff_map_eq_zero _).2 fun y hy => by
        obtain ⟨c, rfl⟩ := exists_cocycleClass y
        have e := cocycleClass_zero_injective (((tupleCohomologyMap_cocycleClass _ _ _ _ _ _ _ _
          c).symm.trans hy).trans (map_zero (cocycleClass _ _ ρ 0)).symm)
        have hc : c = 0 := Subtype.ext (Subtype.ext (funext fun w =>
          congrFun (congrArg (fun c => c.1.1) e)
            ⟨fun i => (w.1 i, 1), spans_cylinder.2 w.2⟩))
        rw [hc, map_zero]
    exact fun {M} ρ =>
      let h := coeffExact_orbitCoeff ρ
      ⟨hinj ρ, LinearMap.surjective_of_surjective_of_injective_of_left_exact _ _ _ _ _ _ _
        (hc ρ 0).1 (hc ρ 0).2
        (exact_coeff₂ _ _ _ _ h.injective h.exact h.surjective hK hL hfree 0)
        (exact_coeff₂ _ _ _ _ h.injective h.exact h.surjective hK' hL' hfree' 0)
        (bijective_cylinderMap_coinduced M hK hL 0).2 (hinj _)
        (injective_coeffTupleMap_zero _ h.injective)⟩
  | succ n ih =>
    have hd : ∀ {M : ModuleCat.{max u v} R} (ρ : Representation R G M),
        (coeffConnecting (orbitCoeff ρ).toLinearMap (orbitCoeff ρ).map_smul' _
          (orbitCokernelMap ρ).map_smul' (coeffExact_orbitCoeff ρ).injective
          (coeffExact_orbitCoeff ρ).exact (coeffExact_orbitCoeff ρ).surjective hK' hL' hfree'
          n).hom ∘ₗ (cylinderMap K L (orbitCokernel ρ) n).hom =
        (cylinderMap K L ρ (n + 1)).hom ∘ₗ (coeffConnecting (orbitCoeff ρ).toLinearMap
          (orbitCoeff ρ).map_smul' _ (orbitCokernelMap ρ).map_smul'
          (coeffExact_orbitCoeff ρ).injective (coeffExact_orbitCoeff ρ).exact
          (coeffExact_orbitCoeff ρ).surjective hK hL hfree n).hom := fun {M} ρ =>
      let h := coeffExact_orbitCoeff ρ
      congrArg ModuleCat.Hom.hom (coeffConnecting_naturality (orbitCoeff ρ).toLinearMap
        (orbitCoeff ρ).map_smul' (orbitCokernelMap ρ).toLinearMap (orbitCokernelMap ρ).map_smul'
        (orbitCoeff ρ).toLinearMap (orbitCoeff ρ).map_smul' (orbitCokernelMap ρ).toLinearMap
        (orbitCokernelMap ρ).map_smul' h.injective h.exact h.surjective h.injective h.exact
        h.surjective hK' hL' hfree' hK hL hfree (MonoidHom.id G) Prod.fst (fun _ _ => rfl)
        (carries_fst K) (carries_fst L)
        LinearMap.id (fun _ _ => rfl) LinearMap.id (fun _ _ => rfl) LinearMap.id
        (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) n).symm
    have hinj : ∀ {M : ModuleCat.{max u v} R} (ρ : Representation R G M),
        Function.Injective (cylinderMap K L ρ (n + 1)).hom := fun {M} ρ =>
      let h := coeffExact_orbitCoeff ρ
      LinearMap.injective_of_surjective_of_injective_of_injective _ _ _ _ _ _ _ _ _ _
        (hc ρ n).2 (hd ρ) (hc ρ (n + 1)).1
        (exact_coeff₃ _ _ _ _ h.injective h.exact h.surjective hK hL hfree n)
        (exact_coeff₁ _ _ _ _ h.injective h.exact h.surjective hK hL hfree n)
        (exact_coeff₃ _ _ _ _ h.injective h.exact h.surjective hK' hL' hfree' n)
        (bijective_cylinderMap_coinduced M hK hL n).2 (ih _).1
        (bijective_cylinderMap_coinduced M hK hL (n + 1)).1
    exact fun {M} ρ =>
      let h := coeffExact_orbitCoeff ρ
      ⟨hinj ρ, LinearMap.surjective_of_surjective_of_surjective_of_injective _ _ _ _ _ _ _ _ _ _
        (hd ρ) (hc ρ (n + 1)).1 (hc ρ (n + 1)).2
        (exact_coeff₂ _ _ _ _ h.injective h.exact h.surjective hK hL hfree (n + 1))
        (exact_coeff₁ _ _ _ _ h.injective h.exact h.surjective hK' hL' hfree' n)
        (exact_coeff₂ _ _ _ _ h.injective h.exact h.surjective hK' hL' hfree' (n + 1))
        (ih _).2 (bijective_cylinderMap_coinduced M hK hL (n + 1)).2 (hinj _)⟩

end Cylinder

section Orbits

variable {G G' G'' : Type} [Group G] [Group G'] [Group G''] {W W' W'' : Type u} [MulAction G W]
  [MulAction G' W'] [MulAction G'' W''] {R : Type v} [CommRing R] {M : ModuleCat.{max u v} R}
  {K L : PreAbstractSimplicialComplex W} {K' L' : PreAbstractSimplicialComplex W'}
  {K'' L'' : PreAbstractSimplicialComplex W''}

variable (M) in
/-- **The map of an equivariant map of vertices for untwisted coefficients** `M`. -/
abbrev trivialMap (α : G →* G') (f : W → W') (hf : ∀ g w, f (g • w) = α g • f w)
    (hK : Carries f K K') (hL : Carries f L L') (n : ℕ) :
    tupleCohomology K' L' (trivialCoeff G' M) n →ₗ[R] tupleCohomology K L (trivialCoeff G M) n :=
  (tupleCohomologyMap (ρ₁ := trivialCoeff G M) (ρ₂ := trivialCoeff G' M) α f hf hK hL
    LinearMap.id (fun _ _ => rfl) n).hom

/-- **Composites**: `f^* f'^* = h^*` if `f' ∘ f` and `h` are contiguous. -/
theorem trivialMap_trivialMap {α : G →* G'} {β : G' →* G''} {γ : G →* G''} {f : W → W'}
    {f' : W' → W''} {h : W → W''} (hf : ∀ g w, f (g • w) = α g • f w)
    (hf' : ∀ g w, f' (g • w) = β g • f' w) (hh : ∀ g w, h (g • w) = γ g • h w)
    (hK : Carries f K K') (hL : Carries f L L') (hK' : Carries f' K' K'')
    (hL' : Carries f' L' L'') (hhK : Carries h K K'') (hhL : Carries h L L'')
    (hγ : β.comp α = γ) (hcK : Contiguous (f' ∘ f) h K K'') (hcL : Contiguous (f' ∘ f) h L L'')
    (n : ℕ) (y : tupleCohomology K'' L'' (trivialCoeff G'' M) n) :
    trivialMap M α f hf hK hL n (trivialMap M β f' hf' hK' hL' n y) =
      trivialMap M γ h hh hhK hhL n y := by
  subst hγ
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((tupleCohomologyMap_comp α f hf hK hL
    LinearMap.id (fun _ _ => rfl) β f' hf' hK' hL' LinearMap.id (fun _ _ => rfl) n).trans
      (tupleCohomologyMap_eq_of_contiguous _ hh _ _ hhK hhL hcK hcL _ _ n))) y

omit [MulAction G W] [Group G] in
theorem contiguous_of_eq {f h : W → W'} (hfh : f = h) (hf : Carries f K K') :
    Contiguous f h K K' := fun _ hs =>
  let ⟨t, ht, hst⟩ := hf hs
  ⟨t, ht, fun w hw => ⟨hst w hw, hfh ▸ hst w hw⟩⟩

/-- **Composites**: `f^* f'^* = h^*` if `f' ∘ f = h`. -/
theorem trivialMap_comp {α : G →* G'} {β : G' →* G''} {γ : G →* G''} {f : W → W'}
    {f' : W' → W''} {h : W → W''} (hf : ∀ g w, f (g • w) = α g • f w)
    (hf' : ∀ g w, f' (g • w) = β g • f' w) (hh : ∀ g w, h (g • w) = γ g • h w)
    (hK : Carries f K K') (hL : Carries f L L') (hK' : Carries f' K' K'')
    (hL' : Carries f' L' L'') (hhK : Carries h K K'') (hhL : Carries h L L'')
    (hγ : β.comp α = γ) (hfh : f' ∘ f = h) (n : ℕ)
    (y : tupleCohomology K'' L'' (trivialCoeff G'' M) n) :
    trivialMap M α f hf hK hL n (trivialMap M β f' hf' hK' hL' n y) =
      trivialMap M γ h hh hhK hhL n y :=
  trivialMap_trivialMap hf hf' hh hK hL hK' hL' hhK hhL hγ (contiguous_of_eq hfh (hK'.comp hK))
    (contiguous_of_eq hfh (hL'.comp hL)) n y

/-- **Equivariant cochains with untwisted coefficients are cochains on the orbits**: let
`q : W → W'` be a map to a set without action that carries `(K, L)` to `(K', L')`, such that every
tuple of `K'` and `L'` lifts, two tuples of `K` with the same image are translates of each other
and `L ⊆ K`. Then `q^* : Hⁿ(K', L'; M) → Hⁿ_G(K, L; M)` is an isomorphism. -/
theorem bijective_orbitMap [Subsingleton G'] (q : W → W')
    (hq : ∀ (g : G) w, q (g • w) = (1 : G →* G') g • q w) (hqK : Carries q K K')
    (hqL : Carries q L L') (hLK : L ≤ K)
    (hliftK : ∀ {n : ℕ} {w : Fin (n + 1) → W'}, Spans K' w → ∃ v, Spans K v ∧ q ∘ v = w)
    (hliftL : ∀ {n : ℕ} {w : Fin (n + 1) → W'}, Spans L' w → ∃ v, Spans L v ∧ q ∘ v = w)
    (horb : ∀ {n : ℕ} {v w : Fin (n + 1) → W}, Spans K v → Spans K w → q ∘ v = q ∘ w →
      ∃ g : G, w = g • v) (n : ℕ) :
    Function.Bijective (trivialMap (K' := K') (L' := L') M (1 : G →* G') q hq hqK hqL n) := by
  let c := cochainMap (ρ₁ := trivialCoeff G M) (ρ₂ := trivialCoeff G' M) (1 : G →* G') q hq hqK hqL
    LinearMap.id (fun _ _ => rfl)
  have : ∀ m, IsIso (c.f m) := fun m => by
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨fun (a b : cochains K' L' (trivialCoeff G' M) m) h => Subtype.ext (funext fun w => ?_),
      fun (b : cochains K L (trivialCoeff G M) m) => ?_⟩
    · obtain ⟨v, hv, hvw⟩ := hliftK w.2
      obtain rfl : (⟨q ∘ v, hqK.spans hv⟩ : Tuple K' m) = w := Subtype.ext hvw
      exact congrFun (congrArg Subtype.val h) ⟨v, hv⟩
    · choose l hl hlw using fun w : Tuple K' m => hliftK w.2
      have hb : ∀ (w : Tuple K' m) (v : Tuple K m), q ∘ v.1 = w.1 →
          b.1 ⟨l w, hl w⟩ = b.1 v := fun w v h =>
        let ⟨g, hg⟩ := horb v.2 (hl w) (h.trans (hlw w).symm)
        cochains_smul b g hg
      refine ⟨⟨fun w => b.1 ⟨l w, hl w⟩, fun g x y hxy => ?_, fun x hx => ?_⟩, ?_⟩
      · obtain rfl : y = x := Subtype.ext (hxy.trans (funext fun i => smul_eq_of_subsingleton _ _))
        rfl
      · obtain ⟨v, hv, hvx⟩ := hliftL hx
        exact (hb x ⟨v, hv.mono hLK⟩ hvx).trans (cochains_eq_zero b hv)
      · exact Subtype.ext (funext fun v => hb ⟨q ∘ v.1, hqK.spans v.2⟩ v rfl)
  have : IsIso c := HomologicalComplex.Hom.isIso_of_components c
  exact (ConcreteCategory.isIso_iff_bijective _).1
    (inferInstanceAs (IsIso (HomologicalComplex.homologyMap c n)))

end Orbits

end TopComb.CechBorel
