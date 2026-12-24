module

public import TopComb.TransformationGroups.CircleDegrees.WeightBasis
public import TopComb.TransformationGroups.UniversalTwistedEquivalence
import TauCeti.Analysis.InnerProductSpace.NormalOperator

/-!
# Equivariant homotopy equivalences of orthogonal sums

Let the unitary representations `V` and `W` of a group `G` be orthogonal sums of invariant subspaces
`V i` and `W i`, indexed by a finite set. The unit spheres `S(V)` and `S(W)` are the joins of the
spheres `S(V i)` and `S(W i)`. If `S(V i)` and `S(W i)` are `G`-homotopy equivalent for all `i`,
then so are `S(V)` and `S(W)` (`TopComb.UnitaryRep.exists_homotopyEquiv_of_orthogonal_sum`).

For a finite commutative group this applies to the sums `V(H)` of the irreducible subspaces with
kernel `H` (`TopComb.UnitaryRep.kernelPart`), see T. tom Dieck, *Transformation Groups*, II(5.19),
Exercise 1.
-/

public section

noncomputable section

open Metric Module Topology TopComb.MilnorJoin

/-- The unit interval. -/
local notation "I" => unitInterval

namespace TopComb.UnitaryRep

section Join

variable {G : Type*} [Group G] {V W X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  {ρ : G →* (V ≃ₗᵢ[ℂ] V)} {σ : G →* (W ≃ₗᵢ[ℂ] W)} {τ : G →* (X ≃ₗᵢ[ℂ] X)}

/-- The unit sphere `S(U)` of an invariant subspace `U` of a unitary representation `V`, as a
`G`-subspace of `S(V)`. -/
@[expose] def partSphere (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (U : Submodule ℂ V)
    (hU : ∀ g, ∀ v ∈ U, ρ g v ∈ U) : SubMulAction G (Sphere ρ) where
  carrier := {x | (x : V) ∈ U}
  smul_mem' g _ hx := hU g _ hx

variable {U : Submodule ℂ V} {hU : ∀ g, ∀ v ∈ U, ρ g v ∈ U} {U' : Submodule ℂ W}
  {hU' : ∀ g, ∀ w ∈ U', σ g w ∈ U'} {U'' : Submodule ℂ X} {hU'' : ∀ g, ∀ w ∈ U'', τ g w ∈ U''}

/-- The unit sphere of the zero space is empty. -/
theorem isEmpty_partSphere (hU : ∀ g, ∀ v ∈ U, ρ g v ∈ U) (h : U = ⊥) :
    IsEmpty (partSphere ρ U hU) := by
  subst h
  refine ⟨fun x ↦ ?_⟩
  have h1 : ((x : Sphere ρ) : V) = 0 := (Submodule.mem_bot ℂ).1 x.2
  have h2 := Sphere.norm_coe (x : Sphere ρ)
  rw [h1, norm_zero] at h2
  exact zero_ne_one h2

/-- The point `v / |v|` of the sphere `S(U)`, for a nonzero vector `v` of `U`. -/
private def direction (hU : ∀ g, ∀ v ∈ U, ρ g v ∈ U) (v : V) (hv : v ∈ U) (h0 : v ≠ 0) :
    partSphere ρ U hU :=
  ⟨⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)])⟩,
    U.smul_mem _ hv⟩

open scoped Classical in
/-- The homogeneous extension `U → U'` of a homotopy of maps `S(U) → S(U')`. -/
private def homogeneous (h : C(I × partSphere ρ U hU, partSphere σ U' hU')) (t : I) (v : V) : W :=
  if hv : v ∈ U ∧ v ≠ 0 then ((‖v‖ : ℝ) : ℂ) • ((h (t, direction hU v hv.1 hv.2) :
    partSphere σ U' hU') : Sphere σ).1 else 0

variable (h : C(I × partSphere ρ U hU, partSphere σ U' hU'))

private theorem homogeneous_of_ne (t : I) {v : V} (hv : v ∈ U) (h0 : v ≠ 0) :
    homogeneous h t v = ((‖v‖ : ℝ) : ℂ) • ((h (t, direction hU v hv h0) :
      partSphere σ U' hU') : Sphere σ).1 := dite_eq_left (⟨hv, h0⟩ : v ∈ U ∧ v ≠ 0)

private theorem homogeneous_zero (t : I) : homogeneous h t 0 = 0 :=
  dite_eq_right fun h ↦ h.2 rfl

private theorem homogeneous_mem (t : I) (v : V) : homogeneous h t v ∈ U' := by
  by_cases hv : v ∈ U ∧ v ≠ 0
  · rw [homogeneous_of_ne h t hv.1 hv.2]
    exact U'.smul_mem _ (h _).2
  · rw [show homogeneous h t v = 0 from dite_eq_right hv]
    exact U'.zero_mem

private theorem norm_homogeneous (t : I) {v : V} (hv : v ∈ U) : ‖homogeneous h t v‖ = ‖v‖ := by
  by_cases h0 : v = 0
  · rw [h0, homogeneous_zero, norm_zero, norm_zero]
  · rw [homogeneous_of_ne h t hv h0, norm_smul, Complex.norm_real, norm_norm,
      show ‖((h (t, direction hU v hv h0) : partSphere σ U' hU') : Sphere σ).1‖ = 1 from
        Sphere.norm_coe _, mul_one]

private theorem continuous_homogeneous :
    Continuous fun z : I × U ↦ homogeneous h z.1 z.2 := by
  refine continuous_iff_continuousAt.2 fun z ↦ ?_
  by_cases h0 : (z.2 : V) = 0
  · have hz : homogeneous h z.1 z.2 = 0 := by rw [h0, homogeneous_zero]
    rw [ContinuousAt, hz]
    refine squeeze_zero_norm (a := fun z : I × U ↦ ‖(z.2 : V)‖)
      (fun y ↦ (norm_homogeneous h y.1 y.2.2).le) ?_
    have : Continuous fun z : I × U ↦ ‖(z.2 : V)‖ := by fun_prop
    simpa [h0] using this.tendsto z
  · let O := {y : I × U | (y.2 : V) ≠ 0}
    have hO : IsOpen O := isOpen_ne_fun (by fun_prop) continuous_const
    refine (continuousOn_iff_continuous_domRestrict.2 ?_).continuousAt (hO.mem_nhds h0)
    have hn : Continuous fun y : O ↦ ‖(y.1.2 : V)‖ := by fun_prop
    have hd : Continuous fun y : O ↦ direction hU y.1.2 y.1.2.2 y.2 := by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      exact (Complex.continuous_ofReal.comp (hn.inv₀ fun y ↦ norm_ne_zero_iff.2 y.2)).smul
        (by fun_prop)
    refine Continuous.congr (f := fun y : O ↦ ((‖(y.1.2 : V)‖ : ℝ) : ℂ) •
      ((h (y.1.1, direction hU y.1.2 y.1.2.2 y.2) : partSphere σ U' hU') : Sphere σ).1) ?_
      fun y ↦ (homogeneous_of_ne h y.1.1 y.1.2.2 y.2).symm
    exact (Complex.continuous_ofReal.comp hn).smul (Sphere.continuous_coe.comp
      (continuous_subtype_val.comp (h.continuous.comp
        ((continuous_subtype_val.fst).prodMk hd))))

private theorem homogeneous_equivariant
    (hh : ∀ (g : G) t x, h (t, g • x) = g • h (t, x)) (g : G) (t : I) {v : V} (hv : v ∈ U) :
    homogeneous h t (ρ g v) = σ g (homogeneous h t v) := by
  by_cases h0 : v = 0
  · rw [h0, map_zero, homogeneous_zero, map_zero]
  · have h0' : ρ g v ≠ 0 := (ρ g).map_ne_zero_iff.2 h0
    have hd : direction hU (ρ g v) (hU g v hv) h0' = g • direction hU v hv h0 := by
      refine Subtype.ext (Subtype.ext ?_)
      change ((‖ρ g v‖⁻¹ : ℝ) : ℂ) • ρ g v = ρ g (((‖v‖⁻¹ : ℝ) : ℂ) • v)
      rw [(ρ g).norm_map, map_smul]
    rw [homogeneous_of_ne h t (hU g v hv) h0', homogeneous_of_ne h t hv h0, hd, hh, map_smul,
      (ρ g).norm_map]
    rfl

private theorem homogeneous_comp (k : C(I × partSphere σ U' hU', partSphere τ U'' hU'')) (t : I)
    {v : V} (hv : v ∈ U) :
    homogeneous k t (homogeneous h t v) =
      homogeneous (k.comp (ContinuousMap.fst.prodMk h)) t v := by
  by_cases h0 : v = 0
  · rw [h0, homogeneous_zero, homogeneous_zero, homogeneous_zero]
  · have hn := norm_homogeneous h t hv
    have h0' : homogeneous h t v ≠ 0 := norm_ne_zero_iff.1 (hn ▸ norm_ne_zero_iff.2 h0)
    have hd : direction hU' _ (homogeneous_mem h t v) h0' = h (t, direction hU v hv h0) := by
      refine Subtype.ext (Subtype.ext ?_)
      change ((‖homogeneous h t v‖⁻¹ : ℝ) : ℂ) • homogeneous h t v = _
      rw [hn, homogeneous_of_ne h t hv h0, smul_smul, ← Complex.ofReal_mul,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 h0), Complex.ofReal_one, one_smul]
    rw [homogeneous_of_ne k t (homogeneous_mem h t v) h0', hd, hn, homogeneous_of_ne _ t hv h0]
    rfl

private theorem homogeneous_id {k : C(I × partSphere ρ U hU, partSphere ρ U hU)} {t : I}
    (hk : ∀ x, k (t, x) = x) {v : V} (hv : v ∈ U) : homogeneous k t v = v := by
  by_cases h0 : v = 0
  · rw [h0, homogeneous_zero]
  · rw [homogeneous_of_ne k t hv h0, hk]
    change ((‖v‖ : ℝ) : ℂ) • ((‖v‖⁻¹ : ℝ) : ℂ) • v = v
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0),
      Complex.ofReal_one, one_smul]

private theorem homogeneous_congr {k : C(I × partSphere ρ U hU, partSphere σ U' hU')} {s t : I}
    (hk : ∀ x, h (s, x) = k (t, x)) (v : V) : homogeneous h s v = homogeneous k t v := by
  rw [homogeneous, homogeneous]
  split_ifs
  · rw [hk]
  · rfl

/-! ### Joins -/

variable {ι : Type*} [Fintype ι] {P : ι → Submodule ℂ V} {Q : ι → Submodule ℂ W}
  [∀ i, CompleteSpace (P i)] [∀ i, CompleteSpace (Q i)]
  {hP : ∀ i g, ∀ v ∈ P i, ρ g v ∈ P i} {hQ : ∀ i g, ∀ v ∈ Q i, σ g v ∈ Q i}

/-- The orthogonal projection to an invariant subspace is equivariant. -/
private theorem starProjection_equivariant [U.HasOrthogonalProjection]
    (hU : ∀ g, ∀ v ∈ U, ρ g v ∈ U) (g : G) (v : V) :
    U.starProjection (ρ g v) = ρ g (U.starProjection v) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hU g _ (U.starProjection_apply_mem v)) fun w hw ↦ ?_
  have h1 : ρ g (ρ g⁻¹ w) = w := by
    change (ρ g * ρ g⁻¹) w = w
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [← map_sub, ← h1, (ρ g).inner_map_map]
  exact U.starProjection_inner_eq_zero v _ (hU g⁻¹ w hw)

/-- The join of homotopies, on vectors. -/
private def joinVector (h : ∀ i, C(I × partSphere ρ (P i) (hP i), partSphere σ (Q i) (hQ i)))
    (t : I) (v : V) : W :=
  ∑ i, homogeneous (h i) t ((P i).starProjection v)

variable (h : ∀ i, C(I × partSphere ρ (P i) (hP i), partSphere σ (Q i) (hQ i)))

omit [∀ i, CompleteSpace (Q i)] in
private theorem norm_joinVector (hPo : OrthogonalFamily ℂ (fun i ↦ P i) fun i ↦ (P i).subtypeₗᵢ)
    (hPt : ⨆ i, P i = ⊤) (hQo : OrthogonalFamily ℂ (fun i ↦ Q i) fun i ↦ (Q i).subtypeₗᵢ) (t : I)
    (v : V) : ‖joinVector h t v‖ = ‖v‖ := by
  have h1 := hQo.norm_sum (fun i ↦ ⟨_, homogeneous_mem (h i) t ((P i).starProjection v)⟩)
    Finset.univ
  have h2 := hPo.norm_sum (fun i ↦ ⟨_, (P i).starProjection_apply_mem v⟩) Finset.univ
  have h3 : ∑ i, (P i).starProjection v = v :=
    hPo.sum_projection_of_mem_iSup v (hPt ▸ Submodule.mem_top)
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  refine h1.trans (Eq.trans ?_ (h2.symm.trans (congrArg (fun w ↦ ‖w‖ ^ 2) h3)))
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (· ^ 2)
    (norm_homogeneous (h i) t ((P i).starProjection_apply_mem v))

omit [∀ i, CompleteSpace (Q i)] in
private theorem continuous_joinVector : Continuous fun z : I × V ↦ joinVector h z.1 z.2 :=
  continuous_finsetSum _ fun i _ ↦ (continuous_homogeneous (h i)).comp
    (continuous_fst.prodMk (((P i).starProjection.continuous.comp continuous_snd).subtype_mk
      fun z ↦ (P i).starProjection_apply_mem z.2))

private theorem starProjection_joinVector
    (hQo : OrthogonalFamily ℂ (fun i ↦ Q i) fun i ↦ (Q i).subtypeₗᵢ) (t : I) (v : V) (j : ι) :
    (Q j).starProjection (joinVector h t v) = homogeneous (h j) t ((P j).starProjection v) := by
  classical
  rw [joinVector, map_sum, Finset.sum_eq_single j]
  · exact Submodule.starProjection_eq_self_iff.2 (homogeneous_mem _ _ _)
  · intro i _ hij
    exact (Submodule.starProjection_apply_eq_zero_iff _).2 fun u hu ↦
      hQo hij.symm ⟨u, hu⟩ ⟨_, homogeneous_mem (h i) t _⟩
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj

/-- The join of homotopies as a homotopy of maps `S(V) → S(W)`. -/
private def joinSphere (hPo : OrthogonalFamily ℂ (fun i ↦ P i) fun i ↦ (P i).subtypeₗᵢ)
    (hPt : ⨆ i, P i = ⊤) (hQo : OrthogonalFamily ℂ (fun i ↦ Q i) fun i ↦ (Q i).subtypeₗᵢ) :
    C(I × Sphere ρ, Sphere σ) :=
  ⟨fun z ↦ ⟨joinVector h z.1 z.2, mem_sphere_zero_iff_norm.2
    ((norm_joinVector h hPo hPt hQo z.1 z.2).trans (Sphere.norm_coe z.2))⟩,
    ((continuous_joinVector h).comp
      (continuous_fst.prodMk (Sphere.continuous_coe.comp continuous_snd))).subtype_mk _⟩

omit [∀ i, CompleteSpace (Q i)] in
private theorem joinVector_equivariant
    (hh : ∀ i (g : G) t x, h i (t, g • x) = g • h i (t, x)) (g : G) (t : I) (v : V) :
    joinVector h t (ρ g v) = σ g (joinVector h t v) := by
  rw [joinVector, joinVector, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [starProjection_equivariant (hP i), homogeneous_equivariant (h i) (hh i) g t
    ((P i).starProjection_apply_mem v)]

/-- If `S(V i)` and `S(W i)` are `G`-homotopy equivalent for all `i`, by maps `f i` and `u i`, then
the composite of the joins of the `u i` and the `f i` is `G`-homotopic to the identity. -/
private theorem join_homotopic (hPo : OrthogonalFamily ℂ (fun i ↦ P i) fun i ↦ (P i).subtypeₗᵢ)
    (hPt : ⨆ i, P i = ⊤) (hQo : OrthogonalFamily ℂ (fun i ↦ Q i) fun i ↦ (Q i).subtypeₗᵢ)
    (hQt : ⨆ i, Q i = ⊤) (f : ∀ i, C(partSphere ρ (P i) (hP i), partSphere σ (Q i) (hQ i)))
    (u : ∀ i, C(partSphere σ (Q i) (hQ i), partSphere ρ (P i) (hP i)))
    (hfu : ∀ i, ((u i).comp (f i)).HomotopicWith (ContinuousMap.id _)
      (fun p ↦ ∀ (g : G) x, p (g • x) = g • p x)) (a : C(Sphere ρ, Sphere σ))
    (b : C(Sphere σ, Sphere ρ))
    (ha : ∀ x, a x = joinSphere (fun i ↦ (f i).comp ContinuousMap.snd) hPo hPt hQo (0, x))
    (hb : ∀ x, b x = joinSphere (fun i ↦ (u i).comp ContinuousMap.snd) hQo hQt hPo (0, x)) :
    (b.comp a).HomotopicWith (ContinuousMap.id _) (fun p ↦ ∀ (g : G) x, p (g • x) = g • p x) := by
  have H (i : ι) := (hfu i).some
  let K (i : ι) : C(I × partSphere ρ (P i) (hP i), partSphere ρ (P i) (hP i)) :=
    (H i).toContinuousMap
  refine ⟨{
    toFun := joinSphere K hPo hPt hPo
    continuous_toFun := (joinSphere K hPo hPt hPo).continuous
    map_zero_left := fun x ↦ ?_
    map_one_left := fun x ↦ ?_
    prop' := fun t g x ↦ ?_ }⟩
  · change joinSphere K hPo hPt hPo (0, x) = b (a x)
    rw [hb, ha]
    refine Subtype.ext ?_
    change joinVector K 0 x = joinVector _ 0 (joinVector _ 0 (x : V))
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [starProjection_joinVector _ hQo, homogeneous_comp _ _ _ ((P i).starProjection_apply_mem _)]
    exact homogeneous_congr _ (fun y ↦ (H i).apply_zero y) _
  · refine Subtype.ext ?_
    change joinVector K 1 x = x
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      (hPo.sum_projection_of_mem_iSup (x : V) (hPt ▸ Submodule.mem_top))
    exact homogeneous_id (fun y ↦ (H i).apply_one y) ((P i).starProjection_apply_mem _)
  · exact Subtype.ext (joinVector_equivariant K (fun i g t y ↦ (H i).prop t g y) g t x)

/-- **Joins of equivariant homotopy equivalences.** Let the unitary representations `V` and `W` be
orthogonal sums of invariant subspaces `V i` and `W i`, for `i` in a finite set. If the unit spheres
`S(V i)` and `S(W i)` are `G`-homotopy equivalent for all `i`, then `S(V)` and `S(W)` are
`G`-homotopy equivalent. -/
theorem exists_homotopyEquiv_of_orthogonal_sum
    (hPo : OrthogonalFamily ℂ (fun i ↦ P i) fun i ↦ (P i).subtypeₗᵢ) (hPt : ⨆ i, P i = ⊤)
    (hQo : OrthogonalFamily ℂ (fun i ↦ Q i) fun i ↦ (Q i).subtypeₗᵢ) (hQt : ⨆ i, Q i = ⊤)
    (hf : ∀ i, ∃ f : C(partSphere ρ (P i) (hP i), partSphere σ (Q i) (hQ i)),
      IsEquivariantHomotopyEquiv G f) :
    ∃ f : C(Sphere ρ, Sphere σ), IsEquivariantHomotopyEquiv G f := by
  choose f hfG u huG hfu huf using hf
  let F := joinSphere (fun i ↦ (f i).comp ContinuousMap.snd) hPo hPt hQo
  let E := joinSphere (ρ := σ) (σ := ρ) (P := Q) (Q := P) (hP := hQ) (hQ := hP)
    (fun i ↦ (u i).comp ContinuousMap.snd) hQo hQt hPo
  let a : C(Sphere ρ, Sphere σ) := ⟨fun x ↦ F (0, x), by fun_prop⟩
  let b : C(Sphere σ, Sphere ρ) := ⟨fun x ↦ E (0, x), by fun_prop⟩
  refine ⟨a, fun g x ↦ Subtype.ext (joinVector_equivariant _ (fun i g _ y ↦ hfG i g y) g 0 x), b,
    fun g x ↦ Subtype.ext (joinVector_equivariant _ (fun i g _ y ↦ huG i g y) g 0 x), ?_, ?_⟩
  · exact join_homotopic hPo hPt hQo hQt f u hfu a b (fun _ ↦ rfl) fun _ ↦ rfl
  · exact join_homotopic hQo hQt hPo hPt u f huf b a (fun _ ↦ rfl) fun _ ↦ rfl

end Join

/-! ### The summands `V(H)` -/

section Kernel

variable {G : Type*} [Group G] {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] {ρ : G →* (V ≃ₗᵢ[ℂ] V)}
  {σ : G →* (W ≃ₗᵢ[ℂ] W)}

/-- The common eigenspace of a character `χ` of `G` in a unitary representation. -/
def eigenPart (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (χ : G →* Circle) : Submodule ℂ V where
  carrier := {v | ∀ g, ρ g v = (χ g : ℂ) • v}
  add_mem' hv hw g := by rw [map_add, hv g, hw g, smul_add]
  zero_mem' g := by rw [map_zero, smul_zero]
  smul_mem' c v hv g := by rw [map_smul, hv g, smul_comm]

/-- **The summand `V(H)`** of a unitary representation `V`: the sum of the eigenspaces of the
characters with kernel `H`. For a finite commutative group these are the irreducible
subrepresentations with kernel `H`. -/
def kernelPart (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (H : Subgroup G) : Submodule ℂ V :=
  ⨆ χ : {χ : G →* Circle // χ.ker = H}, eigenPart ρ χ.1

/-- The summand `V(H)` is invariant. -/
theorem map_mem_kernelPart (H : Subgroup G) (g : G) :
    ∀ v ∈ kernelPart ρ H, ρ g v ∈ kernelPart ρ H :=
  show kernelPart ρ H ≤ (kernelPart ρ H).comap ((ρ g).toLinearEquiv : V →ₗ[ℂ] V) from
    iSup_le fun χ v hv ↦ by
      change ρ g v ∈ kernelPart ρ H
      rw [hv g]
      exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem χ hv)

/-- Eigenspaces of different characters are orthogonal. -/
theorem isOrtho_eigenPart {χ ψ : G →* Circle} (h : χ ≠ ψ) : eigenPart ρ χ ⟂ eigenPart ρ ψ := by
  obtain ⟨g, hg⟩ : ∃ g, χ g ≠ ψ g := by
    by_contra! H
    exact h (MonoidHom.ext H)
  refine Submodule.isOrtho_iff_inner_eq.2 fun v hv w hw ↦ ?_
  by_contra h0
  have h1 := (ρ g).inner_map_map v w
  rw [hv g, hw g, inner_smul_left, inner_smul_right, ← mul_assoc] at h1
  have h2 := mul_right_cancel₀ h0 (h1.trans (one_mul _).symm)
  refine hg (Circle.ext ?_)
  have h3 : (χ g : ℂ) * (starRingEnd ℂ) (χ g) = 1 := by
    rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  calc (χ g : ℂ) = χ g * ((starRingEnd ℂ) (χ g) * ψ g) := by rw [h2, mul_one]
    _ = ψ g := by rw [← mul_assoc, h3, one_mul]

/-- The summands `V(H)` are pairwise orthogonal. -/
theorem orthogonalFamily_kernelPart (ρ : G →* (V ≃ₗᵢ[ℂ] V)) :
    OrthogonalFamily ℂ (fun H ↦ kernelPart ρ H) fun H ↦ (kernelPart ρ H).subtypeₗᵢ :=
  OrthogonalFamily.of_pairwise fun _ _ hHK ↦ Submodule.isOrtho_iSup_left.2 fun χ ↦
    Submodule.isOrtho_iSup_right.2 fun ψ ↦ isOrtho_eigenPart fun h ↦
      hHK (χ.2.symm.trans ((congrArg MonoidHom.ker h).trans ψ.2))

/-- If `G / H` is not cyclic, then `V(H) = 0`, for a finite group `G`. -/
theorem kernelPart_eq_bot [Finite G] {H : Subgroup G} [H.Normal] (hH : ¬IsCyclic (G ⧸ H)) :
    kernelPart ρ H = ⊥ := by
  refine iSup_eq_bot.2 fun χ ↦ (hH ?_).elim
  obtain ⟨χ, rfl⟩ := χ
  exact isCyclic_of_injective_ringHom (Circle.coeHom.comp (QuotientGroup.kerLift χ))
    (Circle.coe_injective.comp (QuotientGroup.kerLift_injective χ))

end Kernel

section Finite

variable {G : Type*} [CommGroup G] {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : G →* (V ≃ₗᵢ[ℂ] V)} {σ : G →* (W ≃ₗᵢ[ℂ] W)}

/-- A finite-dimensional unitary representation of a commutative group is the sum of the
subspaces `V(H)`. -/
theorem iSup_kernelPart (ρ : G →* (V ≃ₗᵢ[ℂ] V)) : ⨆ H, kernelPart ρ H = ⊤ := by
  have key (χ : G →* Circle) : eigenPart ρ χ ≤ ⨆ H, kernelPart ρ H :=
    (le_iSup (fun ψ : {ψ : G →* Circle // ψ.ker = χ.ker} ↦ eigenPart ρ ψ.1) ⟨χ, rfl⟩).trans
      (le_iSup (fun H ↦ kernelPart ρ H) χ.ker)
  rw [eq_top_iff, ← Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := fixed ρ ⊤)]
  refine sup_le (le_trans (fun v hv g ↦ ?_) (key 1)) fun v hv ↦ ?_
  · rw [hv g trivial, MonoidHom.one_apply, Circle.coe_one, one_smul]
  · let _ : TopologicalSpace G := ⊥
    have : DiscreteTopology G := ⟨rfl⟩
    obtain ⟨b, χ, hb⟩ := exists_characterBasis (ρ := ρ) (fun _ ↦ continuous_of_discreteTopology) rfl
    have h := congrArg (Subtype.val (p := (· ∈ moved ρ))) (b.sum_repr ⟨v, hv⟩)
    rw [← show _ = v from h, Submodule.coe_sum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (key (χ i : G →* Circle) fun g ↦ hb g i)

/-- **Joins over the kernels.** Let `V` and `W` be finite-dimensional unitary representations of a
finite commutative group `G`. If the unit spheres of `V(H)` and `W(H)` are `G`-homotopy equivalent
for each `H` such that `G / H` is cyclic, then `S(V)` and `S(W)` are `G`-homotopy equivalent. -/
theorem exists_homotopyEquiv_of_kernelPart [Finite G]
    (h : ∀ H : Subgroup G, IsCyclic (G ⧸ H) →
      ∃ f : C(partSphere ρ (kernelPart ρ H) (map_mem_kernelPart H),
        partSphere σ (kernelPart σ H) (map_mem_kernelPart H)), IsEquivariantHomotopyEquiv G f) :
    ∃ f : C(Sphere ρ, Sphere σ), IsEquivariantHomotopyEquiv G f := by
  let _ : Fintype (Subgroup G) := Fintype.ofFinite _
  refine exists_homotopyEquiv_of_orthogonal_sum (hP := map_mem_kernelPart)
    (hQ := map_mem_kernelPart) (orthogonalFamily_kernelPart ρ) (iSup_kernelPart ρ)
    (orthogonalFamily_kernelPart σ) (iSup_kernelPart σ) fun H ↦ ?_
  by_cases hH : IsCyclic (G ⧸ H)
  · exact h H hH
  have hV := isEmpty_partSphere (map_mem_kernelPart (ρ := ρ) H) (kernelPart_eq_bot hH)
  have hW := isEmpty_partSphere (map_mem_kernelPart (ρ := σ) H) (kernelPart_eq_bot hH)
  refine ⟨⟨fun x ↦ isEmptyElim x, continuous_iff_continuousAt.2 fun x ↦ isEmptyElim x⟩,
    fun _ x ↦ isEmptyElim x,
    ⟨fun x ↦ isEmptyElim x, continuous_iff_continuousAt.2 fun x ↦ isEmptyElim x⟩,
    fun _ x ↦ isEmptyElim x, ?_, ?_⟩
  · rw [show ContinuousMap.comp _ _ = ContinuousMap.id _ from
      ContinuousMap.ext fun x ↦ isEmptyElim x]
    exact ContinuousMap.HomotopicWith.refl _ fun _ _ ↦ rfl
  · rw [show ContinuousMap.comp _ _ = ContinuousMap.id _ from
      ContinuousMap.ext fun x ↦ isEmptyElim x]
    exact ContinuousMap.HomotopicWith.refl _ fun _ _ ↦ rfl

end Finite

end TopComb.UnitaryRep
