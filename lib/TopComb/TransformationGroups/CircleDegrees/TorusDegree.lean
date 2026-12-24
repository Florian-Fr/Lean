module

public import TopComb.TransformationGroups.CircleDegrees.FixedDimensions
public import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.Analysis.Fourier.AddCircle

/-!
# Degrees of equivariant maps between representation spheres of a torus

Let `V` and `W` be unitary representations of a torus `T` such that `dim V^H = dim W^H` for all
closed subgroups `H`. Then `d(f) = ± d(f^T)` for every equivariant map `f : S(V) → S(W)`.
More generally, let `V` and `W` be unitary representations of a topological group `G`, and let
`K ◁ L` be subgroups such that `L/K` is a torus. If `dim V^H = dim W^H` for the closed subgroups `H`
between `K` and `L`, then `d(f^K) = ± d(f^L)` (T. tom Dieck, *Transformation Groups*, II.5, p. 137).

The torus is reduced to the circle by a homomorphism `C → T` with `V^C = V^T` and `W^C = W^T`.
-/

@[expose] public section

noncomputable section

open Metric Module

namespace TopComb.UnitaryRep

/-! ### Restriction along a homomorphism -/

section Pullback

variable {G K : Type*} [Group G] [Group K] {V W : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {ρ : G →* (V ≃ₗᵢ[ℂ] V)} {σ : G →* (W ≃ₗᵢ[ℂ] W)}

/-- For a homomorphism `c : K → G`, the vectors fixed by `H ⊆ K` are those fixed by `c(H)`. -/
theorem fixed_comp (c : K →* G) (H : Subgroup K) : fixed (ρ.comp c) H = fixed ρ (H.map c) :=
  Submodule.ext fun _ ↦ ⟨fun h _ ⟨k, hk, e⟩ ↦ e ▸ h k hk, fun h k hk ↦ h _ ⟨k, hk, rfl⟩⟩

/-- An equivariant map of `G`-spheres as a map of `K`-spheres, for a homomorphism `K → G`. -/
def pullback (c : K →* G) (f : EquivariantMap G (Sphere ρ) (Sphere σ)) :
    EquivariantMap K (Sphere (ρ.comp c)) (Sphere (σ.comp c)) where
  toFun := f
  continuous_toFun := f.continuous
  map_smul' k x := f.map_smul (c k) x

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

/-- Restriction along a homomorphism does not change the degree. -/
theorem degree_pullback (c : K →* G) (f : EquivariantMap G (Sphere ρ) (Sphere σ)) :
    degree (pullback c f) = degree f := rfl

/-- The degree of `f` on fixed spaces, for the action pulled back along a homomorphism. -/
theorem fixedDegree_pullback (c : K →* G) (f : EquivariantMap G (Sphere ρ) (Sphere σ))
    {H : Subgroup K} {L : Subgroup G} (hV : fixed (ρ.comp c) H = fixed ρ L)
    (hW : fixed (σ.comp c) H = fixed σ L) :
    fixedDegree (pullback c f) H = fixedDegree f L := by
  rw [fixedDegree_eq, fixedDegree_eq]
  exact (RadialMap.complexDegree_congr (LinearIsometryEquiv.ofEq _ _ hV)
    (LinearIsometryEquiv.ofEq _ _ hW) (fixedRadial (pullback c f) H) (fixedRadial f L)
    fun _ ↦ rfl).symm

end Pullback

/-! ### A circle in a torus -/

/-- The homomorphism `z ↦ (1, z ^ x, z ^ (x ^ 2), …)` from the circle to a torus. -/
def powerCircle (r : ℕ) (x : ℤ) : Circle →* (Fin r → Circle) :=
  MonoidHom.pi fun j ↦ zpowGroupHom (x ^ (j : ℕ))

/-- The coordinates of the homomorphism from the circle to the torus. -/
theorem powerCircle_apply (r : ℕ) (x : ℤ) (z : Circle) (j : Fin r) :
    powerCircle r x z j = z ^ x ^ (j : ℕ) := rfl

/-- The homomorphism from the circle to the torus is continuous. -/
theorem continuous_powerCircle (r : ℕ) (x : ℤ) : Continuous (powerCircle r x) :=
  continuous_pi fun j ↦ continuous_zpow (x ^ (j : ℕ))

private theorem prod_zpow_eq {ι : Type*} (s : Finset ι) (z : Circle) (a : ι → ℤ) :
    ∏ j ∈ s, z ^ a j = z ^ ∑ j ∈ s, a j := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, zpow_zero]
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, zpow_add, ih]

/-- Finitely many nontrivial characters of a torus are nontrivial on some circle
`z ↦ (1, z ^ x, z ^ (x ^ 2), …)`. -/
theorem exists_powerCircle_ne_one {r : ℕ} {ι : Type*} [Fintype ι]
    (χ : ι → (Fin r → Circle) →ₜ* Circle) (hχ : ∀ i, ∃ t, χ i t ≠ 1) :
    ∃ x : ℤ, ∀ i, ∃ z, χ i (powerCircle r x z) ≠ 1 := by
  classical
  let s (j : Fin r) : Circle →ₜ* (Fin r → Circle) :=
    { MonoidHom.mulSingle (fun _ ↦ Circle) j with
      continuous_toFun := continuous_mulSingle (A := fun _ : Fin r ↦ Circle) j }
  choose a ha _ using fun (i : ι) (j : Fin r) ↦
    ContinuousMonoidHom.existsUnique_circle_eq_zpow ((χ i).comp (s j))
  have hprod (i : ι) (t : Fin r → Circle) : χ i t = ∏ j, t j ^ a i j := by
    conv_lhs => rw [← Finset.univ_prod_mulSingle t]
    rw [map_prod]
    exact Finset.prod_congr rfl fun j _ ↦ ha i j (t j)
  let P (i : ι) : Polynomial ℤ := ∑ j : Fin r, Polynomial.monomial (j : ℕ) (a i j)
  have hP (i : ι) : P i ≠ 0 := by
    obtain ⟨t, ht⟩ := hχ i
    have h1 : ∃ j, a i j ≠ 0 := by
      by_contra h
      push Not at h
      exact ht (by rw [hprod]; simp [h])
    obtain ⟨j, hj⟩ := h1
    intro h0
    refine hj ?_
    have h2 := congrArg (fun p : Polynomial ℤ ↦ p.coeff (j : ℕ)) h0
    simpa [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply,
      Fin.val_inj] using h2
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (∏ i, P i).roots.toFinset
  have hx' (i : ι) : (P i).eval x ≠ 0 := fun h0 ↦ hx (by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Finset.prod_ne_zero_iff.2 fun i _ ↦ hP i),
      Polynomial.IsRoot.def, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) h0)
  refine ⟨x, fun i ↦ ?_⟩
  by_contra h
  push Not at h
  have h3 (z : Circle) : z ^ (P i).eval x = 1 := by
    rw [← h z, hprod]
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_monomial, powerCircle_apply]
    rw [← prod_zpow_eq]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [← zpow_mul, mul_comm]
  have h4 := (zpow_eq_one_on_cyclicSubgroup_iff (m := ((P i).eval x).natAbs + 1)
    (Nat.succ_ne_zero _) _).1 fun z _ ↦ h3 z
  have h5 := Int.natAbs_le_of_dvd_ne_zero h4 (hx' i)
  rw [Int.natAbs_natCast] at h5
  omega

section Torus

variable {r : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : (Fin r → Circle) →* (V ≃ₗᵢ[ℂ] V)} {σ : (Fin r → Circle) →* (W ≃ₗᵢ[ℂ] W)}

omit [FiniteDimensional ℂ V] in
/-- The characters of a torus on the complement `V_T` of the fixed space are nontrivial. -/
theorem character_ne_one {n : ℕ} {b : OrthonormalBasis (Fin n) ℂ (moved ρ)}
    {χ : Fin n → (Fin r → Circle) →ₜ* Circle}
    (hb : ∀ z i, ρ z (b i) = (χ i z : ℂ) • (b i : V)) (i : Fin n) : ∃ t, χ i t ≠ 1 := by
  by_contra h
  push Not at h
  refine b.orthonormal.ne_zero i (Subtype.ext (eq_zero_of_mem_moved (b i).2 fun t ↦ ?_))
  rw [hb t i, h t, Circle.coe_one, one_smul]

/-- A circle in a torus `T` on which the characters of `V_T` are nontrivial has the fixed space
`V^T`. -/
theorem fixed_powerCircle_eq {n : ℕ} {b : OrthonormalBasis (Fin n) ℂ (moved ρ)}
    {χ : Fin n → (Fin r → Circle) →ₜ* Circle}
    (hb : ∀ z i, ρ z (b i) = (χ i z : ℂ) • (b i : V)) {x : ℤ}
    (hx : ∀ i, ∃ z, χ i (powerCircle r x z) ≠ 1) :
    fixed (ρ.comp (powerCircle r x)) ⊤ = fixed ρ ⊤ := by
  rw [fixed_comp]
  have hle : fixed ρ ⊤ ≤ fixed ρ (Subgroup.map (powerCircle r x) ⊤) :=
    fun _ hv g _ ↦ hv g trivial
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [finrank_fixed_eq_add b.toBasis (χ := fun i z ↦ (χ i z : ℂ))
    (fun z i ↦ by rw [b.coe_toBasis]; exact hb z i) (Subgroup.map (powerCircle r x) ⊤)]
  have : IsEmpty {i // ∀ g ∈ Subgroup.map (powerCircle r x) ⊤, (χ i g : ℂ) = 1} := ⟨fun i ↦ by
    obtain ⟨z, hz⟩ := hx i
    exact hz (Circle.coe_eq_one.1 (i.2 _ ⟨z, trivial, rfl⟩))⟩
  rw [Nat.card_of_isEmpty, add_zero]

/-- **Representation spheres of a torus.** Let `f : S(V) → S(W)` be an equivariant map between the
unit spheres of continuous unitary representations of a torus `T`. If `dim V = dim W` and
`dim V^H = dim W^H` for `H = T` and for all finite subgroups `H`, then `d(f) = ± d(f^T)`. -/
theorem natAbs_degree_eq_of_torus (hρ : ∀ v, Continuous fun z ↦ ρ z v)
    (hσ : ∀ w, Continuous fun z ↦ σ z w) (hd : finrank ℂ V = finrank ℂ W)
    (hT : finrank ℂ (fixed ρ ⊤) = finrank ℂ (fixed σ ⊤))
    (h : ∀ H : Subgroup (Fin r → Circle), Finite H →
      finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H))
    (f : EquivariantMap (Fin r → Circle) (Sphere ρ) (Sphere σ)) :
    (degree f).natAbs = (fixedDegree f ⊤).natAbs := by
  obtain ⟨b, χ, hb⟩ := exists_characterBasis hρ rfl
  obtain ⟨c, ψ, hc⟩ := exists_characterBasis hσ rfl
  obtain ⟨x, hx⟩ := exists_powerCircle_ne_one (Sum.elim χ ψ) (by
    rintro (i | i)
    · exact character_ne_one hb i
    · exact character_ne_one hc i)
  have hV := fixed_powerCircle_eq hb fun i ↦ hx (Sum.inl i)
  have hW := fixed_powerCircle_eq hc fun i ↦ hx (Sum.inr i)
  rw [← degree_pullback (powerCircle r x), ← fixedDegree_pullback (powerCircle r x) f hV hW]
  refine natAbs_degree_eq_of_finrank_eq (fun v ↦ (hρ v).comp (continuous_powerCircle r x))
    (fun v ↦ (hσ v).comp (continuous_powerCircle r x)) hd ?_ (fun m hm ↦ ?_) _
  · rw [hV, hW, hT]
  · rw [fixed_comp, fixed_comp]
    have := finite_cyclicSubgroup hm.ne_zero
    exact h _ (Set.Finite.image _ (Set.toFinite (cyclicSubgroup m : Set Circle))).to_subtype

end Torus

/-! ### Toral quotients -/

section Quotient

variable {G : Type*} [Group G] {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] {ρ : G →* (V ≃ₗᵢ[ℂ] V)}
  {σ : G →* (W ≃ₗᵢ[ℂ] W)} {K L : Subgroup G} [hn : (K.subgroupOf L).Normal]

omit [NormedAddCommGroup W] [InnerProductSpace ℂ W] in
/-- If `K` is normal in `L`, then `L` acts on `V^K`. -/
theorem map_mem_fixed_of_normal (hKL : K ≤ L) (g : L) {v : V} (hv : v ∈ fixed ρ K) :
    ρ g v ∈ fixed ρ K := by
  intro k hk
  have h1 := hn.conj_mem' ⟨k, hKL hk⟩ hk g
  have h2 : ρ ((g : G)⁻¹ * k * g) v = v := hv _ h1
  have h3 : (ρ k * ρ g) v = (ρ g * ρ ((g : G)⁻¹ * k * g)) v := by
    rw [← map_mul, ← map_mul]
    congr 2
    group
  exact h3.trans (congrArg (ρ g) h2)

variable (ρ) in
/-- The representation of `L` on `V^K`, for a normal subgroup `K` of `L`. -/
def normalRep (hKL : K ≤ L) : L →* (fixed ρ K ≃ₗᵢ[ℂ] fixed ρ K) where
  toFun g :=
    { toFun := fun v ↦ ⟨ρ g v, map_mem_fixed_of_normal hKL g v.2⟩
      invFun := fun v ↦ ⟨ρ (g⁻¹ : L) v, map_mem_fixed_of_normal hKL g⁻¹ v.2⟩
      map_add' := fun v w ↦ Subtype.ext (map_add (ρ g) (v : V) w)
      map_smul' := fun c v ↦ Subtype.ext (map_smul (ρ g) c (v : V))
      left_inv := fun v ↦ Subtype.ext <| by
        change (ρ (g⁻¹ : L) * ρ g) (v : V) = v
        rw [← map_mul, Subgroup.coe_inv, inv_mul_cancel, map_one]
        rfl
      right_inv := fun v ↦ Subtype.ext <| by
        change (ρ g * ρ (g⁻¹ : L)) (v : V) = v
        rw [← map_mul, Subgroup.coe_inv, mul_inv_cancel, map_one]
        rfl
      norm_map' := fun v ↦ (ρ g).norm_map v }
  map_one' := LinearIsometryEquiv.ext fun v ↦ Subtype.ext <| by
    change ρ (1 : L) (v : V) = v
    rw [Subgroup.coe_one, map_one]
    rfl
  map_mul' g h := LinearIsometryEquiv.ext fun v ↦ Subtype.ext <| by
    change ρ (g * h : L) (v : V) = (ρ g * ρ h) (v : V)
    rw [Subgroup.coe_mul, map_mul]

/-- The action of `L` on `V^K` is the restriction of the action on `V`. -/
theorem coe_normalRep (hKL : K ≤ L) (g : L) (v : fixed ρ K) :
    (normalRep ρ hKL g v : V) = ρ g v := rfl

variable (ρ) in
/-- The representation of `L/K` on `V^K`. -/
def quotientRep (hKL : K ≤ L) : L ⧸ K.subgroupOf L →* (fixed ρ K ≃ₗᵢ[ℂ] fixed ρ K) :=
  QuotientGroup.lift _ (normalRep ρ hKL) fun g hg ↦
    LinearIsometryEquiv.ext fun v ↦ Subtype.ext (v.2 g hg)

/-- The class of `g ∈ L` acts on `V^K` as `g`. -/
theorem quotientRep_mk (hKL : K ≤ L) (g : L) :
    quotientRep ρ hKL (QuotientGroup.mk g) = normalRep ρ hKL g := rfl

/-- The orbit maps of the representation of `L/K` on `V^K` are continuous. -/
theorem continuous_quotientRep_apply [TopologicalSpace G] [IsTopologicalGroup G]
    (hρ : ∀ v, Continuous fun z ↦ ρ z v) (hKL : K ≤ L) (v : fixed ρ K) :
    Continuous fun z ↦ quotientRep ρ hKL z v :=
  QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2
    (((hρ v).comp continuous_subtype_val).subtype_mk _)

/-- The map `f^K : S(V^K) → S(W^K)` is `L/K`-equivariant. -/
def quotientMap (hKL : K ≤ L) (f : EquivariantMap G (Sphere ρ) (Sphere σ)) :
    EquivariantMap (L ⧸ K.subgroupOf L) (Sphere (quotientRep ρ hKL))
      (Sphere (quotientRep σ hKL)) where
  toFun := fixedSphereMap f K
  continuous_toFun := (fixedSphereMap f K).continuous
  map_smul' := by
    rintro ⟨g⟩ x
    refine Sphere.ext (Subtype.ext ?_)
    exact radial_equivariant f g ((x : fixed ρ K) : V)

/-- The subgroup of `L`, viewed in `G`, that is the preimage of a subgroup of `L/K`. -/
def preimageSubgroup (H : Subgroup (L ⧸ K.subgroupOf L)) : Subgroup G :=
  (H.comap (QuotientGroup.mk' _)).map L.subtype

/-- The preimage in `L` of a subgroup of `L/K` contains `K`. -/
theorem le_preimageSubgroup (hKL : K ≤ L) (H : Subgroup (L ⧸ K.subgroupOf L)) :
    K ≤ preimageSubgroup H := fun k hk ↦ ⟨⟨k, hKL hk⟩, by
  change QuotientGroup.mk (s := K.subgroupOf L) ⟨k, hKL hk⟩ ∈ H
  rw [(QuotientGroup.eq_one_iff (N := K.subgroupOf L) ⟨k, hKL hk⟩).2 hk]
  exact H.one_mem, rfl⟩

/-- The preimage in `L` of a subgroup of `L/K` is contained in `L`. -/
theorem preimageSubgroup_le (H : Subgroup (L ⧸ K.subgroupOf L)) : preimageSubgroup H ≤ L := by
  rintro _ ⟨g, _, rfl⟩
  exact g.2

/-- The preimage of `L/K` is `L`. -/
theorem preimageSubgroup_top : preimageSubgroup (⊤ : Subgroup (L ⧸ K.subgroupOf L)) = L :=
  le_antisymm (preimageSubgroup_le _) fun g hg ↦ ⟨⟨g, hg⟩, trivial, rfl⟩

/-- The vectors of `V^K` fixed by a subgroup of `L/K` are the vectors of `V` fixed by its preimage
in `L`. -/
def fixedQuotientEquiv (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (hKL : K ≤ L)
    (H : Subgroup (L ⧸ K.subgroupOf L)) :
    fixed (quotientRep ρ hKL) H ≃ₗᵢ[ℂ] fixed ρ (preimageSubgroup H) where
  toFun v := ⟨((v : fixed ρ K) : V), by
    rintro _ ⟨g, hg, rfl⟩
    exact congrArg Subtype.val (v.2 (QuotientGroup.mk g) hg)⟩
  invFun v := ⟨⟨v, fun k hk ↦ v.2 k (le_preimageSubgroup hKL H hk)⟩, by
    rintro ⟨g⟩ hg
    exact Subtype.ext (v.2 g ⟨g, hg, rfl⟩)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' _ := rfl

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

/-- The degree of `f^K` as an `L/K`-equivariant map is `d(f^K)`. -/
theorem degree_quotientMap (hKL : K ≤ L) (f : EquivariantMap G (Sphere ρ) (Sphere σ)) :
    degree (quotientMap hKL f) = fixedDegree f K := rfl

/-- The degree of `f^K` on the vectors fixed by a subgroup of `L/K` is the degree of `f` on the
vectors fixed by the preimage of the subgroup. -/
theorem fixedDegree_quotientMap (hKL : K ≤ L) (f : EquivariantMap G (Sphere ρ) (Sphere σ))
    (H : Subgroup (L ⧸ K.subgroupOf L)) :
    fixedDegree (quotientMap hKL f) H = fixedDegree f (preimageSubgroup H) := by
  rw [fixedDegree_eq, fixedDegree_eq]
  refine (RadialMap.complexDegree_congr (fixedQuotientEquiv ρ hKL H) (fixedQuotientEquiv σ hKL H)
    _ _ fun v ↦ Subtype.ext ?_).symm
  have h : radial (quotientMap hKL f) = fixedRadial f K :=
    RadialMap.ext_sphere fun x ↦ RadialMap.ofSphereMap_coe _ x
  change ((fixedRadial f K v : fixed σ K) : W) = ((radial (quotientMap hKL f) v : fixed σ K) : W)
  rw [h]

/-- **Toral quotients.** Let `V` and `W` be continuous unitary representations of a topological
group `G` and let `K ≤ L` be subgroups, `L` closed and `K` closed and normal in `L`, such that
`L/K` is a torus. If `dim V^H = dim W^H` for all closed subgroups `K ≤ H ≤ L`, then
`d(f^K) = ± d(f^L)` for every equivariant map `f : S(V) → S(W)`. -/
theorem natAbs_fixedDegree_eq_of_torus_quotient [TopologicalSpace G] [IsTopologicalGroup G]
    (hρ : ∀ v, Continuous fun z ↦ ρ z v) (hσ : ∀ w, Continuous fun z ↦ σ z w) (hKL : K ≤ L)
    (hK : IsClosed (K : Set G)) (hL : IsClosed (L : Set G)) {r : ℕ}
    (e : (Fin r → Circle) ≃ₜ* L ⧸ K.subgroupOf L)
    (h : ∀ H : Subgroup G, IsClosed (H : Set G) → K ≤ H → H ≤ L →
      finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H))
    (f : EquivariantMap G (Sphere ρ) (Sphere σ)) :
    (fixedDegree f K).natAbs = (fixedDegree f L).natAbs := by
  let c := e.toMulEquiv.toMonoidHom
  have hdim (H : Subgroup (Fin r → Circle))
      (hH : IsClosed (H.map c : Set (L ⧸ K.subgroupOf L))) :
      finrank ℂ (fixed ((quotientRep ρ hKL).comp c) H) =
        finrank ℂ (fixed ((quotientRep σ hKL).comp c) H) := by
    rw [fixed_comp, fixed_comp, (fixedQuotientEquiv ρ hKL _).toLinearEquiv.finrank_eq,
      (fixedQuotientEquiv σ hKL _).toLinearEquiv.finrank_eq]
    refine h _ ?_ (le_preimageSubgroup hKL _) (preimageSubgroup_le _)
    exact hL.isClosedMap_subtype_val _ (hH.preimage QuotientGroup.continuous_mk)
  have hsurj : (⊤ : Subgroup (Fin r → Circle)).map c = ⊤ :=
    Subgroup.map_top_of_surjective _ e.surjective
  have := (QuotientGroup.t1Space_iff (N := K.subgroupOf L)).2 (hK.preimage continuous_subtype_val)
  have key := natAbs_degree_eq_of_torus
    (fun v ↦ (continuous_quotientRep_apply hρ hKL v).comp e.continuous)
    (fun v ↦ (continuous_quotientRep_apply hσ hKL v).comp e.continuous) (h K hK le_rfl hKL)
    (hdim ⊤ (by rw [hsurj]; exact isClosed_univ))
    (fun H hH ↦ hdim H (Set.Finite.isClosed ((Set.toFinite (H : Set (Fin r → Circle))).image c)))
    (pullback c (quotientMap hKL f))
  rw [degree_pullback, degree_quotientMap, fixedDegree_pullback c _ (L := ⊤)
    (by rw [fixed_comp, hsurj]) (by rw [fixed_comp, hsurj]), fixedDegree_quotientMap,
    preimageSubgroup_top] at key
  exact key

end Quotient

end TopComb.UnitaryRep
