module

public import TopComb.Index.EquivHopf.Cylinder
public import TopComb.Index.EquivHopf.ManifoldOrientation
public import TopComb.TransformationGroups.OrbitTypeSets
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Linear tubes and normal models

The local data in Theorem 3.1 of Kushkuley and Balanov, *Geometric Methods in Degree Theory for
Equivariant Maps* (p. 48). A finite group `G` acts on a manifold `M` and by linear isometries on a
vector space `V`.

* `TopComb.OrbitDegree.fixedVec ρ H`: the vectors of `V` which are fixed by `H`;
* `TopComb.OrbitDegree.LinearTube M T K a`: an equivariant open embedding `e` of an orthogonal
  representation `T` of a subgroup `K` onto a neighbourhood of `a`. If `K` is the isotropy group of
  `a` and the translates by different cosets are disjoint, this is a tube, `LinearTube.IsTube`;
* `TopComb.OrbitDegree.NormalModel τ ρ`: a linear isomorphism `T^K × ℝ ≃ V^K`, and
  an equivariant map from the normal directions of `T^K` to the normal directions of
  `V^K` which vanishes only at `0`, for example the cone over a map of the unit spheres;
* `TopComb.OrbitDegree.FixedRow ρ M H`: orientations of the fixed set `M^H` and of the unit sphere
  of `V^H`, two manifolds of the same positive dimension, with the degree of an equivariant map on
  the `H`-fixed points, `FixedRow.deg`.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti unitInterval MulAction

namespace TopComb.OrbitDegree

open EquivHopf

/-! ### Fixed vectors -/

section FixedVec

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (ρ : G →* (V ≃ₗᵢ[ℝ] V))

/-- The vectors which are fixed by a subgroup `H` in an orthogonal representation. -/
def fixedVec (H : Subgroup G) : Submodule ℝ V where
  carrier := {v | ∀ h ∈ H, ρ h v = v}
  add_mem' hu hv h hh := by rw [map_add, hu h hh, hv h hh]
  zero_mem' h _ := map_zero _
  smul_mem' c v hv h hh := by rw [map_smul, hv h hh]

variable {ρ}

theorem mem_fixedVec {H : Subgroup G} {v : V} : v ∈ fixedVec ρ H ↔ ∀ h ∈ H, ρ h v = v :=
  Iff.rfl

theorem rep_mul_apply (g h : G) (v : V) : ρ (g * h) v = ρ g (ρ h v) := by rw [map_mul]; rfl

theorem rep_inv_apply_self (g : G) (v : V) : ρ g⁻¹ (ρ g v) = v := by
  rw [← rep_mul_apply, inv_mul_cancel, map_one]; rfl

theorem rep_apply_inv_self (g : G) (v : V) : ρ g (ρ g⁻¹ v) = v := by
  rw [← rep_mul_apply, mul_inv_cancel, map_one]; rfl

/-- The orthogonal complement of the fixed vectors is invariant under the subgroup. -/
theorem rep_mem_orthogonal {H : Subgroup G} {h : G} (hh : h ∈ H) {v : V}
    (hv : v ∈ (fixedVec ρ H)ᗮ) : ρ h v ∈ (fixedVec ρ H)ᗮ := by
  rw [Submodule.mem_orthogonal] at hv ⊢
  intro u hu
  rw [← hu h hh, LinearIsometryEquiv.inner_map_map]
  exact hv u hu

/-- Orthogonal projection to the fixed vectors commutes with the subgroup. -/
theorem starProjection_rep {H : Subgroup G} [(fixedVec ρ H).HasOrthogonalProjection] {h : G}
    (hh : h ∈ H) (v : V) :
    (fixedVec ρ H).starProjection (ρ h v) = (fixedVec ρ H).starProjection v := by
  refine (fixedVec ρ H).eq_starProjection_of_mem_of_inner_eq_zero
    ((fixedVec ρ H).starProjection_apply_mem v) fun w hw => ?_
  have h₁ : ρ h v - (fixedVec ρ H).starProjection v =
      ρ h (v - (fixedVec ρ H).starProjection v) := by
    rw [map_sub, ((fixedVec ρ H).starProjection_apply_mem v) h hh]
  rw [h₁, real_inner_comm]
  exact (Submodule.mem_orthogonal _ _).mp (rep_mem_orthogonal hh
    ((fixedVec ρ H).sub_starProjection_mem_orthogonal v)) w hw

end FixedVec

/-! ### Linear tubes -/

/-- **A linear chart** at a point `a` of a `G`-space for a subgroup `K` which fixes `a`: an open
embedding `e : T → M` with `e 0 = a`, equivariant for an orthogonal representation `rep` of `K` on
`T`. If `K` is the isotropy group of `a` and the translates of the image by different cosets of `K`
are disjoint, this is a linear tube, see `LinearTube.IsTube`. -/
structure LinearTube {G : Type*} (M T : Type*) [Group G] [TopologicalSpace M] [MulAction G M]
    [NormedAddCommGroup T] [InnerProductSpace ℝ T] (K : Subgroup G) (a : M) where
  /-- The slice representation. -/
  rep : K →* (T ≃ₗᵢ[ℝ] T)
  /-- The embedding of the slice representation. -/
  e : C(T, M)
  isOpenEmbedding : IsOpenEmbedding e
  apply_zero : e 0 = a
  apply_smul : ∀ (k : K) (t : T), e (rep k t) = (k : G) • e t

/-- The translates of the image of a linear chart by different cosets of `K` are disjoint. In
particular `K` is the isotropy group of the centre. -/
def LinearTube.IsTube {G M T : Type*} [Group G] [TopologicalSpace M] [MulAction G M]
    [NormedAddCommGroup T] [InnerProductSpace ℝ T] {K : Subgroup G} {a : M}
    (τ : LinearTube M T K a) : Prop :=
  ∀ (g : G) (t t' : T), g • τ.e t = τ.e t' → g ∈ K

section Model

variable {G M T V : Type*} [Group G] [TopologicalSpace M] [MulAction G M]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {K : Subgroup G} {a : M}

/-- The tangent directions along the fixed set of the group `K` of the chart. -/
abbrev LinearTube.fix (τ : LinearTube M T K a) : Submodule ℝ T := fixedVec τ.rep ⊤

theorem LinearTube.mem_fix {τ : LinearTube M T K a} {t : T} : t ∈ τ.fix ↔ ∀ k, τ.rep k t = t :=
  ⟨fun h k => h k trivial, fun h k _ => h k⟩

/-- The directions which are fixed by the elements `k` of the group `K` with
`g k g⁻¹ ∈ H`. -/
def LinearTube.fixAt (τ : LinearTube M T K a) (H : Subgroup G) (g : G) : Submodule ℝ T :=
  fixedVec τ.rep ((H.comap (MulAut.conj g).toMonoidHom).subgroupOf K)

theorem LinearTube.mem_fixAt {τ : LinearTube M T K a} {H : Subgroup G} {g : G} {t : T} :
    t ∈ τ.fixAt H g ↔ ∀ k : K, g * k * g⁻¹ ∈ H → τ.rep k t = t :=
  Iff.rfl

/-- A point of the tube, translated by `g`, is fixed by `H` if and only if its coordinate is fixed
by the elements `k` of the group `K` with `g k g⁻¹ ∈ H`, provided that the translate of the
centre is fixed by `H`. -/
theorem LinearTube.smul_e_mem_iff (τ : LinearTube M T K a) {H : Subgroup G} {g : G}
    (hg : ∀ h ∈ H, g⁻¹ * h * g ∈ K) (t : T) :
    (∀ h ∈ H, h • g • τ.e t = g • τ.e t) ↔ t ∈ τ.fixAt H g := by
  rw [LinearTube.mem_fixAt]
  constructor
  · intro h k hk
    apply τ.isOpenEmbedding.injective
    rw [τ.apply_smul]
    have := h _ hk
    rwa [mul_smul, mul_smul, inv_smul_smul, smul_left_cancel_iff] at this
  · intro ht h hh
    have h₁ := congrArg τ.e (ht ⟨_, hg h hh⟩ (by simpa [mul_assoc] using hh))
    rw [τ.apply_smul] at h₁
    change (g⁻¹ * h * g) • τ.e t = τ.e t at h₁
    rwa [mul_smul, mul_smul, inv_smul_eq_iff] at h₁

/-- If a translate `g e(t)` of a point of a tube is fixed by `H`, then `g⁻¹ H g ⊆ K`. -/
theorem LinearTube.IsTube.conj_mem {τ : LinearTube M T K a} (hτ : τ.IsTube) {H : Subgroup G} {g : G}
    {t : T} (h : ∀ h ∈ H, h • g • τ.e t = g • τ.e t) : ∀ h ∈ H, g⁻¹ * h * g ∈ K := by
  intro k hk
  refine hτ _ t t ?_
  rw [mul_smul, mul_smul, h k hk, inv_smul_smul]

/-- **A normal model** for a linear chart with group `K`: a linear isomorphism from
`T^K × ℝ` to `V^K`, and a `K`-equivariant map from `T` to the orthogonal complement of `V^K` which
depends on the component orthogonal to `T^K` only and vanishes only on `T^K`. -/
structure NormalModel (τ : LinearTube M T K a) (ρ : G →* (V ≃ₗᵢ[ℝ] V)) where
  /-- The identification of the directions along the fixed set. -/
  A : (τ.fix × ℝ) ≃L[ℝ] fixedVec ρ (K)
  /-- The map of the normal directions. -/
  c : C(T, V)
  c_smul : ∀ (k : K) t, c (τ.rep k t) = ρ k (c t)
  c_mem : ∀ t, c t ∈ (fixedVec ρ (K))ᗮ
  c_add : ∀ t, ∀ u ∈ τ.fix, c (t + u) = c t
  mem_of_c_eq_zero : ∀ t, c t = 0 → t ∈ τ.fix

variable {τ : LinearTube M T K a} {ρ : G →* (V ≃ₗᵢ[ℝ] V)}

theorem NormalModel.c_eq_zero_iff (D : NormalModel τ ρ) {t : T} : D.c t = 0 ↔ t ∈ τ.fix := by
  refine ⟨D.mem_of_c_eq_zero t, fun ht => ?_⟩
  rw [← zero_add t, D.c_add 0 t ht]
  have h : D.c 0 ∈ fixedVec ρ (K) := fun k hk => by
    rw [← D.c_smul ⟨k, hk⟩ 0, map_zero]
  exact (Submodule.disjoint_def.mp (Submodule.orthogonal_disjoint _)) _ h (D.c_mem 0)

end Model

/-! ### Fixed sets with orientations -/

section Row

variable {G : Type*} [Group G] {M V : Type} [TopologicalSpace M] [MulAction G M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem isClosed_fixedSet [T2Space M] [ContinuousConstSMul G M] (H : Subgroup G) :
    IsClosed (fixedSubMulAction H M : Set M) := by
  have : (fixedSubMulAction H M : Set M) = ⋂ h ∈ H, {x | h • x = x} := by
    ext x
    simp only [mem_iInter]
    rfl
  rw [this]
  exact isClosed_biInter fun h _ => isClosed_eq (continuous_const_smul h) continuous_id

instance [T2Space M] [CompactSpace M] [ContinuousConstSMul G M] (H : Subgroup G) :
    CompactSpace (fixedSubMulAction H M) :=
  isCompact_iff_compactSpace.mp (isClosed_fixedSet H).isCompact

/-- **The data for the degree on the `H`-fixed points**: the fixed set `M^H` is a connected
manifold, the vector space `V^H` has dimension `dim M^H + 1 ≥ 2`, and `M^H` and the unit sphere of
`V^H` are oriented. -/
structure FixedRow (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (M : Type) [TopologicalSpace M] [MulAction G M]
    [T2Space M] (H : Subgroup G) where
  /-- The model space of the fixed set. -/
  E : Type
  [normedAddCommGroup : NormedAddCommGroup E]
  [normedSpace : NormedSpace ℝ E]
  [finiteDimensional : FiniteDimensional ℝ E]
  [chartedSpace : ChartedSpace E (fixedSubMulAction H M)]
  connectedSpace : ConnectedSpace (fixedSubMulAction H M)
  /-- One less than the dimension of the fixed set. -/
  m : ℕ
  finrank_eq : finrank ℝ E = m + 1
  [fact : Fact (finrank ℝ (fixedVec ρ H) = m + 1 + 1)]
  /-- The orientation of the fixed set. -/
  o : HomologicalOrientation (fixedSubMulAction H M) E (m + 1)
  /-- The orientation of the unit sphere of the fixed vectors. -/
  oS : HomologicalOrientation (sphere (0 : fixedVec ρ H) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)

attribute [instance] FixedRow.normedAddCommGroup FixedRow.normedSpace FixedRow.finiteDimensional
  FixedRow.chartedSpace FixedRow.fact

/-- Equivariance of a map to the unit sphere of an orthogonal representation. -/
def IsEquiv (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (φ : C(M, sphere (0 : V) 1)) : Prop :=
  ∀ (g : G) x, (φ (g • x) : V) = ρ g (φ x)

variable {ρ : G →* (V ≃ₗᵢ[ℝ] V)}

/-- The restriction of an equivariant map to the `H`-fixed points. -/
def fixedMap (H : Subgroup G) (φ : C(M, sphere (0 : V) 1)) (hφ : IsEquiv ρ φ) :
    C(fixedSubMulAction H M, sphere (0 : fixedVec ρ H) 1) where
  toFun x := ⟨⟨φ x, fun h hh => by rw [← hφ, x.2 h hh]⟩, by
    rw [mem_sphere_zero_iff_norm]
    exact mem_sphere_zero_iff_norm.mp (φ x).2⟩
  continuous_toFun := by fun_prop

@[simp] theorem coe_fixedMap (H : Subgroup G) (φ : C(M, sphere (0 : V) 1)) (hφ : IsEquiv ρ φ)
    (x : fixedSubMulAction H M) : ((fixedMap H φ hφ x : fixedVec ρ H) : V) = φ x := rfl

namespace FixedRow

variable [T2Space M] {H : Subgroup G} (r : FixedRow ρ M H)

/-- The degree of an equivariant map on the `H`-fixed points. -/
def deg (φ : C(M, sphere (0 : V) 1)) (hφ : IsEquiv ρ φ) : ℤ :=
  r.o.degree r.oS r.finrank_eq (fixedMap H φ hφ)


theorem finrank_prod : finrank ℝ (r.E × ℝ) = r.m + 1 + 1 := by
  rw [Module.finrank_prod, r.finrank_eq, finrank_self]

variable [CompactSpace M] [ContinuousConstSMul G M]

/-- An orientation of the open cylinder over the fixed set. -/
def oP : HomologicalOrientation (fixedSubMulAction H M × ioo) (r.E × ℝ) (r.m + 1 + 1) :=
  Nonempty.some (by
    have := r.connectedSpace
    exact nonempty_cylinder_orientation r.o r.finrank_eq)

variable [FiniteDimensional ℝ V]

/-- An orientation of the fixed vectors. -/
def oV : HomologicalOrientation (fixedVec ρ H) (fixedVec ρ H) (r.m + 1 + 1) :=
  (HomologicalOrientation.nonempty_of_simplyConnectedSpace r.fact.out).some

theorem exists_sign : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
    ∀ (φ ψ : C(fixedSubMulAction H M, sphere (0 : fixedVec ρ H) 1))
      (F : C(fixedSubMulAction H M × I, fixedVec ρ H)), (∀ x, F (x, 0) = φ x) →
      (∀ x, F (x, 1) = ψ x) →
      r.oP.localDegree r.oV r.finrank_prod (F.comp ⟨cylι _, continuous_cylι _⟩) 0 =
        ε * (r.o.degree r.oS r.finrank_eq ψ - r.o.degree r.oS r.finrank_eq φ) :=
  haveI := r.connectedSpace
  localDegree_cylinder_eq r.o r.finrank_eq r.oP r.finrank_prod r.oV r.oS

/-- The sign which relates the chosen orientations of the cylinder and of the vector space to those
of the fixed set and of the sphere. -/
def sign : ℤ := r.exists_sign.choose

theorem sign_eq : r.sign = 1 ∨ r.sign = -1 := r.exists_sign.choose_spec.1

/-- The difference of the degrees of the ends of a homotopy in the vector space is the local degree
at the origin, up to the sign of the row. -/
theorem sign_mul_localDegree {φ ψ : C(M, sphere (0 : V) 1)} (hφ : IsEquiv ρ φ) (hψ : IsEquiv ρ ψ)
    (F : C(fixedSubMulAction H M × I, fixedVec ρ H)) (h₀ : ∀ x, F (x, 0) = fixedMap H φ hφ x)
    (h₁ : ∀ x, F (x, 1) = fixedMap H ψ hψ x) :
    r.sign * r.oP.localDegree r.oV r.finrank_prod (F.comp ⟨cylι _, continuous_cylι _⟩) 0 =
      r.deg ψ hψ - r.deg φ hφ := by
  have h := r.exists_sign.choose_spec.2 _ _ F h₀ h₁
  rw [h]
  change r.sign * (r.sign * (r.deg ψ hψ - r.deg φ hφ)) = _
  rcases r.sign_eq with h | h <;> rw [h] <;> ring

end FixedRow

end Row

end TopComb.OrbitDegree
