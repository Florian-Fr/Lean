module

public import TopComb.EquivariantHomotopy.HomotopyRepPicard.LinearSphereComplex

/-!
# Large representations of a finite group

A representation `V` of a finite group `G` is called large here if it contains a fixed unit vector
`e` and, for every subgroup `H`, a unit vector orthogonal to `e` with isotropy group `H`, if all
fixed spaces have dimension at least three, and if `dim V^L + 2 ≤ dim V^H` for `H < L`. On the unit
spheres of such representations the equivariant Hopf theorem classifies self-maps by their degrees
at all subgroups (T. tom Dieck, *Transformation Groups*, II §4 and II §10).

* `TopComb.HomotopyRep.IsLarge`;
* `TopComb.HomotopyRep.exists_isLarge`: large representations exist, for example the threefold sum
  of the permutation representation of the disjoint union of all `G/H`.
-/

@[expose] public section

noncomputable section

open Set Module MulAction
open scoped InnerProductSpace

universe u

namespace TopComb.HomotopyRep

section Permutation

variable {G T : Type*} [Group G] [Fintype T] [MulAction G T]

variable (G T) in
/-- The permutation representation of a finite `G`-set. -/
def permRep : G →* (EuclideanSpace ℝ T ≃ₗᵢ[ℝ] EuclideanSpace ℝ T) where
  toFun g := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (MulAction.toPerm g)
  map_one' := by
    ext x t
    change x ((MulAction.toPerm (1 : G)).symm t) = x t
    rw [MulAction.toPerm_symm_apply, inv_one, one_smul]
  map_mul' g h := by
    ext x t
    change x ((MulAction.toPerm (g * h)).symm t) =
      x ((MulAction.toPerm h).symm ((MulAction.toPerm g).symm t))
    simp only [MulAction.toPerm_symm_apply]
    rw [mul_inv_rev, mul_smul]

theorem permRep_apply (g : G) (x : EuclideanSpace ℝ T) (t : T) :
    permRep G T g x t = x (g⁻¹ • t) := rfl

theorem permRep_single [DecidableEq T] (g : G) (t : T) :
    permRep G T g (EuclideanSpace.single t 1) = EuclideanSpace.single (g • t) 1 :=
  EuclideanSpace.piLpCongrLeft_single (MulAction.toPerm g) t 1

omit [Fintype T] [MulAction G T] in
theorem single_one_inj [DecidableEq T] {s t : T} :
    (EuclideanSpace.single s 1 : EuclideanSpace ℝ T) = EuclideanSpace.single t 1 ↔ s = t := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  by_contra hne
  have h1 := congrArg (fun x : EuclideanSpace ℝ T => x s) h
  simp [hne] at h1

end Permutation

section Power

variable {G W : Type u} [Group G] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The threefold sum of a representation. -/
def tripleRep (τ : G →* (W ≃ₗᵢ[ℝ] W)) :
    G →* (PiLp 2 (fun _ : Fin 3 => W) ≃ₗᵢ[ℝ] PiLp 2 (fun _ : Fin 3 => W)) where
  toFun g := LinearIsometryEquiv.piLpCongrRight 2 fun _ => τ g
  map_one' := by
    ext x i
    change τ 1 (x i) = x i
    rw [map_one]
    rfl
  map_mul' g h := by
    ext x i
    change τ (g * h) (x i) = τ g (τ h (x i))
    rw [map_mul]
    rfl

theorem tripleRep_apply (τ : G →* (W ≃ₗᵢ[ℝ] W)) (g : G) (x : PiLp 2 (fun _ : Fin 3 => W))
    (i : Fin 3) : tripleRep τ g x i = τ g (x i) := rfl

/-- The fixed space of the threefold sum. -/
def tripleFixed (τ : G →* (W ≃ₗᵢ[ℝ] W)) (H : Subgroup G) :
    RepSphere.fixedSpace (tripleRep τ) H ≃ₗ[ℝ] (Fin 3 → RepSphere.fixedSpace τ H) where
  toFun x i := ⟨x.1 i, fun g hg => congrArg (fun y : PiLp 2 (fun _ : Fin 3 => W) => y i) (x.2 g hg)⟩
  invFun y := ⟨WithLp.toLp 2 fun i => (y i).1, fun g hg => PiLp.ext fun i => (y i).2 g hg⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem dim_tripleRep [FiniteDimensional ℝ W] (τ : G →* (W ≃ₗᵢ[ℝ] W)) (H : Subgroup G) :
    RepSphere.dim (tripleRep τ) H = 3 * RepSphere.dim τ H := by
  rw [RepSphere.dim, (tripleFixed τ H).finrank_eq, finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, RepSphere.dim]

end Power

section Large

variable {G V : Type u} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Large representations**: there are a fixed unit vector `e` and unit vectors `v_H` orthogonal
to `e` with isotropy group `H`, for all subgroups `H`, the fixed spaces have dimension at least
three, and their dimensions drop by at least two. -/
structure IsLarge (ρ : G →* (V ≃ₗᵢ[ℝ] V)) : Prop where
  exists_vectors : ∃ (e : V) (v : Subgroup G → V), ‖e‖ = 1 ∧ (∀ g, ρ g e = e) ∧
    ∀ H, ‖v H‖ = 1 ∧ ⟪e, v H⟫_ℝ = 0 ∧ ∀ g, ρ g (v H) = v H ↔ g ∈ H
  three_le : ∀ H, 3 ≤ RepSphere.dim ρ H
  drop : ∀ H L, H < L → RepSphere.dim ρ L + 2 ≤ RepSphere.dim ρ H

variable (G) in
/-- **Large representations exist.** -/
theorem exists_isLarge [Finite G] : ∃ (V : Type u) (_ : NormedAddCommGroup V)
    (_ : InnerProductSpace ℝ V) (_ : FiniteDimensional ℝ V) (ρ : G →* (V ≃ₗᵢ[ℝ] V)),
    IsLarge ρ := by
  classical
  let T := Σ H : Subgroup G, G ⧸ H
  let _ : Fintype T := Fintype.ofFinite T
  let W := EuclideanSpace ℝ T
  let τ := permRep G T
  let b (H : Subgroup G) : W := EuclideanSpace.single ⟨H, ((1 : G) : G ⧸ H)⟩ 1
  have hb (H : Subgroup G) (g : G) : τ g (b H) = b H ↔ g ∈ H := by
    rw [permRep_single, single_one_inj]
    constructor
    · intro h
      have h1 : ((g : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
        have h2 : ((g * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := eq_of_heq (Sigma.mk.inj h).2
        rwa [mul_one] at h2
      have h3 := QuotientGroup.eq.mp h1
      rwa [mul_one, H.inv_mem_iff] at h3
    · intro h
      refine Sigma.ext rfl (heq_of_eq ?_)
      change ((g * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
      rw [QuotientGroup.eq, mul_one, mul_one]
      exact H.inv_mem h
  have hn (H : Subgroup G) : ‖b H‖ = 1 := by rw [PiLp.norm_single, norm_one]
  let c (i : Fin 3) (w : W) : PiLp 2 (fun _ : Fin 3 => W) := PiLp.single 2 i w
  have hc (i : Fin 3) (w : W) (g : G) : tripleRep τ g (c i w) = c i (τ g w) := by
    refine PiLp.ext fun j => ?_
    rw [tripleRep_apply]
    by_cases h : j = i
    · subst h
      simp [c]
    · simp [c, h]
  have hdrop (H L : Subgroup G) (h : H < L) : RepSphere.dim τ L < RepSphere.dim τ H := by
    let _ : TopologicalSpace G := ⊥
    have : DiscreteTopology G := ⟨rfl⟩
    let x : RepSphere τ := ⟨b H, mem_sphere_zero_iff_norm.mpr (hn H)⟩
    have hx : stabilizer G x = H := by
      ext g
      exact Subtype.ext_iff.trans (hb H g)
    have := (ordinary_repSphere τ).strict x L (isClosed_discrete _) (hx.symm ▸ h)
    rwa [hx] at this
  have hpos (H : Subgroup G) : 0 < RepSphere.dim τ H := by
    have : Nontrivial (RepSphere.fixedSpace τ H) :=
      ⟨⟨⟨b ⊤, fun g _ => (hb ⊤ g).mpr trivial⟩, 0, fun h => by
        have h1 := hn ⊤
        rw [show b ⊤ = 0 from congrArg Subtype.val h, norm_zero] at h1
        exact zero_ne_one h1⟩⟩
    exact finrank_pos
  refine ⟨PiLp 2 (fun _ : Fin 3 => W), inferInstance, inferInstance, inferInstance, tripleRep τ,
    ⟨c 0 (b ⊤), fun H => c 1 (b H), ?_, fun g => ?_, fun H => ⟨?_, ?_, fun g => ?_⟩⟩,
    fun H => ?_, fun H L h => ?_⟩
  · rw [PiLp.norm_single, hn]
  · rw [hc, (hb ⊤ g).mpr trivial]
  · rw [PiLp.norm_single, hn]
  · rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [c]
  · rw [hc]
    refine ⟨fun h => (hb H g).mp ?_, fun h => by rw [(hb H g).mpr h]⟩
    have h1 := congrArg (fun y : PiLp 2 (fun _ : Fin 3 => W) => y 1) h
    simpa [c] using h1
  · rw [dim_tripleRep]
    have := hpos H
    omega
  · rw [dim_tripleRep, dim_tripleRep]
    have := hdrop H L h
    omega

/-- Every subgroup is an isotropy group of the unit sphere of a large representation. -/
theorem IsLarge.exists_stabilizer {ρ : G →* (V ≃ₗᵢ[ℝ] V)} (h : IsLarge ρ) (H : Subgroup G) :
    ∃ x : RepSphere ρ, stabilizer G x = H := by
  obtain ⟨e, v, -, -, hv⟩ := h.exists_vectors
  refine ⟨⟨v H, mem_sphere_zero_iff_norm.mpr (hv H).1⟩, ?_⟩
  ext g
  exact Subtype.ext_iff.trans ((hv H).2.2 g)

end Large

end TopComb.HomotopyRep
