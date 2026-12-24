module

public import TopComb.BurnsideRing.Basic
public import TopComb.EquivariantHomotopy.HomotopyRepDegree.CoherentOrientation
public import TopComb.EquivariantHomotopy.HomotopyRepDegree.CohomologyDegree
public import TopComb.EquivariantHomotopy.HomotopyRepPicard.LargeRepresentation
public import TopComb.EquivariantHomotopy.HomotopyRepPicard.PinchField
public import TopComb.LensSpace.MapDegree

/-!
# Elements of the Burnside ring as degree functions

For a large representation `V` of a finite group `G`, every element `a` of the Burnside ring `A(G)`
is the degree function of a `G`-map `f : S(V) → S(V)`, that is `d(f^H) = φ_H(a)` for all subgroups
`H`. The map is the normalized restriction of a `G`-equivariant vector field whose zeros with signs
form a finite `G`-set with signs which represents `a`. This is the geometric part of the relation
between the Burnside ring and self-maps of spheres (T. tom Dieck, *Transformation Groups*, II §8,
and p. 175).

* `TopComb.HomotopyRep.selfDegree`: the degrees of self-maps, without orientations;
* `TopComb.HomotopyRep.selfDegree_repSphere`: the degree on a fixed sphere as a homological degree;
* `TopComb.HomotopyRep.exists_selfDegree_eq_mark`: the realization.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module MulAction
open scoped InnerProductSpace

namespace TopComb.HomotopyRep

open HomotopySphere ConeCohomology

section SelfDegree

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]

/-- The degree of `f^H` for a self-map `f` of a homotopy representation with dimension function
`H ↦ d(H) - 1`. No orientation is needed. -/
def selfDegree (d : Subgroup G → ℕ) (f : GMap G X X) (H : Subgroup G) : ℤ :=
  ConeCohomology.degree (d H) (fixedPointsMap f.1 f.2 H)

variable {d : Subgroup G → ℕ}

/-- The degrees of the identity are one. -/
theorem selfDegree_id (H : Subgroup G) : selfDegree d (GMap.id : GMap G X X) H = 1 :=
  degree_id _

/-- The degrees of self-maps are multiplicative. -/
theorem selfDegree_comp (g f : GMap G X X) (H : Subgroup G) :
    selfDegree d (g.comp f) H = selfDegree d g H * selfDegree d f H := by
  have h : fixedPointsMap (g.comp f).1 (g.comp f).2 H =
      (fixedPointsMap g.1 g.2 H).comp (fixedPointsMap f.1 f.2 H) := rfl
  rw [selfDegree, h, degree_comp, selfDegree, selfDegree]

/-- For the same orientation on both sides, the degree function of a self-map does not depend on the
orientation. -/
theorem degreeFunction_self (hs : ∀ H : Subgroup G, HasIndex (fixedPoints H X) (d H))
    (o : RepOrientation X d) (f : GMap G X X) (H : Subgroup G) :
    degreeFunction o o f H = selfDegree d f H := by
  rcases Nat.eq_zero_or_eq_succ_pred (d H) with h | h
  · have he := (hs H).zero_iff.mp h
    rw [degreeFunction_of_eq_zero _ _ _ h, selfDegree,
      show fixedPointsMap f.1 f.2 H = .id _ from ContinuousMap.ext fun x => (he.false x).elim,
      degree_id]
  · rw [degreeFunction_eq _ _ _ h, coneDegree_self (h ▸ hs H), selfDegree, h]
    rfl

end SelfDegree

section Linear

variable {G V : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (ρ : G →* (V ≃ₗᵢ[ℝ] V))

/-- The fixed set of the unit sphere is the unit sphere of the fixed space. -/
def fixedRepSphere (H : Subgroup G) :
    fixedPoints H (RepSphere ρ) ≃ₜ sphere (0 : RepSphere.fixedSpace ρ H) 1 where
  toFun x := ⟨⟨x.1.1, (RepSphere.mem_fixedPoints_iff ρ).mp x.2⟩,
    mem_sphere_zero_iff_norm.mpr (mem_sphere_zero_iff_norm.mp x.1.2)⟩
  invFun y := ⟨⟨y.1.1, mem_sphere_zero_iff_norm.mpr (mem_sphere_zero_iff_norm.mp y.2)⟩,
    (RepSphere.mem_fixedPoints_iff ρ).mpr y.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (continuous_subtype_val (p := fun v : V => v ∈ sphere 0 1)).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuous_subtype_val.comp continuous_subtype_val

variable [FiniteDimensional ℝ V] [Finite G]

/-- The degree on the fixed set of `H` in the unit sphere of a representation is the homological
degree on the unit sphere of the fixed space. -/
theorem selfDegree_repSphere (f : GMap G (RepSphere ρ) (RepSphere ρ)) (H : Subgroup G)
    (h3 : 3 ≤ RepSphere.dim ρ H) [Nontrivial (RepSphere.fixedSpace ρ H)]
    (ψ : C(sphere (0 : RepSphere.fixedSpace ρ H) 1, sphere (0 : RepSphere.fixedSpace ρ H) 1))
    (hψ : ∀ x, fixedRepSphere ρ H (fixedPointsMap f.1 f.2 H x) = ψ (fixedRepSphere ρ H x)) :
    selfDegree (RepSphere.dim ρ) f H = ψ.sphereDegree := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, RepSphere.dim ρ H = n + 3 := ⟨RepSphere.dim ρ H - 3, by omega⟩
  let e := (fixedRepSphere ρ H).toHomotopyEquiv
  have h1 : selfDegree (RepSphere.dim ρ) f H = ConeCohomology.degree (n + 3) ψ := by
    rw [selfDegree, hn]
    refine degree_conj _ e _ _ ?_
    rw [show e.toFun.comp (fixedPointsMap f.1 f.2 H) = ψ.comp e.toFun from ContinuousMap.ext hψ]
  have hi : HasIndex (sphere (0 : RepSphere.fixedSpace ρ H) 1) (n + 1 + 2) :=
    ⟨e.symm.trans (hn ▸ (ordinary_repSphere ρ).spheres H (isClosed_discrete _)).some⟩
  obtain ⟨s⟩ := HomotopySphere.nonempty_sphere_cohomologyOrientation (n + 1)
  have hs : HasIndex (TopCat.sphere.{0} (n + 1 + 1)) (n + 1 + 2) :=
    ⟨Homeomorph.ulift.toHomotopyEquiv⟩
  obtain ⟨t⟩ := nonempty_equiv_int hs
  obtain ⟨b⟩ := nonempty_equiv_int hi
  obtain ⟨a, ha⟩ := exists_orientationsAgree s t hi b
  have h2 := mapDegree_eq_coneDegree ha ha ψ
  rw [coneDegree_self hi, mapDegree_eq_sphereDegree hn] at h2
  exact h1.trans h2.symm

end Linear

/-! ### Equivariant vector fields -/

section Field

variable {G V S : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (ρ : G →* (V ≃ₗᵢ[ℝ] V)) [Fintype S] [MulAction G S] (D : PinchData V S)

/-- If the group fixes `e` and permutes the points and signs, the vector field is equivariant. -/
theorem _root_.TopComb.PinchData.field_smul (he : ∀ g, ρ g D.e = D.e)
    (hpt : ∀ g s, ρ g (D.pt s) = D.pt (g • s)) (hσ : ∀ (g : G) s, D.σ (g • s) = D.σ s) (g : G)
    (x : V) : D.field (ρ g x) = ρ g (D.field x) := by
  have h1 : ⟪D.e, ρ g x⟫_ℝ = ⟪D.e, x⟫_ℝ := by
    conv_lhs => rw [← he g]
    exact (ρ g).inner_map_map _ _
  have h2 : D.proj (ρ g x) = ρ g (D.proj x) := by
    rw [PinchData.proj, h1, PinchData.proj, map_sub, map_smul, he]
  have h3 (s : S) : D.proj (ρ g x) - D.pt (g • s) = ρ g (D.proj x - D.pt s) := by
    rw [h2, map_sub, hpt]
  have h4 (s : S) : D.bump (g • s) (ρ g x) = D.bump s x := by
    rw [PinchData.bump, h3, (ρ g).norm_map, PinchData.bump]
  have h5 (s : S) : D.sgn (g • s) = D.sgn s := by rw [PinchData.sgn, hσ, PinchData.sgn]
  have key {M : Type} [AddCommMonoid M] (u : S → M) : ∑ s, u s = ∑ s, u (g • s) :=
    (Equiv.sum_comp (MulAction.toPerm g) u).symm
  rw [PinchData.field, key, key fun s => D.bump s (ρ g x) * _, key fun s => D.bump s (ρ g x)]
  simp only [h3, h4, h5, h1]
  rw [PinchData.field, map_add, map_smul, he, map_sum]
  simp only [map_smul]

/-- The self-map of the unit sphere given by the vector field. -/
def fieldMap (he : ∀ g, ρ g D.e = D.e) (hpt : ∀ g s, ρ g (D.pt s) = D.pt (g • s))
    (hσ : ∀ (g : G) s, D.σ (g • s) = D.σ s) : GMap G (RepSphere ρ) (RepSphere ρ) :=
  have h0 (x : RepSphere ρ) : ‖D.field x.1‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (D.field_ne_zero (mem_sphere_zero_iff_norm.mp x.2))
  ⟨⟨fun x => ⟨‖D.field x.1‖⁻¹ • D.field x.1, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (h0 x)]⟩, by
    have h1 : Continuous fun x : RepSphere ρ => D.field x.1 :=
      D.continuous_field.comp continuous_subtype_val
    exact ((h1.norm.inv₀ h0).smul h1).subtype_mk _⟩, fun g x => Subtype.ext (by
    change ‖D.field (ρ g x.1)‖⁻¹ • D.field (ρ g x.1) = ρ g (‖D.field x.1‖⁻¹ • D.field x.1)
    rw [D.field_smul ρ he hpt hσ, (ρ g).norm_map, map_smul])⟩

/-- **The degrees of the map given by the vector field** are the numbers of fixed points, counted
with signs. -/
theorem selfDegree_fieldMap [Finite G] [FiniteDimensional ℝ V] (he : ∀ g, ρ g D.e = D.e)
    (hpt : ∀ g s, ρ g (D.pt s) = D.pt (g • s)) (hσ : ∀ (g : G) s, D.σ (g • s) = D.σ s)
    (H : Subgroup G) (h3 : 3 ≤ RepSphere.dim ρ H) [DecidablePred (· ∈ fixedPoints H S)] :
    selfDegree (RepSphere.dim ρ) (fieldMap ρ D he hpt hσ) H =
      ∑ s with s ∈ fixedPoints H S, (D.σ s : ℤ) := by
  classical
  let U := RepSphere.fixedSpace ρ H
  have : Nontrivial U := Module.nontrivial_of_finrank_pos (R := ℝ) (show 0 < RepSphere.dim ρ H by
    omega)
  let e := fixedRepSphere ρ H
  let φ := fixedPointsMap (fieldMap ρ D he hpt hσ).1 (fieldMap ρ D he hpt hσ).2 H
  let ψ : C(sphere (0 : U) 1, sphere (0 : U) 1) :=
    ((e : C(_, _)).comp φ).comp (e.symm : C(_, _))
  rw [selfDegree_repSphere ρ _ H h3 ψ fun x => by
    change e (φ x) = e (φ (e.symm (e x)))
    rw [e.symm_apply_apply]]
  rw [D.sphereDegree_eq U (fun g _ => he g) (fun x hx g hg => by
    rw [← D.field_smul ρ he hpt hσ, hx g hg]) ψ fun x => rfl]
  refine Finset.sum_congr (Finset.filter_congr fun s _ => ?_) fun _ _ => rfl
  constructor
  · intro h g
    have h1 : D.pt (g.1 • s) = D.pt s := (hpt g s).symm.trans (h g.1 g.2)
    by_contra hne
    have h2 := D.separated _ _ hne
    rw [show D.pt (g • s) = D.pt s from h1, sub_self, norm_zero] at h2
    norm_num at h2
  · intro h g hg
    rw [hpt]
    exact congrArg D.pt (h ⟨g, hg⟩)

end Field

/-! ### Realization -/

/-- **Every element of the Burnside ring is the degree function of a self-map** of the unit sphere
of a large representation. -/
theorem exists_selfDegree_eq_mark {G V : Type} [Group G] [Finite G] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ρ : G →* (V ≃ₗᵢ[ℝ] V)} (h : IsLarge ρ)
    (a : BurnsideRing G) : ∃ f : GMap G (RepSphere ρ) (RepSphere ρ),
      ∀ H, selfDegree (RepSphere.dim ρ) f H = BurnsideRing.mark H a := by
  classical
  obtain ⟨e, v, hne, he, hv⟩ := h.exists_vectors
  let _ : Fintype (OrbitType G) := Fintype.ofFinite _
  let P := Σ o : OrbitType G, Fin (a.coeff o).natAbs
  let S := Σ p : P, G ⧸ p.1.out
  let _ (p : P) : Fintype (G ⧸ p.1.out) := Fintype.ofFinite _
  -- different radii for the orbits
  obtain ⟨r, hr, hr0⟩ : ∃ r : P → ℝ, Function.Injective r ∧ ∀ p, 0 < r p ∧ r p < 1 := by
    let j := Fintype.equivFin P
    refine ⟨fun p => 1 / ((j p : ℕ) + 2 : ℝ), fun p q hpq => ?_, fun p => ⟨by positivity, ?_⟩⟩
    · have h1 : ((j p : ℕ) + 2 : ℝ) = (j q : ℕ) + 2 := by
        simpa only [one_div, inv_inj] using hpq
      exact j.injective (Fin.ext (by exact_mod_cast add_right_cancel h1))
    · rw [div_lt_one (by positivity)]
      have : (0 : ℝ) ≤ (j p : ℕ) := Nat.cast_nonneg _
      linarith
  let w (p : P) (q : G ⧸ p.1.out) : V := ρ q.out (v p.1.out)
  have hw (p : P) (g : G) : w p (g : G ⧸ p.1.out) = ρ g (v p.1.out) := by
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul p.1.out g
    change ρ ((g : G ⧸ p.1.out)).out _ = _
    rw [hk, map_mul]
    exact congrArg (ρ g) (((hv _).2.2 k.1).mpr k.2)
  let pt (s : S) : V := r s.1 • w s.1 s.2
  have hnorm (s : S) : ‖pt s‖ = r s.1 := by
    rw [norm_smul, (ρ _).norm_map, (hv _).1, mul_one, Real.norm_of_nonneg (hr0 s.1).1.le]
  have hinj : Function.Injective pt := by
    rintro ⟨p, q⟩ ⟨p', q'⟩ hs
    obtain rfl : p = p' :=
      hr ((hnorm ⟨p, q⟩).symm.trans ((congrArg norm hs).trans (hnorm ⟨p', q'⟩)))
    have h1 : w p q = w p q' := smul_right_injective V (hr0 p).1.ne' hs
    refine Sigma.ext rfl (heq_of_eq ?_)
    induction q using QuotientGroup.induction_on with | H g =>
    induction q' using QuotientGroup.induction_on with | H g' =>
    rw [hw, hw] at h1
    refine QuotientGroup.eq.mpr (((hv _).2.2 _).mp ?_)
    rw [map_mul]
    change ρ g⁻¹ (ρ g' _) = _
    rw [← h1]
    change (ρ g⁻¹ * ρ g) _ = _
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  obtain ⟨c, hc, hsep⟩ := PinchData.exists_scale hinj
  let D : PinchData V S :=
    { e := e
      pt := pt
      σ := fun s => if 0 < a.coeff s.1.1 then 1 else -1
      c := c
      norm_e := hne
      inner_pt := fun s => by
        rw [inner_smul_right, ← he s.2.out, (ρ _).inner_map_map, (hv _).2.1, mul_zero]
      norm_pt := fun s => (hnorm s).trans_lt (hr0 s.1).2
      pos := hc
      separated := hsep }
  have hpt (g : G) (s : S) : ρ g (D.pt s) = D.pt (g • s) := by
    obtain ⟨p, q⟩ := s
    induction q using QuotientGroup.induction_on with | H k =>
    change ρ g (r p • w p k) = r p • w p ((g * k : G) : G ⧸ p.1.out)
    rw [map_smul, hw, hw, map_mul]
    rfl
  have hσ (g : G) (s : S) : D.σ (g • s) = D.σ s := rfl
  refine ⟨fieldMap ρ D he hpt hσ, fun H =>
    (selfDegree_fieldMap ρ D he hpt hσ H (h.three_le H)).trans ?_⟩
  rw [BurnsideRing.mark_apply, BurnsideRing.markFun, BurnsideRing.markCoeff_apply,
    Finsupp.sum_fintype _ _ fun o => zero_mul _, Finset.sum_filter]
  refine (Fintype.sum_sigma _).trans ((Fintype.sum_sigma _).trans ?_)
  refine Finset.sum_congr rfl fun o _ => ?_
  have h1 (i : Fin (a.coeff o).natAbs) : ∑ q : G ⧸ (⟨o, i⟩ : P).1.out,
      (if (⟨⟨o, i⟩, q⟩ : S) ∈ fixedPoints H S then ((D.σ ⟨⟨o, i⟩, q⟩ : ℤˣ) : ℤ) else 0) =
      (if 0 < a.coeff o then 1 else -1) * BurnsideRing.markBasis H o := by
    have h3 (q : G ⧸ (⟨o, i⟩ : P).1.out) :
        (⟨⟨o, i⟩, q⟩ : S) ∈ fixedPoints H S ↔ q ∈ fixedPointsSet H (G ⧸ o.out) := by
      exact ⟨fun h k hk => eq_of_heq (Sigma.mk.inj (h ⟨k, hk⟩)).2,
        fun h k => Sigma.ext rfl (heq_of_eq (h k.1 k.2))⟩
    have h4 (q : G ⧸ (⟨o, i⟩ : P).1.out) :
        ((D.σ ⟨⟨o, i⟩, q⟩ : ℤˣ) : ℤ) = if 0 < a.coeff o then 1 else -1 := by
      change (((if 0 < a.coeff o then 1 else -1 : ℤˣ)) : ℤ) = _
      split_ifs <;> rfl
    simp only [h3, h4]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    refine congrArg (fun n : ℕ => (if 0 < a.coeff o then 1 else -1) * (n : ℤ)) ?_
    exact (Nat.subtype_card _ fun q => by simp).symm
  refine (Finset.sum_congr rfl fun i _ => h1 i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  congr 1
  split_ifs with h2
  · rw [mul_one, Int.natAbs_of_nonneg h2.le]
  · rw [Int.ofNat_natAbs_of_nonpos (not_lt.mp h2)]
    ring

end TopComb.HomotopyRep
