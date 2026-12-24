module

public import TopComb.EquivariantHomotopy.TorusRepInfinite.InfiniteComplexes
public import TopComb.EquivariantHomotopy.TorusRepInfinite.TameSpheres

/-!
# Generalized homotopy representations of a torus

Let `T` be a torus. A generalized homotopy representation of `T` satisfies the conditions
II (10.1)(i)–(iii) of T. tom Dieck, *Transformation Groups*: the covering dimension of the fixed
sets is not restricted. Obstruction theory for maps into such a space is available, but not for
maps from it. The equivalences are therefore detected by degrees
(`TopComb.TorusRep.IsTameSphere.exists_inverse`).

* `TopComb.TorusRep.gHomotopyEquivalent_of_generalized`: a homotopy representation and a generalized
  homotopy representation of `T` with the same dimension function are `T`-homotopy equivalent
  (III (5.16), part (i) of the proof);
* `TopComb.TorusRep.exists_stable_linear_of_generalized`: generalized homotopy representations are
  stably linear;
* `TopComb.TorusRep.map_repTypes_bijective`, `TopComb.TorusRep.map_linear_generalized_bijective`:
  `V^∞(T) → Ṽ^∞(T)` and `J(T, 𝔏) → Ṽ^∞(T)` are isomorphisms (III (5.16));
* `TopComb.TorusRep.Dim_generalized_injective`: the dimension homomorphism is injective on
  `Ṽ^∞(T)`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction
open ContinuousMap (HomotopyEquiv)

namespace TopComb.TorusRep

open HomotopySphere HomotopyRep GHType ConeCohomology

section Stationary

variable {T X : Type} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T]
  [TopologicalSpace X] [MulAction T X] {m : ℕ} {χ : Fin m → T →ₜ* Circle}

/-- The stationary set of the join of `X` with the unit sphere of a sum of nontrivial characters is
the one of `X`. -/
def stationaryJoin (hχ : ∀ i, Function.Surjective (χ i)) :
    fixedPoints T X ≃ₜ fixedPoints (⊤ : Subgroup T) (PairJoin X (PolySphere χ)) :=
  have hw (p : fixedPoints (⊤ : Subgroup T) (PairJoin X (PolySphere χ))) : p.1.wt = 1 := by
    by_contra h
    have h1 : HasIndex (fixedPoints (⊤ : Subgroup T) (PolySphere χ)) (2 * count χ ⊤) :=
      hasDimensions_polySphere χ ⊤ isClosed_univ
    rw [count_top hχ] at h1
    exact empty_model.false (h1.some ⟨_, (mem_fixedPoints_join.mp p.2).2
      (lt_of_le_of_ne unitInterval.le_one' h)⟩)
  have h0 (p : fixedPoints (⊤ : Subgroup T) (PairJoin X (PolySphere χ))) : 0 < p.1.wt :=
    (hw p).symm ▸ zero_lt_one
  have hj (x : X) : (joinMap χ X (origin χ, x)).wt = 1 := by
    refine (congrArg unitInterval.symm (Subtype.ext ?_)).trans unitInterval.symm_zero
    change ‖vec (origin χ)‖ = 0
    rw [show vec (origin χ) = 0 from rfl, norm_zero]
  { toFun := fun x => ⟨joinMap χ X (origin χ, x), fun g => pointIncl_fixed (χ := χ) g.1 x⟩
    invFun := fun p => ⟨p.1.fst (h0 p), fun g =>
      (mem_fixedPoints_join.mp p.2).1 (h0 p) ⟨g, trivial⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun p => Subtype.ext (PairJoin.ext ((hj _).trans (hw p).symm) (fun _ _ => rfl)
      fun _ h => (h.ne (hw p)).elim)
    continuous_toFun := by fun_prop
    continuous_invFun :=
      (PairJoin.fst_comp continuous_subtype_val h0).subtype_mk _ }

end Stationary

section Maps

variable {T X A Z : Type} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T]
  [TopologicalSpace X] [MulAction T X] [TopologicalSpace A] [MulAction T A] [TopologicalSpace Z]
  [MulAction T Z] {d dZ : Subgroup T → ℕ} {k m : ℕ} {χ : Fin m → T →ₜ* Circle}

/-- Let `X` be a homotopy representation and `S` the unit sphere of a sum of nontrivial characters
of a torus. Two tame spheres with the same dimension function are `T`-homotopy equivalent if one of
them is `T`-homotopy equivalent to the join `X * S`. -/
theorem gHomotopyEquivalent_of_join (e : T ≃ₜ* (Fin k → Circle))
    (hχ : ∀ i, Function.Surjective (χ i)) (hX : Geometric X d) (hA : IsTameSphere T A dZ)
    (hZ : IsTameSphere T Z dZ) (h : GHomotopyEquivalent T A (PairJoin X (PolySphere χ))) :
    GHomotopyEquivalent T A Z := by
  have := hX.continuous
  have := hZ.continuous
  have := t2Space_of_generalized hX.toGeneralized
  have hd (L : Subgroup T) (hL : IsClosed (L : Set T)) : dZ L = d L + 2 * count χ L :=
    (h.hasDimensions (hX.spheres.join (hasDimensions_polySphere χ))).unique hA.spheres L hL |>.symm
  have hI : HasIndex (fixedPoints T X) (dZ ⊤) := by
    rw [hd ⊤ isClosed_univ, count_top hχ]
    have h1 : fixedPoints T X = fixedPoints (⊤ : Subgroup T) X :=
      Set.ext fun y => ⟨fun h g => h g, fun h g => h ⟨g, trivial⟩⟩
    exact ⟨(Homeomorph.setCongr h1).toHomotopyEquiv.trans (hX.spheres ⊤ isClosed_univ).some⟩
  let a : HomotopyEquiv (fixedPoints T X) (fixedPoints (⊤ : Subgroup T) Z) :=
    hI.some.trans (hZ.spheres ⊤ isClosed_univ).some.symm
  obtain ⟨F, hF⟩ := exists_join_map e hχ hX hZ.spheres hd
    ⟨fun x => (a x).1, continuous_subtype_val.comp a.continuous⟩
    fun g x => (a x).2 ⟨g, trivial⟩
  obtain ⟨φ, ψ, h1, h2⟩ := h
  let φ' : HomotopyEquiv (fixedPoints (⊤ : Subgroup T) A)
      (fixedPoints (⊤ : Subgroup T) (PairJoin X (PolySphere χ))) :=
    ⟨fixedSetMap φ.1 φ.2 ⊤, fixedSetMap ψ.1 ψ.2 ⊤,
      IsGHomotopic.fixed (f := ψ.comp φ) (f' := GMap.id) h1 ⊤,
      IsGHomotopic.fixed (f := φ.comp ψ) (f' := GMap.id) h2 ⊤⟩
  let c := (φ'.trans (stationaryJoin (X := X) hχ).symm.toHomotopyEquiv).trans a
  have hc : c.toFun = fixedPointsMap (F.comp φ).1 (F.comp φ).2 ⊤ := by
    refine ContinuousMap.ext fun x => Subtype.ext ?_
    refine (hF ((stationaryJoin (X := X) hχ).symm (φ' x))).symm.trans (congrArg F.1 ?_)
    exact congrArg Subtype.val ((stationaryJoin (X := X) hχ).apply_symm_apply (φ' x))
  obtain ⟨g, hg⟩ := hA.exists_inverse e hZ (F.comp φ) fun n _ _ a' b' => by
    rw [← hc]
    exact isUnit_coneDegree a' b' c
  exact ⟨F.comp φ, g, hg⟩

/-- **A homotopy representation and a generalized homotopy representation of a torus with the same
dimension function are `T`-homotopy equivalent** (T. tom Dieck, *Transformation Groups*,
III (5.16), part (i) of the proof). -/
theorem gHomotopyEquivalent_of_generalized (e : T ≃ₜ* (Fin k → Circle)) (hX : Geometric X d)
    (hZ : Generalized Z dZ) (h : ∀ L : Subgroup T, IsClosed (L : Set T) → d L = dZ L) :
    GHomotopyEquivalent T X Z := by
  have : T2Space T := e.toHomeomorph.symm.t2Space
  have := hX.continuous
  let χ : Fin 0 → T →ₜ* Circle := fun i => i.elim0
  have : IsEmpty (PolySphere χ) := ⟨fun w => w.2.elim fun i _ => i.elim0⟩
  have hX' : Generalized X dZ := ⟨hX.continuous, hX.bounded, hX.orbitTypes, fun L hL =>
    h L hL ▸ hX.spheres L hL⟩
  exact gHomotopyEquivalent_of_join (χ := χ) e (fun i => i.elim0) hX
    (isTameSphere_of_generalized hX') (isTameSphere_of_generalized hZ)
    (GHomotopyEquivalent.of_homeomorph (PairJoin.emptyRight X _) fun _ _ => rfl).symm

end Maps

section Groups

variable {T : Type} [CommGroup T] [TopologicalSpace T] [CompactSpace T]

/-- The join of a tame sphere with a linear sphere without stationary points has the type of a tame
sphere. -/
theorem exists_isTameSphere_join [IsTopologicalGroup T] [ConnectedSpace T] {Y : Type}
    [TopologicalSpace Y] [MulAction T Y] [ContinuousSMul T Y] {d : Subgroup T → ℕ}
    (hY : IsTameSphere T Y d) {m : ℕ}
    (χ : Fin m → T →ₜ* Circle) (hχ : ∀ i, Function.Surjective (χ i)) :
    ∃ Z : GSpaceCat.{0} T, IsTameSphere T Z (fun L => d L + 2 * count χ L) ∧
      mk (G := T) Z = mk Y + mk (RepSphere (charRep.{0} χ)) := by
  induction m with
  | zero =>
    have : IsEmpty (RepSphere (charRep.{0} χ)) := ⟨fun x => by
      have h := mem_sphere_zero_iff_norm.mp x.2
      rw [Subsingleton.elim x.1 0, norm_zero] at h
      exact zero_ne_one h⟩
    refine ⟨⟨Y⟩, ?_, ?_⟩
    · exact hY
    · rw [mk_of_isEmpty (RepSphere (charRep.{0} χ)), add_zero]
  | succ m ih =>
    obtain ⟨Z, hZ, h⟩ := ih (fun i => χ i.succ) fun i => hχ i.succ
    have h2 (H : Subgroup T) : count (fun _ : Fin 1 => χ 0) H =
        (open Classical in if H ≤ (χ 0).toMonoidHom.ker then 1 else 0) := Fin.sum_univ_one _
    have h1 := hZ.join (χ := fun _ : Fin 1 => χ 0) (hχ 0)
    refine ⟨⟨PairJoin Z (PolySphere fun _ : Fin 1 => χ 0)⟩, ?_, ?_⟩
    · convert h1 using 1
      funext L
      change _ = (d L + 2 * count (fun i => χ i.succ) L) + 2 * count (fun _ : Fin 1 => χ 0) L
      rw [count_succ, h2]
      ring
    · have h3 := mk_eq_add_of_dim (characterCircle.{0} (χ 0)) (charRep.{0} fun i => χ i.succ)
        (charRep.{0} χ) fun H hH => by
          rw [dim_charRep χ hH, dim_charRep _ hH, dim_charRep _ hH, count_succ, mul_add, h2]
      obtain ⟨e, he⟩ := exists_homeomorph_repSphere fun _ : Fin 1 => χ 0
      have h4 : mk (G := T) (PolySphere fun _ : Fin 1 => χ 0) =
          mk (RepSphere (characterCircle.{0} (χ 0))) := mk_eq_mk.mpr (.of_homeomorph e he)
      change mk (PairJoin Z (PolySphere fun _ : Fin 1 => χ 0)) = _
      rw [← mk_add_mk, h4, h3, add_comm (mk (RepSphere (characterCircle.{0} (χ 0)))), ← add_assoc]
      exact congrArg (· + _) h

variable [ConnectedSpace T] (hT : TopologicalGroup.IsFiniteDimRealLieGroup T)

include hT

/-- **Generalized homotopy representations of a torus are stably linear**: after the join with a
linear sphere they are equivalent to a linear sphere (T. tom Dieck, *Transformation Groups*,
III (5.16)). -/
theorem exists_stable_linear_of_generalized {X : GSpaceCat.{0} T} {d : Subgroup T → ℕ}
    (hX : Generalized X d) :
    ∃ a ∈ linearTypes T, ∃ b ∈ linearTypes T, mk (G := T) X + a = b := by
  have := hT.isTopologicalGroup
  obtain ⟨k, ⟨e⟩⟩ := exists_continuousMulEquiv_pi_circle hT
  have : T2Space T := e.toHomeomorph.symm.t2Space
  obtain ⟨m, m', χ, χ', hχ, hχ', h⟩ := exists_characters_of_generalized hT hX
  let S := RepSphere (trivialSphereRep.{0} T (d ⊤))
  have hS : Geometric S (RepSphere.dim (trivialSphereRep T (d ⊤))) :=
    (ordinary_repSphere_of_finite _ hT (finiteComplex_trivialSphere T _)).toGeometric
  obtain ⟨A, hA, hA'⟩ := exists_isTameSphere_join
    (isTameSphere_of_generalized hS.toGeneralized) χ hχ
  obtain ⟨Z, hZ, hZ'⟩ := exists_isTameSphere_join (isTameSphere_of_generalized hX) χ' hχ'
  have hd : (fun L => RepSphere.dim (trivialSphereRep.{0} T (d ⊤)) L + 2 * count χ L) =
      fun L => d ⊤ + 2 * count χ L := funext fun L => by rw [dim_trivialSphereRep]
  have hA₁ : IsTameSphere T A fun L => d L + 2 * count χ' L :=
    ⟨hA.continuous, hA.t2, fun L hL => by
      have h1 := hA.spheres L hL
      rw [congrFun hd L, ← h L hL] at h1
      exact h1, hA.lifts, hA.finite, hA.tame⟩
  obtain ⟨e', he'⟩ := exists_homeomorph_repSphere.{0} χ
  have h1 : GHomotopyEquivalent T A (PairJoin S (PolySphere χ)) := by
    refine mk_eq_mk.mp ?_
    rw [← mk_add_mk, show mk (G := T) (PolySphere χ) = mk (RepSphere (charRep.{0} χ)) from
      mk_eq_mk.mpr (.of_homeomorph e' he')]
    exact hA'
  have h2 := mk_eq_mk.mpr (gHomotopyEquivalent_of_join e hχ hS hA₁ hZ h1)
  refine ⟨_, mk_charRep_mem_linearTypes χ', mk S + mk (RepSphere (charRep.{0} χ)),
    add_mem ⟨_, _, _, inferInstance, trivialSphereRep T (d ⊤), inferInstance, rfl⟩
      (mk_charRep_mem_linearTypes χ), ?_⟩
  exact hZ'.symm.trans (h2.symm.trans hA')

/-- **The dimension function determines the stable type** (T. tom Dieck, *Transformation Groups*,
III (5.16), part (iii) of the proof): generalized homotopy representations of a torus with the same
dimension function are equivalent after the join with a linear sphere. -/
theorem exists_mk_add_eq_of_dimensions {X Y : GSpaceCat.{0} T} {d d' : Subgroup T → ℕ}
    (hX : Generalized X d) (hY : Generalized Y d')
    (h : ∀ L : Subgroup T, IsClosed (L : Set T) → d L = d' L) :
    ∃ a ∈ linearTypes T, mk (G := T) X + a = mk Y + a := by
  have := hT.isTopologicalGroup
  obtain ⟨a, ha, b, hb, h1⟩ := exists_stable_linear_of_generalized hT hX
  obtain ⟨a', ha', b', hb', h2⟩ := exists_stable_linear_of_generalized hT hY
  obtain ⟨V, _, _, _, ρ, hρ, hbV⟩ := add_mem hb ha'
  obtain ⟨W, _, _, _, τ, hτ, hbW⟩ := add_mem hb' ha
  refine ⟨a + a', add_mem ha ha', ?_⟩
  have h3 : mk (G := T) X + (a + a') = b + a' := by rw [← add_assoc, h1]
  have h4 : mk (G := T) Y + (a + a') = b' + a := by rw [add_comm a, ← add_assoc, h2]
  rw [h3, h4, ← hbV, ← hbW]
  refine mk_eq_of_dim ρ τ fun H hH => ?_
  rw [← h3] at hbV
  rw [← h4] at hbW
  obtain ⟨U, hU⟩ := exists_mk (a + a')
  have e1 : GHomotopyEquivalent T (RepSphere ρ) (PairJoin X U) := mk_eq_mk.mp
    (hbV.trans (by rw [← hU]; rfl))
  have e2 : GHomotopyEquivalent T (RepSphere τ) (PairJoin Y U) := mk_eq_mk.mp
    (hbW.trans (by rw [← hU]; rfl))
  obtain ⟨Q, _, _, _, κ, hκ, hQ⟩ := add_mem ha ha'
  have hUd : HasDimensions U (RepSphere.dim κ) :=
    (mk_eq_mk.mp (hU.trans hQ.symm)).hasDimensions (hasDimensions_dim κ)
  have d1 := (hasDimensions_dim ρ).unique (e1.hasDimensions (hX.spheres.join hUd)) H hH
  have d2 := (hasDimensions_dim τ).unique (e2.hasDimensions (hY.spheres.join hUd)) H hH
  rw [d1, d2]
  exact congrArg (· + _) (h H hH)

/-- **The group `Ṽ^∞(T)` of a torus** (T. tom Dieck, *Transformation Groups*, III (5.16)):
`J(T, 𝔏) → Ṽ^∞(T)` is an isomorphism. -/
theorem map_linear_generalized_bijective :
    Function.Bijective (RepGroup.map (((linearTypes_le_finiteRepTypes hT).trans
      (finiteRepTypes_le T)).trans (repTypes_le T))) :=
  have := hT.isTopologicalGroup
  ⟨map_linear_injective _ (generalizedRepTypes_le T),
    map_linear_surjective_of_stable _ fun _ _ h => exists_stable_linear_of_generalized hT h⟩

/-- **`V^∞(T) → Ṽ^∞(T)` is an isomorphism for a torus `T`** (T. tom Dieck, *Transformation Groups*,
III (5.16)). -/
theorem map_repTypes_bijective : Function.Bijective (RepGroup.map (repTypes_le T)) := by
  have h := map_linear_generalized_bijective hT
  rw [← RepGroup.map_comp ((linearTypes_le_finiteRepTypes hT).trans (finiteRepTypes_le T))
    (repTypes_le T)] at h
  exact (Function.Bijective.of_comp_iff _ (map_linear_repTypes_bijective hT)).mp h

/-- **The dimension homomorphism is injective on `Ṽ^∞(T)`** for a torus `T` (T. tom Dieck,
*Transformation Groups*, III (5.16), part (iii) of the proof). -/
theorem Dim_generalized_injective [IsTopologicalGroup T] :
    Function.Injective (Dim (generalizedRepTypes_le T)) := by
  let h := ((linearTypes_le_finiteRepTypes hT).trans (finiteRepTypes_le T)).trans (repTypes_le T)
  have h1 : Function.Injective ((Dim (generalizedRepTypes_le T)).comp (RepGroup.map h)) := by
    rw [Dim_map h (generalizedRepTypes_le T)]
    exact Dim_linear_injective
  exact (Function.Injective.of_comp_iff' _ (map_linear_generalized_bijective hT)).mp h1

end Groups

end TopComb.TorusRep
