module

public import TopComb.EquivariantHomotopy.StableStemSplitting.OrbitClass

/-!
# Classes of orbits and change of groups

The class `τ_S ∈ ω₀ᴳ(S⁰; S⁺)` of an orbit `S = G/H` (`TopComb.StableClasses.orbitUnit`) is
compatible with the following changes of groups.

* Let `φ : K → W` be surjective. The inflation of the class of an orbit `S` of `W` is the class of
  the orbit `S` of `K` (`TopComb.StableClasses.map_infl_orbitUnit`).
* Let `H ≤ N ≤ G`. The map `w : ω₀ᴺ(S⁰; (N/H)⁺) → ω₀ᴳ(S⁰; G₊ ∧_N (N/H)⁺)` of T. tom Dieck,
  *Transformation Groups*, de Gruyter, 1987, (6.13), sends the class of `N/H` to the class of
  `G/H = G ×_N (N/H)` (`TopComb.StableClasses.wirthmuller_orbitUnit`).

Both statements are proved by a comparison of the images in `ω₀ᴴ(S⁰; S⁰)`. They replace the
homotopies of transfer maps in the proof of loc. cit., (8.5), p. 157–158.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb

universe u

attribute [local instance] continuousConstSMul_of_discreteSpace

/-! ### Inflation -/

section Inflation

variable {K W : Type*} [Group K] [Group W] {φ : K →* W}

/-- The identity `S⁰ → S⁰` as a map of `K`-spaces, where `K` acts on the target through `φ`. -/
def ZeroSphere.toInfl (φ : K →* W) : PointedEquivariantMap K ZeroSphere.{u}
    (Inflated φ ZeroSphere.{u}) (Sum.inr ()) (Inflated.of φ (Sum.inr ())) :=
  ⟨⟨.id _, fun k t ↦ (ZeroSphere.smul_eq k t).trans (ZeroSphere.smul_eq (φ k) t).symm⟩, rfl⟩

/-- The inverse of `ZeroSphere.toInfl`. -/
def ZeroSphere.ofInfl (φ : K →* W) : PointedEquivariantMap K (Inflated φ ZeroSphere.{u})
    ZeroSphere.{u} (Inflated.of φ (Sum.inr ())) (Sum.inr ()) :=
  ⟨⟨.id _, fun k (t : ZeroSphere.{u}) ↦
    (ZeroSphere.smul_eq (φ k) t).trans (ZeroSphere.smul_eq k t).symm⟩, rfl⟩

/-- The identity `E⁺ → E⁺`, for the `K`-space given by a `W`-space `E`. -/
def AddBasepoint.ofInfl (φ : K →* W) (E : Type*) [TopologicalSpace E] [MulAction W E] :
    PointedEquivariantMap K (Inflated φ (AddBasepoint E)) (AddBasepoint (Inflated φ E))
      (Inflated.of φ (Sum.inr ())) (Sum.inr ()) :=
  ⟨⟨(ContinuousMap.id (E ⊕ Unit) : C(E ⊕ Unit, E ⊕ Unit)), fun k (t : AddBasepoint E) ↦ by
    rcases t with t | t <;> rfl⟩, rfl⟩

/-- Inflation preserves the class of the identity of `S⁰`. -/
theorem StableClasses.map_infl_id (φ : K →* W) :
    (StableClasses.map (ZeroSphere.toInfl.{u} φ) (ZeroSphere.ofInfl.{u} φ) (infl φ
      (classOfMap (ZeroSphere.fix.{u} W) (ZeroSphere.fix.{u} W) (.id W _))) :
        StableClasses (ZeroSphere.fix.{u} K) (ZeroSphere.fix.{u} K)) =
          classOfMap (ZeroSphere.fix.{u} K) (ZeroSphere.fix.{u} K) (.id K _) := by
  rw [infl_classOfMap, map_classOfMap]
  rfl

variable {S : Type*} [MulAction W S] {H : Subgroup W} {s : S}

/-- If `φ : K → W` is surjective, then an orbit of `W` is an orbit of `K`. -/
theorem IsOrbitPoint.infl (hs : IsOrbitPoint H s) (hφ : Function.Surjective φ) :
    IsOrbitPoint (H.comap φ) (Inflated.of φ s) where
  smul_eq_iff k := hs.smul_eq_iff (φ k)
  exists_smul_eq t := by
    obtain ⟨w, hw⟩ := hs.exists_smul_eq t
    obtain ⟨k, rfl⟩ := hφ w
    exact ⟨k, hw⟩

variable [TopologicalSpace S] [DiscreteTopology S]

/-- An inflated discrete space is discrete. -/
instance {Q : Type*} [TopologicalSpace Q] [DiscreteTopology Q] :
    DiscreteTopology (Inflated φ Q) :=
  inferInstanceAs (DiscreteTopology Q)

variable [Finite K] [TopologicalSpace K] [DiscreteTopology K] [Finite W] [TopologicalSpace W]
  [DiscreteTopology W]

/-- **The inflation of the class of an orbit** `S` of `W` along a surjective homomorphism
`φ : K → W` is the class of the orbit `S` of `K`. -/
theorem StableClasses.map_infl_orbitUnit (hs : IsOrbitPoint H s) (hφ : Function.Surjective φ) :
    (StableClasses.map (ZeroSphere.toInfl.{u} φ) (AddBasepoint.ofInfl φ S) (infl φ (orbitUnit hs)) :
      StableClasses (ZeroSphere.fix.{u} K) AddBasepoint.smul_base) =
        orbitUnit (hs.infl hφ) := by
  refine eq_orbitUnit _ ?_
  have h : ∀ k ∈ H.comap φ, φ k ∈ H := fun _ hk ↦ hk
  rw [orbitProjectionHom_apply, res_map, map_map]
  refine (map_res_infl h _ _ (ZeroSphere.toInfl (restrictHom h)) ((ZeroSphere.ofInfl _).comp
    ((orbitPointProjection hs.smul_eq).infl (restrictHom h))) (fun _ ↦ rfl) (fun t ↦ ?_) _).trans ?_
  · rcases t with t | t <;> rfl
  have h1 := infl_map (φ := restrictHom h) (hx₀' := resFix H (ZeroSphere.fix.{u} W))
    (hy₀' := resFix H (ZeroSphere.fix.{u} W)) (.id H _) (orbitPointProjection hs.smul_eq)
      (res H (orbitUnit hs))
  rw [← orbitProjectionHom_apply, orbitProjectionHom_orbitUnit] at h1
  refine Eq.trans ?_ (map_infl_id (restrictHom h))
  refine Eq.trans ?_ (congrArg (StableClasses.map _ _) h1.symm)
  rw [map_map]
  rfl

end Inflation

/-! ### Subgroups -/

section Subgroups

variable {G : Type*} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {N H : Subgroup G} {S S' : Type*} [MulAction G S] [TopologicalSpace S] [DiscreteTopology S]
  [MulAction N S'] [TopologicalSpace S'] [DiscreteTopology S'] {s : S} {s' : S'}

/-- **The map** `w` **sends the class of the orbit** `N/H` **to the class of the orbit** `G/H`:
here `S` is an orbit of `G` and `S'` is an orbit of `N` with points `s` and `s'` of isotropy group
`H ≤ N`, and `θ : S⁺ → G₊ ∧_N S'⁺` is the map with `θ(s) = [1, s']`. -/
theorem StableClasses.wirthmuller_orbitUnit (hHN : H ≤ N) (hs : IsOrbitPoint H s)
    (hs' : IsOrbitPoint (H.subgroupOf N) s')
    (θ : PointedEquivariantMap G (AddBasepoint S)
      (PointedInduced (H := N) (Sum.inr () : AddBasepoint S')) (Sum.inr ()) PointedInduced.base)
    (hθ : θ.1 (Sum.inl s) = PointedInduced.mk 1 (Sum.inl s')) :
    wirthmuller N (hx₀ := ZeroSphere.fix.{u} G) (orbitUnit hs') =
      StableClasses.map (.id G _) θ (orbitUnit hs) := by
  refine (projectedEquiv (H := N) (hx₀ := ZeroSphere.fix.{u} G)
    (hy₀ := AddBasepoint.smul_base (G := N) (Z := S'))).injective ?_
  rw [projectedEquiv_wirthmuller, projectedEquiv_apply, res_map, map_map]
  refine (eq_orbitUnit hs' ?_).symm
  have h : ∀ k ∈ H.subgroupOf N, (k : G) ∈ H := fun _ hk ↦ hk
  rw [orbitProjectionHom_apply, res_map, map_map]
  refine (map_res_res h _ _ (ZeroSphere.toInfl (inclusionHom h)) ((ZeroSphere.ofInfl _).comp
    ((orbitPointProjection hs.smul_eq).infl (inclusionHom h))) (fun _ ↦ rfl) (fun t ↦ ?_) _).trans
      ?_
  · change (orbitPointProjection hs.smul_eq).1 t = (orbitPointProjection hs'.smul_eq).1
      ((inducedProjection (H := N) (AddBasepoint.smul_base (G := N) (Z := S'))).1 (θ.1 t))
    rcases t with t | t
    · obtain ⟨g, rfl⟩ := hs.exists_smul_eq t
      have h1 : θ.1 (Sum.inl (g • s)) = PointedInduced.mk g (Sum.inl s') := by
        refine (θ.1.map_smul g (Sum.inl s)).trans ((congrArg (g • ·) hθ).trans ?_)
        exact (PointedInduced.smul_mk g 1 _).trans (by rw [mul_one])
      rw [h1]
      by_cases hg : g ∈ N
      · have h2 : (inducedProjection (H := N) (AddBasepoint.smul_base (G := N) (Z := S'))).1
            (PointedInduced.mk g (Sum.inl s')) = Sum.inl ((⟨g, hg⟩ : N) • s') :=
          inducedProjection_mk_of_mem _ ⟨g, hg⟩ _
        rw [h2]
        by_cases hgH : g ∈ H
        · rw [hs.smul_eq g hgH, hs'.smul_eq ⟨g, hg⟩ hgH, orbitPointProjection_self,
            orbitPointProjection_self]
        · rw [orbitPointProjection_of_ne _ fun h3 ↦ hgH ((hs.smul_eq_iff g).1 h3),
            orbitPointProjection_of_ne _ fun h3 ↦ hgH ((hs'.smul_eq_iff _).1 h3)]
      · rw [inducedProjection_mk_of_notMem _ hg, orbitPointProjection_of_ne _ fun h3 ↦
          hg (hHN ((hs.smul_eq_iff g).1 h3))]
        rfl
    · exact Eq.symm (congrArg _ ((congrArg _ θ.2).trans (inducedProjection _).2))
  have h1 := infl_map (φ := inclusionHom h) (hx₀' := resFix H (ZeroSphere.fix.{u} G))
    (hy₀' := resFix H (ZeroSphere.fix.{u} G)) (.id H _) (orbitPointProjection hs.smul_eq)
      (res H (orbitUnit hs))
  rw [← orbitProjectionHom_apply, orbitProjectionHom_orbitUnit] at h1
  refine Eq.trans ?_ (map_infl_id (inclusionHom h))
  refine Eq.trans ?_ (congrArg (StableClasses.map _ _) h1.symm)
  rw [map_map]
  rfl

end Subgroups

end TopComb
