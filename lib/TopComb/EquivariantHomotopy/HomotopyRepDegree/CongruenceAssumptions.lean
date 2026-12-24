module

public import TopComb.EquivariantHomotopy.HomotopyRepDegree.CongruenceInduction
public import TopComb.GCW.HopfTheorem.TopDegree
public import TopComb.Cohomology.OpenCodimOne

/-!
# The assumptions for the congruences between degrees

Tom Dieck, *Transformation Groups*, pp. 130–131, states the hypotheses (i)–(vii) of Theorem II(4.19)
on a suspension `X = ΣA` and a pointed `G`-space `Y`. The structure
`TopComb.CongruenceAssumptions` contains them for a finite group `G`.

* `CongruenceAssumptions.restrict`: the hypotheses pass to the subgroups `U` of `G`.
* `CongruenceAssumptions.suspensionHopf`: they imply the assumptions `TopComb.SuspensionHopf` for
  the degree homomorphism II(4.16).
* `TopComb.fixedDegree`: the degree `d(f^H)` for a map `f : X → Y` with `f(X^H) ⊆ Y^H`.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval MulAction

namespace TopComb

open RelGCWComplex (isotropyIn)

/-! ### Degrees on fixed sets -/

section Orientation

variable {U V U' V' : Type} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace U']
  [TopologicalSpace V'] {n : ℕ}

/-- Two generators of the same infinite cyclic group agree up to sign. -/
theorem natAbs_eq_one_of_orientation (o o' : CohomologyOrientation U n) :
    (o o'.generator).natAbs = 1 := by
  have h : o' (o.generator) * o (o'.generator) = 1 := by
    have h1 := congrArg o' (o.eq_smul_generator o'.generator)
    rw [map_zsmul, smul_eq_mul, CohomologyOrientation.generator,
      LinearEquiv.apply_symm_apply] at h1
    rw [mul_comm]
    exact h1.symm
  exact Int.isUnit_iff_natAbs_eq.mp (IsUnit.of_mul_eq_one_right _ h)

/-- The degree of a map changes at most its sign if the orientations are changed. -/
theorem natAbs_mapDegree (oU oU' : CohomologyOrientation U n) (oV oV' : CohomologyOrientation V n)
    (f : C(U, V)) : (mapDegree oU oV f).natAbs = (mapDegree oU' oV' f).natAbs := by
  have h1 : mapDegree oU oV f = oV' oV.generator * (mapDegree oU' oV' f * oU oU'.generator) := by
    refine (congrArg (fun v ↦ oU (integralPullback f n v))
      (oV'.eq_smul_generator oV.generator)).trans ?_
    rw [map_zsmul, mapDegree_spec oU' oV', map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul]
  rw [h1, Int.natAbs_mul, Int.natAbs_mul, natAbs_eq_one_of_orientation,
    natAbs_eq_one_of_orientation, one_mul, mul_one]

/-- If a map factors through maps of oriented spaces, the degree of each factor divides the degree
of the composition. The numbers `n` and `n'` agree. -/
theorem mapDegree_dvd {n' : ℕ} (hn : n = n') (oU : CohomologyOrientation U n)
    (oV : CohomologyOrientation V n) (oU' : CohomologyOrientation U' n')
    (oV' : CohomologyOrientation V' n') (i : C(U, U')) (j : C(V', V)) (f' : C(U', V')) (f : C(U, V))
    (hf : f = j.comp (f'.comp i)) : mapDegree oU' oV' f' ∣ mapDegree oU oV f := by
  subst hn hf
  rw [mapDegree_comp oU oV' oV, mapDegree_comp oU oU' oV']
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

end Orientation

section Degree

variable {G X Y : Type} [Group G] [MulAction G X] [MulAction G Y] [TopologicalSpace X]
  [TopologicalSpace Y] {n : Subgroup G → ℕ}

/-- The map `S → T` given by a map `f : X → Y` with `f(S) ⊆ T`. -/
def restrictMap (f : C(X, Y)) {S : Set X} {T : Set Y} (h : MapsTo f S T) : C(S, T) :=
  ⟨h.restrict, f.continuous.restrict h⟩

omit [Group G] [MulAction G X] [MulAction G Y] in
/-- Isomorphisms of cohomology groups which are compatible with translations only depend on the
underlying sets. -/
theorem exists_compatible_congr {S S' : Set X} {T T' : Set Y} (hS : S = S') (hT : T = T')
    (m : ℕ) (a : G → C(X, X)) (b : G → C(Y, Y)) (N : Set G)
    (h : ∃ φ : integralCohomology T m ≃ₗ[ℤ] integralCohomology S m, ∀ g ∈ N,
      ∀ (h₁ : MapsTo (a g) S S) (h₂ : MapsTo (b g) T T) v,
        φ (integralPullback (restrictMap (b g) h₂) m v) =
          integralPullback (restrictMap (a g) h₁) m (φ v)) :
    ∃ φ : integralCohomology T' m ≃ₗ[ℤ] integralCohomology S' m, ∀ g ∈ N,
      ∀ (h₁ : MapsTo (a g) S' S') (h₂ : MapsTo (b g) T' T') v,
        φ (integralPullback (restrictMap (b g) h₂) m v) =
          integralPullback (restrictMap (a g) h₁) m (φ v) := by
  subst hS hT
  exact h

variable (oX : ∀ H : Subgroup G, CohomologyOrientation (fixedPoints H X) (n H))
  (oY : ∀ H : Subgroup G, CohomologyOrientation (fixedPoints H Y) (n H))

/-- The degree of `X^H → Y^H` for a map `f : X → Y` with `f(X^H) ⊆ Y^H`. -/
def fixedDegree (H : Subgroup G) (f : C(X, Y))
    (h : MapsTo f (fixedPoints H X) (fixedPoints H Y)) : ℤ :=
  mapDegree (oX H) (oY H) (restrictMap f h)

/-- A `U`-map sends `X^H` to `Y^H` for every subgroup `H` of `U`. -/
theorem GMap.mapsTo_fixedPoints {U : Subgroup G} (f : GMap U X Y) {H : Subgroup G} (h : H ≤ U) :
    MapsTo f.1 (fixedPoints H X) (fixedPoints H Y) := fun x hx g ↦ by
  change (g : G) • f.1 x = f.1 x
  exact (f.2 ⟨g, h g.2⟩ x).symm.trans (congrArg f.1 (hx g))

variable (X) in
omit [TopologicalSpace X] in
/-- The fixed set of a subgroup `H` of `U ≤ G` does not change if `H` is viewed as a subgroup of
`G`. -/
theorem fixedPoints_map_subtype (U : Subgroup G) (H : Subgroup U) :
    fixedPoints (H.map U.subtype) X = fixedPoints H X := by
  ext x
  constructor
  · exact fun hx g ↦ hx ⟨g.1, Subgroup.mem_map_of_mem _ g.2⟩
  · rintro hx ⟨_, g, hg, rfl⟩
    exact hx ⟨g, hg⟩

end Degree

/-! ### The hypotheses -/

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] {A : Type} [MulAction G A]
  [TopologicalSpace A] [ContinuousSMul G A] {a₀ : A}

/-- **The hypotheses (i)–(vii)** of tom Dieck, pp. 130–131, for a finite group `G`, a finite
dimensional pointed `G`-complex `A`, the suspension `X = ΣA` and a pointed `G`-space `Y`. The
condition `dim_le` says that `X^H` has dimension at most `n(H)`; the dimension is `n(H)` since
`H^{n(H)}(X^H)` is not zero. -/
structure CongruenceAssumptions (ha : ∀ g : G, g • a₀ = a₀)
    (K : RelGCWComplex.{0, 0} G (univ : Set A) {a₀}) {Y : Type} [TopologicalSpace Y]
    [MulAction G Y] [ContinuousSMul G Y] (y₀ : Y) (n : Subgroup G → ℕ) : Prop where
  dim_le : ∀ H : Subgroup G,
    fixedPoints H (GSuspension ha) ⊆ (GSuspension.complex ha K).skeletonLT (n H + 1)
  connected : ∀ H : Subgroup G, ∀ k < n H, ∀ y : fixedPoints H Y,
    Subsingleton (HomotopyGroup (Fin k) (fixedPoints H Y) y)
  pos : ∀ H, 0 < n H
  cohomology : ∀ H : Subgroup G,
    Nonempty (CohomologyOrientation (fixedPoints H (GSuspension ha)) (n H))
  homotopy_equiv : ∀ (H : Subgroup G) m, n H = m + 1 → ∀ y : fixedPoints H Y,
    Nonempty (HomotopyGroup (Fin (m + 1)) (fixedPoints H Y) y ≃* Multiplicative ℤ)
  behaviour : ∀ H : Subgroup G, ∃ φ : integralCohomology (fixedPoints H Y) (n H) ≃ₗ[ℤ]
      integralCohomology (fixedPoints H (GSuspension ha)) (n H),
    ∀ (w : NormalizerQuotient H) v, φ (integralPullback (translation (fixedPoints H Y) w) (n H) v) =
      integralPullback (translation (fixedPoints H (GSuspension ha)) w) (n H) (φ v)
  dim_above : ∀ H ∈ isotropyTypes G (GSuspension ha),
    fixedAbove H (GSuspension ha) ⊆ (GSuspension.complex ha K).skeletonLT (n H - 1)
  base_fixed : y₀ ∈ fixedPoints G Y
  simplyConnected : SimplyConnectedSpace (fixedPoints G Y)
  exists_isotropy : ∀ H : Subgroup G, ∃ L ∈ isotropyTypes G (GSuspension ha),
    fixedPoints H (GSuspension ha) = fixedPoints L (GSuspension ha)

namespace CongruenceAssumptions

variable {ha : ∀ g : G, g • a₀ = a₀} {K : RelGCWComplex.{0, 0} G (univ : Set A) {a₀}} {Y : Type}
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {y₀ : Y} {n : Subgroup G → ℕ}
  (P : CongruenceAssumptions ha K y₀ n)
include P

/-- The base point lies in all fixed sets. -/
theorem base_mem (H : Subgroup G) : y₀ ∈ fixedPoints H Y := fun g ↦ P.base_fixed g

variable [T2Space A]

/-- If `X^H` has a homotopy type with `Hᵠ(X^H) ≅ ℤ`, `q > 0`, then `q ≤ n(H)`. -/
theorem le_of_orientation {H : Subgroup G} {q : ℕ}
    (o : CohomologyOrientation (fixedPoints H (GSuspension ha)) q) : q ≤ n H := by
  by_contra hq
  have h1 := ((GSuspension.complex ha K).restrict H).isSubcomplex_of_isClosedFamily
    (𝔉 := {⊤}) ⟨fun L hL g ↦ by
      rw [mem_singleton_iff.mp hL]
      exact Subgroup.map_top_of_surjective _ (MulAut.conj g).surjective, fun L hL L' h ↦
      top_le_iff.mp ((mem_singleton_iff.mp hL).symm.le.trans h)⟩
  have he : isotropyIn (X := GSuspension ha) ({⊤} : Set (Subgroup H)) =
      fixedPoints H (GSuspension ha) := by
    ext x
    exact ⟨fun hx g ↦ (mem_singleton_iff.mp hx).ge (Subgroup.mem_top g),
      fun hx ↦ top_le_iff.mp fun g _ ↦ hx g⟩
  rw [he] at h1
  have h2 := RelGCWComplex.IsSubcomplex.isZero_integralCohomology_of_subset h1 (n := n H + 1)
    (q := q) (P.dim_le H) (by omega)
  have h3 := ModuleCat.subsingleton_of_isZero h2
  have h4 := congrArg o (Subsingleton.elim (o.symm 1) 0)
  rw [LinearEquiv.apply_symm_apply, map_zero] at h4
  exact one_ne_zero h4

/-- Homeomorphic fixed sets have the same dimension. -/
theorem dim_eq {H L : Subgroup G}
    (e : fixedPoints H (GSuspension ha) ≃ₜ fixedPoints L (GSuspension ha)) : n H = n L := by
  obtain ⟨o⟩ := P.cohomology H
  obtain ⟨o'⟩ := P.cohomology L
  exact le_antisymm (P.le_of_orientation (o.congr e)) (P.le_of_orientation (o'.congr e.symm))

/-- Equal fixed sets have the same dimension. -/
theorem dim_eq_of_eq {H L : Subgroup G}
    (h : fixedPoints H (GSuspension ha) = fixedPoints L (GSuspension ha)) : n H = n L :=
  P.dim_eq (.setCongr h)

/-- All dimensions `n(H)` are at least two. -/
theorem two_le (H : Subgroup G) : 2 ≤ n H := by
  obtain ⟨L, hL, he⟩ := P.exists_isotropy H
  rw [P.dim_eq_of_eq he]
  have h0 := P.pos L
  by_contra hc
  have h1 : n L = 1 := by omega
  by_cases htop : L = ⊤
  · obtain ⟨i⟩ := P.homotopy_equiv L 0 h1 ⟨y₀, P.base_mem L⟩
    have := P.simplyConnected
    have h2 : fixedPoints G Y = fixedPoints L Y := by
      ext y
      exact ⟨fun hy g ↦ hy g, fun hy g ↦ hy ⟨g, htop ▸ Subgroup.mem_top g⟩⟩
    have : SimplyConnectedSpace (fixedPoints L Y) :=
      (Homeomorph.setCongr h2.symm).toHomotopyEquiv.simplyConnectedSpace
    have := CodimOne.subsingleton_homotopyGroup_of_le_one
      (⟨y₀, P.base_mem L⟩ : fixedPoints L Y) le_rfl
    have h3 := i.symm.injective.subsingleton
    exact absurd (Subsingleton.elim (Multiplicative.ofAdd (1 : ℤ)) (Multiplicative.ofAdd 0))
      (by decide)
  · have h2 := P.dim_above L hL (a := GSuspension.pt ha) ⟨fun g ↦ rfl, fun h ↦ htop (h.symm.trans
      (top_le_iff.mp fun g _ ↦ GSuspension.smul_pt ha g))⟩
    rw [h1, Nat.sub_self, RelGCWComplex.skeletonLT_zero] at h2
    exact h2

/-- The dimensions of the fixed sets of conjugate groups agree. -/
theorem dim_conj (g : G) (H : Subgroup G) : n (mapConjSubgroup g H) = n H :=
  (P.dim_eq (conjHomeomorph (GSuspension ha) g H)).symm

omit [T2Space A] in
/-- All isotropy groups belong to `φ(G, X, Y)`. -/
theorem mem_hopfSupport {H : Subgroup G} (hH : H ∈ isotropyTypes G (GSuspension ha)) :
    H ∈ hopfSupport (GSuspension ha) Y n := by
  refine ⟨hH, ⟨y₀, P.base_mem H⟩, ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, n H = m + 1 := ⟨n H - 1, by have := P.pos H; omega⟩
  obtain ⟨i⟩ := P.homotopy_equiv H m hm ⟨y₀, P.base_mem H⟩
  rw [hm]
  exact i.toEquiv.nontrivial

omit [T2Space A] in
/-- The hypotheses imply II(4.10). -/
theorem hopfAssumptions : HopfAssumptions (GSuspension.complex ha K) Y n where
  dim_le H _ := P.dim_le H
  nonempty H _ := ⟨⟨y₀, P.base_mem H⟩⟩
  connected H _ := P.connected H
  cohomology H _ _ := P.cohomology H
  homotopy_equiv H _ := P.homotopy_equiv H
  behaviour H _ _ := P.behaviour H

/-- The assumptions for the degree homomorphism II(4.16), with given orientations and
representatives of the conjugacy classes of isotropy groups. -/
def suspensionHopf [Finite G]
    (oX : ∀ H : Subgroup G, CohomologyOrientation (fixedPoints H (GSuspension ha)) (n H))
    (oY : ∀ H : Subgroup G, CohomologyOrientation (fixedPoints H Y) (n H)) {R : Set (Subgroup G)}
    (hR : HopfRepresentatives (GSuspension ha) Y n R) : SuspensionHopf ha y₀ K n R where
  assumptions := P.hopfAssumptions
  orientation := ⟨fun H _ _ ↦ oX H, fun H _ _ ↦ oY H⟩
  dim_conj := P.dim_conj
  dim_above H hH := ⟨P.pos H, P.dim_above H hH.1⟩
  dim_ne_one H _ := by have := P.two_le H; omega
  base_fixed := P.base_fixed
  simplyConnected := P.simplyConnected
  representatives := hR

omit [T2Space A] in
/-- The fixed sets of `Y` contain the base point. -/
theorem nonempty_target (H : Subgroup G) :
    Nonempty (CohomologyOrientation (fixedPoints H Y) (n H)) := by
  obtain ⟨o⟩ := P.cohomology H
  obtain ⟨φ, -⟩ := P.behaviour H
  exact ⟨φ.trans o⟩

/-- **Restriction.** The hypotheses for `G` imply the hypotheses for the subgroups `U` of `G`. -/
theorem restrict (U : Subgroup G) : CongruenceAssumptions (G := U) (fun g ↦ ha g) (K.restrict U) y₀
    fun H ↦ n (H.map U.subtype) where
  dim_le H := (fixedPoints_map_subtype (GSuspension ha) U H).symm.subset.trans (P.dim_le _)
  connected H := by
    have h := P.connected (H.map U.subtype)
    rwa [fixedPoints_map_subtype Y U H] at h
  pos H := P.pos _
  cohomology H := by
    have h := P.cohomology (H.map U.subtype)
    rwa [fixedPoints_map_subtype (GSuspension ha) U H] at h
  homotopy_equiv H := by
    have h := P.homotopy_equiv (H.map U.subtype)
    rwa [fixedPoints_map_subtype Y U H] at h
  behaviour H := by
    let L := H.map U.subtype
    obtain ⟨φ, hφ⟩ := P.behaviour L
    let N : Set G := {g | ∃ u : U, (u : G) = g ∧ u ∈ Subgroup.normalizer (H : Set U)}
    have hN (u : U) (hu : u ∈ Subgroup.normalizer (H : Set U)) :
        (u : G) ∈ Subgroup.normalizer (L : Set G) := by
      rw [Subgroup.mem_normalizer_iff] at hu ⊢
      intro g
      constructor
      · rintro ⟨h, hh, rfl⟩
        exact ⟨u * h * u⁻¹, (hu h).mp hh, rfl⟩
      · rintro ⟨h, hh, he⟩
        refine ⟨u⁻¹ * h * u, (hu _).mpr (by simpa [mul_assoc] using hh), ?_⟩
        change (u : G)⁻¹ * h * u = g
        rw [show (h : G) = u * g * (u : G)⁻¹ from he]
        group
    obtain ⟨ψ, hψ⟩ := exists_compatible_congr (fixedPoints_map_subtype (GSuspension ha) U H)
      (fixedPoints_map_subtype Y U H) (n L) (translation (GSuspension ha)) (translation Y) N
      ⟨φ, by
        rintro _ ⟨u, rfl, hu⟩ h₁ h₂ v
        exact hφ (QuotientGroup.mk ⟨u, hN u hu⟩) v⟩
    refine ⟨ψ, fun w v ↦ ?_⟩
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective w
    exact hψ u ⟨u, rfl, u.2⟩
      (fun x hx ↦ (translation (fixedPoints H (GSuspension (G := U) fun g ↦ ha g))
        (QuotientGroup.mk u : NormalizerQuotient H) ⟨x, hx⟩).2)
      (fun y hy ↦ (translation (fixedPoints H Y)
        (QuotientGroup.mk u : NormalizerQuotient H) ⟨y, hy⟩).2) v
  dim_above H hH := by
    obtain ⟨x₀, hx₀⟩ := hH
    obtain ⟨M, hM, he⟩ := P.exists_isotropy (H.map U.subtype)
    have hf := fixedPoints_map_subtype (GSuspension ha) U H
    rw [P.dim_eq_of_eq he]
    refine fun x hx ↦ P.dim_above M hM ⟨he.subset (hf.symm.subset hx.1), fun h ↦ hx.2 ?_⟩
    refine le_antisymm (fun u hu ↦ ?_) fun u hu ↦ hx.1 ⟨u, hu⟩
    have h1 : (u : G) ∈ M := h.le (mem_stabilizer_iff.mpr hu)
    have h2 : x₀ ∈ fixedPoints M (GSuspension ha) := he.subset (hf.symm.subset fun g ↦ hx₀.ge g.2)
    exact hx₀.le (h2 ⟨u, h1⟩)
  base_fixed g := P.base_fixed g
  simplyConnected := by
    let L := (⊤ : Subgroup U).map U.subtype
    have h2 := P.two_le L
    have hc := P.connected L
    have hf : fixedPoints L Y = fixedPoints U Y := by
      rw [fixedPoints_map_subtype Y U ⊤]
      ext y
      exact ⟨fun hy g ↦ hy ⟨g, trivial⟩, fun hy g ↦ hy g⟩
    rw [hf] at hc
    exact TopologicalSpace.isNConnected_one_iff_simplyConnectedSpace.mp
      ((TopologicalSpace.isNConnected_def 1 _).mpr ⟨⟨⟨y₀, fun g ↦ P.base_fixed g⟩⟩,
        fun k hk y ↦ hc k (by omega) y⟩)
  exists_isotropy H := by
    obtain ⟨_, ⟨x, rfl⟩, he⟩ := P.exists_isotropy (H.map U.subtype)
    rw [fixedPoints_map_subtype (GSuspension ha) U H] at he
    refine ⟨stabilizer U x, ⟨x, rfl⟩, Subset.antisymm ?_ ?_⟩
    · intro y hy
      have h1 := he.subset hy
      exact fun g : stabilizer U x ↦ h1 ⟨((g : U) : G), g.2⟩
    · intro y hy
      have hx : x ∈ fixedPoints H (GSuspension ha) := he.symm.subset fun g ↦ g.2
      exact fun g : H ↦ hy ⟨(g : U), hx g⟩

end CongruenceAssumptions

end TopComb
