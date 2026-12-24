module

public import TopComb.EquivariantHomotopy.HomotopyRepDegree.CongruenceAssumptions
public import TopComb.EquivariantHomotopy.HomotopyRepDegree.TriangularCongruences
public import TopComb.GCW.HopfTheorem.Conjugation

/-!
# The congruences between the degrees `d(f^H)`

Let `X = ΣA` and `Y` satisfy the hypotheses (i)–(vii) of tom Dieck, *Transformation Groups*,
pp. 130–131, for a finite group `G`. Theorem II(4.19): the image of the degree homomorphism
`φ : [X, Y]⁰_G → ∏_{(H)} ℤ` is described by congruences modulo `|WH|`, one for each conjugacy class
of isotropy groups, and it has a triangular basis.

* `TopComb.CongruenceAssumptions.degreeSystem`: the degree functions of the `U`-maps `X → Y`, for
  all subgroups `U` of `G`, form a `TopComb.DegreeSystem`.
* `TopComb.CongruenceAssumptions.exists_triangularSystem`: the elements `e(H)` of II(4.19)(ii).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction

namespace TopComb

section Representatives

variable {G : Type} [Group G] {X Y : Type} [MulAction G X] [MulAction G Y] [TopologicalSpace Y]
  {n : Subgroup G → ℕ}

/-- Every group in `φ(G, X, Y)` belongs to a set of representatives of the conjugacy classes. -/
theorem exists_hopfRepresentatives_mem {H : Subgroup G} (hH : H ∈ hopfSupport X Y n) :
    ∃ R, HopfRepresentatives X Y n R ∧ H ∈ R := by
  obtain ⟨R, hR⟩ := exists_hopfRepresentatives X Y n
  refine ⟨{L | L = H ∨ L ∈ R ∧ ∀ g : G, mapConjSubgroup g H ≠ L}, ⟨?_, fun L hL ↦ ?_, ?_⟩, .inl rfl⟩
  · rintro L (rfl | ⟨hL, -⟩)
    · exact hH
    · exact hR.subset hL
  · obtain ⟨g, hg⟩ := hR.exists_conj L hL
    by_cases hc : ∃ k : G, mapConjSubgroup k H = mapConjSubgroup g L
    · obtain ⟨k, hk⟩ := hc
      refine ⟨k⁻¹ * g, .inl ?_⟩
      rw [mapConjSubgroup_mul, ← hk, mapConjSubgroup_inv_mapConjSubgroup]
    · exact ⟨g, .inr ⟨hg, not_exists.mp hc⟩⟩
  · rintro L (rfl | ⟨hL, hL'⟩) g (h | ⟨h, h'⟩)
    · exact h
    · exact absurd rfl (h' g)
    · refine absurd ?_ (hL' g⁻¹)
      rw [← h, mapConjSubgroup_inv_mapConjSubgroup]
    · exact hR.eq_of_conj L hL g h

end Representatives

namespace CongruenceAssumptions

section Degree

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] {A : Type} [MulAction G A]
  [TopologicalSpace A] [ContinuousSMul G A] {a₀ : A}
  {ha : ∀ g : G, g • a₀ = a₀} {K : RelGCWComplex.{0, 0} G (univ : Set A) {a₀}} {Y : Type}
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {y₀ : Y} {n : Subgroup G → ℕ}
  (P : CongruenceAssumptions ha K y₀ n)
  (oX : ∀ H : Subgroup G, CohomologyOrientation (fixedPoints H (GSuspension ha)) (n H))
  (oY : ∀ H : Subgroup G, CohomologyOrientation (fixedPoints H Y) (n H))

/-- The degree `d(f^H)` of a `G`-map. -/
def deg (H : Subgroup G) (f : GMap G (GSuspension ha) Y) : ℤ := mapDegree (oX H) (oY H) (f.fixed H)

include P

/-- The sum of two degree functions is a degree function. -/
theorem exists_add [LocallyCompactSpace G] (f f' : GMap G (GSuspension ha) Y) :
    ∃ f'', ∀ H, deg oX oY H f'' = deg oX oY H f + deg oX oY H f' := by
  have := P.simplyConnected
  have hc := GSuspension.isGCofibration ha K
  obtain ⟨f₁, h₁⟩ := exists_pointed_of_isGCofibration hc P.base_fixed f
  obtain ⟨f₂, h₂⟩ := exists_pointed_of_isGCofibration hc P.base_fixed f'
  refine ⟨(GSuspension.add ha f₁ f₂).toGMap, fun H ↦ ?_⟩
  refine (GSuspension.mapDegree_add ha hc (P.pos H) P.base_fixed (oX H) (oY H) f₁ f₂).trans ?_
  exact congrArg₂ _ (IsGHomotopic.mapDegree_fixed_eq (f := f) (f' := f₁.toGMap) h₁ H _ _).symm
    (IsGHomotopic.mapDegree_fixed_eq (f := f') (f' := f₂.toGMap) h₂ H _ _).symm

/-- The negative of a degree function is a degree function. -/
theorem exists_neg [LocallyCompactSpace G] (f : GMap G (GSuspension ha) Y) :
    ∃ f', ∀ H, deg oX oY H f' = -deg oX oY H f := by
  have := P.simplyConnected
  have hc := GSuspension.isGCofibration ha K
  obtain ⟨f₁, h₁⟩ := exists_pointed_of_isGCofibration hc P.base_fixed f
  refine ⟨(GSuspension.neg ha f₁).toGMap, fun H ↦ ?_⟩
  refine (GSuspension.mapDegree_neg ha hc (P.pos H) P.base_fixed (oX H) (oY H) f₁).trans ?_
  exact congrArg _ (IsGHomotopic.mapDegree_fixed_eq (f := f) (f' := f₁.toGMap) h₁ H _ _).symm

/-- The zero function is a degree function. -/
theorem exists_zero : ∃ f : GMap G (GSuspension ha) Y, ∀ H, deg oX oY H f = 0 :=
  ⟨(GSuspension.zero ha P.base_fixed).toGMap, fun H ↦
    GSuspension.mapDegree_zero ha (P.pos H) P.base_fixed (oX H) (oY H)⟩

variable [T2Space A]

/-- The degrees on conjugate fixed sets agree up to sign. -/
theorem natAbs_deg_conj (g : G) (H : Subgroup G) (f : GMap G (GSuspension ha) Y) :
    (deg oX oY (mapConjSubgroup g H) f).natAbs = (deg oX oY H f).natAbs := by
  obtain ⟨oX', oY', h⟩ := HopfOrientation.exists_transport (X := GSuspension ha) (Y := Y) g rfl
    (P.dim_conj g H).symm (oX H) (oY H)
  exact (natAbs_mapDegree _ oX' _ oY' _).trans (congrArg _ (h f))

/-- The degree on `X^H` is divisible by the degree on `X^M` for an isotropy group `M ≥ H`. -/
theorem exists_isotropy_dvd (H : Subgroup G) : ∃ M ∈ isotropyTypes G (GSuspension ha), H ≤ M ∧
    ∀ f, deg oX oY M f ∣ deg oX oY H f := by
  obtain ⟨M, hM, he⟩ := P.exists_isotropy H
  obtain ⟨x, hx⟩ := hM
  have hHM : H ≤ M := fun g hg ↦ hx.le
    (he.symm.subset (fun g ↦ hx.ge g.2 : x ∈ fixedPoints M (GSuspension ha)) ⟨g, hg⟩)
  refine ⟨M, ⟨x, hx⟩, hHM, fun f ↦ ?_⟩
  exact mapDegree_dvd (P.dim_eq_of_eq he) (oX H) (oY H) (oX M) (oY M)
    ⟨fun x ↦ ⟨x, he.subset x.2⟩, by fun_prop⟩ ⟨fun y ↦ ⟨y, fun g ↦ y.2 ⟨g, hHM g.2⟩⟩, by fun_prop⟩
    (f.fixed M) (f.fixed H) rfl

variable [Finite G]

omit [TopologicalSpace A] [T2Space A] [TopologicalSpace G] [DiscreteTopology G]
  [ContinuousSMul G A] [Finite G] P in
/-- Conjugates of isotropy groups are isotropy groups. -/
theorem mem_isotropyTypes_conj {H : Subgroup G} (hH : H ∈ isotropyTypes G (GSuspension ha))
    (g : G) : mapConjSubgroup g H ∈ isotropyTypes G (GSuspension ha) := by
  obtain ⟨x, rfl⟩ := hH
  exact ⟨g • x, stabilizer_smul_eq_stabilizer_map_conj g x⟩

/-- If the degrees of `f` vanish at the isotropy groups larger than `H`, then `d(f^H)` is divisible
by `|WH|`. -/
theorem card_dvd_deg {H : Subgroup G} (hH : H ∈ isotropyTypes G (GSuspension ha))
    (f : GMap G (GSuspension ha) Y)
    (hf : ∀ L ∈ isotropyTypes G (GSuspension ha), H < L → deg oX oY L f = 0) :
    (Nat.card (NormalizerQuotient H) : ℤ) ∣ deg oX oY H f := by
  obtain ⟨R, hR, hHR⟩ := exists_hopfRepresentatives_mem (X := GSuspension ha) (Y := Y)
    (P.mem_hopfSupport hH)
  refine (P.suspensionHopf oX oY hR).dvd_degreeVector f ⟨H, hHR⟩ ?_
  rintro ⟨L, hL⟩ hLH ⟨g, hg⟩
  change deg oX oY L f = 0
  have hlt : mapConjSubgroup g H < L := lt_of_le_of_ne hg fun h ↦
    hLH (Subtype.ext (h.symm.trans (hR.eq_of_conj H hHR g (h ▸ hL))))
  have h1 := mapConjSubgroup_lt g⁻¹ hlt
  rw [mapConjSubgroup_inv_mapConjSubgroup] at h1
  have h2 := hf _ (mem_isotropyTypes_conj (hR.subset hL).1 g⁻¹) h1
  have h3 := P.natAbs_deg_conj oX oY g⁻¹ L f
  rw [h2] at h3
  exact Int.natAbs_eq_zero.mp h3.symm

/-- There is a `G`-map with degree `|WH|` on `X^H` and degree zero on `X^L` for the isotropy groups
`L` which are not subconjugate to `H`. -/
theorem exists_deg_eq {H : Subgroup G} (hH : H ∈ isotropyTypes G (GSuspension ha)) :
    ∃ f : GMap G (GSuspension ha) Y, deg oX oY H f = Nat.card (NormalizerQuotient H) ∧
      ∀ L ∈ isotropyTypes G (GSuspension ha), (¬ ∃ g : G, mapConjSubgroup g L ≤ H) →
        deg oX oY L f = 0 := by
  obtain ⟨R, hR, hHR⟩ := exists_hopfRepresentatives_mem (X := GSuspension ha) (Y := Y)
    (P.mem_hopfSupport hH)
  obtain ⟨f, h1, h2⟩ := (P.suspensionHopf oX oY hR).exists_degreeVector_eq ⟨H, hHR⟩
  refine ⟨f.toGMap, h1, fun L hL hLH ↦ ?_⟩
  obtain ⟨g, hg⟩ := hR.exists_conj L (P.mem_hopfSupport hL)
  have h3 : deg oX oY (mapConjSubgroup g L) f.toGMap = 0 := h2 ⟨_, hg⟩ fun ⟨k, hk⟩ ↦
    hLH ⟨k * g, by rwa [mapConjSubgroup_mul]⟩
  have h4 := P.natAbs_deg_conj oX oY g L f.toGMap
  rw [h3] at h4
  exact Int.natAbs_eq_zero.mp h4.symm

end Degree

section System

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] {A : Type} [MulAction G A]
  [TopologicalSpace A] [ContinuousSMul G A] {a₀ : A}
  {ha : ∀ g : G, g • a₀ = a₀} {K : RelGCWComplex.{0, 0} G (univ : Set A) {a₀}} {Y : Type}
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {y₀ : Y} {n : Subgroup G → ℕ}
  (P : CongruenceAssumptions ha K y₀ n)
  (oX : ∀ H : Subgroup G, CohomologyOrientation (fixedPoints H (GSuspension ha)) (n H))
  (oY : ∀ H : Subgroup G, CohomologyOrientation (fixedPoints H Y) (n H))

/-- The orientations of the fixed sets of the subgroups of `U ≤ G`. -/
def restrictOrientation {Z : Type} [TopologicalSpace Z] [MulAction G Z]
    (o : ∀ H : Subgroup G, CohomologyOrientation (fixedPoints H Z) (n H)) (U : Subgroup G)
    (H : Subgroup U) : CohomologyOrientation (fixedPoints H Z) (n (H.map U.subtype)) :=
  (o (H.map U.subtype)).congr (.setCongr (fixedPoints_map_subtype Z U H))

/-- The degree `d(f^H)` of a `U`-map `f` for a subgroup `H` of `U ≤ G`. -/
def subDeg (U : Subgroup G) (H : Subgroup U) (f : GMap U (GSuspension ha) Y) : ℤ :=
  deg (ha := fun g : U ↦ ha g) (restrictOrientation oX U) (restrictOrientation oY U) H f

omit [TopologicalSpace G] [DiscreteTopology G] [ContinuousSMul G A] [ContinuousSMul G Y] in
/-- The degree of a `U`-map at a subgroup of `U`, written for the subgroup of `G`. -/
theorem subDeg_eq (U : Subgroup G) (f : GMap U (GSuspension ha) Y) (H : Subgroup U)
    {L : Subgroup G} (hL : L = H.map U.subtype)
    (h : MapsTo f.1 (fixedPoints L (GSuspension ha)) (fixedPoints L Y)) :
    subDeg oX oY U H f = fixedDegree oX oY L f.1 h := by
  subst hL
  exact mapDegree_congr _ _ _ _ _ _ fun x ↦ rfl

/-- The isotropy groups of the points of `ΣA` for the action of `U ≤ G`. -/
def isotropyOf (ha : ∀ g : G, g • a₀ = a₀) (U : Subgroup G) : Set (Subgroup G) :=
  {L | ∃ x : GSuspension ha, L = U ⊓ stabilizer G x}

omit [TopologicalSpace A] [TopologicalSpace G] [DiscreteTopology G] [ContinuousSMul G A] in
/-- A subgroup `H` of `U` belongs to `isotropyOf ha U` if and only if it is an isotropy group of the
`U`-space `ΣA`. -/
theorem mem_isotropyOf_iff {U : Subgroup G} {H : Subgroup U} :
    H.map U.subtype ∈ isotropyOf ha U ↔ H ∈ isotropyTypes U (GSuspension ha) := by
  have h1 (x : GSuspension ha) : U ⊓ stabilizer G x = (stabilizer U x).map U.subtype := by
    ext g
    constructor
    · exact fun hg ↦ ⟨⟨g, hg.1⟩, hg.2, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.2, hu⟩
  constructor
  · rintro ⟨x, hx⟩
    rw [h1] at hx
    exact ⟨x, (Subgroup.map_injective U.subtype_injective hx).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, (h1 x).symm⟩

variable [T2Space A]

/-- The degree functions of the `U`-maps `X → Y`, for a subgroup `U` of `G`, as functions on the
subgroups of `G`; only the values at the subgroups of `U` are specified. -/
def degreeFunctions (U : Subgroup G) : AddSubgroup (Subgroup G → ℤ) where
  carrier := {z | ∃ f : GMap U (GSuspension ha) Y, ∀ H : Subgroup U, z (H.map U.subtype) =
    subDeg oX oY U H f}
  zero_mem' := by
    obtain ⟨f, hf⟩ := (P.restrict U).exists_zero (restrictOrientation oX U)
      (restrictOrientation oY U)
    exact ⟨f, fun H ↦ (hf H).symm⟩
  add_mem' := by
    rintro z z' ⟨f, hf⟩ ⟨f', hf'⟩
    obtain ⟨g, hg⟩ := (P.restrict U).exists_add (restrictOrientation oX U)
      (restrictOrientation oY U) f f'
    exact ⟨g, fun H ↦ (congrArg₂ _ (hf H) (hf' H)).trans (hg H).symm⟩
  neg_mem' := by
    rintro z ⟨f, hf⟩
    obtain ⟨g, hg⟩ := (P.restrict U).exists_neg (restrictOrientation oX U)
      (restrictOrientation oY U) f
    exact ⟨g, fun H ↦ (congrArg _ (hf H)).trans (hg H).symm⟩

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- The order of the group `N_U(H)/H` for a subgroup `H` of `U ≤ G`. -/
theorem card_normalizerQuotient (U : Subgroup G) (H : Subgroup U) :
    Nat.card (NormalizerQuotient H) = weylCard U (H.map U.subtype) := by
  have h1 : U ⊓ Subgroup.normalizer ((H.map U.subtype : Subgroup G) : Set G) =
      (Subgroup.normalizer (H : Set U)).map U.subtype := by
    ext g
    constructor
    · rintro ⟨hg, hn⟩
      refine ⟨⟨g, hg⟩, ?_, rfl⟩
      refine Subgroup.mem_normalizer_iff.mpr fun u ↦ ?_
      have h2 := Subgroup.mem_normalizer_iff.mp hn u
      have h3 (v : U) : (v : G) ∈ H.map U.subtype ↔ v ∈ H :=
        Subgroup.mem_map_iff_mem U.subtype_injective
      rw [h3] at h2
      exact h2.trans (h3 (⟨g, hg⟩ * u * ⟨g, hg⟩⁻¹))
    · rintro ⟨u, hu, rfl⟩
      refine ⟨u.2, Subgroup.mem_normalizer_iff.mpr fun g ↦ ?_⟩
      have hu' := Subgroup.mem_normalizer_iff.mp hu
      constructor
      · rintro ⟨h, hh, rfl⟩
        exact ⟨u * h * u⁻¹, (hu' h).mp hh, rfl⟩
      · rintro ⟨h, hh, he⟩
        refine ⟨u⁻¹ * h * u, (hu' _).mpr (by simpa [mul_assoc] using hh), ?_⟩
        change (u : G)⁻¹ * h * u = g
        rw [show (h : G) = u * g * (u : G)⁻¹ from he]
        group
  rw [weylCard, h1, Subgroup.relIndex_map_map_of_injective _ _ U.subtype_injective]
  rfl

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- Every subgroup of `G` contained in `U` comes from a subgroup of `U`. -/
theorem exists_map_subtype {U K : Subgroup G} (h : K ≤ U) : ∃ H : Subgroup U, K = H.map U.subtype :=
  ⟨_, (Subgroup.map_subgroupOf_eq_of_le h).symm⟩

omit [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace A] [ContinuousSMul G A]
  [T2Space A] in
/-- The isotropy groups for the action of `U` are contained in `U`. -/
theorem le_of_mem_isotropyOf {U K : Subgroup G} (h : K ∈ isotropyOf ha U) : K ≤ U := by
  obtain ⟨x, rfl⟩ := h
  exact inf_le_left

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- Conjugation by elements of `U` commutes with the inclusion of subgroups of `U` into `G`. -/
theorem mapConjSubgroup_map_subtype {U : Subgroup G} (u : U) (H : Subgroup U) :
    mapConjSubgroup (u : G) (H.map U.subtype) = (mapConjSubgroup u H).map U.subtype := by
  change (H.map U.subtype).map _ = (H.map _).map _
  rw [Subgroup.map_map, Subgroup.map_map]
  rfl

include P

/-- The degree function of a `U`-map is the degree function of a `V`-map for `V ≤ U`. -/
theorem degreeFunctions_antitone {U V : Subgroup G} (hVU : V ≤ U) :
    P.degreeFunctions oX oY U ≤ P.degreeFunctions oX oY V := by
  rintro z ⟨f, hf⟩
  let f' : GMap V (GSuspension ha) Y := ⟨f.1, fun v x ↦ f.2 ⟨v, hVU v.2⟩ x⟩
  refine ⟨f', fun H ↦ ?_⟩
  obtain ⟨L, he⟩ := exists_map_subtype ((Subgroup.map_subtype_le H).trans hVU)
  have hm := f'.mapsTo_fixedPoints (Subgroup.map_subtype_le H)
  rw [subDeg_eq oX oY V f' H rfl hm]
  refine Eq.trans ?_ (subDeg_eq oX oY U f L he hm)
  rw [he, hf]

/-- The degrees of a `U`-map at conjugate subgroups of `U` agree up to sign. -/
theorem natAbs_subDeg_conj {U : Subgroup G} (u : U) (H : Subgroup U)
    (f : GMap U (GSuspension ha) Y) :
    (subDeg oX oY U (mapConjSubgroup u H) f).natAbs = (subDeg oX oY U H f).natAbs :=
  (P.restrict U).natAbs_deg_conj _ _ _ _ _

/-- The degree at `H` is divisible by the degree at an isotropy group which contains `H`. -/
theorem exists_isotropy_subDeg_dvd {U : Subgroup G} (H : Subgroup U) :
    ∃ M ∈ isotropyTypes U (GSuspension ha), H ≤ M ∧ ∀ f, subDeg oX oY U M f ∣ subDeg oX oY U H f :=
  (P.restrict U).exists_isotropy_dvd _ _ H

variable [Finite G]

/-- If the degrees of a `U`-map vanish at the isotropy groups larger than `H`, then `d(f^H)` is
divisible by the order of `N_U(H)/H`. -/
theorem card_dvd_subDeg {U : Subgroup G} {H : Subgroup U}
    (hH : H ∈ isotropyTypes U (GSuspension ha))
    (f : GMap U (GSuspension ha) Y)
    (hf : ∀ L ∈ isotropyTypes U (GSuspension ha), H < L → subDeg oX oY U L f = 0) :
    (Nat.card (NormalizerQuotient H) : ℤ) ∣ subDeg oX oY U H f :=
  (P.restrict U).card_dvd_deg _ _ hH f hf

/-- There is a `U`-map with degree `|N_U(H)/H|` at `H` which has degree zero at the isotropy groups
not subconjugate to `H`. -/
theorem exists_subDeg_eq {U : Subgroup G} {H : Subgroup U}
    (hH : H ∈ isotropyTypes U (GSuspension ha)) :
    ∃ f : GMap U (GSuspension ha) Y, subDeg oX oY U H f = Nat.card (NormalizerQuotient H) ∧
      ∀ L ∈ isotropyTypes U (GSuspension ha), (¬ ∃ g : U, mapConjSubgroup g L ≤ H) →
        subDeg oX oY U L f = 0 :=
  (P.restrict U).exists_deg_eq _ _ hH

/-- **The degree functions of the `U`-maps `X → Y`**, for all subgroups `U` of `G`, have the
properties used in the proof of II(4.19). -/
theorem degreeSystem : DegreeSystem (isotropyOf ha) (P.degreeFunctions oX oY) where
  le_of_iso := le_of_mem_isotropyOf
  iso_restrict := by
    rintro U V _ ⟨x, rfl⟩ hK hVU
    exact ⟨x, le_antisymm (le_inf hK inf_le_right) (inf_le_inf_right _ hVU)⟩
  antitone := P.degreeFunctions_antitone oX oY
  conj := by
    rintro U K z u hK ⟨f, hf⟩ hu
    obtain ⟨H, rfl⟩ := exists_map_subtype (le_of_mem_isotropyOf hK)
    rw [mapConjSubgroup_map_subtype ⟨u, hu⟩, hf, hf, P.natAbs_subDeg_conj]
    refine ⟨mem_isotropyOf_iff.mpr ?_, rfl⟩
    exact mem_isotropyTypes_conj (ha := fun g : U ↦ ha g) (mem_isotropyOf_iff.mp hK) _
  exists_iso := by
    rintro U K hKU
    obtain ⟨H, rfl⟩ := exists_map_subtype hKU
    obtain ⟨M, hM, hHM, h⟩ := P.exists_isotropy_subDeg_dvd oX oY H
    refine ⟨M.map U.subtype, mem_isotropyOf_iff.mpr hM, Subgroup.map_mono hHM, ?_⟩
    rintro z ⟨f, hf⟩
    rw [hf, hf]
    exact h f
  dvd := by
    rintro U K z hK ⟨f, hf⟩ h0
    obtain ⟨H, rfl⟩ := exists_map_subtype (le_of_mem_isotropyOf hK)
    rw [hf, ← card_normalizerQuotient]
    refine P.card_dvd_subDeg oX oY (mem_isotropyOf_iff.mp hK) f fun L hL hHL ↦ ?_
    rw [← hf]
    exact h0 _ (mem_isotropyOf_iff.mpr hL)
      ((Subgroup.map_lt_map_iff_of_injective U.subtype_injective).mpr hHL)
  exists_mem := by
    rintro U K hK
    obtain ⟨H, rfl⟩ := exists_map_subtype (le_of_mem_isotropyOf hK)
    obtain ⟨f, h1, h2⟩ := P.exists_subDeg_eq oX oY (mem_isotropyOf_iff.mp hK)
    have hs (L : Subgroup U) : (L.map U.subtype).subgroupOf U = L :=
      Subgroup.comap_map_eq_self_of_injective U.subtype_injective L
    refine ⟨fun L ↦ subDeg oX oY U (L.subgroupOf U) f, ⟨f, fun L ↦ ?_⟩, ?_, ?_⟩
    · exact congrArg (fun M ↦ subDeg oX oY U M f) (hs L)
    · rw [← card_normalizerQuotient, ← h1]
      exact congrArg (fun M ↦ subDeg oX oY U M f) (hs H)
    · intro L hL hLH
      obtain ⟨M, rfl⟩ := exists_map_subtype (le_of_mem_isotropyOf hL)
      refine (congrArg (fun M ↦ subDeg oX oY U M f) (hs M)).trans ?_
      refine h2 M (mem_isotropyOf_iff.mp hL) fun ⟨u, hu⟩ ↦ hLH ⟨u, u.2, ?_⟩
      rw [mapConjSubgroup_map_subtype]
      exact Subgroup.map_mono hu

/-- The elements `e(H)` of II(4.19)(ii): the image of the degree homomorphism has a triangular
system of elements with `e(H)(H) = |WH|` whose values are divisible by `|WH|`. -/
theorem exists_triangularSystem {R : Set (Subgroup G)}
    (hR : HopfRepresentatives (GSuspension ha) Y n R) :
    ∃ e, TriangularSystem (P.suspensionHopf oX oY hR).degreeSubgroup
      (fun H : R ↦ Nat.card (NormalizerQuotient H.1))
      (fun H L ↦ ∃ g : G, mapConjSubgroup g H.1 ≤ L.1) (fun H ↦ Nat.card H.1) e := by
  have hiso (H : R) : H.1 ∈ isotropyOf ha ⊤ := by
    obtain ⟨x, hx⟩ := (hR.subset H.2).1
    exact ⟨x, by rw [top_inf_eq]; exact hx.symm⟩
  have hw (H : Subgroup G) : weylCard ⊤ H = Nat.card (NormalizerQuotient H) := by
    rw [weylCard, top_inf_eq]
    rfl
  choose E hE h1 h2 h3 using fun H : R ↦
    (P.degreeSystem oX oY).exists_basis_element ⊤ H.1 (hiso H)
  refine ⟨fun H L ↦ E H L.1, ?_, ?_, ?_, fun _ ↦ Nat.card_pos, fun H ↦ ?_, fun H ↦ ?_,
    fun H L hne ↦ ?_, fun H L ↦ ?_, ?_⟩
  · exact fun H ↦ ⟨1, (mapConjSubgroup_one H.1).le⟩
  · rintro H L M ⟨g, hg⟩ ⟨k, hk⟩
    exact ⟨k * g, by
      rw [mapConjSubgroup_mul]
      exact (mapConjSubgroup_mono k hg).trans hk⟩
  · rintro H L ⟨g, hg⟩
    rcases hg.eq_or_lt with h | h
    · refine .inl (Subtype.ext ?_)
      rw [← h]
      exact hR.eq_of_conj H.1 H.2 g (h ▸ L.2)
    · have h1 := card_lt_of_lt h
      rw [card_mapConjSubgroup] at h1
      exact .inr h1
  · obtain ⟨f, hf⟩ := hE H
    let f' : GMap G (GSuspension ha) Y := ⟨f.1, fun g x ↦ f.2 ⟨g, Subgroup.mem_top g⟩ x⟩
    have := P.simplyConnected
    obtain ⟨f₁, hf₁⟩ := exists_pointed_of_isGCofibration (GSuspension.isGCofibration ha K)
      P.base_fixed f'
    refine ⟨f₁, funext fun L ↦ ?_⟩
    obtain ⟨M, hM⟩ := exists_map_subtype (le_top : L.1 ≤ ⊤)
    have hm : MapsTo f.1 (fixedPoints L.1 (GSuspension ha)) (fixedPoints L.1 Y) :=
      f.mapsTo_fixedPoints le_top
    refine (IsGHomotopic.mapDegree_fixed_eq (f := f') (f' := f₁.toGMap) hf₁ L.1 (oX L.1)
      (oY L.1)).symm.trans ?_
    refine (subDeg_eq oX oY ⊤ f M hM hm).symm.trans ?_
    rw [← hf, ← hM]
  · exact (h1 H).trans (congrArg _ (hw H.1))
  · by_contra hc
    exact hne (h2 H L.1 (hiso L) fun ⟨g, _, hg⟩ ↦ hc ⟨g, hg⟩)
  · rw [← hw]
    exact h3 H L.1 (hiso L)
  · rintro _ ⟨f, rfl⟩ H hf
    exact (P.suspensionHopf oX oY hR).dvd_degreeVector f.toGMap H hf

end System

end CongruenceAssumptions

end TopComb
