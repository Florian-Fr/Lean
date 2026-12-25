module

public import TopComb.TransformationGroups.InvolutionOrder.ArcsFilling
public import TopComb.TransformationGroups.InvolutionOrder.IsotropicSubspaces

@[expose] public section

/-!
# The classes of the pages that extend over a filling

Let `Y` be a compact phased space with binding `F` and a collar, `S` its boundary with binding `K`,
`k` a field. For a closed set `I` of the circle let `L_I ⊆ Ȟᵐ(S_I; k)` be the image of
`Ȟᵐ(Y_I; k)` (`TopComb.PhasedCollar.extendable`). Let `I ∪ J = S¹`, `I ∩ J = {s, t}`, `s ≠ t`.

* If `Ȟᵐ(F) = 0 = Ȟᵐ⁺¹(Y)` and the restrictions of `Ȟᵐ(S_I)`, `Ȟᵐ(S_J)` to the pages `S_s`, `S_t`
  are injective, then `L_I|_s = L_s = L_J|_s` and `L_I|_t = L_t = L_J|_t`
  (`TopComb.PhasedCollar.map_extendable_eq`).
* If `Ȟ²ᵐ⁺¹(Y) = 0`, then the pairing `Ȟᵐ(S_I) × Ȟᵐ(S_J) → Ȟ²ᵐ⁺¹(S)` vanishes on `L_I × L_J`
  (`TopComb.PhasedCollar.pairing_eq_zero_of_mem`).
* If the interior of `Y` is an oriented manifold of dimension `2m + 2` and the page `Y_t` can be
  pushed off the binding (`TopComb.PhasedCollar.Push`), then `L_s = 0` is possible only for
  `Ȟᵐ(S_s) = 0` (`TopComb.PhasedCollar.subsingleton_of_extendable_eq_bot`).

Hence, if `Ȟᵐ(S_s)` is a sum of finitely many copies of a space `V` on which the monodromy acts
without invariant subspaces, and the pairing is the sum of equal copies of one form `β ≠ 0` on `V`,
then `Ȟᵐ(S_s) = 0` (`TopComb.PhasedCollar.subsingleton_page`). No symmetry of `β` is assumed.
-/

noncomputable section

open Set CategoryTheory Topology TopologicalSpace Module TauCeti

namespace TopComb

open Cech AlexanderDuality

namespace PhasedSpace

variable {X : Type} [TopologicalSpace X] (P : PhasedSpace X) (k : Type) [Field k] (m : ℕ)
  {B B' : Set Circle}

/-- **The restriction** `Ȟᵐ(X_{B'}; k) → Ȟᵐ(X_B; k)` of the classes of a sector, `B ⊆ B'`. -/
abbrev restrictSector (h : B ⊆ B') :
    FieldCohomology k m (P.sector B') →ₗ[k] FieldCohomology k m (P.sector B) :=
  fieldRestrict k m (sector_mono h)

variable {k m} {P} [T2Space X] [CompactSpace X] {I J D D' : Set Circle}

/-- **Classes of two disjoint sectors**: let `I ∪ J = S¹`, `I ∩ J = D ∪ D'` with disjoint closed
sets `D`, `D'`. If `Ȟᵐ(K) = 0 = Ȟᵐ⁺¹(X)` for the binding `K`, then every pair of classes on `X_D`
and `X_{D'}` is the difference of the restrictions of a class on `X_I` and a class on `X_J`. -/
theorem exists_restrictSector_sub (hI : IsClosed I) (hJ : IsClosed J) (hD : IsClosed D)
    (hD' : IsClosed D') (hIJ : I ∪ J = univ) (hDD : D ∩ D' = ∅) (hinter : I ∩ J = D ∪ D')
    (hK : Subsingleton (FieldCohomology k m P.binding))
    (hX : Subsingleton (FieldCohomology k (m + 1) X)) (hDI : D ⊆ I) (hDJ : D ⊆ J) (hDI' : D' ⊆ I)
    (hDJ' : D' ⊆ J) (a : FieldCohomology k m (P.sector D))
    (b : FieldCohomology k m (P.sector D')) :
    ∃ (x : FieldCohomology k m (P.sector I)) (y : FieldCohomology k m (P.sector J)),
      P.restrictSector k m hDI x - P.restrictSector k m hDJ y = a ∧
        P.restrictSector k m hDI' x - P.restrictSector k m hDJ' y = b := by
  -- the two classes agree on the binding
  have hsub : P.sector D ∩ P.sector D' ⊆ P.binding := fun x hx => by
    rcases hx with ⟨h | h, h' | h'⟩
    · exact h
    · exact h
    · exact h'
    · exact absurd (show P.phase x ∈ D ∩ D' from ⟨h, h'⟩) (hDD ▸ notMem_empty _)
  have hsub' : P.binding ⊆ P.sector D ∩ P.sector D' :=
    subset_inter binding_subset_sector binding_subset_sector
  have hz : Subsingleton (FieldCohomology k m ↥(P.sector D ∩ P.sector D')) := by
    refine ⟨fun u v => ?_⟩
    have h : ∀ w, fieldRestrict k m hsub (fieldRestrict k m hsub' w) = w := fun w =>
      (pullClass_pullClass (h := .id _) (fun _ => rfl) w).trans (pullClass_eq_self (fun _ => rfl) w)
    rw [← h u, ← h v, Subsingleton.elim (fieldRestrict k m hsub' u) (fieldRestrict k m hsub' v)]
  obtain ⟨c, hc⟩ := (exact_unionToProd_prodToInter (A := (∅ : Set X)) isClosed_empty
    (isClosed_sector (P := P) hD) (isClosed_sector (P := P) hD') (ModuleCat.of k k) m (a, b)).1
    (Subsingleton.elim (α := FieldCohomology k m ↥(P.sector D ∩ P.sector D')) _ _)
  let c' : FieldCohomology k m ↥(P.sector D ∪ P.sector D') := c
  have hca : fieldRestrict k m subset_union_left c' = a := congrArg Prod.fst hc
  have hcb : fieldRestrict k m subset_union_right c' = b := congrArg Prod.snd hc
  -- the class on the intersection of the two sectors
  have hs : P.sector I ∩ P.sector J ⊆ P.sector D ∪ P.sector D' := fun x hx => by
    rcases hx with ⟨h | h, h' | h'⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inl h')
    · exact (hinter.le ⟨h, h'⟩).imp Or.inr Or.inr
  obtain ⟨⟨x, y⟩, hxy⟩ := (exact_mvFromProd_mvConnecting (A := (∅ : Set X)) isClosed_empty
    (isClosed_sector (P := P) hI) (isClosed_sector (P := P) hJ) (sector_union_eq_univ hIJ)
    (ModuleCat.of k k) m (fieldRestrict k m hs c')).1
    (Subsingleton.elim (α := FieldCohomology k (m + 1) X) _ _)
  let x' : FieldCohomology k m (P.sector I) := x
  let y' : FieldCohomology k m (P.sector J) := y
  have hxy' : fieldRestrict k m inter_subset_left x' - fieldRestrict k m inter_subset_right y' =
      fieldRestrict k m hs c' := (sub_eq_add_neg _ _).trans hxy
  have key : ∀ {G : Set Circle} (hGI : G ⊆ I) (hGJ : G ⊆ J)
      (hG : P.sector G ⊆ P.sector D ∪ P.sector D'),
      P.restrictSector k m hGI x' - P.restrictSector k m hGJ y' = fieldRestrict k m hG c' := by
    intro G hGI hGJ hG
    have h₀ : P.sector G ⊆ P.sector I ∩ P.sector J :=
      subset_inter (sector_mono hGI) (sector_mono hGJ)
    have h₁ := congrArg (fieldRestrict k m h₀) hxy'
    rw [map_sub] at h₁
    rw [← pullClass_pullClass (f := ⟨Set.inclusion h₀, continuous_inclusion h₀⟩)
      (g := ⟨Set.inclusion inter_subset_left, continuous_inclusion inter_subset_left⟩)
      (fun _ => rfl) x', ← pullClass_pullClass
      (f := ⟨Set.inclusion h₀, continuous_inclusion h₀⟩)
      (g := ⟨Set.inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩)
      (fun _ => rfl) y']
    exact h₁.trans (pullClass_pullClass (fun _ => rfl) c')
  exact ⟨x', y', (key hDI hDJ subset_union_left).trans hca,
    (key hDI' hDJ' subset_union_right).trans hcb⟩

end PhasedSpace

namespace PhasedCollar

variable {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y] {P : PhasedSpace S}
  {Q : PhasedSpace Y} (c : PhasedCollar P Q) (k : Type) [Field k] (m : ℕ)

/-- **The classes that extend over the filling**: the image of `Ȟᵐ(Y_B; k) → Ȟᵐ(S_B; k)`. -/
def extendable (B : Set Circle) : Submodule k (FieldCohomology k m (P.sector B)) :=
  LinearMap.range (c.toBoundary k m B)

variable {k m} {B B' I J : Set Circle}

/-- Restrictions of extendable classes are extendable. -/
theorem map_extendable_le (h : B ⊆ B') :
    (c.extendable k m B').map (P.restrictSector k m h) ≤ c.extendable k m B := by
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨Q.restrictSector k m h x, ((c.isPhasedMap 0).fieldRestrict_sectorMap h x).symm⟩

variable [T2Space Y] [CompactSpace Y]

section Arcs

variable {s t : Circle} (hst : s ≠ t) (hI : IsClosed I) (hJ : IsClosed J) (hIJ : I ∪ J = univ)
  (hinter : I ∩ J = {s, t}) (hsI : {s} ⊆ I) (hsJ : {s} ⊆ J) (htI : {t} ⊆ I) (htJ : {t} ⊆ J)

include hst hI hJ hIJ hinter in
/-- **Extendable classes of arcs and pages**: let `I ∪ J = S¹`, `I ∩ J = {s, t}`, and let
`Ȟᵐ(F) = 0 = Ȟᵐ⁺¹(Y)` for the binding `F` of `Y`. If the four restrictions of `Ȟᵐ(S_I)` and
`Ȟᵐ(S_J)` to the pages `S_s` and `S_t` are injective and `Ȟᵐ(S_s)` is finite-dimensional, then the
extendable classes of `S_I` and `S_J` restrict onto those of `S_s` and of `S_t`. -/
theorem map_extendable_eq [FiniteDimensional k (FieldCohomology k m (P.sector {s}))]
    (hF : Subsingleton (FieldCohomology k m Q.binding))
    (hY : Subsingleton (FieldCohomology k (m + 1) Y))
    (hIs : Function.Injective (P.restrictSector k m hsI))
    (hIt : Function.Injective (P.restrictSector k m htI))
    (hJs : Function.Injective (P.restrictSector k m hsJ))
    (hJt : Function.Injective (P.restrictSector k m htJ)) :
    ((c.extendable k m I).map (P.restrictSector k m hsI) = c.extendable k m {s} ∧
      (c.extendable k m J).map (P.restrictSector k m hsJ) = c.extendable k m {s}) ∧
    (c.extendable k m I).map (P.restrictSector k m htI) = c.extendable k m {t} ∧
      (c.extendable k m J).map (P.restrictSector k m htJ) = c.extendable k m {t} := by
  refine map_eq_of_forall_exists_sub hIs hIt hJs hJt (c.map_extendable_le hsI)
    (c.map_extendable_le htI) (c.map_extendable_le hsJ) (c.map_extendable_le htJ) ?_
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  obtain ⟨x, y, h₁, h₂⟩ := PhasedSpace.exists_restrictSector_sub (P := Q) hI hJ
    (isClosed_singleton (x := s)) (isClosed_singleton (x := t)) hIJ
    (singleton_inter_eq_empty.2 hst) (hinter.trans rfl) hF hY hsI hsJ htI htJ a b
  refine ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, ?_, ?_⟩
  · rw [← h₁, map_sub]
    exact congrArg₂ _ ((c.isPhasedMap 0).fieldRestrict_sectorMap hsI x)
      ((c.isPhasedMap 0).fieldRestrict_sectorMap hsJ y)
  · rw [← h₂, map_sub]
    exact congrArg₂ _ ((c.isPhasedMap 0).fieldRestrict_sectorMap htI x)
      ((c.isPhasedMap 0).fieldRestrict_sectorMap htJ y)

variable [T2Space S] [CompactSpace S]

/-- **The pairing vanishes on extendable classes** if `Ȟ²ᵐ⁺¹(Y; k) = 0`. -/
theorem pairing_eq_zero_of_mem (hY : Subsingleton (FieldCohomology k (m + m + 1) Y))
    {x : FieldCohomology k m (P.sector I)} (hx : x ∈ c.extendable k m I)
    {y : FieldCohomology k m (P.sector J)} (hy : y ∈ c.extendable k m J) :
    P.pairing k m hI hJ hIJ x y = 0 := by
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨y, rfl⟩ := hy
  rw [← (c.isPhasedMap 0).pairing_naturality hI hJ hIJ x y,
    Subsingleton.elim (Q.pairing k m hI hJ hIJ x y) 0, map_zero]

end Arcs

omit [T2Space Y] [CompactSpace Y] in
/-- **A push of the page `Y_t` off the binding**: a map `p : Y_t → Y` with values in the page
`Y_t` outside the binding `F` which on the boundary is given by a map `q : S_t → S_t` that is
homotopic in the sector `S_O` to the inclusion. Near a locally flat binding of codimension two with
the angular phase, `p` moves the points in the radial direction `t`. -/
structure Push (t : Circle) (O : Set Circle) (htO : {t} ⊆ O) where
  /-- The push of the page of `Y`. -/
  toMap : C(Q.sector {t}, Y)
  /-- The push of the page of `S`. -/
  onBoundary : C(P.sector {t}, P.sector {t})
  notMem_binding : ∀ y, toMap y ∉ Q.binding
  phase_eq : ∀ y, Q.phase (toMap y) = t
  toMap_level : ∀ x : P.sector {t},
    toMap ((c.isPhasedMap 0).sectorMap {t} x) = c.level 0 (onBoundary x)
  homotopic : ((⟨Set.inclusion (PhasedSpace.sector_mono htO), continuous_inclusion _⟩ :
      C(P.sector {t}, P.sector O)).comp onBoundary).Homotopic
    ⟨Set.inclusion (PhasedSpace.sector_mono htO), continuous_inclusion _⟩

variable [T2Space S] [CompactSpace S]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology c.interior] [ChartedSpace E c.interior]
  (o : HomologicalOrientation c.interior E (m + 1 + 1 + m)) (hE : finrank ℝ E = m + 1 + 1 + m)

include o hE in
/-- **Classes that extend after a push**: let the interior of `Y` be an oriented manifold of
dimension `2m + 2`, `Ȟᵐ⁺¹(Y; k) = 0`, `A ∪ O = S¹`, `A` closed, `t ∈ O ∖ A`, and let `Y_t` have a
push off the binding. If no class `≠ 0` of `S_A` is extendable, then the restriction to `S_t` of
every class of `S_O` is extendable. -/
theorem restrictSector_mem_extendable {A O : Set Circle} (hA : IsClosed A) (hAO : A ∪ O = univ)
    {t : Circle} (htA : t ∉ A) (htO : {t} ⊆ O) (p : c.Push t O htO)
    (hY : Subsingleton (FieldCohomology k (m + 1) Y)) (hz : c.extendable k m A = ⊥)
    (x : FieldCohomology k m (P.sector O)) :
    P.restrictSector k m htO x ∈ c.extendable k m {t} := by
  -- a map of `Y` into its interior
  have h0 : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by norm_num
  let r : unitInterval := ⟨1 / 2, h0.1.le, h0.2.le⟩
  have hr₀ : r ≠ 0 := fun h => h0.1.ne' (congrArg Subtype.val h)
  have hr₁ : r ≠ 1 := fun h => h0.2.ne (congrArg Subtype.val h)
  obtain ⟨σ, h₁, h₂, h₃⟩ := c.exists_along ⟨fun u => max u r, by fun_prop⟩
    (max_eq_left unitInterval.le_one')
  have hσ : ∀ y, σ y ∉ c.boundary := fun y => by
    rcases c.range_union_core.ge (mem_univ y) with ⟨u, rfl⟩ | h
    · rw [h₁, c.toMap_mem_boundary_iff]
      exact fun h => hr₀ (le_antisymm (h ▸ le_max_right _ _) unitInterval.nonneg')
    · rw [h₂ y h]
      exact c.notMem_boundary_of_mem_core h
  obtain ⟨X, hX⟩ := c.exists_extension o hE k hA hAO hY
    (fun u => (Submodule.mem_bot k).1 (hz ▸ ⟨u, rfl⟩)) (σ.comp p.toMap) (fun y => hσ _)
    (fun y h => by
      rcases (h₃.mem_sector_iff _).1 h with h | h
      · exact p.notMem_binding y h
      · exact htA (p.phase_eq y ▸ h))
    ((c.isPhasedMap 0).sectorMap {t})
    ((⟨Set.inclusion (PhasedSpace.sector_mono htO), continuous_inclusion _⟩ :
      C(P.sector {t}, P.sector O)).comp p.onBoundary) hr₀ hr₁
    (fun z => by
      change σ (p.toMap _) = _
      rw [p.toMap_level]
      refine (h₁ _).trans (congrArg c.toMap (Prod.ext rfl ?_))
      exact max_eq_right unitInterval.nonneg') x
  have hc : CompactSpace (P.sector {t}) :=
    (PhasedSpace.isClosed_sector (P := P) isClosed_singleton).isClosedEmbedding_subtypeVal
      |>.compactSpace
  exact ⟨X, hX.trans (pullClass_eq_of_homotopic p.homotopic x)⟩

variable {s t : Circle} (hst : s ≠ t) (hI : IsClosed I) (hJ : IsClosed J) (hIJ : I ∪ J = univ)
  (hinter : I ∩ J = {s, t}) (hsI : {s} ⊆ I) (hsJ : {s} ⊆ J) (htI : {t} ⊆ I) (htJ : {t} ⊆ J)
  {A O : Set Circle} (hA : IsClosed A) (hAO : A ∪ O = univ) (hsA : {s} ⊆ A) (htA : t ∉ A)
  (htO : {t} ⊆ O)

include o hE hst hI hJ hIJ hinter hA hAO htA in
/-- **The extendable classes do not vanish**: if, in the situation of
`TopComb.PhasedCollar.map_extendable_eq`, no class `≠ 0` of the page `S_s` extends over the page
`Y_s`, then `Ȟᵐ(S_s; k) = 0`. Here `A ∪ O = S¹`, `s ∈ A`, `t ∈ O ∖ A`, `Ȟᵐ(S_A) → Ȟᵐ(S_s)` is
injective, `Ȟᵐ(S_O) → Ȟᵐ(S_t)` is surjective, and the page `Y_t` has a push off the binding. -/
theorem subsingleton_of_extendable_eq_bot (p : c.Push t O htO)
    [FiniteDimensional k (FieldCohomology k m (P.sector {s}))]
    (hF : Subsingleton (FieldCohomology k m Q.binding))
    (hY : Subsingleton (FieldCohomology k (m + 1) Y))
    (hIs : Function.Bijective (P.restrictSector k m hsI))
    (hIt : Function.Injective (P.restrictSector k m htI))
    (hJs : Function.Injective (P.restrictSector k m hsJ))
    (hJt : Function.Injective (P.restrictSector k m htJ))
    (hAs : Function.Injective (P.restrictSector k m hsA))
    (hOt : Function.Surjective (P.restrictSector k m htO))
    (hz : c.extendable k m {s} = ⊥) :
    Subsingleton (FieldCohomology k m (P.sector {s})) := by
  have hzero : ∀ {B : Set Circle} (h : {s} ⊆ B),
      Function.Injective (P.restrictSector k m h) → c.extendable k m B = ⊥ := fun h hi => by
    refine (Submodule.eq_bot_iff _).2 fun x hx => hi ?_
    rw [map_zero]
    exact (Submodule.mem_bot k).1 (hz ▸ c.map_extendable_le h ⟨x, hx, rfl⟩)
  have ht : c.extendable k m {t} = ⊥ := by
    rw [← (c.map_extendable_eq hst hI hJ hIJ hinter hsI hsJ htI htJ hF hY hIs.1 hIt hJs
      hJt).2.1, hzero hsI hIs.1, Submodule.map_bot]
  have hpage : ∀ x : FieldCohomology k m (P.sector {t}), x = 0 := fun x => by
    obtain ⟨y, rfl⟩ := hOt x
    exact (Submodule.mem_bot k).1 (ht ▸ c.restrictSector_mem_extendable o hE hA hAO htA htO p hY
      (hzero hsA hAs) y)
  have hall : ∀ x : FieldCohomology k m (P.sector {s}), x = 0 := fun x => by
    obtain ⟨y, rfl⟩ := hIs.2 x
    have hy : y = 0 := hIt ((hpage _).trans (map_zero _).symm)
    rw [hy, map_zero]
  exact ⟨fun x y => (hall x).trans (hall y).symm⟩

variable {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] {ι : Type*} [Fintype ι]
  (Θ : FieldCohomology k m (P.sector {s}) ≃ₗ[k] (ι → V))

include o hE hst hI hJ hIJ hinter hA hAO htA in
/-- **Fillings of a phased space, general form**: let `Y` be a compact phased space with binding
`F` and a collar with boundary `S`, whose interior is an oriented manifold of dimension `2m + 2`,
with `Ȟᵐ(F) = Ȟᵐ⁺¹(Y) = Ȟ²ᵐ⁺¹(Y) = 0`. Let `I ∪ J = S¹`, `I ∩ J = {s, t}`, `A ∪ O = S¹`, `s ∈ A`,
`t ∈ O ∖ A`, and let the page `Y_t` have a push off the binding. Suppose that the restrictions of
`Ȟᵐ(S_I)`, `Ȟᵐ(S_J)` to `Ȟᵐ(S_s)`, `Ȟᵐ(S_t)` are injective, the first one bijective,
`Ȟᵐ(S_A) → Ȟᵐ(S_s)` injective and `Ȟᵐ(S_O) → Ȟᵐ(S_t)` surjective.

Let `h` be an endomorphism of a finite-dimensional vector space `V` and `β` a bilinear form such
that `0` is the only subspace of `V × ⋯ × V` that is invariant under `h × ⋯ × h` and isotropic for
`β + ⋯ + β`. If `Θ : Ȟᵐ(S_s) ≅ V × ⋯ × V` carries the monodromy (`x|_s ↦ y|_s` for `x ∈ Ȟᵐ(S_I)`,
`y ∈ Ȟᵐ(S_J)` with `x|_t = y|_t`) to `h × ⋯ × h`, and a linear form of the pairing
`(x, y) ↦ δ(x ∪ y)` to `β + ⋯ + β`, then `Ȟᵐ(S_s) = 0`. -/
theorem subsingleton_page_of_forall_isotropic (p : c.Push t O htO)
    (hF : Subsingleton (FieldCohomology k m Q.binding))
    (hY : Subsingleton (FieldCohomology k (m + 1) Y))
    (hY' : Subsingleton (FieldCohomology k (m + m + 1) Y))
    (hIs : Function.Bijective (P.restrictSector k m hsI))
    (hIt : Function.Injective (P.restrictSector k m htI))
    (hJs : Function.Injective (P.restrictSector k m hsJ))
    (hJt : Function.Injective (P.restrictSector k m htJ))
    (hAs : Function.Injective (P.restrictSector k m hsA))
    (hOt : Function.Surjective (P.restrictSector k m htO))
    {h : V →ₗ[k] V} {β : V →ₗ[k] V →ₗ[k] k}
    (halg : ∀ L : Submodule k (ι → V), (∀ x ∈ L, (fun i => h (x i)) ∈ L) →
      (∀ x ∈ L, ∀ y ∈ L, ∑ i, β (x i) (y i) = 0) → L = ⊥)
    (hmon : ∀ (x : FieldCohomology k m (P.sector I)) (y : FieldCohomology k m (P.sector J)),
      P.restrictSector k m htI x = P.restrictSector k m htJ y →
        ∀ i, Θ (P.restrictSector k m hsJ y) i = h (Θ (P.restrictSector k m hsI x) i))
    (ev : FieldCohomology k (m + m + 1) S →ₗ[k] k)
    (hpair : ∀ (x : FieldCohomology k m (P.sector I)) (y : FieldCohomology k m (P.sector J)),
      ev (P.pairing k m hI hJ hIJ x y) =
        ∑ i, β (Θ (P.restrictSector k m hsI x) i) (Θ (P.restrictSector k m hsJ y) i)) :
    Subsingleton (FieldCohomology k m (P.sector {s})) := by
  have : FiniteDimensional k (FieldCohomology k m (P.sector {s})) := Module.Finite.equiv Θ.symm
  obtain ⟨⟨eIs, eJs⟩, eIt, eJt⟩ := c.map_extendable_eq hst hI hJ hIJ hinter hsI hsJ htI htJ hF hY
    hIs.1 hIt hJs hJt
  have hL : (c.extendable k m {s}).map Θ.toLinearMap = ⊥ := by
    refine halg _ ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨x, hx, rfl⟩ := eIs.ge hz
      obtain ⟨y, hy, hxy⟩ := eJt.ge (eIt.le ⟨x, hx, rfl⟩)
      exact ⟨_, eJs.le ⟨y, hy, rfl⟩, funext fun i => hmon x y hxy.symm i⟩
    · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
      obtain ⟨x, hx, rfl⟩ := eIs.ge hz
      obtain ⟨y, hy, rfl⟩ := eJs.ge hw
      exact (hpair x y).symm.trans
        ((congrArg ev (c.pairing_eq_zero_of_mem hI hJ hIJ hY' hx hy)).trans (map_zero ev))
  refine c.subsingleton_of_extendable_eq_bot o hE hst hI hJ hIJ hinter hsI hsJ htI htJ hA hAO hsA
    htA htO p hF hY hIs hIt hJs hJt hAs hOt ?_
  refine (Submodule.eq_bot_iff _).2 fun x hx => Θ.injective ?_
  rw [map_zero]
  exact (Submodule.mem_bot k).1 (hL ▸ ⟨x, hx, rfl⟩)

variable [LinearOrder k] [IsStrictOrderedRing k]

include o hE hst hI hJ hIJ hinter hA hAO htA in
/-- **Fillings of a phased space with irreducible monodromy**: in the situation of
`TopComb.PhasedCollar.subsingleton_page_of_forall_isotropic` over an ordered field `k`, let `h` be
of finite order without invariant subspaces other than `0` and `V`, and let `β ≠ 0` be
`h`-invariant. Then `Ȟᵐ(S_s) = 0`. -/
theorem subsingleton_page (p : c.Push t O htO)
    (hF : Subsingleton (FieldCohomology k m Q.binding))
    (hY : Subsingleton (FieldCohomology k (m + 1) Y))
    (hY' : Subsingleton (FieldCohomology k (m + m + 1) Y))
    (hIs : Function.Bijective (P.restrictSector k m hsI))
    (hIt : Function.Injective (P.restrictSector k m htI))
    (hJs : Function.Injective (P.restrictSector k m hsJ))
    (hJt : Function.Injective (P.restrictSector k m htJ))
    (hAs : Function.Injective (P.restrictSector k m hsA))
    (hOt : Function.Surjective (P.restrictSector k m htO))
    {h : V →ₗ[k] V} {N : ℕ} (hN : 0 < N) (hh : h ^ N = 1)
    (hirr : ∀ W : Submodule k V, (∀ x ∈ W, h x ∈ W) → W = ⊥ ∨ W = ⊤) {β : V →ₗ[k] V →ₗ[k] k}
    (hβ : ∀ x y, β (h x) (h y) = β x y) (hβ₀ : β ≠ 0)
    (hmon : ∀ (x : FieldCohomology k m (P.sector I)) (y : FieldCohomology k m (P.sector J)),
      P.restrictSector k m htI x = P.restrictSector k m htJ y →
        ∀ i, Θ (P.restrictSector k m hsJ y) i = h (Θ (P.restrictSector k m hsI x) i))
    (ev : FieldCohomology k (m + m + 1) S →ₗ[k] k)
    (hpair : ∀ (x : FieldCohomology k m (P.sector I)) (y : FieldCohomology k m (P.sector J)),
      ev (P.pairing k m hI hJ hIJ x y) =
        ∑ i, β (Θ (P.restrictSector k m hsI x) i) (Θ (P.restrictSector k m hsJ y) i)) :
    Subsingleton (FieldCohomology k m (P.sector {s})) :=
  c.subsingleton_page_of_forall_isotropic o hE hst hI hJ hIJ hinter hsI hsJ htI htJ hA hAO hsA htA
    htO Θ p hF hY hY' hIs hIt hJs hJt hAs hOt
    (fun _ => eq_bot_of_isotropic hN hh hirr hβ hβ₀) hmon ev hpair

include o hE hst hI hJ hIJ hinter hA hAO htA in
/-- **Fillings of a phased space with cyclic monodromy**: in the situation of
`TopComb.PhasedCollar.subsingleton_page_of_forall_isotropic` over an ordered field `k`, let `h` be
of finite order, `V` generated by one vector over `k[h]`, and let `β` be `h`-invariant with
`β(x, ·) ≠ 0` for `x ≠ 0`. Then `Ȟᵐ(S_s) = 0`. -/
theorem subsingleton_page_of_cyclic (p : c.Push t O htO)
    (hF : Subsingleton (FieldCohomology k m Q.binding))
    (hY : Subsingleton (FieldCohomology k (m + 1) Y))
    (hY' : Subsingleton (FieldCohomology k (m + m + 1) Y))
    (hIs : Function.Bijective (P.restrictSector k m hsI))
    (hIt : Function.Injective (P.restrictSector k m htI))
    (hJs : Function.Injective (P.restrictSector k m hsJ))
    (hJt : Function.Injective (P.restrictSector k m htJ))
    (hAs : Function.Injective (P.restrictSector k m hsA))
    (hOt : Function.Surjective (P.restrictSector k m htO))
    {h : V →ₗ[k] V} {N : ℕ} (hN : 0 < N) (hh : h ^ N = 1)
    {v : V} (hv : ∀ x, ∃ q : Polynomial k, Polynomial.aeval h q v = x) {β : V →ₗ[k] V →ₗ[k] k}
    (hβ : ∀ x y, β (h x) (h y) = β x y) (hβ₀ : ∀ x, (∀ y, β x y = 0) → x = 0)
    (hmon : ∀ (x : FieldCohomology k m (P.sector I)) (y : FieldCohomology k m (P.sector J)),
      P.restrictSector k m htI x = P.restrictSector k m htJ y →
        ∀ i, Θ (P.restrictSector k m hsJ y) i = h (Θ (P.restrictSector k m hsI x) i))
    (ev : FieldCohomology k (m + m + 1) S →ₗ[k] k)
    (hpair : ∀ (x : FieldCohomology k m (P.sector I)) (y : FieldCohomology k m (P.sector J)),
      ev (P.pairing k m hI hJ hIJ x y) =
        ∑ i, β (Θ (P.restrictSector k m hsI x) i) (Θ (P.restrictSector k m hsJ y) i)) :
    Subsingleton (FieldCohomology k m (P.sector {s})) :=
  c.subsingleton_page_of_forall_isotropic o hE hst hI hJ hIJ hinter hsI hsJ htI htJ hA hAO hsA htA
    htO Θ p hF hY hY' hIs hIt hJs hJt hAs hOt
    (fun _ => eq_bot_of_isotropic_of_cyclic hN hh hv hβ hβ₀) hmon ev hpair

end PhasedCollar

end TopComb
