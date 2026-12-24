module

public import TopComb.EquivariantHomotopy.TorusRep.StableLinearity
public import TopComb.EquivariantHomotopy.TorusRepInfinite.OrbitDimension

/-!
# Dimension functions of noncompact homotopy spheres with an action of a torus

The results of `TopComb.EquivariantHomotopy.TorusRep.StableLinearity` for paracompact Hausdorff
spaces `X` whose orbit spaces `X/S`, `S` a closed subgroup of the torus `T`, are finitistic. This
covers the compact spaces and the `T`-complexes of bounded dimension with an arbitrary number of
cells. If `X` has finitely many isotropy groups and the fixed sets of all closed subgroups are
homotopy spheres, then Borel's formula holds (`exists_multiplicities_of_paracompact`), and the
dimension function of `X` is that of a virtual representation (`exists_characters_of_paracompact`;
T. tom Dieck, *Transformation Groups*, III (5.16), part (ii) of the proof).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction
open TopComb.BorelFormula TopComb.Cech TopComb.HomotopySphere TopComb.HomotopyRep

namespace TopComb.TorusRep

universe u

/-- The orbit spaces of `X` for all closed subgroups are finitistic. -/
def OrbitFinitistic (T X : Type u) [Group T] [TopologicalSpace T] [TopologicalSpace X]
    [MulAction T X] : Prop :=
  ∀ S : Subgroup T, IsClosed (S : Set T) → Finitistic (orbitRel.Quotient S X)

/-- For compact spaces the condition holds. -/
theorem orbitFinitistic_of_compactSpace {T X : Type u} [Group T] [TopologicalSpace T]
    [TopologicalSpace X] [MulAction T X] [CompactSpace X] : OrbitFinitistic T X :=
  fun _ _ => finitistic_of_compactSpace

section Spheres

/-- **Homotopy spheres.** A paracompact Hausdorff space of the homotopy type of `Sⁿ` is a rational
Čech cohomology `n`-sphere. -/
theorem isRatCohomologySphere_of_paracompact {X : Type u} [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X] {n : ℕ} (hX : HasIndex X (n + 1)) : IsRatCohomologySphere X n := by
  let S := ULift.{u} (Model (n + 1))
  have hS : CompactSpace S := Homeomorph.ulift.symm.compactSpace
  obtain ⟨e⟩ := hX
  intro i
  rw [← isRatCohomologySphere_of_hasIndex
    (⟨Homeomorph.ulift.toHomotopyEquiv⟩ : HasIndex S (n + 1)) i]
  exact rankENat_congr (cohomologyIsoOfHomotopyEquiv .rel (Smith.fieldCoeff.{0, u} ℚ) i
    (e.trans Homeomorph.ulift.symm.toHomotopyEquiv)).toLinearEquiv.symm

/-- The shifted dimension of a paracompact homotopy sphere. -/
theorem shiftedSphere_eq_of_paracompact {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    [ParacompactSpace Y] {n r : ℕ} (h : HasIndex Y n) (hr : ShiftedSphere Y r) : n = r := by
  rcases n with _ | n
  · exact ShiftedSphere.eq (.inl ⟨rfl, h.zero_iff.mp rfl⟩) hr
  · exact ShiftedSphere.eq (.inr ⟨n, rfl, isRatCohomologySphere_of_paracompact h⟩) hr

end Spheres

section Coordinates

variable {T X : Type u} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T]
  [TopologicalSpace X] [T2Space X] [MulAction T X] [ContinuousSMul T X] {L : Subgroup T} {k : ℕ}

/-- The fixed set of `L`, with the action of the torus `T/L` in coordinates, is finitistic for all
subtori. -/
theorem torusFinitistic_coordinate (hX : OrbitFinitistic T X)
    (e : T ⧸ L ≃ₜ* (Fin k → Circle)) :
    letI := coordinateAction (X := X) e
    TorusFinitistic k (fixedPoints L X) := by
  let _ := coordinateAction (X := X) e
  have := continuousSMul_coordinate (X := X) e
  intro B hB _
  let S : Subgroup T := (B.comap e.toMulEquiv.toMonoidHom).comap (QuotientGroup.mk' L)
  have hS : IsClosed (S : Set T) :=
    hB.preimage (e.continuous.comp continuous_quotient_mk')
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS.isCompact
  have hcl : IsClosed (fixedPoints L X) := by
    have h : fixedPoints L X = ⋂ g : L, {x | g.1 • x = x} := by ext; simp
    rw [h]
    exact isClosed_iInter fun g => isClosed_eq (continuous_const_smul g.1) continuous_id
  let q := orbitMk B (fixedPoints L X)
  have hsurj : Function.Surjective q := fun ξ => ⟨ξ.out, Quotient.out_eq ξ⟩
  have hrel (x y : fixedPoints L X) :
      orbitMk S X x.1 = orbitMk S X y.1 ↔ orbitRel B (fixedPoints L X) x y := by
    constructor
    · intro h
      obtain ⟨⟨s, hs⟩, h⟩ := Quotient.exact h
      exact ⟨⟨_, hs⟩, Subtype.ext ((coordinateAction_smul e s y).trans h)⟩
    · rintro ⟨⟨b, hb⟩, h⟩
      obtain ⟨p, rfl⟩ := e.surjective b
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
      exact Quotient.sound ⟨⟨g, hb⟩, (coordinateAction_smul e g y).symm.trans
        (congrArg Subtype.val h)⟩
  let f : orbitRel.Quotient B (fixedPoints L X) → orbitRel.Quotient S X :=
    Quotient.lift (fun y : fixedPoints L X => orbitMk S X y.1) fun x y h => (hrel x y).mpr h
  have he : IsClosedEmbedding f := by
    have hc : Continuous f := ((orbitMk S X).continuous.comp continuous_subtype_val).quotient_lift _
    refine .of_continuous_injective_isClosedMap hc ?_ ?_
    · intro ξ η h
      obtain ⟨x, rfl⟩ := hsurj ξ
      obtain ⟨y, rfl⟩ := hsurj η
      exact Quotient.sound ((hrel x y).mp h)
    intro C hC
    have heq : f '' C = orbitMk S X '' (Subtype.val '' (q ⁻¹' C)) := by
      rw [← hsurj.image_preimage C, image_image, image_image, hsurj.image_preimage C]
      rfl
    rw [heq]
    exact isClosedMap_orbitRel_mk _
      (hcl.isClosedEmbedding_subtypeVal.isClosedMap _ (hC.preimage q.continuous))
  exact ((hX S hS).subtype_of_isClosed he.isClosed_range).of_homeomorph
    he.isEmbedding.toHomeomorph.symm

end Coordinates

section Borel

variable {T : Type u} [CommGroup T] [TopologicalSpace T] [CompactSpace T] [ConnectedSpace T]

/-- **Borel's formula for homotopy spheres.** For a closed subgroup `L` of the torus `T` there is a
family of characters onto the circle, trivial on `L`, such that for all actions on paracompact
spaces with finitistic orbit spaces, finitely many isotropy groups and homotopy spheres as fixed
sets the number `d(L)` is determined by the values of `d` at `T` and at the kernels of these
characters. -/
theorem exists_multiplicities_of_paracompact (hT : TopologicalGroup.IsFiniteDimRealLieGroup T)
    {L : Subgroup T} (hL : IsClosed (L : Set T)) :
    ∃ (k : ℕ) (c : Subtorus k → T →ₜ* Circle), (∀ H, Function.Surjective (c H)) ∧
      ∀ (X : Type u) [TopologicalSpace X] [MulAction T X] [ContinuousSMul T X] [T2Space X]
        [ParacompactSpace X] (d : Subgroup T → ℕ) (_ : OrbitFinitistic T X)
        (_ : (range fun x : X => stabilizer T x).Finite) (_ : HasDimensions X d),
          ∃ m : Subtorus k →₀ ℕ,
          (∀ H, d (c H).toMonoidHom.ker = d ⊤ + 2 * m H) ∧
            d L = d ⊤ + m.sum fun _ a => 2 * a := by
  have := hT.isTopologicalGroup
  have : CompactSpace (T ⧸ L) := Quotient.compactSpace
  have : ConnectedSpace (T ⧸ L) :=
    (QuotientGroup.mk_surjective (s := L)).connectedSpace continuous_quotient_mk'
  have hQ := isFiniteDimRealLieGroup_quotient hT hL
  obtain ⟨k, ⟨e⟩⟩ := exists_continuousMulEquiv_pi_circle hQ
  refine ⟨k, coordinateChar e, coordinateChar_surjective e, fun X => ?_⟩
  intro _ _ _ _ _ d hX hfin hd
  let _ := coordinateAction (X := X) e
  have := continuousSMul_coordinate (X := X) e
  have hcl (S : Subgroup T) : IsClosed (fixedPoints S X) := by
    have h : fixedPoints S X = ⋂ g : S, {x | g.1 • x = x} := by ext; simp
    rw [h]
    exact isClosed_iInter fun g => isClosed_eq (continuous_const_smul g.1) continuous_id
  have hc (S : Subgroup T) : ParacompactSpace (fixedPoints S X) :=
    (hcl S).isClosedEmbedding_subtypeVal.paracompactSpace
  have hker (H : Subtorus k) : IsClosed ((coordinateChar e H).toMonoidHom.ker : Set T) :=
    isClosed_singleton.preimage (coordinateChar e H).continuous
  let φ (H : Subtorus k) := coordinateFixed (X := X) e H.val _ (mem_ker_coordinateChar e H)
  have htop : Nonempty (fixedPoints (Fin k → Circle) (fixedPoints L X) ≃ₜ
      fixedPoints (⊤ : Subgroup T) X) :=
    ⟨(Homeomorph.setCongr (show fixedPoints (Fin k → Circle) (fixedPoints L X) =
        fixedPoints (⊤ : Subgroup (Fin k → Circle)) (fixedPoints L X) from
          Set.ext fun x => ⟨fun h g => h g.1, fun h g => h ⟨g, trivial⟩⟩)).trans
      (coordinateFixed (X := X) e ⊤ ⊤ fun g => iff_of_true trivial trivial)⟩
  obtain ⟨φ₀⟩ := htop
  rcases Nat.eq_zero_or_eq_succ_pred (d L) with h0 | h0
  · have he : IsEmpty (fixedPoints L X) := (hd L hL).zero_iff.mp h0
    have h1 : d ⊤ = 0 := (hd ⊤ isClosed_univ).zero_iff.mpr
      ⟨fun x => he.false ⟨x.1, fun g => x.2 ⟨g.1, trivial⟩⟩⟩
    refine ⟨0, fun H => ?_, by rw [h0, h1, Finsupp.sum_zero_index, add_zero]⟩
    rw [h1]
    exact (hd _ (hker H)).zero_iff.mpr ⟨fun x => he.false ((φ H).symm x).1⟩
  have hS := isRatCohomologySphere_of_paracompact (h0 ▸ hd L hL)
  have hf : (range fun x : fixedPoints L X => stabilizer (Fin k → Circle) x).Finite := by
    refine (hfin.image fun S =>
      (S.map (QuotientGroup.mk' L)).map e.toMulEquiv.toMonoidHom).subset ?_
    rintro _ ⟨x, rfl⟩
    refine ⟨_, ⟨x.1, rfl⟩, ?_⟩
    ext b
    obtain ⟨q, rfl⟩ := e.surjective b
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    constructor
    · rintro ⟨_, ⟨g', hg', rfl⟩, h⟩
      have h' : e (QuotientGroup.mk g) = e (QuotientGroup.mk g') := h.symm
      rw [h']
      exact Subtype.ext ((coordinateAction_smul e g' x).trans hg')
    · intro h
      refine ⟨_, ⟨g, ?_, rfl⟩, rfl⟩
      exact (coordinateAction_smul e g x).symm.trans (congrArg Subtype.val h)
  obtain ⟨r, m, h⟩ := TorusDimension.exists_table (torusFinitistic_coordinate hX e) hf hS
  have hr : d ⊤ = r := by
    have : ParacompactSpace (fixedPoints (Fin k → Circle) (fixedPoints L X)) :=
      φ₀.isClosedEmbedding.paracompactSpace
    refine shiftedSphere_eq_of_paracompact ?_ h.stationary
    obtain ⟨a⟩ := hd ⊤ isClosed_univ
    exact ⟨φ₀.toHomotopyEquiv.trans a⟩
  refine ⟨m, fun H => ?_, ?_⟩
  · have : ParacompactSpace (fixedPoints H.val (fixedPoints L X)) :=
      (φ H).isClosedEmbedding.paracompactSpace
    rw [hr]
    refine shiftedSphere_eq_of_paracompact ?_ (h.piece H)
    obtain ⟨a⟩ := hd _ (hker H)
    exact ⟨(φ H).toHomotopyEquiv.trans a⟩
  · rw [hr, h0]
    exact h.sum

end Borel

section Characters

variable {T : Type u} [CommGroup T] [TopologicalSpace T] [CompactSpace T] [ConnectedSpace T]
  {X : Type u} [TopologicalSpace X] [MulAction T X] [ContinuousSMul T X] [T2Space X]
  [ParacompactSpace X] {d : Subgroup T → ℕ}

/-- **Dimension functions for a torus are stably linear** (T. tom Dieck, *Transformation Groups*,
III (5.16)). -/
theorem exists_characters_of_paracompact (hT : TopologicalGroup.IsFiniteDimRealLieGroup T)
    (hX : OrbitFinitistic T X) (hfin : (range fun x : X => stabilizer T x).Finite)
    (hd : HasDimensions X d) :
    ∃ (m m' : ℕ) (χ : Fin m → T →ₜ* Circle) (χ' : Fin m' → T →ₜ* Circle),
      (∀ i, Function.Surjective (χ i)) ∧ (∀ i, Function.Surjective (χ' i)) ∧
        ∀ L : Subgroup T, IsClosed (L : Set T) →
          d L + 2 * count χ' L = d ⊤ + 2 * count χ L := by
  classical
  have := hT.isTopologicalGroup
  have hcl (c : T →ₜ* Circle) : IsClosed (c.toMonoidHom.ker : Set T) :=
    isClosed_singleton.preimage c.continuous
  -- the kernels with `d(S) ≠ d(T)`
  let 𝒟 : Set (Subgroup T) := ⋃ P ∈ {P | P ∈ (range fun x : X => stabilizer T x) ∧ P ≠ ⊤},
    {S | (∃ c : T →ₜ* Circle, Function.Surjective c ∧ S = c.toMonoidHom.ker) ∧ S ≤ P}
  have h𝒟 : 𝒟.Finite := (hfin.subset (sep_subset _ _)).biUnion fun P hP => by
    obtain ⟨⟨x, rfl⟩, hP⟩ := hP
    exact finite_kernels hT (Cech.isClosed_stabilizer x) hP
  let D := h𝒟.toFinset
  have hD (S : Subgroup T) : S ∈ D ↔ ∃ P, (P ∈ (range fun x : X => stabilizer T x) ∧ P ≠ ⊤) ∧
      (∃ c : T →ₜ* Circle, Function.Surjective c ∧ S = c.toMonoidHom.ker) ∧ S ≤ P := by
    rw [Set.Finite.mem_toFinset]
    simp only [𝒟, mem_iUnion, exists_prop]
    exact Iff.rfl
  have hoff (c : T →ₜ* Circle) (hc : Function.Surjective c) (h : c.toMonoidHom.ker ∉ D) :
      d c.toMonoidHom.ker = d ⊤ := by
    have h1 : fixedPoints c.toMonoidHom.ker X = fixedPoints (⊤ : Subgroup T) X := by
      ext x
      refine ⟨fun hx => ?_, fun hx g => hx ⟨g.1, trivial⟩⟩
      have hle : c.toMonoidHom.ker ≤ stabilizer T x := fun g hg => hx ⟨g, hg⟩
      by_contra hne
      refine h ((hD _).mpr ⟨_, ⟨⟨x, rfl⟩, fun htop => hne fun g => ?_⟩, ⟨c, hc, rfl⟩, hle⟩)
      have h2 : g.1 ∈ stabilizer T x := by rw [show stabilizer T x = ⊤ from htop]; trivial
      exact h2
    have h2 := hd _ (hcl c)
    rw [h1] at h2
    exact h2.unique (hd ⊤ isClosed_univ)
  have hpar (c : T →ₜ* Circle) : ∃ a : ℕ, d c.toMonoidHom.ker = d ⊤ + 2 * a := by
    obtain ⟨k, b, -, hb⟩ := exists_multiplicities_of_paracompact hT (hcl c)
    obtain ⟨m, -, hm⟩ := hb X d hX hfin hd
    exact ⟨m.sum fun _ a => a, by rw [hm, Finsupp.mul_sum]⟩
  -- the triangular system
  obtain ⟨n, hn⟩ := exists_sum_eq D fun S => ((d S : ℤ) - d ⊤) / 2
  choose! ψ hψ using fun S (hS : S ∈ D) => ((hD S).mp hS).choose_spec.2.1
  obtain ⟨m, χ, hχ, hc⟩ := exists_family D ψ hψ fun S => (n S).toNat
  obtain ⟨m', χ', hχ', hc'⟩ := exists_family D ψ hψ fun S => (-n S).toNat
  refine ⟨m, m', χ, χ', hχ, hχ', fun L hL => ?_⟩
  have hker (c : T →ₜ* Circle) (hcs : Function.Surjective c) :
      d c.toMonoidHom.ker + 2 * count χ' c.toMonoidHom.ker =
        d ⊤ + 2 * count χ c.toMonoidHom.ker := by
    by_cases hS : c.toMonoidHom.ker ∈ D
    · obtain ⟨a, ha⟩ := hpar c
      have h1 := hn _ hS
      have h2 : (count χ c.toMonoidHom.ker : ℤ) - count χ' c.toMonoidHom.ker = a := by
        rw [hc, hc', Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
        refine (Finset.sum_congr rfl fun S _ => ?_).trans (h1.symm.trans ?_)
        · omega
        · rw [ha]; omega
      omega
    · have h0 (a : Subgroup T → ℕ) : ∑ S ∈ D with c.toMonoidHom.ker ≤ S, a S = 0 := by
        rw [Finset.filter_eq_empty_iff.mpr, Finset.sum_empty]
        intro S hSD hle
        obtain ⟨P, hP, -, hSP⟩ := (hD S).mp hSD
        exact hS ((hD _).mpr ⟨P, hP, ⟨c, hcs, rfl⟩, hle.trans hSP⟩)
      rw [hc, hc', h0, h0, hoff c hcs hS]
  -- all closed subgroups
  obtain ⟨k, b, hbs, hb⟩ := exists_multiplicities_of_paracompact hT hL
  obtain ⟨a, ha, haL⟩ := hb X d hX hfin hd
  have hrep {m : ℕ} (χ : Fin m → T →ₜ* Circle) (hχ : ∀ i, Function.Surjective (χ i)) :
      ∃ a : Subtorus k →₀ ℕ, (∀ H, count χ (b H).toMonoidHom.ker = a H) ∧
        count χ L = a.sum fun _ a => a := by
    have : T2Space (RepSphere (charRep.{u} χ)) :=
      inferInstanceAs (T2Space (Metric.sphere (0 : CharSpace.{u} m) 1))
    have : CompactSpace (RepSphere (charRep.{u} χ)) :=
      inferInstanceAs (CompactSpace (Metric.sphere (0 : CharSpace.{u} m) 1))
    obtain ⟨a, ha, haL⟩ := hb (RepSphere (charRep.{u} χ)) _
      orbitFinitistic_of_compactSpace (finite_stabilizers_repSphere χ)
      (hasDimensions_repSphere χ)
    simp only [count_top hχ, mul_zero, zero_add, ← Finsupp.mul_sum] at ha haL
    exact ⟨a, fun H => by have := ha H; omega, by omega⟩
  obtain ⟨a₁, h₁, h₁L⟩ := hrep χ hχ
  obtain ⟨a₂, h₂, h₂L⟩ := hrep χ' hχ'
  have hsum : a + a₂ = a₁ := Finsupp.ext fun H => by
    have h1 := hker (b H) (hbs H)
    have h2 := ha H
    rw [h₁, h₂] at h1
    change a H + a₂ H = a₁ H
    omega
  rw [← Finsupp.mul_sum] at haL
  rw [haL, h₁L, h₂L, ← hsum, Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl]
  omega

end Characters

end TopComb.TorusRep
